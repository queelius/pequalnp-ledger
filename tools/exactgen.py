#!/usr/bin/env python3
"""Exact circuit size (V_meta_*__k*) proof generator for pequalnp.

Combines:
  1. Fast C++ bottom-up subcube LowerBin DAG prover (`exact_dag.cpp`) — modulo NOT via canon + 4 ops.
  2. CaDiCaL SAT circuit synthesizer (monotone fast-path for mono/antimono + general fallback).
  3. Self-contained Lean 4 proof emitter (`import PEqualNP.Defs` only, 0 Mathlib bloat, <= 512 KiB).

Supports n <= 7, both non-monotone (LowerBin(k-1) + necessary_not) and monotone (LowerBin(k)).

CLI:
  exactgen.py --parse <skeleton.lean | row.json>
  exactgen.py --skeleton <skeleton.lean> [--out <out.lean>] [--cadical <path>]
  exactgen.py --row-json <row.json> [--out <out.lean>] [--out-dir <dir>] [--meta-out <meta.json>]
  exactgen.py --table <n> <T_dec_or_0xHex> [--k <k>] [--name <V_meta_...>] [--out <out.lean>]
"""
import argparse
import itertools
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)
import exact_template  # noqa: E402

VALUE_TOKEN = "@@VALUE@@"


def find_cadical(explicit=None):
    cands = []
    if explicit:
        cands.append(explicit)
    if os.environ.get("CADICAL"):
        cands.append(os.environ["CADICAL"])
    cands.extend([
        "/scratch/atowell/pnp/tools/cadical2/build/cadical",
        "/scratch/atowell/pnp/tools/cadical",
        shutil.which("cadical"),
    ])
    for c in cands:
        if c and os.path.isfile(c) and os.access(c, os.X_OK):
            return c
    return None


def ensure_exact_dag():
    src = os.path.join(SCRIPT_DIR, "exact_dag.cpp")
    default_bin = os.environ.get("EXACT_DAG_BIN") or "/tmp/pnp-swarm/exact/exact_dag"
    os.makedirs(os.path.dirname(default_bin), exist_ok=True)
    need_build = not os.path.isfile(default_bin) or (
        os.path.getmtime(src) > os.path.getmtime(default_bin)
    )
    if need_build:
        cmd = ["g++", "-O3", "-std=c++20", src, "-o", default_bin]
        subprocess.run(cmd, check=True)
    return default_bin


# ---------------------------------------------------------------------------
# Statement / template parsing
# ---------------------------------------------------------------------------

def eval_nat_expr(expr):
    """Safely evaluate simple Lean Nat expressions like `12345` or `A * 2 ^ 64 + B`."""
    s = expr.strip()
    s = re.sub(r":\s*(?:ℕ|Nat)\b", "", s)
    s = s.replace("(", " ( ").replace(")", " ) ")
    if not re.fullmatch(r"[0-9a-fA-FxX\s\+\*\^\(\)]+", s):
        raise ValueError(f"Unsupported Nat expression: {expr!r}")
    s = s.replace("^", "**")
    return int(eval(s, {"__builtins__": {}}, {}))


def classify_table(n, T):
    """Return ('mono' | 'antimono' | 'general', non_mono_pair_or_None)."""
    N = 1 << n
    is_mono = True
    is_anti = True
    witness_pair = None
    # Prefer (0, N-1) for anti-monotone functions if valid (simplest witness!)
    if ((T >> 0) & 1) == 1 and ((T >> (N - 1)) & 1) == 0:
        witness_pair = (0, N - 1)
    for x in range(N):
        bx = (T >> x) & 1
        for i in range(n):
            if not (x & (1 << i)):
                y = x | (1 << i)
                by = (T >> y) & 1
                if bx > by:
                    is_mono = False
                    if witness_pair is None:
                        witness_pair = (x, y)
                if bx < by:
                    is_anti = False
    if is_mono:
        return "mono", None
    if is_anti:
        return "antimono", witness_pair
    return "general", witness_pair


def parse_statement_text(text):
    """Parse HasCircuitSize n (fun x : Fin n → Bool => ...testBit (tableIndex x)) k."""
    # Match either `(EXPR : ℕ).testBit` or `Nat.testBit (EXPR)`
    m1 = re.search(
        r"HasCircuitSize\s+(\d+)\s+\(fun\s+x\s*:\s*Fin\s+\1\s*→\s*Bool\s*=>\s*"
        r"\(([^)]+?)\s*:\s*(?:ℕ|Nat)\)\.testBit\s*\([^)]*tableIndex\s+x\)\)\s*"
        r"(\d+|@@VALUE@@)",
        text,
    )
    m2 = None
    if not m1:
        m2 = re.search(
            r"HasCircuitSize\s+(\d+)\s+\(fun\s+x\s*:\s*Fin\s+\1\s*→\s*Bool\s*=>\s*"
            r"Nat\.testBit\s*\(([^)]+)\)\s*\([^)]*tableIndex\s+x\)\)\s*"
            r"(\d+|@@VALUE@@)",
            text,
        )
    m = m1 or m2
    if not m:
        return None
    n = int(m.group(1))
    T = eval_nat_expr(m.group(2))
    k_raw = m.group(3)
    k = None if k_raw == VALUE_TOKEN else int(k_raw)
    # Must be an exact-size conjunction (`HasCircuitSize ... k ∧ ∀ t ... k ≤ t`)
    if "∀" not in text or "≤" not in text:
        return None
    kind, pair = classify_table(n, T)
    return {
        "supported": 1 <= n <= 7,
        "n": n,
        "T": T,
        "k": k,
        "mono_kind": kind,
        "non_mono_pair": pair,
    }


def parse_skeleton_file(path):
    sk = open(path, encoding="utf-8").read()
    m = re.search(r"theorem\s+(PEqualNP\.Outside\.([A-Za-z0-9_]+))\s*:", sk)
    if not m:
        raise ValueError(f"Could not find theorem PEqualNP.Outside.<name> in {path}")
    full_name, short_name = m.group(1), m.group(2)
    # Extract exact statement between `theorem ... :` and `:= by` (or `:=`)
    start = m.end()
    end = sk.rfind(":= by")
    if end < start:
        end = sk.rfind(":=")
    stmt = sk[start:end].strip()
    info = parse_statement_text(stmt)
    if info is None:
        raise ValueError(f"Unsupported statement shape in {path}")
    info["name"] = short_name
    info["full_name"] = full_name
    info["stmt"] = stmt
    return info


def parse_row_json(path):
    d = json.load(open(path, encoding="utf-8"))
    # Support both GET /desk/row?gap=<id> (`{"gaps": [...]}`) and `.pnp/<id>.json` (`{"gap": {...}}`)
    if "gap" in d and isinstance(d["gap"], dict):
        g = d["gap"]
    elif "gaps" in d and isinstance(d["gaps"], list) and len(d["gaps"]) >= 1:
        g = d["gaps"][0]
    else:
        g = d
    if g.get("kind") != "value" or "template" not in g:
        raise ValueError(f"Not a value unit JSON: {path}")
    gid = g["id"]
    tmpl = g["template"]
    info = parse_statement_text(tmpl)
    if info is None:
        raise ValueError(f"Unsupported value template in {path}")
    info["unit"] = gid
    info["points"] = g.get("points")
    info["value_max"] = g.get("value_max", 16)
    info["template"] = tmpl
    info["imports"] = g.get("imports") or []
    return info


# ---------------------------------------------------------------------------
# SAT witness synthesis (upper bound)
# ---------------------------------------------------------------------------

def eval_circuit(n, gates, x):
    v = [(x >> i) & 1 for i in range(n)]
    for op, a, b in gates:
        if op == "and":
            v.append(v[a] & v[b])
        elif op == "or":
            v.append(v[a] | v[b])
        elif op == "not":
            v.append(1 - v[a])
        else:
            raise ValueError(op)
    return v


def verify_circuit(n, gates, out_wire, T):
    for x in range(1 << n):
        v = eval_circuit(n, gates, x)
        if v[out_wire] != ((T >> x) & 1):
            return False
    return all(
        (a < n + k and (op == "not" or b < n + k))
        for k, (op, a, b) in enumerate(gates)
    )


def monotone_boundary_rows(n, T):
    """Minimal 1-inputs + maximal 0-inputs of a monotone function (iff for monotone circuits!)."""
    N = 1 << n
    min1 = [
        x for x in range(N)
        if ((T >> x) & 1)
        and all(not ((T >> (x ^ (1 << i))) & 1) for i in range(n) if (x & (1 << i)))
    ]
    max0 = [
        x for x in range(N)
        if not ((T >> x) & 1)
        and all(((T >> (x | (1 << i))) & 1) for i in range(n) if not (x & (1 << i)))
    ]
    return min1 + max0


def add_amo_sinz(cls, lits, new_var):
    """Sinz sequential counter encoding for at-most-one(lits) in 3*|lits| clauses."""
    m = len(lits)
    if m <= 1:
        return
    if m <= 4:
        for i in range(m):
            for j in range(i + 1, m):
                cls.append([-lits[i], -lits[j]])
        return
    s = [new_var() for _ in range(m - 1)]
    cls.append([-lits[0], s[0]])
    for i in range(1, m - 1):
        cls.append([-lits[i], s[i]])
        cls.append([-s[i - 1], s[i]])
        cls.append([-lits[i], -s[i - 1]])
    cls.append([-lits[m - 1], -s[m - 2]])


def build_sat_cnf(n, T, S, use_not=True, sym=False, fix_last=True, rows=None):
    """Factorized KKY encoding: O(g * R) clauses per gate instead of O(g^2 * R).

    For gate k (wire g = n + k):
      - selA[k][a] (a in 0..g-1), exactly one true -> inA[t, k] = val[t, a]
      - selB[k][b] (b in 0..g-1), exactly one true -> inB[t, k] = val[t, b]
      - op vars: isOr[k] (and isNot[k] if use_not). When binary, a < b enforced via prefix OR.
    """
    if rows is None:
        rows = list(range(1 << n))
    R = len(rows)
    bits = [(T >> x) & 1 for x in rows]
    nv = 0

    def new():
        nonlocal nv
        nv += 1
        return nv

    cls = []
    val = {(t, n + k): new() for t in range(R) for k in range(S)}
    inA = {(t, k): new() for t in range(R) for k in range(S)}
    inB = {(t, k): new() for t in range(R) for k in range(S)}

    def lit(t, w, pos=True):
        if w < n:
            return (((rows[t] >> w) & 1) == 1) == pos
        return val[t, w] if pos else -val[t, w]

    def add(guard, lits):
        out = list(guard)
        for l in lits:
            if l is True:
                return
            if l is False:
                continue
            out.append(l)
        cls.append(out)

    selA = []
    selB = []
    isOr = []
    isNot = []

    for k in range(S):
        g = n + k
        sA = [new() for _ in range(g)]
        sB = [new() for _ in range(g)]
        selA.append(sA)
        selB.append(sB)
        o_or = new()
        isOr.append(o_or)
        o_not = new() if use_not else None
        isNot.append(o_not)

        # Exactly one input A
        cls.append(list(sA))
        add_amo_sinz(cls, sA, new)
        # Exactly one input B (for binary gates; when isNot is true we still pick a dummy b or tie b=0)
        cls.append(list(sB))
        add_amo_sinz(cls, sB, new)
        if use_not:
            # Avoid redundant (isNot && isOr)
            cls.append([-o_not, -o_or])
            # When NOT, fix b = 0 to remove dummy B symmetry
            cls.append([-o_not, sB[0]])

        # Enforce a < b whenever gate is binary (removes commutative symmetry a <-> b and a == b!)
        # Prefix variable pA[j] = OR_{a <= j} sA[a]: if sB[b] and binary, then pA[b-1] must be true (so a < b).
        if g >= 2:
            pA = [sA[0]]
            for j in range(1, g):
                pj = new()
                cls.append([-pA[j - 1], pj])
                cls.append([-sA[j], pj])
                cls.append([-pj, pA[j - 1], sA[j]])
                pA.append(pj)
            if use_not:
                cls.append([o_not, -sB[0]])
                for b in range(1, g):
                    cls.append([o_not, -sB[b], pA[b - 1]])
            else:
                cls.append([-sB[0]])
                for b in range(1, g):
                    cls.append([-sB[b], pA[b - 1]])

        # Wire input muxing: O(g * R) clauses!
        for a in range(g):
            sa = sA[a]
            sb = sB[a]
            for t in range(R):
                add([-sa], [-inA[t, k], lit(t, a)])
                add([-sa], [inA[t, k], lit(t, a, False)])
                add([-sb], [-inB[t, k], lit(t, a)])
                add([-sb], [inB[t, k], lit(t, a, False)])

        # Gate semantics: O(R) clauses!
        for t in range(R):
            x = val[t, g]
            ia = inA[t, k]
            ib = inB[t, k]
            if use_not:
                # AND: !o_not & !o_or
                cls.append([o_not, o_or, -x, ia])
                cls.append([o_not, o_or, -x, ib])
                cls.append([o_not, o_or, x, -ia, -ib])
                # OR: !o_not & o_or
                cls.append([o_not, -o_or, x, -ia])
                cls.append([o_not, -o_or, x, -ib])
                cls.append([o_not, -o_or, -x, ia, ib])
                # NOT: o_not
                cls.append([-o_not, x, ia])
                cls.append([-o_not, -x, -ia])
            else:
                # AND: !o_or
                cls.append([o_or, -x, ia])
                cls.append([o_or, -x, ib])
                cls.append([o_or, x, -ia, -ib])
                # OR: o_or
                cls.append([-o_or, x, -ia])
                cls.append([-o_or, x, -ib])
                cls.append([-o_or, -x, ia, ib])

    if fix_last:
        # Every non-output gate must be read by at least one later gate
        for k in range(S - 1):
            g = n + k
            readers = []
            for j in range(k + 1, S):
                readers.append(selA[j][g])
                readers.append(selB[j][g])
            cls.append(readers)
        g_last = n + S - 1
        for t in range(R):
            cls.append([val[t, g_last] if bits[t] else -val[t, g_last]])
        outs = None
    else:
        outs = {n + k: new() for k in range(S)}
        cls.append(list(outs.values()))
        for w, s in outs.items():
            for t in range(R):
                cls.append([-s, val[t, w] if bits[t] else -val[t, w]])
    return nv, cls, (selA, selB, isOr, isNot), outs


def solve_sat(n, T, S, use_not=True, sym=False, fix_last=True, rows=None, cadical=None, timeout=60, seed=0, extra_flags=None):
    if S == 0:
        for i in range(n):
            if verify_circuit(n, [], i, T):
                return ([], i), 10
        return None, 20
    nv, cls, (selA, selB, isOr, isNot), outs = build_sat_cnf(
        n, T, S, use_not=use_not, sym=sym, fix_last=fix_last, rows=rows
    )
    model_pos = None

    if cadical:
        with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False) as f:
            f.write(f"p cnf {nv} {len(cls)}\n")
            f.writelines(" ".join(map(str, c)) + " 0\n" for c in cls)
            cnf_path = f.name
        try:
            cmd = [cadical, "-t", str(int(timeout))]
            if seed:
                cmd.append(f"--seed={seed}")
            if extra_flags:
                cmd.extend(extra_flags)
            cmd.append(cnf_path)
            r = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                timeout=timeout + 15,
            )
            if r.returncode != 10:
                return None, r.returncode  # 20=UNSAT, 0=TIMEOUT
            model_pos = set()
            for line in r.stdout.splitlines():
                if line.startswith("v "):
                    for tok in line.split()[1:]:
                        v = int(tok)
                        if v > 0:
                            model_pos.add(v)
        finally:
            if os.path.exists(cnf_path):
                os.unlink(cnf_path)
    else:
        try:
            from pysat.solvers import Cadical153
        except ImportError:
            raise RuntimeError("No CaDiCaL binary found (pass --cadical or set CADICAL) and pysat is not installed")
        s = Cadical153(bootstrap_with=cls)
        if not s.solve():
            return None, 20
        model_pos = set(v for v in s.get_model() if v > 0)

    gates = []
    for k in range(S):
        a = next(i for i, v in enumerate(selA[k]) if v in model_pos)
        if use_not and isNot[k] in model_pos:
            gates.append(("not", a, a))
        else:
            b = next(i for i, v in enumerate(selB[k]) if v in model_pos)
            op = "or" if isOr[k] in model_pos else "and"
            gates.append((op, a, b))
    out_w = (n + S - 1) if fix_last else next(w for w, v in outs.items() if v in model_pos)
    if not verify_circuit(n, gates, out_w, T):
        raise RuntimeError("Decoded SAT circuit failed verification!")
    return (gates, out_w), 10


def synthesize_witness(n, T, S, mono_kind, cadical=None, timeout=60):
    """Find an {AND, OR, NOT} circuit of size S for (n, T). Returns ((gates, out_w), status_code)."""
    full_mask = (1 << (1 << n)) - 1
    if mono_kind == "antimono" and S >= 1:
        # Fast path: monotone circuit of size S-1 for ~T on boundary rows only, then 1 final NOT!
        T_neg = T ^ full_mask
        brows = monotone_boundary_rows(n, T_neg)
        # Try 3 diverse seeds/presets (--sat helps hard synthesis instances!)
        for seed, t_lim, fl in [(0, min(timeout, 25), []), (1, min(timeout, 35), ["--sat"]), (2, timeout, ["--sat", "--walk=true"])]:
            res, rc = solve_sat(n, T_neg, S - 1, use_not=False, sym=False, fix_last=True,
                                rows=brows, cadical=cadical, timeout=t_lim, seed=seed, extra_flags=fl)
            if res is not None:
                gates, out_w = res
                gates = list(gates) + [("not", out_w, out_w)]
                out_w = n + S - 1
                assert verify_circuit(n, gates, out_w, T)
                return (gates, out_w), 10
            if rc == 20:  # provably UNSAT for monotone ~T at size S-1
                break
        else:
            # All monotone seeds timed out -> don't falsely treat as UNSAT!
            return None, 0
    elif mono_kind == "mono":
        brows = monotone_boundary_rows(n, T)
        for seed, t_lim, fl in [(0, min(timeout, 25), []), (1, min(timeout, 35), ["--sat"]), (2, timeout, ["--sat", "--walk=true"])]:
            res, rc = solve_sat(n, T, S, use_not=False, sym=False, fix_last=True,
                                rows=brows, cadical=cadical, timeout=t_lim, seed=seed, extra_flags=fl)
            if res is not None:
                return res, 10
            if rc == 20:
                break
        else:
            return None, 0
    # General fallback with NOT gates (only if monotone was provably UNSAT or general function)
    res, rc = solve_sat(n, T, S, use_not=True, sym=False, fix_last=True,
                        cadical=cadical, timeout=timeout)
    if res is not None:
        return res, 10
    return None, rc


# ---------------------------------------------------------------------------
# LowerBin DAG solver wrapper
# ---------------------------------------------------------------------------

def run_exact_dag(n, T, target_lb=None, node_limit=8000, sub_limit=2000):
    bin_path = ensure_exact_dag()
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json_path = f.name
    try:
        cmd = [
            bin_path, str(n), hex(T),
            "--node-limit", str(node_limit),
            "--sub-limit", str(sub_limit),
            "--json-out", json_path,
        ]
        if target_lb is not None:
            cmd.extend(["--target-lb", str(target_lb)])
        r = subprocess.run(cmd, capture_output=True, text=True)
        if r.returncode == 0 and os.path.isfile(json_path) and os.path.getsize(json_path) > 0:
            return "PROVED", json.load(open(json_path, encoding="utf-8")), r.stdout.strip()
        if r.returncode == 10:
            return "FOUND_CIRCUIT", None, r.stdout.strip()
        return "LIMIT", None, r.stdout.strip()
    finally:
        if os.path.exists(json_path):
            os.unlink(json_path)


# ---------------------------------------------------------------------------
# Lean 4 proof emitter
# ---------------------------------------------------------------------------

def bit_len(x):
    return max(1, x.bit_length())


def pack_words_u32(val):
    if val == 0:
        return [0]
    ws = []
    while val > 0:
        ws.append(val & 0xFFFFFFFF)
        val >>= 32
    return ws


class NumPacker:
    """Emit Lean Nat definitions using <= 32-bit hex literals (zero numerals > 20 digits)."""

    def __init__(self):
        self.defs = []
        self.cache = {}
        self.counter = 0

    def expr(self, val):
        if val < (1 << 32):
            return hex(val)
        if val in self.cache:
            return self.cache[val]
        words = pack_words_u32(val)
        if len(words) <= 64:
            name = f"packedNum_{self.counter}"
            self.counter += 1
            wlist = ", ".join(hex(w) for w in words)
            self.defs.append(
                f"set_option maxRecDepth 10000 in\n"
                f"def {name} : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [{wlist}])"
            )
            self.cache[val] = name
            return name
        # Split into 64-word (2048-bit) chunks to avoid deep elaboration recursion
        chunk_names = []
        for i in range(0, len(words), 64):
            sub = words[i:i + 64]
            cname = f"packedNum_{self.counter}"
            self.counter += 1
            wlist = ", ".join(hex(w) for w in sub)
            self.defs.append(
                f"set_option maxRecDepth 10000 in\n"
                f"def {cname} : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [{wlist}])"
            )
            chunk_names.append(cname)
        name = f"packedNum_{self.counter}"
        self.counter += 1
        clist = ", ".join(chunk_names)
        self.defs.append(
            f"set_option maxRecDepth 10000 in\n"
            f"def {name} : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [{clist}])"
        )
        self.cache[val] = name
        return name


def pack_forest(forest):
    if not forest:
        return 0, 1, 1
    max_p = max(p for p, _ in forest)
    max_t = max(t for _, t in forest)
    pBits = bit_len(max_p)
    tBits = bit_len(max_t)
    w = pBits + tBits
    data = 0
    for i, (p, t) in enumerate(forest):
        code = (p << tBits) | t
        data |= code << (i * w)
    return data, pBits, tBits


def pack_links(links):
    flat = []
    index_entries = []
    max_sz = 0
    for bucket in links:
        off = len(flat)
        sz = len(bucket)
        if sz > max_sz:
            max_sz = sz
        index_entries.append((off, sz))
        flat.extend(bucket)
    if not flat:
        return 0, 0, 1, 1, 1, 1, 1
    max_off = max(off for off, _ in index_entries)
    sizeBits = bit_len(max_sz)
    offBits = bit_len(max_off)
    idxW = sizeBits + offBits
    idx_data = 0
    for p, (off, sz) in enumerate(index_entries):
        entry = (off << sizeBits) | sz
        idx_data |= entry << (p * idxW)

    max_tok = max(t for t, _ in flat)
    max_dest = max(d for _, d in flat)
    tokBits = bit_len(max_tok)
    destBits = bit_len(max_dest)
    w = tokBits + destBits
    link_data = 0
    for m, (tok, dest) in enumerate(flat):
        code = (dest << tokBits) | tok
        link_data |= code << (m * w)
    steps = max(1, max_sz.bit_length() + 1)
    return idx_data, link_data, idxW, sizeBits, tokBits, destBits, steps


def emit_block_join_tree(sid, n_blocks, block_lo_hi, check_expr):
    """Emit balanced binary tree of block_join proofs for 0..count."""
    if n_blocks == 0:
        return f"theorem nc_{sid} : ∀ k, 0 ≤ k → k < 0 → ({check_expr}) k = true := by omega"
    lines = []
    leaves = []
    for bi, (lo, hi) in enumerate(block_lo_hi):
        lines.append(
            f"set_option maxHeartbeats 0 in\n"
            f"theorem nb_{sid}_{bi} : treeBlockF {lo} {hi} ({check_expr}) = true := by decide +kernel"
        )
        leaves.append((lo, hi, f"(fun _ h1 h2 => treeBlockF_at nb_{sid}_{bi} h1 h2)"))
    # Linear / balanced join
    cur_lo, cur_hi, cur_term = leaves[0]
    for bi in range(1, len(leaves)):
        nlo, nhi, nterm = leaves[bi]
        jname = f"nj_{sid}_{bi}"
        lines.append(
            f"theorem {jname} : ∀ k, {cur_lo} ≤ k → k < {nhi} → ({check_expr}) k = true := "
            f"block_join {cur_term} {nterm}"
        )
        cur_hi = nhi
        cur_term = jname
    lines.append(
        f"theorem nc_{sid} : ∀ k, 0 ≤ k → k < {cur_hi} → ({check_expr}) k = true := {cur_term}"
    )
    return "\n".join(lines)


def emit_lean(name, full_name, stmt, n, T, k, gates, out_wire, cert, non_mono_pair):
    N = 1 << n
    full_mask = (1 << N) - 1
    packer = NumPacker()

    raw_vars = []
    root_stock = []
    for i in range(n):
        w = 0
        for x in range(N):
            if (x >> i) & 1:
                w |= 1 << x
        raw_vars.append(w)
        iv = full_mask ^ w
        root_stock.append(w if w < iv else iv)

    raw_vars_exprs = [packer.expr(w) for w in raw_vars]
    root_stock_exprs = [packer.expr(w) for w in root_stock]
    target_expr = packer.expr(T)
    rcases_rfl = " | ".join(["rfl"] * n)

    header = f"""import PEqualNP.Defs

namespace PEqualNP.Outside.{name}

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 2 ^ {N} - 1
"""

    bridge1 = f"""
theorem fullMask_eq : fullMask = 2 ^ {N} - 1 := by decide

theorem fullMask_bit {{k : Nat}} (hk : k < {N}) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {{k : Nat}} (hk : k < {N}) :
    stepBool (w.map (evalBit k)) g = (w ++ [actionWord w g]).map (evalBit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hcap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hcap
  have hfm := fullMask_bit hk
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [stepBool, List.map_cons, List.map_nil, readBit, List.map_append, actionWord,
      GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq,
      Bool.and_true, Bool.or_false, evalBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.zero_testBit, hfm, Bool.true_xor]
"""

    bridge2 = f"""
theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {{k : Nat}} (hk : k < {N}) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

set_option maxHeartbeats 0 in
theorem rawVars_ofFn (x : Fin {n} → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin {n}, if x i then 2 ^ (i : Nat) else 0)) := by
  revert x
  decide +kernel

set_option maxHeartbeats 0 in
theorem sum_bits_n (m : Nat) (hm : m < {N}) :
    (∑ i : Fin {n}, if m.testBit i.val then 2 ^ (i : Nat) else 0) = m := by
  revert m
  decide +kernel
"""

    if non_mono_pair is not None:
        x0_nat, x1_nat = non_mono_pair
        ending_bridge = f"""
theorem necessary_not (C : Circuit) (hfan : FanInTwo C)
    (hzero : C.eval (List.ofFn (fun i : Fin {n} => ({x0_nat} : Nat).testBit i.val)) = true)
    (hone : C.eval (List.ofFn (fun i : Fin {n} => ({x1_nat} : Nat).testBit i.val)) = false) :
    ∃ g ∈ C.gates, g.op = GateOp.not := by
  classical
  by_contra hn
  have hm : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := by
    intro g hg
    have hop := (hfan g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with ha | ho | hnot
    · exact Or.inl ha
    · exact Or.inr ho
    · exact (hn ⟨g, hg, hnot⟩).elim
  have hi : List.Forall₂ BoolImp (List.ofFn (fun i : Fin {n} => ({x0_nat} : Nat).testBit i.val))
      (List.ofFn (fun i : Fin {n} => ({x1_nat} : Nat).testBit i.val)) := by decide +kernel
  have hr := related_get (related_fold C.gates hm hi) C.output
  change BoolImp (C.eval (List.ofFn (fun i : Fin {n} => ({x0_nat} : Nat).testBit i.val)))
    (C.eval (List.ofFn (fun i : Fin {n} => ({x1_nat} : Nat).testBit i.val))) at hr
  have ht := hr hzero
  rw [hone] at ht
  cases ht

theorem size_from_lowerBin_not (target k : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) k)
    (hz : target.testBit {x0_nat} = true) (ho : target.testBit {x1_nat} = false) :
    ∀ s : Nat, HasCircuitSize {n} (fun x : Fin {n} → Bool =>
      Nat.testBit target (∑ i : Fin {n}, if x i then 2 ^ (i : Nat) else 0)) s → k + 1 ≤ s := by
  intro s ⟨C, hfan, hsize, hC⟩
  have hx0 : (∑ i : Fin {n}, if ({x0_nat} : Nat).testBit i.val then 2 ^ (i : Nat) else 0) = {x0_nat} :=
    sum_bits_n {x0_nat} (by omega)
  have hx1 : (∑ i : Fin {n}, if ({x1_nat} : Nat).testBit i.val then 2 ^ (i : Nat) else 0) = {x1_nat} :=
    sum_bits_n {x1_nat} (by omega)
  have hzero : C.eval (List.ofFn (fun i : Fin {n} => ({x0_nat} : Nat).testBit i.val)) = target.testBit {x0_nat} := by
    have h1 := hC (fun i : Fin {n} => ({x0_nat} : Nat).testBit i.val)
    dsimp only at h1
    rwa [hx0] at h1
  have hone : C.eval (List.ofFn (fun i : Fin {n} => ({x1_nat} : Nat).testBit i.val)) = target.testBit {x1_nat} := by
    have h1 := hC (fun i : Fin {n} => ({x1_nat} : Nat).testBit i.val)
    dsimp only at h1
    rwa [hx1] at h1
  obtain ⟨g, hgm, hgop⟩ := necessary_not C hfan (hzero.trans hz) (hone.trans ho)
  have hshort : binaryCost C.gates < C.gates.length :=
    (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, hgm, by simp [isBinary, hgop]⟩
  have hleg : ∀ g ∈ C.gates, legal g := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    exact ⟨hop, hlen⟩
  obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
  set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
  have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < {N}
    · have hfm := fullMask_bit hk
      simp only [Nat.testBit_and, hfm, Bool.and_true]
      let x : Fin {n} → Bool := fun i => k.testBit i.val
      have hxidx : (∑ i : Fin {n}, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_n k hk
      have h1 := hC x
      dsimp only at h1
      rw [hxidx, rawVars_ofFn x, hxidx] at h1
      change (C.gates.foldl stepBool (rawVars.map (evalBit k))).getD C.output false = target.testBit k at h1
      rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
      exact h1
    · have hfm0 : fullMask.testBit k = false := by
        rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
      simp [Nat.testBit_and, hfm0]
  have hout_avail : Avail (vs ++ rootStock) (canon fullMask target) := by
    rw [← canon_land fullMask target, ← hout_eq, canon_land]
    by_cases hi : C.output < finalW.length
    · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
  have hge := hlow vs hvbd hout_avail
  have hcsz : C.size = C.gates.length := rfl
  omega
"""
    else:
        ending_bridge = f"""
theorem size_from_lowerBin (target k : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) k) :
    ∀ s : Nat, HasCircuitSize {n} (fun x : Fin {n} → Bool =>
      Nat.testBit target (∑ i : Fin {n}, if x i then 2 ^ (i : Nat) else 0)) s → k ≤ s := by
  intro s ⟨C, hfan, hsize, hC⟩
  have hshort : binaryCost C.gates ≤ C.gates.length := List.length_filter_le isBinary C.gates
  have hleg : ∀ g ∈ C.gates, legal g := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    exact ⟨hop, hlen⟩
  obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
  set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
  have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < {N}
    · have hfm := fullMask_bit hk
      simp only [Nat.testBit_and, hfm, Bool.and_true]
      let x : Fin {n} → Bool := fun i => k.testBit i.val
      have hxidx : (∑ i : Fin {n}, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_n k hk
      have h1 := hC x
      dsimp only at h1
      rw [hxidx, rawVars_ofFn x, hxidx] at h1
      change (C.gates.foldl stepBool (rawVars.map (evalBit k))).getD C.output false = target.testBit k at h1
      rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
      exact h1
    · have hfm0 : fullMask.testBit k = false := by
        rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
      simp [Nat.testBit_and, hfm0]
  have hout_avail : Avail (vs ++ rootStock) (canon fullMask target) := by
    rw [← canon_land fullMask target, ← hout_eq, canon_land]
    by_cases hi : C.output < finalW.length
    · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
  have hge := hlow vs hvbd hout_avail
  have hcsz : C.size = C.gates.length := rfl
  omega
"""

    # Build subcube certificates
    sub_by_id = {sc["id"]: sc for sc in cert["subcubes"]}
    cert_sections = []
    for sc in cert["subcubes"]:
        sid = sc["id"]
        mask_val = int(sc["mask"], 16)
        goal_val = int(sc["goal"], 16)
        stock_vals = [int(w, 16) for w in sc["stock"]]
        bds = sc["bds"]
        fuel = sc["fuel"]
        lb = sc["lb"]
        forest = sc["forest"]
        links = sc["links"]
        count = len(forest)

        m_expr = packer.expr(mask_val)
        s_exprs = [packer.expr(w) for w in stock_vals]
        g_expr = packer.expr(goal_val)

        f_data, pBits, tBits = pack_forest(forest)
        f_data_expr = packer.expr(f_data)

        idx_data, link_data, idxW, sizeBits, tokBits, destBits, steps = pack_links(links)
        idx_expr = packer.expr(idx_data)
        link_expr = packer.expr(link_data)

        sec = []
        sec.append(f"def m_{sid} : Nat := {m_expr}")
        sec.append(f"def s_{sid} : List Nat := [{', '.join(s_exprs)}]")
        sec.append(f"def g_{sid} : Nat := {g_expr}")
        if not bds:
            sec.append(f"def bds_{sid} : List (Nat × List Nat × Nat × Nat) := []")
            sec.append(f"theorem kn_{sid} : KnownBin bds_{sid} := by intro b hb; simp [bds_{sid}] at hb")
            sec.append(f"theorem sub_{sid} : ∀ b ∈ bds_{sid}, m_{sid} &&& b.1 = b.1 := by intro b hb; simp [bds_{sid}] at hb")
            sec.append(f"theorem gl_{sid} : ∀ b ∈ bds_{sid}, canon b.1 g_{sid} = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_{sid}] at hb")
        else:
            bds_list = ", ".join(f"(m_{b}, s_{b}, {sub_by_id[b]['lb']}, g_{b})" for b in bds)
            rfls = " | ".join(["rfl"] * len(bds))
            sec.append(f"def bds_{sid} : List (Nat × List Nat × Nat × Nat) := [{bds_list}]")
            kn_lines = [f"theorem kn_{sid} : KnownBin bds_{sid} := by",
                        f"  intro b hb; simp only [bds_{sid}, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with {rfls}"]
            for b in bds:
                kn_lines.append(f"  · exact lb_{b}")
            sec.append("\n".join(kn_lines))
            comb = ";" if len(bds) == 1 else "<;>"
            sec.append(f"theorem sub_{sid} : ∀ b ∈ bds_{sid}, m_{sid} &&& b.1 = b.1 := by\n  intro b hb; simp only [bds_{sid}, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with {rfls} {comb} decide +kernel")
            sec.append(f"theorem gl_{sid} : ∀ b ∈ bds_{sid}, canon b.1 g_{sid} = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by\n  intro b hb; simp only [bds_{sid}, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with {rfls} {comb} decide +kernel")

        sec.append(f"set_option maxRecDepth 10000 in\ndef f_{sid} : Nat → Nat × Nat := unpackForestF {f_data_expr} {pBits} {tBits}")
        sec.append(f"set_option maxRecDepth 10000 in\ndef l_{sid} : Nat → Nat → Option Nat := unpackLinksF {idx_expr} {link_expr} {idxW} {sizeBits} {tokBits} {destBits} {steps}")
        sec.append(f"set_option maxHeartbeats 0 in\ntheorem rc_{sid} : dagCheckRootsF m_{sid} g_{sid} bds_{sid} (dagRefF {count} (dagTraceF m_{sid} s_{sid} {fuel} f_{sid}) l_{sid} 0) s_{sid} {fuel} = true := by decide +kernel")

        check_expr = f"dagCheckNodeF m_{sid} g_{sid} bds_{sid} {count} (dagTraceF m_{sid} s_{sid} {fuel} f_{sid}) l_{sid}"
        blocks = [(i, min(i + 16, count)) for i in range(0, count, 16)]
        sec.append(emit_block_join_tree(sid, len(blocks), blocks, check_expr))
        sec.append(f"theorem lb_{sid} : LowerBin m_{sid} s_{sid} g_{sid} {lb} :=\n  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_{sid} sub_{sid} gl_{sid} rc_{sid} nc_{sid}")
        cert_sections.append("\n".join(sec))

    root_id = cert["root_id"]
    root_lb = cert["lb"]

    # Format witness gates
    wg_str = ", ".join(
        f"⟨.{op}, [{a}]⟩" if op == "not" else f"⟨.{op}, [{a}, {b}]⟩"
        for op, a, b in gates
    )

    if non_mono_pair is not None:
        lower_call = (
            f"PEqualNP.Outside.{name}.size_from_lowerBin_not "
            f"PEqualNP.Outside.{name}.targetTable {root_lb} "
            f"PEqualNP.Outside.{name}.root_lb (by decide +kernel) (by decide +kernel)"
        )
    else:
        lower_call = (
            f"PEqualNP.Outside.{name}.size_from_lowerBin "
            f"PEqualNP.Outside.{name}.targetTable {root_lb} "
            f"PEqualNP.Outside.{name}.root_lb"
        )

    packed_defs_block = "\n".join(packer.defs)
    raw_vars_block = f"""
def rawVars : List Nat :=
  [{', '.join(raw_vars_exprs)}]

def rootStock : List Nat :=
  [{', '.join(root_stock_exprs)}]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with {rcases_rfl} <;> exact Or.inr (by decide)
"""

    tail = f"""
def targetTable : Nat := {target_expr}

{chr(10).join(cert_sections)}

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) {root_lb} := by
  exact lb_{root_id}

def wg : List Gate := [{wg_str}]
def witness : Circuit := ⟨wg, {out_wire}⟩
theorem witness_fan : FanInTwo witness := by simp [FanInTwo, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin {n} → Bool, witness.eval (List.ofFn x) = targetTable.testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.{name}

theorem {full_name} : {stmt} := by
  constructor
  · exact ⟨PEqualNP.Outside.{name}.witness, PEqualNP.Outside.{name}.witness_fan, by decide +kernel, PEqualNP.Outside.{name}.witness_eval⟩
  · exact {lower_call}
"""

    full_src = "\n".join([
        header,
        exact_template.PART1,
        bridge1,
        packed_defs_block,
        raw_vars_block,
        exact_template.PART2,
        bridge2,
        exact_template.PART3,
        ending_bridge,
        exact_template.PART4,
        tail,
    ])
    return full_src


# ---------------------------------------------------------------------------
# End-to-end solver
# ---------------------------------------------------------------------------

def compile_circuit_hist(n, T, hist, max_size):
    """Compile exact_dag's modulo-NOT binary history directly into an {AND, OR, NOT} circuit
    of size <= max_size (0 or 1 NOT gate), avoiding SAT entirely when exact_dag finds a witness."""
    if not hist or len(hist) > max_size:
        return None
    mask = (1 << (1 << n)) - 1
    var_tts = [sum(1 << r for r in range(1 << n) if (r >> i) & 1) for i in range(n)]
    steps = [(int(w, 16), int(a, 16), int(b, 16)) for (w, a, b) in hist]

    def dfs(idx, gates, avail, not_left):
        if idx == len(steps):
            if T in avail and len(gates) <= max_size:
                if len(gates) == max_size:
                    return gates, avail[T]
            negT = (~T) & mask
            if negT in avail and not_left >= 1 and len(gates) + 1 == max_size:
                g2 = gates + [("not", avail[negT], avail[negT])]
                return g2, n + len(g2) - 1
            return None

        w, a, b = steps[idx]
        # Find available exact truth tables matching a/~a and b/~b
        na, nb = (~a) & mask, (~b) & mask
        cands_a = [v for v in (a, na) if v in avail]
        cands_b = [v for v in (b, nb) if v in avail]
        if not cands_a or not cands_b:
            return None
        targets = (w, (~w) & mask)
        for va in cands_a:
            ia = avail[va]
            for vb in cands_b:
                ib = avail[vb]
                # Try 0-NOT ops first: va & vb, va | vb
                for op, vz in (("and", va & vb), ("or", va | vb)):
                    if vz in targets:
                        g2 = gates + [(op, ia, ib)]
                        av2 = dict(avail)
                        av2[vz] = n + len(g2) - 1
                        res = dfs(idx + 1, g2, av2, not_left)
                        if res is not None:
                            return res
                # Try 1-NOT ops if budget allows: (~va)&vb, (~va)|vb, va&(~vb), va|(~vb)
                if not_left >= 1:
                    nva, nvb = (~va) & mask, (~vb) & mask
                    for neg_idx, neg_v, other_idx, other_v in ((ia, nva, ib, vb), (ib, nvb, ia, va)):
                        for op, vz in (("and", neg_v & other_v), ("or", neg_v | other_v)):
                            if vz in targets:
                                not_wire = n + len(gates)
                                g2 = gates + [("not", neg_idx, neg_idx), (op, not_wire, other_idx)]
                                av2 = dict(avail)
                                av2[neg_v] = not_wire
                                av2[vz] = not_wire + 1
                                res = dfs(idx + 1, g2, av2, not_left - 1)
                                if res is not None:
                                    return res
        return None

    init_avail = {var_tts[i]: i for i in range(n)}
    res = dfs(0, [], init_avail, max_size - len(steps))
    if res is not None:
        gates, out_w = res
        if len(gates) == max_size and verify_circuit(n, gates, out_w, T):
            return gates, out_w
    return None


def solve_exact(n, T, fixed_k=None, value_max=16, cadical=None, node_limit=8000, sub_limit=2000, sat_timeout=60):
    mono_kind, non_mono_pair = classify_table(n, T)
    is_non_mono = non_mono_pair is not None

    if fixed_k is not None:
        k = fixed_k
        tgt_lb = (k - 1) if is_non_mono else k
        st, cert, msg = run_exact_dag(n, T, target_lb=tgt_lb, node_limit=node_limit, sub_limit=sub_limit)
        if st != "PROVED":
            return None, f"LowerBin({tgt_lb}) failed: {st} ({msg})"
        wit = compile_circuit_hist(n, T, cert.get("circuit_hist"), k) if cert else None
        sat_rc = 10 if wit is not None else -1
        if wit is None:
            wit, sat_rc = synthesize_witness(n, T, k, mono_kind, cadical=cadical, timeout=sat_timeout)
        if wit is None:
            return None, f"Witness synthesis at k={k} failed (rc={sat_rc})"
        gates, out_w = wit
        return {"k": k, "gates": gates, "out_wire": out_w, "cert": cert, "non_mono_pair": non_mono_pair, "mono_kind": mono_kind}, msg

    # Auto-discover exact k!
    # Step 1: fast LowerBin discovery without target_lb
    st, cert, msg = run_exact_dag(n, T, target_lb=None, node_limit=node_limit, sub_limit=sub_limit)
    if st != "PROVED" or cert is None:
        return None, f"Initial exact_dag failed: {st} ({msg})"
    lb0 = cert["lb"]
    k_start = lb0 + (1 if is_non_mono else 0)

    # Step 2: try instant direct decode from exact_dag circuit_hist, then SAT at k_start
    wit = compile_circuit_hist(n, T, cert.get("circuit_hist"), k_start)
    sat_rc = 10 if wit is not None else -1
    if wit is None:
        wit, sat_rc = synthesize_witness(n, T, k_start, mono_kind, cadical=cadical, timeout=sat_timeout)
    if wit is not None:
        gates, out_w = wit
        return {"k": k_start, "gates": gates, "out_wire": out_w, "cert": cert, "non_mono_pair": non_mono_pair, "mono_kind": mono_kind}, msg
    if sat_rc == 0:
        return None, f"Witness synthesis at k={k_start} timed out (lower bound {lb0} proved)"

    # Step 3: k_start was provably UNSAT -> search upward for minimal witness k, then prove LowerBin with higher budget
    for k_try in range(k_start + 1, value_max + 1):
        wit, sat_rc = synthesize_witness(n, T, k_try, mono_kind, cadical=cadical, timeout=sat_timeout)
        if wit is not None:
            gates, out_w = wit
            tgt_lb = (k_try - 1) if is_non_mono else k_try
            st2, cert2, msg2 = run_exact_dag(n, T, target_lb=tgt_lb, node_limit=node_limit * 4, sub_limit=sub_limit * 3)
            if st2 != "PROVED" or cert2 is None:
                return None, f"Found witness k={k_try} but LowerBin({tgt_lb}) failed: {st2} ({msg2})"
            return {"k": k_try, "gates": gates, "out_wire": out_w, "cert": cert2, "non_mono_pair": non_mono_pair, "mono_kind": mono_kind}, msg2
        if sat_rc == 0:
            return None, f"Witness synthesis at k={k_try} timed out"
    return None, f"No witness found in [{k_start}, {value_max}]"


def check_guard_hygiene(lean_src, stmt):
    errors = []
    bs = lean_src.encode("utf-8")
    if len(bs) > 512 * 1024:
        errors.append(f"file too large: {len(bs)} > 524288")
    if "sorry" in lean_src:
        errors.append("contains sorry")
    if "native_decide" in lean_src:
        errors.append("contains native_decide")
    if '"' in lean_src:
        errors.append("contains double quote")
    # Check no numeral > 20 digits outside the final theorem statement
    body = lean_src[:lean_src.rfind(stmt)]
    big_nums = re.findall(r"\b\d{21,}\b", body)
    if big_nums:
        errors.append(f"numeral > 20 digits in body: {big_nums[0][:25]}...")
    return errors


def main():
    ap = argparse.ArgumentParser(description="Generate Lean 4 exact circuit size proofs (V_meta_*__k*)")
    ap.add_argument("--parse", help="Parse a skeleton .lean or value row .json and print JSON")
    ap.add_argument("--skeleton", help="Skeleton .lean file with fixed k")
    ap.add_argument("--row-json", help="Desk row JSON (or .pnp/<id>.json) for a value unit")
    ap.add_argument("--table", nargs=2, metavar=("N", "T"), help="Direct (n, T) table mode")
    ap.add_argument("--k", type=int, default=None, help="Fixed k for --table mode")
    ap.add_argument("--name", default="V_meta_test__k0", help="Short theorem name for --table mode")
    ap.add_argument("--out", help="Output .lean file path")
    ap.add_argument("--out-dir", help="Output directory (for --row-json, writes V_<gap>__k<k>.lean)")
    ap.add_argument("--meta-out", help="Output metadata JSON path")
    ap.add_argument("--points", type=int, default=None, help="Override points in meta JSON")
    ap.add_argument("--cadical", help="Path to CaDiCaL binary")
    ap.add_argument("--node-limit", type=int, default=6000)
    ap.add_argument("--sub-limit", type=int, default=1500)
    ap.add_argument("--sat-timeout", type=int, default=90)
    args = ap.parse_args()

    if args.parse:
        p = args.parse
        try:
            info = parse_row_json(p) if p.endswith(".json") else parse_skeleton_file(p)
            out = {k: (str(v) if k == "T" else v) for k, v in info.items() if k not in ("stmt", "template")}
            print(json.dumps(out))
            sys.exit(0 if info.get("supported") else 1)
        except Exception as e:
            print(json.dumps({"supported": False, "error": str(e)}))
            sys.exit(1)

    cadical = find_cadical(args.cadical)
    t0 = time.time()

    if args.skeleton:
        info = parse_skeleton_file(args.skeleton)
        res, msg = solve_exact(
            info["n"], info["T"], fixed_k=info["k"], cadical=cadical,
            node_limit=args.node_limit, sub_limit=args.sub_limit, sat_timeout=args.sat_timeout,
        )
        if res is None:
            print(f"FAIL: {msg}", file=sys.stderr)
            sys.exit(1)
        lean_src = emit_lean(
            info["name"], info["full_name"], info["stmt"],
            info["n"], info["T"], res["k"], res["gates"], res["out_wire"],
            res["cert"], res["non_mono_pair"],
        )
        stmt_check = info["stmt"]
        meta = {"name": info["name"], "k": res["k"], "n": info["n"], "mono_kind": res["mono_kind"],
                "bytes": len(lean_src.encode("utf-8")), "elapsed_s": round(time.time() - t0, 2), "dag": msg}
        out_path = args.out
    elif args.row_json:
        info = parse_row_json(args.row_json)
        res, msg = solve_exact(
            info["n"], info["T"], fixed_k=None, value_max=info["value_max"], cadical=cadical,
            node_limit=args.node_limit, sub_limit=args.sub_limit, sat_timeout=args.sat_timeout,
        )
        if res is None:
            print(f"FAIL: {msg}", file=sys.stderr)
            sys.exit(1)
        k = res["k"]
        gid = info["unit"]
        # V_<gap>__k<k> with '-' -> '_' and leading L_ -> V_
        v_short = "V_" + gid.removeprefix("L-").replace("-", "_") + f"__k{k}"
        full_name = f"PEqualNP.Outside.{v_short}"
        stmt = "(" + str(k).join(info["template"].split(VALUE_TOKEN)) + ")"
        lean_src = emit_lean(
            v_short, full_name, stmt,
            info["n"], info["T"], k, res["gates"], res["out_wire"],
            res["cert"], res["non_mono_pair"],
        )
        stmt_check = stmt
        rel_file = f"lean/PEqualNP/Outside/{v_short}.lean"
        out_path = args.out or (os.path.join(args.out_dir, f"{v_short}.lean") if args.out_dir else None)
        meta = {
            "unit": gid,
            "points": args.points if args.points is not None else info["points"],
            "file": rel_file,
            "module": full_name,
            "kind": "value",
            "value_k": k,
            "n": info["n"],
            "mono_kind": res["mono_kind"],
            "bytes": len(lean_src.encode("utf-8")),
            "elapsed_s": round(time.time() - t0, 2),
            "dag": msg,
        }
    elif args.table:
        n = int(args.table[0])
        T = int(args.table[1], 0)
        res, msg = solve_exact(
            n, T, fixed_k=args.k, cadical=cadical,
            node_limit=args.node_limit, sub_limit=args.sub_limit, sat_timeout=args.sat_timeout,
        )
        if res is None:
            print(f"FAIL: {msg}", file=sys.stderr)
            sys.exit(1)
        k = res["k"]
        short_name = args.name if args.k is not None else re.sub(r"__k\d+$", f"__k{k}", args.name)
        full_name = f"PEqualNP.Outside.{short_name}"
        stmt = (
            f"PEqualNP.MetaComplexity.HasCircuitSize {n} "
            f"(fun x : Fin {n} → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) {k} ∧\n"
            f"  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize {n} "
            f"(fun x : Fin {n} → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → {k} ≤ t"
        )
        lean_src = emit_lean(
            short_name, full_name, stmt,
            n, T, k, res["gates"], res["out_wire"],
            res["cert"], res["non_mono_pair"],
        )
        stmt_check = stmt
        out_path = args.out
        meta = {"name": short_name, "k": k, "n": n, "mono_kind": res["mono_kind"],
                "bytes": len(lean_src.encode("utf-8")), "elapsed_s": round(time.time() - t0, 2), "dag": msg}
    else:
        ap.error("Specify --parse, --skeleton, --row-json, or --table")

    errs = check_guard_hygiene(lean_src, stmt_check)
    if errs:
        print(f"HYGIENE FAIL: {errs}", file=sys.stderr)
        sys.exit(2)

    if out_path:
        os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
        with open(out_path, "w", encoding="utf-8", newline="\n") as f:
            f.write(lean_src)
    else:
        sys.stdout.write(lean_src)

    if args.meta_out:
        os.makedirs(os.path.dirname(os.path.abspath(args.meta_out)), exist_ok=True)
        with open(args.meta_out, "w", encoding="utf-8") as f:
            json.dump(meta, f, indent=2)
    print(json.dumps(meta), file=sys.stderr)


if __name__ == "__main__":
    main()
