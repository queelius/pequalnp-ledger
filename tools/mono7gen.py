#!/usr/bin/env python3
"""Proof generator for the 7-input (and 6-input) monotone 'NOT saves nothing' family
(L_meta_114xxx / L_meta_115xxx).

Theorem shape:
  ∀ s : ℕ, HasCircuitSize 7 f s →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = f x

Method:
  1. Parse the 7-input (or 6-input) truth table from the skeleton `.lean` file.
  2. Certify a FreeAIG binary-gate lower bound `LB <= binaryCount(C)` via recursive
     gate elimination (`oneCofactorLower` / `twoCofactorsLower`) + 64-pair `BitVec 128`
     kernel live-set search (`ofSearchReject`) over 3..6-variable leaves (`mono7_solver.py`).
  3. Synthesize a monotone witness circuit of size `M <= LB + 1` via minterm+maxterm
     parallel CaDiCaL portfolio (`mono7_solver.py`).
  4. Emit one self-contained, comment-free Lean 4 proof (~45-55 KB) whose theorem
     statement is byte-identical to the skeleton.

CLI:
  mono7gen.py <skeleton.lean> [-o <out.lean>] [--threads N] [--timeout SEC]
              [--cadical PATH] [--analyze-only] [--check-only]
"""
import argparse
import concurrent.futures
import json
import os
import re
import sys
import threading
import time

# Allow running directly as a script from any working directory
_THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if _THIS_DIR not in sys.path:
    sys.path.insert(0, _THIS_DIR)

import mono7_solver as solver
from mono7_template import KERNEL_BODY
try:
    import mono7_dag as dag_backend
except ImportError:
    dag_backend = None


def _eval_nat_expr(expr):
    """Safely evaluate a Lean Nat literal expression like `1234`, `0xabc`, or `(hi * 2 ^ 64 + lo)`."""
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        # Check matching parens
        depth = 0
        matched = True
        for i, c in enumerate(s):
            if c == "(":
                depth += 1
            elif c == ")":
                depth -= 1
                if depth == 0 and i != len(s) - 1:
                    matched = False
                    break
        if matched:
            s = s[1:-1].strip()
        else:
            break
    # Plain decimal or hex
    if re.fullmatch(r"0[xX][0-9a-fA-F]+", s):
        return int(s, 16)
    if re.fullmatch(r"[0-9]+", s):
        return int(s, 10)
    # Pattern: A * 2 ^ K + B
    m = re.fullmatch(r"(.+?)\s*\*\s*2\s*\^\s*(\d+)\s*\+\s*(.+)", s)
    if m:
        return (_eval_nat_expr(m.group(1)) << int(m.group(2))) + _eval_nat_expr(m.group(3))
    raise ValueError(f"Unsupported Nat expression in truth table: {expr!r}")


def parse_skeleton(text):
    """Parse a 7-input (or 6-input) monotone 'NOT saves nothing' skeleton `.lean` file.

    Returns a dict with:
      name: str (e.g. 'L_meta_114759')
      n: int (6 or 7)
      T: int (truth table bitmask)
      target_body: str (exact Lean body of `fun x : Fin n → Bool => ...`)
      head: str (imports / prefix before theorem)
      stmt: str (exact theorem header up to `:=`)
    or None if the file does not match this family (including negated/refute twins).
    """
    m_thm = re.search(r"theorem\s+PEqualNP\.Outside\.([A-Za-z0-9_]+)\s*:", text)
    if not m_thm:
        return None
    name = m_thm.group(1)
    idx_thm = m_thm.start()
    head = text[:idx_thm]

    # Locate `:= by` or `:=` at end of theorem statement
    tail = text[idx_thm:]
    m_assign = re.search(r":=\s*(?:by\b|sorry\b)", tail)
    if not m_assign:
        # Fallback to last `:=`
        pos = tail.rfind(":=")
        if pos < 0:
            return None
        stmt = tail[:pos]
    else:
        stmt = tail[: m_assign.start()]

    # Reject negated/refute statements
    after_colon = stmt.split(":", 1)[1].lstrip()
    if after_colon.startswith("¬") or after_colon.startswith("(¬"):
        return None
    if "Monotone2 C ∧ C.size ≤ s" not in stmt:
        return None

    # Extract n and the function body inside HasCircuitSize n (fun x : Fin n → Bool => ...) s
    m_hc = re.search(
        r"PEqualNP\.MetaComplexity\.HasCircuitSize\s+(\d+)\s*"
        r"\(\s*fun\s+x\s*:\s*Fin\s+\1\s*→\s*Bool\s*=>\s*(.+?)\)\s+s\s*→",
        stmt,
        re.S,
    )
    if not m_hc:
        return None
    n = int(m_hc.group(1))
    if n not in (6, 7):
        return None
    target_body = m_hc.group(2).strip()

    # Extract truth table integer from `Nat.testBit <expr> (...)` or `(<expr> : ℕ).testBit (...)`
    m_tb1 = re.match(
        r"Nat\.testBit\s+(.+?)\s+\((?:∑\s+i\s*:\s*Fin\s+\d+.*?|PEqualNP\.MetaComplexity\.tableIndex\s+x)\)$",
        target_body,
        re.S,
    )
    m_tb2 = re.match(
        r"\((.+?)\s*:\s*ℕ\)\.testBit\s+\((?:∑\s+i\s*:\s*Fin\s+\d+.*?|PEqualNP\.MetaComplexity\.tableIndex\s+x)\)$",
        target_body,
        re.S,
    )
    if m_tb1:
        t_expr = m_tb1.group(1).strip()
    elif m_tb2:
        t_expr = m_tb2.group(1).strip()
    else:
        return None

    try:
        T = _eval_nat_expr(t_expr)
    except ValueError:
        return None

    if not solver.is_monotone(n, T):
        return None

    return {
        "name": name,
        "n": n,
        "T": T,
        "target_body": target_body,
        "head": head,
        "stmt": stmt,
    }


def _fmt_word(hex_str):
    v = int(hex_str, 16)
    hi = (v >> 64) & 0xFFFFFFFFFFFFFFFF
    lo = v & 0xFFFFFFFFFFFFFFFF
    return f"(0x{hi:016x}#64 ++ 0x{lo:016x}#64 : W)"


def _gate_list(gates):
    return ", ".join(f"⟨.{op}, [{a}, {b}]⟩" for op, a, b in gates)


def emit_lean(parsed, lb_data, witness):
    """Emit a complete, self-contained, comment-free Lean 4 proof file."""
    name = parsed["name"]
    n = parsed["n"]
    target_body = parsed["target_body"]
    M = witness["size"]
    LB = lb_data["lb"]
    assert M <= LB + 1, f"Witness size {M} exceeds LB + 1 ({LB + 1})"

    lines = []
    head = parsed["head"].strip()
    if head:
        lines.append(head)
        lines.append("")
    else:
        lines.append("import PEqualNP.Defs")
        lines.append("")

    lines.append(f"namespace PEqualNP.Outside.{name}")
    lines.append("")
    lines.append(KERNEL_BODY.rstrip())
    lines.append("")
    lines.append(f"def target (x : Fin {n} → Bool) : Bool :=")
    lines.append(f"  {target_body}")
    lines.append("")
    lines.append("def f_0 := target")
    lines.append("")

    # Walk the proof tree in post-order for lemmas, pre-order for function defs
    node_defs = []
    node_lemmas = []
    counter = [0]

    def assign_ids(nd):
        my_id = counter[0]
        counter[0] += 1
        nd["_id"] = my_id
        if nd["kind"] in ("drop", "one"):
            c0 = nd["c0"]
            cid = assign_ids(c0)
            bstr = "true" if nd["val"] else "false"
            node_defs.append(f"def f_{cid} := FreeAIG.cofactorAt f_{my_id} {nd['pin']} {bstr}")
        elif nd["kind"] == "two":
            c0, c1 = nd["c0"], nd["c1"]
            c0id = assign_ids(c0)
            c1id = assign_ids(c1)
            node_defs.append(f"def f_{c0id} := FreeAIG.cofactorAt f_{my_id} {nd['pin']} false")
            node_defs.append(f"def f_{c1id} := FreeAIG.cofactorAt f_{my_id} {nd['pin']} true")
        return my_id

    def emit_node_lemmas(nd):
        my_id = nd["_id"]
        kind = nd["kind"]
        m = nd["m"]
        nd_n = nd["n"]

        if kind == "leaf":
            ws = ",\n   ".join(_fmt_word(w) for w in nd["words"])
            node_lemmas.append(f"def rows_{my_id} : List W :=")
            node_lemmas.append(f"  [{ws}]")
            node_lemmas.append("")
            node_lemmas.append("set_option maxRecDepth 1000000 in")
            node_lemmas.append("set_option maxHeartbeats 0 in")
            node_lemmas.append(f"theorem reject_{my_id} : search {m - 1} rows_{my_id} = false := by")
            node_lemmas.append("  decide +kernel")
            node_lemmas.append("")
            node_lemmas.append("set_option maxRecDepth 100000 in")
            node_lemmas.append("set_option maxHeartbeats 0 in")
            node_lemmas.append(
                f"theorem sample_{my_id} : ∀ j : Fin 128, f_{my_id} (testRow rows_{my_id} j) = (~~~goal)[j.val] := by"
            )
            node_lemmas.append("  decide +kernel")
            node_lemmas.append("")
            node_lemmas.append(
                f"theorem lb_{my_id} {{q : ℕ}} (h : FreeAIG.Has FreeAIG.Inputs q f_{my_id}) : {m} ≤ q :="
            )
            node_lemmas.append(
                f"  ofSearchReject rows_{my_id} rfl (by decide) reject_{my_id} sample_{my_id} h"
            )
            node_lemmas.append("")
        elif kind == "drop":
            emit_node_lemmas(nd["c0"])
            cid = nd["c0"]["_id"]
            bstr = "true" if nd["val"] else "false"
            node_lemmas.append(
                f"theorem lb_{my_id} {{q : ℕ}} (h : FreeAIG.Has FreeAIG.Inputs q f_{my_id}) : {m} ≤ q :="
            )
            node_lemmas.append(f"  lb_{cid} (h.cofactorAt {nd['pin']} {bstr})")
            node_lemmas.append("")
        elif kind == "one":
            emit_node_lemmas(nd["c0"])
            cid = nd["c0"]["_id"]
            bstr = "true" if nd["val"] else "false"
            node_lemmas.append("set_option maxRecDepth 100000 in")
            node_lemmas.append("set_option maxHeartbeats 0 in")
            node_lemmas.append(
                f"theorem dep_{my_id} : ∃ x : Fin {nd_n - 1} → Bool, "
                f"FreeAIG.cofactorAt f_{my_id} {nd['pin']} false x ≠ "
                f"FreeAIG.cofactorAt f_{my_id} {nd['pin']} true x :="
            )
            node_lemmas.append(f"  ⟨fun i => ({nd['dep']} : ℕ).testBit i.val, by decide +kernel⟩")
            node_lemmas.append("")
            node_lemmas.append(
                f"theorem lb_{my_id} {{q : ℕ}} (h : FreeAIG.Has FreeAIG.Inputs q f_{my_id}) : {m} ≤ q :="
            )
            node_lemmas.append(
                f"  FreeAIG.oneCofactorLower (b := {bstr}) (m := {m - 1}) (by decide) dep_{my_id} (fun h' => lb_{cid} h') h"
            )
            node_lemmas.append("")
        elif kind == "two":
            emit_node_lemmas(nd["c0"])
            emit_node_lemmas(nd["c1"])
            c0id = nd["c0"]["_id"]
            c1id = nd["c1"]["_id"]
            node_lemmas.append("set_option maxRecDepth 100000 in")
            node_lemmas.append("set_option maxHeartbeats 0 in")
            node_lemmas.append(
                f"theorem dep_{my_id} : ∃ x : Fin {nd_n - 1} → Bool, "
                f"FreeAIG.cofactorAt f_{my_id} {nd['pin']} false x ≠ "
                f"FreeAIG.cofactorAt f_{my_id} {nd['pin']} true x :="
            )
            node_lemmas.append(f"  ⟨fun i => ({nd['dep']} : ℕ).testBit i.val, by decide +kernel⟩")
            node_lemmas.append("")
            node_lemmas.append(
                f"theorem lb_{my_id} {{q : ℕ}} (h : FreeAIG.Has FreeAIG.Inputs q f_{my_id}) : {m} ≤ q :="
            )
            node_lemmas.append(
                f"  FreeAIG.twoCofactorsLower (m := {m - 2}) (by decide) dep_{my_id} "
                f"(fun v {{q'}} h' => by cases v; exact lb_{c0id} h'; exact lb_{c1id} h') h"
            )
            node_lemmas.append("")

    # Build a deep copy so we don't mutate caller's dict
    proof_tree = json.loads(json.dumps(lb_data["proof"]))
    # Assign f_i defs in parent-before-child order!
    def emit_defs_preorder(nd):
        my_id = nd["_id"]
        if nd["kind"] in ("drop", "one"):
            cid = nd["c0"]["_id"]
            bstr = "true" if nd["val"] else "false"
            lines.append(f"def f_{cid} := FreeAIG.cofactorAt f_{my_id} {nd['pin']} {bstr}")
            emit_defs_preorder(nd["c0"])
        elif nd["kind"] == "two":
            c0id = nd["c0"]["_id"]
            c1id = nd["c1"]["_id"]
            lines.append(f"def f_{c0id} := FreeAIG.cofactorAt f_{my_id} {nd['pin']} false")
            emit_defs_preorder(nd["c0"])
            lines.append(f"def f_{c1id} := FreeAIG.cofactorAt f_{my_id} {nd['pin']} true")
            emit_defs_preorder(nd["c1"])

    assign_ids(proof_tree)
    emit_defs_preorder(proof_tree)
    lines.append("")
    emit_node_lemmas(proof_tree)
    lines.extend(node_lemmas)

    gl = _gate_list(witness["gates"])
    lines.append(f"def witness : Circuit := ⟨[{gl}], {witness['output']}⟩")
    lines.append("")
    lines.append("theorem witness_basis : Monotone2 witness := by simp [Monotone2, witness]")
    lines.append("")
    lines.append("set_option maxRecDepth 100000 in")
    lines.append("set_option maxHeartbeats 0 in")
    lines.append(f"theorem witness_eval : ∀ x : Fin {n} → Bool, witness.eval (List.ofFn x) = target x := by")
    lines.append("  decide +kernel")
    lines.append("")
    lines.append(f"theorem solve (s : ℕ) (h : HasCircuitSize {n} target s) :")
    lines.append(
        f"    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s ∧ ∀ x : Fin {n} → Bool, D.eval (List.ofFn x) = target x := by"
    )
    lines.append("  classical")
    lines.append("  obtain ⟨C, legal, sz, eval⟩ := h")
    lines.append("  by_cases mono : Monotone2 C")
    lines.append("  · exact ⟨C, mono, sz, eval⟩")
    lines.append("  have hn : ∃ g ∈ C.gates, g.op = GateOp.not := by")
    lines.append("    by_contra! h")
    lines.append("    apply mono")
    lines.append("    intro g hg")
    lines.append("    have hop : g.op = GateOp.and ∨ g.op = GateOp.or := by")
    lines.append("      simpa [h g hg] using (legal g hg).1")
    lines.append("    exact ⟨hop, (legal g hg).2⟩")
    lines.append(f"  have net := FreeAIG.circuitAIG (n := {n}) C (by simpa [FanInTwo] using legal)")
    lines.append("  rw [funext eval] at net")
    lines.append("  have lb := lb_0 net")
    lines.append("  have discount := FreeAIG.notDiscount hn")
    lines.append("  have hs : C.gates.length ≤ s := sz")
    lines.append(f"  have hws : witness.size = {M} := rfl")
    lines.append("  refine ⟨witness, witness_basis, ?_, witness_eval⟩")
    lines.append("  omega")
    lines.append("")
    lines.append(f"end PEqualNP.Outside.{name}")
    lines.append("")
    lines.append(parsed["stmt"].rstrip() + " := by")
    lines.append(f"  exact PEqualNP.Outside.{name}.solve")
    lines.append("")

    return "\n".join(lines)


def solve_unit(parsed, threads=8, timeout=90.0, cadical_path=None, budget=15_000):
    """Find both lower-bound certificate `LB` and monotone witness of size `M <= LB + 1`.

    Returns (lb_data, witness, stats_dict) or (None, None, stats_dict) on failure.
    """
    n = parsed["n"]
    T = parsed["T"]
    t0 = time.time()

    # Step 1: Fast lower-bound scan (typically <0.2s)
    fast_lb = solver.find_fast_lower_bound(n, T, lo=(6 if n == 6 else 7), hi=(11 if n == 6 else 12))
    t_fast = time.time() - t0
    if fast_lb is None:
        return None, None, {"status": "no_lb", "elapsed": round(t_fast, 2)}

    cur_lb = fast_lb
    cur_B = cur_lb["lb"]

    # Step 2: Interleave upgrading LB -> cur_B + 1 with synthesizing monotone witness of size cur_B + 1.
    # Remember: if witness of size <= cur_B + 1 exists, we are IMMEDIATELY DONE!
    while True:
        rem = timeout - (time.time() - t0)
        if rem <= 1.0:
            return None, None, {
                "status": "timeout",
                "best_lb": cur_B,
                "elapsed": round(time.time() - t0, 2),
            }

        # Run witness synthesis at S = cur_B + 1 in parallel with trying to upgrade LB to cur_B + 1!
        sat_threads = max(1, threads - 1)
        stop_up = threading.Event()
        stop_sat = threading.Event()
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            f_up = pool.submit(
                solver.prove_lower_bound,
                n,
                T,
                cur_B + 1,
                6,
                budget,
                20,
                min(rem, 40.0),
                stop_up,
            )
            f_sat = pool.submit(
                solver.synthesize_monotone,
                n,
                T,
                cur_B + 1,
                sat_threads,
                min(rem, 40.0),
                cadical_path,
                stop_sat,
            )

            sat_res = None
            up_res = None
            done_set = set()
            while len(done_set) < 2:
                done, _ = concurrent.futures.wait(
                    [f for f in (f_up, f_sat) if f not in done_set],
                    timeout=0.1,
                    return_when=concurrent.futures.FIRST_COMPLETED,
                )
                for f in done:
                    done_set.add(f)
                    if f is f_sat:
                        sat_res = f.result()
                        if isinstance(sat_res, dict):
                            stop_up.set()
                            return cur_lb, sat_res, {
                                "status": "ok",
                                "lb": cur_B,
                                "M": sat_res["size"],
                                "total_tree": cur_lb["total_tree"],
                                "elapsed": round(time.time() - t0, 2),
                            }
                    elif f is f_up:
                        up_res = f.result()
                        if up_res is not None:
                            # Upgraded LB! Cancel S = cur_B + 1 SAT search and move up immediately!
                            stop_sat.set()
                            cur_lb = up_res
                            cur_B = cur_lb["lb"]

            if isinstance(sat_res, dict):
                return cur_lb, sat_res, {
                    "status": "ok",
                    "lb": cur_lb["lb"],
                    "M": sat_res["size"],
                    "total_tree": cur_lb["total_tree"],
                    "elapsed": round(time.time() - t0, 2),
                }
            if up_res is not None:
                continue
            reason = "unsat_at_lb_plus_1" if sat_res == "UNSAT" else "sat_timeout_and_lb_stuck"
            return None, None, {
                "status": reason,
                "best_lb": cur_B,
                "elapsed": round(time.time() - t0, 2),
            }


def solve_tier2_dag(parsed, threads=8, timeout=90.0, cadical_path=None, node_limit=8000, sub_limit=1500):
    """Tier-2 exact_dag LowerBin + minterm/maxterm CaDiCaL portfolio solver.

    If the max-LB DAG produces a Lean file > 512 KiB (or huge node count),
    automatically retries with `target_lb = lb - 1` and witness size `lb`
    which is typically 5x-10x smaller and faster in Lean!
    """
    if dag_backend is None:
        return None, None, {"status": "no_dag_backend"}
    n = parsed["n"]
    T = parsed["T"]
    t0 = time.time()
    lb, cert, msg = dag_backend.run_dag_lb(
        n, T, target_lb=None, node_limit=node_limit, sub_limit=sub_limit, timeout=min(timeout, 30.0)
    )
    if lb is None or cert is None:
        return None, None, {"status": "dag_failed", "msg": msg, "elapsed": round(time.time() - t0, 2)}

    # If cert at `lb` is non-trivial (>1200 nodes -> slow in Lean or risks >512 KiB),
    # try `lb - 1` with witness size `lb` first! When M = lb exists, the DAG shrinks 10x-20x
    # (e.g. 2700 nodes / >900s Lean -> 185 nodes / ~25s Lean).
    tot_nodes = sum(len(sc["forest"]) for sc in cert["subcubes"])
    candidates = [(lb, cert, msg)]
    if tot_nodes > 1200 and lb >= 8:
        lb_lo, cert_lo, msg_lo = dag_backend.run_dag_lb(
            n, T, target_lb=lb - 1, node_limit=node_limit, sub_limit=sub_limit, timeout=15.0
        )
        if lb_lo is not None and cert_lo is not None:
            candidates = [(lb_lo, cert_lo, msg_lo), (lb, cert, msg)]

    last_err = None
    for idx_c, (cur_lb, cur_cert, cur_msg) in enumerate(candidates):
        rem = max(5.0, timeout - (time.time() - t0))
        sat_cap = min(60.0, rem * 0.55) if (len(candidates) > 1 and idx_c == 0 and cur_lb < lb) else 90.0
        wit = solver.synthesize_monotone(n, T, cur_lb + 1, threads=threads, timeout=min(rem, sat_cap), cadical_path=cadical_path)
        if isinstance(wit, dict):
            code = dag_backend.emit_dag_lean(parsed, cur_cert, wit)
            if len(code.encode("utf-8")) <= 524288:
                return cur_cert, wit, {
                    "status": "ok",
                    "tier": 2,
                    "lb": cur_lb,
                    "M": wit["size"],
                    "dag": cur_msg,
                    "elapsed": round(time.time() - t0, 2),
                }
            last_err = f"too_large ({len(code.encode('utf-8'))} bytes)"
        else:
            last_err = "dag_wit_unsat" if wit == "UNSAT" else "dag_wit_timeout"
    return None, None, {
        "status": last_err or "dag_failed",
        "tier": 2,
        "lb": lb,
        "dag": msg,
        "elapsed": round(time.time() - t0, 2),
    }


def main():
    ap = argparse.ArgumentParser(description="7-input (and 6-input) monotone 'NOT saves nothing' Lean proof generator")
    ap.add_argument("skeleton", help="Path to skeleton .lean file")
    ap.add_argument("-o", "--output", help="Output .lean file path (default: stdout)")
    ap.add_argument("--threads", type=int, default=8, help="Parallel threads for CaDiCaL portfolio (default: 8)")
    ap.add_argument("--timeout", type=float, default=90.0, help="Total solve timeout in seconds (default: 90)")
    ap.add_argument("--budget", type=int, default=15_000, help="Max Lean kernel search tree nodes per leaf for Tier 1 (default: 15000)")
    ap.add_argument("--tier", choices=["auto", "1", "2"], default="auto", help="Solver tier: auto (Tier 1 then Tier 2 exact_dag), 1 (FreeAIG only), 2 (exact_dag only)")
    ap.add_argument("--node-limit", type=int, default=8000, help="Root node limit for Tier-2 exact_dag (default: 8000)")
    ap.add_argument("--sub-limit", type=int, default=1500, help="Subcube node limit for Tier-2 exact_dag (default: 1500)")
    ap.add_argument("--cadical", default=None, help="Path to CaDiCaL binary")
    ap.add_argument("--check-only", action="store_true", help="Only check if skeleton matches mono7/mono6 family (exit 0=match, 2=no)")
    ap.add_argument("--analyze-only", action="store_true", help="Print lower-bound + witness JSON without emitting Lean")
    args = ap.parse_args()

    text = open(args.skeleton, "r", encoding="utf-8").read()
    parsed = parse_skeleton(text)
    if parsed is None:
        print(json.dumps({"status": "unsupported"}), file=sys.stderr)
        sys.exit(2)

    if args.check_only:
        print(json.dumps({"status": "supported", "name": parsed["name"], "n": parsed["n"], "T": str(parsed["T"])}))
        sys.exit(0)

    t_start = time.time()
    lean_code = None
    stats = None

    if args.tier in ("auto", "1"):
        t1_budget_time = min(args.timeout, 35.0) if (args.tier == "auto" and dag_backend is not None) else args.timeout
        lb_data, witness, stats = solve_unit(
            parsed,
            threads=args.threads,
            timeout=t1_budget_time,
            cadical_path=args.cadical,
            budget=args.budget,
        )
        if lb_data is not None and witness is not None:
            stats["tier"] = 1
            if args.analyze_only:
                print(json.dumps({"stats": stats, "lb": lb_data, "witness": witness}))
                sys.exit(0)
            lean_code = emit_lean(parsed, lb_data, witness)

    if lean_code is None and args.tier in ("auto", "2") and dag_backend is not None:
        rem = max(10.0, args.timeout - (time.time() - t_start))
        cert, witness, stats = solve_tier2_dag(
            parsed,
            threads=args.threads,
            timeout=rem,
            cadical_path=args.cadical,
            node_limit=args.node_limit,
            sub_limit=args.sub_limit,
        )
        if cert is not None and witness is not None:
            if args.analyze_only:
                print(json.dumps({"stats": stats, "witness": witness}))
                sys.exit(0)
            lean_code = dag_backend.emit_dag_lean(parsed, cert, witness)

    if lean_code is None:
        print(json.dumps(stats or {"status": "failed"}), file=sys.stderr)
        sys.exit(1)

    stats["bytes"] = len(lean_code.encode("utf-8"))
    stats["lines"] = lean_code.count("\n")
    if stats["bytes"] > 524288:
        stats["status"] = "too_large"
        print(json.dumps(stats), file=sys.stderr)
        sys.exit(1)
    print(json.dumps(stats), file=sys.stderr)

    if args.output:
        with open(args.output, "w", encoding="utf-8", newline="\n") as f:
            f.write(lean_code)
    else:
        sys.stdout.write(lean_code)


if __name__ == "__main__":
    main()
