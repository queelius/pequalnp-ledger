"""Multi-output exact synthesis over AND/OR (fan-in 2) and NOT (fan-in 1), and the Lean emitter for
the "Tables A and B on n inputs: one circuit of at most S gates has a wire for each" units.

SAT question: is there a circuit of exactly S gates in which, for each table T_m, some gate wire
computes T_m (bit x of T_m = value on input x, x_v = bit v of x, as in tableIndex)?

Pruning (prune=True, for UNSAT proofs only) that keeps "some circuit of size <= S exists": no gate is constant or repeats an earlier
wire's table (remove it, redirect readers), and every gate is read later or is an output.

Usage:
  multi.py N S T1 T2 [...] [--min]               find a circuit of size S (with --min: shrink while SAT)
  multi.py --emit SKELETON NAME CIRCUIT_JSON    write the Lean proof for the skeleton's statement
  multi.py --auto SKELETON NAME                 detect the unit's shape, solve, write the Lean file
  multi.py --from-model SKELETON NAME MAP MODEL decode an external solver's model, check it, write the file
"""
import itertools
import json
import sys


def side_rows(side):
    """Inputs of the one-row-one-column promise: wire u (row u) and wire side + v (column v)."""
    return [(1 << u) | (1 << (side + v)) for u in range(side) for v in range(side)]


def side_table(side, M):
    """Target bit per side_rows entry: bit side*u + v of M (as in Nat.testBit M (side*i+j))."""
    return [(M >> (side * u + v)) & 1 for u in range(side) for v in range(side)]


def build(n, tables, S, use_not=True, prune=False, rows=None, sym=False):
    """tables: ints (bit x = value on input x, all 2^n rows), or with rows=[x...], lists of 0/1."""
    rows = list(range(1 << n)) if rows is None else rows
    if rows is not None and tables and isinstance(tables[0], int) and len(rows) != 1 << n:
        raise ValueError("with explicit rows give each table as a list of 0/1")
    tables = [[(T >> x) & 1 for x in rows] if isinstance(T, int) else T for T in tables]
    R = len(rows)
    nv = 0

    def new():
        nonlocal nv
        nv += 1
        return nv

    cls = []
    val = {(t, n + k): new() for t in range(R) for k in range(S)}

    def lit(t, w, pos=True):
        if w < n:
            return ((rows[t] >> w) & 1 == 1) == pos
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

    sel = []
    for k in range(S):
        g = n + k
        ch = {}
        for a, b in itertools.combinations(range(g), 2):
            for op in ("and", "or"):
                ch[op, a, b] = new()
        if use_not:
            for a in range(g):
                ch["not", a, a] = new()
        sel.append(ch)
        cls.append(list(ch.values()))
        for (op, a, b), s in ch.items():
            for t in range(R):
                x = val[t, g]
                if op == "and":
                    add([-s], [-x, lit(t, a)])
                    add([-s], [-x, lit(t, b)])
                    add([-s], [x, lit(t, a, False), lit(t, b, False)])
                elif op == "or":
                    add([-s], [x, lit(t, a, False)])
                    add([-s], [x, lit(t, b, False)])
                    add([-s], [-x, lit(t, a), lit(t, b)])
                else:
                    add([-s], [x, lit(t, a)])
                    add([-s], [-x, lit(t, a, False)])

    if sym:  # adjacent independent gates appear in lexicographic order of their input pairs
        pv = []
        for ch in sel:
            groups = {}
            for (op, a, b), v in ch.items():
                groups.setdefault((a, b), []).append(v)
            pv.append({}); 
            for ab, vs in groups.items():
                if len(vs) == 1:
                    pv[-1][ab] = vs[0]
                else:
                    y = new()
                    for v in vs:
                        cls.append([-v, y])
                    cls.append([-y] + vs)
                    pv[-1][ab] = y
        for k in range(S - 1):
            g = n + k
            for ab, x in pv[k].items():
                for cd, y in pv[k + 1].items():
                    if g not in cd and cd < ab:
                        cls.append([-x, -y])

    outs = []
    for T in tables:
        o = {n + k: new() for k in range(S)}
        outs.append(o)
        cls.append(list(o.values()))
        for w, s in o.items():
            for t in range(R):
                cls.append([-s, val[t, w] if T[t] else -val[t, w]])

    if not prune:  # pruning only helps refute a size; it blocks padding a smaller witness
        return cls, sel, outs
    for k in range(S):
        w = n + k
        readers = [s for j in range(k + 1, S) for (op, a, b), s in sel[j].items() if w in (a, b)]
        cls.append(readers + [o[w] for o in outs])

    for k in range(S):
        g = n + k
        col = [val[t, g] for t in range(R)]
        cls.append(col)
        cls.append([-x for x in col])
        for w in range(g):
            d = []
            for t in range(R):
                y = new()
                d.append(y)
                x = val[t, g]
                if w < n:
                    cls.append([-y, -x] if (rows[t] >> w) & 1 else [-y, x])
                else:
                    z = val[t, w]
                    cls.append([-y, x, z])
                    cls.append([-y, -x, -z])
            cls.append(d)
    return cls, sel, outs


def evaluate(n, gates, x):
    v = [(x >> i) & 1 for i in range(n)]
    for op, a, b in gates:
        v.append(v[a] & v[b] if op == "and" else v[a] | v[b] if op == "or" else 1 - v[a])
    return v


def check(n, gates, outputs, tables, rows=None):
    rows = list(range(1 << n)) if rows is None else rows
    tables = [[(T >> x) & 1 for x in rows] if isinstance(T, int) else T for T in tables]
    for t, x in enumerate(rows):
        v = evaluate(n, gates, x)
        if any(v[o] != T[t] for o, T in zip(outputs, tables)):
            return False
    return all(w < n + k for k, (op, a, b) in enumerate(gates) for w in (a, b))


def solve(n, tables, S, use_not=True, rows=None, sym=False):
    from pysat.solvers import Cadical153
    cls, sel, outs = build(n, tables, S, use_not=use_not, rows=rows, sym=sym)
    s = Cadical153(bootstrap_with=cls)
    if not s.solve():
        return None
    m = set(l for l in s.get_model() if l > 0)
    gates = [next(key for key, v in ch.items() if v in m) for ch in sel]
    outputs = [next(w for w, v in o.items() if v in m) for o in outs]
    assert check(n, gates, outputs, tables, rows)
    return {"n": n, "tables": tables, "gates": gates, "outputs": outputs}


def emit(skeleton, name, circ):
    sk = open(skeleton).read()
    i = sk.index(f"theorem PEqualNP.Outside.{name} ")
    head = sk[:i]
    stmt = sk[i:sk.rindex(":= by")]
    n = circ["n"]
    gl = gate_list(circ["gates"]).replace("⟩, ⟨", "⟩,\n  ⟨")
    i0, j0 = circ["outputs"]
    out = head
    out += f"namespace PEqualNP.Outside.{name}\n\nopen PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity\n\n"
    out += f"def witness : Circuit := ⟨[\n  {gl}], 0⟩\n\n"
    out += f"""lemma earlier : ∀ (k : ℕ) (g : Gate), witness.gates[k]? = some g →
    ∀ x ∈ g.inputs, x < {n} + k := by
  have check : ∀ k : Fin witness.gates.length,
      (witness.gates[k.val]).inputs.all (fun x => decide (x < {n} + k.val)) = true := by
    decide +kernel
  intro k g h
  have bound : k < witness.gates.length := by
    by_contra outside
    rw [List.getElem?_eq_none (Nat.le_of_not_gt outside)] at h
    contradiction
  rw [List.getElem?_eq_getElem bound] at h
  have eq : witness.gates[k] = g := Option.some.inj h
  subst g
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp (check ⟨k, bound⟩) x hx)

end PEqualNP.Outside.{name}

"""
    out += stmt + f""":= by
  open PEqualNP.Outside.{name} PEqualNP.MetaComplexity in
  refine ⟨witness, by simp [FanInTwo, witness], by decide, earlier,
    {i0}, {j0}, by decide, by decide, ?_, ?_⟩ <;> decide +kernel
"""
    return out


def statement(skeleton, name):
    sk = open(skeleton).read()
    i = sk.index(f"theorem PEqualNP.Outside.{name} ")
    return sk[:i], sk[i:sk.rindex(":= by")]


def gate_list(gates):
    return ", ".join(f"⟨.{op}, [{a}]⟩" if op == "not" else f"⟨.{op}, [{a}, {b}]⟩" for op, a, b in gates)


def _parse_nat_expr(expr):
    """Parse a plain decimal Nat literal or `A * 2 ^ E + B` expression."""
    import re
    s = expr.strip()
    if s.isdigit():
        return int(s)
    m = re.fullmatch(r"(\d+)\s*\*\s*2\s*\^\s*(\d+)\s*\+\s*(\d+)", s)
    if m:
        return int(m.group(1)) * (1 << int(m.group(2))) + int(m.group(3))
    return None


def parse_value(gap):
    """Parse a desk value-unit gap dict (from .pnp/<id>.json or /desk/row)."""
    import re
    if not isinstance(gap, dict) or gap.get("kind") != "value":
        return None
    tmpl = gap.get("template") or ""
    m = re.search(
        r"PEqualNP\.MetaComplexity\.HasCircuitSize\s+(\d+)\s+"
        r"\(fun\s+x\s*:\s*Fin\s+\1\s*→\s*Bool\s*=>\s*\(([^)]+)\s*:\s*ℕ\)\.testBit\s+"
        r"\(PEqualNP\.MetaComplexity\.tableIndex\s+x\)\)\s+@@VALUE@@\s*∧\s*"
        r"∀\s+t\s*:\s*ℕ,\s*PEqualNP\.MetaComplexity\.HasCircuitSize\s+\1",
        tmpl,
    )
    if not m:
        return None
    n = int(m.group(1))
    M = _parse_nat_expr(m.group(2))
    if M is None or n not in (5, 6, 7):
        return None
    return {"kind": "exact", "n": n, "M": M, "S": int(gap.get("value_max") or 0)}


def parse(stmt):
    """Shape of a supported unit statement (the desk hands statements as Lean text only)."""
    import re
    after_colon = stmt.split(":", 1)[1].lstrip() if ":" in stmt else stmt.lstrip()
    if after_colon.startswith("("):
        after_colon = after_colon[1:].lstrip()
    hot7 = re.search(
        r"∀\s+s\s*:\s*ℕ,\s*PEqualNP\.MetaComplexity\.HasCircuitSize\s+7\s+"
        r"\(fun\s+x\s*:\s*Fin\s+7\s*→\s*Bool\s*=>\s*Nat\.testBit\s+(\([^)]+\)|\d+)",
        stmt,
    )
    if hot7:  # monotone seven-input "NOT saves nothing" family (mono7gen.py); refute twins skipped
        if after_colon.startswith("¬") or "Monotone2 C ∧ C.size ≤ s" not in stmt:
            return None
        M = _parse_nat_expr(hot7.group(1).strip("() "))
        if M is not None:
            return {"kind": "mono7", "n": 7, "M": M, "S": 0}
    exact = re.search(
        r"PEqualNP\.MetaComplexity\.HasCircuitSize\s+(\d+)\s+"
        r"\(fun\s+x\s*:\s*Fin\s+\1\s*→\s*Bool\s*=>\s*\(([^)]+)\s*:\s*ℕ\)\.testBit\s+"
        r"\(PEqualNP\.MetaComplexity\.tableIndex\s+x\)\)\s+(\d+)\s*∧\s*"
        r"∀\s+t\s*:\s*ℕ,\s*PEqualNP\.MetaComplexity\.HasCircuitSize\s+\1",
        stmt,
    )
    if exact and not after_colon.startswith("¬"):
        n = int(exact.group(1))
        M = _parse_nat_expr(exact.group(2))
        if M is not None and n in (5, 6, 7):
            return {"kind": "exact", "n": n, "M": M, "S": int(exact.group(3))}
    hot = re.search(r"∀ s : ℕ, PEqualNP\.MetaComplexity\.HasCircuitSize 6 \(fun x : Fin 6 → Bool => "
                    r"Nat\.testBit \((\d+) \* 2 \^ 32 \+ (\d+)\)", stmt)
    if hot:  # monotone six-input "NOT saves nothing" family (cofgen.py); the refute twin is skipped
        if after_colon.startswith("¬") or "Monotone2 C ∧ C.size ≤ s" not in stmt:
            return None
        return {"kind": "hot", "M": int(hot.group(1)) * 2 ** 32 + int(hot.group(2)), "S": 0}
    m = re.search(r"C\.size ≤ (\d+)", stmt)
    if not m:
        return None
    size = int(m.group(1))
    side = re.search(r"Represents \(fun \(i : Fin (\d+)\) \(j : Fin \d+\) => Nat\.testBit (\d+) \(\d+ \* i\.val \+ j\.val\)\) C", stmt)
    neg = "¬" in stmt.split("∃ C", 1)[0]
    clb = re.search(r"Represents \(fun u v : Fin (\d+) => \((\d+) : ℕ\)\.testBit \(\d+ \* u\.val \+ v\.val\)\) C ∧ "
                    r"PEqualNP\.Represents\.Represents \(fun u v : Fin \d+ => !\(\(\2 : ℕ\)\.testBit", stmt)
    if clb and not neg and "Monotone2" in stmt and "{ C with output := j }" in stmt:
        return {"kind": "clb", "side": int(clb.group(1)), "M": int(clb.group(2)), "S": size}
    if side and neg and "Monotone2" in stmt and int(side.group(1)) == 5:
        return {"kind": "census", "side": 5, "M": int(side.group(2)), "S": size}
    if side and not neg and "∃ C" in stmt:
        k = int(side.group(1))
        return {"kind": "side", "side": k, "M": int(side.group(2)), "S": size,
                "not": "Monotone2" not in stmt}
    tabs = re.findall(r"\((\d+) : ℕ\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex x\)", stmt)
    fin = re.search(r"∀ x : Fin (\d+) → Bool", stmt)
    if tabs and fin and "∃ i j" in stmt and "¬" not in stmt:
        return {"kind": "wires", "n": int(fin.group(1)), "tables": [int(t) for t in tabs], "S": size}
    return None


def emit_side(skeleton, name, gates, out):
    head, stmt = statement(skeleton, name)
    parts = stmt.count("∧") + 1
    holes = ", ".join(["?_"] * parts)
    tac = "first | decide | simp [PEqualNP.MetaComplexity.FanInTwo] | simp [PEqualNP.MetaComplexity.Monotone2]"
    return head + stmt + f":= by\n  refine ⟨⟨[{gate_list(gates)}], {out}⟩, {holes}⟩\n" + \
        "".join(f"  · {tac}\n" for _ in range(parts))


def emit_clb(skeleton, name, gates, outputs):
    head, stmt = statement(skeleton, name)
    gl = gate_list(gates).replace("⟩, ⟨", "⟩,\n    ⟨")
    return head + f"""namespace PEqualNP.Outside.{name}

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[{gl}], {outputs[0]}⟩

end PEqualNP.Outside.{name}

open PEqualNP.Outside.{name}

""" + stmt + f""":= by
  refine ⟨witness, ?_, by decide, by decide, {outputs[1]}, by decide, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, witness]
"""


def auto(skeleton, name):
    """Find a witness for a supported positive unit and return the Lean file (or None)."""
    _, stmt = statement(skeleton, name)
    sh = parse(stmt)
    if sh is None:
        return None, "unsupported statement shape"
    if sh["kind"] == "census":
        return None, "census refutation: use censusgen.py"
    if sh["kind"] == "clb":
        k = sh["side"]
        tab = side_table(k, sh["M"])
        r = solve(2 * k, [tab, [1 - b for b in tab]], sh["S"], use_not=False, rows=side_rows(k))
        if not r:
            return None, f"UNSAT at {sh['S']}: the claim is false"
        return emit_clb(skeleton, name, r["gates"], r["outputs"]), r
    if sh["kind"] == "side":
        k = sh["side"]
        rows, tab = side_rows(k), side_table(k, sh["M"])
        r = solve(2 * k, [tab], sh["S"], use_not=sh["not"], rows=rows)
        if not r:
            return None, f"UNSAT at {sh['S']}: the claim is false"
        return emit_side(skeleton, name, r["gates"], r["outputs"][0]), r
    r = solve(sh["n"], sh["tables"], sh["S"])
    if not r:
        return None, f"UNSAT at {sh['S']}: the claim is false"
    return emit(skeleton, name, r), r


def from_model(skeleton, name, mapfile, modelfile):
    """Decode a DIMACS model (lines starting with v) written for build(...) with the given map."""
    mp = json.load(open(mapfile))
    m = set(int(x) for line in open(modelfile) for x in line.split()[1:] if int(x) > 0)
    gates = []
    for ch in mp["sel"]:
        key = next(k for k, v in ch.items() if v in m)
        op, a, b = key.split(",")
        gates.append((op, int(a), int(b)))
    outputs = [int(next(w for w, v in o.items() if v in m)) for o in mp["outs"]]
    _, stmt = statement(skeleton, name)
    sh = parse(stmt)
    if sh["kind"] == "side":
        k = sh["side"]
        assert check(2 * k, gates, outputs, [side_table(k, sh["M"])], side_rows(k))
        return emit_side(skeleton, name, gates, outputs[0])
    if sh["kind"] == "clb":
        k = sh["side"]
        t = side_table(k, sh["M"])
        assert check(2 * k, gates, outputs, [t, [1 - b for b in t]], side_rows(k))
        return emit_clb(skeleton, name, gates, outputs)
    assert check(sh["n"], gates, outputs, sh["tables"])
    return emit(skeleton, name, {"n": sh["n"], "gates": gates, "outputs": outputs})


def problem(sh):
    """(n, tables, S, use_not, rows) for a parsed shape."""
    if sh["kind"] == "side":
        k = sh["side"]
        return 2 * k, [side_table(k, sh["M"])], sh["S"], sh["not"], side_rows(k)
    if sh["kind"] == "clb":
        k = sh["side"]
        t = side_table(k, sh["M"])
        return 2 * k, [t, [1 - b for b in t]], sh["S"], False, side_rows(k)
    return sh["n"], sh["tables"], sh["S"], True, None


def write_cnfs(skeleton, name, outdir):
    """DIMACS variants (prune x sym) with decode maps, for an external solver portfolio."""
    import os
    _, stmt = statement(skeleton, name)
    n, tables, S, use_not, rows = problem(parse(stmt))
    os.makedirs(outdir, exist_ok=True)
    names = []
    for pr in (0, 1):
        for sy in (0, 1):
            cls, sel, outs = build(n, tables, S, use_not=use_not, prune=bool(pr), rows=rows, sym=bool(sy))
            nv = max(abs(l) for c in cls for l in c)
            v = f"p{pr}s{sy}"
            with open(os.path.join(outdir, v + ".cnf"), "w") as f:
                f.write(f"p cnf {nv} {len(cls)}\n")
                f.writelines(" ".join(map(str, c)) + " 0\n" for c in cls)
            json.dump({"sel": [{f"{o},{a},{b}": x for (o, a, b), x in ch.items()} for ch in sel],
                       "outs": [{str(w): x for w, x in o.items()} for o in outs]},
                      open(os.path.join(outdir, v + ".map.json"), "w"))
            names.append(v)
    print(" ".join(names))


def main():
    if sys.argv[1] == "--cnf":
        write_cnfs(*sys.argv[2:5])
        return
    if sys.argv[1] == "--from-model":
        sys.stdout.write(from_model(*sys.argv[2:6]))
        return
    if sys.argv[1] == "--auto":
        lean, info = auto(sys.argv[2], sys.argv[3])
        print(json.dumps(info) if not isinstance(info, str) else info, file=sys.stderr)
        if lean is None:
            sys.exit(1)
        sys.stdout.write(lean)
        return
    if sys.argv[1] == "--emit":
        sys.stdout.write(emit(sys.argv[2], sys.argv[3], json.load(open(sys.argv[4]))))
        return
    n, S = int(sys.argv[1]), int(sys.argv[2])
    tables = [int(t) for t in sys.argv[3:] if not t.startswith('--')]
    best = None
    for s in range(S, 0, -1):  # a unit needs only some size <= S: try S first, then shrink
        r = solve(n, tables, s)
        print(s, "SAT" if r else "UNSAT", file=sys.stderr, flush=True)
        if not r:
            break
        best = r
        if "--min" not in sys.argv:
            break
    if best is None:
        sys.exit(1)
    print(json.dumps(best))


if __name__ == "__main__":
    main()
