"""Exact-synthesis CNF for n-input Boolean functions over AND/OR (fan-in 2) and NOT (fan-in 1).

Question: is there a circuit of exactly S gates (output = last gate) computing the truth table T
(bit i of T = value on input x with x_v = bit v of i, as in PEqualNP.MetaComplexity.tableIndex)?
Every gate counts, NOT gates included, matching HasCircuitSize.

Pruning that keeps the answer for "some circuit of size <= S exists": in a minimal circuit no gate
is constant and no gate repeats the truth table of an earlier wire (else it can be removed).

Usage: encn.py N TABLE S out.cnf out.map.json [--no-not] [--mono]

--mono: the table is monotone; build an AND/OR circuit and encode only the minimal true points and
maximal false points (correct there implies correct everywhere for a monotone circuit). The
pruning stays sound on these rows: a gate constant or duplicated on them can be removed.
"""
import itertools
import json
import sys


def mono_rows(n, table):
    """Minimal true points and maximal false points of a monotone table.

    A monotone circuit that is right on these rows is right on every row."""
    f = lambda x: (table >> x) & 1
    rows = []
    for x in range(1 << n):
        if f(x) and all(not f(x & ~(1 << v)) for v in range(n) if (x >> v) & 1):
            rows.append(x)
        if not f(x) and all(f(x | (1 << v)) for v in range(n) if not (x >> v) & 1):
            rows.append(x)
    return rows


def build(n, table, S, use_not=True, rows=None):
    rows = list(range(1 << n)) if rows is None else rows
    R = len(rows)
    target = [(table >> rows[i]) & 1 for i in range(R)]
    nv = 0

    def new():
        nonlocal nv
        nv += 1
        return nv

    cls = []
    val = {(t, n + k): new() for t in range(R) for k in range(S)}

    def inp(t, w):
        return (rows[t] >> w) & 1 == 1

    def lit(t, w, pos=True):
        """Literal for 'wire w is pos on row t': int, or True/False for input constants."""
        if w < n:
            return inp(t, w) == pos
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
        choices = {}
        for a, b in itertools.combinations(range(g), 2):
            for op in ("and", "or"):
                choices[op, a, b] = new()
        if use_not:
            for a in range(g):
                choices["not", a, a] = new()
        sel.append(choices)
        cls.append(list(choices.values()))
        for (op, a, b), s in choices.items():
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

    for t in range(R):
        o = val[t, n + S - 1]
        cls.append([o if target[t] else -o])

    for k in range(S - 1):
        w = n + k
        cls.append([s for j in range(k + 1, S) for (op, a, b), s in sel[j].items() if w in (a, b)])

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
                    cls.append([-y, -x] if inp(t, w) else [-y, x])
                else:
                    z = val[t, w]
                    cls.append([-y, x, z])
                    cls.append([-y, -x, -z])
            cls.append(d)

    vmap = [{f"{op},{a},{b}": s for (op, a, b), s in ch.items()} for ch in sel]
    return nv, cls, vmap


def main():
    n, table, S = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    out, mapout = sys.argv[4], sys.argv[5]
    mono = "--mono" in sys.argv
    rows = mono_rows(n, table) if mono else None
    nv, cls, vmap = build(n, table, S, use_not=not mono and "--no-not" not in sys.argv, rows=rows)
    with open(out, "w") as f:
        f.write(f"p cnf {nv} {len(cls)}\n")
        for c in cls:
            f.write(" ".join(map(str, c)) + " 0\n")
    json.dump({"n": n, "table": table, "S": S, "sel": vmap}, open(mapout, "w"))
    print(out, nv, len(cls))


if __name__ == "__main__":
    main()
