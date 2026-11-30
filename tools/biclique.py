"""Structured upper bounds for edge-detection functions: OR of bicliques (OR A) AND (OR B).

A biclique A x B with A, B disjoint and every A-B pair an edge contributes the term
(OR A) AND (OR B); the OR of terms covering every edge computes the edge function exactly.
OR-sets are shared: each set is built from earlier sets and inputs, so prefix chains are cheap.
This is how the merged 12-gate witness of L_meta_55583 is built.

Usage: biclique.py "u v u v ..." [max_terms]  -> prints best gate list (inputs 0..7) as JSON.
"""
import itertools
import json
import sys


def bicliques(n, E):
    adj = {v: {u for e in E for u in e if v in e and u != v} for v in range(n)}
    out = set()
    for r in range(1, n):
        for A in itertools.combinations(range(n), r):
            common = set(range(n))
            for a in A:
                common &= adj[a]
            common -= set(A)
            if not common:
                continue
            # all non-empty subsets B of common give bicliques; keep B maximal and also smaller ones
            cs = sorted(common)
            for k in range(1, len(cs) + 1):
                for B in itertools.combinations(cs, k):
                    key = tuple(sorted((tuple(A), B)))
                    out.add(key)
    return [(frozenset(a), frozenset(b)) for a, b in out]


def build_sets(sets):
    """Greedy shared construction of OR-sets. Returns (gates, wire_of_set)."""
    wire = {}
    gates = []

    def get(S, n):
        if len(S) == 1:
            return next(iter(S))
        if S in wire:
            return wire[S]
        # best decomposition: largest already built proper subset, then the rest
        subs = [T for T in wire if T < S]
        best = max(subs, key=len) if subs else None
        if best is not None and len(best) >= 2:
            a = wire[best]
            b = get(S - best, n)
        else:
            items = sorted(S)
            a = get(frozenset(items[:-1]), n)
            b = items[-1]
        gates.append(("or", a, b))
        wire[S] = n + len(gates) - 1
        return wire[S]

    return gates, wire, get


def circuit(n, terms, order):
    gates, wire, get = build_sets([])
    sides = sorted({s for t in terms for s in t if len(s) >= 2}, key=len)
    for S in sorted(sides, key=lambda s: (len(s), order.index(s) if s in order else 0)):
        get(S, n)
    outs = []
    for A, B in terms:
        a, b = get(A, n), get(B, n)
        gates.append(("and", a, b))
        outs.append(n + len(gates) - 1)
    acc = outs[0]
    for o in outs[1:]:
        gates.append(("or", acc, o))
        acc = n + len(gates) - 1
    return gates


def check(n, E, gates):
    for x in range(1 << n):
        w = [(x >> v) & 1 for v in range(n)]
        for op, a, b in gates:
            w.append(w[a] & w[b] if op == "and" else w[a] | w[b])
        want = any((x >> u) & 1 and (x >> v) & 1 for u, v in E)
        if bool(w[-1]) != want:
            return False
    return True


def main():
    a = list(map(int, sys.argv[1].split()))
    E = [tuple(sorted(a[i:i + 2])) for i in range(0, len(a), 2)]
    n = 8
    maxt = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    Es = set(E)
    bcs = bicliques(n, E)
    cover = [frozenset((u, v) if u < v else (v, u) for u in A for v in B) for A, B in bcs]
    # keep only bicliques that are not dominated
    best = None
    idx = sorted(range(len(bcs)), key=lambda i: -len(cover[i]))[:400]
    for k in range(1, maxt + 1):
        for combo in itertools.combinations(idx, k):
            got = frozenset().union(*(cover[i] for i in combo))
            if got != Es:
                continue
            terms = [bcs[i] for i in combo]
            for perm in itertools.permutations(terms):
                g = circuit(n, list(perm), [])
                if best is None or len(g) < len(best):
                    if check(n, E, g):
                        best = g
                        print(len(best), json.dumps(best), flush=True)
                break
    return best


if __name__ == "__main__":
    main()
