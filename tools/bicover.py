"""Exact search over biclique-cover circuits for a graph's edge function (monotone upper bounds).

Circuit form: OR over terms of (OR A) AND (OR B), A x B a biclique of the graph (A, B disjoint,
every A-B pair an edge), the terms together covering every edge. The OR-sets are built with the
fewest binary ORs by an exact search (every useful intermediate is a subset of some target set,
since unions only grow). Cost = ORs for sides + one AND per term + (terms - 1) final ORs.

This form reproduces the merged 12-gate witness of L_meta_55583.

Usage: bicover.py "u v u v ..." BUDGET [N]   (prints the first circuit with <= BUDGET gates as JSON)
"""
import itertools
import json
import sys


def bicliques(n, E):
    Es = {frozenset(e) for e in E}
    adj = {v: {u for u in range(n) if frozenset((u, v)) in Es} for v in range(n)}
    out = set()
    for r in range(1, n):
        for A in itertools.combinations(range(n), r):
            common = set(range(n))
            for a in A:
                common &= adj[a]
            common -= set(A)
            cs = sorted(common)
            for k in range(1, len(cs) + 1):
                for B in itertools.combinations(cs, k):
                    out.add(frozenset((frozenset(A), frozenset(B))))
    res = []
    for p in out:
        a, b = tuple(p)
        cov = frozenset(frozenset((u, v)) for u in a for v in b)
        res.append((a, b, cov))
    return res


def or_cost(targets, budget):
    """Fewest binary ORs to build every target set (size >= 2) from singletons, or None if > budget.

    Returns (cost, plan) with plan a list of (S, X, Y), S = X | Y, X and Y available earlier."""
    targets = [t for t in set(targets) if len(t) >= 2]
    if not targets:
        return 0, []
    lb = 0
    best = [None]

    def avail_items(built):
        return [frozenset([v]) for v in set().union(*targets)] + list(built)

    def dfs(built, plan):
        missing = [t for t in targets if t not in built]
        if not missing:
            if best[0] is None or len(plan) < len(best[0]):
                best[0] = list(plan)
            return
        limit = (len(best[0]) - 1) if best[0] is not None else budget
        if len(plan) + len(missing) > limit:
            return
        av = avail_items(built)
        seen = set()
        for X, Y in itertools.combinations(av, 2):
            S = X | Y
            if S in built or len(S) == len(X) or len(S) == len(Y) or S in seen:
                continue
            if not any(S <= t for t in missing):
                continue
            seen.add(S)
            built.add(S)
            plan.append((S, X, Y))
            dfs(built, plan)
            plan.pop()
            built.discard(S)

    dfs(set(), [])
    if best[0] is None:
        return None
    return len(best[0]), best[0]


def to_gates(n, terms, plan):
    wire = {frozenset([v]): v for v in range(n)}
    gates = []

    def add(op, a, b):
        gates.append((op, a, b))
        return n + len(gates) - 1

    for S, X, Y in plan:
        wire[S] = add("or", wire[X], wire[Y])
    outs = [add("and", wire[a], wire[b]) for a, b in terms]
    acc = outs[0]
    for o in outs[1:]:
        acc = add("or", acc, o)
    return gates


def check(n, E, gates):
    for x in range(1 << n):
        w = [(x >> v) & 1 for v in range(n)]
        for op, a, b in gates:
            w.append(w[a] & w[b] if op == "and" else w[a] | w[b])
        if bool(w[-1]) != any((x >> u) & 1 and (x >> v) & 1 for u, v in E):
            return False
    return True


def search(n, E, budget, max_terms=5):
    Es = frozenset(frozenset(e) for e in E)
    bcs = bicliques(n, E)
    # only maximal-ish useful bicliques: drop those whose cover is a subset of another with same sides cost
    bcs.sort(key=lambda t: -len(t[2]))
    for k in range(1, max_terms + 1):
        ob = budget - k - (k - 1)
        if ob < 0:
            break
        # choose k bicliques covering all edges; prune by remaining coverage
        def rec(start, chosen, covered):
            if len(chosen) == k:
                if covered == Es:
                    yield list(chosen)
                return
            need = len(Es - covered)
            for i in range(start, len(bcs)):
                a, b, cov = bcs[i]
                if len(cov) * (k - len(chosen)) < need:
                    break
                if not (cov - covered):
                    continue
                chosen.append(bcs[i])
                yield from rec(i + 1, chosen, covered | cov)
                chosen.pop()

        for combo in rec(0, [], frozenset()):
            sides = [s for a, b, _ in combo for s in (a, b)]
            # side lower bound: each distinct side of size s needs >= 1 OR, total >= max(|S|)-1
            distinct = {s for s in sides if len(s) >= 2}
            if len(distinct) > ob:
                continue
            got = or_cost(sides, ob)
            if got is None:
                continue
            cost, plan = got
            gates = to_gates(n, [(a, b) for a, b, _ in combo], plan)
            if len(gates) <= budget and check(n, E, gates):
                return gates
    return None


def main():
    a = list(map(int, sys.argv[1].split()))
    E = [tuple(a[i:i + 2]) for i in range(0, len(a), 2)]
    budget = int(sys.argv[2])
    n = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    g = search(n, E, budget)
    print(json.dumps(g) if g else "none")


if __name__ == "__main__":
    main()
