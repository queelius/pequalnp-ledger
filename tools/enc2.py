# Exact-synthesis CNF: is there a fan-in-2 AND/OR circuit with S gates (output = last gate)
# that is true exactly on the edges of a 6x6 table, evaluated on oneEach(u,v) inputs?
import sys, itertools
MASK, S, OUT = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
N = 12
rows = [(u, v) for u in range(6) for v in range(6)]
target = [(MASK >> (6*u + v)) & 1 for u, v in rows]
nv = 0
def new():
    global nv; nv += 1; return nv
cls = []
val = {}  # (t, w) -> var for gates; inputs are constants
def inval(t, w):
    u, v = rows[t]
    return w == u or w == 6 + v
for t in range(len(rows)):
    for k in range(S): val[t, N+k] = new()
isand = [new() for _ in range(S)]
sel = []
for k in range(S):
    w = N + k
    pairs = {(a, b): new() for a, b in itertools.combinations(range(w), 2)}
    sel.append(pairs)
    cls.append(list(pairs.values()))  # at least one (at-most-one not needed for soundness)
def lit(t, w):
    # returns ('c', bool) for input constants or ('v', var)
    return ('c', inval(t, w)) if w < N else ('v', val[t, w])
for k in range(S):
    g = N + k
    for (a, b), s in sel[k].items():
        for t in range(len(rows)):
            x = val[t, g]; A = lit(t, a); B = lit(t, b)
            # AND: x <-> A & B ; OR: x <-> A | B   (guarded by s and op)
            for op, guard in ((1, -isand[k]), (0, isand[k])):
                base = [-s, guard]
                def L(z, pos=True):
                    kind, q = z
                    if kind == 'c': return None if q == pos else 'drop'  # literal false -> omit, true -> clause satisfied
                    return q if pos else -q
                if op == 1:
                    # x -> A ; x -> B ; A & B -> x
                    for Z in (A, B):
                        l = L(Z)
                        if l != 'drop' or True:
                            pass
                    cand = [[-x, A], [-x, B], [x, ('n', A), ('n', B)]]
                else:
                    cand = [[x, ('n', A)], [x, ('n', B)], [-x, A, B]]
                for c in cand:
                    out = list(base); sat = False
                    for e in c:
                        if isinstance(e, int): out.append(e); continue
                        neg = e[0] == 'n'; z = e[1] if neg else e
                        kind, q = z
                        if kind == 'c':
                            truth = q if not neg else (not q)
                            if truth: sat = True; break
                        else:
                            out.append(-q if neg else q)
                    if not sat: cls.append(out)
# Minimal-circuit pruning (any circuit of size <= S can be reduced to one with these properties
# without growing): every gate is non-constant on the 36 rows and differs from every earlier wire.
T = len(rows)
for k in range(S):
    g = N + k
    vs = [val[t, g] for t in range(T)]
    cls.append(vs)              # not constant 0
    cls.append([-x for x in vs])  # not constant 1
    for w in range(g):
        d = []
        for t in range(T):
            y = new(); d.append(y)
            x = val[t, g]
            if w < N:
                # y -> x != input constant
                cls.append([-y, -x] if inval(t, w) else [-y, x])
            else:
                z = val[t, w]
                cls.append([-y, x, z]); cls.append([-y, -x, -z])
        cls.append(d)
# output = last gate
for t in range(len(rows)):
    cls.append([val[t, N+S-1] if target[t] else -val[t, N+S-1]])
# symmetry breaking: every non-output gate is read by some later gate
for k in range(S-1):
    w = N + k
    users = [s for j in range(k+1, S) for (a, b), s in sel[j].items() if a == w or b == w]
    cls.append(users)
with open(OUT, 'w') as f:
    f.write(f'p cnf {nv} {len(cls)}\n')
    for c in cls: f.write(' '.join(map(str, c)) + ' 0\n')
print(OUT, nv, len(cls))
import json
json.dump({'isand': isand, 'sel': [{f'{a},{b}': s for (a, b), s in p.items()} for p in sel]}, open(sys.argv[4] if len(sys.argv) > 4 else OUT + '.map.json', 'w'))
