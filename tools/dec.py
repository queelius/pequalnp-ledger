# Decode a CaDiCaL model into gates and check the circuit on all 36 oneEach rows.
import sys, json
MASK, S, MAP, MODEL = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
m = json.load(open(MAP))
true = set()
for line in open(MODEL):
    for x in line.split()[1:]:
        if int(x) > 0: true.add(int(x))
gates = []
for k in range(S):
    op = 'and' if m['isand'][k] in true else 'or'
    pairs = [tuple(map(int, ab.split(','))) for ab, s in m['sel'][k].items() if s in true]
    gates.append((op, *pairs[0]))
ok = True
for u in range(6):
    for v in range(6):
        w = [i == u or i == 6 + v for i in range(12)]
        for op, a, b in gates: w.append((w[a] and w[b]) if op == 'and' else (w[a] or w[b]))
        ok &= w[-1] == bool((MASK >> (6*u + v)) & 1)
print('gates', gates); print('VERIFIED' if ok else 'MISMATCH')
