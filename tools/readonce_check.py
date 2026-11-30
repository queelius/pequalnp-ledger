
from functools import cache
from itertools import combinations

rows = [{0}, {0, 2, 3}, {0, 1, 2, 3}, {0, 4}, {0, 1, 4}]
cells = [(r, c) for r in range(5) for c in range(5)]
T = sum(1 << i for i, (r, c) in enumerate(cells) if c in rows[r])
inputs = [
    sum(1 << i for i, (r, c) in enumerate(cells) if w in (r, 5 + c))
    for w in range(10)
]

pairs = [(p, n) for p in range(25) if (T >> p) & 1
                for n in range(25) if not ((T >> n) & 1)]
full = (1 << len(pairs)) - 1

@cache
def separates(x):
    return sum(1 << j for j, (p, n) in enumerate(pairs)
               if ((x >> p) & 1) and not ((x >> n) & 1))

@cache
def possible(live, spare):
    if T in live:
        return True

    covered = 0
    for x in live:
        covered |= separates(x)
    if covered != full:
        return False

    for i, j in combinations(range(len(live)), 2):
        a, b = live[i], live[j]
        rest = live[:i] + live[i+1:j] + live[j+1:]
        for z in (a & b, a | b):
            nxt = rest + (z,)
            if possible(tuple(sorted(nxt)), spare):
                return True
            if spare:
                for x in (a, b):
                    if possible(tuple(sorted(nxt + (x,))), False):
                        return True
    return False

for wires, spare in [(inputs, False), (inputs[1:], True)]:
    possible.cache_clear()
    print(possible(tuple(sorted(wires)), spare), possible.cache_info().misses)
