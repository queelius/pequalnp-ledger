"""Generator for the monotone six-input family: "every AND/OR/NOT circuit of fan-in two for f has an
AND/OR one no larger" (HasCircuitSize 6 f s -> exists Monotone2 C, C.size <= s).

Template: merged proof L_meta_91654 (xyzzyy). Argument: a monotone witness of size M; any circuit with
a NOT gate has binaryCount + 1 <= length, and pinning one variable gives binaryCount >= m + 2 when both
cofactors need >= m gates in the free-negation AIG basis (and, or, and-not). So with m = M - 3 every
circuit is no smaller than the witness. Each cofactor bound is a kernel `search (m-1) rows = false`
over 64 (true point, false point) pairs packed into five 128-bit words: low 64 bits = the variable
at the true points, high 64 bits = at the false points.

This file mirrors the Lean `search` exactly so pair sets can be tested before a Lean build, and
reports the size of the evaluation tree (the kernel does not memoize; a refutation visits it all).

Usage:
  cofgen.py analyze TABLE            -> monotone minimum, per-pin cofactor bounds, tree sizes
  cofgen.py emit TEMPLATE NAME TABLE SKELETON > out.lean
"""
import itertools
import json
import sys
from functools import lru_cache

M64 = (1 << 64) - 1
M128 = (1 << 128) - 1
GOAL = M64 << 64
NGOAL = M64
TNAME = "L_meta_91654"


def sep(x):
    return ((x >> 64) ^ x) & M64


def cuts(ws):
    v = 0
    for w in ws:
        v |= sep(w)
    return v


def ops(x, y):
    return (x & y, x | y, x & (~y & M128), y & (~x & M128))


class Search:
    """optimized/search of the template, memoized on the multiset of wires (pairs() enumerates all
    unordered pairs, so the result depends only on the multiset). tree() counts optimized calls the
    kernel makes when nothing short-circuits (the refutation case)."""

    def __init__(self):
        self.memo = {}

    def opt(self, k, extra, ws):
        key = (k, extra, ws)
        if key in self.memo:
            return self.memo[key][0]
        hit = ws == (GOAL,) or ws == (NGOAL,)
        size = 1
        res = hit
        if k > 0 and not hit:
            n = len(ws)
            for i in range(n):
                for j in range(i + 1, n):
                    a, b = ws[i], ws[j]
                    r = ws[:i] + ws[i + 1:j] + ws[j + 1:]
                    base = cuts(r)
                    sa, sb = sep(a), sep(b)
                    for w in ops(a, b):
                        v = sep(w) | base
                        kids = []
                        if v == M64:
                            kids.append((extra, (w,) + r))
                        if extra != 0 and (v | sa) == M64:
                            kids.append((extra - 1, (w, a) + r))
                        if extra != 0 and (v | sb) == M64:
                            kids.append((extra - 1, (w, b) + r))
                        if extra >= 2 and (v | sa | sb) == M64:
                            kids.append((extra - 2, (w, a, b) + r))
                        for e2, ws2 in kids:
                            ws2 = tuple(sorted(ws2))
                            got = self.opt(k - 1, e2, ws2)
                            size += self.memo[(k - 1, e2, ws2)][1]
                            if got:
                                res = True
                        if res:
                            break
                    if res:
                        break
                if res:
                    break
        self.memo[key] = (res, size)
        return res

    def search(self, n, inputs):
        total = 0
        found = False
        for L in range(len(inputs) + 1):
            for ws in itertools.combinations(inputs, L):
                if L <= n + 1 and cuts(ws) == M64:
                    ws = tuple(sorted(ws))
                    if self.opt(n, n + 1 - L, ws):
                        found = True
                    total += self.memo[(n, n + 1 - L, ws)][1]
        return found, total


def cofactor(T, pin, v):
    """5-variable table of f with x_pin := v (remaining variables in order, as Fin.insertNth)."""
    g = 0
    for x in range(32):
        lo = x & ((1 << pin) - 1)
        hi = x >> pin
        full = lo | (v << pin) | (hi << (pin + 1))
        if (T >> full) & 1:
            g |= 1 << x
    return g


def candidate_pairs(g, maxd):
    tr = [x for x in range(32) if (g >> x) & 1]
    fa = [x for x in range(32) if not (g >> x) & 1]
    P = [(t, f) for t in tr for f in fa if bin(t ^ f).count("1") <= maxd]
    P.sort(key=lambda p: (bin(p[0] ^ p[1]).count("1"), p))
    return P


def pack(pairs):
    """Five 128-bit input words from 64 pairs (repeats allowed)."""
    assert len(pairs) == 64
    words = []
    for i in range(5):
        lo = sum(((t >> i) & 1) << j for j, (t, f) in enumerate(pairs))
        hi = sum(((f >> i) & 1) << j for j, (t, f) in enumerate(pairs))
        words.append((hi << 64) | lo)
    return words


def bound(words, cap=11, budget=3_000_000):
    """Largest b with search(b-1, words) = false, i.e. the certified gate lower bound (stops at cap
    or when the evaluation tree passes budget, the kernel's cost proxy)."""
    b, tree = 0, 0
    for n in range(0, cap):
        found, t = Search().search(n, words)
        if found or t > budget:
            break
        b, tree = n + 1, t
    return b, tree


def best_pairs(g, tries=12, seed=1, target=None):
    """64 pairs with the best certified bound (stops once target is reached): short pairs first,
    then random samples."""
    import random
    rnd = random.Random(seed)
    best = (0, 0, None)
    for maxd in (1, 2, 3):
        P = candidate_pairs(g, maxd)
        if not P:
            continue
        for t in range(tries if len(P) > 64 else 1):
            sel = sorted(rnd.sample(P, 64) if (t and len(P) > 64) else (P * (64 // len(P) + 1))[:64])
            words = pack(sel)
            if len(set(words)) < 5:
                continue
            b, tree = bound(words, cap=target or 11)
            if b > best[0] or (b == best[0] and best[2] is not None and tree < best[1]):
                best = (b, tree, words)
            if target and best[0] >= target:
                return best
    return best


def _sat(args):
    import multi
    T, S = args
    r = multi.solve(6, [T], S, use_not=False)
    return S, r


def _pin(args):
    T, pin, target = args
    g0, g1 = cofactor(T, pin, 0), cofactor(T, pin, 1)
    if g0 == g1:
        return None
    r0 = best_pairs(g0, target=target)
    if r0[0] < target:
        return {"pin": pin, "b": r0[0]}
    r1 = best_pairs(g1, target=target)
    return {"pin": pin, "b": min(r0[0], r1[0]), 0: {"words": r0[2], "tree": r0[1]}, 1: {"words": r1[2], "tree": r1[1]}}


def analyze(T, verbose=True, sizes=range(7, 14), sat_wait=900):
    """1) monotone witnesses at several sizes in parallel (SAT answers fast; an unanswered size is
    treated as unavailable, minimality is not needed); 2) for the smallest witness size M, certify
    b = M - 3 on both cofactors of some pin (search stops at the target)."""
    import multiprocessing as mp
    import time
    res = {"table": T, "M": None, "witness": None, "out": None, "pins": []}
    pool = mp.Pool(len(sizes))
    jobs = [pool.apply_async(_sat, ((T, S),)) for S in sizes]
    found, t0 = {}, time.time()
    for S, j in zip(sizes, jobs):
        left = max(1, sat_wait - (time.time() - t0))
        try:
            _, r = j.get(timeout=left)
        except mp.TimeoutError:
            continue
        if r:
            found[S] = r
            break  # sizes ascend: the first SAT one answered is the smallest available
    pool.terminate()
    if not found:
        if verbose:
            print("no monotone witness found in time", file=sys.stderr)
        return res
    M = min(found)
    circ = found[M]
    if verbose:
        print(f"monotone witness of size {M} ({time.time() - t0:.0f}s); target bound {M - 3}", file=sys.stderr)
    with mp.Pool(6) as pp:
        pins = [p for p in pp.map(_pin, [(T, pin, M - 3) for pin in range(6)]) if p]
    for p in pins:
        if verbose:
            print(f"pin {p['pin']}: certified {p['b']}", file=sys.stderr)
    ok = [p for p in pins if p["b"] >= M - 3 and 0 in p]
    if ok:
        res.update(M=M, witness=circ["gates"], out=circ["outputs"], pins=ok)
    elif verbose:
        print("method does not apply at this witness size", file=sys.stderr)
    return res


def w128(x):
    return f"(0x{x >> 64:016x}#64 ++ 0x{x & M64:016x}#64 : W)"


def emit(template, name, T, skeleton, info=None):
    import re
    import multi
    if info is None:
        info = analyze(T, verbose=True)
    if not info["pins"]:
        raise SystemExit("no pin certifies the bound")
    p = min(info["pins"], key=lambda q: q[0]["tree"] + q[1]["tree"])
    M = info["M"]
    m = M - 3
    s = open(template).read()
    hi, lo = T >> 32, T & 0xFFFFFFFF
    body = s.split(f"theorem PEqualNP.Outside.{TNAME} :", 1)[0].replace(TNAME, name)
    body = re.sub(r"Nat\.testBit \(\d+ \* 2 \^ 32 \+ \d+\)", f"Nat.testBit ({hi} * 2 ^ 32 + {lo})", body)
    body = body.replace("def pin : Fin 6 := 5", f"def pin : Fin 6 := {p['pin']}")
    g0, g1 = cofactor(T, p["pin"], 0), cofactor(T, p["pin"], 1)
    x = next(x for x in range(32) if ((g0 >> x) & 1) != ((g1 >> x) & 1))
    body = body.replace("⟨fun i => (3 : ℕ).testBit i.val,", f"⟨fun i => ({x} : ℕ).testBit i.val,")
    for nm, v in (("zeroRows", 0), ("oneRows", 1)):
        words = ",\n   ".join(w128(w) for w in p[v]["words"])
        body = re.sub(rf"def {nm} : List W :=\n  \[.*?\]\n", f"def {nm} : List W :=\n  [{words}]\n", body, flags=re.S)
    body = body.replace("search 6 zeroRows", f"search {m - 1} zeroRows").replace("search 6 oneRows", f"search {m - 1} oneRows")
    body = body.replace("(cut v)) : 7 ≤ q", f"(cut v)) : {m} ≤ q")
    body = body.replace("twoCofactorsLower (m := 7)", f"twoCofactorsLower (m := {m})")
    gl = multi.gate_list(info["witness"])
    body = re.sub(r"def witness : Circuit := ⟨\[.*?\], \d+⟩", f"def witness : Circuit := ⟨[{gl}], {info['out'][0]}⟩", body)
    body = body.replace("change 10 ≤ s", f"change {M} ≤ s")
    sk = open(skeleton).read()
    head = sk[sk.index(f"theorem PEqualNP.Outside.{name} "):sk.rindex(":= by")]
    tail = s.split(f"theorem PEqualNP.Outside.{TNAME} :", 1)[1]
    proof = tail[tail.index(":= by"):].replace(TNAME, name)
    return body + head + proof


def main():
    if sys.argv[1] == "analyze":
        r = analyze(int(sys.argv[2]))
        print(json.dumps({k: v for k, v in r.items() if k != "pins"} | {"pins": [q["pin"] for q in r["pins"]]}))
    elif sys.argv[1] == "emit":
        sys.stdout.write(emit(sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5]))


if __name__ == "__main__":
    main()
