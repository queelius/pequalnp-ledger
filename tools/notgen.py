"""Generator for "one NOT gate saves nothing" steps on edge-detection functions (8 inputs).

Statement shape (e.g. L-meta-51620): any fan-in-2 AND/OR/NOT circuit with at most one NOT that
computes the edge function of a graph G can be replaced by an AND/OR circuit with no more gates.

Recipe (from merged proofs such as L_meta_55583, whose 984-line core this tool reuses verbatim):
  * upper: a monotone witness with m gates (SAT, tools/encn.py --no-not);
  * lower: Low (m-1) target, i.e. every De Morgan circuit (NOT free) needs >= m-1 AND/OR gates.
    It chains `one i c` restrictions (each kills one gate; certified by `good_at a b d`)
    and ends in CoreSearch.lower, a live-set search over 32 true/false sample pairs.
  Then circuits with >= m gates get the witness, and circuits with <= m-1 gates have no NOT.

This module ports the kernel-checked search (`replay`) to Python so we can pick parameters that
make it return false, and then writes the tail of the Lean file.
"""
import functools
import itertools
import json
import sys

M64 = (1 << 64) - 1
M32 = (1 << 32) - 1
GOAL = M32 << 32
NGOAL = M32


def sep(w):
    return ((w >> 32) ^ w) & M32


def cuts(ws):
    v = 0
    for w in ws:
        v |= sep(w)
    return v


def ops(x, y):
    return (x & y, x | y, x & (M64 - y), y & (M64 - x))


def singles(xs):
    if not xs:
        return []
    a, rest = xs[0], xs[1:]
    return [(a, rest)] + [(b, [a] + bs) for b, bs in singles(rest)]


def pairs(xs):
    if not xs:
        return []
    a, rest = xs[0], xs[1:]
    return [(a, b, bs) for b, bs in singles(rest)] + [(b, c, [a] + bs) for b, c, bs in pairs(rest)]


def sublists(xs):
    """Same order as Lean's List.sublists does not matter for an `any`/`all` over all of them."""
    for r in range(len(xs) + 1):
        for c in itertools.combinations(xs, r):
            yield list(c)


@functools.lru_cache(maxsize=None)
def optimized(k, extra, ws):
    ws_l = list(ws)
    if ws_l == [GOAL] or ws_l == [NGOAL]:
        return True
    if k == 0:
        return False
    for a, b, r in pairs(ws_l):
        if dispatch(extra, k - 1, a, b, r):
            return True
    return False


def dispatch(extra, k, a, b, r):
    base = cuts(r)
    for w in ops(a, b):
        v = sep(w) | base
        if v == M32 and optimized(k, extra, tuple([w] + r)):
            return True
        if extra != 0:
            if (v | sep(a)) == M32 and optimized(k, extra - 1, tuple([w, a] + r)):
                return True
            if (v | sep(b)) == M32 and optimized(k, extra - 1, tuple([w, b] + r)):
                return True
        if extra >= 2 and (v | sep(a) | sep(b)) == M32 and optimized(k, extra - 2, tuple([w, a, b] + r)):
            return True
    return False


def replay(n, roots):
    for ws in sublists(roots):
        if len(ws) <= n + 1 and cuts(ws) == M32 and optimized(n, n + 1 - len(ws), tuple(ws)):
            return True
    return False


# ---------------------------------------------------------------- functions on 8 inputs

def edge_fn(edges):
    return lambda x: any((x >> u) & 1 and (x >> v) & 1 for u, v in edges)


def restrict(f, i, c):
    return lambda x: f((x | (1 << i)) if c else (x & ~(1 << i)))


def depends(f, i):
    return any(f(x) != f(x ^ (1 << i)) for x in range(256))


def good_at(f, i, c):
    """Return (a, b, d) for Lean's `good_at`: f flips with x_i at pt a; rs i c f differs on pt b, pt d."""
    a = next((x for x in range(256) if not (x >> i) & 1 and f(x | (1 << i)) != f(x)), None)
    g = restrict(f, i, c)
    vals = {}
    for x in range(256):
        vals.setdefault(g(x), x)
    if a is None or len(vals) < 2:
        return None
    b, d = vals[True], vals[False]
    return a, b, d


def columns_for(f, live, true_pts, false_pts):
    """Columns (one 64-bit word per input) for 32 (true, false) pairs; bit p is x_j at point p."""
    cols = []
    for j in range(8):
        w = 0
        if j in live:
            for p, x in enumerate(false_pts):
                w |= ((x >> j) & 1) << p
            for p, x in enumerate(true_pts):
                w |= ((x >> j) & 1) << (32 + p)
        cols.append(w)
    return cols


def sample_pairs(f, live, rng=None, seed=0):
    """32 true and 32 false points, varying only the live inputs (others 0)."""
    import random
    rnd = random.Random(seed)
    pts = [sum(1 << v for k, v in enumerate(live) if (m >> k) & 1) for m in range(1 << len(live))]
    T = [x for x in pts if f(x)]
    Fs = [x for x in pts if not f(x)]
    allp = [(t, u) for t in T for u in Fs]
    rnd.shuffle(allp)
    # prefer close pairs (Hamming distance 1) first: they are the hardest to separate
    allp.sort(key=lambda p: bin(p[0] ^ p[1]).count("1"))
    chosen = (allp * (32 // len(allp) + 1))[:32]
    return [t for t, _ in chosen], [u for _, u in chosen]


def core_ok(f, live, n, seed=0, tries=20):
    for s in range(tries):
        tp, fp = sample_pairs(f, live, seed=seed + s)
        cols = columns_for(f, live, tp, fp)
        roots = []
        for j in live:
            w = cols[j]
            if w in (0, M64) or w in roots:
                break
            roots.append(w)
        else:
            if not replay(n, roots):
                return cols, roots
    return None


# ---------------------------------------------------------------- Lean output

def plan(edges, low, live_core, order):
    """Restrict the inputs in `order` to false, then run the core search on `live_core`.

    Returns the pieces of `lower : Low low target`, or None if some step fails."""
    f = edge_fn(edges)
    steps = []
    for i in order:
        if not depends(f, i):
            return None
        ga = good_at(f, i, False)
        if ga is None:
            return None
        steps.append((i, ga))
        f = restrict(f, i, False)
    n = low - len(order) - 1
    got = core_ok(f, sorted(live_core), n)
    if got is None:
        return None
    cols, roots = got
    return {"steps": steps, "n": n, "cols": cols, "roots": roots}


def slice_count(roots):
    return max(len(pairs(list(ws))) for ws in sublists(roots))


def lower_term(pl):
    inner = "(target)"
    for i, _ in pl["steps"]:
        inner = f"(rs {i} false {inner})"
    m = slice_count(pl["roots"])
    core = (f"(CoreSearch.lower (n := {pl['n']}) (f := {inner}) {json.dumps(pl['cols']).replace(',', ', ')} "
            f"{json.dumps(pl['roots']).replace(',', ', ')} (by decide +kernel) (by decide +kernel) "
            f"(by unfold CoreSearch.Rep; decide +kernel) (CoreSearch.replay_split (m := {m}) (by decide +kernel) "
            f"(by decide +kernel) (by intro i hi; interval_cases i <;> decide +kernel)))")
    term = core
    for i, (a, b, d) in reversed(pl["steps"]):
        term = f"(one {i} false (good_at {a} {b} {d} (by decide +kernel)) {term})"
    return term


def emit(skeleton, template, name, edges, witness, low, pl):
    tmpl = open(template).read()
    tname = tmpl.split("namespace PEqualNP.Outside.", 1)[1].split("\n", 1)[0]
    core = tmpl.split("end CoreSearch\n", 1)[0].replace(tname, f"{name}_aux") + "end CoreSearch\n"
    m = len(witness)
    out_wire = 8 + m - 1
    target = " || ".join(f"(x {u} && x {v})" for u, v in edges)
    wit = ", ".join(f"⟨.{op}, [{a}, {b}]⟩" for op, a, b in witness)
    flat = ", ".join(str(v) for e in edges for v in e)
    sk = open(skeleton).read()
    stmt = sk[sk.index(f"theorem PEqualNP.Outside.{name} "):sk.rindex(":= by")]
    E = f"([{flat}] : List ℕ)"
    rhs = (f"decide (∃ i < {E}.length / 2, (List.ofFn x).getD ({E}.getD (2 * i) 0) false = true ∧ "
           f"(List.ofFn x).getD ({E}.getD (2 * i + 1) 0) false = true)")
    opts = "set_option maxRecDepth 16000 in\nset_option maxHeartbeats 0 in\n"
    return (core + f"def target : F := fun x => {target}\n\n" + opts
            + f"theorem lower : Low {low} target := {lower_term(pl)}\n\n"
            + f"def witness : List Gate := [{wit}]\n\n"
            + "theorem witness_ok : ∀ g ∈ witness, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by\n  simp [witness]\n\n"
            + opts + f"theorem witness_eval : ∀ x : X, Circuit.eval ⟨witness, {out_wire}⟩ (List.ofFn x) = target x := by\n  decide +kernel\n\n"
            + opts + f"theorem target_eq : ∀ x : X, target x = {rhs} := by\n  decide +kernel\n\n"
            + f"end PEqualNP.Outside.{name}_aux\n\nopen PEqualNP.Outside.{name}_aux in\n"
            + stmt + ":= by\n  intro gates o hg _ he\n"
            + f"  by_cases hs : {m} ≤ gates.length\n"
            + f"  · exact ⟨witness, {out_wire}, witness_ok, hs, fun x => (witness_eval x).trans (target_eq x)⟩\n"
            + "  · exact ⟨gates, o, all_not_not lower gates o hg (by omega)\n"
            + "      (fun x => (he x).trans (target_eq x).symm), le_rfl, he⟩\n")


def edges_of(skeleton):
    s = open(skeleton).read()
    a = s.split("decide (∃ i < ([", 1)[1].split("]", 1)[0]
    a = [int(v) for v in a.split(",")]
    return [(a[i], a[i + 1]) for i in range(0, len(a), 2)]


if __name__ == "__main__":
    # notgen.py SKELETON TEMPLATE NAME WITNESS_JSON LOW LIVE_CORE ORDER > out.lean
    sk, tp, name, wj, low = sys.argv[1:6]
    live = json.loads(sys.argv[6]); order = json.loads(sys.argv[7])
    edges = edges_of(sk)
    witness = [tuple(g) for g in json.load(open(wj))]
    f = edge_fn(edges)

    def run(x):
        w = [(x >> v) & 1 == 1 for v in range(8)]
        for op, a, b in witness:
            w.append(w[a] and w[b] if op == "and" else w[a] or w[b])
        return w[-1]

    assert all(run(x) == f(x) for x in range(256)), "witness does not compute the edge function"
    pl = plan(edges, int(low), live, order)
    if pl is None:
        sys.exit("plan failed: core search found a circuit or a restriction is not valid")
    sys.stdout.write(emit(sk, tp, name, edges, witness, int(low), pl))
