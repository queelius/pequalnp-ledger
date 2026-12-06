#!/usr/bin/env python3
import itertools, json, pathlib

A = [m for m in range(32) if bin(m).count("1") in (1, 2)]
B = [m for m in range(32) if bin(m).count("1") == 3]
assert len(A) == 15 and len(B) == 10
fullA = (1 << 15) - 1
fullB = (1 << 10) - 1

litA = [0] * 10
litB = [0] * 10
for i in range(5):
    for a in range(15):
        if ((A[a] >> i) & 1) == 0: litA[i] |= (1 << a)
        else: litA[5 + i] |= (1 << a)
    for b in range(10):
        if ((B[b] >> i) & 1) == 1: litB[i] |= (1 << b)
        else: litB[5 + i] |= (1 << b)

perms = list(itertools.permutations(range(5)))
A_idx = {v: i for i, v in enumerate(A)}
B_idx = {v: i for i, v in enumerate(B)}

permA = [[A_idx[sum((1 << p[i]) for i in range(5) if (A[a] >> i) & 1)] for a in range(15)] for p in perms]
permB = [[B_idx[sum((1 << p[i]) for i in range(5) if (B[b] >> i) & 1)] for b in range(10)] for p in perms]
invP = [next(j for j in range(120) if all(perms[j][perms[i][k]] == k for k in range(5))) for i in range(120)]
pullA = [[permA[invP[pi]][k] for k in range(15)] for pi in range(120)]
pullB = [[permB[invP[pi]][k] for k in range(10)] for pi in range(120)]

def applyB(pi, b):
    out = 0
    for k in range(10):
        if (b >> pullB[pi][k]) & 1: out |= (1 << k)
    return out

def applyA(pi, a):
    out = 0
    for k in range(15):
        if (a >> pullA[pi][k]) & 1: out |= (1 << k)
    return out

canonIdx = [0] * 1024
canonPerm = [0] * 1024
canonRep = []
for b in range(1, 1024):
    best, bestPi = 10**9, 0
    for pi in range(120):
        nb = applyB(pi, b)
        if nb < best: best, bestPi = nb, pi
    if best not in canonRep: canonRep.append(best)
    canonIdx[b] = canonRep.index(best)
    canonPerm[b] = bestPi
for oid, rep in enumerate(canonRep):
    canonPerm[rep] = 0

nOrb = len(canonRep)
assert nOrb == 33
fullOrb = canonIdx[fullB]
assert fullOrb == 32

orbStab = [[pi for pi in range(120) if applyB(pi, rep) == rep] for rep in canonRep]
orbSplits = []
for oid, b in enumerate(canonRep):
    seen, sps = set(), []
    b1 = (b - 1) & b
    while b1 > 0:
        b2 = b ^ b1
        if b1 <= b2:
            mn = min(min(applyB(pi, b1), applyB(pi, b2)) for pi in orbStab[oid])
            if mn not in seen:
                seen.add(mn)
                sps.append((b1, b2, canonIdx[b1], invP[canonPerm[b1]], canonIdx[b2], invP[canonPerm[b2]]))
        b1 = (b1 - 1) & b
    orbSplits.append(sps)

U = [[[] for _ in range(nOrb)] for _ in range(14)]
with open("/tmp/pnp-goal/probe576/cert576_v2.txt") as f:
    for line in f:
        parts = list(map(int, line.split()))
        U[parts[0]][parts[1]] = parts[3:3 + parts[2]]

for s in range(2, 14):
    for oid in range(nOrb):
        if U[s][oid]: continue
        reachable = bool(U[s - 1][oid])
        for s1 in range(1, s // 2 + 1):
            if U[s1][oid] and U[s - s1][oid]: reachable = True
        for (_, _, o1, _, o2, _) in orbSplits[oid]:
            for s1 in range(1, s):
                if U[s1][o1] and U[s - s1][o2]: reachable = True
        if reachable:
            U[s][oid] = [0]

def m15_lit(v):
    bits = ",".join("T" if (v >> i) & 1 else "F" for i in range(15))
    return f"⟨{bits}⟩"

def m10_lit(v):
    bits = ",".join("T" if (v >> i) & 1 else "F" for i in range(10))
    return f"⟨{bits}⟩"

def gen_bintree_str(var, vals, lo, hi):
    if lo == hi: return vals[lo]
    mid = (lo + hi) // 2
    return f"(if {var} <= {mid} then {gen_bintree_str(var, vals, lo, mid)} else {gen_bintree_str(var, vals, mid + 1, hi)})"

def gen_mask10_tree(vals, bit=9, prefix=0):
    # vals[b] for b in 0..1023
    if bit < 0:
        return str(vals[prefix])
    lo = gen_mask10_tree(vals, bit - 1, prefix)
    hi = gen_mask10_tree(vals, bit - 1, prefix | (1 << bit))
    if lo == hi:
        return lo
    return f"(if b.b{bit} then {hi} else {lo})"

stmt_json = json.loads(pathlib.Path("/tmp/pnp-goal/lemmas/L-clb-576.json").read_text())
formal_stmt = stmt_json["formal_statement"]

lines = []
lines.append("import PEqualNP.Defs")
lines.append("")
lines.append("namespace L_clb_576_proof")
lines.append("")
lines.append("open PEqualNP.MetaComplexity")
lines.append("")
lines.append("private abbrev T : Bool := true")
lines.append("private abbrev F : Bool := false")
lines.append("")
lines.append("""private def allPow2 : Nat → Nat → (Nat → Bool) → Bool
  | 0, base, f => f base
  | d + 1, base, f => allPow2 d base f && allPow2 d (base + 2 ^ d) f

private theorem allPow2_spec : ∀ (d base : Nat) (f : Nat → Bool),
    allPow2 d base f = true → ∀ k, base ≤ k → k < base + 2 ^ d → f k = true
  | 0, base, f, h, k, h1, h2 => by
    have heq : k = base := by omega
    subst heq; exact h
  | d + 1, base, f, h, k, h1, h2 => by
    rcases Bool.and_eq_true_iff.mp h with ⟨hl, hr⟩
    by_cases hmid : k < base + 2 ^ d
    · exact allPow2_spec d base f hl k h1 hmid
    · exact allPow2_spec d (base + 2 ^ d) f hr k (by omega) (by rw [Nat.pow_succ] at h2; omega)

private def allBelowD (d n : Nat) (f : Nat → Bool) : Bool :=
  allPow2 d 0 (fun k => if k < n then f k else true)

private theorem allBelowD_spec {d n : Nat} {f : Nat → Bool} (hn : n ≤ 2 ^ d)
    (h : allBelowD d n f = true) : ∀ k < n, f k = true := by
  intro k hk
  have h1 := allPow2_spec d 0 _ h k (Nat.zero_le k) (by omega)
  simpa [hk] using h1

private def allList {α : Type} (L : List α) (f : α → Bool) : Bool :=
  match L with
  | [] => true
  | x :: xs => if f x then allList xs f else false

private theorem allList_spec {α : Type} {L : List α} {f : α → Bool} (h : allList L f = true) :
    ∀ x ∈ L, f x = true := by
  induction L with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allList] at h
    by_cases hy : f y = true
    · simp only [hy, ↓reduceIte] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hy
      · exact ih h x hx
    · simp [hy] at h

private def getAt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => getAt xs k

private theorem getAt_mem {α : Type} : ∀ (L : List α) (k : Nat) (x : α), getAt L k = some x → x ∈ L
  | [], _, _, h => by cases h
  | y :: ys, 0, x, h => by simp [getAt] at h; subst h; exact List.mem_cons_self
  | y :: ys, k + 1, x, h => List.mem_cons_of_mem _ (getAt_mem ys k x h)

private structure Mask15 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  b10 : Bool
  b11 : Bool
  b12 : Bool
  b13 : Bool
  b14 : Bool
  deriving DecidableEq

private def Mask15.full : Mask15 := ⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩

private def Mask15.sub (m u : Mask15) : Bool :=
  (!m.b0 || u.b0) && (!m.b1 || u.b1) && (!m.b2 || u.b2) && (!m.b3 || u.b3) && (!m.b4 || u.b4) &&
  (!m.b5 || u.b5) && (!m.b6 || u.b6) && (!m.b7 || u.b7) && (!m.b8 || u.b8) && (!m.b9 || u.b9) &&
  (!m.b10 || u.b10) && (!m.b11 || u.b11) && (!m.b12 || u.b12) && (!m.b13 || u.b13) && (!m.b14 || u.b14)

private def Mask15.lor (a b : Mask15) : Mask15 :=
  ⟨a.b0||b.b0, a.b1||b.b1, a.b2||b.b2, a.b3||b.b3, a.b4||b.b4,
   a.b5||b.b5, a.b6||b.b6, a.b7||b.b7, a.b8||b.b8, a.b9||b.b9,
   a.b10||b.b10, a.b11||b.b11, a.b12||b.b12, a.b13||b.b13, a.b14||b.b14⟩

private def Mask15.land (a b : Mask15) : Mask15 :=
  ⟨a.b0&&b.b0, a.b1&&b.b1, a.b2&&b.b2, a.b3&&b.b3, a.b4&&b.b4,
   a.b5&&b.b5, a.b6&&b.b6, a.b7&&b.b7, a.b8&&b.b8, a.b9&&b.b9,
   a.b10&&b.b10, a.b11&&b.b11, a.b12&&b.b12, a.b13&&b.b13, a.b14&&b.b14⟩

private def Mask15.get (m : Mask15) (k : Nat) : Bool :=
  match k with
  | 0 => m.b0 | 1 => m.b1 | 2 => m.b2 | 3 => m.b3 | 4 => m.b4
  | 5 => m.b5 | 6 => m.b6 | 7 => m.b7 | 8 => m.b8 | 9 => m.b9
  | 10 => m.b10 | 11 => m.b11 | 12 => m.b12 | 13 => m.b13 | _ => m.b14

private theorem bool_imp_iff (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

private theorem Mask15.ext {a b : Mask15} (h : ∀ i : Fin 15, a.get i.val = b.get i.val) : a = b := by
  cases a; cases b
  have h0 := h ⟨0, by decide⟩; have h1 := h ⟨1, by decide⟩; have h2 := h ⟨2, by decide⟩
  have h3 := h ⟨3, by decide⟩; have h4 := h ⟨4, by decide⟩; have h5 := h ⟨5, by decide⟩
  have h6 := h ⟨6, by decide⟩; have h7 := h ⟨7, by decide⟩; have h8 := h ⟨8, by decide⟩
  have h9 := h ⟨9, by decide⟩; have h10 := h ⟨10, by decide⟩; have h11 := h ⟨11, by decide⟩
  have h12 := h ⟨12, by decide⟩; have h13 := h ⟨13, by decide⟩; have h14 := h ⟨14, by decide⟩
  simp only [Mask15.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14; rfl

private theorem Mask15.sub_iff (m u : Mask15) :
    m.sub u = true ↔ ∀ i : Fin 15, m.get i.val = true → u.get i.val = true := by
  simp only [Mask15.sub, Bool.and_eq_true, bool_imp_iff]
  constructor
  · intro h i
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
    | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8 | 9 => exact h9
    | 10 => exact h10 | 11 => exact h11 | 12 => exact h12 | 13 => exact h13 | 14 => exact h14
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h ⟨0, by decide⟩, h ⟨1, by decide⟩⟩, h ⟨2, by decide⟩⟩, h ⟨3, by decide⟩⟩,
      h ⟨4, by decide⟩⟩, h ⟨5, by decide⟩⟩, h ⟨6, by decide⟩⟩, h ⟨7, by decide⟩⟩, h ⟨8, by decide⟩⟩,
      h ⟨9, by decide⟩⟩, h ⟨10, by decide⟩⟩, h ⟨11, by decide⟩⟩, h ⟨12, by decide⟩⟩, h ⟨13, by decide⟩⟩,
      h ⟨14, by decide⟩⟩

private theorem Mask15.sub_trans {a b c : Mask15} (h1 : a.sub b = true) (h2 : b.sub c = true) : a.sub c = true :=
  (Mask15.sub_iff _ _).mpr (fun i hi => (Mask15.sub_iff _ _).mp h2 i ((Mask15.sub_iff _ _).mp h1 i hi))

private theorem Mask15.lor_get (a b : Mask15) (i : Fin 15) : (a.lor b).get i.val = (a.get i.val || b.get i.val) := by
  rcases i with ⟨v, hv⟩; match v with
  | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14 => rfl

private theorem Mask15.land_get (a b : Mask15) (i : Fin 15) : (a.land b).get i.val = (a.get i.val && b.get i.val) := by
  rcases i with ⟨v, hv⟩; match v with
  | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14 => rfl

private theorem Mask15.lor_comm (a b : Mask15) : a.lor b = b.lor a :=
  Mask15.ext fun i => by rw [Mask15.lor_get, Mask15.lor_get, Bool.or_comm]

private theorem Mask15.land_comm (a b : Mask15) : a.land b = b.land a :=
  Mask15.ext fun i => by rw [Mask15.land_get, Mask15.land_get, Bool.and_comm]

private theorem Mask15.sub_lor {a1 a2 u1 u2 : Mask15} (h1 : a1.sub u1 = true) (h2 : a2.sub u2 = true) :
    (a1.lor a2).sub (u1.lor u2) = true := by
  rw [Mask15.sub_iff]; intro i hi; rw [Mask15.lor_get] at hi ⊢
  rcases Bool.or_eq_true_iff.mp hi with h | h
  · simp [(Mask15.sub_iff _ _).mp h1 i h]
  · simp [(Mask15.sub_iff _ _).mp h2 i h]

private theorem Mask15.sub_land {a1 a2 u1 u2 : Mask15} (h1 : a1.sub u1 = true) (h2 : a2.sub u2 = true) :
    (a1.land a2).sub (u1.land u2) = true := by
  rw [Mask15.sub_iff]; intro i hi; rw [Mask15.land_get] at hi ⊢
  rcases Bool.and_eq_true_iff.mp hi with ⟨ha, hb⟩
  simp [(Mask15.sub_iff _ _).mp h1 i ha, (Mask15.sub_iff _ _).mp h2 i hb]

private theorem Mask15.sub_land_left (a b : Mask15) : (a.land b).sub a = true := by
  rw [Mask15.sub_iff]; intro i hi; rw [Mask15.land_get] at hi; exact (Bool.and_eq_true_iff.mp hi).1

private theorem Mask15.sub_land_right (a b : Mask15) : (a.land b).sub b = true := by
  rw [Mask15.sub_iff]; intro i hi; rw [Mask15.land_get] at hi; exact (Bool.and_eq_true_iff.mp hi).2

private theorem Mask15.sub_full (m : Mask15) : m.sub Mask15.full = true := by
  rw [Mask15.sub_iff]; intro i _; rcases i with ⟨v, hv⟩; match v with
  | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14 => rfl

private structure Mask10 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  deriving DecidableEq

private def Mask10.zero : Mask10 := ⟨F,F,F,F,F,F,F,F,F,F⟩
private def Mask10.full : Mask10 := ⟨T,T,T,T,T,T,T,T,T,T⟩

private def Mask10.sub (m u : Mask10) : Bool :=
  (!m.b0 || u.b0) && (!m.b1 || u.b1) && (!m.b2 || u.b2) && (!m.b3 || u.b3) && (!m.b4 || u.b4) &&
  (!m.b5 || u.b5) && (!m.b6 || u.b6) && (!m.b7 || u.b7) && (!m.b8 || u.b8) && (!m.b9 || u.b9)

private def Mask10.lor (a b : Mask10) : Mask10 :=
  ⟨a.b0||b.b0, a.b1||b.b1, a.b2||b.b2, a.b3||b.b3, a.b4||b.b4,
   a.b5||b.b5, a.b6||b.b6, a.b7||b.b7, a.b8||b.b8, a.b9||b.b9⟩

private def Mask10.land (a b : Mask10) : Mask10 :=
  ⟨a.b0&&b.b0, a.b1&&b.b1, a.b2&&b.b2, a.b3&&b.b3, a.b4&&b.b4,
   a.b5&&b.b5, a.b6&&b.b6, a.b7&&b.b7, a.b8&&b.b8, a.b9&&b.b9⟩

private def Mask10.sdiff (a b : Mask10) : Mask10 :=
  ⟨a.b0&&!b.b0, a.b1&&!b.b1, a.b2&&!b.b2, a.b3&&!b.b3, a.b4&&!b.b4,
   a.b5&&!b.b5, a.b6&&!b.b6, a.b7&&!b.b7, a.b8&&!b.b8, a.b9&&!b.b9⟩

private def Mask10.get (m : Mask10) (k : Nat) : Bool :=
  match k with
  | 0 => m.b0 | 1 => m.b1 | 2 => m.b2 | 3 => m.b3 | 4 => m.b4
  | 5 => m.b5 | 6 => m.b6 | 7 => m.b7 | 8 => m.b8 | _ => m.b9

private theorem Mask10.ext {a b : Mask10} (h : ∀ i : Fin 10, a.get i.val = b.get i.val) : a = b := by
  cases a; cases b
  have h0 := h ⟨0, by decide⟩; have h1 := h ⟨1, by decide⟩; have h2 := h ⟨2, by decide⟩
  have h3 := h ⟨3, by decide⟩; have h4 := h ⟨4, by decide⟩; have h5 := h ⟨5, by decide⟩
  have h6 := h ⟨6, by decide⟩; have h7 := h ⟨7, by decide⟩; have h8 := h ⟨8, by decide⟩
  have h9 := h ⟨9, by decide⟩
  simp only [Mask10.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl

private theorem Mask10.sub_iff (m u : Mask10) :
    m.sub u = true ↔ ∀ i : Fin 10, m.get i.val = true → u.get i.val = true := by
  simp only [Mask10.sub, Bool.and_eq_true, bool_imp_iff]
  constructor
  · intro h i
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
    | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8 | 9 => exact h9
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h ⟨0, by decide⟩, h ⟨1, by decide⟩⟩, h ⟨2, by decide⟩⟩, h ⟨3, by decide⟩⟩,
      h ⟨4, by decide⟩⟩, h ⟨5, by decide⟩⟩, h ⟨6, by decide⟩⟩, h ⟨7, by decide⟩⟩, h ⟨8, by decide⟩⟩,
      h ⟨9, by decide⟩⟩

private theorem Mask10.lor_get (a b : Mask10) (i : Fin 10) : (a.lor b).get i.val = (a.get i.val || b.get i.val) := by
  rcases i with ⟨v, hv⟩; match v with | 0|1|2|3|4|5|6|7|8|9 => rfl

private theorem Mask10.land_get (a b : Mask10) (i : Fin 10) : (a.land b).get i.val = (a.get i.val && b.get i.val) := by
  rcases i with ⟨v, hv⟩; match v with | 0|1|2|3|4|5|6|7|8|9 => rfl

private theorem Mask10.sdiff_get (a b : Mask10) (i : Fin 10) : (a.sdiff b).get i.val = (a.get i.val && !b.get i.val) := by
  rcases i with ⟨v, hv⟩; match v with | 0|1|2|3|4|5|6|7|8|9 => rfl

private def allBool (f : Bool → Bool) : Bool := f false && f true

private theorem allBool_spec {f : Bool → Bool} (h : allBool f = true) (b : Bool) : f b = true := by
  rcases Bool.and_eq_true_iff.mp h with ⟨hf, ht⟩
  cases b <;> assumption

private def allMask10 (f : Mask10 → Bool) : Bool :=
  allBool fun b0 => allBool fun b1 => allBool fun b2 => allBool fun b3 => allBool fun b4 =>
  allBool fun b5 => allBool fun b6 => allBool fun b7 => allBool fun b8 => allBool fun b9 =>
    f ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩

private theorem allMask10_spec {f : Mask10 → Bool} (h : allMask10 f = true) (m : Mask10) : f m = true := by
  rcases m with ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩
  exact allBool_spec (allBool_spec (allBool_spec (allBool_spec (allBool_spec
    (allBool_spec (allBool_spec (allBool_spec (allBool_spec (allBool_spec h b0) b1) b2) b3) b4) b5) b6) b7) b8) b9

private structure Perm5 where
  q0 : Fin 5
  q1 : Fin 5
  q2 : Fin 5
  q3 : Fin 5
  q4 : Fin 5

private def Perm5.get (q : Perm5) (i : Fin 5) : Fin 5 :=
  match i.val with | 0 => q.q0 | 1 => q.q1 | 2 => q.q2 | 3 => q.q3 | _ => q.q4

private structure Perm15 where
  q0 : Nat
  q1 : Nat
  q2 : Nat
  q3 : Nat
  q4 : Nat
  q5 : Nat
  q6 : Nat
  q7 : Nat
  q8 : Nat
  q9 : Nat
  q10 : Nat
  q11 : Nat
  q12 : Nat
  q13 : Nat
  q14 : Nat

private def Perm15.get (q : Perm15) (k : Nat) : Nat :=
  match k with
  | 0 => q.q0 | 1 => q.q1 | 2 => q.q2 | 3 => q.q3 | 4 => q.q4
  | 5 => q.q5 | 6 => q.q6 | 7 => q.q7 | 8 => q.q8 | 9 => q.q9
  | 10 => q.q10 | 11 => q.q11 | 12 => q.q12 | 13 => q.q13 | _ => q.q14

private def applyP15 (q : Perm15) (m : Mask15) : Mask15 :=
  ⟨m.get q.q0, m.get q.q1, m.get q.q2, m.get q.q3, m.get q.q4,
   m.get q.q5, m.get q.q6, m.get q.q7, m.get q.q8, m.get q.q9,
   m.get q.q10, m.get q.q11, m.get q.q12, m.get q.q13, m.get q.q14⟩

private theorem applyP15_get (q : Perm15) (m : Mask15) (i : Fin 15) :
    (applyP15 q m).get i.val = m.get (q.get i.val) := by
  rcases i with ⟨v, hv⟩; match v with
  | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14 => rfl

private structure Perm10 where
  q0 : Nat
  q1 : Nat
  q2 : Nat
  q3 : Nat
  q4 : Nat
  q5 : Nat
  q6 : Nat
  q7 : Nat
  q8 : Nat
  q9 : Nat

private def Perm10.get (q : Perm10) (k : Nat) : Nat :=
  match k with
  | 0 => q.q0 | 1 => q.q1 | 2 => q.q2 | 3 => q.q3 | 4 => q.q4
  | 5 => q.q5 | 6 => q.q6 | 7 => q.q7 | 8 => q.q8 | _ => q.q9

private def applyP10 (q : Perm10) (m : Mask10) : Mask10 :=
  ⟨m.get q.q0, m.get q.q1, m.get q.q2, m.get q.q3, m.get q.q4,
   m.get q.q5, m.get q.q6, m.get q.q7, m.get q.q8, m.get q.q9⟩

private theorem applyP10_get (q : Perm10) (m : Mask10) (i : Fin 10) :
    (applyP10 q m).get i.val = m.get (q.get i.val) := by
  rcases i with ⟨v, hv⟩; match v with | 0|1|2|3|4|5|6|7|8|9 => rfl
""")

# vecA and vecB as direct Bool tuples!
def b5_lit(v):
    return "[" + ",".join("T" if (v >> i) & 1 else "F" for i in range(5)) + "]"
def vec_fn_lines(name, arr):
    out = [f"private def {name} (idx : Nat) (i : Fin 5) : Bool :="]
    out.append("  match idx, i.val with")
    for k, v in enumerate(arr):
        for i in range(5):
            if (v >> i) & 1:
                out.append(f"  | {k}, {i} => true")
    out.append("  | _, _ => false")
    return out

lines.extend(vec_fn_lines("vecANat", A))
lines.extend(vec_fn_lines("vecBNat", B))
lines.append("private def vecA (a : Fin 15) (i : Fin 5) : Bool := vecANat a.val i")
lines.append("private def vecB (b : Fin 10) (i : Fin 5) : Bool := vecBNat b.val i")
lines.append("")
lines.append("private theorem vecA_wt : ∀ a : Fin 15,")
lines.append("    1 ≤ (Finset.univ.filter (fun i : Fin 5 => vecA a i = true)).card ∧")
lines.append("    (Finset.univ.filter (fun i : Fin 5 => vecA a i = true)).card ≤ 2 := by decide")
lines.append("private theorem vecB_wt : ∀ b : Fin 10,")
lines.append("    (Finset.univ.filter (fun i : Fin 5 => vecB b i = true)).card = 3 := by decide")
lines.append("")

# litA and litB as Mask15 / Mask10
lines.append(f"private def litA (l : Nat) : Mask15 := {gen_bintree_str('l', [m15_lit(x) for x in litA], 0, 9)}")
lines.append(f"private def litB (l : Nat) : Mask10 := {gen_bintree_str('l', [m10_lit(x) for x in litB], 0, 9)}")
lines.append("")

# perm5, invP, permA, permB
p5_strs = ["⟨" + ",".join(str(x) for x in perms[pi]) + "⟩" for pi in range(120)]
pA_strs = ["⟨" + ",".join(str(x) for x in pullA[pi]) + "⟩" for pi in range(120)]
pB_strs = ["⟨" + ",".join(str(x) for x in pullB[pi]) + "⟩" for pi in range(120)]
lines.append(f"private def perm5Row (p : Nat) : Perm5 := {gen_bintree_str('p', p5_strs, 0, 119)}")
lines.append(f"private def invP (p : Nat) : Nat := {gen_bintree_str('p', [str(x) for x in invP], 0, 119)}")
lines.append(f"private def permARow (p : Nat) : Perm15 := {gen_bintree_str('p', pA_strs, 0, 119)}")
lines.append(f"private def permBRow (p : Nat) : Perm10 := {gen_bintree_str('p', pB_strs, 0, 119)}")
lines.append("private def perm5 (p : Nat) (i : Fin 5) : Fin 5 := (perm5Row p).get i")
lines.append("private def applyA (p : Nat) (m : Mask15) : Mask15 := applyP15 (permARow p) m")
lines.append("private def applyB (p : Nat) (m : Mask10) : Mask10 := applyP10 (permBRow p) m")
lines.append("")

lines.append("""private def checkPullA : Bool :=
  allBelowD 7 120 fun p => allBelowD 4 15 fun a =>
    let q := (permARow p).get a
    decide (q < 15) &&
    (vecANat q 0 == vecANat a (perm5 p 0)) &&
    (vecANat q 1 == vecANat a (perm5 p 1)) &&
    (vecANat q 2 == vecANat a (perm5 p 2)) &&
    (vecANat q 3 == vecANat a (perm5 p 3)) &&
    (vecANat q 4 == vecANat a (perm5 p 4))

private theorem checkPullA_ok : checkPullA = true := rfl

private theorem pullA_spec (p : Fin 120) (a : Fin 15) :
    (permARow p.val).get a.val < 15 ∧ ∀ i : Fin 5,
      vecANat ((permARow p.val).get a.val) i = vecANat a.val (perm5 p.val i) := by
  have h := allBelowD_spec (by omega : 15 ≤ 2 ^ 4) (allBelowD_spec (by omega : 120 ≤ 2 ^ 7) checkPullA_ok p.val p.isLt) a.val a.isLt
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h4⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h3⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h2⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h1⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨hlt, h0⟩
  refine ⟨of_decide_eq_true hlt, fun i => ?_⟩
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact beq_iff_eq.mp h0 | 1 => exact beq_iff_eq.mp h1 | 2 => exact beq_iff_eq.mp h2
  | 3 => exact beq_iff_eq.mp h3 | 4 => exact beq_iff_eq.mp h4

private def checkPullB : Bool :=
  allBelowD 7 120 fun p => allBelowD 4 10 fun b =>
    let q := (permBRow p).get b
    decide (q < 10) &&
    (vecBNat q 0 == vecBNat b (perm5 p 0)) &&
    (vecBNat q 1 == vecBNat b (perm5 p 1)) &&
    (vecBNat q 2 == vecBNat b (perm5 p 2)) &&
    (vecBNat q 3 == vecBNat b (perm5 p 3)) &&
    (vecBNat q 4 == vecBNat b (perm5 p 4))

private theorem checkPullB_ok : checkPullB = true := rfl

private theorem pullB_spec (p : Fin 120) (b : Fin 10) :
    (permBRow p.val).get b.val < 10 ∧ ∀ i : Fin 5,
      vecBNat ((permBRow p.val).get b.val) i = vecBNat b.val (perm5 p.val i) := by
  have h := allBelowD_spec (by omega : 10 ≤ 2 ^ 4) (allBelowD_spec (by omega : 120 ≤ 2 ^ 7) checkPullB_ok p.val p.isLt) b.val b.isLt
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h4⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h3⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h2⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h1⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨hlt, h0⟩
  refine ⟨of_decide_eq_true hlt, fun i => ?_⟩
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact beq_iff_eq.mp h0 | 1 => exact beq_iff_eq.mp h1 | 2 => exact beq_iff_eq.mp h2
  | 3 => exact beq_iff_eq.mp h3 | 4 => exact beq_iff_eq.mp h4

private def checkInvP : Bool :=
  allBelowD 7 120 fun p =>
    decide (invP p < 120) && allBelowD 4 15 fun a => ((permARow p).get ((permARow (invP p)).get a) == a)

private theorem checkInvP_ok : checkInvP = true := rfl

private theorem invP_lt (p : Fin 120) : invP p.val < 120 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (allBelowD_spec (by omega : 120 ≤ 2 ^ 7) checkInvP_ok p.val p.isLt)).1

private theorem applyA_inv (p : Fin 120) (m : Mask15) :
    applyA (invP p.val) (applyA p.val m) = m := by
  apply Mask15.ext; intro i
  rw [applyA, applyP15_get]
  have hlt : (permARow (invP p.val)).get i.val < 15 := (pullA_spec ⟨invP p.val, invP_lt p⟩ i).1
  have hget := applyP15_get (permARow p.val) m ⟨(permARow (invP p.val)).get i.val, hlt⟩
  rw [applyA, hget]
  have h := (Bool.and_eq_true_iff.mp (allBelowD_spec (by omega : 120 ≤ 2 ^ 7) checkInvP_ok p.val p.isLt)).2
  have heq : (permARow p.val).get ((permARow (invP p.val)).get i.val) = i.val :=
    beq_iff_eq.mp (allBelowD_spec (by omega : 15 ≤ 2 ^ 4) h i.val i.isLt)
  rw [heq]

private theorem applyA_zero (m : Mask15) : applyA 0 m = m := by
  cases m; rfl

private theorem subMask_applyA (p : Fin 120) {m u : Mask15} (h : m.sub u = true) :
    (applyA p.val m).sub (applyA p.val u) = true := by
  rw [Mask15.sub_iff]; intro i hi
  rw [applyA, applyP15_get] at hi ⊢
  have hlt : (permARow p.val).get i.val < 15 := (pullA_spec p i).1
  exact (Mask15.sub_iff _ _).mp h ⟨(permARow p.val).get i.val, hlt⟩ hi

private theorem subMask_applyB (p : Fin 120) {m u : Mask10} (h : m.sub u = true) :
    (applyB p.val m).sub (applyB p.val u) = true := by
  rw [Mask10.sub_iff]; intro i hi
  rw [applyB, applyP10_get] at hi ⊢
  have hlt : (permBRow p.val).get i.val < 10 := (pullB_spec p i).1
  exact (Mask10.sub_iff _ _).mp h ⟨(permBRow p.val).get i.val, hlt⟩ hi

private def domList (m : Mask15) : List Mask15 → Bool
  | [] => false
  | u :: us => if m.sub u then true else domList m us

private theorem domList_iff (m : Mask15) (L : List Mask15) :
    domList m L = true ↔ ∃ u ∈ L, m.sub u = true := by
  induction L with
  | nil => simp [domList]
  | cons u us ih =>
    simp only [domList, List.mem_cons]
    by_cases h : m.sub u = true
    · simp [h]
    · simp [h, ih]

private def renameF (p : Nat) : DMFormula 5 → DMFormula 5
  | DMFormula.lit i pol => DMFormula.lit (perm5 p i) pol
  | DMFormula.and φ ψ => DMFormula.and (renameF p φ) (renameF p ψ)
  | DMFormula.or φ ψ => DMFormula.or (renameF p φ) (renameF p ψ)

private theorem renameF_leaves (p : Nat) (φ : DMFormula 5) : (renameF p φ).leaves = φ.leaves := by
  induction φ with
  | lit _ _ => rfl
  | and _ _ ih1 ih2 => simp [renameF, DMFormula.leaves, ih1, ih2]
  | or _ _ ih1 ih2 => simp [renameF, DMFormula.leaves, ih1, ih2]

private theorem renameF_eval (p : Nat) (φ : DMFormula 5) (x : Fin 5 → Bool) :
    (renameF p φ).eval x = φ.eval (fun i => x (perm5 p i)) := by
  induction φ with
  | lit _ pol => cases pol <;> rfl
  | and _ _ ih1 ih2 => simp [renameF, DMFormula.eval, ih1, ih2]
  | or _ _ ih1 ih2 => simp [renameF, DMFormula.eval, ih1, ih2]

private def maskA (φ : DMFormula 5) : Mask15 :=
  ⟨!φ.eval (vecANat 0), !φ.eval (vecANat 1), !φ.eval (vecANat 2), !φ.eval (vecANat 3), !φ.eval (vecANat 4),
   !φ.eval (vecANat 5), !φ.eval (vecANat 6), !φ.eval (vecANat 7), !φ.eval (vecANat 8), !φ.eval (vecANat 9),
   !φ.eval (vecANat 10), !φ.eval (vecANat 11), !φ.eval (vecANat 12), !φ.eval (vecANat 13), !φ.eval (vecANat 14)⟩

private def maskB (φ : DMFormula 5) : Mask10 :=
  ⟨φ.eval (vecBNat 0), φ.eval (vecBNat 1), φ.eval (vecBNat 2), φ.eval (vecBNat 3), φ.eval (vecBNat 4),
   φ.eval (vecBNat 5), φ.eval (vecBNat 6), φ.eval (vecBNat 7), φ.eval (vecBNat 8), φ.eval (vecBNat 9)⟩

private theorem maskA_get (φ : DMFormula 5) (i : Fin 15) : (maskA φ).get i.val = !φ.eval (vecANat i.val) := by
  rcases i with ⟨v, hv⟩; match v with
  | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14 => rfl

private theorem maskB_get (φ : DMFormula 5) (i : Fin 10) : (maskB φ).get i.val = φ.eval (vecBNat i.val) := by
  rcases i with ⟨v, hv⟩; match v with | 0|1|2|3|4|5|6|7|8|9 => rfl

private theorem maskA_rename (p : Fin 120) (φ : DMFormula 5) : maskA (renameF p.val φ) = applyA p.val (maskA φ) := by
  apply Mask15.ext; intro i
  rw [maskA_get, applyA, applyP15_get]
  have hspec := pullA_spec p i
  rw [maskA_get φ ⟨(permARow p.val).get i.val, hspec.1⟩, renameF_eval]
  congr 2; funext j; exact (hspec.2 j).symm

private theorem maskB_rename (p : Fin 120) (φ : DMFormula 5) : maskB (renameF p.val φ) = applyB p.val (maskB φ) := by
  apply Mask10.ext; intro i
  rw [maskB_get, applyB, applyP10_get]
  have hspec := pullB_spec p i
  rw [maskB_get φ ⟨(permBRow p.val).get i.val, hspec.1⟩, renameF_eval]
  congr 1; funext j; exact (hspec.2 j).symm

private theorem maskA_and (φ ψ : DMFormula 5) : maskA (DMFormula.and φ ψ) = (maskA φ).lor (maskA ψ) :=
  Mask15.ext fun i => by rw [maskA_get, Mask15.lor_get, maskA_get, maskA_get, DMFormula.eval, Bool.not_and]

private theorem maskB_and (φ ψ : DMFormula 5) : maskB (DMFormula.and φ ψ) = (maskB φ).land (maskB ψ) :=
  Mask10.ext fun i => by rw [maskB_get, Mask10.land_get, maskB_get, maskB_get, DMFormula.eval]

private theorem maskA_or (φ ψ : DMFormula 5) : maskA (DMFormula.or φ ψ) = (maskA φ).land (maskA ψ) :=
  Mask15.ext fun i => by rw [maskA_get, Mask15.land_get, maskA_get, maskA_get, DMFormula.eval, Bool.not_or]

private theorem maskB_or (φ ψ : DMFormula 5) : maskB (DMFormula.or φ ψ) = (maskB φ).lor (maskB ψ) :=
  Mask10.ext fun i => by rw [maskB_get, Mask10.lor_get, maskB_get, maskB_get, DMFormula.eval]

private theorem maskA_lit : ∀ (i : Fin 5) (pol : Bool),
    maskA (DMFormula.lit i pol) = litA (if pol then i.val else 5 + i.val) := by decide
private theorem maskB_lit : ∀ (i : Fin 5) (pol : Bool),
    maskB (DMFormula.lit i pol) = litB (if pol then i.val else 5 + i.val) := by decide
""")

# Orbit tables on Mask10!
lines.append(f"private def canonRep (o : Nat) : Mask10 := {gen_bintree_str('o', [m10_lit(x) for x in canonRep], 0, nOrb - 1)}")
lines.append(f"private def canonIdx (b : Mask10) : Nat := {gen_mask10_tree(canonIdx)}")
lines.append(f"private def canonPerm (b : Mask10) : Nat := {gen_mask10_tree(canonPerm)}")
lines.append("")
lines.append("""private def checkCanon : Bool :=
  allMask10 fun b =>
    if b == Mask10.zero then true
    else decide (canonIdx b < 33) && decide (canonPerm b < 120) && (applyB (canonPerm b) b == canonRep (canonIdx b))

private theorem checkCanon_ok : checkCanon = true := rfl

private theorem canon_spec (b : Mask10) (hb : b ≠ Mask10.zero) :
    canonIdx b < 33 ∧ canonPerm b < 120 ∧ applyB (canonPerm b) b = canonRep (canonIdx b) := by
  have h := allMask10_spec checkCanon_ok b
  have h0 : (b == Mask10.zero) = false := beq_false_of_ne hb
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h12, h3⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨h1, h2⟩
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, beq_iff_eq.mp h3⟩

private def checkCanonSelf : Bool :=
  allBelowD 6 33 fun o =>
    let rep := canonRep o
    (rep != Mask10.zero) && (canonIdx rep == o) && (canonPerm rep == 0)

private theorem checkCanonSelf_ok : checkCanonSelf = true := rfl

private theorem canonRep_self (o : Fin 33) :
    canonRep o.val ≠ Mask10.zero ∧ canonIdx (canonRep o.val) = o.val ∧ canonPerm (canonRep o.val) = 0 := by
  have h := allBelowD_spec (by omega : 33 ≤ 2 ^ 6) checkCanonSelf_ok o.val o.isLt
  rcases Bool.and_eq_true_iff.mp h with ⟨h12, h3⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨h1, h2⟩
  refine ⟨?_, beq_iff_eq.mp h2, beq_iff_eq.mp h3⟩
  intro heq; simp [heq] at h1
""")

stab_strs = ["[" + ", ".join(str(pi) for pi in orbStab[oid]) + "]" for oid in range(nOrb)]
lines.append(f"private def orbStab (o : Nat) : List Nat := {gen_bintree_str('o', stab_strs, 0, nOrb - 1)}")
split_strs = []
for oid in range(nOrb):
    items = [f"({m10_lit(b1)}, {m10_lit(b2)}, {o1}, {p1inv}, {o2}, {p2inv})" for (b1, b2, o1, p1inv, o2, p2inv) in orbSplits[oid]]
    split_strs.append("[" + ", ".join(items) + "]")
lines.append("private abbrev Split := Mask10 × Mask10 × Nat × Nat × Nat × Nat")
lines.append(f"private def orbSplits (o : Nat) : List Split := {gen_bintree_str('o', split_strs, 0, nOrb - 1)}")
lines.append("")
lines.append("""private def checkStabWf : Bool :=
  allBelowD 6 33 fun o =>
    allList (orbStab o) fun p => decide (p < 120) && (applyB p (canonRep o) == canonRep o)

private theorem checkStabWf_ok : checkStabWf = true := rfl

private theorem stab_spec (o : Fin 33) (p : Nat) (hp : p ∈ orbStab o.val) :
    p < 120 ∧ applyB p (canonRep o.val) = canonRep o.val := by
  have h := allList_spec (allBelowD_spec (by omega : 33 ≤ 2 ^ 6) checkStabWf_ok o.val o.isLt) p hp
  rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
  exact ⟨of_decide_eq_true h1, beq_iff_eq.mp h2⟩

private def checkSplitsWf : Bool :=
  allBelowD 6 33 fun o =>
    allList (orbSplits o) fun sp =>
      (sp.1 != Mask10.zero) && (sp.2.1 != Mask10.zero) &&
      (sp.2.2.1 == canonIdx sp.1) && (sp.2.2.2.1 == invP (canonPerm sp.1)) &&
      (sp.2.2.2.2.1 == canonIdx sp.2.1) && (sp.2.2.2.2.2 == invP (canonPerm sp.2.1))

private theorem checkSplitsWf_ok : checkSplitsWf = true := rfl

private theorem splits_wf (o : Fin 33) (sp : Split) (hsp : sp ∈ orbSplits o.val) :
    sp.1 ≠ Mask10.zero ∧ sp.2.1 ≠ Mask10.zero ∧
    sp.2.2.1 = canonIdx sp.1 ∧ sp.2.2.2.1 = invP (canonPerm sp.1) ∧
    sp.2.2.2.2.1 = canonIdx sp.2.1 ∧ sp.2.2.2.2.2 = invP (canonPerm sp.2.1) := by
  have h := allList_spec (allBelowD_spec (by omega : 33 ≤ 2 ^ 6) checkSplitsWf_ok o.val o.isLt) sp hsp
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h6⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h5⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h4⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h, h3⟩
  rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
  refine ⟨?_, ?_, beq_iff_eq.mp h3, beq_iff_eq.mp h4, beq_iff_eq.mp h5, beq_iff_eq.mp h6⟩
  · intro heq; simp [heq] at h1
  · intro heq; simp [heq] at h2
""")

# Witness trees on Mask10 for checkSplitsCover!
for oid in range(nOrb):
    rep = canonRep[oid]
    stab = orbStab[oid]
    sps = orbSplits[oid]
    wit_arr = [0] * 1024
    b1 = (rep - 1) & rep
    while b1 > 0:
        b2 = rep ^ b1
        found = None
        for si, pi in enumerate(stab):
            c1, c2 = applyB(pi, b1), applyB(pi, b2)
            for spi, sp in enumerate(sps):
                if (sp[0] == c1 and sp[1] == c2) or (sp[0] == c2 and sp[1] == c1):
                    found = (si * 64) + spi
                    break
            if found is not None: break
        assert found is not None
        wit_arr[b1] = found
        b1 = (b1 - 1) & rep
    lines.append(f"private def splitWit_{oid} (b : Mask10) : Nat := {gen_mask10_tree(wit_arr)}")

wit_expr = gen_bintree_str("o", [f"splitWit_{oid} b" for oid in range(nOrb)], 0, nOrb - 1)
lines.append(f"private def splitWit (o : Nat) (b : Mask10) : Nat := {wit_expr}")
lines.append("""
private def checkSplitsCover (o : Nat) : Bool :=
  let rep := canonRep o
  let stab := orbStab o
  let sps := orbSplits o
  allMask10 fun b1 =>
    if b1 == Mask10.zero || b1 == rep || !(b1.sub rep) then true
    else
      let w := splitWit o b1
      match getAt stab (w / 64), getAt sps (w % 64) with
      | some p, some sp =>
        let b2 := rep.sdiff b1
        let c1 := applyB p b1
        let c2 := applyB p b2
        (sp.1 == c1 && sp.2.1 == c2) || (sp.1 == c2 && sp.2.1 == c1)
      | _, _ => false
""")
for oid in range(nOrb):
    lines.append(f"private theorem splits_cov_{oid} : checkSplitsCover {oid} = true := rfl")
lines.append("private theorem splits_cover_all (o : Fin 33) : checkSplitsCover o.val = true := by")
lines.append("  fin_cases o")
for oid in range(nOrb):
    lines.append(f"  · exact splits_cov_{oid}")
lines.append("")

# uTbl as List Mask15!
for s in range(1, 14):
    u_strs = ["[" + ",".join(m15_lit(a) for a in U[s][oid]) + "]" for oid in range(nOrb)]
    lines.append(f"private def uTbl_{s} (o : Nat) : List Mask15 := {gen_bintree_str('o', u_strs, 0, nOrb - 1)}")
u_s_expr = gen_bintree_str("s", ["[]"] + [f"uTbl_{s} o" for s in range(1, 14)], 0, 13)
lines.append(f"private def uTbl (s o : Nat) : List Mask15 := {u_s_expr}")
lines.append("")

lines.append("""private def allDomMap (p : Nat) (L target : List Mask15) : Bool :=
  match L with
  | [] => true
  | a :: rest => if domList (applyA p a) target then allDomMap p rest target else false

private def checkStabSO (s o : Nat) : Bool :=
  let target := uTbl s o
  if target == [Mask15.full] then true
  else allList (orbStab o) fun p => allDomMap (invP p) target target

private def allDomList (L target : List Mask15) : Bool :=
  match L with
  | [] => true
  | a :: rest => if domList a target then allDomList rest target else false

private def checkMonoSO (s o : Nat) : Bool :=
  if s ≤ 1 then true
  else
    let target := uTbl s o
    if target == [Mask15.full] then true else allDomList (uTbl (s - 1) o) target

private def allDomOr1 (a1 : Mask15) (L2 target : List Mask15) : Bool :=
  match L2 with
  | [] => true
  | a2 :: rest => if domList (a1.lor a2) target then allDomOr1 a1 rest target else false

private def allDomOr (L1 L2 target : List Mask15) : Bool :=
  match L1 with
  | [] => true
  | a1 :: rest => if allDomOr1 a1 L2 target then allDomOr rest L2 target else false

private def checkAndLoop (s o s1 : Nat) (target : List Mask15) : Bool :=
  match s1 with
  | 0 => true
  | k + 1 =>
    if allDomOr (uTbl (k + 1) o) (uTbl (s - (k + 1)) o) target then checkAndLoop s o k target else false

private def checkAndSO (s o : Nat) : Bool :=
  if s ≤ 1 then true
  else
    let target := uTbl s o
    if target == [Mask15.full] then true else checkAndLoop s o (s / 2) target

private def mapApplyA (p : Nat) : List Mask15 → List Mask15
  | [] => []
  | a :: rest => applyA p a :: mapApplyA p rest

private def filterNotDom (L target : List Mask15) : List Mask15 :=
  match L with
  | [] => []
  | a :: rest => if domList a target then filterNotDom rest target else a :: filterNotDom rest target

private def allDomAnd1 (a1 : Mask15) (L2 target : List Mask15) : Bool :=
  match L2 with
  | [] => true
  | a2 :: rest => if domList (a1.land a2) target then allDomAnd1 a1 rest target else false

private def allDomAnd (L1 L2 target : List Mask15) : Bool :=
  match L1 with
  | [] => true
  | a1 :: rest => if allDomAnd1 a1 L2 target then allDomAnd rest L2 target else false

private def checkOrSplitLoop (s : Nat) (sp : Split) (s1 : Nat) (target : List Mask15) : Bool :=
  match s1 with
  | 0 => true
  | k + 1 =>
    let u1 := uTbl (k + 1) sp.2.2.1
    let u2 := uTbl (s - (k + 1)) sp.2.2.2.2.1
    if u1.isEmpty || u2.isEmpty then checkOrSplitLoop s sp k target
    else
      let f1 := filterNotDom (mapApplyA sp.2.2.2.1 u1) target
      if f1.isEmpty then checkOrSplitLoop s sp k target
      else
        let f2 := filterNotDom (mapApplyA sp.2.2.2.2.2 u2) target
        if allDomAnd f1 f2 target then checkOrSplitLoop s sp k target else false

private def checkOrSplits (s : Nat) (sps : List Split) (target : List Mask15) : Bool :=
  match sps with
  | [] => true
  | sp :: rest => if checkOrSplitLoop s sp (s - 1) target then checkOrSplits s rest target else false

private def checkOrSO (s o : Nat) : Bool :=
  if s ≤ 1 then true
  else
    let target := uTbl s o
    if target == [Mask15.full] then true else checkOrSplits s (orbSplits o) target

private def checkBase : Bool :=
  allBelowD 6 33 fun o => allBelowD 4 10 fun l =>
    if (canonRep o).sub (litB l) then domList (litA l) (uTbl 1 o) else true

private theorem checkBase_ok : checkBase = true := rfl

private theorem base_ok (o : Fin 33) (l : Fin 10)
    (h : (canonRep o.val).sub (litB l.val) = true) : domList (litA l.val) (uTbl 1 o.val) = true := by
  have hb := allBelowD_spec (by omega : 10 ≤ 2 ^ 4) (allBelowD_spec (by omega : 33 ≤ 2 ^ 6) checkBase_ok o.val o.isLt) l.val l.isLt
  simpa [h] using hb

private theorem final_not_dom : domList Mask15.full (uTbl 13 32) = false := rfl
""")

for s in range(1, 14):
    lines.append(f"private theorem stab_ok_{s} : (allBelowD 6 33 fun o => checkStabSO {s} o) = true := rfl")
lines.append("private theorem stab_ok (s : Fin 14) (o : Fin 33) (hs : 1 ≤ s.val) : checkStabSO s.val o.val = true := by")
lines.append("  fin_cases s")
lines.append("  · omega")
for s in range(1, 14):
    lines.append(f"  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) stab_ok_{s} o.val o.isLt")
lines.append("")

lines.append("private theorem checkMono_ok : (allBelowD 4 14 fun s => allBelowD 6 33 fun o => checkMonoSO s o) = true := rfl")
lines.append("private theorem mono_ok (s : Fin 14) (o : Fin 33) : checkMonoSO s.val o.val = true :=")
lines.append("  allBelowD_spec (by omega : 33 ≤ 2 ^ 6) (allBelowD_spec (by omega : 14 ≤ 2 ^ 4) checkMono_ok s.val s.isLt) o.val o.isLt")
lines.append("")

for s in range(2, 14):
    lines.append(f"private theorem and_ok_{s} : (allBelowD 6 33 fun o => checkAndSO {s} o) = true := rfl")
lines.append("private theorem and_ok (s : Fin 14) (o : Fin 33) : checkAndSO s.val o.val = true := by")
lines.append("  fin_cases s")
lines.append("  · rfl")
lines.append("  · rfl")
for s in range(2, 14):
    lines.append(f"  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) and_ok_{s} o.val o.isLt")
lines.append("")

or_thm_names = {}
for s in range(2, 14):
    for oid in range(nOrb):
        if U[s][oid] != [fullA]:
            tname = f"or_ok_{s}_{oid}"
            or_thm_names[(s, oid)] = tname
            lines.append(f"private theorem {tname} : checkOrSO {s} {oid} = true := rfl")
lines.append("")
for s in range(2, 14):
    lines.append(f"private theorem or_ok_{s} (o : Fin 33) : checkOrSO {s} o.val = true := by")
    lines.append("  fin_cases o")
    for oid in range(nOrb):
        if (s, oid) in or_thm_names:
            lines.append(f"  · exact {or_thm_names[(s, oid)]}")
        else:
            lines.append("  · rfl")
lines.append("private theorem or_ok (s : Fin 14) (o : Fin 33) : checkOrSO s.val o.val = true := by")
lines.append("  fin_cases s")
lines.append("  · rfl")
lines.append("  · rfl")
for s in range(2, 14):
    lines.append(f"  · exact or_ok_{s} o")
lines.append("")

lines.append("""private theorem allDomMap_spec (p : Nat) (L target : List Mask15) (h : allDomMap p L target = true) :
    ∀ a ∈ L, domList (applyA p a) target = true := by
  induction L with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    simp only [allDomMap] at h
    by_cases hx : domList (applyA p x) target = true
    · simp only [hx, ↓reduceIte] at h
      intro a ha; rcases List.mem_cons.mp ha with rfl | ha
      · exact hx
      · exact ih h a ha
    · simp [hx] at h

private theorem allDomList_spec (L target : List Mask15) (h : allDomList L target = true) :
    ∀ a ∈ L, domList a target = true := by
  induction L with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    simp only [allDomList] at h
    by_cases hx : domList x target = true
    · simp only [hx, ↓reduceIte] at h
      intro a ha; rcases List.mem_cons.mp ha with rfl | ha
      · exact hx
      · exact ih h a ha
    · simp [hx] at h

private theorem allDomOr1_spec (a1 : Mask15) (L2 target : List Mask15) (h : allDomOr1 a1 L2 target = true) :
    ∀ a2 ∈ L2, domList (a1.lor a2) target = true := by
  induction L2 with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    simp only [allDomOr1] at h
    by_cases hx : domList (a1.lor x) target = true
    · simp only [hx, ↓reduceIte] at h
      intro a ha; rcases List.mem_cons.mp ha with rfl | ha
      · exact hx
      · exact ih h a ha
    · simp [hx] at h

private theorem allDomOr_spec (L1 L2 target : List Mask15) (h : allDomOr L1 L2 target = true) :
    ∀ a1 ∈ L1, ∀ a2 ∈ L2, domList (a1.lor a2) target = true := by
  induction L1 with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    simp only [allDomOr] at h
    by_cases hx : allDomOr1 x L2 target = true
    · simp only [hx, ↓reduceIte] at h
      intro a1 ha1 a2 ha2; rcases List.mem_cons.mp ha1 with rfl | ha1
      · exact allDomOr1_spec x L2 target hx a2 ha2
      · exact ih h a1 ha1 a2 ha2
    · simp [hx] at h

private theorem checkAndLoop_spec (s o k : Nat) (target : List Mask15) (h : checkAndLoop s o k target = true) :
    ∀ s1, 1 ≤ s1 → s1 ≤ k → ∀ a1 ∈ uTbl s1 o, ∀ a2 ∈ uTbl (s - s1) o, domList (a1.lor a2) target = true := by
  induction k with
  | zero => intro s1 h1 h2; omega
  | succ k ih =>
    simp only [checkAndLoop] at h
    by_cases hx : allDomOr (uTbl (k + 1) o) (uTbl (s - (k + 1)) o) target = true
    · simp only [hx, ↓reduceIte] at h
      intro s1 h1 h2
      by_cases heq : s1 = k + 1
      · subst heq; exact allDomOr_spec _ _ _ hx
      · exact ih h s1 h1 (by omega)
    · simp [hx] at h

private theorem mapApplyA_mem (p : Nat) (L : List Mask15) (a : Mask15) (ha : a ∈ L) :
    applyA p a ∈ mapApplyA p L := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih ha)

private theorem filterNotDom_mem (L target : List Mask15) (a : Mask15) (ha : a ∈ L) (hnd : domList a target = false) :
    a ∈ filterNotDom L target := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    simp only [filterNotDom]
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [hnd]
    · by_cases hx : domList x target = true
      · simp [hx, ih ha]
      · simp [hx, ih ha]

private theorem allDomAnd1_spec (a1 : Mask15) (L2 target : List Mask15) (h : allDomAnd1 a1 L2 target = true) :
    ∀ a2 ∈ L2, domList (a1.land a2) target = true := by
  induction L2 with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    simp only [allDomAnd1] at h
    by_cases hx : domList (a1.land x) target = true
    · simp only [hx, ↓reduceIte] at h
      intro a ha; rcases List.mem_cons.mp ha with rfl | ha
      · exact hx
      · exact ih h a ha
    · simp [hx] at h

private theorem allDomAnd_spec (L1 L2 target : List Mask15) (h : allDomAnd L1 L2 target = true) :
    ∀ a1 ∈ L1, ∀ a2 ∈ L2, domList (a1.land a2) target = true := by
  induction L1 with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    simp only [allDomAnd] at h
    by_cases hx : allDomAnd1 x L2 target = true
    · simp only [hx, ↓reduceIte] at h
      intro a1 ha1 a2 ha2; rcases List.mem_cons.mp ha1 with rfl | ha1
      · exact allDomAnd1_spec x L2 target hx a2 ha2
      · exact ih h a1 ha1 a2 ha2
    · simp [hx] at h

private theorem checkOrSplitLoop_spec (s : Nat) (sp : Split) (k : Nat) (target : List Mask15)
    (h : checkOrSplitLoop s sp k target = true) :
    ∀ s1, 1 ≤ s1 → s1 ≤ k →
      ∀ a1 ∈ uTbl s1 sp.2.2.1, ∀ a2 ∈ uTbl (s - s1) sp.2.2.2.2.1,
        domList ((applyA sp.2.2.2.1 a1).land (applyA sp.2.2.2.2.2 a2)) target = true := by
  induction k with
  | zero => intro s1 h1 h2; omega
  | succ k ih =>
    simp only [checkOrSplitLoop] at h
    by_cases hemp : ((uTbl (k + 1) sp.2.2.1).isEmpty || (uTbl (s - (k + 1)) sp.2.2.2.2.1).isEmpty) = true
    · simp only [hemp, ↓reduceIte] at h
      intro s1 h1 h2 a1 ha1 a2 ha2
      by_cases heq : s1 = k + 1
      · subst heq
        rcases Bool.or_eq_true_iff.mp hemp with h1e | h2e
        · cases hu : uTbl (k + 1) sp.2.2.1 with
          | nil => rw [hu] at ha1; cases ha1
          | cons _ _ => rw [hu] at h1e; cases h1e
        · cases hu : uTbl (s - (k + 1)) sp.2.2.2.2.1 with
          | nil => rw [hu] at ha2; cases ha2
          | cons _ _ => rw [hu] at h2e; cases h2e
      · exact ih h s1 h1 (by omega) a1 ha1 a2 ha2
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hf1e : (filterNotDom (mapApplyA sp.2.2.2.1 (uTbl (k + 1) sp.2.2.1)) target).isEmpty = true
      · simp only [hf1e, ↓reduceIte] at h
        intro s1 h1 h2 a1 ha1 a2 ha2
        by_cases heq : s1 = k + 1
        · subst heq
          cases hd1 : domList (applyA sp.2.2.2.1 a1) target
          · exfalso
            have hmem := filterNotDom_mem _ target _ (mapApplyA_mem _ _ _ ha1) hd1
            cases hf : filterNotDom (mapApplyA sp.2.2.2.1 (uTbl (k + 1) sp.2.2.1)) target with
            | nil => rw [hf] at hmem; cases hmem
            | cons _ _ => rw [hf] at hf1e; cases hf1e
          · rcases (domList_iff _ _).mp hd1 with ⟨u, hu, hmu⟩
            exact (domList_iff _ _).mpr ⟨u, hu, Mask15.sub_trans (Mask15.sub_land_left _ _) hmu⟩
        · exact ih h s1 h1 (by omega) a1 ha1 a2 ha2
      · simp only [hf1e, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hx : allDomAnd (filterNotDom (mapApplyA sp.2.2.2.1 (uTbl (k + 1) sp.2.2.1)) target)
            (filterNotDom (mapApplyA sp.2.2.2.2.2 (uTbl (s - (k + 1)) sp.2.2.2.2.1)) target) target = true
        · simp only [hx, ↓reduceIte] at h
          intro s1 h1 h2 a1 ha1 a2 ha2
          by_cases heq : s1 = k + 1
          · subst heq
            cases hd1 : domList (applyA sp.2.2.2.1 a1) target
            · cases hd2 : domList (applyA sp.2.2.2.2.2 a2) target
              · exact allDomAnd_spec _ _ _ hx _ (filterNotDom_mem _ target _ (mapApplyA_mem _ _ _ ha1) hd1)
                  _ (filterNotDom_mem _ target _ (mapApplyA_mem _ _ _ ha2) hd2)
              · rcases (domList_iff _ _).mp hd2 with ⟨u, hu, hmu⟩
                exact (domList_iff _ _).mpr ⟨u, hu, Mask15.sub_trans (Mask15.sub_land_right _ _) hmu⟩
            · rcases (domList_iff _ _).mp hd1 with ⟨u, hu, hmu⟩
              exact (domList_iff _ _).mpr ⟨u, hu, Mask15.sub_trans (Mask15.sub_land_left _ _) hmu⟩
          · exact ih h s1 h1 (by omega) a1 ha1 a2 ha2
        · simp [hx] at h

private theorem checkOrSplits_spec (s : Nat) (sps : List Split) (target : List Mask15)
    (h : checkOrSplits s sps target = true) :
    ∀ sp ∈ sps, ∀ s1, 1 ≤ s1 → s1 ≤ s - 1 →
      ∀ a1 ∈ uTbl s1 sp.2.2.1, ∀ a2 ∈ uTbl (s - s1) sp.2.2.2.2.1,
        domList ((applyA sp.2.2.2.1 a1).land (applyA sp.2.2.2.2.2 a2)) target = true := by
  induction sps with
  | nil => intro sp hsp; cases hsp
  | cons sp rest ih =>
    simp only [checkOrSplits] at h
    by_cases hx : checkOrSplitLoop s sp (s - 1) target = true
    · simp only [hx, ↓reduceIte] at h
      intro sp' hsp'
      rcases List.mem_cons.mp hsp' with rfl | hsp'
      · exact checkOrSplitLoop_spec s sp (s - 1) target hx
      · exact ih h sp' hsp'
    · simp [hx] at h

private theorem leaves_pos (φ : DMFormula 5) : 1 ≤ φ.leaves := by
  induction φ with
  | lit _ _ => simp [DMFormula.leaves]
  | and _ _ ih1 ih2 => simp [DMFormula.leaves]; omega
  | or _ _ ih1 ih2 => simp [DMFormula.leaves]; omega

private theorem mono_le {s1 s2 : Nat} (o : Fin 33) (h1 : 1 ≤ s1) (hle : s1 ≤ s2) (h2 : s2 ≤ 13)
    {m : Mask15} (hdom : domList m (uTbl s1 o.val) = true) :
    domList m (uTbl s2 o.val) = true := by
  induction s2 with
  | zero => omega
  | succ k ih =>
    by_cases heq : s1 = k + 1
    · subst heq; exact hdom
    · have hk : domList m (uTbl k o.val) = true := ih (by omega) (by omega)
      have hmo := mono_ok ⟨k + 1, by omega⟩ o
      simp only [checkMonoSO] at hmo
      have hgt : ¬ (k + 1 ≤ 1) := by omega
      simp only [hgt, ↓reduceIte] at hmo
      by_cases hfull : (uTbl (k + 1) o.val == [Mask15.full]) = true
      · rw [beq_iff_eq] at hfull; rw [hfull]
        rw [domList_iff]; exact ⟨Mask15.full, List.mem_cons_self, Mask15.sub_full m⟩
      · simp only [hfull, ↓reduceIte] at hmo
        rcases (domList_iff _ _).mp hk with ⟨u, hu, hmu⟩
        rcases (domList_iff _ _).mp (allDomList_spec _ _ hmo u hu) with ⟨v, hv, huv⟩
        exact (domList_iff _ _).mpr ⟨v, hv, Mask15.sub_trans hmu huv⟩

private theorem stab_pull {s : Nat} (hs1 : 1 ≤ s) (hs2 : s ≤ 13) (o : Fin 33) {p : Nat} (hp : p ∈ orbStab o.val)
    {m : Mask15} (hdom : domList (applyA p m) (uTbl s o.val) = true) :
    domList m (uTbl s o.val) = true := by
  have hst := stab_ok ⟨s, by omega⟩ o hs1
  simp only [checkStabSO] at hst
  by_cases hfull : (uTbl s o.val == [Mask15.full]) = true
  · rw [beq_iff_eq] at hfull; rw [hfull]
    exact (domList_iff _ _).mpr ⟨Mask15.full, List.mem_cons_self, Mask15.sub_full m⟩
  · simp only [hfull, ↓reduceIte] at hst
    have hp_lt : p < 120 := (stab_spec o p hp).1
    have hall : allDomMap (invP p) (uTbl s o.val) (uTbl s o.val) = true :=
      allList_spec hst p hp
    rcases (domList_iff _ _).mp hdom with ⟨u, hu, hmu⟩
    have h1 : (applyA (invP p) (applyA p m)).sub (applyA (invP p) u) = true :=
      subMask_applyA ⟨invP p, invP_lt ⟨p, hp_lt⟩⟩ hmu
    rw [applyA_inv ⟨p, hp_lt⟩ m] at h1
    rcases (domList_iff _ _).mp (allDomMap_spec _ _ _ hall u hu) with ⟨v, hv, huv⟩
    exact (domList_iff _ _).mpr ⟨v, hv, Mask15.sub_trans h1 huv⟩

private theorem main_inv : ∀ (s : Nat), s ≤ 13 → ∀ (φ : DMFormula 5), φ.leaves = s →
    ∀ (b : Mask10), b ≠ Mask10.zero → b.sub (maskB φ) = true →
      domList (applyA (canonPerm b) (maskA φ)) (uTbl s (canonIdx b)) = true := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs φ hφ b hb0 hbsub
    have hcs := canon_spec b hb0
    set o : Fin 33 := ⟨canonIdx b, hcs.1⟩
    set π : Fin 120 := ⟨canonPerm b, hcs.2.1⟩
    set ψ := renameF π.val φ
    have hψ_leaves : ψ.leaves = s := by rw [renameF_leaves, hφ]
    have hψ_maskA : maskA ψ = applyA π.val (maskA φ) := maskA_rename π φ
    have hψ_maskB : maskB ψ = applyB π.val (maskB φ) := maskB_rename π φ
    have hψ_bsub : (canonRep o.val).sub (maskB ψ) = true := by
      rw [hψ_maskB, ← hcs.2.2]; exact subMask_applyB π hbsub
    rw [← hψ_maskA]
    by_cases hfull : (uTbl s o.val == [Mask15.full]) = true
    · rw [beq_iff_eq] at hfull; rw [hfull]
      exact (domList_iff _ _).mpr ⟨Mask15.full, List.mem_cons_self, Mask15.sub_full _⟩
    cases hψ : ψ with
    | lit i pol =>
      have hs1 : s = 1 := by rw [← hψ_leaves, hψ]; rfl
      subst hs1
      rw [maskA_lit]
      rw [hψ, maskB_lit] at hψ_bsub
      have hl : (if pol then i.val else 5 + i.val) < 10 := by cases pol <;> omega
      exact base_ok o ⟨if pol then i.val else 5 + i.val, hl⟩ hψ_bsub
    | and ψ1 ψ2 =>
      rw [hψ] at hψ_leaves hψ_bsub
      simp only [DMFormula.leaves] at hψ_leaves
      set s1 := ψ1.leaves
      set s2 := ψ2.leaves
      have hs1_pos : 1 ≤ s1 := leaves_pos ψ1
      have hs2_pos : 1 ≤ s2 := leaves_pos ψ2
      have hself := canonRep_self o
      have hsub1 : (canonRep o.val).sub (maskB ψ1) = true := by
        rw [maskB_and] at hψ_bsub; rw [Mask10.sub_iff] at hψ_bsub ⊢
        intro k hk; have := hψ_bsub k hk; rw [Mask10.land_get] at this; exact (Bool.and_eq_true_iff.mp this).1
      have hsub2 : (canonRep o.val).sub (maskB ψ2) = true := by
        rw [maskB_and] at hψ_bsub; rw [Mask10.sub_iff] at hψ_bsub ⊢
        intro k hk; have := hψ_bsub k hk; rw [Mask10.land_get] at this; exact (Bool.and_eq_true_iff.mp this).2
      have h1 := ih s1 (by omega) (by omega) ψ1 rfl (canonRep o.val) hself.1 hsub1
      have h2 := ih s2 (by omega) (by omega) ψ2 rfl (canonRep o.val) hself.1 hsub2
      rw [hself.2.1, hself.2.2, applyA_zero] at h1 h2
      rcases (domList_iff _ _).mp h1 with ⟨a1, ha1, hma1⟩
      rcases (domList_iff _ _).mp h2 with ⟨a2, ha2, hma2⟩
      have hand := and_ok ⟨s, by omega⟩ o
      simp only [checkAndSO] at hand
      have hs_gt1 : ¬ (s ≤ 1) := by omega
      simp only [hs_gt1, ↓reduceIte, hfull] at hand
      have hdom_or : domList (a1.lor a2) (uTbl s o.val) = true := by
        by_cases hle : s1 ≤ s / 2
        · have heq : s - s1 = s2 := by omega
          rw [← heq] at ha2
          exact checkAndLoop_spec s o.val (s / 2) _ hand s1 hs1_pos hle a1 ha1 a2 ha2
        · have hle2 : s2 ≤ s / 2 := by omega
          have heq : s - s2 = s1 := by omega
          rw [← heq] at ha1
          rw [Mask15.lor_comm]
          exact checkAndLoop_spec s o.val (s / 2) _ hand s2 hs2_pos hle2 a2 ha2 a1 ha1
      rcases (domList_iff _ _).mp hdom_or with ⟨u, hu, hmu⟩
      rw [maskA_and]
      exact (domList_iff _ _).mpr ⟨u, hu, Mask15.sub_trans (Mask15.sub_lor hma1 hma2) hmu⟩
    | or ψ1 ψ2 =>
      rw [hψ] at hψ_leaves hψ_bsub
      simp only [DMFormula.leaves] at hψ_leaves
      set s1 := ψ1.leaves
      set s2 := ψ2.leaves
      have hs1_pos : 1 ≤ s1 := leaves_pos ψ1
      have hs2_pos : 1 ≤ s2 := leaves_pos ψ2
      have hself := canonRep_self o
      set rep := canonRep o.val
      set b1 := rep.land (maskB ψ1)
      set b2 := rep.sdiff b1
      have hb1_sub_rep : b1.sub rep = true := by
        rw [Mask10.sub_iff]; intro k hk; rw [Mask10.land_get] at hk; exact (Bool.and_eq_true_iff.mp hk).1
      have hb1_sub_ψ1 : b1.sub (maskB ψ1) = true := by
        rw [Mask10.sub_iff]; intro k hk; rw [Mask10.land_get] at hk; exact (Bool.and_eq_true_iff.mp hk).2
      have hb2_sub_ψ2 : b2.sub (maskB ψ2) = true := by
        rw [maskB_or] at hψ_bsub
        rw [Mask10.sub_iff]; intro k hk
        rw [Mask10.sdiff_get, Mask10.land_get] at hk
        cases hrep : rep.get k.val <;> cases h1 : (maskB ψ1).get k.val
        · simp [hrep, h1] at hk
        · simp [hrep, h1] at hk
        · have := (Mask10.sub_iff _ _).mp hψ_bsub k hrep
          rw [Mask10.lor_get, h1] at this; simpa using this
        · simp [hrep, h1] at hk
      by_cases hb10 : b1 = Mask10.zero
      · have hrep_sub2 : rep.sub (maskB ψ2) = true := by
          have : b2 = rep := Mask10.ext fun k => by
            rw [Mask10.sdiff_get, hb10]; rcases k with ⟨v, hv⟩; match v with
            | 0|1|2|3|4|5|6|7|8|9 => simp [Mask10.zero, Mask10.get]
          rwa [← this]
        have h2 := ih s2 (by omega) (by omega) ψ2 rfl rep hself.1 hrep_sub2
        rw [hself.2.1, hself.2.2, applyA_zero] at h2
        have h2' := mono_le o hs2_pos (by omega) hs h2
        rcases (domList_iff _ _).mp h2' with ⟨u, hu, hmu⟩
        rw [maskA_or]
        exact (domList_iff _ _).mpr ⟨u, hu, Mask15.sub_trans (Mask15.sub_land_right _ _) hmu⟩
      · by_cases hb1rep : b1 = rep
        · have hrep_sub1 : rep.sub (maskB ψ1) = true := by rwa [← hb1rep]
          have h1 := ih s1 (by omega) (by omega) ψ1 rfl rep hself.1 hrep_sub1
          rw [hself.2.1, hself.2.2, applyA_zero] at h1
          have h1' := mono_le o hs1_pos (by omega) hs h1
          rcases (domList_iff _ _).mp h1' with ⟨u, hu, hmu⟩
          rw [maskA_or]
          exact (domList_iff _ _).mpr ⟨u, hu, Mask15.sub_trans (Mask15.sub_land_left _ _) hmu⟩
        · have hcov := splits_cover_all o
          simp only [checkSplitsCover] at hcov
          have hcov_b1 := allMask10_spec hcov b1
          have hcond : (b1 == Mask10.zero || b1 == rep || !(b1.sub rep)) = false := by
            simp [hb10, hb1rep, hb1_sub_rep]
          simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hcov_b1
          cases hgetσ : getAt (orbStab o.val) (splitWit o.val b1 / 64) with
          | none => simp [hgetσ] at hcov_b1
          | some σ =>
          cases hgetsp : getAt (orbSplits o.val) (splitWit o.val b1 % 64) with
          | none => simp [hgetσ, hgetsp] at hcov_b1
          | some sp =>
          simp only [hgetσ, hgetsp] at hcov_b1
          have hσ_mem : σ ∈ orbStab o.val := getAt_mem _ _ _ hgetσ
          have hsp_mem : sp ∈ orbSplits o.val := getAt_mem _ _ _ hgetsp
          have hσ_lt : σ < 120 := (stab_spec o σ hσ_mem).1
          have hsp_wf := splits_wf o sp hsp_mem
          have hor := or_ok ⟨s, by omega⟩ o
          simp only [checkOrSO] at hor
          have hs_gt1 : ¬ (s ≤ 1) := by omega
          simp only [hs_gt1, ↓reduceIte, hfull] at hor
          have hspec := checkOrSplits_spec s (orbSplits o) _ hor sp hsp_mem
          have hmain_σ : domList (applyA σ (maskA (DMFormula.or ψ1 ψ2))) (uTbl s o.val) = true := by
            rw [← maskA_rename ⟨σ, hσ_lt⟩]
            simp only [renameF, maskA_or]
            have hsub1σ : (applyB σ b1).sub (maskB (renameF σ ψ1)) = true := by
              rw [maskB_rename ⟨σ, hσ_lt⟩]; exact subMask_applyB ⟨σ, hσ_lt⟩ hb1_sub_ψ1
            have hsub2σ : (applyB σ b2).sub (maskB (renameF σ ψ2)) = true := by
              rw [maskB_rename ⟨σ, hσ_lt⟩]; exact subMask_applyB ⟨σ, hσ_lt⟩ hb2_sub_ψ2
            rcases Bool.or_eq_true_iff.mp hcov_b1 with hdir | hswp
            · rcases Bool.and_eq_true_iff.mp hdir with ⟨heq1, heq2⟩
              rw [beq_iff_eq] at heq1 heq2
              rw [← heq1] at hsub1σ; rw [← heq2] at hsub2σ
              have hi1 := ih s1 (by omega) (by omega) (renameF σ ψ1) (renameF_leaves σ ψ1) sp.1 hsp_wf.1 hsub1σ
              have hi2 := ih s2 (by omega) (by omega) (renameF σ ψ2) (renameF_leaves σ ψ2) sp.2.1 hsp_wf.2.1 hsub2σ
              rcases (domList_iff _ _).mp hi1 with ⟨a1, ha1, hma1⟩
              rcases (domList_iff _ _).mp hi2 with ⟨a2, ha2, hma2⟩
              have hc1 := canon_spec sp.1 hsp_wf.1
              have hc2 := canon_spec sp.2.1 hsp_wf.2.1
              have hm1 : (maskA (renameF σ ψ1)).sub (applyA sp.2.2.2.1 a1) = true := by
                have := subMask_applyA ⟨invP (canonPerm sp.1), invP_lt ⟨canonPerm sp.1, hc1.2.1⟩⟩ hma1
                rw [applyA_inv ⟨canonPerm sp.1, hc1.2.1⟩] at this
                rwa [hsp_wf.2.2.2.1]
              have hm2 : (maskA (renameF σ ψ2)).sub (applyA sp.2.2.2.2.2 a2) = true := by
                have := subMask_applyA ⟨invP (canonPerm sp.2.1), invP_lt ⟨canonPerm sp.2.1, hc2.2.1⟩⟩ hma2
                rw [applyA_inv ⟨canonPerm sp.2.1, hc2.2.1⟩] at this
                rwa [hsp_wf.2.2.2.2.2]
              rw [← hsp_wf.2.2.1] at ha1
              rw [← hsp_wf.2.2.2.2.1] at ha2
              have heqs : s - s1 = s2 := by omega
              rw [← heqs] at ha2
              have hdom := hspec s1 hs1_pos (by omega) a1 ha1 a2 ha2
              rcases (domList_iff _ _).mp hdom with ⟨u, hu, hmu⟩
              exact (domList_iff _ _).mpr ⟨u, hu, Mask15.sub_trans (Mask15.sub_land hm1 hm2) hmu⟩
            · rcases Bool.and_eq_true_iff.mp hswp with ⟨heq1, heq2⟩
              rw [beq_iff_eq] at heq1 heq2
              rw [← heq1] at hsub2σ; rw [← heq2] at hsub1σ
              have hi1 := ih s2 (by omega) (by omega) (renameF σ ψ2) (renameF_leaves σ ψ2) sp.1 hsp_wf.1 hsub2σ
              have hi2 := ih s1 (by omega) (by omega) (renameF σ ψ1) (renameF_leaves σ ψ1) sp.2.1 hsp_wf.2.1 hsub1σ
              rcases (domList_iff _ _).mp hi1 with ⟨a1, ha1, hma1⟩
              rcases (domList_iff _ _).mp hi2 with ⟨a2, ha2, hma2⟩
              have hc1 := canon_spec sp.1 hsp_wf.1
              have hc2 := canon_spec sp.2.1 hsp_wf.2.1
              have hm1 : (maskA (renameF σ ψ2)).sub (applyA sp.2.2.2.1 a1) = true := by
                have := subMask_applyA ⟨invP (canonPerm sp.1), invP_lt ⟨canonPerm sp.1, hc1.2.1⟩⟩ hma1
                rw [applyA_inv ⟨canonPerm sp.1, hc1.2.1⟩] at this
                rwa [hsp_wf.2.2.2.1]
              have hm2 : (maskA (renameF σ ψ1)).sub (applyA sp.2.2.2.2.2 a2) = true := by
                have := subMask_applyA ⟨invP (canonPerm sp.2.1), invP_lt ⟨canonPerm sp.2.1, hc2.2.1⟩⟩ hma2
                rw [applyA_inv ⟨canonPerm sp.2.1, hc2.2.1⟩] at this
                rwa [hsp_wf.2.2.2.2.2]
              rw [← hsp_wf.2.2.1] at ha1
              rw [← hsp_wf.2.2.2.2.1] at ha2
              have heqs : s - s2 = s1 := by omega
              rw [← heqs] at ha2
              have hdom := hspec s2 hs2_pos (by omega) a1 ha1 a2 ha2
              rcases (domList_iff _ _).mp hdom with ⟨u, hu, hmu⟩
              rw [Mask15.land_comm]
              exact (domList_iff _ _).mpr ⟨u, hu, Mask15.sub_trans (Mask15.sub_land hm1 hm2) hmu⟩
          exact stab_pull (by omega) hs o hσ_mem hmain_σ

end L_clb_576_proof

theorem L_clb_576 :
""")

for ln in formal_stmt.splitlines():
    lines.append("  " + ln)
lines.append("  := by")
lines.append("""  intro φ hφ
  apply Classical.byContradiction
  intro h
  have hall : ∀ x : Fin 5 → Bool,
      1 ≤ (Finset.univ.filter (fun i : Fin 5 => x i = true)).card →
      (Finset.univ.filter (fun i : Fin 5 => x i = true)).card ≤ 3 →
      (φ.eval x = true ↔ 3 ≤ (Finset.univ.filter (fun i : Fin 5 => x i = true)).card) := by
    intro x h1 h2
    apply Classical.byContradiction
    intro hne
    exact h ⟨x, h1, h2, hne⟩
  have hB : L_clb_576_proof.Mask10.full.sub (L_clb_576_proof.maskB φ) = true := by
    rw [L_clb_576_proof.Mask10.sub_iff]
    intro k _
    rw [L_clb_576_proof.maskB_get]
    have hwt := L_clb_576_proof.vecB_wt k
    exact (hall (L_clb_576_proof.vecB k) (by omega) (by omega)).mpr (by omega)
  have hA : L_clb_576_proof.maskA φ = L_clb_576_proof.Mask15.full := by
    apply L_clb_576_proof.Mask15.ext; intro k
    rw [L_clb_576_proof.maskA_get]
    have hwt := L_clb_576_proof.vecA_wt k
    have hx := hall (L_clb_576_proof.vecA k) hwt.1 (by omega)
    have hfalse : φ.eval (L_clb_576_proof.vecA k) = false := by
      cases hv : φ.eval (L_clb_576_proof.vecA k)
      · rfl
      · exfalso; have := hx.mp hv; omega
    have hfull : L_clb_576_proof.Mask15.full.get k.val = true := by
      rcases k with ⟨v, hv⟩; match v with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14 => rfl
    change !φ.eval (L_clb_576_proof.vecA k) = L_clb_576_proof.Mask15.full.get k.val
    rw [hfalse, hfull]; rfl
  have hinv := L_clb_576_proof.main_inv φ.leaves hφ φ rfl L_clb_576_proof.Mask10.full (by decide) hB
  have hself := L_clb_576_proof.canonRep_self ⟨32, by decide⟩
  have hrep32 : L_clb_576_proof.canonRep 32 = L_clb_576_proof.Mask10.full := rfl
  rw [← hrep32] at hinv
  rw [hself.2.1, hself.2.2, L_clb_576_proof.applyA_zero, hA] at hinv
  have hmono := L_clb_576_proof.mono_le ⟨32, by decide⟩ (L_clb_576_proof.leaves_pos φ) hφ (le_refl 13) hinv
  rw [L_clb_576_proof.final_not_dom] at hmono
  cases hmono
""")

out_path = pathlib.Path("/home/spinoza/github/research/pequalnp/ledger/proofs/earmark_dec05/L_clb_576.lean")
out_path.write_text("\n".join(lines))
print(f"Wrote {out_path} ({out_path.stat().st_size} bytes, {len(lines)} lines)")
