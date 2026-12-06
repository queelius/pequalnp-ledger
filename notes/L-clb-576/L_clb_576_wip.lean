import PEqualNP.Defs

namespace L_clb_576_proof

open PEqualNP.MetaComplexity

private abbrev T : Bool := true
private abbrev F : Bool := false

private def allPow2 : Nat → Nat → (Nat → Bool) → Bool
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

private def vecANat (idx : Nat) (i : Fin 5) : Bool :=
  match idx, i.val with
  | 0, 0 => true
  | 1, 1 => true
  | 2, 0 => true
  | 2, 1 => true
  | 3, 2 => true
  | 4, 0 => true
  | 4, 2 => true
  | 5, 1 => true
  | 5, 2 => true
  | 6, 3 => true
  | 7, 0 => true
  | 7, 3 => true
  | 8, 1 => true
  | 8, 3 => true
  | 9, 2 => true
  | 9, 3 => true
  | 10, 4 => true
  | 11, 0 => true
  | 11, 4 => true
  | 12, 1 => true
  | 12, 4 => true
  | 13, 2 => true
  | 13, 4 => true
  | 14, 3 => true
  | 14, 4 => true
  | _, _ => false
private def vecBNat (idx : Nat) (i : Fin 5) : Bool :=
  match idx, i.val with
  | 0, 0 => true
  | 0, 1 => true
  | 0, 2 => true
  | 1, 0 => true
  | 1, 1 => true
  | 1, 3 => true
  | 2, 0 => true
  | 2, 2 => true
  | 2, 3 => true
  | 3, 1 => true
  | 3, 2 => true
  | 3, 3 => true
  | 4, 0 => true
  | 4, 1 => true
  | 4, 4 => true
  | 5, 0 => true
  | 5, 2 => true
  | 5, 4 => true
  | 6, 1 => true
  | 6, 2 => true
  | 6, 4 => true
  | 7, 0 => true
  | 7, 3 => true
  | 7, 4 => true
  | 8, 1 => true
  | 8, 3 => true
  | 8, 4 => true
  | 9, 2 => true
  | 9, 3 => true
  | 9, 4 => true
  | _, _ => false
private def vecA (a : Fin 15) (i : Fin 5) : Bool := vecANat a.val i
private def vecB (b : Fin 10) (i : Fin 5) : Bool := vecBNat b.val i

private theorem vecA_wt : ∀ a : Fin 15,
    1 ≤ (Finset.univ.filter (fun i : Fin 5 => vecA a i = true)).card ∧
    (Finset.univ.filter (fun i : Fin 5 => vecA a i = true)).card ≤ 2 := by decide
private theorem vecB_wt : ∀ b : Fin 10,
    (Finset.univ.filter (fun i : Fin 5 => vecB b i = true)).card = 3 := by decide

private def litA (l : Nat) : Mask15 := (if l <= 4 then (if l <= 2 then (if l <= 1 then (if l <= 0 then ⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩ else ⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩) else ⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,T⟩) else (if l <= 3 then ⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,F⟩ else ⟨T,T,T,T,T,T,T,T,T,T,F,F,F,F,F⟩)) else (if l <= 7 then (if l <= 6 then (if l <= 5 then ⟨T,F,T,F,T,F,F,T,F,F,F,T,F,F,F⟩ else ⟨F,T,T,F,F,T,F,F,T,F,F,F,T,F,F⟩) else ⟨F,F,F,T,T,T,F,F,F,T,F,F,F,T,F⟩) else (if l <= 8 then ⟨F,F,F,F,F,F,T,T,T,T,F,F,F,F,T⟩ else ⟨F,F,F,F,F,F,F,F,F,F,T,T,T,T,T⟩)))
private def litB (l : Nat) : Mask10 := (if l <= 4 then (if l <= 2 then (if l <= 1 then (if l <= 0 then ⟨T,T,T,F,T,T,F,T,F,F⟩ else ⟨T,T,F,T,T,F,T,F,T,F⟩) else ⟨T,F,T,T,F,T,T,F,F,T⟩) else (if l <= 3 then ⟨F,T,T,T,F,F,F,T,T,T⟩ else ⟨F,F,F,F,T,T,T,T,T,T⟩)) else (if l <= 7 then (if l <= 6 then (if l <= 5 then ⟨F,F,F,T,F,F,T,F,T,T⟩ else ⟨F,F,T,F,F,T,F,T,F,T⟩) else ⟨F,T,F,F,T,F,F,T,T,F⟩) else (if l <= 8 then ⟨T,F,F,F,T,T,T,F,F,F⟩ else ⟨T,T,T,T,F,F,F,F,F,F⟩)))

private def perm5Row (p : Nat) : Perm5 := (if p <= 59 then (if p <= 29 then (if p <= 14 then (if p <= 7 then (if p <= 3 then (if p <= 1 then (if p <= 0 then ⟨0,1,2,3,4⟩ else ⟨0,1,2,4,3⟩) else (if p <= 2 then ⟨0,1,3,2,4⟩ else ⟨0,1,3,4,2⟩)) else (if p <= 5 then (if p <= 4 then ⟨0,1,4,2,3⟩ else ⟨0,1,4,3,2⟩) else (if p <= 6 then ⟨0,2,1,3,4⟩ else ⟨0,2,1,4,3⟩))) else (if p <= 11 then (if p <= 9 then (if p <= 8 then ⟨0,2,3,1,4⟩ else ⟨0,2,3,4,1⟩) else (if p <= 10 then ⟨0,2,4,1,3⟩ else ⟨0,2,4,3,1⟩)) else (if p <= 13 then (if p <= 12 then ⟨0,3,1,2,4⟩ else ⟨0,3,1,4,2⟩) else ⟨0,3,2,1,4⟩))) else (if p <= 22 then (if p <= 18 then (if p <= 16 then (if p <= 15 then ⟨0,3,2,4,1⟩ else ⟨0,3,4,1,2⟩) else (if p <= 17 then ⟨0,3,4,2,1⟩ else ⟨0,4,1,2,3⟩)) else (if p <= 20 then (if p <= 19 then ⟨0,4,1,3,2⟩ else ⟨0,4,2,1,3⟩) else (if p <= 21 then ⟨0,4,2,3,1⟩ else ⟨0,4,3,1,2⟩))) else (if p <= 26 then (if p <= 24 then (if p <= 23 then ⟨0,4,3,2,1⟩ else ⟨1,0,2,3,4⟩) else (if p <= 25 then ⟨1,0,2,4,3⟩ else ⟨1,0,3,2,4⟩)) else (if p <= 28 then (if p <= 27 then ⟨1,0,3,4,2⟩ else ⟨1,0,4,2,3⟩) else ⟨1,0,4,3,2⟩)))) else (if p <= 44 then (if p <= 37 then (if p <= 33 then (if p <= 31 then (if p <= 30 then ⟨1,2,0,3,4⟩ else ⟨1,2,0,4,3⟩) else (if p <= 32 then ⟨1,2,3,0,4⟩ else ⟨1,2,3,4,0⟩)) else (if p <= 35 then (if p <= 34 then ⟨1,2,4,0,3⟩ else ⟨1,2,4,3,0⟩) else (if p <= 36 then ⟨1,3,0,2,4⟩ else ⟨1,3,0,4,2⟩))) else (if p <= 41 then (if p <= 39 then (if p <= 38 then ⟨1,3,2,0,4⟩ else ⟨1,3,2,4,0⟩) else (if p <= 40 then ⟨1,3,4,0,2⟩ else ⟨1,3,4,2,0⟩)) else (if p <= 43 then (if p <= 42 then ⟨1,4,0,2,3⟩ else ⟨1,4,0,3,2⟩) else ⟨1,4,2,0,3⟩))) else (if p <= 52 then (if p <= 48 then (if p <= 46 then (if p <= 45 then ⟨1,4,2,3,0⟩ else ⟨1,4,3,0,2⟩) else (if p <= 47 then ⟨1,4,3,2,0⟩ else ⟨2,0,1,3,4⟩)) else (if p <= 50 then (if p <= 49 then ⟨2,0,1,4,3⟩ else ⟨2,0,3,1,4⟩) else (if p <= 51 then ⟨2,0,3,4,1⟩ else ⟨2,0,4,1,3⟩))) else (if p <= 56 then (if p <= 54 then (if p <= 53 then ⟨2,0,4,3,1⟩ else ⟨2,1,0,3,4⟩) else (if p <= 55 then ⟨2,1,0,4,3⟩ else ⟨2,1,3,0,4⟩)) else (if p <= 58 then (if p <= 57 then ⟨2,1,3,4,0⟩ else ⟨2,1,4,0,3⟩) else ⟨2,1,4,3,0⟩))))) else (if p <= 89 then (if p <= 74 then (if p <= 67 then (if p <= 63 then (if p <= 61 then (if p <= 60 then ⟨2,3,0,1,4⟩ else ⟨2,3,0,4,1⟩) else (if p <= 62 then ⟨2,3,1,0,4⟩ else ⟨2,3,1,4,0⟩)) else (if p <= 65 then (if p <= 64 then ⟨2,3,4,0,1⟩ else ⟨2,3,4,1,0⟩) else (if p <= 66 then ⟨2,4,0,1,3⟩ else ⟨2,4,0,3,1⟩))) else (if p <= 71 then (if p <= 69 then (if p <= 68 then ⟨2,4,1,0,3⟩ else ⟨2,4,1,3,0⟩) else (if p <= 70 then ⟨2,4,3,0,1⟩ else ⟨2,4,3,1,0⟩)) else (if p <= 73 then (if p <= 72 then ⟨3,0,1,2,4⟩ else ⟨3,0,1,4,2⟩) else ⟨3,0,2,1,4⟩))) else (if p <= 82 then (if p <= 78 then (if p <= 76 then (if p <= 75 then ⟨3,0,2,4,1⟩ else ⟨3,0,4,1,2⟩) else (if p <= 77 then ⟨3,0,4,2,1⟩ else ⟨3,1,0,2,4⟩)) else (if p <= 80 then (if p <= 79 then ⟨3,1,0,4,2⟩ else ⟨3,1,2,0,4⟩) else (if p <= 81 then ⟨3,1,2,4,0⟩ else ⟨3,1,4,0,2⟩))) else (if p <= 86 then (if p <= 84 then (if p <= 83 then ⟨3,1,4,2,0⟩ else ⟨3,2,0,1,4⟩) else (if p <= 85 then ⟨3,2,0,4,1⟩ else ⟨3,2,1,0,4⟩)) else (if p <= 88 then (if p <= 87 then ⟨3,2,1,4,0⟩ else ⟨3,2,4,0,1⟩) else ⟨3,2,4,1,0⟩)))) else (if p <= 104 then (if p <= 97 then (if p <= 93 then (if p <= 91 then (if p <= 90 then ⟨3,4,0,1,2⟩ else ⟨3,4,0,2,1⟩) else (if p <= 92 then ⟨3,4,1,0,2⟩ else ⟨3,4,1,2,0⟩)) else (if p <= 95 then (if p <= 94 then ⟨3,4,2,0,1⟩ else ⟨3,4,2,1,0⟩) else (if p <= 96 then ⟨4,0,1,2,3⟩ else ⟨4,0,1,3,2⟩))) else (if p <= 101 then (if p <= 99 then (if p <= 98 then ⟨4,0,2,1,3⟩ else ⟨4,0,2,3,1⟩) else (if p <= 100 then ⟨4,0,3,1,2⟩ else ⟨4,0,3,2,1⟩)) else (if p <= 103 then (if p <= 102 then ⟨4,1,0,2,3⟩ else ⟨4,1,0,3,2⟩) else ⟨4,1,2,0,3⟩))) else (if p <= 112 then (if p <= 108 then (if p <= 106 then (if p <= 105 then ⟨4,1,2,3,0⟩ else ⟨4,1,3,0,2⟩) else (if p <= 107 then ⟨4,1,3,2,0⟩ else ⟨4,2,0,1,3⟩)) else (if p <= 110 then (if p <= 109 then ⟨4,2,0,3,1⟩ else ⟨4,2,1,0,3⟩) else (if p <= 111 then ⟨4,2,1,3,0⟩ else ⟨4,2,3,0,1⟩))) else (if p <= 116 then (if p <= 114 then (if p <= 113 then ⟨4,2,3,1,0⟩ else ⟨4,3,0,1,2⟩) else (if p <= 115 then ⟨4,3,0,2,1⟩ else ⟨4,3,1,0,2⟩)) else (if p <= 118 then (if p <= 117 then ⟨4,3,1,2,0⟩ else ⟨4,3,2,0,1⟩) else ⟨4,3,2,1,0⟩))))))
private def invP (p : Nat) : Nat := (if p <= 59 then (if p <= 29 then (if p <= 14 then (if p <= 7 then (if p <= 3 then (if p <= 1 then (if p <= 0 then 0 else 1) else (if p <= 2 then 2 else 4)) else (if p <= 5 then (if p <= 4 then 3 else 5) else (if p <= 6 then 6 else 7))) else (if p <= 11 then (if p <= 9 then (if p <= 8 then 12 else 18) else (if p <= 10 then 13 else 19)) else (if p <= 13 then (if p <= 12 then 8 else 10) else 14))) else (if p <= 22 then (if p <= 18 then (if p <= 16 then (if p <= 15 then 20 else 16) else (if p <= 17 then 22 else 9)) else (if p <= 20 then (if p <= 19 then 11 else 15) else (if p <= 21 then 21 else 17))) else (if p <= 26 then (if p <= 24 then (if p <= 23 then 23 else 24) else (if p <= 25 then 25 else 26)) else (if p <= 28 then (if p <= 27 then 28 else 27) else 29)))) else (if p <= 44 then (if p <= 37 then (if p <= 33 then (if p <= 31 then (if p <= 30 then 48 else 49) else (if p <= 32 then 72 else 96)) else (if p <= 35 then (if p <= 34 then 73 else 97) else (if p <= 36 then 50 else 52))) else (if p <= 41 then (if p <= 39 then (if p <= 38 then 74 else 98) else (if p <= 40 then 76 else 100)) else (if p <= 43 then (if p <= 42 then 51 else 53) else 75))) else (if p <= 52 then (if p <= 48 then (if p <= 46 then (if p <= 45 then 99 else 77) else (if p <= 47 then 101 else 30)) else (if p <= 50 then (if p <= 49 then 31 else 36) else (if p <= 51 then 42 else 37))) else (if p <= 56 then (if p <= 54 then (if p <= 53 then 43 else 54) else (if p <= 55 then 55 else 78)) else (if p <= 58 then (if p <= 57 then 102 else 79) else 103))))) else (if p <= 89 then (if p <= 74 then (if p <= 67 then (if p <= 63 then (if p <= 61 then (if p <= 60 then 60 else 66) else (if p <= 62 then 84 else 108)) else (if p <= 65 then (if p <= 64 then 90 else 114) else (if p <= 66 then 61 else 67))) else (if p <= 71 then (if p <= 69 then (if p <= 68 then 85 else 109) else (if p <= 70 then 91 else 115)) else (if p <= 73 then (if p <= 72 then 32 else 34) else 38))) else (if p <= 82 then (if p <= 78 then (if p <= 76 then (if p <= 75 then 44 else 40) else (if p <= 77 then 46 else 56)) else (if p <= 80 then (if p <= 79 then 58 else 80) else (if p <= 81 then 104 else 82))) else (if p <= 86 then (if p <= 84 then (if p <= 83 then 106 else 62) else (if p <= 85 then 68 else 86)) else (if p <= 88 then (if p <= 87 then 110 else 92) else 116)))) else (if p <= 104 then (if p <= 97 then (if p <= 93 then (if p <= 91 then (if p <= 90 then 64 else 70) else (if p <= 92 then 88 else 112)) else (if p <= 95 then (if p <= 94 then 94 else 118) else (if p <= 96 then 33 else 35))) else (if p <= 101 then (if p <= 99 then (if p <= 98 then 39 else 45) else (if p <= 100 then 41 else 47)) else (if p <= 103 then (if p <= 102 then 57 else 59) else 81))) else (if p <= 112 then (if p <= 108 then (if p <= 106 then (if p <= 105 then 105 else 83) else (if p <= 107 then 107 else 63)) else (if p <= 110 then (if p <= 109 then 69 else 87) else (if p <= 111 then 111 else 93))) else (if p <= 116 then (if p <= 114 then (if p <= 113 then 117 else 65) else (if p <= 115 then 71 else 89)) else (if p <= 118 then (if p <= 117 then 113 else 95) else 119))))))
private def permARow (p : Nat) : Perm15 := (if p <= 59 then (if p <= 29 then (if p <= 14 then (if p <= 7 then (if p <= 3 then (if p <= 1 then (if p <= 0 then ⟨0,1,2,3,4,5,6,7,8,9,10,11,12,13,14⟩ else ⟨0,1,2,3,4,5,10,11,12,13,6,7,8,9,14⟩) else (if p <= 2 then ⟨0,1,2,6,7,8,3,4,5,9,10,11,12,14,13⟩ else ⟨0,1,2,10,11,12,3,4,5,13,6,7,8,14,9⟩)) else (if p <= 5 then (if p <= 4 then ⟨0,1,2,6,7,8,10,11,12,14,3,4,5,9,13⟩ else ⟨0,1,2,10,11,12,6,7,8,14,3,4,5,13,9⟩) else (if p <= 6 then ⟨0,3,4,1,2,5,6,7,9,8,10,11,13,12,14⟩ else ⟨0,3,4,1,2,5,10,11,13,12,6,7,9,8,14⟩))) else (if p <= 11 then (if p <= 9 then (if p <= 8 then ⟨0,6,7,1,2,8,3,4,9,5,10,11,14,12,13⟩ else ⟨0,10,11,1,2,12,3,4,13,5,6,7,14,8,9⟩) else (if p <= 10 then ⟨0,6,7,1,2,8,10,11,14,12,3,4,9,5,13⟩ else ⟨0,10,11,1,2,12,6,7,14,8,3,4,13,5,9⟩)) else (if p <= 13 then (if p <= 12 then ⟨0,3,4,6,7,9,1,2,5,8,10,11,13,14,12⟩ else ⟨0,3,4,10,11,13,1,2,5,12,6,7,9,14,8⟩) else ⟨0,6,7,3,4,9,1,2,8,5,10,11,14,13,12⟩))) else (if p <= 22 then (if p <= 18 then (if p <= 16 then (if p <= 15 then ⟨0,10,11,3,4,13,1,2,12,5,6,7,14,9,8⟩ else ⟨0,6,7,10,11,14,1,2,8,12,3,4,9,13,5⟩) else (if p <= 17 then ⟨0,10,11,6,7,14,1,2,12,8,3,4,13,9,5⟩ else ⟨0,3,4,6,7,9,10,11,13,14,1,2,5,8,12⟩)) else (if p <= 20 then (if p <= 19 then ⟨0,3,4,10,11,13,6,7,9,14,1,2,5,12,8⟩ else ⟨0,6,7,3,4,9,10,11,14,13,1,2,8,5,12⟩) else (if p <= 21 then ⟨0,10,11,3,4,13,6,7,14,9,1,2,12,5,8⟩ else ⟨0,6,7,10,11,14,3,4,9,13,1,2,8,12,5⟩))) else (if p <= 26 then (if p <= 24 then (if p <= 23 then ⟨0,10,11,6,7,14,3,4,13,9,1,2,12,8,5⟩ else ⟨1,0,2,3,5,4,6,8,7,9,10,12,11,13,14⟩) else (if p <= 25 then ⟨1,0,2,3,5,4,10,12,11,13,6,8,7,9,14⟩ else ⟨1,0,2,6,8,7,3,5,4,9,10,12,11,14,13⟩)) else (if p <= 28 then (if p <= 27 then ⟨1,0,2,10,12,11,3,5,4,13,6,8,7,14,9⟩ else ⟨1,0,2,6,8,7,10,12,11,14,3,5,4,9,13⟩) else ⟨1,0,2,10,12,11,6,8,7,14,3,5,4,13,9⟩)))) else (if p <= 44 then (if p <= 37 then (if p <= 33 then (if p <= 31 then (if p <= 30 then ⟨3,0,4,1,5,2,6,9,7,8,10,13,11,12,14⟩ else ⟨3,0,4,1,5,2,10,13,11,12,6,9,7,8,14⟩) else (if p <= 32 then ⟨6,0,7,1,8,2,3,9,4,5,10,14,11,12,13⟩ else ⟨10,0,11,1,12,2,3,13,4,5,6,14,7,8,9⟩)) else (if p <= 35 then (if p <= 34 then ⟨6,0,7,1,8,2,10,14,11,12,3,9,4,5,13⟩ else ⟨10,0,11,1,12,2,6,14,7,8,3,13,4,5,9⟩) else (if p <= 36 then ⟨3,0,4,6,9,7,1,5,2,8,10,13,11,14,12⟩ else ⟨3,0,4,10,13,11,1,5,2,12,6,9,7,14,8⟩))) else (if p <= 41 then (if p <= 39 then (if p <= 38 then ⟨6,0,7,3,9,4,1,8,2,5,10,14,11,13,12⟩ else ⟨10,0,11,3,13,4,1,12,2,5,6,14,7,9,8⟩) else (if p <= 40 then ⟨6,0,7,10,14,11,1,8,2,12,3,9,4,13,5⟩ else ⟨10,0,11,6,14,7,1,12,2,8,3,13,4,9,5⟩)) else (if p <= 43 then (if p <= 42 then ⟨3,0,4,6,9,7,10,13,11,14,1,5,2,8,12⟩ else ⟨3,0,4,10,13,11,6,9,7,14,1,5,2,12,8⟩) else ⟨6,0,7,3,9,4,10,14,11,13,1,8,2,5,12⟩))) else (if p <= 52 then (if p <= 48 then (if p <= 46 then (if p <= 45 then ⟨10,0,11,3,13,4,6,14,7,9,1,12,2,5,8⟩ else ⟨6,0,7,10,14,11,3,9,4,13,1,8,2,12,5⟩) else (if p <= 47 then ⟨10,0,11,6,14,7,3,13,4,9,1,12,2,8,5⟩ else ⟨1,3,5,0,2,4,6,8,9,7,10,12,13,11,14⟩)) else (if p <= 50 then (if p <= 49 then ⟨1,3,5,0,2,4,10,12,13,11,6,8,9,7,14⟩ else ⟨1,6,8,0,2,7,3,5,9,4,10,12,14,11,13⟩) else (if p <= 51 then ⟨1,10,12,0,2,11,3,5,13,4,6,8,14,7,9⟩ else ⟨1,6,8,0,2,7,10,12,14,11,3,5,9,4,13⟩))) else (if p <= 56 then (if p <= 54 then (if p <= 53 then ⟨1,10,12,0,2,11,6,8,14,7,3,5,13,4,9⟩ else ⟨3,1,5,0,4,2,6,9,8,7,10,13,12,11,14⟩) else (if p <= 55 then ⟨3,1,5,0,4,2,10,13,12,11,6,9,8,7,14⟩ else ⟨6,1,8,0,7,2,3,9,5,4,10,14,12,11,13⟩)) else (if p <= 58 then (if p <= 57 then ⟨10,1,12,0,11,2,3,13,5,4,6,14,8,7,9⟩ else ⟨6,1,8,0,7,2,10,14,12,11,3,9,5,4,13⟩) else ⟨10,1,12,0,11,2,6,14,8,7,3,13,5,4,9⟩))))) else (if p <= 89 then (if p <= 74 then (if p <= 67 then (if p <= 63 then (if p <= 61 then (if p <= 60 then ⟨3,6,9,0,4,7,1,5,8,2,10,13,14,11,12⟩ else ⟨3,10,13,0,4,11,1,5,12,2,6,9,14,7,8⟩) else (if p <= 62 then ⟨6,3,9,0,7,4,1,8,5,2,10,14,13,11,12⟩ else ⟨10,3,13,0,11,4,1,12,5,2,6,14,9,7,8⟩)) else (if p <= 65 then (if p <= 64 then ⟨6,10,14,0,7,11,1,8,12,2,3,9,13,4,5⟩ else ⟨10,6,14,0,11,7,1,12,8,2,3,13,9,4,5⟩) else (if p <= 66 then ⟨3,6,9,0,4,7,10,13,14,11,1,5,8,2,12⟩ else ⟨3,10,13,0,4,11,6,9,14,7,1,5,12,2,8⟩))) else (if p <= 71 then (if p <= 69 then (if p <= 68 then ⟨6,3,9,0,7,4,10,14,13,11,1,8,5,2,12⟩ else ⟨10,3,13,0,11,4,6,14,9,7,1,12,5,2,8⟩) else (if p <= 70 then ⟨6,10,14,0,7,11,3,9,13,4,1,8,12,2,5⟩ else ⟨10,6,14,0,11,7,3,13,9,4,1,12,8,2,5⟩)) else (if p <= 73 then (if p <= 72 then ⟨1,3,5,6,8,9,0,2,4,7,10,12,13,14,11⟩ else ⟨1,3,5,10,12,13,0,2,4,11,6,8,9,14,7⟩) else ⟨1,6,8,3,5,9,0,2,7,4,10,12,14,13,11⟩))) else (if p <= 82 then (if p <= 78 then (if p <= 76 then (if p <= 75 then ⟨1,10,12,3,5,13,0,2,11,4,6,8,14,9,7⟩ else ⟨1,6,8,10,12,14,0,2,7,11,3,5,9,13,4⟩) else (if p <= 77 then ⟨1,10,12,6,8,14,0,2,11,7,3,5,13,9,4⟩ else ⟨3,1,5,6,9,8,0,4,2,7,10,13,12,14,11⟩)) else (if p <= 80 then (if p <= 79 then ⟨3,1,5,10,13,12,0,4,2,11,6,9,8,14,7⟩ else ⟨6,1,8,3,9,5,0,7,2,4,10,14,12,13,11⟩) else (if p <= 81 then ⟨10,1,12,3,13,5,0,11,2,4,6,14,8,9,7⟩ else ⟨6,1,8,10,14,12,0,7,2,11,3,9,5,13,4⟩))) else (if p <= 86 then (if p <= 84 then (if p <= 83 then ⟨10,1,12,6,14,8,0,11,2,7,3,13,5,9,4⟩ else ⟨3,6,9,1,5,8,0,4,7,2,10,13,14,12,11⟩) else (if p <= 85 then ⟨3,10,13,1,5,12,0,4,11,2,6,9,14,8,7⟩ else ⟨6,3,9,1,8,5,0,7,4,2,10,14,13,12,11⟩)) else (if p <= 88 then (if p <= 87 then ⟨10,3,13,1,12,5,0,11,4,2,6,14,9,8,7⟩ else ⟨6,10,14,1,8,12,0,7,11,2,3,9,13,5,4⟩) else ⟨10,6,14,1,12,8,0,11,7,2,3,13,9,5,4⟩)))) else (if p <= 104 then (if p <= 97 then (if p <= 93 then (if p <= 91 then (if p <= 90 then ⟨3,6,9,10,13,14,0,4,7,11,1,5,8,12,2⟩ else ⟨3,10,13,6,9,14,0,4,11,7,1,5,12,8,2⟩) else (if p <= 92 then ⟨6,3,9,10,14,13,0,7,4,11,1,8,5,12,2⟩ else ⟨10,3,13,6,14,9,0,11,4,7,1,12,5,8,2⟩)) else (if p <= 95 then (if p <= 94 then ⟨6,10,14,3,9,13,0,7,11,4,1,8,12,5,2⟩ else ⟨10,6,14,3,13,9,0,11,7,4,1,12,8,5,2⟩) else (if p <= 96 then ⟨1,3,5,6,8,9,10,12,13,14,0,2,4,7,11⟩ else ⟨1,3,5,10,12,13,6,8,9,14,0,2,4,11,7⟩))) else (if p <= 101 then (if p <= 99 then (if p <= 98 then ⟨1,6,8,3,5,9,10,12,14,13,0,2,7,4,11⟩ else ⟨1,10,12,3,5,13,6,8,14,9,0,2,11,4,7⟩) else (if p <= 100 then ⟨1,6,8,10,12,14,3,5,9,13,0,2,7,11,4⟩ else ⟨1,10,12,6,8,14,3,5,13,9,0,2,11,7,4⟩)) else (if p <= 103 then (if p <= 102 then ⟨3,1,5,6,9,8,10,13,12,14,0,4,2,7,11⟩ else ⟨3,1,5,10,13,12,6,9,8,14,0,4,2,11,7⟩) else ⟨6,1,8,3,9,5,10,14,12,13,0,7,2,4,11⟩))) else (if p <= 112 then (if p <= 108 then (if p <= 106 then (if p <= 105 then ⟨10,1,12,3,13,5,6,14,8,9,0,11,2,4,7⟩ else ⟨6,1,8,10,14,12,3,9,5,13,0,7,2,11,4⟩) else (if p <= 107 then ⟨10,1,12,6,14,8,3,13,5,9,0,11,2,7,4⟩ else ⟨3,6,9,1,5,8,10,13,14,12,0,4,7,2,11⟩)) else (if p <= 110 then (if p <= 109 then ⟨3,10,13,1,5,12,6,9,14,8,0,4,11,2,7⟩ else ⟨6,3,9,1,8,5,10,14,13,12,0,7,4,2,11⟩) else (if p <= 111 then ⟨10,3,13,1,12,5,6,14,9,8,0,11,4,2,7⟩ else ⟨6,10,14,1,8,12,3,9,13,5,0,7,11,2,4⟩))) else (if p <= 116 then (if p <= 114 then (if p <= 113 then ⟨10,6,14,1,12,8,3,13,9,5,0,11,7,2,4⟩ else ⟨3,6,9,10,13,14,1,5,8,12,0,4,7,11,2⟩) else (if p <= 115 then ⟨3,10,13,6,9,14,1,5,12,8,0,4,11,7,2⟩ else ⟨6,3,9,10,14,13,1,8,5,12,0,7,4,11,2⟩)) else (if p <= 118 then (if p <= 117 then ⟨10,3,13,6,14,9,1,12,5,8,0,11,4,7,2⟩ else ⟨6,10,14,3,9,13,1,8,12,5,0,7,11,4,2⟩) else ⟨10,6,14,3,13,9,1,12,8,5,0,11,7,4,2⟩))))))
private def permBRow (p : Nat) : Perm10 := (if p <= 59 then (if p <= 29 then (if p <= 14 then (if p <= 7 then (if p <= 3 then (if p <= 1 then (if p <= 0 then ⟨0,1,2,3,4,5,6,7,8,9⟩ else ⟨0,4,5,6,1,2,3,7,8,9⟩) else (if p <= 2 then ⟨1,0,2,3,4,7,8,5,6,9⟩ else ⟨4,0,5,6,1,7,8,2,3,9⟩)) else (if p <= 5 then (if p <= 4 then ⟨1,4,7,8,0,2,3,5,6,9⟩ else ⟨4,1,7,8,0,5,6,2,3,9⟩) else (if p <= 6 then ⟨0,2,1,3,5,4,6,7,9,8⟩ else ⟨0,5,4,6,2,1,3,7,9,8⟩))) else (if p <= 11 then (if p <= 9 then (if p <= 8 then ⟨1,2,0,3,7,4,8,5,9,6⟩ else ⟨4,5,0,6,7,1,8,2,9,3⟩) else (if p <= 10 then ⟨1,7,4,8,2,0,3,5,9,6⟩ else ⟨4,7,1,8,5,0,6,2,9,3⟩)) else (if p <= 13 then (if p <= 12 then ⟨2,0,1,3,5,7,9,4,6,8⟩ else ⟨5,0,4,6,2,7,9,1,3,8⟩) else ⟨2,1,0,3,7,5,9,4,8,6⟩))) else (if p <= 22 then (if p <= 18 then (if p <= 16 then (if p <= 15 then ⟨5,4,0,6,7,2,9,1,8,3⟩ else ⟨7,1,4,8,2,5,9,0,3,6⟩) else (if p <= 17 then ⟨7,4,1,8,5,2,9,0,6,3⟩ else ⟨2,5,7,9,0,1,3,4,6,8⟩)) else (if p <= 20 then (if p <= 19 then ⟨5,2,7,9,0,4,6,1,3,8⟩ else ⟨2,7,5,9,1,0,3,4,8,6⟩) else (if p <= 21 then ⟨5,7,2,9,4,0,6,1,8,3⟩ else ⟨7,2,5,9,1,4,8,0,3,6⟩))) else (if p <= 26 then (if p <= 24 then (if p <= 23 then ⟨7,5,2,9,4,1,8,0,6,3⟩ else ⟨0,1,3,2,4,6,5,8,7,9⟩) else (if p <= 25 then ⟨0,4,6,5,1,3,2,8,7,9⟩ else ⟨1,0,3,2,4,8,7,6,5,9⟩)) else (if p <= 28 then (if p <= 27 then ⟨4,0,6,5,1,8,7,3,2,9⟩ else ⟨1,4,8,7,0,3,2,6,5,9⟩) else ⟨4,1,8,7,0,6,5,3,2,9⟩)))) else (if p <= 44 then (if p <= 37 then (if p <= 33 then (if p <= 31 then (if p <= 30 then ⟨0,2,3,1,5,6,4,9,7,8⟩ else ⟨0,5,6,4,2,3,1,9,7,8⟩) else (if p <= 32 then ⟨1,2,3,0,7,8,4,9,5,6⟩ else ⟨4,5,6,0,7,8,1,9,2,3⟩)) else (if p <= 35 then (if p <= 34 then ⟨1,7,8,4,2,3,0,9,5,6⟩ else ⟨4,7,8,1,5,6,0,9,2,3⟩) else (if p <= 36 then ⟨2,0,3,1,5,9,7,6,4,8⟩ else ⟨5,0,6,4,2,9,7,3,1,8⟩))) else (if p <= 41 then (if p <= 39 then (if p <= 38 then ⟨2,1,3,0,7,9,5,8,4,6⟩ else ⟨5,4,6,0,7,9,2,8,1,3⟩) else (if p <= 40 then ⟨7,1,8,4,2,9,5,3,0,6⟩ else ⟨7,4,8,1,5,9,2,6,0,3⟩)) else (if p <= 43 then (if p <= 42 then ⟨2,5,9,7,0,3,1,6,4,8⟩ else ⟨5,2,9,7,0,6,4,3,1,8⟩) else ⟨2,7,9,5,1,3,0,8,4,6⟩))) else (if p <= 52 then (if p <= 48 then (if p <= 46 then (if p <= 45 then ⟨5,7,9,2,4,6,0,8,1,3⟩ else ⟨7,2,9,5,1,8,4,3,0,6⟩) else (if p <= 47 then ⟨7,5,9,2,4,8,1,6,0,3⟩ else ⟨0,3,1,2,6,4,5,8,9,7⟩)) else (if p <= 50 then (if p <= 49 then ⟨0,6,4,5,3,1,2,8,9,7⟩ else ⟨1,3,0,2,8,4,7,6,9,5⟩) else (if p <= 51 then ⟨4,6,0,5,8,1,7,3,9,2⟩ else ⟨1,8,4,7,3,0,2,6,9,5⟩))) else (if p <= 56 then (if p <= 54 then (if p <= 53 then ⟨4,8,1,7,6,0,5,3,9,2⟩ else ⟨0,3,2,1,6,5,4,9,8,7⟩) else (if p <= 55 then ⟨0,6,5,4,3,2,1,9,8,7⟩ else ⟨1,3,2,0,8,7,4,9,6,5⟩)) else (if p <= 58 then (if p <= 57 then ⟨4,6,5,0,8,7,1,9,3,2⟩ else ⟨1,8,7,4,3,2,0,9,6,5⟩) else ⟨4,8,7,1,6,5,0,9,3,2⟩))))) else (if p <= 89 then (if p <= 74 then (if p <= 67 then (if p <= 63 then (if p <= 61 then (if p <= 60 then ⟨2,3,0,1,9,5,7,6,8,4⟩ else ⟨5,6,0,4,9,2,7,3,8,1⟩) else (if p <= 62 then ⟨2,3,1,0,9,7,5,8,6,4⟩ else ⟨5,6,4,0,9,7,2,8,3,1⟩)) else (if p <= 65 then (if p <= 64 then ⟨7,8,1,4,9,2,5,3,6,0⟩ else ⟨7,8,4,1,9,5,2,6,3,0⟩) else (if p <= 66 then ⟨2,9,5,7,3,0,1,6,8,4⟩ else ⟨5,9,2,7,6,0,4,3,8,1⟩))) else (if p <= 71 then (if p <= 69 then (if p <= 68 then ⟨2,9,7,5,3,1,0,8,6,4⟩ else ⟨5,9,7,2,6,4,0,8,3,1⟩) else (if p <= 70 then ⟨7,9,2,5,8,1,4,3,6,0⟩ else ⟨7,9,5,2,8,4,1,6,3,0⟩)) else (if p <= 73 then (if p <= 72 then ⟨3,0,1,2,6,8,9,4,5,7⟩ else ⟨6,0,4,5,3,8,9,1,2,7⟩) else ⟨3,1,0,2,8,6,9,4,7,5⟩))) else (if p <= 82 then (if p <= 78 then (if p <= 76 then (if p <= 75 then ⟨6,4,0,5,8,3,9,1,7,2⟩ else ⟨8,1,4,7,3,6,9,0,2,5⟩) else (if p <= 77 then ⟨8,4,1,7,6,3,9,0,5,2⟩ else ⟨3,0,2,1,6,9,8,5,4,7⟩)) else (if p <= 80 then (if p <= 79 then ⟨6,0,5,4,3,9,8,2,1,7⟩ else ⟨3,1,2,0,8,9,6,7,4,5⟩) else (if p <= 81 then ⟨6,4,5,0,8,9,3,7,1,2⟩ else ⟨8,1,7,4,3,9,6,2,0,5⟩))) else (if p <= 86 then (if p <= 84 then (if p <= 83 then ⟨8,4,7,1,6,9,3,5,0,2⟩ else ⟨3,2,0,1,9,6,8,5,7,4⟩) else (if p <= 85 then ⟨6,5,0,4,9,3,8,2,7,1⟩ else ⟨3,2,1,0,9,8,6,7,5,4⟩)) else (if p <= 88 then (if p <= 87 then ⟨6,5,4,0,9,8,3,7,2,1⟩ else ⟨8,7,1,4,9,3,6,2,5,0⟩) else ⟨8,7,4,1,9,6,3,5,2,0⟩)))) else (if p <= 104 then (if p <= 97 then (if p <= 93 then (if p <= 91 then (if p <= 90 then ⟨9,2,5,7,3,6,8,0,1,4⟩ else ⟨9,5,2,7,6,3,8,0,4,1⟩) else (if p <= 92 then ⟨9,2,7,5,3,8,6,1,0,4⟩ else ⟨9,5,7,2,6,8,3,4,0,1⟩)) else (if p <= 95 then (if p <= 94 then ⟨9,7,2,5,8,3,6,1,4,0⟩ else ⟨9,7,5,2,8,6,3,4,1,0⟩) else (if p <= 96 then ⟨3,6,8,9,0,1,2,4,5,7⟩ else ⟨6,3,8,9,0,4,5,1,2,7⟩))) else (if p <= 101 then (if p <= 99 then (if p <= 98 then ⟨3,8,6,9,1,0,2,4,7,5⟩ else ⟨6,8,3,9,4,0,5,1,7,2⟩) else (if p <= 100 then ⟨8,3,6,9,1,4,7,0,2,5⟩ else ⟨8,6,3,9,4,1,7,0,5,2⟩)) else (if p <= 103 then (if p <= 102 then ⟨3,6,9,8,0,2,1,5,4,7⟩ else ⟨6,3,9,8,0,5,4,2,1,7⟩) else ⟨3,8,9,6,1,2,0,7,4,5⟩))) else (if p <= 112 then (if p <= 108 then (if p <= 106 then (if p <= 105 then ⟨6,8,9,3,4,5,0,7,1,2⟩ else ⟨8,3,9,6,1,7,4,2,0,5⟩) else (if p <= 107 then ⟨8,6,9,3,4,7,1,5,0,2⟩ else ⟨3,9,6,8,2,0,1,5,7,4⟩)) else (if p <= 110 then (if p <= 109 then ⟨6,9,3,8,5,0,4,2,7,1⟩ else ⟨3,9,8,6,2,1,0,7,5,4⟩) else (if p <= 111 then ⟨6,9,8,3,5,4,0,7,2,1⟩ else ⟨8,9,3,6,7,1,4,2,5,0⟩))) else (if p <= 116 then (if p <= 114 then (if p <= 113 then ⟨8,9,6,3,7,4,1,5,2,0⟩ else ⟨9,3,6,8,2,5,7,0,1,4⟩) else (if p <= 115 then ⟨9,6,3,8,5,2,7,0,4,1⟩ else ⟨9,3,8,6,2,7,5,1,0,4⟩)) else (if p <= 118 then (if p <= 117 then ⟨9,6,8,3,5,7,2,4,0,1⟩ else ⟨9,8,3,6,7,2,5,1,4,0⟩) else ⟨9,8,6,3,7,5,2,4,1,0⟩))))))
private def perm5 (p : Nat) (i : Fin 5) : Fin 5 := (perm5Row p).get i
private def applyA (p : Nat) (m : Mask15) : Mask15 := applyP15 (permARow p) m
private def applyB (p : Nat) (m : Mask10) : Mask10 := applyP10 (permBRow p) m

private def checkPullA : Bool :=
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

private def canonRep (o : Nat) : Mask10 := (if o <= 16 then (if o <= 8 then (if o <= 4 then (if o <= 2 then (if o <= 1 then (if o <= 0 then ⟨T,F,F,F,F,F,F,F,F,F⟩ else ⟨T,T,F,F,F,F,F,F,F,F⟩) else ⟨T,T,T,F,F,F,F,F,F,F⟩) else (if o <= 3 then ⟨T,T,T,T,F,F,F,F,F,F⟩ else ⟨T,T,F,F,T,F,F,F,F,F⟩)) else (if o <= 6 then (if o <= 5 then ⟨F,F,T,F,T,F,F,F,F,F⟩ else ⟨T,F,T,F,T,F,F,F,F,F⟩) else (if o <= 7 then ⟨T,T,T,F,T,F,F,F,F,F⟩ else ⟨F,F,T,T,T,F,F,F,F,F⟩))) else (if o <= 12 then (if o <= 10 then (if o <= 9 then ⟨T,F,T,T,T,F,F,F,F,F⟩ else ⟨T,T,T,T,T,F,F,F,F,F⟩) else (if o <= 11 then ⟨F,T,T,F,T,T,F,F,F,F⟩ else ⟨T,T,T,F,T,T,F,F,F,F⟩)) else (if o <= 14 then (if o <= 13 then ⟨F,T,F,T,T,T,F,F,F,F⟩ else ⟨T,T,F,T,T,T,F,F,F,F⟩) else (if o <= 15 then ⟨F,T,T,T,T,T,F,F,F,F⟩ else ⟨T,T,T,T,T,T,F,F,F,F⟩)))) else (if o <= 24 then (if o <= 20 then (if o <= 18 then (if o <= 17 then ⟨F,T,T,T,T,T,T,F,F,F⟩ else ⟨T,T,T,T,T,T,T,F,F,F⟩) else (if o <= 19 then ⟨T,T,T,F,T,T,F,T,F,F⟩ else ⟨F,F,F,T,T,T,F,T,F,F⟩)) else (if o <= 22 then (if o <= 21 then ⟨T,F,F,T,T,T,F,T,F,F⟩ else ⟨T,T,F,T,T,T,F,T,F,F⟩) else (if o <= 23 then ⟨T,T,T,T,T,T,F,T,F,F⟩ else ⟨T,T,T,T,F,F,T,T,F,F⟩))) else (if o <= 28 then (if o <= 26 then (if o <= 25 then ⟨F,F,T,T,T,F,T,T,F,F⟩ else ⟨T,F,T,T,T,F,T,T,F,F⟩) else (if o <= 27 then ⟨T,T,T,T,T,F,T,T,F,F⟩ else ⟨F,T,T,T,T,T,T,T,F,F⟩)) else (if o <= 30 then (if o <= 29 then ⟨T,T,T,T,T,T,T,T,F,F⟩ else ⟨T,T,T,T,F,T,T,T,T,F⟩) else (if o <= 31 then ⟨T,T,T,T,T,T,T,T,T,F⟩ else ⟨T,T,T,T,T,T,T,T,T,T⟩)))))
private def canonIdx (b : Mask10) : Nat := (if b.b9 then (if b.b8 then (if b.b7 then (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 32 else 31) else (if b.b0 then 31 else 29)) else (if b.b1 then (if b.b0 then 31 else 29) else (if b.b0 then 29 else 23))) else (if b.b2 then (if b.b1 then (if b.b0 then 31 else 29) else (if b.b0 then 29 else 23)) else (if b.b1 then (if b.b0 then 29 else 23) else (if b.b0 then 23 else 19)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 31 else 29) else (if b.b0 then 29 else 18)) else (if b.b1 then (if b.b0 then 30 else 27) else (if b.b0 then 27 else 16))) else (if b.b2 then (if b.b1 then (if b.b0 then 30 else 27) else (if b.b0 then 27 else 16)) else (if b.b1 then (if b.b0 then 28 else 22) else (if b.b0 then 22 else 12))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 31 else 29) else (if b.b0 then 30 else 27)) else (if b.b1 then (if b.b0 then 29 else 18) else (if b.b0 then 27 else 16))) else (if b.b2 then (if b.b1 then (if b.b0 then 30 else 27) else (if b.b0 then 28 else 22)) else (if b.b1 then (if b.b0 then 27 else 16) else (if b.b0 then 22 else 12)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 29 else 23) else (if b.b0 then 27 else 16)) else (if b.b1 then (if b.b0 then 27 else 16) else (if b.b0 then 24 else 10))) else (if b.b2 then (if b.b1 then (if b.b0 then 28 else 22) else (if b.b0 then 26 else 14)) else (if b.b1 then (if b.b0 then 26 else 14) else (if b.b0 then 21 else 7)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 31 else 29) else (if b.b0 then 30 else 27)) else (if b.b1 then (if b.b0 then 30 else 27) else (if b.b0 then 28 else 22))) else (if b.b2 then (if b.b1 then (if b.b0 then 29 else 18) else (if b.b0 then 27 else 16)) else (if b.b1 then (if b.b0 then 27 else 16) else (if b.b0 then 22 else 12)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 29 else 23) else (if b.b0 then 27 else 16)) else (if b.b1 then (if b.b0 then 28 else 22) else (if b.b0 then 26 else 14))) else (if b.b2 then (if b.b1 then (if b.b0 then 27 else 16) else (if b.b0 then 24 else 10)) else (if b.b1 then (if b.b0 then 26 else 14) else (if b.b0 then 21 else 7))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 29 else 23) else (if b.b0 then 28 else 22)) else (if b.b1 then (if b.b0 then 27 else 16) else (if b.b0 then 26 else 14))) else (if b.b2 then (if b.b1 then (if b.b0 then 27 else 16) else (if b.b0 then 26 else 14)) else (if b.b1 then (if b.b0 then 24 else 10) else (if b.b0 then 21 else 7)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 23 else 19) else (if b.b0 then 22 else 12)) else (if b.b1 then (if b.b0 then 22 else 12) else (if b.b0 then 21 else 7))) else (if b.b2 then (if b.b1 then (if b.b0 then 22 else 12) else (if b.b0 then 21 else 7)) else (if b.b1 then (if b.b0 then 21 else 7) else (if b.b0 then 20 else 4))))))) else (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 31 else 30) else (if b.b0 then 29 else 27)) else (if b.b1 then (if b.b0 then 29 else 27) else (if b.b0 then 18 else 16))) else (if b.b2 then (if b.b1 then (if b.b0 then 30 else 28) else (if b.b0 then 27 else 22)) else (if b.b1 then (if b.b0 then 27 else 22) else (if b.b0 then 16 else 12)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 29 else 27) else (if b.b0 then 23 else 16)) else (if b.b1 then (if b.b0 then 27 else 24) else (if b.b0 then 16 else 10))) else (if b.b2 then (if b.b1 then (if b.b0 then 28 else 26) else (if b.b0 then 22 else 14)) else (if b.b1 then (if b.b0 then 26 else 21) else (if b.b0 then 14 else 7))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 29 else 27) else (if b.b0 then 27 else 24)) else (if b.b1 then (if b.b0 then 23 else 16) else (if b.b0 then 16 else 10))) else (if b.b2 then (if b.b1 then (if b.b0 then 28 else 26) else (if b.b0 then 26 else 21)) else (if b.b1 then (if b.b0 then 22 else 14) else (if b.b0 then 14 else 7)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 18 else 16) else (if b.b0 then 16 else 10)) else (if b.b1 then (if b.b0 then 16 else 10) else (if b.b0 then 10 else 3))) else (if b.b2 then (if b.b1 then (if b.b0 then 17 else 15) else (if b.b0 then 15 else 9)) else (if b.b1 then (if b.b0 then 15 else 9) else (if b.b0 then 9 else 2)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 30 else 28) else (if b.b0 then 28 else 26)) else (if b.b1 then (if b.b0 then 28 else 26) else (if b.b0 then 17 else 15))) else (if b.b2 then (if b.b1 then (if b.b0 then 28 else 17) else (if b.b0 then 26 else 15)) else (if b.b1 then (if b.b0 then 26 else 15) else (if b.b0 then 15 else 11)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 27 else 22) else (if b.b0 then 22 else 14)) else (if b.b1 then (if b.b0 then 26 else 21) else (if b.b0 then 15 else 9))) else (if b.b2 then (if b.b1 then (if b.b0 then 26 else 15) else (if b.b0 then 21 else 9)) else (if b.b1 then (if b.b0 then 25 else 13) else (if b.b0 then 13 else 6))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 27 else 22) else (if b.b0 then 26 else 21)) else (if b.b1 then (if b.b0 then 22 else 14) else (if b.b0 then 15 else 9))) else (if b.b2 then (if b.b1 then (if b.b0 then 26 else 15) else (if b.b0 then 25 else 13)) else (if b.b1 then (if b.b0 then 21 else 9) else (if b.b0 then 13 else 6)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 16 else 12) else (if b.b0 then 14 else 7)) else (if b.b1 then (if b.b0 then 14 else 7) else (if b.b0 then 9 else 2))) else (if b.b2 then (if b.b1 then (if b.b0 then 15 else 11) else (if b.b0 then 13 else 6)) else (if b.b1 then (if b.b0 then 13 else 6) else (if b.b0 then 8 else 1)))))))) else (if b.b7 then (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 31 else 30) else (if b.b0 then 29 else 27)) else (if b.b1 then (if b.b0 then 30 else 28) else (if b.b0 then 27 else 22))) else (if b.b2 then (if b.b1 then (if b.b0 then 29 else 27) else (if b.b0 then 18 else 16)) else (if b.b1 then (if b.b0 then 27 else 22) else (if b.b0 then 16 else 12)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 29 else 27) else (if b.b0 then 23 else 16)) else (if b.b1 then (if b.b0 then 28 else 26) else (if b.b0 then 22 else 14))) else (if b.b2 then (if b.b1 then (if b.b0 then 27 else 24) else (if b.b0 then 16 else 10)) else (if b.b1 then (if b.b0 then 26 else 21) else (if b.b0 then 14 else 7))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 30 else 28) else (if b.b0 then 28 else 26)) else (if b.b1 then (if b.b0 then 28 else 17) else (if b.b0 then 26 else 15))) else (if b.b2 then (if b.b1 then (if b.b0 then 28 else 26) else (if b.b0 then 17 else 15)) else (if b.b1 then (if b.b0 then 26 else 15) else (if b.b0 then 15 else 11)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 27 else 22) else (if b.b0 then 22 else 14)) else (if b.b1 then (if b.b0 then 26 else 15) else (if b.b0 then 21 else 9))) else (if b.b2 then (if b.b1 then (if b.b0 then 26 else 21) else (if b.b0 then 15 else 9)) else (if b.b1 then (if b.b0 then 25 else 13) else (if b.b0 then 13 else 6)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 29 else 27) else (if b.b0 then 27 else 24)) else (if b.b1 then (if b.b0 then 28 else 26) else (if b.b0 then 26 else 21))) else (if b.b2 then (if b.b1 then (if b.b0 then 23 else 16) else (if b.b0 then 16 else 10)) else (if b.b1 then (if b.b0 then 22 else 14) else (if b.b0 then 14 else 7)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 18 else 16) else (if b.b0 then 16 else 10)) else (if b.b1 then (if b.b0 then 17 else 15) else (if b.b0 then 15 else 9))) else (if b.b2 then (if b.b1 then (if b.b0 then 16 else 10) else (if b.b0 then 10 else 3)) else (if b.b1 then (if b.b0 then 15 else 9) else (if b.b0 then 9 else 2))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 27 else 22) else (if b.b0 then 26 else 21)) else (if b.b1 then (if b.b0 then 26 else 15) else (if b.b0 then 25 else 13))) else (if b.b2 then (if b.b1 then (if b.b0 then 22 else 14) else (if b.b0 then 15 else 9)) else (if b.b1 then (if b.b0 then 21 else 9) else (if b.b0 then 13 else 6)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 16 else 12) else (if b.b0 then 14 else 7)) else (if b.b1 then (if b.b0 then 15 else 11) else (if b.b0 then 13 else 6))) else (if b.b2 then (if b.b1 then (if b.b0 then 14 else 7) else (if b.b0 then 9 else 2)) else (if b.b1 then (if b.b0 then 13 else 6) else (if b.b0 then 8 else 1))))))) else (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 29 else 28) else (if b.b0 then 23 else 22)) else (if b.b1 then (if b.b0 then 27 else 26) else (if b.b0 then 16 else 14))) else (if b.b2 then (if b.b1 then (if b.b0 then 27 else 26) else (if b.b0 then 16 else 14)) else (if b.b1 then (if b.b0 then 24 else 21) else (if b.b0 then 10 else 7)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 23 else 22) else (if b.b0 then 19 else 12)) else (if b.b1 then (if b.b0 then 22 else 21) else (if b.b0 then 12 else 7))) else (if b.b2 then (if b.b1 then (if b.b0 then 22 else 21) else (if b.b0 then 12 else 7)) else (if b.b1 then (if b.b0 then 21 else 20) else (if b.b0 then 7 else 4))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 27 else 26) else (if b.b0 then 22 else 21)) else (if b.b1 then (if b.b0 then 22 else 15) else (if b.b0 then 14 else 9))) else (if b.b2 then (if b.b1 then (if b.b0 then 26 else 25) else (if b.b0 then 15 else 13)) else (if b.b1 then (if b.b0 then 21 else 13) else (if b.b0 then 9 else 6)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 16 else 14) else (if b.b0 then 12 else 7)) else (if b.b1 then (if b.b0 then 14 else 9) else (if b.b0 then 7 else 2))) else (if b.b2 then (if b.b1 then (if b.b0 then 15 else 13) else (if b.b0 then 11 else 6)) else (if b.b1 then (if b.b0 then 13 else 8) else (if b.b0 then 6 else 1)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 27 else 26) else (if b.b0 then 22 else 21)) else (if b.b1 then (if b.b0 then 26 else 25) else (if b.b0 then 15 else 13))) else (if b.b2 then (if b.b1 then (if b.b0 then 22 else 15) else (if b.b0 then 14 else 9)) else (if b.b1 then (if b.b0 then 21 else 13) else (if b.b0 then 9 else 6)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 16 else 14) else (if b.b0 then 12 else 7)) else (if b.b1 then (if b.b0 then 15 else 13) else (if b.b0 then 11 else 6))) else (if b.b2 then (if b.b1 then (if b.b0 then 14 else 9) else (if b.b0 then 7 else 2)) else (if b.b1 then (if b.b0 then 13 else 8) else (if b.b0 then 6 else 1))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 24 else 21) else (if b.b0 then 21 else 20)) else (if b.b1 then (if b.b0 then 21 else 13) else (if b.b0 then 13 else 8))) else (if b.b2 then (if b.b1 then (if b.b0 then 21 else 13) else (if b.b0 then 13 else 8)) else (if b.b1 then (if b.b0 then 20 else 8) else (if b.b0 then 8 else 5)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 10 else 7) else (if b.b0 then 7 else 4)) else (if b.b1 then (if b.b0 then 9 else 6) else (if b.b0 then 6 else 1))) else (if b.b2 then (if b.b1 then (if b.b0 then 9 else 6) else (if b.b0 then 6 else 1)) else (if b.b1 then (if b.b0 then 8 else 5) else (if b.b0 then 5 else 0))))))))) else (if b.b8 then (if b.b7 then (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 31 else 30) else (if b.b0 then 30 else 28)) else (if b.b1 then (if b.b0 then 29 else 27) else (if b.b0 then 27 else 22))) else (if b.b2 then (if b.b1 then (if b.b0 then 29 else 27) else (if b.b0 then 27 else 22)) else (if b.b1 then (if b.b0 then 18 else 16) else (if b.b0 then 16 else 12)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 30 else 28) else (if b.b0 then 28 else 17)) else (if b.b1 then (if b.b0 then 28 else 26) else (if b.b0 then 26 else 15))) else (if b.b2 then (if b.b1 then (if b.b0 then 28 else 26) else (if b.b0 then 26 else 15)) else (if b.b1 then (if b.b0 then 17 else 15) else (if b.b0 then 15 else 11))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 29 else 27) else (if b.b0 then 28 else 26)) else (if b.b1 then (if b.b0 then 23 else 16) else (if b.b0 then 22 else 14))) else (if b.b2 then (if b.b1 then (if b.b0 then 27 else 24) else (if b.b0 then 26 else 21)) else (if b.b1 then (if b.b0 then 16 else 10) else (if b.b0 then 14 else 7)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 27 else 22) else (if b.b0 then 26 else 15)) else (if b.b1 then (if b.b0 then 22 else 14) else (if b.b0 then 21 else 9))) else (if b.b2 then (if b.b1 then (if b.b0 then 26 else 21) else (if b.b0 then 25 else 13)) else (if b.b1 then (if b.b0 then 15 else 9) else (if b.b0 then 13 else 6)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 29 else 27) else (if b.b0 then 28 else 26)) else (if b.b1 then (if b.b0 then 27 else 24) else (if b.b0 then 26 else 21))) else (if b.b2 then (if b.b1 then (if b.b0 then 23 else 16) else (if b.b0 then 22 else 14)) else (if b.b1 then (if b.b0 then 16 else 10) else (if b.b0 then 14 else 7)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 27 else 22) else (if b.b0 then 26 else 15)) else (if b.b1 then (if b.b0 then 26 else 21) else (if b.b0 then 25 else 13))) else (if b.b2 then (if b.b1 then (if b.b0 then 22 else 14) else (if b.b0 then 21 else 9)) else (if b.b1 then (if b.b0 then 15 else 9) else (if b.b0 then 13 else 6))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 18 else 16) else (if b.b0 then 17 else 15)) else (if b.b1 then (if b.b0 then 16 else 10) else (if b.b0 then 15 else 9))) else (if b.b2 then (if b.b1 then (if b.b0 then 16 else 10) else (if b.b0 then 15 else 9)) else (if b.b1 then (if b.b0 then 10 else 3) else (if b.b0 then 9 else 2)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 16 else 12) else (if b.b0 then 15 else 11)) else (if b.b1 then (if b.b0 then 14 else 7) else (if b.b0 then 13 else 6))) else (if b.b2 then (if b.b1 then (if b.b0 then 14 else 7) else (if b.b0 then 13 else 6)) else (if b.b1 then (if b.b0 then 9 else 2) else (if b.b0 then 8 else 1))))))) else (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 29 else 28) else (if b.b0 then 27 else 26)) else (if b.b1 then (if b.b0 then 23 else 22) else (if b.b0 then 16 else 14))) else (if b.b2 then (if b.b1 then (if b.b0 then 27 else 26) else (if b.b0 then 24 else 21)) else (if b.b1 then (if b.b0 then 16 else 14) else (if b.b0 then 10 else 7)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 27 else 26) else (if b.b0 then 22 else 15)) else (if b.b1 then (if b.b0 then 22 else 21) else (if b.b0 then 14 else 9))) else (if b.b2 then (if b.b1 then (if b.b0 then 26 else 25) else (if b.b0 then 21 else 13)) else (if b.b1 then (if b.b0 then 15 else 13) else (if b.b0 then 9 else 6))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 23 else 22) else (if b.b0 then 22 else 21)) else (if b.b1 then (if b.b0 then 19 else 12) else (if b.b0 then 12 else 7))) else (if b.b2 then (if b.b1 then (if b.b0 then 22 else 21) else (if b.b0 then 21 else 20)) else (if b.b1 then (if b.b0 then 12 else 7) else (if b.b0 then 7 else 4)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 16 else 14) else (if b.b0 then 14 else 9)) else (if b.b1 then (if b.b0 then 12 else 7) else (if b.b0 then 7 else 2))) else (if b.b2 then (if b.b1 then (if b.b0 then 15 else 13) else (if b.b0 then 13 else 8)) else (if b.b1 then (if b.b0 then 11 else 6) else (if b.b0 then 6 else 1)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 27 else 26) else (if b.b0 then 26 else 25)) else (if b.b1 then (if b.b0 then 22 else 21) else (if b.b0 then 15 else 13))) else (if b.b2 then (if b.b1 then (if b.b0 then 22 else 15) else (if b.b0 then 21 else 13)) else (if b.b1 then (if b.b0 then 14 else 9) else (if b.b0 then 9 else 6)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 24 else 21) else (if b.b0 then 21 else 13)) else (if b.b1 then (if b.b0 then 21 else 20) else (if b.b0 then 13 else 8))) else (if b.b2 then (if b.b1 then (if b.b0 then 21 else 13) else (if b.b0 then 20 else 8)) else (if b.b1 then (if b.b0 then 13 else 8) else (if b.b0 then 8 else 5))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 16 else 14) else (if b.b0 then 15 else 13)) else (if b.b1 then (if b.b0 then 12 else 7) else (if b.b0 then 11 else 6))) else (if b.b2 then (if b.b1 then (if b.b0 then 14 else 9) else (if b.b0 then 13 else 8)) else (if b.b1 then (if b.b0 then 7 else 2) else (if b.b0 then 6 else 1)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 10 else 7) else (if b.b0 then 9 else 6)) else (if b.b1 then (if b.b0 then 7 else 4) else (if b.b0 then 6 else 1))) else (if b.b2 then (if b.b1 then (if b.b0 then 9 else 6) else (if b.b0 then 8 else 5)) else (if b.b1 then (if b.b0 then 6 else 1) else (if b.b0 then 5 else 0)))))))) else (if b.b7 then (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 29 else 28) else (if b.b0 then 27 else 26)) else (if b.b1 then (if b.b0 then 27 else 26) else (if b.b0 then 24 else 21))) else (if b.b2 then (if b.b1 then (if b.b0 then 23 else 22) else (if b.b0 then 16 else 14)) else (if b.b1 then (if b.b0 then 16 else 14) else (if b.b0 then 10 else 7)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 27 else 26) else (if b.b0 then 22 else 15)) else (if b.b1 then (if b.b0 then 26 else 25) else (if b.b0 then 21 else 13))) else (if b.b2 then (if b.b1 then (if b.b0 then 22 else 21) else (if b.b0 then 14 else 9)) else (if b.b1 then (if b.b0 then 15 else 13) else (if b.b0 then 9 else 6))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 27 else 26) else (if b.b0 then 26 else 25)) else (if b.b1 then (if b.b0 then 22 else 15) else (if b.b0 then 21 else 13))) else (if b.b2 then (if b.b1 then (if b.b0 then 22 else 21) else (if b.b0 then 15 else 13)) else (if b.b1 then (if b.b0 then 14 else 9) else (if b.b0 then 9 else 6)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 24 else 21) else (if b.b0 then 21 else 13)) else (if b.b1 then (if b.b0 then 21 else 13) else (if b.b0 then 20 else 8))) else (if b.b2 then (if b.b1 then (if b.b0 then 21 else 20) else (if b.b0 then 13 else 8)) else (if b.b1 then (if b.b0 then 13 else 8) else (if b.b0 then 8 else 5)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 23 else 22) else (if b.b0 then 22 else 21)) else (if b.b1 then (if b.b0 then 22 else 21) else (if b.b0 then 21 else 20))) else (if b.b2 then (if b.b1 then (if b.b0 then 19 else 12) else (if b.b0 then 12 else 7)) else (if b.b1 then (if b.b0 then 12 else 7) else (if b.b0 then 7 else 4)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 16 else 14) else (if b.b0 then 14 else 9)) else (if b.b1 then (if b.b0 then 15 else 13) else (if b.b0 then 13 else 8))) else (if b.b2 then (if b.b1 then (if b.b0 then 12 else 7) else (if b.b0 then 7 else 2)) else (if b.b1 then (if b.b0 then 11 else 6) else (if b.b0 then 6 else 1))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 16 else 14) else (if b.b0 then 15 else 13)) else (if b.b1 then (if b.b0 then 14 else 9) else (if b.b0 then 13 else 8))) else (if b.b2 then (if b.b1 then (if b.b0 then 12 else 7) else (if b.b0 then 11 else 6)) else (if b.b1 then (if b.b0 then 7 else 2) else (if b.b0 then 6 else 1)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 10 else 7) else (if b.b0 then 9 else 6)) else (if b.b1 then (if b.b0 then 9 else 6) else (if b.b0 then 8 else 5))) else (if b.b2 then (if b.b1 then (if b.b0 then 7 else 4) else (if b.b0 then 6 else 1)) else (if b.b1 then (if b.b0 then 6 else 1) else (if b.b0 then 5 else 0))))))) else (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 18 else 17) else (if b.b0 then 16 else 15)) else (if b.b1 then (if b.b0 then 16 else 15) else (if b.b0 then 10 else 9))) else (if b.b2 then (if b.b1 then (if b.b0 then 16 else 15) else (if b.b0 then 10 else 9)) else (if b.b1 then (if b.b0 then 10 else 9) else (if b.b0 then 3 else 2)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 16 else 15) else (if b.b0 then 12 else 11)) else (if b.b1 then (if b.b0 then 14 else 13) else (if b.b0 then 7 else 6))) else (if b.b2 then (if b.b1 then (if b.b0 then 14 else 13) else (if b.b0 then 7 else 6)) else (if b.b1 then (if b.b0 then 9 else 8) else (if b.b0 then 2 else 1))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 16 else 15) else (if b.b0 then 14 else 13)) else (if b.b1 then (if b.b0 then 12 else 11) else (if b.b0 then 7 else 6))) else (if b.b2 then (if b.b1 then (if b.b0 then 14 else 13) else (if b.b0 then 9 else 8)) else (if b.b1 then (if b.b0 then 7 else 6) else (if b.b0 then 2 else 1)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 10 else 9) else (if b.b0 then 7 else 6)) else (if b.b1 then (if b.b0 then 7 else 6) else (if b.b0 then 4 else 1))) else (if b.b2 then (if b.b1 then (if b.b0 then 9 else 8) else (if b.b0 then 6 else 5)) else (if b.b1 then (if b.b0 then 6 else 5) else (if b.b0 then 1 else 0)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 16 else 15) else (if b.b0 then 14 else 13)) else (if b.b1 then (if b.b0 then 14 else 13) else (if b.b0 then 9 else 8))) else (if b.b2 then (if b.b1 then (if b.b0 then 12 else 11) else (if b.b0 then 7 else 6)) else (if b.b1 then (if b.b0 then 7 else 6) else (if b.b0 then 2 else 1)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 10 else 9) else (if b.b0 then 7 else 6)) else (if b.b1 then (if b.b0 then 9 else 8) else (if b.b0 then 6 else 5))) else (if b.b2 then (if b.b1 then (if b.b0 then 7 else 6) else (if b.b0 then 4 else 1)) else (if b.b1 then (if b.b0 then 6 else 5) else (if b.b0 then 1 else 0))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 10 else 9) else (if b.b0 then 9 else 8)) else (if b.b1 then (if b.b0 then 7 else 6) else (if b.b0 then 6 else 5))) else (if b.b2 then (if b.b1 then (if b.b0 then 7 else 6) else (if b.b0 then 6 else 5)) else (if b.b1 then (if b.b0 then 4 else 1) else (if b.b0 then 1 else 0)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 3 else 2) else (if b.b0 then 2 else 1)) else (if b.b1 then (if b.b0 then 2 else 1) else (if b.b0 then 1 else 0))) else (if b.b2 then (if b.b1 then (if b.b0 then 2 else 1) else (if b.b0 then 1 else 0)) else (if b.b1 then (if b.b0 then 1 else 0) else 0)))))))))
private def canonPerm (b : Mask10) : Nat := (if b.b9 then (if b.b8 then (if b.b7 then (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 64) else (if b.b0 then 61 else 93)) else (if b.b1 then (if b.b0 then 51 else 83) else (if b.b0 then 81 else 105))) else (if b.b2 then (if b.b1 then (if b.b0 then 9 else 41) else (if b.b0 then 39 else 45)) else (if b.b1 then (if b.b0 then 33 else 35) else 33))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 60 else 92) else 90) else (if b.b1 then (if b.b0 then 99 else 113) else (if b.b0 then 111 else 117))) else (if b.b2 then (if b.b1 then (if b.b0 then 21 else 71) else (if b.b0 then 69 else 93)) else (if b.b1 then (if b.b0 then 33 else 65) else (if b.b0 then 63 else 93))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 50 else 82) else (if b.b0 then 98 else 112)) else (if b.b1 then 76 else (if b.b0 then 101 else 107))) else (if b.b2 then (if b.b1 then (if b.b0 then 11 else 65) else (if b.b0 then 39 else 71)) else (if b.b1 then (if b.b0 then 59 else 83) else (if b.b0 then 57 else 83)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 80 else 104) else (if b.b0 then 110 else 116)) else (if b.b1 then (if b.b0 then 100 else 106) else (if b.b0 then 100 else 112))) else (if b.b2 then (if b.b1 then (if b.b0 then 80 else 112) else (if b.b0 then 91 else 95)) else (if b.b1 then (if b.b0 then 77 else 89) else (if b.b0 then 81 else 113)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 8 else 40) else (if b.b0 then 20 else 70)) else (if b.b1 then (if b.b0 then 10 else 64) else (if b.b0 then 81 else 113))) else (if b.b2 then (if b.b1 then 16 else (if b.b0 then 23 else 47)) else (if b.b1 then (if b.b0 then 17 else 41) else (if b.b0 then 33 else 41)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 38 else 44) else (if b.b0 then 68 else 92)) else (if b.b1 then (if b.b0 then 38 else 70) else (if b.b0 then 90 else 94))) else (if b.b2 then (if b.b1 then (if b.b0 then 22 else 46) else (if b.b0 then 22 else 70)) else (if b.b1 then (if b.b0 then 17 else 65) else (if b.b0 then 39 else 71))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 32 else 34) else (if b.b0 then 32 else 64)) else (if b.b1 then (if b.b0 then 58 else 82) else (if b.b0 then 76 else 88))) else (if b.b2 then (if b.b1 then (if b.b0 then 16 else 40) else (if b.b0 then 16 else 64)) else (if b.b1 then (if b.b0 then 16 else 64) else (if b.b0 then 33 else 65)))) else (if b.b3 then (if b.b2 then (if b.b1 then 32 else (if b.b0 then 62 else 92)) else (if b.b1 then (if b.b0 then 56 else 82) else (if b.b0 then 80 else 112))) else (if b.b2 then (if b.b1 then (if b.b0 then 32 else 40) else (if b.b0 then 38 else 70)) else (if b.b0 then 32 else 64)))))) else (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 48 else 96) else (if b.b0 then 79 else 109)) else (if b.b1 then (if b.b0 then 73 else 99) else (if b.b0 then 73 else 105))) else (if b.b2 then (if b.b1 then (if b.b0 then 9 else 41) else (if b.b0 then 63 else 69)) else (if b.b1 then (if b.b0 then 57 else 59) else 81))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 78 else 108) else (if b.b0 then 102 else 114)) else (if b.b1 then 97 else (if b.b0 then 103 else 109))) else (if b.b2 then (if b.b1 then (if b.b0 then 78 else 94) else (if b.b0 then 109 else 93)) else (if b.b1 then (if b.b0 then 75 else 83) else (if b.b0 then 87 else 111))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 72 else 98) else 96) else (if b.b1 then (if b.b0 then 96 else 100) else (if b.b0 then 97 else 99))) else (if b.b2 then (if b.b1 then (if b.b0 then 72 else 88) else (if b.b0 then 85 else 93)) else (if b.b1 then (if b.b0 then 99 else 83) else (if b.b0 then 81 else 105)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 72 else 104) else (if b.b0 then 102 else 108)) else (if b.b1 then (if b.b0 then 96 else 98) else 96)) else (if b.b2 then (if b.b1 then (if b.b0 then 72 else 104) else (if b.b0 then 102 else 114)) else (if b.b1 then (if b.b0 then 96 else 100) else (if b.b0 then 97 else 105)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 8 else 40) else (if b.b0 then 79 else 95)) else (if b.b1 then (if b.b0 then 73 else 89) else (if b.b0 then 73 else 105))) else (if b.b2 then (if b.b1 then 16 else (if b.b0 then 45 else 47)) else (if b.b1 then (if b.b0 then 35 else 41) else (if b.b0 then 81 else 41)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 62 else 68) else (if b.b0 then 108 else 92)) else (if b.b1 then (if b.b0 then 84 else 92) else (if b.b0 then 103 else 115))) else (if b.b2 then (if b.b1 then (if b.b0 then 44 else 46) else (if b.b0 then 114 else 94)) else (if b.b1 then (if b.b0 then 17 else 65) else (if b.b0 then 87 else 95))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 56 else 58) else (if b.b0 then 74 else 82)) else (if b.b1 then (if b.b0 then 98 else 82) else (if b.b0 then 97 else 101))) else (if b.b2 then (if b.b1 then (if b.b0 then 34 else 40) else (if b.b0 then 16 else 64)) else (if b.b1 then (if b.b0 then 100 else 88) else (if b.b0 then 81 else 89)))) else (if b.b3 then (if b.b2 then (if b.b1 then 80 else (if b.b0 then 86 else 110)) else (if b.b1 then (if b.b0 then 80 else 104) else (if b.b0 then 96 else 104))) else (if b.b2 then (if b.b1 then (if b.b0 then 80 else 40) else (if b.b0 then 86 else 94)) else (if b.b1 then (if b.b0 then 80 else 88) else (if b.b0 then 96 else 112)))))))) else (if b.b7 then (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 6 else 18) else (if b.b0 then 37 else 67)) else (if b.b1 then (if b.b0 then 7 else 83) else (if b.b0 then 61 else 111))) else (if b.b2 then (if b.b1 then (if b.b0 then 13 else 21) else (if b.b0 then 13 else 45)) else (if b.b1 then (if b.b0 then 15 else 35) else 39))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 36 else 66) else (if b.b0 then 42 else 90)) else (if b.b1 then (if b.b0 then 36 else 92) else (if b.b0 then 67 else 91))) else (if b.b2 then (if b.b1 then 19 else (if b.b0 then 43 else 67)) else (if b.b1 then (if b.b0 then 15 else 41) else (if b.b0 then 63 else 69))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 6 else 82) else (if b.b0 then 37 else 93)) else (if b.b1 then 76 else (if b.b0 then 87 else 107))) else (if b.b2 then (if b.b1 then (if b.b0 then 13 else 47) else (if b.b0 then 13 else 45)) else (if b.b1 then (if b.b0 then 33 else 83) else 39))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 60 else 110) else (if b.b0 then 66 else 90)) else (if b.b1 then (if b.b0 then 86 else 106) else (if b.b0 then 90 else 118))) else (if b.b2 then (if b.b1 then (if b.b0 then 42 else 116) else (if b.b0 then 43 else 91)) else (if b.b1 then (if b.b0 then 15 else 89) else (if b.b0 then 63 else 93)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 12 else 20) else 18) else (if b.b1 then (if b.b0 then 12 else 46) else (if b.b0 then 43 else 117))) else (if b.b2 then (if b.b1 then (if b.b0 then 18 else 22) else (if b.b0 then 19 else 21)) else (if b.b1 then (if b.b0 then 21 else 23) else (if b.b0 then 21 else 45)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 12 else 44) else (if b.b0 then 42 else 66)) else (if b.b1 then (if b.b0 then 12 else 44) else (if b.b0 then 42 else 90))) else (if b.b2 then (if b.b1 then (if b.b0 then 18 else 20) else 18) else (if b.b1 then (if b.b0 then 18 else 22) else (if b.b0 then 19 else 45))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 14 else 34) else (if b.b0 then 14 else 40)) else (if b.b1 then (if b.b0 then 32 else 82) else (if b.b0 then 14 else 88))) else (if b.b2 then (if b.b1 then (if b.b0 then 20 else 22) else (if b.b0 then 19 else 23)) else (if b.b1 then (if b.b0 then 22 else 64) else (if b.b0 then 21 else 47)))) else (if b.b3 then (if b.b2 then (if b.b1 then 38 else (if b.b0 then 62 else 68)) else (if b.b1 then 38 else (if b.b0 then 62 else 92))) else (if b.b2 then (if b.b1 then (if b.b0 then 20 else 44) else (if b.b0 then 18 else 44)) else (if b.b1 then (if b.b0 then 20 else 46) else (if b.b0 then 18 else 70))))))) else (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 30 else (if b.b0 then 31 else 61)) else (if b.b1 then (if b.b0 then 55 else 73) else (if b.b0 then 79 else 85))) else (if b.b2 then (if b.b1 then 13 else (if b.b0 then 37 else 61)) else (if b.b1 then (if b.b0 then 13 else 35) else (if b.b0 then 61 else 63)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 30 else 60) else (if b.b0 then 30 else 90)) else (if b.b1 then (if b.b0 then 54 else 78) else (if b.b0 then 79 else 109))) else (if b.b2 then (if b.b1 then (if b.b0 then 30 else 36) else (if b.b0 then 37 else 67)) else (if b.b1 then 30 else 61)))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 54 else 72) else (if b.b0 then 55 else 79)) else (if b.b1 then (if b.b0 then 96 else 100) else (if b.b0 then 79 else 99))) else (if b.b2 then (if b.b1 then (if b.b0 then 31 else 13) else (if b.b0 then 37 else 61)) else (if b.b1 then (if b.b0 then 97 else 83) else (if b.b0 then 85 else 87)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 78 else 84) else (if b.b0 then 78 else 108)) else (if b.b1 then (if b.b0 then 78 else 98) else 102)) else (if b.b2 then (if b.b1 then (if b.b0 then 78 else 84) else (if b.b0 then 37 else 91)) else (if b.b1 then (if b.b0 then 78 else 98) else (if b.b0 then 85 else 109)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 12 else (if b.b0 then 31 else 37)) else (if b.b1 then (if b.b0 then 30 else 12) else (if b.b0 then 79 else 85))) else (if b.b2 then (if b.b1 then (if b.b0 then 18 else 22) else (if b.b0 then 19 else 21)) else (if b.b1 then (if b.b0 then 19 else 23) else (if b.b0 then 61 else 45)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 36 else 60) else (if b.b0 then 36 else 66)) else (if b.b1 then (if b.b0 then 36 else 60) else (if b.b0 then 36 else 90))) else (if b.b2 then (if b.b1 then (if b.b0 then 18 else 20) else 42) else (if b.b1 then (if b.b0 then 18 else 20) else (if b.b0 then 43 else 67))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 12 else 34) else 31) else (if b.b1 then (if b.b0 then 96 else 82) else (if b.b0 then 79 else 99))) else (if b.b2 then (if b.b1 then (if b.b0 then 18 else 22) else (if b.b0 then 19 else 21)) else (if b.b1 then (if b.b0 then 18 else 64) else (if b.b0 then 61 else 45)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 60 else 62) else 60) else (if b.b1 then (if b.b0 then 84 else 86) else (if b.b0 then 84 else 108))) else (if b.b2 then (if b.b1 then (if b.b0 then 60 else 44) else (if b.b0 then 42 else 66)) else (if b.b1 then (if b.b0 then 60 else 44) else (if b.b0 then 42 else 90))))))))) else (if b.b8 then (if b.b7 then (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 4) else (if b.b0 then 1 else 93)) else (if b.b1 then (if b.b0 then 27 else 53) else (if b.b0 then 51 else 105))) else (if b.b2 then (if b.b1 then (if b.b0 then 3 else 11) else (if b.b0 then 9 else 45)) else (if b.b1 then (if b.b0 then 3 else 35) else 33))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 92) else 90) else (if b.b1 then (if b.b0 then 27 else 83) else (if b.b0 then 81 else 117))) else (if b.b2 then (if b.b1 then (if b.b0 then 3 else 41) else (if b.b0 then 39 else 93)) else (if b.b1 then (if b.b0 then 3 else 35) else 33)))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 26 else 52) else (if b.b0 then 26 else 82)) else (if b.b1 then (if b.b0 then 28 else 76) else (if b.b0 then 53 else 77))) else (if b.b2 then (if b.b1 then 5 else (if b.b0 then 5 else 47)) else (if b.b1 then (if b.b0 then 29 else 53) else (if b.b0 then 53 else 59)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 50 else 104) else (if b.b0 then 80 else 116)) else (if b.b1 then (if b.b0 then 52 else 76) else (if b.b0 then 76 else 112))) else (if b.b2 then (if b.b1 then (if b.b0 then 28 else 106) else (if b.b0 then 5 else 95)) else (if b.b1 then (if b.b0 then 29 else 77) else (if b.b0 then 53 else 83)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 2 else 10) else (if b.b0 then 2 else 40)) else (if b.b1 then 4 else (if b.b0 then 29 else 107))) else (if b.b2 then (if b.b1 then (if b.b0 then 4 else 16) else (if b.b0 then 11 else 17)) else (if b.b1 then (if b.b0 then 5 else 11) else (if b.b0 then 11 else 35)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 8 else 44) else (if b.b0 then 38 else 92)) else (if b.b1 then (if b.b0 then 4 else 46) else (if b.b0 then 4 else 94))) else (if b.b2 then (if b.b1 then (if b.b0 then 10 else 16) else (if b.b0 then 16 else 70)) else (if b.b1 then (if b.b0 then 5 else 17) else (if b.b0 then 11 else 41))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b0 then 2 else 34) else (if b.b1 then (if b.b0 then 28 else 52) else (if b.b0 then 28 else 76))) else (if b.b2 then (if b.b1 then (if b.b0 then 4 else 10) else (if b.b0 then 4 else 16)) else (if b.b1 then 4 else (if b.b0 then 5 else 35)))) else (if b.b3 then (if b.b2 then 32 else (if b.b1 then (if b.b0 then 52 else 58) else (if b.b0 then 52 else 82))) else (if b.b2 then (if b.b1 then (if b.b0 then 10 else 34) else (if b.b0 then 10 else 40)) else (if b.b1 then (if b.b0 then 4 else 34) else (if b.b0 then 4 else 64))))))) else (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 24 else (if b.b0 then 49 else 79)) else (if b.b1 then (if b.b0 then 25 else 51) else (if b.b0 then 73 else 75))) else (if b.b2 then (if b.b1 then 3 else (if b.b0 then 3 else 45)) else (if b.b1 then (if b.b0 then 27 else 51) else (if b.b0 then 51 else 57)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 48 else 78) else (if b.b0 then 102 else 114)) else (if b.b1 then (if b.b0 then 49 else 73) else (if b.b0 then 73 else 109))) else (if b.b2 then (if b.b1 then (if b.b0 then 25 else 3) else (if b.b0 then 103 else 93)) else (if b.b1 then (if b.b0 then 27 else 51) else (if b.b0 then 75 else 81))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 24 else 50) else (if b.b0 then 48 else 72)) else (if b.b1 then (if b.b0 then 24 else 76) else (if b.b0 then 73 else 99))) else (if b.b2 then (if b.b1 then (if b.b0 then 24 else 26) else 24) else (if b.b1 then (if b.b0 then 27 else 53) else 51))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 72 else 74) else (if b.b0 then 72 else 108)) else (if b.b1 then (if b.b0 then 72 else 98) else 96)) else (if b.b2 then (if b.b1 then (if b.b0 then 72 else 74) else (if b.b0 then 72 else 108)) else (if b.b1 then (if b.b0 then 27 else 77) else (if b.b0 then 75 else 99)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 2 else (if b.b0 then 24 else 2)) else (if b.b1 then (if b.b0 then 25 else 27) else (if b.b0 then 73 else 75))) else (if b.b2 then (if b.b1 then (if b.b0 then 4 else 16) else (if b.b0 then 5 else 17)) else (if b.b1 then (if b.b0 then 5 else 11) else (if b.b0 then 51 else 35)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 2 else 44) else (if b.b0 then 102 else 92)) else (if b.b1 then 25 else (if b.b0 then 73 else 109))) else (if b.b2 then (if b.b1 then (if b.b0 then 4 else 16) else (if b.b0 then 4 else 70)) else (if b.b1 then (if b.b0 then 5 else 11) else (if b.b0 then 51 else 35))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b0 then 26 else 50) else (if b.b1 then (if b.b0 then 26 else 52) else (if b.b0 then 26 else 76))) else (if b.b2 then (if b.b0 then 4 else 10) else (if b.b1 then 28 else (if b.b0 then 29 else 53)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 50 else 56) else (if b.b0 then 74 else 80)) else (if b.b1 then 50 else (if b.b0 then 74 else 98))) else (if b.b2 then (if b.b0 then 50 else 34) else (if b.b1 then (if b.b0 then 28 else 52) else (if b.b0 then 28 else 76)))))))) else (if b.b7 then (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 7 else 37)) else (if b.b1 then (if b.b0 then 1 else 27) else (if b.b0 then 1 else 105))) else (if b.b2 then (if b.b1 then (if b.b0 then 1 else 9) else (if b.b0 then 13 else 15)) else (if b.b1 then (if b.b0 then 3 else 9) else (if b.b0 then 9 else 33)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 6 else 36) else (if b.b0 then 42 else 90)) else (if b.b1 then 1 else (if b.b0 then 43 else 91))) else (if b.b2 then (if b.b1 then (if b.b0 then 7 else 13) else (if b.b0 then 13 else 67)) else (if b.b1 then (if b.b0 then 3 else 9) else (if b.b0 then 15 else 39))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 26) else 0) else (if b.b1 then (if b.b0 then 28 else 76) else (if b.b0 then 29 else 77))) else (if b.b2 then (if b.b1 then (if b.b0 then 1 else 3) else (if b.b0 then 13 else 15)) else (if b.b1 then (if b.b0 then 3 else 53) else (if b.b0 then 9 else 33)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 104) else (if b.b0 then 42 else 90)) else (if b.b1 then (if b.b0 then 28 else 76) else (if b.b0 then 28 else 112))) else (if b.b2 then (if b.b1 then 1 else (if b.b0 then 13 else 67)) else (if b.b1 then (if b.b0 then 3 else 53) else (if b.b0 then 9 else 33)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 8) else (if b.b0 then 6 else 12)) else (if b.b1 then (if b.b0 then 0 else 2) else 0)) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 16) else (if b.b0 then 13 else 21)) else (if b.b1 then (if b.b0 then 3 else 11) else 9))) else (if b.b3 then (if b.b1 then (if b.b0 then 12 else 14) else (if b.b0 then 12 else 66)) else (if b.b2 then (if b.b1 then (if b.b0 then 12 else 20) else 18) else (if b.b1 then (if b.b0 then 3 else 17) else (if b.b0 then 15 else 21))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b0 then 2 else 8) else (if b.b0 then 2 else 52)) else (if b.b2 then (if b.b1 then (if b.b0 then 2 else 10) else (if b.b0 then 2 else 16)) else (if b.b1 then 4 else (if b.b0 then 5 else 11)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 8 else 32) else (if b.b0 then 14 else 38)) else (if b.b0 then 8 else 32)) else (if b.b2 then (if b.b1 then 8 else (if b.b0 then 14 else 20)) else (if b.b1 then (if b.b0 then 4 else 10) else (if b.b0 then 4 else 16))))))) else (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 0 else 31) else (if b.b1 then 25 else (if b.b0 then 49 else 73))) else (if b.b2 then (if b.b1 then 1 else (if b.b0 then 7 else 13)) else (if b.b1 then (if b.b0 then 1 else 3) else (if b.b0 then 1 else 33)))) else (if b.b3 then (if b.b2 then 30 else (if b.b1 then 49 else (if b.b0 then 55 else 79))) else (if b.b2 then (if b.b1 then 7 else (if b.b0 then 31 else 37)) else (if b.b1 then 1 else (if b.b0 then 31 else 61))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 24 else 48) else (if b.b1 then 24 else (if b.b0 then 49 else 73))) else (if b.b2 then (if b.b1 then 1 else 7) else (if b.b1 then (if b.b0 then 25 else 27) else (if b.b0 then 25 else 51)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 48 else 72) else (if b.b0 then 54 else 78)) else (if b.b1 then (if b.b0 then 48 else 72) else (if b.b0 then 48 else 96))) else (if b.b2 then (if b.b1 then 48 else 31) else (if b.b1 then 25 else (if b.b0 then 49 else 73)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 0 else 6) else (if b.b1 then 0 else 49)) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 7 else 13)) else (if b.b1 then (if b.b0 then 1 else 3) else (if b.b0 then 1 else 9)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 6 else 12) else (if b.b0 then 30 else 36)) else (if b.b1 then 6 else 30)) else (if b.b2 then (if b.b1 then (if b.b0 then 6 else 12) else (if b.b0 then 6 else 18)) else (if b.b1 then 1 else (if b.b0 then 7 else 13))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 2) else 0) else (if b.b1 then (if b.b0 then 24 else 26) else 24)) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 2) else 0) else (if b.b1 then (if b.b0 then 0 else 4) else (if b.b0 then 1 else 3)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 32) else (if b.b0 then 30 else 60)) else (if b.b1 then (if b.b0 then 24 else 50) else (if b.b0 then 48 else 72))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 8) else (if b.b0 then 6 else 12)) else (if b.b1 then (if b.b0 then 0 else 2) else 0)))))))))

private def checkCanon : Bool :=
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

private def orbStab (o : Nat) : List Nat := (if o <= 16 then (if o <= 8 then (if o <= 4 then (if o <= 2 then (if o <= 1 then (if o <= 0 then [0, 1, 6, 7, 24, 25, 30, 31, 48, 49, 54, 55] else [0, 2, 24, 26]) else [0, 2, 6, 8, 12, 14]) else (if o <= 3 then [0, 2, 6, 8, 12, 14, 24, 26, 30, 32, 36, 38, 48, 50, 54, 56, 60, 62, 72, 74, 78, 80, 84, 86] else [0, 1, 2, 3, 4, 5, 24, 25, 26, 27, 28, 29])) else (if o <= 6 then (if o <= 5 then [0, 2, 7, 10, 13, 16, 21, 23] else [0, 7]) else (if o <= 7 then [0, 2] else [0, 2, 24, 26]))) else (if o <= 12 then (if o <= 10 then (if o <= 9 then [0, 24] else [0, 2, 24, 26]) else (if o <= 11 then [0, 1, 6, 7, 16, 17, 22, 23] else [0, 1, 6, 7])) else (if o <= 14 then (if o <= 13 then [0, 25] else [0, 25]) else (if o <= 15 then [0, 6] else [0, 6])))) else (if o <= 24 then (if o <= 20 then (if o <= 18 then (if o <= 17 then [0, 1, 6, 7, 24, 25, 30, 31, 48, 49, 54, 55] else [0, 1, 6, 7, 24, 25, 30, 31, 48, 49, 54, 55]) else (if o <= 19 then [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] else [0, 2, 6, 8, 12, 14, 105, 107, 111, 113, 117, 119])) else (if o <= 22 then (if o <= 21 then [0, 6] else [0, 2]) else (if o <= 23 then [0, 2, 6, 8, 12, 14] else [0, 6, 26, 36, 50, 60, 80, 86]))) else (if o <= 28 then (if o <= 26 then (if o <= 25 then [0, 7, 26, 37, 52, 67, 82, 93, 112, 119] else [0, 7]) else (if o <= 27 then [0, 26] else [0, 1, 6, 7])) else (if o <= 30 then (if o <= 29 then [0, 1, 6, 7] else [0, 2, 24, 26, 60, 62, 84, 86]) else (if o <= 31 then [0, 1, 2, 3, 4, 5, 24, 25, 26, 27, 28, 29] else [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119])))))
private abbrev Split := Mask10 × Mask10 × Nat × Nat × Nat × Nat
private def orbSplits (o : Nat) : List Split := (if o <= 16 then (if o <= 8 then (if o <= 4 then (if o <= 2 then (if o <= 1 then (if o <= 0 then [] else [(⟨T,F,F,F,F,F,F,F,F,F⟩, ⟨F,T,F,F,F,F,F,F,F,F⟩, 0, 0, 0, 2)]) else [(⟨T,T,F,F,F,F,F,F,F,F⟩, ⟨F,F,T,F,F,F,F,F,F,F⟩, 1, 0, 0, 8)]) else (if o <= 3 then [(⟨T,T,T,F,F,F,F,F,F,F⟩, ⟨F,F,F,T,F,F,F,F,F,F⟩, 2, 0, 0, 32), (⟨F,T,T,F,F,F,F,F,F,F⟩, ⟨T,F,F,T,F,F,F,F,F,F⟩, 1, 12, 1, 30)] else [(⟨T,T,F,F,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,F,F,F,F,F⟩, 1, 0, 0, 4)])) else (if o <= 6 then (if o <= 5 then [(⟨F,F,T,F,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,F,F,F,F,F⟩, 0, 8, 0, 4)] else [(⟨T,F,T,F,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,F,F,F,F,F⟩, 1, 6, 0, 4), (⟨T,F,F,F,F,F,F,F,F,F⟩, ⟨F,F,T,F,T,F,F,F,F,F⟩, 0, 0, 5, 0)]) else (if o <= 7 then [(⟨T,T,T,F,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,F,F,F,F,F⟩, 2, 0, 0, 4), (⟨F,T,T,F,F,F,F,F,F,F⟩, ⟨T,F,F,F,T,F,F,F,F,F⟩, 1, 12, 1, 1), (⟨F,F,T,F,F,F,F,F,F,F⟩, ⟨T,T,F,F,T,F,F,F,F,F⟩, 0, 8, 4, 0), (⟨T,T,F,F,F,F,F,F,F,F⟩, ⟨F,F,T,F,T,F,F,F,F,F⟩, 1, 0, 5, 0), (⟨F,T,F,F,F,F,F,F,F,F⟩, ⟨T,F,T,F,T,F,F,F,F,F⟩, 0, 2, 6, 0)] else [(⟨F,F,T,T,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,F,F,F,F,F⟩, 1, 60, 0, 4), (⟨F,F,F,T,F,F,F,F,F,F⟩, ⟨F,F,T,F,T,F,F,F,F,F⟩, 0, 32, 5, 0)]))) else (if o <= 12 then (if o <= 10 then (if o <= 9 then [(⟨T,F,T,T,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,F,F,F,F,F⟩, 2, 48, 0, 4), (⟨F,F,T,T,F,F,F,F,F,F⟩, ⟨T,F,F,F,T,F,F,F,F,F⟩, 1, 60, 1, 1), (⟨T,F,F,T,F,F,F,F,F,F⟩, ⟨F,F,T,F,T,F,F,F,F,F⟩, 1, 30, 5, 0), (⟨F,F,F,T,F,F,F,F,F,F⟩, ⟨T,F,T,F,T,F,F,F,F,F⟩, 0, 32, 6, 0), (⟨T,F,F,F,F,F,F,F,F,F⟩, ⟨F,F,T,T,T,F,F,F,F,F⟩, 0, 0, 8, 0)] else [(⟨T,T,T,T,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,F,F,F,F,F⟩, 3, 0, 0, 4), (⟨F,T,T,T,F,F,F,F,F,F⟩, ⟨T,F,F,F,T,F,F,F,F,F⟩, 2, 72, 1, 1), (⟨F,F,T,T,F,F,F,F,F,F⟩, ⟨T,T,F,F,T,F,F,F,F,F⟩, 1, 60, 4, 0), (⟨T,T,F,T,F,F,F,F,F,F⟩, ⟨F,F,T,F,T,F,F,F,F,F⟩, 2, 24, 5, 0), (⟨F,T,F,T,F,F,F,F,F,F⟩, ⟨T,F,T,F,T,F,F,F,F,F⟩, 1, 36, 6, 0), (⟨F,F,F,T,F,F,F,F,F,F⟩, ⟨T,T,T,F,T,F,F,F,F,F⟩, 0, 32, 7, 0), (⟨T,T,F,F,F,F,F,F,F,F⟩, ⟨F,F,T,T,T,F,F,F,F,F⟩, 1, 0, 8, 0), (⟨F,T,F,F,F,F,F,F,F,F⟩, ⟨T,F,T,T,T,F,F,F,F,F⟩, 0, 2, 9, 0)]) else (if o <= 11 then [(⟨F,T,T,F,T,F,F,F,F,F⟩, ⟨F,F,F,F,F,T,F,F,F,F⟩, 6, 2, 0, 10), (⟨F,F,T,F,T,F,F,F,F,F⟩, ⟨F,T,F,F,F,T,F,F,F,F⟩, 5, 0, 5, 1), (⟨F,T,F,F,T,F,F,F,F,F⟩, ⟨F,F,T,F,F,T,F,F,F,F⟩, 1, 3, 1, 9)] else [(⟨T,T,T,F,T,F,F,F,F,F⟩, ⟨F,F,F,F,F,T,F,F,F,F⟩, 7, 0, 0, 10), (⟨F,T,T,F,T,F,F,F,F,F⟩, ⟨T,F,F,F,F,T,F,F,F,F⟩, 6, 2, 1, 7), (⟨T,F,T,F,T,F,F,F,F,F⟩, ⟨F,T,F,F,F,T,F,F,F,F⟩, 6, 0, 5, 1), (⟨T,T,F,F,T,F,F,F,F,F⟩, ⟨F,F,T,F,F,T,F,F,F,F⟩, 4, 0, 1, 9), (⟨T,T,T,F,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,T,F,F,F,F⟩, 2, 0, 1, 18), (⟨T,F,F,F,F,F,F,F,F,F⟩, ⟨F,T,T,F,T,T,F,F,F,F⟩, 0, 0, 11, 0)])) else (if o <= 14 then (if o <= 13 then [(⟨F,T,F,T,T,F,F,F,F,F⟩, ⟨F,F,F,F,F,T,F,F,F,F⟩, 6, 26, 0, 10), (⟨F,F,F,T,T,F,F,F,F,F⟩, ⟨F,T,F,F,F,T,F,F,F,F⟩, 5, 24, 5, 1), (⟨F,T,F,F,T,F,F,F,F,F⟩, ⟨F,F,F,T,F,T,F,F,F,F⟩, 1, 3, 5, 48), (⟨F,F,F,F,T,F,F,F,F,F⟩, ⟨F,T,F,T,F,T,F,F,F,F⟩, 0, 4, 8, 6), (⟨F,T,F,T,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,T,F,F,F,F⟩, 1, 36, 1, 18)] else [(⟨T,T,F,T,T,F,F,F,F,F⟩, ⟨F,F,F,F,F,T,F,F,F,F⟩, 7, 24, 0, 10), (⟨F,T,F,T,T,F,F,F,F,F⟩, ⟨T,F,F,F,F,T,F,F,F,F⟩, 6, 26, 1, 7), (⟨T,F,F,T,T,F,F,F,F,F⟩, ⟨F,T,F,F,F,T,F,F,F,F⟩, 6, 24, 5, 1), (⟨T,T,F,F,T,F,F,F,F,F⟩, ⟨F,F,F,T,F,T,F,F,F,F⟩, 4, 0, 5, 48), (⟨F,T,F,F,T,F,F,F,F,F⟩, ⟨T,F,F,T,F,T,F,F,F,F⟩, 1, 3, 6, 48), (⟨T,F,F,F,T,F,F,F,F,F⟩, ⟨F,T,F,T,F,T,F,F,F,F⟩, 1, 1, 8, 6), (⟨F,F,F,F,T,F,F,F,F,F⟩, ⟨T,T,F,T,F,T,F,F,F,F⟩, 0, 4, 9, 6), (⟨T,T,F,T,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,T,F,F,F,F⟩, 2, 24, 1, 18), (⟨T,F,F,F,F,F,F,F,F,F⟩, ⟨F,T,F,T,T,T,F,F,F,F⟩, 0, 0, 13, 0)]) else (if o <= 15 then [(⟨F,T,T,T,T,F,F,F,F,F⟩, ⟨F,F,F,F,F,T,F,F,F,F⟩, 9, 2, 0, 10), (⟨F,F,T,T,T,F,F,F,F,F⟩, ⟨F,T,F,F,F,T,F,F,F,F⟩, 8, 0, 5, 1), (⟨F,T,F,T,T,F,F,F,F,F⟩, ⟨F,F,T,F,F,T,F,F,F,F⟩, 6, 26, 1, 9), (⟨F,F,F,T,T,F,F,F,F,F⟩, ⟨F,T,T,F,F,T,F,F,F,F⟩, 5, 24, 6, 8), (⟨F,T,T,T,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,T,F,F,F,F⟩, 2, 72, 1, 18), (⟨F,F,T,T,F,F,F,F,F,F⟩, ⟨F,T,F,F,T,T,F,F,F,F⟩, 1, 60, 6, 4), (⟨F,F,F,T,F,F,F,F,F,F⟩, ⟨F,T,T,F,T,T,F,F,F,F⟩, 0, 32, 11, 0), (⟨F,T,T,F,F,F,F,F,F,F⟩, ⟨F,F,F,T,T,T,F,F,F,F⟩, 1, 12, 8, 31), (⟨F,F,T,F,F,F,F,F,F,F⟩, ⟨F,T,F,T,T,T,F,F,F,F⟩, 0, 8, 13, 0)] else [(⟨T,T,T,T,T,F,F,F,F,F⟩, ⟨F,F,F,F,F,T,F,F,F,F⟩, 10, 0, 0, 10), (⟨F,T,T,T,T,F,F,F,F,F⟩, ⟨T,F,F,F,F,T,F,F,F,F⟩, 9, 2, 1, 7), (⟨T,F,T,T,T,F,F,F,F,F⟩, ⟨F,T,F,F,F,T,F,F,F,F⟩, 9, 0, 5, 1), (⟨F,F,T,T,T,F,F,F,F,F⟩, ⟨T,T,F,F,F,T,F,F,F,F⟩, 8, 0, 6, 1), (⟨T,T,F,T,T,F,F,F,F,F⟩, ⟨F,F,T,F,F,T,F,F,F,F⟩, 7, 24, 1, 9), (⟨F,T,F,T,T,F,F,F,F,F⟩, ⟨T,F,T,F,F,T,F,F,F,F⟩, 6, 26, 4, 6), (⟨T,F,F,T,T,F,F,F,F,F⟩, ⟨F,T,T,F,F,T,F,F,F,F⟩, 6, 24, 6, 8), (⟨F,F,F,T,T,F,F,F,F,F⟩, ⟨T,T,T,F,F,T,F,F,F,F⟩, 5, 24, 7, 6), (⟨T,T,T,T,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,T,F,F,F,F⟩, 3, 0, 1, 18), (⟨F,T,T,T,F,F,F,F,F,F⟩, ⟨T,F,F,F,T,T,F,F,F,F⟩, 2, 72, 2, 1), (⟨T,F,T,T,F,F,F,F,F,F⟩, ⟨F,T,F,F,T,T,F,F,F,F⟩, 2, 48, 6, 4), (⟨F,F,T,T,F,F,F,F,F,F⟩, ⟨T,T,F,F,T,T,F,F,F,F⟩, 1, 60, 7, 1), (⟨T,F,F,T,F,F,F,F,F,F⟩, ⟨F,T,T,F,T,T,F,F,F,F⟩, 1, 30, 11, 0), (⟨F,F,F,T,F,F,F,F,F,F⟩, ⟨T,T,T,F,T,T,F,F,F,F⟩, 0, 32, 12, 0), (⟨T,T,T,F,F,F,F,F,F,F⟩, ⟨F,F,F,T,T,T,F,F,F,F⟩, 2, 0, 8, 31), (⟨F,T,T,F,F,F,F,F,F,F⟩, ⟨T,F,F,T,T,T,F,F,F,F⟩, 1, 12, 9, 31), (⟨T,F,T,F,F,F,F,F,F,F⟩, ⟨F,T,F,T,T,T,F,F,F,F⟩, 1, 6, 13, 0), (⟨F,F,T,F,F,F,F,F,F,F⟩, ⟨T,T,F,T,T,T,F,F,F,F⟩, 0, 8, 14, 0), (⟨T,F,F,F,F,F,F,F,F,F⟩, ⟨F,T,T,T,T,T,F,F,F,F⟩, 0, 0, 15, 0)])))) else (if o <= 24 then (if o <= 20 then (if o <= 18 then (if o <= 17 then [(⟨F,T,T,T,T,T,F,F,F,F⟩, ⟨F,F,F,F,F,F,T,F,F,F⟩, 15, 0, 0, 34), (⟨F,F,T,T,T,T,F,F,F,F⟩, ⟨F,T,F,F,F,F,T,F,F,F⟩, 13, 6, 5, 25), (⟨F,F,F,T,T,T,F,F,F,F⟩, ⟨F,T,T,F,F,F,T,F,F,F⟩, 8, 31, 8, 30), (⟨F,T,T,F,T,T,F,F,F,F⟩, ⟨F,F,F,T,F,F,T,F,F,F⟩, 11, 0, 1, 33), (⟨F,F,T,F,T,T,F,F,F,F⟩, ⟨F,T,F,T,F,F,T,F,F,F⟩, 6, 10, 6, 32), (⟨F,F,F,F,T,T,F,F,F,F⟩, ⟨F,T,T,T,F,F,T,F,F,F⟩, 1, 18, 9, 32), (⟨F,T,T,T,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,T,T,F,F,F⟩, 2, 72, 2, 96)] else [(⟨T,T,T,T,T,T,F,F,F,F⟩, ⟨F,F,F,F,F,F,T,F,F,F⟩, 16, 0, 0, 34), (⟨F,T,T,T,T,T,F,F,F,F⟩, ⟨T,F,F,F,F,F,T,F,F,F⟩, 15, 0, 1, 31), (⟨T,F,T,T,T,T,F,F,F,F⟩, ⟨F,T,F,F,F,F,T,F,F,F⟩, 14, 6, 5, 25), (⟨F,F,T,T,T,T,F,F,F,F⟩, ⟨T,T,F,F,F,F,T,F,F,F⟩, 13, 6, 6, 25), (⟨T,F,F,T,T,T,F,F,F,F⟩, ⟨F,T,T,F,F,F,T,F,F,F⟩, 9, 31, 8, 30), (⟨T,T,T,F,T,T,F,F,F,F⟩, ⟨F,F,F,T,F,F,T,F,F,F⟩, 12, 0, 1, 33), (⟨F,T,T,F,T,T,F,F,F,F⟩, ⟨T,F,F,T,F,F,T,F,F,F⟩, 11, 0, 4, 30), (⟨T,F,T,F,T,T,F,F,F,F⟩, ⟨F,T,F,T,F,F,T,F,F,F⟩, 7, 7, 6, 32), (⟨T,F,F,F,T,T,F,F,F,F⟩, ⟨F,T,T,T,F,F,T,F,F,F⟩, 2, 1, 9, 32), (⟨F,F,F,F,T,T,F,F,F,F⟩, ⟨T,T,T,T,F,F,T,F,F,F⟩, 1, 18, 10, 30), (⟨T,T,T,T,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,T,T,F,F,F⟩, 3, 0, 2, 96), (⟨T,F,F,F,F,F,F,F,F,F⟩, ⟨F,T,T,T,T,T,T,F,F,F⟩, 0, 0, 17, 0)]) else (if o <= 19 then [(⟨T,T,T,F,T,T,F,F,F,F⟩, ⟨F,F,F,F,F,F,F,T,F,F⟩, 12, 0, 0, 16), (⟨F,T,T,F,T,T,F,F,F,F⟩, ⟨T,F,F,F,F,F,F,T,F,F⟩, 11, 0, 5, 3), (⟨T,F,T,F,T,T,F,F,F,F⟩, ⟨F,T,F,F,F,F,F,T,F,F⟩, 7, 7, 1, 13), (⟨F,F,T,F,T,T,F,F,F,F⟩, ⟨T,T,F,F,F,F,F,T,F,F⟩, 6, 10, 6, 3), (⟨T,F,F,F,T,T,F,F,F,F⟩, ⟨F,T,T,F,F,F,F,T,F,F⟩, 2, 1, 4, 12)] else [(⟨F,F,F,T,T,T,F,F,F,F⟩, ⟨F,F,F,F,F,F,F,T,F,F⟩, 8, 31, 0, 16), (⟨F,F,F,F,T,T,F,F,F,F⟩, ⟨F,F,F,T,F,F,F,T,F,F⟩, 1, 18, 5, 72), (⟨F,F,F,T,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,T,F,T,F,F⟩, 0, 32, 4, 18)])) else (if o <= 22 then (if o <= 21 then [(⟨T,F,F,T,T,T,F,F,F,F⟩, ⟨F,F,F,F,F,F,F,T,F,F⟩, 9, 31, 0, 16), (⟨F,F,F,T,T,T,F,F,F,F⟩, ⟨T,F,F,F,F,F,F,T,F,F⟩, 8, 31, 5, 3), (⟨T,F,F,F,T,T,F,F,F,F⟩, ⟨F,F,F,T,F,F,F,T,F,F⟩, 2, 1, 5, 72), (⟨F,F,F,F,T,T,F,F,F,F⟩, ⟨T,F,F,T,F,F,F,T,F,F⟩, 1, 18, 8, 12), (⟨T,F,F,T,F,T,F,F,F,F⟩, ⟨F,F,F,F,T,F,F,T,F,F⟩, 6, 48, 1, 19), (⟨F,F,F,T,F,T,F,F,F,F⟩, ⟨T,F,F,F,T,F,F,T,F,F⟩, 5, 48, 6, 5), (⟨T,F,F,F,F,T,F,F,F,F⟩, ⟨F,F,F,T,T,F,F,T,F,F⟩, 1, 7, 8, 37), (⟨F,F,F,F,F,T,F,F,F,F⟩, ⟨T,F,F,T,T,F,F,T,F,F⟩, 0, 10, 13, 2), (⟨T,F,F,T,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,T,F,T,F,F⟩, 1, 30, 4, 18), (⟨F,F,F,T,F,F,F,F,F,F⟩, ⟨T,F,F,F,T,T,F,T,F,F⟩, 0, 32, 7, 18), (⟨T,F,F,F,F,F,F,F,F,F⟩, ⟨F,F,F,T,T,T,F,T,F,F⟩, 0, 0, 20, 0)] else [(⟨T,T,F,T,T,T,F,F,F,F⟩, ⟨F,F,F,F,F,F,F,T,F,F⟩, 14, 0, 0, 16), (⟨F,T,F,T,T,T,F,F,F,F⟩, ⟨T,F,F,F,F,F,F,T,F,F⟩, 13, 0, 5, 3), (⟨T,F,F,T,T,T,F,F,F,F⟩, ⟨F,T,F,F,F,F,F,T,F,F⟩, 9, 31, 1, 13), (⟨F,F,F,T,T,T,F,F,F,F⟩, ⟨T,T,F,F,F,F,F,T,F,F⟩, 8, 31, 6, 3), (⟨T,T,F,F,T,T,F,F,F,F⟩, ⟨F,F,F,T,F,F,F,T,F,F⟩, 7, 1, 5, 72), (⟨F,T,F,F,T,T,F,F,F,F⟩, ⟨T,F,F,T,F,F,F,T,F,F⟩, 6, 4, 8, 12), (⟨T,F,F,F,T,T,F,F,F,F⟩, ⟨F,T,F,T,F,F,F,T,F,F⟩, 2, 1, 6, 72), (⟨F,F,F,F,T,T,F,F,F,F⟩, ⟨T,T,F,T,F,F,F,T,F,F⟩, 1, 18, 9, 12), (⟨T,T,F,T,T,F,F,F,F,F⟩, ⟨F,F,F,F,F,T,F,T,F,F⟩, 7, 24, 1, 21), (⟨F,T,F,T,T,F,F,F,F,F⟩, ⟨T,F,F,F,F,T,F,T,F,F⟩, 6, 26, 6, 20), (⟨F,F,F,T,T,F,F,F,F,F⟩, ⟨T,T,F,F,F,T,F,T,F,F⟩, 5, 24, 11, 4), (⟨T,T,F,F,T,F,F,F,F,F⟩, ⟨F,F,F,T,F,T,F,T,F,F⟩, 4, 0, 8, 61), (⟨F,T,F,F,T,F,F,F,F,F⟩, ⟨T,F,F,T,F,T,F,T,F,F⟩, 1, 3, 13, 8), (⟨F,F,F,F,T,F,F,F,F,F⟩, ⟨T,T,F,T,F,T,F,T,F,F⟩, 0, 4, 15, 8), (⟨T,T,F,T,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,T,F,T,F,F⟩, 2, 24, 4, 18), (⟨F,T,F,T,F,F,F,F,F,F⟩, ⟨T,F,F,F,T,T,F,T,F,F⟩, 1, 36, 7, 18), (⟨F,F,F,T,F,F,F,F,F,F⟩, ⟨T,T,F,F,T,T,F,T,F,F⟩, 0, 32, 12, 4), (⟨T,T,F,F,F,F,F,F,F,F⟩, ⟨F,F,F,T,T,T,F,T,F,F⟩, 1, 0, 20, 0), (⟨F,T,F,F,F,F,F,F,F,F⟩, ⟨T,F,F,T,T,T,F,T,F,F⟩, 0, 2, 21, 0)]) else (if o <= 23 then [(⟨T,T,T,T,T,T,F,F,F,F⟩, ⟨F,F,F,F,F,F,F,T,F,F⟩, 16, 0, 0, 16), (⟨F,T,T,T,T,T,F,F,F,F⟩, ⟨T,F,F,F,F,F,F,T,F,F⟩, 15, 0, 5, 3), (⟨T,F,T,T,T,T,F,F,F,F⟩, ⟨F,T,F,F,F,F,F,T,F,F⟩, 14, 6, 1, 13), (⟨F,F,T,T,T,T,F,F,F,F⟩, ⟨T,T,F,F,F,F,F,T,F,F⟩, 13, 6, 6, 3), (⟨T,F,F,T,T,T,F,F,F,F⟩, ⟨F,T,T,F,F,F,F,T,F,F⟩, 9, 31, 4, 12), (⟨F,F,F,T,T,T,F,F,F,F⟩, ⟨T,T,T,F,F,F,F,T,F,F⟩, 8, 31, 7, 12), (⟨T,T,T,F,T,T,F,F,F,F⟩, ⟨F,F,F,T,F,F,F,T,F,F⟩, 12, 0, 5, 72), (⟨F,T,T,F,T,T,F,F,F,F⟩, ⟨T,F,F,T,F,F,F,T,F,F⟩, 11, 0, 8, 12), (⟨T,F,T,F,T,T,F,F,F,F⟩, ⟨F,T,F,T,F,F,F,T,F,F⟩, 7, 7, 6, 72), (⟨F,F,T,F,T,T,F,F,F,F⟩, ⟨T,T,F,T,F,F,F,T,F,F⟩, 6, 10, 9, 12), (⟨T,F,F,F,T,T,F,F,F,F⟩, ⟨F,T,T,T,F,F,F,T,F,F⟩, 2, 1, 7, 72), (⟨F,F,F,F,T,T,F,F,F,F⟩, ⟨T,T,T,T,F,F,F,T,F,F⟩, 1, 18, 10, 12), (⟨T,T,T,T,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,T,F,T,F,F⟩, 3, 0, 4, 18), (⟨F,T,T,T,F,F,F,F,F,F⟩, ⟨T,F,F,F,T,T,F,T,F,F⟩, 2, 72, 7, 18), (⟨F,F,T,T,F,F,F,F,F,F⟩, ⟨T,T,F,F,T,T,F,T,F,F⟩, 1, 60, 12, 4), (⟨F,F,F,T,F,F,F,F,F,F⟩, ⟨T,T,T,F,T,T,F,T,F,F⟩, 0, 32, 19, 0), (⟨T,T,T,F,F,F,F,F,F,F⟩, ⟨F,F,F,T,T,T,F,T,F,F⟩, 2, 0, 20, 0), (⟨F,T,T,F,F,F,F,F,F,F⟩, ⟨T,F,F,T,T,T,F,T,F,F⟩, 1, 12, 21, 0), (⟨F,F,T,F,F,F,F,F,F,F⟩, ⟨T,T,F,T,T,T,F,T,F,F⟩, 0, 8, 22, 0)] else [(⟨T,T,T,T,F,F,T,F,F,F⟩, ⟨F,F,F,F,F,F,F,T,F,F⟩, 10, 30, 0, 16), (⟨F,T,T,T,F,F,T,F,F,F⟩, ⟨T,F,F,F,F,F,F,T,F,F⟩, 9, 32, 5, 3), (⟨T,F,T,T,F,F,T,F,F,F⟩, ⟨F,T,F,F,F,F,F,T,F,F⟩, 7, 54, 1, 13), (⟨F,F,T,T,F,F,T,F,F,F⟩, ⟨T,T,F,F,F,F,F,T,F,F⟩, 6, 56, 6, 3), (⟨T,F,F,T,F,F,T,F,F,F⟩, ⟨F,T,T,F,F,F,F,T,F,F⟩, 4, 30, 4, 12), (⟨F,T,T,F,F,F,T,F,F,F⟩, ⟨T,F,F,T,F,F,F,T,F,F⟩, 8, 30, 8, 12), (⟨T,T,T,T,F,F,F,F,F,F⟩, ⟨F,F,F,F,F,F,T,T,F,F⟩, 3, 0, 5, 96), (⟨F,T,T,T,F,F,F,F,F,F⟩, ⟨T,F,F,F,F,F,T,T,F,F⟩, 2, 72, 8, 18), (⟨F,F,T,T,F,F,F,F,F,F⟩, ⟨T,T,F,F,F,F,T,T,F,F⟩, 1, 60, 13, 4), (⟨T,F,F,T,F,F,F,F,F,F⟩, ⟨F,T,T,F,F,F,T,T,F,F⟩, 1, 30, 20, 1), (⟨F,F,F,T,F,F,F,F,F,F⟩, ⟨T,T,T,F,F,F,T,T,F,F⟩, 0, 32, 21, 1)]))) else (if o <= 28 then (if o <= 26 then (if o <= 25 then [(⟨F,F,T,T,T,F,T,F,F,F⟩, ⟨F,F,F,F,F,F,F,T,F,F⟩, 13, 30, 0, 16), (⟨F,F,F,T,T,F,T,F,F,F⟩, ⟨F,F,T,F,F,F,F,T,F,F⟩, 6, 34, 1, 15), (⟨F,F,T,F,T,F,T,F,F,F⟩, ⟨F,F,F,T,F,F,F,T,F,F⟩, 8, 7, 5, 72)] else [(⟨T,F,T,T,T,F,T,F,F,F⟩, ⟨F,F,F,F,F,F,F,T,F,F⟩, 14, 30, 0, 16), (⟨F,F,T,T,T,F,T,F,F,F⟩, ⟨T,F,F,F,F,F,F,T,F,F⟩, 13, 30, 5, 3), (⟨T,F,F,T,T,F,T,F,F,F⟩, ⟨F,F,T,F,F,F,F,T,F,F⟩, 7, 31, 1, 15), (⟨F,F,F,T,T,F,T,F,F,F⟩, ⟨T,F,T,F,F,F,F,T,F,F⟩, 6, 34, 6, 14), (⟨T,F,T,F,T,F,T,F,F,F⟩, ⟨F,F,F,T,F,F,F,T,F,F⟩, 9, 7, 5, 72), (⟨F,F,T,F,T,F,T,F,F,F⟩, ⟨T,F,F,T,F,F,F,T,F,F⟩, 8, 7, 8, 12), (⟨T,F,F,F,T,F,T,F,F,F⟩, ⟨F,F,T,T,F,F,F,T,F,F⟩, 2, 25, 6, 74), (⟨F,F,F,F,T,F,T,F,F,F⟩, ⟨T,F,T,T,F,F,F,T,F,F⟩, 1, 42, 9, 14), (⟨T,F,F,T,F,F,T,F,F,F⟩, ⟨F,F,T,F,T,F,F,T,F,F⟩, 4, 30, 6, 16), (⟨F,F,F,T,F,F,T,F,F,F⟩, ⟨T,F,T,F,T,F,F,T,F,F⟩, 1, 33, 11, 2), (⟨T,F,T,F,F,F,T,F,F,F⟩, ⟨F,F,F,T,T,F,F,T,F,F⟩, 6, 49, 8, 37), (⟨F,F,T,F,F,F,T,F,F,F⟩, ⟨T,F,F,T,T,F,F,T,F,F⟩, 5, 49, 13, 2), (⟨T,F,F,F,F,F,T,F,F,F⟩, ⟨F,F,T,T,T,F,F,T,F,F⟩, 1, 31, 13, 12), (⟨F,F,F,F,F,F,T,F,F,F⟩, ⟨T,F,T,T,T,F,F,T,F,F⟩, 0, 34, 15, 2), (⟨T,F,T,F,T,F,F,F,F,F⟩, ⟨F,F,F,T,F,F,T,T,F,F⟩, 6, 0, 8, 93), (⟨F,F,T,F,T,F,F,F,F,F⟩, ⟨T,F,F,T,F,F,T,T,F,F⟩, 5, 0, 20, 27), (⟨T,F,F,F,T,F,F,F,F,F⟩, ⟨F,F,T,T,F,F,T,T,F,F⟩, 1, 1, 13, 64), (⟨F,F,F,F,T,F,F,F,F,F⟩, ⟨T,F,T,T,F,F,T,T,F,F⟩, 0, 4, 21, 51), (⟨T,F,F,F,F,F,F,F,F,F⟩, ⟨F,F,T,T,T,F,T,T,F,F⟩, 0, 0, 25, 0)]) else (if o <= 27 then [(⟨T,T,T,T,T,F,T,F,F,F⟩, ⟨F,F,F,F,F,F,F,T,F,F⟩, 16, 24, 0, 16), (⟨F,T,T,T,T,F,T,F,F,F⟩, ⟨T,F,F,F,F,F,F,T,F,F⟩, 15, 24, 5, 3), (⟨T,F,T,T,T,F,T,F,F,F⟩, ⟨F,T,F,F,F,F,F,T,F,F⟩, 14, 30, 1, 13), (⟨F,F,T,T,T,F,T,F,F,F⟩, ⟨T,T,F,F,F,F,F,T,F,F⟩, 13, 30, 6, 3), (⟨T,T,F,T,T,F,T,F,F,F⟩, ⟨F,F,T,F,F,F,F,T,F,F⟩, 12, 24, 1, 15), (⟨F,T,F,T,T,F,T,F,F,F⟩, ⟨T,F,T,F,F,F,F,T,F,F⟩, 11, 24, 6, 14), (⟨T,F,F,T,T,F,T,F,F,F⟩, ⟨F,T,T,F,F,F,F,T,F,F⟩, 7, 31, 4, 12), (⟨F,F,F,T,T,F,T,F,F,F⟩, ⟨T,T,T,F,F,F,F,T,F,F⟩, 6, 34, 7, 12), (⟨T,T,T,F,T,F,T,F,F,F⟩, ⟨F,F,F,T,F,F,F,T,F,F⟩, 14, 1, 5, 72), (⟨F,T,T,F,T,F,T,F,F,F⟩, ⟨T,F,F,T,F,F,F,T,F,F⟩, 13, 1, 8, 12), (⟨T,F,T,F,T,F,T,F,F,F⟩, ⟨F,T,F,T,F,F,F,T,F,F⟩, 9, 7, 6, 72), (⟨F,F,T,F,T,F,T,F,F,F⟩, ⟨T,T,F,T,F,F,F,T,F,F⟩, 8, 7, 9, 12), (⟨T,T,F,F,T,F,T,F,F,F⟩, ⟨F,F,T,T,F,F,F,T,F,F⟩, 7, 25, 6, 74), (⟨F,T,F,F,T,F,T,F,F,F⟩, ⟨T,F,T,T,F,F,F,T,F,F⟩, 6, 28, 9, 14), (⟨T,F,F,F,T,F,T,F,F,F⟩, ⟨F,T,T,T,F,F,F,T,F,F⟩, 2, 25, 7, 72), (⟨F,F,F,F,T,F,T,F,F,F⟩, ⟨T,T,T,T,F,F,F,T,F,F⟩, 1, 42, 10, 12), (⟨T,T,T,T,T,F,F,F,F,F⟩, ⟨F,F,F,F,F,F,T,T,F,F⟩, 10, 0, 5, 96), (⟨F,T,T,T,T,F,F,F,F,F⟩, ⟨T,F,F,F,F,F,T,T,F,F⟩, 9, 2, 8, 18), (⟨F,F,T,T,T,F,F,F,F,F⟩, ⟨T,T,F,F,F,F,T,T,F,F⟩, 8, 0, 13, 4), (⟨T,T,F,T,T,F,F,F,F,F⟩, ⟨F,F,T,F,F,F,T,T,F,F⟩, 7, 24, 8, 67), (⟨F,T,F,T,T,F,F,F,F,F⟩, ⟨T,F,T,F,F,F,T,T,F,F⟩, 6, 26, 13, 10), (⟨T,F,F,T,T,F,F,F,F,F⟩, ⟨F,T,T,F,F,F,T,T,F,F⟩, 6, 24, 20, 1), (⟨F,F,F,T,T,F,F,F,F,F⟩, ⟨T,T,T,F,F,F,T,T,F,F⟩, 5, 24, 21, 1), (⟨T,T,F,F,T,F,F,F,F,F⟩, ⟨F,F,T,T,F,F,T,T,F,F⟩, 4, 0, 13, 64), (⟨F,T,F,F,T,F,F,F,F,F⟩, ⟨T,F,T,T,F,F,T,T,F,F⟩, 1, 3, 21, 51), (⟨F,F,F,F,T,F,F,F,F,F⟩, ⟨T,T,T,T,F,F,T,T,F,F⟩, 0, 4, 24, 0), (⟨T,T,T,T,F,F,F,F,F,F⟩, ⟨F,F,F,F,T,F,T,T,F,F⟩, 3, 0, 6, 96), (⟨F,T,T,T,F,F,F,F,F,F⟩, ⟨T,F,F,F,T,F,T,T,F,F⟩, 2, 72, 9, 18), (⟨F,F,T,T,F,F,F,F,F,F⟩, ⟨T,T,F,F,T,F,T,T,F,F⟩, 1, 60, 14, 4), (⟨T,T,F,T,F,F,F,F,F,F⟩, ⟨F,F,T,F,T,F,T,T,F,F⟩, 2, 24, 13, 20), (⟨F,T,F,T,F,F,F,F,F,F⟩, ⟨T,F,T,F,T,F,T,T,F,F⟩, 1, 36, 15, 10), (⟨T,F,F,T,F,F,F,F,F,F⟩, ⟨F,T,T,F,T,F,T,T,F,F⟩, 1, 30, 21, 4), (⟨F,F,F,T,F,F,F,F,F,F⟩, ⟨T,T,T,F,T,F,T,T,F,F⟩, 0, 32, 22, 1), (⟨T,T,F,F,F,F,F,F,F,F⟩, ⟨F,F,T,T,T,F,T,T,F,F⟩, 1, 0, 25, 0), (⟨F,T,F,F,F,F,F,F,F,F⟩, ⟨T,F,T,T,T,F,T,T,F,F⟩, 0, 2, 26, 0)] else [(⟨F,T,T,T,T,T,T,F,F,F⟩, ⟨F,F,F,F,F,F,F,T,F,F⟩, 17, 0, 0, 16), (⟨F,F,T,T,T,T,T,F,F,F⟩, ⟨F,T,F,F,F,F,F,T,F,F⟩, 15, 49, 1, 13), (⟨F,F,F,T,T,T,T,F,F,F⟩, ⟨F,T,T,F,F,F,F,T,F,F⟩, 9, 34, 4, 12), (⟨F,T,T,F,T,T,T,F,F,F⟩, ⟨F,F,F,T,F,F,F,T,F,F⟩, 15, 1, 5, 72), (⟨F,F,T,F,T,T,T,F,F,F⟩, ⟨F,T,F,T,F,F,F,T,F,F⟩, 9, 10, 6, 72), (⟨F,F,F,F,T,T,T,F,F,F⟩, ⟨F,T,T,T,F,F,F,T,F,F⟩, 2, 96, 7, 72), (⟨F,F,T,T,F,T,T,F,F,F⟩, ⟨F,T,F,F,T,F,F,T,F,F⟩, 11, 48, 2, 3), (⟨F,T,F,T,F,T,T,F,F,F⟩, ⟨F,F,T,F,T,F,F,T,F,F⟩, 13, 31, 6, 16), (⟨F,F,F,T,F,T,T,F,F,F⟩, ⟨F,T,T,F,T,F,F,T,F,F⟩, 6, 58, 7, 13), (⟨F,T,T,F,F,T,T,F,F,F⟩, ⟨F,F,F,T,T,F,F,T,F,F⟩, 13, 7, 8, 37), (⟨F,F,T,F,F,T,T,F,F,F⟩, ⟨F,T,F,T,T,F,F,T,F,F⟩, 6, 52, 9, 37), (⟨F,T,F,F,F,T,T,F,F,F⟩, ⟨F,F,T,T,T,F,F,T,F,F⟩, 8, 1, 13, 12), (⟨F,F,F,F,F,T,T,F,F,F⟩, ⟨F,T,T,T,T,F,F,T,F,F⟩, 1, 66, 14, 12), (⟨F,F,F,T,F,F,T,F,F,F⟩, ⟨F,T,T,F,T,T,F,T,F,F⟩, 1, 33, 12, 16), (⟨F,T,T,F,F,F,T,F,F,F⟩, ⟨F,F,F,T,T,T,F,T,F,F⟩, 8, 30, 20, 0), (⟨F,F,T,F,F,F,T,F,F,F⟩, ⟨F,T,F,T,T,T,F,T,F,F⟩, 5, 49, 21, 2), (⟨F,F,F,F,F,F,T,F,F,F⟩, ⟨F,T,T,T,T,T,F,T,F,F⟩, 0, 34, 22, 12), (⟨F,T,T,F,T,T,F,F,F,F⟩, ⟨F,F,F,T,F,F,T,T,F,F⟩, 11, 0, 8, 93), (⟨F,F,T,F,T,T,F,F,F,F⟩, ⟨F,T,F,T,F,F,T,T,F,F⟩, 6, 10, 13, 40), (⟨F,F,F,F,T,T,F,F,F,F⟩, ⟨F,T,T,T,F,F,T,T,F,F⟩, 1, 18, 21, 81), (⟨F,F,T,F,F,T,F,F,F,F⟩, ⟨F,T,F,T,T,F,T,T,F,F⟩, 1, 9, 15, 40), (⟨F,T,F,F,F,T,F,F,F,F⟩, ⟨F,F,T,T,T,F,T,T,F,F⟩, 5, 1, 25, 0), (⟨F,F,F,F,F,T,F,F,F,F⟩, ⟨F,T,T,T,T,F,T,T,F,F⟩, 0, 10, 26, 26)])) else (if o <= 30 then (if o <= 29 then [(⟨T,T,T,T,T,T,T,F,F,F⟩, ⟨F,F,F,F,F,F,F,T,F,F⟩, 18, 0, 0, 16), (⟨F,T,T,T,T,T,T,F,F,F⟩, ⟨T,F,F,F,F,F,F,T,F,F⟩, 17, 0, 5, 3), (⟨T,F,T,T,T,T,T,F,F,F⟩, ⟨F,T,F,F,F,F,F,T,F,F⟩, 16, 49, 1, 13), (⟨F,F,T,T,T,T,T,F,F,F⟩, ⟨T,T,F,F,F,F,F,T,F,F⟩, 15, 49, 6, 3), (⟨T,F,F,T,T,T,T,F,F,F⟩, ⟨F,T,T,F,F,F,F,T,F,F⟩, 10, 31, 4, 12), (⟨F,F,F,T,T,T,T,F,F,F⟩, ⟨T,T,T,F,F,F,F,T,F,F⟩, 9, 34, 7, 12), (⟨T,T,T,F,T,T,T,F,F,F⟩, ⟨F,F,F,T,F,F,F,T,F,F⟩, 16, 1, 5, 72), (⟨F,T,T,F,T,T,T,F,F,F⟩, ⟨T,F,F,T,F,F,F,T,F,F⟩, 15, 1, 8, 12), (⟨T,F,T,F,T,T,T,F,F,F⟩, ⟨F,T,F,T,F,F,F,T,F,F⟩, 10, 7, 6, 72), (⟨F,F,T,F,T,T,T,F,F,F⟩, ⟨T,T,F,T,F,F,F,T,F,F⟩, 9, 10, 9, 12), (⟨T,F,F,F,T,T,T,F,F,F⟩, ⟨F,T,T,T,F,F,F,T,F,F⟩, 3, 1, 7, 72), (⟨F,F,F,F,T,T,T,F,F,F⟩, ⟨T,T,T,T,F,F,F,T,F,F⟩, 2, 96, 10, 12), (⟨T,F,T,T,F,T,T,F,F,F⟩, ⟨F,T,F,F,T,F,F,T,F,F⟩, 12, 48, 2, 3), (⟨F,F,T,T,F,T,T,F,F,F⟩, ⟨T,T,F,F,T,F,F,T,F,F⟩, 11, 48, 7, 3), (⟨T,T,F,T,F,T,T,F,F,F⟩, ⟨F,F,T,F,T,F,F,T,F,F⟩, 14, 31, 6, 16), (⟨F,T,F,T,F,T,T,F,F,F⟩, ⟨T,F,T,F,T,F,F,T,F,F⟩, 13, 31, 11, 2), (⟨T,F,F,T,F,T,T,F,F,F⟩, ⟨F,T,T,F,T,F,F,T,F,F⟩, 7, 55, 7, 13), (⟨F,F,F,T,F,T,T,F,F,F⟩, ⟨T,T,T,F,T,F,F,T,F,F⟩, 6, 58, 12, 2), (⟨T,T,T,F,F,T,T,F,F,F⟩, ⟨F,F,F,T,T,F,F,T,F,F⟩, 14, 7, 8, 37), (⟨F,T,T,F,F,T,T,F,F,F⟩, ⟨T,F,F,T,T,F,F,T,F,F⟩, 13, 7, 13, 2), (⟨T,F,T,F,F,T,T,F,F,F⟩, ⟨F,T,F,T,T,F,F,T,F,F⟩, 7, 49, 9, 37), (⟨F,F,T,F,F,T,T,F,F,F⟩, ⟨T,T,F,T,T,F,F,T,F,F⟩, 6, 52, 14, 2), (⟨T,T,F,F,F,T,T,F,F,F⟩, ⟨F,F,T,T,T,F,F,T,F,F⟩, 9, 1, 13, 12), (⟨F,T,F,F,F,T,T,F,F,F⟩, ⟨T,F,T,T,T,F,F,T,F,F⟩, 8, 1, 15, 2), (⟨T,F,F,F,F,T,T,F,F,F⟩, ⟨F,T,T,T,T,F,F,T,F,F⟩, 2, 49, 14, 12), (⟨F,F,F,F,F,T,T,F,F,F⟩, ⟨T,T,T,T,T,F,F,T,F,F⟩, 1, 66, 16, 2), (⟨T,F,F,T,F,F,T,F,F,F⟩, ⟨F,T,T,F,T,T,F,T,F,F⟩, 4, 30, 12, 16), (⟨F,F,F,T,F,F,T,F,F,F⟩, ⟨T,T,T,F,T,T,F,T,F,F⟩, 1, 33, 19, 0), (⟨T,T,T,F,F,F,T,F,F,F⟩, ⟨F,F,F,T,T,T,F,T,F,F⟩, 9, 30, 20, 0), (⟨F,T,T,F,F,F,T,F,F,F⟩, ⟨T,F,F,T,T,T,F,T,F,F⟩, 8, 30, 21, 0), (⟨T,F,T,F,F,F,T,F,F,F⟩, ⟨F,T,F,T,T,T,F,T,F,F⟩, 6, 49, 21, 2), (⟨F,F,T,F,F,F,T,F,F,F⟩, ⟨T,T,F,T,T,T,F,T,F,F⟩, 5, 49, 22, 0), (⟨T,F,F,F,F,F,T,F,F,F⟩, ⟨F,T,T,T,T,T,F,T,F,F⟩, 1, 31, 22, 12), (⟨F,F,F,F,F,F,T,F,F,F⟩, ⟨T,T,T,T,T,T,F,T,F,F⟩, 0, 34, 23, 0), (⟨T,T,T,F,T,T,F,F,F,F⟩, ⟨F,F,F,T,F,F,T,T,F,F⟩, 12, 0, 8, 93), (⟨F,T,T,F,T,T,F,F,F,F⟩, ⟨T,F,F,T,F,F,T,T,F,F⟩, 11, 0, 20, 27), (⟨T,F,T,F,T,T,F,F,F,F⟩, ⟨F,T,F,T,F,F,T,T,F,F⟩, 7, 7, 13, 40), (⟨F,F,T,F,T,T,F,F,F,F⟩, ⟨T,T,F,T,F,F,T,T,F,F⟩, 6, 10, 21, 27), (⟨T,F,F,F,T,T,F,F,F,F⟩, ⟨F,T,T,T,F,F,T,T,F,F⟩, 2, 1, 21, 81), (⟨F,F,F,F,T,T,F,F,F,F⟩, ⟨T,T,T,T,F,F,T,T,F,F⟩, 1, 18, 24, 0), (⟨T,F,T,F,F,T,F,F,F,F⟩, ⟨F,T,F,T,T,F,T,T,F,F⟩, 4, 6, 15, 40), (⟨F,F,T,F,F,T,F,F,F,F⟩, ⟨T,T,F,T,T,F,T,T,F,F⟩, 1, 9, 22, 27), (⟨T,T,F,F,F,T,F,F,F,F⟩, ⟨F,F,T,T,T,F,T,T,F,F⟩, 6, 1, 25, 0), (⟨F,T,F,F,F,T,F,F,F,F⟩, ⟨T,F,T,T,T,F,T,T,F,F⟩, 5, 1, 26, 0), (⟨T,F,F,F,F,T,F,F,F,F⟩, ⟨F,T,T,T,T,F,T,T,F,F⟩, 1, 7, 26, 26), (⟨F,F,F,F,F,T,F,F,F,F⟩, ⟨T,T,T,T,T,F,T,T,F,F⟩, 0, 10, 27, 0), (⟨T,F,F,F,F,F,F,F,F,F⟩, ⟨F,T,T,T,T,T,T,T,F,F⟩, 0, 0, 28, 0)] else [(⟨T,T,T,T,F,T,T,T,F,F⟩, ⟨F,F,F,F,F,F,F,F,T,F⟩, 27, 6, 0, 40), (⟨F,T,T,T,F,T,T,T,F,F⟩, ⟨T,F,F,F,F,F,F,F,T,F⟩, 26, 50, 5, 27), (⟨T,F,T,T,F,T,T,T,F,F⟩, ⟨F,T,F,F,F,F,F,F,T,F⟩, 22, 51, 1, 37), (⟨F,F,T,T,F,T,T,T,F,F⟩, ⟨T,T,F,F,F,F,F,F,T,F⟩, 15, 64, 6, 27), (⟨F,T,F,T,F,T,T,T,F,F⟩, ⟨T,F,T,F,F,F,F,F,T,F⟩, 25, 1, 8, 36), (⟨T,F,F,T,F,T,T,T,F,F⟩, ⟨F,T,T,F,F,F,F,F,T,F⟩, 21, 53, 6, 73), (⟨F,F,F,T,F,T,T,T,F,F⟩, ⟨T,T,T,F,F,F,F,F,T,F⟩, 13, 70, 9, 36), (⟨T,F,T,F,F,T,T,T,F,F⟩, ⟨F,T,F,T,F,F,F,F,T,F⟩, 14, 10, 4, 36), (⟨F,F,T,F,F,T,T,T,F,F⟩, ⟨T,T,F,T,F,F,F,F,T,F⟩, 9, 67, 7, 36), (⟨F,F,F,F,F,T,T,T,F,F⟩, ⟨T,T,T,T,F,F,F,F,T,F⟩, 6, 98, 10, 36), (⟨T,T,T,T,F,F,T,T,F,F⟩, ⟨F,F,F,F,F,T,F,F,T,F⟩, 24, 0, 5, 97), (⟨F,T,T,T,F,F,T,T,F,F⟩, ⟨T,F,F,F,F,T,F,F,T,F⟩, 21, 81, 8, 42), (⟨F,F,T,T,F,F,T,T,F,F⟩, ⟨T,T,F,F,F,T,F,F,T,F⟩, 13, 64, 13, 5), (⟨F,T,F,T,F,F,T,T,F,F⟩, ⟨T,F,T,F,F,T,F,F,T,F⟩, 13, 40, 20, 3), (⟨T,T,T,T,F,T,F,T,F,F⟩, ⟨F,F,F,F,F,F,T,F,T,F⟩, 16, 8, 1, 45), (⟨F,T,T,T,F,T,F,T,F,F⟩, ⟨T,F,F,F,F,F,T,F,T,F⟩, 14, 14, 6, 44), (⟨F,F,T,T,F,T,F,T,F,F⟩, ⟨T,T,F,F,F,F,T,F,T,F⟩, 9, 61, 11, 28), (⟨T,T,F,T,F,T,F,T,F,F⟩, ⟨F,F,T,F,F,F,T,F,T,F⟩, 15, 8, 8, 63), (⟨F,T,F,T,F,T,F,T,F,F⟩, ⟨T,F,T,F,F,F,T,F,T,F⟩, 13, 14, 13, 32), (⟨T,T,T,F,F,T,F,T,F,F⟩, ⟨F,F,F,T,F,F,T,F,T,F⟩, 12, 8, 2, 33), (⟨F,T,T,F,F,T,F,T,F,F⟩, ⟨T,F,F,T,F,F,T,F,T,F⟩, 7, 15, 7, 33), (⟨T,T,T,T,F,F,F,F,F,F⟩, ⟨F,F,F,F,F,T,T,T,T,F⟩, 3, 0, 11, 96), (⟨F,T,T,T,F,F,F,F,F,F⟩, ⟨T,F,F,F,F,T,T,T,T,F⟩, 2, 72, 15, 96), (⟨F,F,T,T,F,F,F,F,F,F⟩, ⟨T,T,F,F,F,T,T,T,T,F⟩, 1, 60, 17, 4), (⟨F,T,F,T,F,F,F,F,F,F⟩, ⟨T,F,T,F,F,T,T,T,T,F⟩, 1, 36, 26, 98), (⟨F,F,F,T,F,F,F,F,F,F⟩, ⟨T,T,T,F,F,T,T,T,T,F⟩, 0, 32, 28, 4)]) else (if o <= 31 then [(⟨T,T,T,T,T,T,T,T,F,F⟩, ⟨F,F,F,F,F,F,F,F,T,F⟩, 29, 0, 0, 40), (⟨F,T,T,T,T,T,T,T,F,F⟩, ⟨T,F,F,F,F,F,F,F,T,F⟩, 28, 0, 5, 27), (⟨T,F,T,T,T,T,T,T,F,F⟩, ⟨F,T,F,F,F,F,F,F,T,F⟩, 27, 7, 1, 37), (⟨F,F,T,T,T,T,T,T,F,F⟩, ⟨T,T,F,F,F,F,F,F,T,F⟩, 26, 52, 6, 27), (⟨T,T,F,T,T,T,T,T,F,F⟩, ⟨F,F,T,F,F,F,F,F,T,F⟩, 27, 1, 5, 73), (⟨F,T,F,T,T,T,T,T,F,F⟩, ⟨T,F,T,F,F,F,F,F,T,F⟩, 26, 28, 8, 36), (⟨T,F,F,T,T,T,T,T,F,F⟩, ⟨F,T,T,F,F,F,F,F,T,F⟩, 24, 1, 6, 73), (⟨F,F,F,T,T,T,T,T,F,F⟩, ⟨T,T,T,F,F,F,F,F,T,F⟩, 21, 105, 9, 36), (⟨T,T,T,F,T,T,T,T,F,F⟩, ⟨F,F,F,T,F,F,F,F,T,F⟩, 23, 1, 1, 39), (⟨F,T,T,F,T,T,T,T,F,F⟩, ⟨T,F,F,T,F,F,F,F,T,F⟩, 22, 18, 6, 38), (⟨T,F,T,F,T,T,T,T,F,F⟩, ⟨F,T,F,T,F,F,F,F,T,F⟩, 16, 10, 4, 36), (⟨F,F,T,F,T,T,T,T,F,F⟩, ⟨T,T,F,T,F,F,F,F,T,F⟩, 14, 20, 7, 36), (⟨T,T,F,F,T,T,T,T,F,F⟩, ⟨F,F,T,T,F,F,F,F,T,F⟩, 16, 4, 6, 80), (⟨F,T,F,F,T,T,T,T,F,F⟩, ⟨T,F,T,T,F,F,F,F,T,F⟩, 14, 18, 9, 38), (⟨T,F,F,F,T,T,T,T,F,F⟩, ⟨F,T,T,T,F,F,F,F,T,F⟩, 10, 18, 7, 78), (⟨T,F,T,T,F,T,T,T,F,F⟩, ⟨F,T,F,F,T,F,F,F,T,F⟩, 22, 51, 2, 27), (⟨F,F,T,T,F,T,T,T,F,F⟩, ⟨T,T,F,F,T,F,F,F,T,F⟩, 15, 64, 7, 27), (⟨F,T,F,T,F,T,T,T,F,F⟩, ⟨T,F,T,F,T,F,F,F,T,F⟩, 25, 1, 13, 3), (⟨F,F,F,T,F,T,T,T,F,F⟩, ⟨T,T,T,F,T,F,F,F,T,F⟩, 13, 70, 14, 3), (⟨F,T,T,F,F,T,T,T,F,F⟩, ⟨T,F,F,T,T,F,F,F,T,F⟩, 21, 10, 11, 26), (⟨F,F,T,F,F,T,T,T,F,F⟩, ⟨T,T,F,T,T,F,F,F,T,F⟩, 9, 67, 12, 26), (⟨T,T,F,F,F,T,T,T,F,F⟩, ⟨F,F,T,T,T,F,F,F,T,F⟩, 15, 4, 13, 36), (⟨T,T,F,T,T,F,T,T,F,F⟩, ⟨F,F,T,F,F,T,F,F,T,F⟩, 22, 27, 8, 91), (⟨F,T,F,T,T,F,T,T,F,F⟩, ⟨T,F,T,F,F,T,F,F,T,F⟩, 15, 40, 20, 3), (⟨T,F,F,T,T,F,T,T,F,F⟩, ⟨F,T,T,F,F,T,F,F,T,F⟩, 21, 29, 13, 16), (⟨T,T,T,F,T,T,F,T,F,F⟩, ⟨F,F,F,T,F,F,T,F,T,F⟩, 19, 0, 2, 33), (⟨F,T,T,F,T,T,F,T,F,F⟩, ⟨T,F,F,T,F,F,T,F,T,F⟩, 12, 16, 7, 33), (⟨T,T,T,T,T,T,T,F,F,F⟩, ⟨F,F,F,F,F,F,F,T,T,F⟩, 18, 0, 1, 90), (⟨F,T,T,T,T,T,T,F,F,F⟩, ⟨T,F,F,F,F,F,F,T,T,F⟩, 17, 0, 8, 3), (⟨T,F,T,T,T,T,T,F,F,F⟩, ⟨F,T,F,F,F,F,F,T,T,F⟩, 16, 49, 2, 73), (⟨F,F,T,T,T,T,T,F,F,F⟩, ⟨T,T,F,F,F,F,F,T,T,F⟩, 15, 49, 9, 3), (⟨T,T,F,F,T,T,T,F,F,F⟩, ⟨F,F,T,T,F,F,F,T,T,F⟩, 10, 1, 11, 72), (⟨T,F,F,F,T,T,T,F,F,F⟩, ⟨F,T,T,T,F,F,F,T,T,F⟩, 3, 1, 12, 72), (⟨T,T,F,F,T,F,F,F,F,F⟩, ⟨F,F,T,T,F,T,T,T,T,F⟩, 4, 0, 17, 64), (⟨F,T,F,F,T,F,F,F,F,F⟩, ⟨T,F,T,T,F,T,T,T,T,F⟩, 1, 3, 28, 64), (⟨F,F,F,F,T,F,F,F,F,F⟩, ⟨T,T,T,T,F,T,T,T,T,F⟩, 0, 4, 30, 0)] else [(⟨T,T,T,T,T,T,T,T,T,F⟩, ⟨F,F,F,F,F,F,F,F,F,T⟩, 31, 0, 0, 64), (⟨F,T,T,T,T,T,T,T,T,F⟩, ⟨T,F,F,F,F,F,F,F,F,T⟩, 30, 3, 5, 51), (⟨F,F,T,T,T,T,T,T,T,F⟩, ⟨T,T,F,F,F,F,F,F,F,T⟩, 28, 112, 8, 60), (⟨T,T,F,T,T,T,T,T,T,F⟩, ⟨F,F,T,F,F,F,F,F,F,T⟩, 29, 28, 1, 61), (⟨F,T,F,T,T,T,T,T,T,F⟩, ⟨T,F,T,F,F,F,F,F,F,T⟩, 27, 43, 6, 51), (⟨F,F,F,T,T,T,T,T,T,F⟩, ⟨T,T,T,F,F,F,F,F,F,T⟩, 22, 105, 9, 60), (⟨T,T,F,F,T,T,T,T,T,F⟩, ⟨F,F,T,T,F,F,F,F,F,T⟩, 18, 4, 4, 60), (⟨F,T,F,F,T,T,T,T,T,F⟩, ⟨T,F,T,T,F,F,F,F,F,T⟩, 16, 97, 7, 60), (⟨F,F,F,F,T,T,T,T,T,F⟩, ⟨T,T,T,T,F,F,F,F,F,T⟩, 12, 96, 10, 60), (⟨F,F,T,T,F,T,T,T,T,F⟩, ⟨T,T,F,F,T,F,F,F,F,T⟩, 17, 64, 20, 9), (⟨F,T,F,T,F,T,T,T,T,F⟩, ⟨T,F,T,F,T,F,F,F,F,T⟩, 26, 106, 13, 11), (⟨F,F,F,T,F,T,T,T,T,F⟩, ⟨T,T,T,F,T,F,F,F,F,T⟩, 15, 113, 21, 9), (⟨F,F,F,F,F,T,T,T,T,F⟩, ⟨T,T,T,T,T,F,F,F,F,T⟩, 11, 96, 24, 8), (⟨T,T,F,T,T,F,T,T,T,F⟩, ⟨F,F,T,F,F,T,F,F,F,T⟩, 23, 27, 2, 51), (⟨F,F,F,T,T,F,T,T,T,F⟩, ⟨T,T,T,F,F,T,F,F,F,T⟩, 14, 46, 14, 9), (⟨T,F,T,F,F,F,T,T,T,F⟩, ⟨F,T,F,T,T,T,F,F,F,T⟩, 25, 5, 25, 8), (⟨F,T,F,F,T,F,F,T,T,F⟩, ⟨T,F,T,T,F,T,T,F,F,T⟩, 3, 3, 19, 48)])))))

private def checkStabWf : Bool :=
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

private def splitWit_0 (b : Mask10) : Nat := 0
private def splitWit_1 (b : Mask10) : Nat := 0
private def splitWit_2 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then 0 else (if b.b6 then 0 else (if b.b5 then 0 else (if b.b4 then 0 else (if b.b3 then 0 else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 192) else (if b.b0 then 128 else 0)) else (if b.b1 then (if b.b0 then 0 else 128) else (if b.b0 then 192 else 0))))))))))
private def splitWit_3 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then 0 else (if b.b6 then 0 else (if b.b5 then 0 else (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 576) else (if b.b0 then 512 else 257)) else (if b.b1 then (if b.b0 then 384 else 65) else (if b.b0 then 1 else 0))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 1) else (if b.b0 then 65 else 384)) else (if b.b1 then (if b.b0 then 257 else 512) else (if b.b0 then 576 else 0))))))))))
private def splitWit_4 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then 0 else (if b.b6 then 0 else (if b.b5 then 0 else (if b.b4 then (if b.b3 then 0 else (if b.b2 then 0 else (if b.b1 then (if b.b0 then 0 else 256) else (if b.b0 then 64 else 0)))) else (if b.b3 then 0 else (if b.b2 then 0 else (if b.b1 then (if b.b0 then 0 else 64) else (if b.b0 then 256 else 0))))))))))
private def splitWit_5 (b : Mask10) : Nat := 0
private def splitWit_6 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then 0 else (if b.b6 then 0 else (if b.b5 then 0 else (if b.b4 then (if b.b3 then 0 else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 1)) else (if b.b1 then 0 else (if b.b0 then 64 else 0)))) else (if b.b3 then 0 else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 64)) else (if b.b1 then 0 else (if b.b0 then 1 else 0))))))))))
private def splitWit_7 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then 0 else (if b.b6 then 0 else (if b.b5 then 0 else (if b.b4 then (if b.b3 then 0 else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 68) else (if b.b0 then 4 else 3)) else (if b.b1 then (if b.b0 then 2 else 65) else (if b.b0 then 1 else 0)))) else (if b.b3 then 0 else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 1) else (if b.b0 then 65 else 2)) else (if b.b1 then (if b.b0 then 3 else 4) else (if b.b0 then 68 else 0))))))))))
private def splitWit_8 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then 0 else (if b.b6 then 0 else (if b.b5 then 0 else (if b.b4 then (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 129))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 1)) else 0)) else (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 1))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 129)) else 0))))))))
private def splitWit_9 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then 0 else (if b.b6 then 0 else (if b.b5 then 0 else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 4)) else (if b.b1 then 0 else (if b.b0 then 67 else 66))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 3 else 2)) else (if b.b1 then 0 else (if b.b0 then 1 else 0)))) else (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 1)) else (if b.b1 then 0 else (if b.b0 then 2 else 3))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 66 else 67)) else (if b.b1 then 0 else (if b.b0 then 4 else 0))))))))))
private def splitWit_10 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then 0 else (if b.b6 then 0 else (if b.b5 then 0 else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 71) else (if b.b0 then 7 else 6)) else (if b.b1 then (if b.b0 then 133 else 196) else (if b.b0 then 132 else 131))) else (if b.b2 then (if b.b1 then (if b.b0 then 5 else 68) else (if b.b0 then 4 else 3)) else (if b.b1 then (if b.b0 then 2 else 65) else (if b.b0 then 1 else 0)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 1) else (if b.b0 then 65 else 2)) else (if b.b1 then (if b.b0 then 3 else 4) else (if b.b0 then 68 else 5))) else (if b.b2 then (if b.b1 then (if b.b0 then 131 else 132) else (if b.b0 then 196 else 133)) else (if b.b1 then (if b.b0 then 6 else 7) else (if b.b0 then 71 else 0))))))))))
private def splitWit_11 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then 0 else (if b.b6 then 0 else (if b.b5 then (if b.b4 then (if b.b3 then 0 else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 192)) else (if b.b1 then (if b.b0 then 0 else 64) else (if b.b0 then 0 else 258)))) else (if b.b3 then 0 else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 128) else (if b.b0 then 0 else 2)) else (if b.b1 then (if b.b0 then 0 else 1) else 0)))) else (if b.b4 then (if b.b3 then 0 else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 1)) else (if b.b1 then (if b.b0 then 0 else 2) else (if b.b0 then 0 else 128)))) else (if b.b3 then 0 else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 258) else (if b.b0 then 0 else 64)) else (if b.b1 then (if b.b0 then 0 else 192) else 0)))))))))
private def splitWit_12 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then 0 else (if b.b6 then 0 else (if b.b5 then (if b.b4 then (if b.b3 then 0 else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 5) else (if b.b0 then 192 else 193)) else (if b.b1 then (if b.b0 then 64 else 65) else (if b.b0 then 68 else 4)))) else (if b.b3 then 0 else (if b.b2 then (if b.b1 then (if b.b0 then 128 else 129) else (if b.b0 then 131 else 3)) else (if b.b1 then (if b.b0 then 66 else 2) else (if b.b0 then 1 else 0))))) else (if b.b4 then (if b.b3 then 0 else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 1) else (if b.b0 then 2 else 66)) else (if b.b1 then (if b.b0 then 3 else 131) else (if b.b0 then 129 else 128)))) else (if b.b3 then 0 else (if b.b2 then (if b.b1 then (if b.b0 then 4 else 68) else (if b.b0 then 65 else 64)) else (if b.b1 then (if b.b0 then 193 else 192) else (if b.b0 then 5 else 0))))))))))
private def splitWit_13 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then 0 else (if b.b6 then 0 else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 67))) else (if b.b2 then 0 else (if b.b1 then (if b.b0 then 0 else 64) else (if b.b0 then 0 else 4)))) else (if b.b3 then (if b.b2 then 0 else (if b.b1 then (if b.b0 then 0 else 3) else (if b.b0 then 0 else 2))) else (if b.b2 then 0 else (if b.b1 then (if b.b0 then 0 else 1) else 0)))) else (if b.b4 then (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 1))) else (if b.b2 then 0 else (if b.b1 then (if b.b0 then 0 else 2) else (if b.b0 then 0 else 3)))) else (if b.b3 then (if b.b2 then 0 else (if b.b1 then (if b.b0 then 0 else 4) else (if b.b0 then 0 else 64))) else (if b.b2 then 0 else (if b.b1 then (if b.b0 then 0 else 67) else 0)))))))))
private def splitWit_14 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then 0 else (if b.b6 then 0 else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then 0 else (if b.b1 then (if b.b0 then 0 else 8) else (if b.b0 then 70 else 69))) else (if b.b2 then 0 else (if b.b1 then (if b.b0 then 64 else 65) else (if b.b0 then 71 else 7)))) else (if b.b3 then (if b.b2 then 0 else (if b.b1 then (if b.b0 then 6 else 5) else (if b.b0 then 4 else 3))) else (if b.b2 then 0 else (if b.b1 then (if b.b0 then 66 else 2) else (if b.b0 then 1 else 0))))) else (if b.b4 then (if b.b3 then (if b.b2 then 0 else (if b.b1 then (if b.b0 then 0 else 1) else (if b.b0 then 2 else 66))) else (if b.b2 then 0 else (if b.b1 then (if b.b0 then 3 else 4) else (if b.b0 then 5 else 6)))) else (if b.b3 then (if b.b2 then 0 else (if b.b1 then (if b.b0 then 7 else 71) else (if b.b0 then 65 else 64))) else (if b.b2 then 0 else (if b.b1 then (if b.b0 then 69 else 70) else (if b.b0 then 8 else 0))))))))))
private def splitWit_15 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then 0 else (if b.b6 then 0 else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 72)) else (if b.b1 then (if b.b0 then 0 else 8) else (if b.b0 then 0 else 7))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 6) else (if b.b0 then 0 else 69)) else (if b.b1 then (if b.b0 then 0 else 5) else (if b.b0 then 0 else 4)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 64) else (if b.b0 then 0 else 66)) else (if b.b1 then (if b.b0 then 0 else 65) else (if b.b0 then 0 else 67))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 3) else (if b.b0 then 0 else 2)) else (if b.b1 then (if b.b0 then 0 else 1) else 0)))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 1)) else (if b.b1 then (if b.b0 then 0 else 2) else (if b.b0 then 0 else 3))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 67) else (if b.b0 then 0 else 65)) else (if b.b1 then (if b.b0 then 0 else 66) else (if b.b0 then 0 else 64)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 4) else (if b.b0 then 0 else 5)) else (if b.b1 then (if b.b0 then 0 else 69) else (if b.b0 then 0 else 6))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 7) else (if b.b0 then 0 else 8)) else (if b.b1 then (if b.b0 then 0 else 72) else 0)))))))))
private def splitWit_16 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then 0 else (if b.b6 then 0 else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 18) else (if b.b0 then 81 else 80)) else (if b.b1 then (if b.b0 then 17 else 16) else (if b.b0 then 15 else 14))) else (if b.b2 then (if b.b1 then (if b.b0 then 13 else 12) else (if b.b0 then 75 else 74)) else (if b.b1 then (if b.b0 then 11 else 10) else (if b.b0 then 9 else 8)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 64 else 65) else (if b.b0 then 68 else 69)) else (if b.b1 then (if b.b0 then 66 else 67) else (if b.b0 then 70 else 71))) else (if b.b2 then (if b.b1 then (if b.b0 then 7 else 6) else (if b.b0 then 5 else 4)) else (if b.b1 then (if b.b0 then 3 else 2) else (if b.b0 then 1 else 0))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 1) else (if b.b0 then 2 else 3)) else (if b.b1 then (if b.b0 then 4 else 5) else (if b.b0 then 6 else 7))) else (if b.b2 then (if b.b1 then (if b.b0 then 71 else 70) else (if b.b0 then 67 else 66)) else (if b.b1 then (if b.b0 then 69 else 68) else (if b.b0 then 65 else 64)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 8 else 9) else (if b.b0 then 10 else 11)) else (if b.b1 then (if b.b0 then 74 else 75) else (if b.b0 then 12 else 13))) else (if b.b2 then (if b.b1 then (if b.b0 then 14 else 15) else (if b.b0 then 16 else 17)) else (if b.b1 then (if b.b0 then 80 else 81) else (if b.b0 then 18 else 0))))))))))
private def splitWit_17 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then 0 else (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 448)) else (if b.b1 then (if b.b0 then 0 else 320) else (if b.b0 then 0 else 69))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 64) else (if b.b0 then 0 else 325)) else (if b.b1 then (if b.b0 then 0 else 453) else (if b.b0 then 0 else 6)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 384) else (if b.b0 then 0 else 387)) else (if b.b1 then (if b.b0 then 0 else 321) else (if b.b0 then 0 else 196))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 65) else (if b.b0 then 0 else 580)) else (if b.b1 then (if b.b0 then 0 else 386) else (if b.b0 then 0 else 389))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 256) else (if b.b0 then 0 else 257)) else (if b.b1 then (if b.b0 then 0 else 259) else (if b.b0 then 0 else 68))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 193) else (if b.b0 then 0 else 258)) else (if b.b1 then (if b.b0 then 0 else 516) else (if b.b0 then 0 else 261)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 5) else (if b.b0 then 0 else 132)) else (if b.b1 then (if b.b0 then 0 else 4) else (if b.b0 then 0 else 3))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 2) else (if b.b0 then 0 else 129)) else (if b.b1 then (if b.b0 then 0 else 1) else 0))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 1)) else (if b.b1 then (if b.b0 then 0 else 129) else (if b.b0 then 0 else 2))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 3) else (if b.b0 then 0 else 4)) else (if b.b1 then (if b.b0 then 0 else 132) else (if b.b0 then 0 else 5)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 261) else (if b.b0 then 0 else 516)) else (if b.b1 then (if b.b0 then 0 else 258) else (if b.b0 then 0 else 193))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 68) else (if b.b0 then 0 else 259)) else (if b.b1 then (if b.b0 then 0 else 257) else (if b.b0 then 0 else 256))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 389) else (if b.b0 then 0 else 386)) else (if b.b1 then (if b.b0 then 0 else 580) else (if b.b0 then 0 else 65))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 196) else (if b.b0 then 0 else 321)) else (if b.b1 then (if b.b0 then 0 else 387) else (if b.b0 then 0 else 384)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 6) else (if b.b0 then 0 else 453)) else (if b.b1 then (if b.b0 then 0 else 325) else (if b.b0 then 0 else 64))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 69) else (if b.b0 then 0 else 320)) else (if b.b1 then (if b.b0 then 0 else 448) else 0)))))))))
private def splitWit_18 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then 0 else (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 11) else (if b.b0 then 448 else 449)) else (if b.b1 then (if b.b0 then 320 else 321) else (if b.b0 then 73 else 72))) else (if b.b2 then (if b.b1 then (if b.b0 then 64 else 65) else (if b.b0 then 329 else 328)) else (if b.b1 then (if b.b0 then 457 else 456) else (if b.b0 then 74 else 10)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 384 else 385) else (if b.b0 then 389 else 390)) else (if b.b1 then (if b.b0 then 322 else 323) else (if b.b0 then 391 else 199))) else (if b.b2 then (if b.b1 then (if b.b0 then 66 else 67) else (if b.b0 then 647 else 583)) else (if b.b1 then (if b.b0 then 388 else 452) else (if b.b0 then 392 else 393))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 256 else 257) else (if b.b0 then 258 else 259)) else (if b.b1 then (if b.b0 then 261 else 262) else (if b.b0 then 263 else 71))) else (if b.b2 then (if b.b1 then (if b.b0 then 194 else 195) else (if b.b0 then 260 else 324)) else (if b.b1 then (if b.b0 then 519 else 711) else (if b.b0 then 264 else 265)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 9 else 8) else (if b.b0 then 455 else 135)) else (if b.b1 then (if b.b0 then 327 else 7) else (if b.b0 then 6 else 5))) else (if b.b2 then (if b.b1 then (if b.b0 then 68 else 4) else (if b.b0 then 131 else 130)) else (if b.b1 then (if b.b0 then 3 else 2) else (if b.b0 then 1 else 0)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 1) else (if b.b0 then 2 else 3)) else (if b.b1 then (if b.b0 then 130 else 131) else (if b.b0 then 4 else 68))) else (if b.b2 then (if b.b1 then (if b.b0 then 5 else 6) else (if b.b0 then 7 else 327)) else (if b.b1 then (if b.b0 then 135 else 455) else (if b.b0 then 8 else 9)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 265 else 264) else (if b.b0 then 711 else 519)) else (if b.b1 then (if b.b0 then 324 else 260) else (if b.b0 then 195 else 194))) else (if b.b2 then (if b.b1 then (if b.b0 then 71 else 263) else (if b.b0 then 262 else 261)) else (if b.b1 then (if b.b0 then 259 else 258) else (if b.b0 then 257 else 256))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 393 else 392) else (if b.b0 then 452 else 388)) else (if b.b1 then (if b.b0 then 583 else 647) else (if b.b0 then 67 else 66))) else (if b.b2 then (if b.b1 then (if b.b0 then 199 else 391) else (if b.b0 then 323 else 322)) else (if b.b1 then (if b.b0 then 390 else 389) else (if b.b0 then 385 else 384)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 10 else 74) else (if b.b0 then 456 else 457)) else (if b.b1 then (if b.b0 then 328 else 329) else (if b.b0 then 65 else 64))) else (if b.b2 then (if b.b1 then (if b.b0 then 72 else 73) else (if b.b0 then 321 else 320)) else (if b.b1 then (if b.b0 then 449 else 448) else (if b.b0 then 11 else 0))))))))))
private def splitWit_19 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then (if b.b6 then 0 else (if b.b5 then (if b.b4 then (if b.b3 then 0 else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 1024) else (if b.b0 then 832 else 834)) else (if b.b1 then (if b.b0 then 192 else 194) else (if b.b0 then 322 else 68)))) else (if b.b3 then 0 else (if b.b2 then (if b.b1 then (if b.b0 then 768 else 770) else (if b.b0 then 898 else 772)) else (if b.b1 then (if b.b0 then 193 else 195) else (if b.b0 then 323 else 450))))) else (if b.b4 then (if b.b3 then 0 else (if b.b2 then (if b.b1 then (if b.b0 then 128 else 130) else (if b.b0 then 129 else 131)) else (if b.b1 then (if b.b0 then 514 else 132) else (if b.b0 then 67 else 66)))) else (if b.b3 then 0 else (if b.b2 then (if b.b1 then (if b.b0 then 258 else 4) else (if b.b0 then 259 else 386)) else (if b.b1 then (if b.b0 then 3 else 2) else (if b.b0 then 1 else 0))))))) else (if b.b6 then 0 else (if b.b5 then (if b.b4 then (if b.b3 then 0 else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 1) else (if b.b0 then 2 else 3)) else (if b.b1 then (if b.b0 then 386 else 259) else (if b.b0 then 4 else 258)))) else (if b.b3 then 0 else (if b.b2 then (if b.b1 then (if b.b0 then 66 else 67) else (if b.b0 then 132 else 514)) else (if b.b1 then (if b.b0 then 131 else 129) else (if b.b0 then 130 else 128))))) else (if b.b4 then (if b.b3 then 0 else (if b.b2 then (if b.b1 then (if b.b0 then 450 else 323) else (if b.b0 then 195 else 193)) else (if b.b1 then (if b.b0 then 772 else 898) else (if b.b0 then 770 else 768)))) else (if b.b3 then 0 else (if b.b2 then (if b.b1 then (if b.b0 then 68 else 322) else (if b.b0 then 194 else 192)) else (if b.b1 then (if b.b0 then 834 else 832) else (if b.b0 then 1024 else 0))))))))))
private def splitWit_20 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then (if b.b6 then 0 else (if b.b5 then (if b.b4 then (if b.b3 then 0 else (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 2)))) else (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 256))) else (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 257))))) else (if b.b4 then (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 64))) else (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 65)))) else (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 1))) else 0)))) else (if b.b6 then 0 else (if b.b5 then (if b.b4 then (if b.b3 then 0 else (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 1)))) else (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 65))) else (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 64))))) else (if b.b4 then (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 257))) else (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 256)))) else (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 2))) else 0)))))))
private def splitWit_21 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then (if b.b6 then 0 else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 10))) else (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 9 else 8)))) else (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 71 else 70))) else (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 69 else 68))))) else (if b.b4 then (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 7 else 6))) else (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 5 else 4)))) else (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 3 else 2))) else (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 1 else 0))))))) else (if b.b6 then 0 else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 1))) else (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 2 else 3)))) else (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 4 else 5))) else (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 6 else 7))))) else (if b.b4 then (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 68 else 69))) else (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 70 else 71)))) else (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 8 else 9))) else (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 10 else 0))))))))))
private def splitWit_22 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then (if b.b6 then 0 else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then 0 else (if b.b1 then (if b.b0 then 0 else 82) else (if b.b0 then 18 else 17))) else (if b.b2 then 0 else (if b.b1 then (if b.b0 then 16 else 79) else (if b.b0 then 15 else 14)))) else (if b.b3 then (if b.b2 then 0 else (if b.b1 then (if b.b0 then 13 else 76) else (if b.b0 then 12 else 11))) else (if b.b2 then 0 else (if b.b1 then (if b.b0 then 10 else 73) else (if b.b0 then 9 else 8))))) else (if b.b4 then (if b.b3 then (if b.b2 then 0 else (if b.b1 then (if b.b0 then 64 else 66) else (if b.b0 then 65 else 67))) else (if b.b2 then 0 else (if b.b1 then (if b.b0 then 68 else 70) else (if b.b0 then 69 else 71)))) else (if b.b3 then (if b.b2 then 0 else (if b.b1 then (if b.b0 then 7 else 6) else (if b.b0 then 5 else 4))) else (if b.b2 then 0 else (if b.b1 then (if b.b0 then 3 else 2) else (if b.b0 then 1 else 0))))))) else (if b.b6 then 0 else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then 0 else (if b.b1 then (if b.b0 then 0 else 1) else (if b.b0 then 2 else 3))) else (if b.b2 then 0 else (if b.b1 then (if b.b0 then 4 else 5) else (if b.b0 then 6 else 7)))) else (if b.b3 then (if b.b2 then 0 else (if b.b1 then (if b.b0 then 71 else 69) else (if b.b0 then 70 else 68))) else (if b.b2 then 0 else (if b.b1 then (if b.b0 then 67 else 65) else (if b.b0 then 66 else 64))))) else (if b.b4 then (if b.b3 then (if b.b2 then 0 else (if b.b1 then (if b.b0 then 8 else 9) else (if b.b0 then 73 else 10))) else (if b.b2 then 0 else (if b.b1 then (if b.b0 then 11 else 12) else (if b.b0 then 76 else 13)))) else (if b.b3 then (if b.b2 then 0 else (if b.b1 then (if b.b0 then 14 else 15) else (if b.b0 then 79 else 16))) else (if b.b2 then 0 else (if b.b1 then (if b.b0 then 17 else 18) else (if b.b0 then 82 else 0))))))))))
private def splitWit_23 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then (if b.b6 then 0 else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 210) else (if b.b0 then 146 else 273)) else (if b.b1 then (if b.b0 then 18 else 81) else (if b.b0 then 17 else 16))) else (if b.b2 then (if b.b1 then (if b.b0 then 15 else 206) else (if b.b0 then 142 else 269)) else (if b.b1 then (if b.b0 then 14 else 77) else (if b.b0 then 13 else 12)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 256 else 258) else (if b.b0 then 322 else 260)) else (if b.b1 then (if b.b0 then 257 else 259) else (if b.b0 then 323 else 261))) else (if b.b2 then (if b.b1 then (if b.b0 then 262 else 264) else (if b.b0 then 328 else 266)) else (if b.b1 then (if b.b0 then 263 else 265) else (if b.b0 then 329 else 267))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 64 else 66) else (if b.b0 then 65 else 67)) else (if b.b1 then (if b.b0 then 194 else 68) else (if b.b0 then 195 else 69))) else (if b.b2 then (if b.b1 then (if b.b0 then 70 else 72) else (if b.b0 then 71 else 73)) else (if b.b1 then (if b.b0 then 200 else 74) else (if b.b0 then 201 else 75)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 11 else 10) else (if b.b0 then 137 else 136)) else (if b.b1 then (if b.b0 then 9 else 8) else (if b.b0 then 7 else 6))) else (if b.b2 then (if b.b1 then (if b.b0 then 5 else 4) else (if b.b0 then 131 else 130)) else (if b.b1 then (if b.b0 then 3 else 2) else (if b.b0 then 1 else 0))))))) else (if b.b6 then 0 else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 1) else (if b.b0 then 2 else 3)) else (if b.b1 then (if b.b0 then 130 else 131) else (if b.b0 then 4 else 5))) else (if b.b2 then (if b.b1 then (if b.b0 then 6 else 7) else (if b.b0 then 8 else 9)) else (if b.b1 then (if b.b0 then 136 else 137) else (if b.b0 then 10 else 11)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 75 else 201) else (if b.b0 then 74 else 200)) else (if b.b1 then (if b.b0 then 73 else 71) else (if b.b0 then 72 else 70))) else (if b.b2 then (if b.b1 then (if b.b0 then 69 else 195) else (if b.b0 then 68 else 194)) else (if b.b1 then (if b.b0 then 67 else 65) else (if b.b0 then 66 else 64))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 267 else 329) else (if b.b0 then 265 else 263)) else (if b.b1 then (if b.b0 then 266 else 328) else (if b.b0 then 264 else 262))) else (if b.b2 then (if b.b1 then (if b.b0 then 261 else 323) else (if b.b0 then 259 else 257)) else (if b.b1 then (if b.b0 then 260 else 322) else (if b.b0 then 258 else 256)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 12 else 13) else (if b.b0 then 77 else 14)) else (if b.b1 then (if b.b0 then 269 else 142) else (if b.b0 then 206 else 15))) else (if b.b2 then (if b.b1 then (if b.b0 then 16 else 17) else (if b.b0 then 81 else 18)) else (if b.b1 then (if b.b0 then 273 else 146) else (if b.b0 then 210 else 0))))))))))
private def splitWit_24 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then (if b.b6 then (if b.b5 then 0 else (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 394) else (if b.b0 then 202 else 328)) else (if b.b1 then (if b.b0 then 138 else 264) else (if b.b0 then 137 else 391))) else (if b.b2 then (if b.b1 then (if b.b0 then 10 else 9) else (if b.b0 then 72 else 199)) else (if b.b1 then (if b.b0 then 8 else 135) else (if b.b0 then 7 else 6)))))) else (if b.b5 then 0 else (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 128 else 130) else (if b.b0 then 129 else 131)) else (if b.b1 then (if b.b0 then 193 else 195) else (if b.b0 then 5 else 385))) else (if b.b2 then (if b.b1 then (if b.b0 then 258 else 4) else (if b.b0 then 67 else 66)) else (if b.b1 then (if b.b0 then 3 else 2) else (if b.b0 then 1 else 0))))))) else (if b.b6 then (if b.b5 then 0 else (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 1) else (if b.b0 then 2 else 3)) else (if b.b1 then (if b.b0 then 66 else 67) else (if b.b0 then 4 else 258))) else (if b.b2 then (if b.b1 then (if b.b0 then 385 else 5) else (if b.b0 then 195 else 193)) else (if b.b1 then (if b.b0 then 131 else 129) else (if b.b0 then 130 else 128)))))) else (if b.b5 then 0 else (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 6 else 7) else (if b.b0 then 135 else 8)) else (if b.b1 then (if b.b0 then 199 else 72) else (if b.b0 then 9 else 10))) else (if b.b2 then (if b.b1 then (if b.b0 then 391 else 137) else (if b.b0 then 264 else 138)) else (if b.b1 then (if b.b0 then 328 else 202) else (if b.b0 then 394 else 0))))))))))
private def splitWit_25 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then (if b.b6 then (if b.b5 then 0 else (if b.b4 then (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 384))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 192)) else (if b.b1 then 0 else (if b.b0 then 0 else 321)))) else (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 448)) else (if b.b1 then 0 else (if b.b0 then 0 else 386))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 194)) else (if b.b1 then 0 else (if b.b0 then 0 else 66)))))) else (if b.b5 then 0 else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 128)) else (if b.b1 then 0 else (if b.b0 then 0 else 130))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 129)) else (if b.b1 then 0 else (if b.b0 then 0 else 65)))) else (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 257)) else (if b.b1 then 0 else (if b.b0 then 0 else 2))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 1)) else 0))))) else (if b.b6 then (if b.b5 then 0 else (if b.b4 then (if b.b3 then (if b.b2 then 0 else (if b.b1 then 0 else (if b.b0 then 0 else 1))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 2)) else (if b.b1 then 0 else (if b.b0 then 0 else 257)))) else (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 65)) else (if b.b1 then 0 else (if b.b0 then 0 else 129))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 130)) else (if b.b1 then 0 else (if b.b0 then 0 else 128)))))) else (if b.b5 then 0 else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 66)) else (if b.b1 then 0 else (if b.b0 then 0 else 194))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 386)) else (if b.b1 then 0 else (if b.b0 then 0 else 448)))) else (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 321)) else (if b.b1 then 0 else (if b.b0 then 0 else 192))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 384)) else 0))))))))
private def splitWit_26 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then (if b.b6 then (if b.b5 then 0 else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 18)) else (if b.b1 then 0 else (if b.b0 then 81 else 80))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 77 else 76)) else (if b.b1 then 0 else (if b.b0 then 71 else 70)))) else (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 17 else 16)) else (if b.b1 then 0 else (if b.b0 then 15 else 14))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 75 else 74)) else (if b.b1 then 0 else (if b.b0 then 69 else 68)))))) else (if b.b5 then 0 else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 13 else 12)) else (if b.b1 then 0 else (if b.b0 then 11 else 10))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 9 else 8)) else (if b.b1 then 0 else (if b.b0 then 67 else 66)))) else (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 7 else 6)) else (if b.b1 then 0 else (if b.b0 then 5 else 4))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 3 else 2)) else (if b.b1 then 0 else (if b.b0 then 1 else 0))))))) else (if b.b6 then (if b.b5 then 0 else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 1)) else (if b.b1 then 0 else (if b.b0 then 2 else 3))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 4 else 5)) else (if b.b1 then 0 else (if b.b0 then 6 else 7)))) else (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 66 else 67)) else (if b.b1 then 0 else (if b.b0 then 8 else 9))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 10 else 11)) else (if b.b1 then 0 else (if b.b0 then 12 else 13)))))) else (if b.b5 then 0 else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 68 else 69)) else (if b.b1 then 0 else (if b.b0 then 74 else 75))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 14 else 15)) else (if b.b1 then 0 else (if b.b0 then 16 else 17)))) else (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 70 else 71)) else (if b.b1 then 0 else (if b.b0 then 76 else 77))) else (if b.b2 then (if b.b1 then 0 else (if b.b0 then 80 else 81)) else (if b.b1 then 0 else (if b.b0 then 18 else 0))))))))))
private def splitWit_27 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then (if b.b6 then (if b.b5 then 0 else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 98) else (if b.b0 then 34 else 33)) else (if b.b1 then (if b.b0 then 96 else 94) else (if b.b0 then 95 else 93))) else (if b.b2 then (if b.b1 then (if b.b0 then 32 else 31) else (if b.b0 then 30 else 29)) else (if b.b1 then (if b.b0 then 28 else 91) else (if b.b0 then 27 else 26)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 25 else 88) else (if b.b0 then 24 else 23)) else (if b.b1 then (if b.b0 then 86 else 84) else (if b.b0 then 85 else 83))) else (if b.b2 then (if b.b1 then (if b.b0 then 22 else 21) else (if b.b0 then 20 else 19)) else (if b.b1 then (if b.b0 then 18 else 81) else (if b.b0 then 17 else 16)))))) else (if b.b5 then 0 else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 64 else 66) else (if b.b0 then 65 else 67)) else (if b.b1 then (if b.b0 then 72 else 74) else (if b.b0 then 73 else 75))) else (if b.b2 then (if b.b1 then (if b.b0 then 68 else 70) else (if b.b0 then 69 else 71)) else (if b.b1 then (if b.b0 then 76 else 78) else (if b.b0 then 77 else 79)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 15 else 14) else (if b.b0 then 13 else 12)) else (if b.b1 then (if b.b0 then 11 else 10) else (if b.b0 then 9 else 8))) else (if b.b2 then (if b.b1 then (if b.b0 then 7 else 6) else (if b.b0 then 5 else 4)) else (if b.b1 then (if b.b0 then 3 else 2) else (if b.b0 then 1 else 0))))))) else (if b.b6 then (if b.b5 then 0 else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 1) else (if b.b0 then 2 else 3)) else (if b.b1 then (if b.b0 then 4 else 5) else (if b.b0 then 6 else 7))) else (if b.b2 then (if b.b1 then (if b.b0 then 8 else 9) else (if b.b0 then 10 else 11)) else (if b.b1 then (if b.b0 then 12 else 13) else (if b.b0 then 14 else 15)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 79 else 77) else (if b.b0 then 78 else 76)) else (if b.b1 then (if b.b0 then 71 else 69) else (if b.b0 then 70 else 68))) else (if b.b2 then (if b.b1 then (if b.b0 then 75 else 73) else (if b.b0 then 74 else 72)) else (if b.b1 then (if b.b0 then 67 else 65) else (if b.b0 then 66 else 64)))))) else (if b.b5 then 0 else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 16 else 17) else (if b.b0 then 81 else 18)) else (if b.b1 then (if b.b0 then 19 else 20) else (if b.b0 then 21 else 22))) else (if b.b2 then (if b.b1 then (if b.b0 then 83 else 85) else (if b.b0 then 84 else 86)) else (if b.b1 then (if b.b0 then 23 else 24) else (if b.b0 then 88 else 25)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 26 else 27) else (if b.b0 then 91 else 28)) else (if b.b1 then (if b.b0 then 29 else 30) else (if b.b0 then 31 else 32))) else (if b.b2 then (if b.b1 then (if b.b0 then 93 else 95) else (if b.b0 then 94 else 96)) else (if b.b1 then (if b.b0 then 33 else 34) else (if b.b0 then 98 else 0))))))))))
private def splitWit_28 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 214)) else (if b.b1 then (if b.b0 then 0 else 86) else (if b.b0 then 0 else 83))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 80) else (if b.b0 then 0 else 204)) else (if b.b1 then (if b.b0 then 0 else 76) else (if b.b0 then 0 else 69)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 150) else (if b.b0 then 0 else 148)) else (if b.b1 then (if b.b0 then 0 else 85) else (if b.b0 then 0 else 210))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 207) else (if b.b0 then 0 else 202)) else (if b.b1 then (if b.b0 then 0 else 75) else (if b.b0 then 0 else 196))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 22) else (if b.b0 then 0 else 21)) else (if b.b1 then (if b.b0 then 0 else 20) else (if b.b0 then 0 else 82))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 79) else (if b.b0 then 0 else 203)) else (if b.b1 then (if b.b0 then 0 else 74) else (if b.b0 then 0 else 68)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 19) else (if b.b0 then 0 else 146)) else (if b.b1 then (if b.b0 then 0 else 18) else (if b.b0 then 0 else 17))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 78) else (if b.b0 then 0 else 201)) else (if b.b1 then (if b.b0 then 0 else 73) else (if b.b0 then 0 else 67)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 16) else (if b.b0 then 0 else 143)) else (if b.b1 then (if b.b0 then 0 else 15) else (if b.b0 then 0 else 14))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 13) else (if b.b0 then 0 else 200)) else (if b.b1 then (if b.b0 then 0 else 72) else (if b.b0 then 0 else 66)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 140) else (if b.b0 then 0 else 138)) else (if b.b1 then (if b.b0 then 0 else 139) else (if b.b0 then 0 else 137))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 136) else (if b.b0 then 0 else 134)) else (if b.b1 then (if b.b0 then 0 else 71) else (if b.b0 then 0 else 193))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 12) else (if b.b0 then 0 else 11)) else (if b.b1 then (if b.b0 then 0 else 10) else (if b.b0 then 0 else 9))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 8) else (if b.b0 then 0 else 7)) else (if b.b1 then (if b.b0 then 0 else 6) else (if b.b0 then 0 else 65)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 5) else (if b.b0 then 0 else 132)) else (if b.b1 then (if b.b0 then 0 else 4) else (if b.b0 then 0 else 3))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 2) else (if b.b0 then 0 else 129)) else (if b.b1 then (if b.b0 then 0 else 1) else 0)))))) else (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then 0 else (if b.b0 then 0 else 1)) else (if b.b1 then (if b.b0 then 0 else 129) else (if b.b0 then 0 else 2))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 3) else (if b.b0 then 0 else 4)) else (if b.b1 then (if b.b0 then 0 else 132) else (if b.b0 then 0 else 5)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 65) else (if b.b0 then 0 else 6)) else (if b.b1 then (if b.b0 then 0 else 7) else (if b.b0 then 0 else 8))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 9) else (if b.b0 then 0 else 10)) else (if b.b1 then (if b.b0 then 0 else 11) else (if b.b0 then 0 else 12))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 193) else (if b.b0 then 0 else 71)) else (if b.b1 then (if b.b0 then 0 else 134) else (if b.b0 then 0 else 136))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 137) else (if b.b0 then 0 else 139)) else (if b.b1 then (if b.b0 then 0 else 138) else (if b.b0 then 0 else 140)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 66) else (if b.b0 then 0 else 72)) else (if b.b1 then (if b.b0 then 0 else 200) else (if b.b0 then 0 else 13))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 14) else (if b.b0 then 0 else 15)) else (if b.b1 then (if b.b0 then 0 else 143) else (if b.b0 then 0 else 16)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 67) else (if b.b0 then 0 else 73)) else (if b.b1 then (if b.b0 then 0 else 201) else (if b.b0 then 0 else 78))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 17) else (if b.b0 then 0 else 18)) else (if b.b1 then (if b.b0 then 0 else 146) else (if b.b0 then 0 else 19)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 68) else (if b.b0 then 0 else 74)) else (if b.b1 then (if b.b0 then 0 else 203) else (if b.b0 then 0 else 79))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 82) else (if b.b0 then 0 else 20)) else (if b.b1 then (if b.b0 then 0 else 21) else (if b.b0 then 0 else 22))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 196) else (if b.b0 then 0 else 75)) else (if b.b1 then (if b.b0 then 0 else 202) else (if b.b0 then 0 else 207))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 210) else (if b.b0 then 0 else 85)) else (if b.b1 then (if b.b0 then 0 else 148) else (if b.b0 then 0 else 150)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 69) else (if b.b0 then 0 else 76)) else (if b.b1 then (if b.b0 then 0 else 204) else (if b.b0 then 0 else 80))) else (if b.b2 then (if b.b1 then (if b.b0 then 0 else 83) else (if b.b0 then 0 else 86)) else (if b.b1 then (if b.b0 then 0 else 214) else 0)))))))))
private def splitWit_29 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then 0 else (if b.b7 then (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 46) else (if b.b0 then 237 else 236)) else (if b.b1 then (if b.b0 then 109 else 108) else (if b.b0 then 103 else 102))) else (if b.b2 then (if b.b1 then (if b.b0 then 97 else 96) else (if b.b0 then 217 else 216)) else (if b.b1 then (if b.b0 then 89 else 88) else (if b.b0 then 75 else 74)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 173 else 172) else (if b.b0 then 169 else 168)) else (if b.b1 then (if b.b0 then 107 else 106) else (if b.b0 then 229 else 228))) else (if b.b2 then (if b.b1 then (if b.b0 then 223 else 222) else (if b.b0 then 213 else 212)) else (if b.b1 then (if b.b0 then 87 else 86) else (if b.b0 then 201 else 200))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 45 else 44) else (if b.b0 then 43 else 42)) else (if b.b1 then (if b.b0 then 41 else 40) else (if b.b0 then 101 else 100))) else (if b.b2 then (if b.b1 then (if b.b0 then 95 else 94) else (if b.b0 then 215 else 214)) else (if b.b1 then (if b.b0 then 85 else 84) else (if b.b0 then 73 else 72)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 39 else 38) else (if b.b0 then 165 else 164)) else (if b.b1 then (if b.b0 then 37 else 36) else (if b.b0 then 35 else 34))) else (if b.b2 then (if b.b1 then (if b.b0 then 93 else 92) else (if b.b0 then 211 else 210)) else (if b.b1 then (if b.b0 then 83 else 82) else (if b.b0 then 71 else 70)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 33 else 32) else (if b.b0 then 159 else 158)) else (if b.b1 then (if b.b0 then 31 else 30) else (if b.b0 then 29 else 28))) else (if b.b2 then (if b.b1 then (if b.b0 then 27 else 26) else (if b.b0 then 209 else 208)) else (if b.b1 then (if b.b0 then 81 else 80) else (if b.b0 then 69 else 68)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 153 else 152) else (if b.b0 then 149 else 148)) else (if b.b1 then (if b.b0 then 151 else 150) else (if b.b0 then 147 else 146))) else (if b.b2 then (if b.b1 then (if b.b0 then 145 else 144) else (if b.b0 then 141 else 140)) else (if b.b1 then (if b.b0 then 79 else 78) else (if b.b0 then 195 else 194))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 25 else 24) else (if b.b0 then 23 else 22)) else (if b.b1 then (if b.b0 then 21 else 20) else (if b.b0 then 19 else 18))) else (if b.b2 then (if b.b1 then (if b.b0 then 17 else 16) else (if b.b0 then 15 else 14)) else (if b.b1 then (if b.b0 then 13 else 12) else (if b.b0 then 67 else 66)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 11 else 10) else (if b.b0 then 137 else 136)) else (if b.b1 then (if b.b0 then 9 else 8) else (if b.b0 then 7 else 6))) else (if b.b2 then (if b.b1 then (if b.b0 then 5 else 4) else (if b.b0 then 131 else 130)) else (if b.b1 then (if b.b0 then 3 else 2) else (if b.b0 then 1 else 0))))))) else (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 1) else (if b.b0 then 2 else 3)) else (if b.b1 then (if b.b0 then 130 else 131) else (if b.b0 then 4 else 5))) else (if b.b2 then (if b.b1 then (if b.b0 then 6 else 7) else (if b.b0 then 8 else 9)) else (if b.b1 then (if b.b0 then 136 else 137) else (if b.b0 then 10 else 11)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 66 else 67) else (if b.b0 then 12 else 13)) else (if b.b1 then (if b.b0 then 14 else 15) else (if b.b0 then 16 else 17))) else (if b.b2 then (if b.b1 then (if b.b0 then 18 else 19) else (if b.b0 then 20 else 21)) else (if b.b1 then (if b.b0 then 22 else 23) else (if b.b0 then 24 else 25))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 194 else 195) else (if b.b0 then 78 else 79)) else (if b.b1 then (if b.b0 then 140 else 141) else (if b.b0 then 144 else 145))) else (if b.b2 then (if b.b1 then (if b.b0 then 146 else 147) else (if b.b0 then 150 else 151)) else (if b.b1 then (if b.b0 then 148 else 149) else (if b.b0 then 152 else 153)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 68 else 69) else (if b.b0 then 80 else 81)) else (if b.b1 then (if b.b0 then 208 else 209) else (if b.b0 then 26 else 27))) else (if b.b2 then (if b.b1 then (if b.b0 then 28 else 29) else (if b.b0 then 30 else 31)) else (if b.b1 then (if b.b0 then 158 else 159) else (if b.b0 then 32 else 33)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 70 else 71) else (if b.b0 then 82 else 83)) else (if b.b1 then (if b.b0 then 210 else 211) else (if b.b0 then 92 else 93))) else (if b.b2 then (if b.b1 then (if b.b0 then 34 else 35) else (if b.b0 then 36 else 37)) else (if b.b1 then (if b.b0 then 164 else 165) else (if b.b0 then 38 else 39)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 72 else 73) else (if b.b0 then 84 else 85)) else (if b.b1 then (if b.b0 then 214 else 215) else (if b.b0 then 94 else 95))) else (if b.b2 then (if b.b1 then (if b.b0 then 100 else 101) else (if b.b0 then 40 else 41)) else (if b.b1 then (if b.b0 then 42 else 43) else (if b.b0 then 44 else 45))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 200 else 201) else (if b.b0 then 86 else 87)) else (if b.b1 then (if b.b0 then 212 else 213) else (if b.b0 then 222 else 223))) else (if b.b2 then (if b.b1 then (if b.b0 then 228 else 229) else (if b.b0 then 106 else 107)) else (if b.b1 then (if b.b0 then 168 else 169) else (if b.b0 then 172 else 173)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 74 else 75) else (if b.b0 then 88 else 89)) else (if b.b1 then (if b.b0 then 216 else 217) else (if b.b0 then 96 else 97))) else (if b.b2 then (if b.b1 then (if b.b0 then 102 else 103) else (if b.b0 then 108 else 109)) else (if b.b1 then (if b.b0 then 236 else 237) else (if b.b0 then 46 else 0))))))))))
private def splitWit_30 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then (if b.b7 then (if b.b6 then (if b.b5 then (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 345) else (if b.b0 then 281 else 279)) else (if b.b1 then (if b.b0 then 153 else 216) else (if b.b0 then 152 else 406))) else (if b.b2 then (if b.b1 then (if b.b0 then 25 else 88) else (if b.b0 then 24 else 278)) else (if b.b1 then (if b.b0 then 23 else 86) else (if b.b0 then 22 else 21))))) else (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 192 else 194) else (if b.b0 then 193 else 195)) else (if b.b1 then (if b.b0 then 450 else 199) else (if b.b0 then 453 else 200))) else (if b.b2 then (if b.b1 then (if b.b0 then 449 else 197) else (if b.b0 then 196 else 198)) else (if b.b1 then (if b.b0 then 451 else 456) else (if b.b0 then 454 else 201)))))) else (if b.b5 then (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 64 else 66) else (if b.b0 then 65 else 67)) else (if b.b1 then (if b.b0 then 321 else 69) else (if b.b0 then 68 else 70))) else (if b.b2 then (if b.b1 then (if b.b0 then 322 else 71) else (if b.b0 then 325 else 72)) else (if b.b1 then (if b.b0 then 323 else 328) else (if b.b0 then 326 else 73))))) else (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 334 else 339) else (if b.b0 then 337 else 272)) else (if b.b1 then (if b.b0 then 335 else 340) else (if b.b0 then 338 else 399))) else (if b.b2 then (if b.b1 then (if b.b0 then 463 else 276) else (if b.b0 then 274 else 271)) else (if b.b1 then (if b.b0 then 336 else 275) else (if b.b0 then 273 else 270))))))) else (if b.b6 then (if b.b5 then (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 128 else 129) else (if b.b0 then 130 else 131)) else (if b.b1 then (if b.b0 then 386 else 389) else (if b.b0 then 135 else 136))) else (if b.b2 then (if b.b1 then (if b.b0 then 385 else 132) else (if b.b0 then 133 else 134)) else (if b.b1 then (if b.b0 then 387 else 390) else (if b.b0 then 392 else 137))))) else (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 142 else 143) else (if b.b0 then 207 else 144)) else (if b.b1 then (if b.b0 then 147 else 84) else (if b.b0 then 20 else 19))) else (if b.b2 then (if b.b1 then (if b.b0 then 145 else 82) else (if b.b0 then 18 else 17)) else (if b.b1 then (if b.b0 then 16 else 79) else (if b.b0 then 15 else 14)))))) else (if b.b5 then (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 74 else 139) else (if b.b0 then 75 else 76)) else (if b.b1 then (if b.b0 then 331 else 205) else (if b.b0 then 77 else 459))) else (if b.b2 then (if b.b1 then (if b.b0 then 395 else 141) else (if b.b0 then 13 else 267)) else (if b.b1 then (if b.b0 then 12 else 203) else (if b.b0 then 11 else 10))))) else (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 9 else 264) else (if b.b0 then 262 else 259)) else (if b.b1 then (if b.b0 then 8 else 7) else (if b.b0 then 261 else 258))) else (if b.b2 then (if b.b1 then (if b.b0 then 6 else 5) else (if b.b0 then 4 else 257)) else (if b.b1 then (if b.b0 then 3 else 2) else (if b.b0 then 1 else 0)))))))) else (if b.b7 then (if b.b6 then (if b.b5 then (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 1) else (if b.b0 then 2 else 3)) else (if b.b1 then (if b.b0 then 257 else 4) else (if b.b0 then 5 else 6))) else (if b.b2 then (if b.b1 then (if b.b0 then 258 else 261) else (if b.b0 then 7 else 8)) else (if b.b1 then (if b.b0 then 259 else 262) else (if b.b0 then 264 else 9))))) else (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 10 else 11) else (if b.b0 then 203 else 12)) else (if b.b1 then (if b.b0 then 267 else 13) else (if b.b0 then 141 else 395))) else (if b.b2 then (if b.b1 then (if b.b0 then 459 else 77) else (if b.b0 then 205 else 331)) else (if b.b1 then (if b.b0 then 76 else 75) else (if b.b0 then 139 else 74)))))) else (if b.b5 then (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 14 else 15) else (if b.b0 then 79 else 16)) else (if b.b1 then (if b.b0 then 17 else 18) else (if b.b0 then 82 else 145))) else (if b.b2 then (if b.b1 then (if b.b0 then 19 else 20) else (if b.b0 then 84 else 147)) else (if b.b1 then (if b.b0 then 144 else 207) else (if b.b0 then 143 else 142))))) else (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 137 else 392) else (if b.b0 then 390 else 387)) else (if b.b1 then (if b.b0 then 134 else 133) else (if b.b0 then 132 else 385))) else (if b.b2 then (if b.b1 then (if b.b0 then 136 else 135) else (if b.b0 then 389 else 386)) else (if b.b1 then (if b.b0 then 131 else 130) else (if b.b0 then 129 else 128))))))) else (if b.b6 then (if b.b5 then (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 270 else 273) else (if b.b0 then 275 else 336)) else (if b.b1 then (if b.b0 then 271 else 274) else (if b.b0 then 276 else 463))) else (if b.b2 then (if b.b1 then (if b.b0 then 399 else 338) else (if b.b0 then 340 else 335)) else (if b.b1 then (if b.b0 then 272 else 337) else (if b.b0 then 339 else 334))))) else (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 73 else 326) else (if b.b0 then 328 else 323)) else (if b.b1 then (if b.b0 then 72 else 325) else (if b.b0 then 71 else 322))) else (if b.b2 then (if b.b1 then (if b.b0 then 70 else 68) else (if b.b0 then 69 else 321)) else (if b.b1 then (if b.b0 then 67 else 65) else (if b.b0 then 66 else 64)))))) else (if b.b5 then (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 201 else 454) else (if b.b0 then 456 else 451)) else (if b.b1 then (if b.b0 then 198 else 196) else (if b.b0 then 197 else 449))) else (if b.b2 then (if b.b1 then (if b.b0 then 200 else 453) else (if b.b0 then 199 else 450)) else (if b.b1 then (if b.b0 then 195 else 193) else (if b.b0 then 194 else 192))))) else (if b.b4 then 0 else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 21 else 22) else (if b.b0 then 86 else 23)) else (if b.b1 then (if b.b0 then 278 else 24) else (if b.b0 then 88 else 25))) else (if b.b2 then (if b.b1 then (if b.b0 then 406 else 152) else (if b.b0 then 216 else 153)) else (if b.b1 then (if b.b0 then 279 else 281) else (if b.b0 then 345 else 0))))))))))
private def splitWit_31 (b : Mask10) : Nat := (if b.b9 then 0 else (if b.b8 then (if b.b7 then (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 291) else (if b.b0 then 99 else 226)) else (if b.b1 then (if b.b0 then 576 else 578) else (if b.b0 then 706 else 591))) else (if b.b2 then (if b.b1 then (if b.b0 then 192 else 194) else (if b.b0 then 322 else 207)) else (if b.b1 then (if b.b0 then 219 else 221) else (if b.b0 then 349 else 96)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 35 else 162) else (if b.b0 then 34 else 33)) else (if b.b1 then (if b.b0 then 577 else 579) else (if b.b0 then 707 else 592))) else (if b.b2 then (if b.b1 then (if b.b0 then 193 else 195) else (if b.b0 then 323 else 208)) else (if b.b1 then (if b.b0 then 220 else 222) else (if b.b0 then 350 else 95))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 512 else 514) else (if b.b0 then 513 else 515)) else (if b.b1 then (if b.b0 then 520 else 522) else (if b.b0 then 521 else 523))) else (if b.b2 then (if b.b1 then (if b.b0 then 196 else 198) else (if b.b0 then 517 else 519)) else (if b.b1 then (if b.b0 then 524 else 526) else (if b.b0 then 525 else 270)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 642 else 527) else (if b.b0 then 643 else 528)) else (if b.b1 then (if b.b0 then 585 else 587) else (if b.b0 then 531 else 532))) else (if b.b2 then (if b.b1 then (if b.b0 then 197 else 199) else (if b.b0 then 209 else 210)) else (if b.b1 then (if b.b0 then 533 else 269) else (if b.b0 then 277 else 268)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 128 else 130) else (if b.b0 then 129 else 131)) else (if b.b1 then (if b.b0 then 132 else 134) else (if b.b0 then 133 else 135))) else (if b.b2 then (if b.b1 then (if b.b0 then 136 else 138) else (if b.b0 then 137 else 139)) else (if b.b1 then (if b.b0 then 140 else 142) else (if b.b0 then 141 else 654)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 258 else 143) else (if b.b0 then 259 else 144)) else (if b.b1 then (if b.b0 then 581 else 583) else (if b.b0 then 145 else 146))) else (if b.b2 then (if b.b1 then (if b.b0 then 201 else 203) else (if b.b0 then 147 else 148)) else (if b.b1 then (if b.b0 then 149 else 653) else (if b.b0 then 661 else 652))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 155 else 157) else (if b.b0 then 156 else 158)) else (if b.b1 then (if b.b0 then 588 else 590) else (if b.b0 then 597 else 333))) else (if b.b2 then (if b.b1 then (if b.b0 then 204 else 206) else (if b.b0 then 213 else 717)) else (if b.b1 then (if b.b0 then 159 else 160) else (if b.b0 then 94 else 93)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 285 else 32) else (if b.b0 then 286 else 31)) else (if b.b1 then (if b.b0 then 589 else 334) else (if b.b0 then 341 else 332))) else (if b.b2 then (if b.b1 then (if b.b0 then 205 else 718) else (if b.b0 then 725 else 716)) else (if b.b1 then (if b.b0 then 30 else 29) else (if b.b0 then 28 else 27))))))) else (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 384 else 385) else (if b.b0 then 386 else 387)) else (if b.b1 then (if b.b0 then 392 else 393) else (if b.b0 then 394 else 395))) else (if b.b2 then (if b.b1 then (if b.b0 then 324 else 389) else (if b.b0 then 326 else 391)) else (if b.b1 then (if b.b0 then 396 else 397) else (if b.b0 then 398 else 78)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 450 else 451) else (if b.b0 then 399 else 400)) else (if b.b1 then (if b.b0 then 713 else 403) else (if b.b0 then 715 else 404))) else (if b.b2 then (if b.b1 then (if b.b0 then 325 else 337) else (if b.b0 then 327 else 338)) else (if b.b1 then (if b.b0 then 405 else 85) else (if b.b0 then 77 else 76))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 456 else 457) else (if b.b0 then 649 else 467)) else (if b.b1 then (if b.b0 then 409 else 410) else (if b.b0 then 538 else 218))) else (if b.b2 then (if b.b1 then (if b.b0 then 214 else 216) else (if b.b0 then 344 else 599)) else (if b.b1 then (if b.b0 then 84 else 267) else (if b.b0 then 75 else 74)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 458 else 459) else (if b.b0 then 651 else 468)) else (if b.b1 then (if b.b0 then 602 else 154) else (if b.b0 then 26 else 25))) else (if b.b2 then (if b.b1 then (if b.b0 then 215 else 728) else (if b.b0 then 600 else 598)) else (if b.b1 then (if b.b0 then 83 else 265) else (if b.b0 then 73 else 72)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 260 else 453) else (if b.b0 then 261 else 273)) else (if b.b1 then (if b.b0 then 150 else 152) else (if b.b0 then 151 else 664))) else (if b.b2 then (if b.b1 then (if b.b0 then 406 else 407) else (if b.b0 then 408 else 88)) else (if b.b1 then (if b.b0 then 82 else 647) else (if b.b0 then 71 else 70)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 262 else 455) else (if b.b0 then 263 else 274)) else (if b.b1 then (if b.b0 then 280 else 535) else (if b.b0 then 536 else 534))) else (if b.b2 then (if b.b1 then (if b.b0 then 472 else 24) else (if b.b0 then 23 else 22)) else (if b.b1 then (if b.b0 then 81 else 645) else (if b.b0 then 69 else 68))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 460 else 461) else (if b.b0 then 469 else 21)) else (if b.b1 then (if b.b0 then 20 else 331) else (if b.b0 then 19 else 329))) else (if b.b2 then (if b.b1 then (if b.b0 then 18 else 711) else (if b.b0 then 17 else 709)) else (if b.b1 then (if b.b0 then 16 else 15) else (if b.b0 then 67 else 66)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 462 else 14) else (if b.b0 then 13 else 12)) else (if b.b1 then (if b.b0 then 11 else 10) else (if b.b0 then 9 else 8))) else (if b.b2 then (if b.b1 then (if b.b0 then 7 else 6) else (if b.b0 then 5 else 4)) else (if b.b1 then (if b.b0 then 3 else 2) else (if b.b0 then 1 else 0)))))))) else (if b.b7 then (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 1) else (if b.b0 then 2 else 3)) else (if b.b1 then (if b.b0 then 4 else 5) else (if b.b0 then 6 else 7))) else (if b.b2 then (if b.b1 then (if b.b0 then 8 else 9) else (if b.b0 then 10 else 11)) else (if b.b1 then (if b.b0 then 12 else 13) else (if b.b0 then 14 else 462)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 66 else 67) else (if b.b0 then 15 else 16)) else (if b.b1 then (if b.b0 then 709 else 17) else (if b.b0 then 711 else 18))) else (if b.b2 then (if b.b1 then (if b.b0 then 329 else 19) else (if b.b0 then 331 else 20)) else (if b.b1 then (if b.b0 then 21 else 469) else (if b.b0 then 461 else 460))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 68 else 69) else (if b.b0 then 645 else 81)) else (if b.b1 then (if b.b0 then 22 else 23) else (if b.b0 then 24 else 472))) else (if b.b2 then (if b.b1 then (if b.b0 then 534 else 536) else (if b.b0 then 535 else 280)) else (if b.b1 then (if b.b0 then 274 else 263) else (if b.b0 then 455 else 262)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 70 else 71) else (if b.b0 then 647 else 82)) else (if b.b1 then (if b.b0 then 88 else 408) else (if b.b0 then 407 else 406))) else (if b.b2 then (if b.b1 then (if b.b0 then 664 else 151) else (if b.b0 then 152 else 150)) else (if b.b1 then (if b.b0 then 273 else 261) else (if b.b0 then 453 else 260)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 72 else 73) else (if b.b0 then 265 else 83)) else (if b.b1 then (if b.b0 then 598 else 600) else (if b.b0 then 728 else 215))) else (if b.b2 then (if b.b1 then (if b.b0 then 25 else 26) else (if b.b0 then 154 else 602)) else (if b.b1 then (if b.b0 then 468 else 651) else (if b.b0 then 459 else 458)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 74 else 75) else (if b.b0 then 267 else 84)) else (if b.b1 then (if b.b0 then 599 else 344) else (if b.b0 then 216 else 214))) else (if b.b2 then (if b.b1 then (if b.b0 then 218 else 538) else (if b.b0 then 410 else 409)) else (if b.b1 then (if b.b0 then 467 else 649) else (if b.b0 then 457 else 456))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 76 else 77) else (if b.b0 then 85 else 405)) else (if b.b1 then (if b.b0 then 338 else 327) else (if b.b0 then 337 else 325))) else (if b.b2 then (if b.b1 then (if b.b0 then 404 else 715) else (if b.b0 then 403 else 713)) else (if b.b1 then (if b.b0 then 400 else 399) else (if b.b0 then 451 else 450)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 78 else 398) else (if b.b0 then 397 else 396)) else (if b.b1 then (if b.b0 then 391 else 326) else (if b.b0 then 389 else 324))) else (if b.b2 then (if b.b1 then (if b.b0 then 395 else 394) else (if b.b0 then 393 else 392)) else (if b.b1 then (if b.b0 then 387 else 386) else (if b.b0 then 385 else 384))))))) else (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 27 else 28) else (if b.b0 then 29 else 30)) else (if b.b1 then (if b.b0 then 716 else 725) else (if b.b0 then 718 else 205))) else (if b.b2 then (if b.b1 then (if b.b0 then 332 else 341) else (if b.b0 then 334 else 589)) else (if b.b1 then (if b.b0 then 31 else 286) else (if b.b0 then 32 else 285)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 93 else 94) else (if b.b0 then 160 else 159)) else (if b.b1 then (if b.b0 then 717 else 213) else (if b.b0 then 206 else 204))) else (if b.b2 then (if b.b1 then (if b.b0 then 333 else 597) else (if b.b0 then 590 else 588)) else (if b.b1 then (if b.b0 then 158 else 156) else (if b.b0 then 157 else 155))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 652 else 661) else (if b.b0 then 653 else 149)) else (if b.b1 then (if b.b0 then 148 else 147) else (if b.b0 then 203 else 201))) else (if b.b2 then (if b.b1 then (if b.b0 then 146 else 145) else (if b.b0 then 583 else 581)) else (if b.b1 then (if b.b0 then 144 else 259) else (if b.b0 then 143 else 258)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 654 else 141) else (if b.b0 then 142 else 140)) else (if b.b1 then (if b.b0 then 139 else 137) else (if b.b0 then 138 else 136))) else (if b.b2 then (if b.b1 then (if b.b0 then 135 else 133) else (if b.b0 then 134 else 132)) else (if b.b1 then (if b.b0 then 131 else 129) else (if b.b0 then 130 else 128)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 268 else 277) else (if b.b0 then 269 else 533)) else (if b.b1 then (if b.b0 then 210 else 209) else (if b.b0 then 199 else 197))) else (if b.b2 then (if b.b1 then (if b.b0 then 532 else 531) else (if b.b0 then 587 else 585)) else (if b.b1 then (if b.b0 then 528 else 643) else (if b.b0 then 527 else 642)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 270 else 525) else (if b.b0 then 526 else 524)) else (if b.b1 then (if b.b0 then 519 else 517) else (if b.b0 then 198 else 196))) else (if b.b2 then (if b.b1 then (if b.b0 then 523 else 521) else (if b.b0 then 522 else 520)) else (if b.b1 then (if b.b0 then 515 else 513) else (if b.b0 then 514 else 512))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 95 else 350) else (if b.b0 then 222 else 220)) else (if b.b1 then (if b.b0 then 208 else 323) else (if b.b0 then 195 else 193))) else (if b.b2 then (if b.b1 then (if b.b0 then 592 else 707) else (if b.b0 then 579 else 577)) else (if b.b1 then (if b.b0 then 33 else 34) else (if b.b0 then 162 else 35)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 96 else 349) else (if b.b0 then 221 else 219)) else (if b.b1 then (if b.b0 then 207 else 322) else (if b.b0 then 194 else 192))) else (if b.b2 then (if b.b1 then (if b.b0 then 591 else 706) else (if b.b0 then 578 else 576)) else (if b.b1 then (if b.b0 then 226 else 99) else (if b.b0 then 291 else 0))))))))))
private def splitWit_32 (b : Mask10) : Nat := (if b.b9 then (if b.b8 then (if b.b7 then (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 4096) else (if b.b0 then 3904 else 3907)) else (if b.b1 then (if b.b0 then 3264 else 3267) else (if b.b0 then 3395 else 3277))) else (if b.b2 then (if b.b1 then (if b.b0 then 576 else 579) else (if b.b0 then 707 else 589)) else (if b.b1 then (if b.b0 then 1347 else 973) else (if b.b0 then 1101 else 208)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 3840 else 3843) else (if b.b0 then 3971 else 3846)) else (if b.b1 then (if b.b0 then 3265 else 3268) else (if b.b0 then 3396 else 3847))) else (if b.b2 then (if b.b1 then (if b.b0 then 577 else 580) else (if b.b0 then 708 else 5383)) else (if b.b1 then (if b.b0 then 3842 else 3845) else (if b.b0 then 3973 else 3848))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 3200 else 3203) else (if b.b0 then 3201 else 3204)) else (if b.b1 then (if b.b0 then 3587 else 3206) else (if b.b0 then 3588 else 3207))) else (if b.b2 then (if b.b1 then (if b.b0 then 961 else 964) else (if b.b0 then 3202 else 3205)) else (if b.b1 then (if b.b0 then 1348 else 4743) else (if b.b0 then 3589 else 3208)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 3331 else 3213) else (if b.b0 then 3332 else 3911)) else (if b.b1 then (if b.b0 then 3652 else 3271) else (if b.b0 then 6156 else 6152))) else (if b.b2 then (if b.b1 then (if b.b0 then 578 else 581) else (if b.b0 then 714 else 590)) else (if b.b1 then (if b.b0 then 1354 else 974) else (if b.b0 then 7243 else 6215)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 512 else 515) else (if b.b0 then 513 else 516)) else (if b.b1 then (if b.b0 then 897 else 900) else (if b.b0 then 514 else 517))) else (if b.b2 then (if b.b1 then (if b.b0 then 2051 else 518) else (if b.b0 then 2052 else 519)) else (if b.b1 then (if b.b0 then 2436 else 903) else (if b.b0 then 2053 else 520)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 643 else 525) else (if b.b0 then 644 else 5447)) else (if b.b1 then (if b.b0 then 3266 else 3269) else (if b.b0 then 650 else 526))) else (if b.b2 then (if b.b1 then (if b.b0 then 2116 else 583) else (if b.b0 then 1164 else 1160)) else (if b.b1 then (if b.b0 then 6346 else 4814) else (if b.b0 then 4555 else 1223))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 1283 else 909) else (if b.b0 then 3906 else 3909)) else (if b.b1 then (if b.b0 then 1284 else 4807) else (if b.b0 then 1290 else 910))) else (if b.b2 then (if b.b1 then (if b.b0 then 2500 else 967) else (if b.b0 then 6282 else 4750)) else (if b.b1 then (if b.b0 then 268 else 264) else (if b.b0 then 4171 else 327)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 1037 else 144) else (if b.b0 then 4037 else 3912)) else (if b.b1 then (if b.b0 then 3653 else 3272) else (if b.b0 then 7179 else 6151))) else (if b.b2 then (if b.b1 then (if b.b0 then 2117 else 584) else (if b.b0 then 4491 else 1159)) else (if b.b1 then (if b.b0 then 4107 else 263) else (if b.b0 then 4105 else 262))))))) else (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 3072 else 3073) else (if b.b0 then 3075 else 3076)) else (if b.b1 then (if b.b0 then 3459 else 3460) else (if b.b0 then 3078 else 3079))) else (if b.b2 then (if b.b1 then (if b.b0 then 1089 else 3074) else (if b.b0 then 1092 else 3077)) else (if b.b1 then (if b.b0 then 1476 else 3461) else (if b.b0 then 4615 else 3080)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 3139 else 3140) else (if b.b0 then 3085 else 4103)) else (if b.b1 then (if b.b0 then 3780 else 6284) else (if b.b0 then 3399 else 6280))) else (if b.b2 then (if b.b1 then (if b.b0 then 706 else 586) else (if b.b0 then 709 else 718)) else (if b.b1 then (if b.b0 then 1482 else 7115) else (if b.b0 then 1102 else 6407))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 3523 else 3524) else (if b.b0 then 3716 else 6348)) else (if b.b1 then (if b.b0 then 3469 else 4487) else (if b.b0 then 4295 else 6920))) else (if b.b2 then (if b.b1 then (if b.b0 then 1346 else 970) else (if b.b0 then 1098 else 6731)) else (if b.b1 then (if b.b0 then 1349 else 1358) else (if b.b0 then 1486 else 7303)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 3142 else 3143) else (if b.b0 then 3335 else 6344)) else (if b.b1 then (if b.b0 then 4231 else 6984) else (if b.b0 then 7176 else 3088))) else (if b.b2 then (if b.b1 then (if b.b0 then 585 else 587) else (if b.b0 then 715 else 6725)) else (if b.b1 then (if b.b0 then 1355 else 7109) else (if b.b0 then 7237 else 1741)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 1025 else 3138) else (if b.b0 then 642 else 522)) else (if b.b1 then (if b.b0 then 1282 else 906) else (if b.b0 then 521 else 523))) else (if b.b2 then (if b.b1 then (if b.b0 then 6146 else 3081) else (if b.b0 then 2058 else 3083)) else (if b.b1 then (if b.b0 then 2442 else 3467) else (if b.b0 then 2059 else 524)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 1028 else 3141) else (if b.b0 then 645 else 654)) else (if b.b1 then (if b.b0 then 1034 else 6667) else (if b.b0 then 651 else 6661))) else (if b.b2 then (if b.b1 then (if b.b0 then 2122 else 3147) else (if b.b0 then 2699 else 2693)) else (if b.b1 then (if b.b0 then 335 else 6794) else (if b.b0 then 2762 else 2756))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 1412 else 3525) else (if b.b0 then 1418 else 7051)) else (if b.b1 then (if b.b0 then 1285 else 1294) else (if b.b0 then 1291 else 7045))) else (if b.b2 then (if b.b1 then (if b.b0 then 2506 else 3531) else (if b.b0 then 271 else 6858)) else (if b.b1 then (if b.b0 then 1803 else 1797) else (if b.b0 then 1866 else 1860)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 4679 else 3144) else (if b.b0 then 1038 else 6471)) else (if b.b1 then (if b.b0 then 1422 else 7367) else (if b.b0 then 7173 else 1677))) else (if b.b2 then (if b.b1 then (if b.b0 then 2123 else 588) else (if b.b0 then 2698 else 2692)) else (if b.b1 then (if b.b0 then 1802 else 1796) else (if b.b0 then 7170 else 1795)))))))) else (if b.b7 then (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 384 else 385) else (if b.b0 then 387 else 388)) else (if b.b1 then (if b.b0 then 769 else 386) else (if b.b0 then 772 else 389))) else (if b.b2 then (if b.b1 then (if b.b0 then 1923 else 1924) else (if b.b0 then 390 else 391)) else (if b.b1 then (if b.b0 then 2308 else 1925) else (if b.b0 then 775 else 392)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 451 else 452) else (if b.b0 then 397 else 5639)) else (if b.b1 then (if b.b0 then 3394 else 458) else (if b.b0 then 3397 else 398))) else (if b.b2 then (if b.b1 then (if b.b0 then 2244 else 1292) else (if b.b0 then 711 else 1288)) else (if b.b1 then (if b.b0 then 6474 else 4427) else (if b.b0 then 4942 else 1415))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 833 else 450) else (if b.b0 then 3330 else 394)) else (if b.b1 then (if b.b0 then 1154 else 393) else (if b.b0 then 778 else 395))) else (if b.b2 then (if b.b1 then (if b.b0 then 6274 else 1930) else (if b.b0 then 3209 else 3211)) else (if b.b1 then (if b.b0 then 2314 else 1931) else (if b.b0 then 3595 else 396)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 836 else 453) else (if b.b0 then 3333 else 462)) else (if b.b1 then (if b.b0 then 842 else 459) else (if b.b0 then 6539 else 6533))) else (if b.b2 then (if b.b1 then (if b.b0 then 2250 else 2827) else (if b.b0 then 3339 else 2821)) else (if b.b1 then (if b.b0 then 207 else 2954) else (if b.b0 then 6602 else 2948)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 1987 else 1988) else (if b.b0 then 2180 else 1356)) else (if b.b1 then (if b.b0 then 6338 else 1994) else (if b.b0 then 2186 else 2891))) else (if b.b2 then (if b.b1 then (if b.b0 then 1933 else 7175) else (if b.b0 then 6983 else 4232)) else (if b.b1 then (if b.b0 then 6341 else 334) else (if b.b0 then 206 else 5767)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 454 else 455) else (if b.b0 then 647 else 1352)) else (if b.b1 then (if b.b0 then 3273 else 3275) else (if b.b0 then 3403 else 2885))) else (if b.b2 then (if b.b1 then (if b.b0 then 6919 else 4296) else (if b.b0 then 4488 else 400)) else (if b.b1 then (if b.b0 then 6347 else 4421) else (if b.b0 then 4549 else 205))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 2372 else 1989) else (if b.b0 then 6410 else 4363)) else (if b.b1 then (if b.b0 then 2378 else 1995) else (if b.b0 then 143 else 3018))) else (if b.b2 then (if b.b1 then (if b.b0 then 6277 else 270) else (if b.b0 then 6283 else 4357)) else (if b.b1 then (if b.b0 then 267 else 261) else (if b.b0 then 330 else 324)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 839 else 456) else (if b.b0 then 4878 else 1479)) else (if b.b1 then (if b.b0 then 3659 else 460) else (if b.b0 then 6538 else 3012))) else (if b.b2 then (if b.b1 then (if b.b0 then 142 else 5831) else (if b.b0 then 4485 else 141)) else (if b.b1 then (if b.b0 then 266 else 260) else (if b.b0 then 4482 else 259))))))) else (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 1155 else 4098) else (if b.b0 then 781 else 4101)) else (if b.b1 then (if b.b0 then 1156 else 1162) else (if b.b0 then 4935 else 782))) else (if b.b2 then (if b.b1 then (if b.b0 then 2628 else 6154) else (if b.b0 then 1095 else 4622)) else (if b.b1 then (if b.b0 then 76 else 4043) else (if b.b0 then 72 else 199)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 845 else 4165) else (if b.b0 then 16 else 4104)) else (if b.b1 then (if b.b0 then 3781 else 6987) else (if b.b0 then 3400 else 6279))) else (if b.b2 then (if b.b1 then (if b.b0 then 2245 else 4299) else (if b.b0 then 712 else 1287)) else (if b.b1 then (if b.b0 then 3915 else 3913) else (if b.b0 then 71 else 70))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 1220 else 1226) else (if b.b0 then 3717 else 6923)) else (if b.b1 then (if b.b0 then 1157 else 1163) else (if b.b0 then 1166 else 6917))) else (if b.b2 then (if b.b1 then (if b.b0 then 2634 else 79) else (if b.b0 then 3723 else 6730)) else (if b.b1 then (if b.b0 then 1611 else 1738) else (if b.b0 then 1605 else 1732)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 4871 else 846) else (if b.b0 then 3336 else 6343)) else (if b.b1 then (if b.b0 then 1230 else 6981) else (if b.b0 then 7559 else 1549))) else (if b.b2 then (if b.b1 then (if b.b0 then 2251 else 2826) else (if b.b0 then 716 else 2820)) else (if b.b1 then (if b.b0 then 1610 else 6978) else (if b.b0 then 1604 else 1603)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 2564 else 6218) else (if b.b0 then 2181 else 4235)) else (if b.b1 then (if b.b0 then 2570 else 15) else (if b.b0 then 2187 else 2890))) else (if b.b2 then (if b.b1 then (if b.b0 then 6149 else 6155) else (if b.b0 then 78 else 4229)) else (if b.b1 then (if b.b0 then 75 else 202) else (if b.b0 then 69 else 196)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 1031 else 4686) else (if b.b0 then 648 else 1351)) else (if b.b1 then (if b.b0 then 3787 else 6666) else (if b.b0 then 652 else 2884))) else (if b.b2 then (if b.b1 then (if b.b0 then 14 else 4293) else (if b.b0 then 6023 else 13)) else (if b.b1 then (if b.b0 then 74 else 4290) else (if b.b0 then 68 else 67))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 12 else 3979) else (if b.b0 then 3851 else 3849)) else (if b.b1 then (if b.b0 then 1547 else 1674) else (if b.b0 then 1546 else 6914))) else (if b.b2 then (if b.b1 then (if b.b0 then 11 else 138) else (if b.b0 then 10 else 4226)) else (if b.b1 then (if b.b0 then 9 else 258) else (if b.b0 then 66 else 193)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 8 else 135) else (if b.b0 then 7 else 6)) else (if b.b1 then (if b.b0 then 1541 else 1668) else (if b.b0 then 1540 else 1539))) else (if b.b2 then (if b.b1 then (if b.b0 then 5 else 132) else (if b.b0 then 4 else 3)) else (if b.b1 then (if b.b0 then 2 else 129) else (if b.b0 then 1 else 0))))))))) else (if b.b8 then (if b.b7 then (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 0 else 1) else (if b.b0 then 129 else 2)) else (if b.b1 then (if b.b0 then 3 else 4) else (if b.b0 then 132 else 5))) else (if b.b2 then (if b.b1 then (if b.b0 then 1539 else 1540) else (if b.b0 then 1668 else 1541)) else (if b.b1 then (if b.b0 then 6 else 7) else (if b.b0 then 135 else 8)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 193 else 66) else (if b.b0 then 258 else 9)) else (if b.b1 then (if b.b0 then 4226 else 10) else (if b.b0 then 138 else 11))) else (if b.b2 then (if b.b1 then (if b.b0 then 6914 else 1546) else (if b.b0 then 1674 else 1547)) else (if b.b1 then (if b.b0 then 3849 else 3851) else (if b.b0 then 3979 else 12))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 67 else 68) else (if b.b0 then 4290 else 74)) else (if b.b1 then (if b.b0 then 13 else 6023) else (if b.b0 then 4293 else 14))) else (if b.b2 then (if b.b1 then (if b.b0 then 2884 else 652) else (if b.b0 then 6666 else 3787)) else (if b.b1 then (if b.b0 then 1351 else 648) else (if b.b0 then 4686 else 1031)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 196 else 69) else (if b.b0 then 202 else 75)) else (if b.b1 then (if b.b0 then 4229 else 78) else (if b.b0 then 6155 else 6149))) else (if b.b2 then (if b.b1 then (if b.b0 then 2890 else 2187) else (if b.b0 then 15 else 2570)) else (if b.b1 then (if b.b0 then 4235 else 2181) else (if b.b0 then 6218 else 2564)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 1603 else 1604) else (if b.b0 then 6978 else 1610)) else (if b.b1 then (if b.b0 then 2820 else 716) else (if b.b0 then 2826 else 2251))) else (if b.b2 then (if b.b1 then (if b.b0 then 1549 else 7559) else (if b.b0 then 6981 else 1230)) else (if b.b1 then (if b.b0 then 6343 else 3336) else (if b.b0 then 846 else 4871)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 1732 else 1605) else (if b.b0 then 1738 else 1611)) else (if b.b1 then (if b.b0 then 6730 else 3723) else (if b.b0 then 79 else 2634))) else (if b.b2 then (if b.b1 then (if b.b0 then 6917 else 1166) else (if b.b0 then 1163 else 1157)) else (if b.b1 then (if b.b0 then 6923 else 3717) else (if b.b0 then 1226 else 1220))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 70 else 71) else (if b.b0 then 3913 else 3915)) else (if b.b1 then (if b.b0 then 1287 else 712) else (if b.b0 then 4299 else 2245))) else (if b.b2 then (if b.b1 then (if b.b0 then 6279 else 3400) else (if b.b0 then 6987 else 3781)) else (if b.b1 then (if b.b0 then 4104 else 16) else (if b.b0 then 4165 else 845)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 199 else 72) else (if b.b0 then 4043 else 76)) else (if b.b1 then (if b.b0 then 4622 else 1095) else (if b.b0 then 6154 else 2628))) else (if b.b2 then (if b.b1 then (if b.b0 then 782 else 4935) else (if b.b0 then 1162 else 1156)) else (if b.b1 then (if b.b0 then 4101 else 781) else (if b.b0 then 4098 else 1155))))))) else (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 259 else 4482) else (if b.b0 then 260 else 266)) else (if b.b1 then (if b.b0 then 141 else 4485) else (if b.b0 then 5831 else 142))) else (if b.b2 then (if b.b1 then (if b.b0 then 3012 else 6538) else (if b.b0 then 460 else 3659)) else (if b.b1 then (if b.b0 then 1479 else 4878) else (if b.b0 then 456 else 839)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 324 else 330) else (if b.b0 then 261 else 267)) else (if b.b1 then (if b.b0 then 4357 else 6283) else (if b.b0 then 270 else 6277))) else (if b.b2 then (if b.b1 then (if b.b0 then 3018 else 143) else (if b.b0 then 1995 else 2378)) else (if b.b1 then (if b.b0 then 4363 else 6410) else (if b.b0 then 1989 else 2372))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 205 else 4549) else (if b.b0 then 4421 else 6347)) else (if b.b1 then (if b.b0 then 400 else 4488) else (if b.b0 then 4296 else 6919))) else (if b.b2 then (if b.b1 then (if b.b0 then 2885 else 3403) else (if b.b0 then 3275 else 3273)) else (if b.b1 then (if b.b0 then 1352 else 647) else (if b.b0 then 455 else 454)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 5767 else 206) else (if b.b0 then 334 else 6341)) else (if b.b1 then (if b.b0 then 4232 else 6983) else (if b.b0 then 7175 else 1933))) else (if b.b2 then (if b.b1 then (if b.b0 then 2891 else 2186) else (if b.b0 then 1994 else 6338)) else (if b.b1 then (if b.b0 then 1356 else 2180) else (if b.b0 then 1988 else 1987)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 2948 else 6602) else (if b.b0 then 2954 else 207)) else (if b.b1 then (if b.b0 then 2821 else 3339) else (if b.b0 then 2827 else 2250))) else (if b.b2 then (if b.b1 then (if b.b0 then 6533 else 6539) else (if b.b0 then 459 else 842)) else (if b.b1 then (if b.b0 then 462 else 3333) else (if b.b0 then 453 else 836)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 396 else 3595) else (if b.b0 then 1931 else 2314)) else (if b.b1 then (if b.b0 then 3211 else 3209) else (if b.b0 then 1930 else 6274))) else (if b.b2 then (if b.b1 then (if b.b0 then 395 else 778) else (if b.b0 then 393 else 1154)) else (if b.b1 then (if b.b0 then 394 else 3330) else (if b.b0 then 450 else 833))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 1415 else 4942) else (if b.b0 then 4427 else 6474)) else (if b.b1 then (if b.b0 then 1288 else 711) else (if b.b0 then 1292 else 2244))) else (if b.b2 then (if b.b1 then (if b.b0 then 398 else 3397) else (if b.b0 then 458 else 3394)) else (if b.b1 then (if b.b0 then 5639 else 397) else (if b.b0 then 452 else 451)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 392 else 775) else (if b.b0 then 1925 else 2308)) else (if b.b1 then (if b.b0 then 391 else 390) else (if b.b0 then 1924 else 1923))) else (if b.b2 then (if b.b1 then (if b.b0 then 389 else 772) else (if b.b0 then 386 else 769)) else (if b.b1 then (if b.b0 then 388 else 387) else (if b.b0 then 385 else 384)))))))) else (if b.b7 then (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 1795 else 7170) else (if b.b0 then 1796 else 1802)) else (if b.b1 then (if b.b0 then 2692 else 2698) else (if b.b0 then 588 else 2123))) else (if b.b2 then (if b.b1 then (if b.b0 then 1677 else 7173) else (if b.b0 then 7367 else 1422)) else (if b.b1 then (if b.b0 then 6471 else 1038) else (if b.b0 then 3144 else 4679)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 1860 else 1866) else (if b.b0 then 1797 else 1803)) else (if b.b1 then (if b.b0 then 6858 else 271) else (if b.b0 then 3531 else 2506))) else (if b.b2 then (if b.b1 then (if b.b0 then 7045 else 1291) else (if b.b0 then 1294 else 1285)) else (if b.b1 then (if b.b0 then 7051 else 1418) else (if b.b0 then 3525 else 1412))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 2756 else 2762) else (if b.b0 then 6794 else 335)) else (if b.b1 then (if b.b0 then 2693 else 2699) else (if b.b0 then 3147 else 2122))) else (if b.b2 then (if b.b1 then (if b.b0 then 6661 else 651) else (if b.b0 then 6667 else 1034)) else (if b.b1 then (if b.b0 then 654 else 645) else (if b.b0 then 3141 else 1028)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 524 else 2059) else (if b.b0 then 3467 else 2442)) else (if b.b1 then (if b.b0 then 3083 else 2058) else (if b.b0 then 3081 else 6146))) else (if b.b2 then (if b.b1 then (if b.b0 then 523 else 521) else (if b.b0 then 906 else 1282)) else (if b.b1 then (if b.b0 then 522 else 642) else (if b.b0 then 3138 else 1025)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 1741 else 7237) else (if b.b0 then 7109 else 1355)) else (if b.b1 then (if b.b0 then 6725 else 715) else (if b.b0 then 587 else 585))) else (if b.b2 then (if b.b1 then (if b.b0 then 3088 else 7176) else (if b.b0 then 6984 else 4231)) else (if b.b1 then (if b.b0 then 6344 else 3335) else (if b.b0 then 3143 else 3142)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 7303 else 1486) else (if b.b0 then 1358 else 1349)) else (if b.b1 then (if b.b0 then 6731 else 1098) else (if b.b0 then 970 else 1346))) else (if b.b2 then (if b.b1 then (if b.b0 then 6920 else 4295) else (if b.b0 then 4487 else 3469)) else (if b.b1 then (if b.b0 then 6348 else 3716) else (if b.b0 then 3524 else 3523))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 6407 else 1102) else (if b.b0 then 7115 else 1482)) else (if b.b1 then (if b.b0 then 718 else 709) else (if b.b0 then 586 else 706))) else (if b.b2 then (if b.b1 then (if b.b0 then 6280 else 3399) else (if b.b0 then 6284 else 3780)) else (if b.b1 then (if b.b0 then 4103 else 3085) else (if b.b0 then 3140 else 3139)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 3080 else 4615) else (if b.b0 then 3461 else 1476)) else (if b.b1 then (if b.b0 then 3077 else 1092) else (if b.b0 then 3074 else 1089))) else (if b.b2 then (if b.b1 then (if b.b0 then 3079 else 3078) else (if b.b0 then 3460 else 3459)) else (if b.b1 then (if b.b0 then 3076 else 3075) else (if b.b0 then 3073 else 3072))))))) else (if b.b6 then (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 262 else 4105) else (if b.b0 then 263 else 4107)) else (if b.b1 then (if b.b0 then 1159 else 4491) else (if b.b0 then 584 else 2117))) else (if b.b2 then (if b.b1 then (if b.b0 then 6151 else 7179) else (if b.b0 then 3272 else 3653)) else (if b.b1 then (if b.b0 then 3912 else 4037) else (if b.b0 then 144 else 1037)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 327 else 4171) else (if b.b0 then 264 else 268)) else (if b.b1 then (if b.b0 then 4750 else 6282) else (if b.b0 then 967 else 2500))) else (if b.b2 then (if b.b1 then (if b.b0 then 910 else 1290) else (if b.b0 then 4807 else 1284)) else (if b.b1 then (if b.b0 then 3909 else 3906) else (if b.b0 then 909 else 1283))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 1223 else 4555) else (if b.b0 then 4814 else 6346)) else (if b.b1 then (if b.b0 then 1160 else 1164) else (if b.b0 then 583 else 2116))) else (if b.b2 then (if b.b1 then (if b.b0 then 526 else 650) else (if b.b0 then 3269 else 3266)) else (if b.b1 then (if b.b0 then 5447 else 644) else (if b.b0 then 525 else 643)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 520 else 2053) else (if b.b0 then 903 else 2436)) else (if b.b1 then (if b.b0 then 519 else 2052) else (if b.b0 then 518 else 2051))) else (if b.b2 then (if b.b1 then (if b.b0 then 517 else 514) else (if b.b0 then 900 else 897)) else (if b.b1 then (if b.b0 then 516 else 513) else (if b.b0 then 515 else 512)))))) else (if b.b5 then (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 6215 else 7243) else (if b.b0 then 974 else 1354)) else (if b.b1 then (if b.b0 then 590 else 714) else (if b.b0 then 581 else 578))) else (if b.b2 then (if b.b1 then (if b.b0 then 6152 else 6156) else (if b.b0 then 3271 else 3652)) else (if b.b1 then (if b.b0 then 3911 else 3332) else (if b.b0 then 3213 else 3331)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 3208 else 3589) else (if b.b0 then 4743 else 1348)) else (if b.b1 then (if b.b0 then 3205 else 3202) else (if b.b0 then 964 else 961))) else (if b.b2 then (if b.b1 then (if b.b0 then 3207 else 3588) else (if b.b0 then 3206 else 3587)) else (if b.b1 then (if b.b0 then 3204 else 3201) else (if b.b0 then 3203 else 3200))))) else (if b.b4 then (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 3848 else 3973) else (if b.b0 then 3845 else 3842)) else (if b.b1 then (if b.b0 then 5383 else 708) else (if b.b0 then 580 else 577))) else (if b.b2 then (if b.b1 then (if b.b0 then 3847 else 3396) else (if b.b0 then 3268 else 3265)) else (if b.b1 then (if b.b0 then 3846 else 3971) else (if b.b0 then 3843 else 3840)))) else (if b.b3 then (if b.b2 then (if b.b1 then (if b.b0 then 208 else 1101) else (if b.b0 then 973 else 1347)) else (if b.b1 then (if b.b0 then 589 else 707) else (if b.b0 then 579 else 576))) else (if b.b2 then (if b.b1 then (if b.b0 then 3277 else 3395) else (if b.b0 then 3267 else 3264)) else (if b.b1 then (if b.b0 then 3907 else 3904) else (if b.b0 then 4096 else 0))))))))))
private def splitWit (o : Nat) (b : Mask10) : Nat := (if o <= 16 then (if o <= 8 then (if o <= 4 then (if o <= 2 then (if o <= 1 then (if o <= 0 then splitWit_0 b else splitWit_1 b) else splitWit_2 b) else (if o <= 3 then splitWit_3 b else splitWit_4 b)) else (if o <= 6 then (if o <= 5 then splitWit_5 b else splitWit_6 b) else (if o <= 7 then splitWit_7 b else splitWit_8 b))) else (if o <= 12 then (if o <= 10 then (if o <= 9 then splitWit_9 b else splitWit_10 b) else (if o <= 11 then splitWit_11 b else splitWit_12 b)) else (if o <= 14 then (if o <= 13 then splitWit_13 b else splitWit_14 b) else (if o <= 15 then splitWit_15 b else splitWit_16 b)))) else (if o <= 24 then (if o <= 20 then (if o <= 18 then (if o <= 17 then splitWit_17 b else splitWit_18 b) else (if o <= 19 then splitWit_19 b else splitWit_20 b)) else (if o <= 22 then (if o <= 21 then splitWit_21 b else splitWit_22 b) else (if o <= 23 then splitWit_23 b else splitWit_24 b))) else (if o <= 28 then (if o <= 26 then (if o <= 25 then splitWit_25 b else splitWit_26 b) else (if o <= 27 then splitWit_27 b else splitWit_28 b)) else (if o <= 30 then (if o <= 29 then splitWit_29 b else splitWit_30 b) else (if o <= 31 then splitWit_31 b else splitWit_32 b)))))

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

private theorem splits_cov_0 : checkSplitsCover 0 = true := rfl
private theorem splits_cov_1 : checkSplitsCover 1 = true := rfl
private theorem splits_cov_2 : checkSplitsCover 2 = true := rfl
private theorem splits_cov_3 : checkSplitsCover 3 = true := rfl
private theorem splits_cov_4 : checkSplitsCover 4 = true := rfl
private theorem splits_cov_5 : checkSplitsCover 5 = true := rfl
private theorem splits_cov_6 : checkSplitsCover 6 = true := rfl
private theorem splits_cov_7 : checkSplitsCover 7 = true := rfl
private theorem splits_cov_8 : checkSplitsCover 8 = true := rfl
private theorem splits_cov_9 : checkSplitsCover 9 = true := rfl
private theorem splits_cov_10 : checkSplitsCover 10 = true := rfl
private theorem splits_cov_11 : checkSplitsCover 11 = true := rfl
private theorem splits_cov_12 : checkSplitsCover 12 = true := rfl
private theorem splits_cov_13 : checkSplitsCover 13 = true := rfl
private theorem splits_cov_14 : checkSplitsCover 14 = true := rfl
private theorem splits_cov_15 : checkSplitsCover 15 = true := rfl
private theorem splits_cov_16 : checkSplitsCover 16 = true := rfl
private theorem splits_cov_17 : checkSplitsCover 17 = true := rfl
private theorem splits_cov_18 : checkSplitsCover 18 = true := rfl
private theorem splits_cov_19 : checkSplitsCover 19 = true := rfl
private theorem splits_cov_20 : checkSplitsCover 20 = true := rfl
private theorem splits_cov_21 : checkSplitsCover 21 = true := rfl
private theorem splits_cov_22 : checkSplitsCover 22 = true := rfl
private theorem splits_cov_23 : checkSplitsCover 23 = true := rfl
private theorem splits_cov_24 : checkSplitsCover 24 = true := rfl
private theorem splits_cov_25 : checkSplitsCover 25 = true := rfl
private theorem splits_cov_26 : checkSplitsCover 26 = true := rfl
private theorem splits_cov_27 : checkSplitsCover 27 = true := rfl
private theorem splits_cov_28 : checkSplitsCover 28 = true := rfl
private theorem splits_cov_29 : checkSplitsCover 29 = true := rfl
private theorem splits_cov_30 : checkSplitsCover 30 = true := rfl
private theorem splits_cov_31 : checkSplitsCover 31 = true := rfl
private theorem splits_cov_32 : checkSplitsCover 32 = true := rfl
private theorem splits_cover_all (o : Fin 33) : checkSplitsCover o.val = true := by
  fin_cases o
  · exact splits_cov_0
  · exact splits_cov_1
  · exact splits_cov_2
  · exact splits_cov_3
  · exact splits_cov_4
  · exact splits_cov_5
  · exact splits_cov_6
  · exact splits_cov_7
  · exact splits_cov_8
  · exact splits_cov_9
  · exact splits_cov_10
  · exact splits_cov_11
  · exact splits_cov_12
  · exact splits_cov_13
  · exact splits_cov_14
  · exact splits_cov_15
  · exact splits_cov_16
  · exact splits_cov_17
  · exact splits_cov_18
  · exact splits_cov_19
  · exact splits_cov_20
  · exact splits_cov_21
  · exact splits_cov_22
  · exact splits_cov_23
  · exact splits_cov_24
  · exact splits_cov_25
  · exact splits_cov_26
  · exact splits_cov_27
  · exact splits_cov_28
  · exact splits_cov_29
  · exact splits_cov_30
  · exact splits_cov_31
  · exact splits_cov_32

private def uTbl_1 (o : Nat) : List Mask15 := (if o <= 16 then (if o <= 8 then (if o <= 4 then (if o <= 2 then (if o <= 1 then (if o <= 0 then [⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨F,F,F,F,F,F,T,T,T,T,T,T,T,T,T⟩] else [⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨F,F,F,F,F,F,F,F,F,F,T,T,T,T,T⟩]) else [⟨F,T,F,T,F,T,T,F,T,T,T,T,T,T,T⟩]) else (if o <= 3 then [⟨F,F,F,F,F,F,F,F,F,F,T,T,T,T,T⟩] else [⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩])) else (if o <= 6 then (if o <= 5 then [⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩] else [⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩]) else (if o <= 7 then [⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩] else []))) else (if o <= 12 then (if o <= 10 then (if o <= 9 then [] else []) else (if o <= 11 then [⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩] else [⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩])) else (if o <= 14 then (if o <= 13 then [] else []) else (if o <= 15 then [] else [])))) else (if o <= 24 then (if o <= 20 then (if o <= 18 then (if o <= 17 then [] else []) else (if o <= 19 then [⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩] else [])) else (if o <= 22 then (if o <= 21 then [] else []) else (if o <= 23 then [] else []))) else (if o <= 28 then (if o <= 26 then (if o <= 25 then [] else []) else (if o <= 27 then [] else [])) else (if o <= 30 then (if o <= 29 then [] else []) else (if o <= 31 then [] else [])))))
private def uTbl_2 (o : Nat) : List Mask15 := (if o <= 16 then (if o <= 8 then (if o <= 4 then (if o <= 2 then (if o <= 1 then (if o <= 0 then [⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,F,F,F,F,F,F,F,T,T,T,F,F⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else [⟨T,T,T,F,F,F,F,F,F,F,T,T,T,F,F⟩,⟨T,F,F,T,T,F,F,F,F,F,T,T,F,T,F⟩,⟨T,F,F,F,F,F,T,T,F,F,T,T,F,F,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,T,T,T,T⟩]) else (if o <= 3 then [⟨T,T,T,F,F,F,F,F,F,F,T,T,T,T,T⟩,⟨T,F,F,T,T,F,F,F,F,F,T,T,T,T,T⟩,⟨F,T,F,T,F,T,F,F,F,F,T,T,T,T,T⟩,⟨T,F,F,F,F,F,T,T,F,F,T,T,T,T,T⟩,⟨F,T,F,F,F,F,T,F,T,F,T,T,T,T,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,T,T,T,T⟩] else [⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 6 then (if o <= 5 then [⟨T,T,T,T,T,T,T,T,T,F,F,F,F,F,F⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,F,T,F⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,F,F,T⟩,⟨T,F,F,T,T,F,T,T,F,F,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩] else [⟨T,T,T,F,F,F,T,T,T,F,T,T,F,F,T⟩,⟨T,F,F,T,T,F,T,T,F,F,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩]) else (if o <= 7 then [⟨T,F,F,T,T,F,T,F,F,T,T,T,F,T,T⟩,⟨T,F,F,T,F,F,T,T,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,F,F,F,F,T,F⟩,⟨T,F,F,T,T,F,F,F,F,F,T,T,F,T,F⟩,⟨F,T,F,T,F,T,F,F,F,F,T,F,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,F,F,F,F,F,T⟩,⟨T,F,F,F,F,F,T,T,F,F,T,T,F,F,T⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,F,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,F,T,T⟩,⟨F,F,F,F,F,F,F,F,F,F,T,T,F,T,T⟩,⟨F,F,F,F,F,F,F,F,F,F,T,F,T,T,T⟩]))) else (if o <= 12 then (if o <= 10 then (if o <= 9 then [⟨T,T,T,F,F,F,T,T,T,F,F,F,F,F,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,F,T,T⟩,⟨T,F,F,T,T,F,T,T,T,F,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,T,T,F,T,F,T,T,T⟩] else [⟨T,F,F,T,T,F,F,F,F,F,T,T,F,T,T⟩,⟨T,F,F,F,F,F,T,T,F,F,T,T,F,T,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,F,F,F,F,T,F,T,T,T⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,T,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,T,T,T⟩]) else (if o <= 11 then [⟨T,T,T,T,T,T,F,F,F,F,F,F,F,F,F⟩,⟨T,F,F,F,F,F,T,T,F,F,T,T,F,F,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩] else [⟨T,F,F,F,F,F,T,T,F,F,T,T,F,F,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩])) else (if o <= 14 then (if o <= 13 then [⟨T,T,T,T,T,T,T,T,F,T,F,F,F,F,F⟩,⟨T,T,T,T,T,T,F,F,F,F,T,F,T,T,F⟩,⟨T,F,F,F,F,F,T,T,F,F,T,T,F,F,T⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,F,T⟩,⟨F,F,F,T,F,F,T,T,F,T,T,F,F,T,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,T,T,T⟩] else [⟨T,F,F,F,F,F,T,T,F,F,T,T,F,F,T⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,F,F,T,T⟩,⟨F,T,F,T,F,T,T,F,F,T,T,F,T,T,T⟩]) else (if o <= 15 then [⟨T,T,T,T,T,T,F,F,F,F,F,F,F,F,F⟩,⟨T,F,F,F,F,F,T,T,F,F,T,T,F,F,T⟩,⟨F,T,F,T,F,T,T,F,T,F,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,F,T,T,F,T,T,T⟩] else [⟨T,F,F,F,F,F,T,T,F,F,T,T,F,F,T⟩,⟨F,T,F,T,F,T,F,F,F,F,T,F,T,T,T⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,T,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,T,T,T⟩])))) else (if o <= 24 then (if o <= 20 then (if o <= 18 then (if o <= 17 then [⟨T,T,T,T,T,T,F,F,F,F,F,F,F,F,T⟩,⟨T,F,F,F,F,F,T,T,F,F,T,T,F,F,T⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,F,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,F,T,T⟩] else [⟨T,F,F,F,F,F,T,T,F,F,T,T,F,F,T⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,F,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,F,T,T⟩]) else (if o <= 19 then [⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩] else [⟨T,T,T,T,T,T,F,T,F,F,F,F,F,F,F⟩,⟨T,T,T,F,T,F,T,T,T,F,F,F,F,F,F⟩,⟨T,F,T,T,T,F,T,T,F,T,F,F,F,F,F⟩,⟨F,T,F,T,F,T,F,F,F,F,T,F,T,T,T⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,T,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,T,T,T⟩])) else (if o <= 22 then (if o <= 21 then [⟨T,T,T,T,T,F,T,T,T,T,F,F,F,F,F⟩,⟨F,T,F,T,F,T,F,F,F,F,T,F,T,T,F⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,T,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,T,T,T⟩] else [⟨F,T,F,T,F,T,F,F,F,F,T,F,T,T,F⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,F,T,T,T⟩]) else (if o <= 23 then [⟨F,T,F,T,F,T,F,F,F,F,T,F,T,T,T⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,T,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,T,T,T⟩] else [⟨T,T,T,F,F,F,F,F,F,F,T,T,T,F,F⟩,⟨T,F,F,T,T,F,F,F,F,F,T,T,F,T,F⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,F,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,F,T,T⟩]))) else (if o <= 28 then (if o <= 26 then (if o <= 25 then [⟨T,T,T,T,T,T,F,F,F,F,F,F,F,F,F⟩,⟨T,T,T,F,F,F,T,T,T,F,F,F,F,F,F⟩,⟨T,F,F,T,T,F,F,F,F,F,T,T,F,T,F⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,F,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,F,T,T⟩] else [⟨T,T,T,F,F,F,T,T,T,F,F,F,F,F,F⟩,⟨T,F,F,T,T,F,F,F,F,F,T,T,F,T,F⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,F,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,F,T,T⟩]) else (if o <= 27 then [⟨T,F,F,T,T,F,F,F,F,F,T,T,F,T,F⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,F,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,F,T,T⟩] else [⟨T,T,T,T,T,T,F,F,F,F,F,F,F,F,F⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,F,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,F,T,T⟩])) else (if o <= 30 then (if o <= 29 then [⟨F,T,F,F,F,F,T,F,T,F,T,F,T,F,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,F,T,T⟩] else [⟨T,T,T,F,F,F,F,F,F,F,T,T,T,F,F⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,F,T,T⟩]) else (if o <= 31 then [⟨F,F,F,T,F,F,T,F,F,T,T,F,F,T,T⟩] else [⟨F,F,F,F,F,F,F,F,F,F,F,F,F,F,F⟩])))))
private def uTbl_3 (o : Nat) : List Mask15 := (if o <= 16 then (if o <= 8 then (if o <= 4 then (if o <= 2 then (if o <= 1 then (if o <= 0 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,F,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else [⟨T,T,T,T,T,F,F,F,F,F,T,T,T,T,F⟩,⟨T,T,T,F,F,F,T,T,F,F,T,T,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,F,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 3 then [⟨T,T,T,T,T,F,F,F,F,F,T,T,T,T,T⟩,⟨T,T,T,T,F,T,F,F,F,F,T,T,T,T,T⟩,⟨T,T,F,T,T,T,F,F,F,F,T,T,T,T,T⟩,⟨T,T,T,F,F,F,T,T,F,F,T,T,T,T,T⟩,⟨T,F,F,T,T,F,T,T,F,F,T,T,T,T,T⟩,⟨T,T,T,F,F,F,T,F,T,F,T,T,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,F,T,T,T,T,T⟩,⟨T,T,F,F,F,F,T,T,T,F,T,T,T,T,T⟩,⟨T,F,F,T,T,F,T,F,F,T,T,T,T,T,T⟩,⟨F,T,F,T,F,T,T,F,F,T,T,T,T,T,T⟩,⟨T,F,F,T,F,F,T,T,F,T,T,T,T,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,T,T,T,T⟩] else [⟨T,T,T,F,F,F,F,F,F,F,F,F,F,F,F⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 6 then (if o <= 5 then [⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 7 then [⟨T,T,T,F,F,F,F,F,F,F,T,T,F,F,F⟩,⟨T,F,F,T,T,F,T,T,F,F,T,T,F,T,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,F⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,F,F,F,F,T,T⟩,⟨T,F,F,T,T,F,T,T,F,F,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,F,F,T,T,T,F,T,T⟩,⟨T,F,F,T,F,F,T,T,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,F,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,F,T,T,F,T,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩,⟨F,F,F,F,F,F,F,F,F,F,T,T,T,T,T⟩]))) else (if o <= 12 then (if o <= 10 then (if o <= 9 then [⟨T,F,F,T,T,F,T,T,T,F,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,F,F,T,T,T,F,T,T⟩,⟨T,F,F,T,F,F,T,T,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,T,T,F,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,F,T,T,F,T,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,T,F,F,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,F,T,F,T,T,T,T,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,T,T⟩] else [⟨T,T,T,F,F,F,F,F,F,F,T,T,F,F,F⟩,⟨T,T,T,F,F,F,F,F,F,F,T,F,T,F,F⟩,⟨T,F,F,T,T,F,T,T,F,F,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,F,F,T,T,T,F,T,T⟩,⟨T,F,F,T,F,F,T,T,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,F,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,F,T,T,F,T,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,T,F,F,F,F,T,T,T,T,T⟩,⟨T,T,F,F,F,F,T,T,T,F,T,T,T,T,T⟩]) else (if o <= 11 then [⟨T,T,T,F,F,F,T,T,F,F,F,F,F,F,F⟩,⟨T,F,F,T,T,F,T,T,F,F,F,F,F,F,F⟩,⟨T,T,T,F,F,F,F,F,F,F,T,T,F,F,F⟩,⟨T,F,F,T,T,F,F,F,F,F,T,T,F,F,F⟩,⟨T,T,T,T,T,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,F,F,F,T,T,F,F,T,T,F,F,F⟩,⟨T,F,F,T,T,F,T,T,F,F,T,T,F,F,F⟩,⟨T,T,T,F,F,F,T,F,T,F,T,F,T,F,F⟩,⟨T,F,F,T,T,F,T,F,F,T,T,F,F,T,F⟩,⟨T,T,F,T,F,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 14 then (if o <= 13 then [⟨T,T,T,T,T,T,T,T,F,T,F,F,F,F,T⟩,⟨T,T,F,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩] else [⟨T,F,F,T,T,F,T,T,F,T,T,T,F,F,T⟩,⟨T,T,F,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,F,F,T,T,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,F,T,F,T,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,F,F,T,F,T,T,T,F,T,T,T⟩]) else (if o <= 15 then [⟨F,T,F,T,T,T,T,F,T,F,F,F,F,F,F⟩,⟨F,T,T,T,F,T,T,F,F,T,F,F,F,F,F⟩,⟨T,T,T,F,F,F,F,F,F,F,T,T,F,F,F⟩,⟨T,F,F,T,T,F,F,F,F,F,T,T,F,F,F⟩,⟨T,T,F,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,F,F,T,F,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,F,F,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,F,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,F,T,T,F,T,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩] else [⟨T,T,T,F,F,F,T,T,F,F,T,T,T,F,F⟩,⟨T,F,F,T,T,F,T,T,F,F,T,T,F,T,F⟩,⟨T,T,T,F,F,F,F,F,F,F,T,F,T,T,F⟩,⟨T,F,F,T,T,F,F,F,F,F,T,F,T,T,F⟩,⟨T,T,F,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,F,F,T,F,F,T,T,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,F,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,F,T,T,F,T,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩])))) else (if o <= 24 then (if o <= 20 then (if o <= 18 then (if o <= 17 then [⟨T,T,T,T,T,T,T,T,F,F,F,F,F,F,F⟩,⟨T,T,T,T,T,T,T,F,T,F,F,F,F,F,F⟩,⟨T,T,T,T,T,T,T,F,F,T,F,F,F,F,F⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,F,F,F⟩,⟨T,T,T,T,T,F,T,T,F,F,T,T,F,F,F⟩,⟨T,T,T,T,T,T,F,F,F,F,T,F,T,F,F⟩,⟨T,T,T,T,F,T,T,F,T,F,T,F,T,F,F⟩,⟨T,T,T,T,T,T,F,F,F,F,T,F,F,T,F⟩,⟨T,T,F,T,T,T,T,F,F,T,T,F,F,T,F⟩,⟨T,T,T,T,T,T,F,F,F,F,F,F,F,F,T⟩,⟨T,T,F,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,F,F,T,F,F,T,T,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩] else [⟨T,T,T,F,F,F,T,T,F,F,F,F,F,F,T⟩,⟨T,F,F,T,T,F,T,T,F,F,F,F,F,F,T⟩,⟨T,T,T,F,F,F,T,F,T,F,F,F,F,F,T⟩,⟨F,T,F,T,F,T,T,F,T,F,F,F,F,F,T⟩,⟨T,F,F,T,T,F,T,F,F,T,F,F,F,F,T⟩,⟨F,T,F,T,F,T,T,F,F,T,F,F,F,F,T⟩,⟨T,T,T,F,F,F,F,F,F,F,T,T,F,F,T⟩,⟨T,F,F,T,T,F,F,F,F,F,T,T,F,F,T⟩,⟨T,T,T,F,F,F,F,F,F,F,T,F,T,F,T⟩,⟨F,T,F,T,F,T,F,F,F,F,T,F,T,F,T⟩,⟨T,T,F,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,F,F,T,T,F,F,F,F,F,T,F,F,T,T⟩,⟨F,T,F,T,F,T,F,F,F,F,T,F,F,T,T⟩,⟨T,F,F,T,F,F,T,T,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩]) else (if o <= 19 then [⟨T,T,T,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,F,T,F,T,T,F,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,F,F,F,F,F⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,F⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,F,T,F,T,F,F,T,F,F,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩])) else (if o <= 22 then (if o <= 21 then [⟨T,T,T,T,T,T,T,T,T,T,F,F,F,F,F⟩,⟨F,T,T,F,F,F,F,F,T,F,F,F,T,T,F⟩,⟨F,F,F,T,T,F,F,F,F,T,F,F,T,T,F⟩,⟨T,T,T,F,F,F,F,F,F,F,T,F,T,T,F⟩,⟨T,F,F,T,T,F,F,F,F,F,T,F,T,T,F⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,F,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,F,T,T,F,T,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩] else [⟨T,T,T,T,T,T,F,F,F,T,F,F,F,F,F⟩,⟨F,T,F,T,F,T,T,T,F,T,F,F,F,F,F⟩,⟨F,T,F,T,T,F,T,F,T,T,F,F,F,F,F⟩,⟨T,T,T,F,F,F,T,T,T,T,F,F,F,F,F⟩,⟨T,T,T,F,F,F,F,F,F,F,T,T,F,F,F⟩,⟨T,F,F,T,T,F,F,F,F,F,T,T,F,F,F⟩,⟨T,F,F,F,F,F,T,T,F,F,T,T,F,F,F⟩,⟨T,F,F,T,F,F,F,F,F,F,T,T,F,T,F⟩,⟨T,T,T,F,F,F,F,F,F,F,T,F,T,T,F⟩,⟨T,F,F,F,F,F,T,F,F,F,T,T,F,F,T⟩,⟨T,T,T,F,F,F,F,F,F,F,T,F,T,F,T⟩,⟨F,T,F,T,F,T,T,F,T,F,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,F,T,T,F,T,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,F,T,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩]) else (if o <= 23 then [⟨T,T,T,T,F,T,F,F,F,F,F,F,F,F,F⟩,⟨T,T,F,T,T,T,F,F,F,F,F,F,F,F,F⟩,⟨T,T,T,F,F,F,T,F,T,F,F,F,F,F,F⟩,⟨T,T,F,F,F,F,T,T,T,F,F,F,F,F,F⟩,⟨T,F,F,T,T,F,T,F,F,T,F,F,F,F,F⟩,⟨T,F,F,T,F,F,T,T,F,T,F,F,F,F,F⟩,⟨T,T,T,F,F,F,F,F,F,F,T,T,T,F,F⟩,⟨T,F,F,T,T,F,F,F,F,F,T,T,F,T,F⟩,⟨T,T,T,T,T,F,F,F,F,F,T,F,T,T,F⟩,⟨T,F,F,F,F,F,T,T,F,F,T,T,F,F,T⟩,⟨T,T,T,F,F,F,T,T,F,F,T,F,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,F,T,F,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,F,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,F,T,T,F,T,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩] else [⟨T,F,F,F,F,F,T,T,F,F,T,T,F,F,F⟩,⟨F,T,F,T,F,T,F,F,F,F,T,F,T,F,F⟩,⟨F,T,F,T,F,T,F,F,F,F,T,F,F,T,F⟩,⟨T,T,T,T,T,F,F,F,F,F,T,T,T,T,F⟩,⟨T,F,F,F,F,F,T,T,F,F,T,F,F,F,T⟩,⟨T,T,T,F,F,F,T,F,T,F,T,T,T,F,T⟩,⟨T,F,F,T,T,F,T,F,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩]))) else (if o <= 28 then (if o <= 26 then (if o <= 25 then [⟨T,T,T,T,T,T,T,T,T,F,F,F,F,F,F⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,F,T,F⟩,⟨T,T,T,F,F,F,T,T,T,F,T,F,T,F,T⟩,⟨T,F,F,T,T,F,T,F,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩] else [⟨T,T,T,T,T,F,F,F,T,F,F,F,F,F,F⟩,⟨T,T,F,T,T,T,T,T,T,F,F,F,F,F,F⟩,⟨F,T,T,T,F,F,T,F,T,T,F,F,F,F,F⟩,⟨T,T,F,T,F,F,T,T,F,T,T,T,T,F,F⟩,⟨T,T,T,T,T,F,F,F,F,F,F,F,F,T,F⟩,⟨T,T,T,T,F,T,F,F,F,F,T,T,F,T,F⟩,⟨F,T,F,T,T,F,F,F,F,F,T,F,T,T,F⟩,⟨T,T,T,F,F,F,T,T,T,F,T,F,T,F,T⟩,⟨T,F,F,T,T,F,T,F,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩]) else (if o <= 27 then [⟨T,T,T,F,F,F,F,F,F,F,T,T,T,F,F⟩,⟨T,T,T,T,T,F,F,F,F,F,F,F,F,T,F⟩,⟨T,T,T,F,F,F,F,F,F,F,T,T,F,T,F⟩,⟨F,T,F,T,F,T,F,F,F,F,T,T,F,T,F⟩,⟨F,T,F,T,F,T,T,F,T,F,T,F,T,T,F⟩,⟨T,T,T,F,F,F,T,F,T,F,F,F,F,F,T⟩,⟨T,F,F,T,T,F,T,T,F,F,T,T,F,F,T⟩,⟨T,T,T,F,F,F,F,F,F,F,T,F,T,F,T⟩,⟨T,F,F,F,F,F,T,T,F,F,T,F,T,F,T⟩,⟨T,F,F,F,F,F,T,F,T,F,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,F,F,T,T,T,F,T,T⟩,⟨F,T,F,T,T,F,F,F,F,F,T,F,T,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,F,F,F,F,F,T⟩,⟨T,T,T,T,T,T,T,T,F,T,F,F,F,F,T⟩,⟨T,F,F,F,F,F,T,F,T,F,T,T,F,F,T⟩,⟨T,F,F,F,F,F,T,F,F,T,T,T,F,F,T⟩,⟨T,F,F,F,F,F,T,T,F,F,T,F,T,F,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,T,F,T⟩,⟨T,F,F,F,F,F,T,T,F,F,T,F,F,T,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,F,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩])) else (if o <= 30 then (if o <= 29 then [⟨T,T,T,T,T,F,F,F,F,F,F,F,F,F,F⟩,⟨T,T,T,F,F,F,T,T,F,F,F,F,F,F,F⟩,⟨T,F,F,T,T,F,T,T,F,F,F,F,F,F,F⟩,⟨T,T,F,F,F,F,T,T,T,F,F,F,F,F,F⟩,⟨T,F,F,T,F,F,T,T,F,T,F,F,F,F,F⟩,⟨T,T,T,F,F,F,F,F,F,F,T,T,F,F,F⟩,⟨T,F,F,T,T,F,F,F,F,F,T,T,F,F,F⟩,⟨T,T,F,F,F,F,F,F,F,F,T,T,T,F,F⟩,⟨T,F,F,T,F,F,F,F,F,F,T,T,F,T,F⟩,⟨T,T,T,F,F,F,T,F,T,F,F,F,F,F,T⟩,⟨T,F,F,T,T,F,T,F,F,T,F,F,F,F,T⟩,⟨T,F,F,F,F,F,T,F,T,F,T,T,F,F,T⟩,⟨T,F,F,F,F,F,T,F,F,T,T,T,F,F,T⟩,⟨T,T,T,F,F,F,F,F,F,F,T,F,T,F,T⟩,⟨T,F,F,F,F,F,T,T,F,F,T,F,T,F,T⟩,⟨F,T,F,T,F,T,T,F,F,T,T,F,T,F,T⟩,⟨T,F,F,T,T,F,F,F,F,F,T,F,F,T,T⟩,⟨T,F,F,F,F,F,T,T,F,F,T,F,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,F,T,F,F,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩] else [⟨T,T,T,T,T,F,F,F,F,F,T,T,T,F,F⟩,⟨T,T,T,T,F,T,F,F,F,F,T,T,T,F,F⟩,⟨T,T,T,F,F,F,T,T,F,F,T,T,T,F,F⟩,⟨T,T,T,F,F,F,T,F,T,F,T,T,T,F,F⟩,⟨T,F,T,T,F,F,F,F,F,F,T,T,F,T,F⟩,⟨T,F,F,T,F,F,F,F,F,T,T,T,F,T,F⟩,⟨F,T,T,T,F,F,F,F,F,F,T,F,T,T,F⟩,⟨F,T,F,T,F,F,F,F,F,T,T,F,T,T,F⟩,⟨T,F,T,F,F,F,T,F,F,F,T,T,F,F,T⟩,⟨T,F,F,F,F,F,T,F,F,T,T,T,F,F,T⟩,⟨F,T,T,F,F,F,T,F,F,F,T,F,T,F,T⟩,⟨F,T,F,F,F,F,T,F,F,T,T,F,T,F,T⟩,⟨T,F,F,T,T,F,T,F,F,T,T,F,F,T,T⟩,⟨F,T,F,T,F,T,T,F,F,T,T,F,F,T,T⟩,⟨T,F,F,T,F,F,T,T,F,T,T,F,F,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,F,T,T⟩]) else (if o <= 31 then [⟨T,T,T,T,T,F,F,F,F,F,F,F,F,F,F⟩,⟨T,T,T,T,F,T,F,F,F,F,F,F,F,F,F⟩,⟨T,T,T,F,F,F,T,T,F,F,F,F,F,F,F⟩,⟨T,F,F,T,T,F,T,T,F,F,F,F,F,F,F⟩,⟨T,T,T,F,F,F,T,F,T,F,F,F,F,F,F⟩,⟨F,T,F,T,F,T,T,F,T,F,F,F,F,F,F⟩,⟨T,T,T,F,F,F,F,F,F,F,T,T,F,F,F⟩,⟨T,F,F,T,T,F,F,F,F,F,T,T,F,F,F⟩,⟨T,F,F,F,F,F,T,T,F,F,T,T,F,F,F⟩,⟨T,T,T,F,F,F,F,F,F,F,T,F,T,F,F⟩,⟨F,T,F,T,F,T,F,F,F,F,T,F,T,F,F⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,F,F⟩,⟨T,F,F,T,F,F,T,T,F,T,F,F,F,T,F⟩,⟨F,T,F,T,F,F,T,F,T,T,F,F,F,T,F⟩,⟨T,F,F,T,F,F,F,F,F,T,T,T,F,T,F⟩,⟨F,T,F,T,F,F,F,F,F,T,T,F,T,T,F⟩,⟨T,F,F,T,T,F,T,F,F,T,F,F,F,F,T⟩,⟨F,T,F,T,F,T,T,F,F,T,F,F,F,F,T⟩,⟨T,F,F,F,F,F,T,F,F,T,T,T,F,F,T⟩,⟨F,T,F,F,F,F,T,F,F,T,T,F,T,F,T⟩,⟨T,F,F,T,T,F,F,F,F,F,T,F,F,T,T⟩,⟨F,T,F,T,F,T,F,F,F,F,T,F,F,T,T⟩,⟨T,F,F,F,F,F,T,T,F,F,T,F,F,T,T⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,F,T,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,F,T,T⟩] else [⟨T,T,T,F,F,F,F,F,F,F,F,F,F,F,F⟩,⟨T,F,F,T,T,F,F,F,F,F,F,F,F,F,F⟩,⟨F,T,F,T,F,T,F,F,F,F,F,F,F,F,F⟩,⟨T,F,F,F,F,F,T,T,F,F,F,F,F,F,F⟩,⟨F,T,F,F,F,F,T,F,T,F,F,F,F,F,F⟩,⟨F,F,F,T,F,F,T,F,F,T,F,F,F,F,F⟩,⟨T,F,F,F,F,F,F,F,F,F,T,T,F,F,F⟩,⟨F,T,F,F,F,F,F,F,F,F,T,F,T,F,F⟩,⟨F,F,F,T,F,F,F,F,F,F,T,F,F,T,F⟩,⟨F,F,F,F,F,F,T,F,F,F,T,F,F,F,T⟩])))))
private def uTbl_4 (o : Nat) : List Mask15 := (if o <= 16 then (if o <= 8 then (if o <= 4 then (if o <= 2 then (if o <= 1 then (if o <= 0 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else [⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 3 then [⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 6 then (if o <= 5 then [⟨T,T,T,T,T,T,T,T,T,F,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,F,T,T,T,F,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 7 then [⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,F⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,F,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,T,T⟩]))) else (if o <= 12 then (if o <= 10 then (if o <= 9 then [⟨T,T,T,T,F,F,T,T,T,T,T,F,F,T,T⟩,⟨T,F,F,T,T,F,T,T,T,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,T,T,T,T⟩]) else (if o <= 11 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,F,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,F,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,F,F,F,F,F,F,F,F,F,F⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 14 then (if o <= 13 then [⟨T,T,T,T,T,T,T,T,F,T,T,T,F,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,F,T⟩,⟨T,T,F,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,F,T,F,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨F,T,F,T,F,F,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,F,T,T,T,T,T⟩,⟨T,F,F,T,F,F,T,T,F,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,F,T,T,F,T,T,F⟩,⟨T,T,T,F,F,F,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,F,F,T,T,F,T,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,F,T,T,T,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,F,F,T,F,T,T,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,F,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,T,F,T,T,T,T,T,T⟩]) else (if o <= 15 then [⟨T,T,T,T,F,T,F,F,F,F,T,T,T,T,F⟩,⟨T,T,F,T,T,T,F,F,F,F,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,F,F,T,T,F,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,F,T⟩,⟨T,T,T,F,F,F,T,T,F,F,T,T,T,F,T⟩,⟨T,T,T,F,F,F,T,F,T,F,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,F,T,T⟩,⟨T,F,F,T,T,F,T,T,F,F,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,F,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,F,F,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,F,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,T,F,T,T,T,T,T,T⟩] else [⟨T,T,T,F,F,F,T,T,F,F,T,T,T,F,T⟩,⟨T,T,T,F,F,F,T,F,T,F,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,F,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,F,F,T,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,F,T,T,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,F,T,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,F,T,T,T,F,F,T,T,T,T,T⟩,⟨T,T,F,F,F,F,T,T,T,F,T,T,T,T,T⟩,⟨T,F,F,T,F,F,T,T,F,T,T,T,T,T,T⟩])))) else (if o <= 24 then (if o <= 20 then (if o <= 18 then (if o <= 17 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,F,T⟩,⟨T,T,F,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,F,T,T⟩,⟨T,F,F,T,F,F,T,T,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,F,F,F,F,F,F,F,F,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩]) else (if o <= 19 then [⟨T,T,T,T,T,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,F⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩])) else (if o <= 22 then (if o <= 21 then [⟨T,T,T,T,T,F,T,T,T,T,T,T,F,F,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,F⟩,⟨T,T,F,T,F,T,F,F,F,F,T,T,T,T,F⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,T,T,T,T,F,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,F,T,T,F,T,T,F⟩,⟨T,T,T,T,F,F,F,F,F,F,T,T,T,T,F⟩,⟨T,T,F,T,F,T,F,F,F,F,T,T,T,T,F⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,T,F,T⟩,⟨T,T,T,F,F,F,T,F,F,F,T,T,T,F,T⟩,⟨T,T,F,F,F,F,T,F,T,F,T,T,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,F,F,T,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,F,F,T,F,T,T,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,F,T,T,T,T,T,F,T,T,T⟩]) else (if o <= 23 then [⟨T,T,F,T,T,T,T,T,T,F,F,F,F,F,F⟩,⟨T,T,T,T,F,T,T,T,F,T,F,F,F,F,F⟩,⟨T,T,T,T,T,F,T,F,T,T,F,F,F,F,F⟩,⟨T,T,T,T,F,T,F,F,F,F,T,T,T,T,F⟩,⟨T,T,F,T,T,T,F,F,F,F,T,T,T,T,F⟩,⟨T,T,T,F,F,F,T,F,T,F,T,T,T,F,T⟩,⟨T,T,F,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,F,F,T,T,F,T,F,F,T,T,T,F,T,T⟩,⟨T,F,F,T,F,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,F,T,T,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,F,T,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,F,F,F,F,F,F,F,F,F,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,F⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,T,T⟩]))) else (if o <= 28 then (if o <= 26 then (if o <= 25 then [⟨T,T,T,T,T,T,T,T,T,T,F,F,F,F,F⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,F,T,F⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,F,T,F,T,F,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,F,F,T,T,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,F,T,F,T,T,T,T,T,T,T⟩] else [⟨T,T,F,T,F,F,T,T,F,T,T,T,T,F,F⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,F,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,F,F,F,F,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,F,F,T,T,T,T,T,F,F,T,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,T,T,F,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,F,T,T,T,T,F,T,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,T⟩,⟨T,T,F,T,T,F,T,F,T,F,T,T,T,T,T⟩]) else (if o <= 27 then [⟨T,T,T,T,F,T,T,T,F,F,F,F,F,F,F⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,T,F,F⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,F⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,F,F⟩,⟨T,T,T,T,T,T,F,F,F,F,F,F,F,T,F⟩,⟨T,T,T,T,T,F,F,F,F,F,T,T,F,T,F⟩,⟨T,T,T,T,F,T,F,F,F,F,T,T,F,T,F⟩,⟨T,T,F,T,T,T,F,F,F,F,T,T,F,T,F⟩,⟨T,T,T,F,F,F,T,F,T,F,T,T,F,T,F⟩,⟨T,T,T,T,T,F,F,F,F,F,T,F,T,T,F⟩,⟨T,T,T,F,F,F,F,F,F,F,T,T,T,T,F⟩,⟨T,T,T,F,F,F,T,T,T,F,F,F,F,F,T⟩,⟨T,T,T,F,F,F,T,F,T,F,T,T,F,F,T⟩,⟨T,T,T,T,T,F,F,F,F,F,T,F,T,F,T⟩,⟨T,T,T,F,F,F,T,T,F,F,T,F,T,F,T⟩,⟨T,T,T,F,F,F,T,F,T,F,T,F,T,F,T⟩,⟨T,T,F,F,F,F,T,T,T,F,T,F,T,F,T⟩,⟨T,T,T,F,F,F,F,F,F,F,T,T,T,F,T⟩,⟨T,T,T,F,F,F,T,F,F,F,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,F,T,T,T,T,F,T,T⟩,⟨T,T,T,T,F,F,F,F,F,F,T,F,T,T,T⟩,⟨F,T,F,T,T,F,T,F,T,T,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,F,T,F,T,F,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,F,F,F,F,F⟩,⟨T,T,T,T,T,T,T,T,F,F,T,T,F,F,F⟩,⟨T,T,F,F,F,F,T,T,T,F,T,T,F,F,F⟩,⟨T,F,F,T,F,F,T,T,F,T,T,T,F,F,F⟩,⟨T,T,F,F,F,F,T,T,F,F,T,T,T,F,F⟩,⟨T,F,F,T,F,F,T,T,F,F,T,T,F,T,F⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,F,F,F,F,F,T⟩,⟨T,T,T,T,T,T,T,T,F,T,F,F,F,F,T⟩,⟨T,T,T,T,T,F,T,F,T,T,F,F,F,F,T⟩,⟨T,F,F,F,F,F,T,T,F,F,T,T,F,F,T⟩,⟨T,T,T,F,F,F,T,F,T,F,T,T,F,F,T⟩,⟨T,F,F,T,T,F,T,F,F,T,T,T,F,F,T⟩,⟨T,T,T,F,F,F,T,T,F,F,T,F,T,F,T⟩,⟨T,T,T,T,T,T,T,F,T,F,T,F,T,F,T⟩,⟨T,T,F,F,F,F,T,T,T,F,T,F,T,F,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,T,F,T⟩,⟨T,T,F,F,F,F,T,F,T,F,T,T,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,F,T,F,F,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,F,F,T,T⟩,⟨T,F,F,T,F,F,T,T,F,T,T,F,F,T,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,F,T,T⟩,⟨T,F,F,T,F,F,T,F,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,F,F,F,F,F,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩])) else (if o <= 30 then (if o <= 29 then [⟨T,T,T,T,T,T,F,F,F,F,F,F,F,F,F⟩,⟨F,T,F,T,T,F,T,F,T,F,F,F,T,F,F⟩,⟨F,T,F,T,T,F,F,F,T,F,T,F,T,F,F⟩,⟨T,T,F,F,F,F,T,T,T,F,T,T,T,F,F⟩,⟨F,T,T,T,F,F,T,F,F,T,F,F,F,T,F⟩,⟨F,T,T,T,F,F,F,F,F,T,T,F,F,T,F⟩,⟨T,F,F,T,F,F,T,T,F,T,T,T,F,T,F⟩,⟨T,T,T,T,T,F,T,F,T,T,F,F,F,F,T⟩,⟨T,F,F,F,F,F,T,T,F,F,T,T,F,F,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,F,T,F,T⟩,⟨T,T,F,F,F,F,T,T,F,T,T,F,T,F,T⟩,⟨T,T,T,F,F,F,T,F,T,F,T,T,T,F,T⟩,⟨T,F,F,T,F,F,T,F,F,T,T,T,T,F,T⟩,⟨T,F,F,T,F,F,T,T,T,F,T,F,F,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,F,F,T,T⟩,⟨T,T,F,F,F,F,T,F,T,F,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,F,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,F,F,F,F,F,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩] else [⟨T,T,T,T,F,T,T,T,F,T,T,T,F,T,F⟩,⟨T,T,T,T,T,F,T,F,T,T,T,F,T,T,F⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,F⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,F,F,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,F,T,F,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,F,F,T,F,F,T,T,T,T,T,T⟩]) else (if o <= 31 then [⟨T,T,T,T,T,T,F,F,F,F,F,F,F,F,F⟩,⟨T,T,T,F,F,F,T,T,T,F,F,F,F,F,F⟩,⟨T,T,T,T,F,T,T,T,F,T,F,F,F,F,F⟩,⟨T,T,T,T,T,F,T,F,T,T,F,F,F,F,F⟩,⟨T,T,T,F,F,F,F,F,F,F,T,T,T,F,F⟩,⟨T,T,T,T,F,T,F,F,F,F,T,T,F,T,F⟩,⟨T,T,T,T,T,F,F,F,F,F,T,F,T,T,F⟩,⟨T,T,T,F,F,F,T,F,T,F,T,T,F,F,T⟩,⟨T,T,T,F,F,F,T,T,F,F,T,F,T,F,T⟩,⟨T,T,T,T,F,F,T,F,F,T,T,F,F,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,F,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,F,T,T⟩,⟨T,F,F,T,T,F,T,F,F,T,T,T,F,T,T⟩,⟨T,F,F,T,F,F,T,T,F,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,F,T,T,F,T,T,T⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩] else [⟨T,T,T,T,T,F,F,F,F,F,F,F,F,F,F⟩,⟨T,T,T,T,F,T,F,F,F,F,F,F,F,F,F⟩,⟨T,T,F,T,T,T,F,F,F,F,F,F,F,F,F⟩,⟨T,T,T,F,F,F,T,T,F,F,F,F,F,F,F⟩,⟨T,F,F,T,T,F,T,T,F,F,F,F,F,F,F⟩,⟨T,T,T,F,F,F,T,F,T,F,F,F,F,F,F⟩,⟨F,T,F,T,F,T,T,F,T,F,F,F,F,F,F⟩,⟨T,T,F,F,F,F,T,T,T,F,F,F,F,F,F⟩,⟨T,F,F,T,T,F,T,F,F,T,F,F,F,F,F⟩,⟨F,T,F,T,F,T,T,F,F,T,F,F,F,F,F⟩,⟨T,F,F,T,F,F,T,T,F,T,F,F,F,F,F⟩,⟨F,T,F,T,F,F,T,F,T,T,F,F,F,F,F⟩,⟨T,T,T,F,F,F,F,F,F,F,T,T,F,F,F⟩,⟨T,F,F,T,T,F,F,F,F,F,T,T,F,F,F⟩,⟨T,F,F,F,F,F,T,T,F,F,T,T,F,F,F⟩,⟨T,T,T,F,F,F,F,F,F,F,T,F,T,F,F⟩,⟨F,T,F,T,F,T,F,F,F,F,T,F,T,F,F⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,F,F⟩,⟨T,T,F,F,F,F,F,F,F,F,T,T,T,F,F⟩,⟨T,F,F,T,T,F,F,F,F,F,T,F,F,T,F⟩,⟨F,T,F,T,F,T,F,F,F,F,T,F,F,T,F⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,F,T,F⟩,⟨T,F,F,T,F,F,F,F,F,F,T,T,F,T,F⟩,⟨F,T,F,T,F,F,F,F,F,F,T,F,T,T,F⟩,⟨T,F,F,F,F,F,T,T,F,F,T,F,F,F,T⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,F,F,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,F,F,T⟩,⟨T,F,F,F,F,F,T,F,F,F,T,T,F,F,T⟩,⟨F,T,F,F,F,F,T,F,F,F,T,F,T,F,T⟩,⟨F,F,F,T,F,F,T,F,F,F,T,F,F,T,T⟩])))))
private def uTbl_5 (o : Nat) : List Mask15 := (if o <= 16 then (if o <= 8 then (if o <= 4 then (if o <= 2 then (if o <= 1 then (if o <= 0 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else [⟨T,T,T,T,T,F,T,T,F,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 3 then [⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 6 then (if o <= 5 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 7 then [⟨T,T,T,T,T,F,T,T,F,F,F,F,F,F,F⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩]))) else (if o <= 12 then (if o <= 10 then (if o <= 9 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,F,F,F,F,T,F⟩,⟨T,T,T,T,T,T,T,T,T,F,F,F,F,F,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 11 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 14 then (if o <= 13 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 15 then [⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,F,T,F,F,T,F,F⟩,⟨T,T,T,T,T,F,F,F,F,F,T,T,T,F,F⟩,⟨T,T,T,T,T,T,T,T,T,F,F,F,F,T,F⟩,⟨T,T,T,T,T,F,F,F,F,F,T,T,F,T,F⟩,⟨T,T,T,T,F,T,T,T,T,F,F,F,F,F,T⟩,⟨T,T,F,T,T,T,T,T,F,T,F,F,F,F,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,F,F,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,T,T,T,T⟩])))) else (if o <= 24 then (if o <= 20 then (if o <= 18 then (if o <= 17 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,F,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,T,T⟩,⟨T,T,F,T,F,F,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,F,T,T,F,F,T,T,F,F,F⟩,⟨T,T,T,T,F,T,T,F,T,F,T,F,T,F,F⟩,⟨T,T,F,T,T,T,T,F,F,T,T,F,F,T,F⟩,⟨T,T,T,T,T,T,T,T,T,F,F,F,F,F,T⟩,⟨T,T,T,T,T,T,T,T,F,T,F,F,F,F,T⟩,⟨T,T,T,T,T,T,T,F,T,T,F,F,F,F,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,F,F,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,F,T,F,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,T,F,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,F,F,T,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,F,F,T,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,F,T,F,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,F,F,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,F,F,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 19 then [⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 22 then (if o <= 21 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,F,T,F,F,F,F,T,T,T,T,F⟩,⟨T,T,F,T,T,T,F,F,F,F,T,T,T,T,F⟩,⟨T,T,F,T,F,T,T,T,F,F,T,T,T,T,F⟩,⟨T,T,T,F,F,F,T,F,T,F,T,T,T,F,T⟩,⟨T,T,F,T,T,F,T,F,T,F,T,T,T,F,T⟩,⟨T,T,F,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,F,T,F,T,T,F,F,F,T,T,T,T,T⟩,⟨T,T,F,T,F,F,T,F,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,F,T,T,T,T,T,T⟩]) else (if o <= 23 then [⟨T,T,T,T,T,T,T,F,T,T,F,F,F,F,F⟩,⟨T,T,T,T,F,T,T,T,T,T,F,F,F,F,F⟩,⟨T,T,F,T,T,T,T,T,T,T,F,F,F,F,F⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,F⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,F,T,F,F,F,F,T,T,T,T,T⟩,⟨T,T,F,T,T,T,F,F,F,F,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,T,F,F,T,T,T,T,T⟩,⟨T,T,T,F,F,F,T,F,T,F,T,T,T,T,T⟩,⟨T,T,F,T,T,F,T,F,T,F,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,F,T,F,T,T,T,T,T⟩,⟨T,T,F,F,F,F,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,F,F,T,T,T,T,T,T⟩,⟨T,F,F,T,T,F,T,F,F,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,F,F,T,T,T,T,T,T⟩,⟨T,F,F,T,F,F,T,T,F,T,T,T,T,T,T⟩,⟨T,T,F,T,F,F,T,F,T,T,T,T,T,T,T⟩] else [⟨T,T,F,T,T,T,T,T,T,F,F,F,F,F,F⟩,⟨T,T,T,T,F,T,T,T,F,T,F,F,F,F,F⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,F⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,T,T⟩]))) else (if o <= 28 then (if o <= 26 then (if o <= 25 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,F⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,F⟩,⟨T,T,F,T,F,F,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,F,T,F,F,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,T,T⟩]) else (if o <= 27 then [⟨T,T,T,T,F,T,T,T,F,T,T,T,T,F,F⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,F,F⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,T,F⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,F,T,T,F,F,F,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,F,F,F,T,T⟩,⟨T,T,T,T,T,F,T,T,F,F,T,F,F,T,T⟩,⟨T,T,T,T,F,T,T,F,T,F,T,F,F,T,T⟩,⟨T,T,F,T,F,T,T,F,F,T,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,T,F,T,T⟩,⟨T,T,F,T,F,F,T,T,F,T,T,F,T,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,T⟩,⟨T,F,F,T,T,F,T,T,F,F,T,T,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,F,T,T,T,T,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,F,F,T,T,T,T,T,T⟩,⟨T,T,F,T,T,F,T,F,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,F,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,F,F,F,F,T,F,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,F,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,F,F,T,F,F,T,F,T,T,T,T,F,T,T⟩,⟨T,T,F,F,F,F,T,T,T,F,T,F,T,T,T⟩,⟨T,F,F,T,F,F,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,T,T⟩])) else (if o <= 30 then (if o <= 29 then [⟨T,T,T,T,T,T,T,F,T,T,F,F,F,F,F⟩,⟨T,T,T,T,T,T,F,F,F,F,T,F,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,F,F,F,F,F,T⟩,⟨T,T,T,T,T,T,T,T,F,T,F,F,F,F,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,T,F,T⟩,⟨T,T,F,T,T,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,F,T,F,T,T,T,F,T,T,T,T,F,T⟩,⟨T,T,T,F,F,F,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,F,T,T⟩,⟨T,T,F,T,F,T,T,T,T,F,T,T,F,T,T⟩,⟨T,T,T,T,F,F,T,T,F,T,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,F,T,T,T,T,T,T,T⟩] else [⟨T,T,F,T,T,T,T,T,T,T,T,T,T,F,F⟩,⟨T,T,T,T,T,F,T,T,F,F,T,T,T,T,F⟩,⟨T,T,T,T,F,T,T,F,T,F,T,T,T,T,F⟩,⟨T,T,T,T,T,T,F,F,F,T,T,T,T,T,F⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,T,F⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,F,T,T,F,F,T,T,T,F,T⟩,⟨T,T,T,T,F,T,T,F,T,F,T,T,T,F,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,F,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,F,T⟩,⟨T,T,T,F,F,F,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,F,F,T,T⟩,⟨T,T,F,T,T,T,T,F,F,T,T,T,F,T,T⟩,⟨T,F,T,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,F,T,T⟩,⟨T,T,F,T,F,F,T,T,T,T,T,T,F,T,T⟩,⟨T,T,F,T,T,T,T,F,F,T,T,F,T,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,F,T,T,T⟩,⟨F,T,T,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,F,F,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,F,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,F,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,F,T,T,T,T,T,T,T⟩]) else (if o <= 31 then [⟨T,T,T,T,T,T,T,T,T,F,F,F,F,F,F⟩,⟨T,T,F,T,F,T,T,T,F,F,T,T,F,F,F⟩,⟨T,T,F,T,T,F,T,F,T,F,T,T,F,F,F⟩,⟨T,T,F,T,F,T,T,F,T,F,T,T,F,F,F⟩,⟨T,T,F,T,T,F,T,T,F,F,T,F,T,F,F⟩,⟨T,T,F,T,F,T,T,T,F,F,T,F,T,F,F⟩,⟨T,T,F,T,T,F,T,F,T,F,T,F,T,F,F⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,T,F,F⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,F,F⟩,⟨T,T,T,T,T,F,T,T,T,T,F,F,F,T,F⟩,⟨T,T,T,T,F,T,T,T,T,T,F,F,F,T,F⟩,⟨T,T,F,T,T,T,T,F,F,T,T,F,F,T,F⟩,⟨T,T,T,T,T,F,F,F,F,T,T,T,T,T,F⟩,⟨T,T,T,T,F,T,F,F,F,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,F,T,F,F,F,F,T⟩,⟨T,T,T,T,T,T,T,F,T,T,F,F,F,F,T⟩,⟨T,T,F,T,F,F,T,T,T,T,T,F,F,F,T⟩,⟨T,T,T,F,F,F,T,T,F,T,T,T,T,F,T⟩,⟨T,T,T,F,F,F,T,F,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,F,T,F,F,T,T,F,F,T,T⟩,⟨T,T,T,T,F,T,T,F,F,T,T,F,F,T,T⟩,⟨T,T,T,T,F,F,T,T,F,T,T,F,F,T,T⟩,⟨T,T,T,T,F,F,T,F,T,T,T,F,F,T,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,F,T,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,F,T,T⟩,⟨T,T,T,T,F,F,T,F,F,T,T,T,F,T,T⟩,⟨T,F,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,F,T,T,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,F,T,T,T⟩,⟨T,T,T,T,F,F,T,F,F,T,T,F,T,T,T⟩,⟨F,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,F,F,T,F,F,F,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,F,F,F,F,F,F,F,F,F⟩,⟨T,T,T,F,F,F,T,T,T,F,F,F,F,F,F⟩,⟨T,T,F,T,T,T,T,T,T,F,F,F,F,F,F⟩,⟨T,F,F,T,T,F,T,T,F,T,F,F,F,F,F⟩,⟨T,T,T,T,F,T,T,T,F,T,F,F,F,F,F⟩,⟨T,T,T,T,T,F,T,F,T,T,F,F,F,F,F⟩,⟨F,T,F,T,F,T,T,F,T,T,F,F,F,F,F⟩,⟨T,T,T,F,F,F,F,F,F,F,T,T,T,F,F⟩,⟨T,T,F,T,T,T,F,F,F,F,T,T,T,F,F⟩,⟨T,T,F,F,F,F,T,T,T,F,T,T,T,F,F⟩,⟨T,F,F,T,T,F,F,F,F,F,T,T,F,T,F⟩,⟨T,T,T,T,F,T,F,F,F,F,T,T,F,T,F⟩,⟨T,F,F,T,F,F,T,T,F,T,T,T,F,T,F⟩,⟨T,T,T,T,T,F,F,F,F,F,T,F,T,T,F⟩,⟨F,T,F,T,F,T,F,F,F,F,T,F,T,T,F⟩,⟨F,T,F,T,F,F,T,F,T,T,T,F,T,T,F⟩,⟨T,F,F,F,F,F,T,T,F,F,T,T,F,F,T⟩,⟨T,T,T,F,F,F,T,F,T,F,T,T,F,F,T⟩,⟨T,F,F,T,T,F,T,F,F,T,T,T,F,F,T⟩,⟨T,T,T,F,F,F,T,T,F,F,T,F,T,F,T⟩,⟨F,T,F,F,F,F,T,F,T,F,T,F,T,F,T⟩,⟨F,T,F,T,F,T,T,F,F,T,T,F,T,F,T⟩,⟨T,F,F,T,T,F,T,T,F,F,T,F,F,T,T⟩,⟨F,T,F,T,F,T,T,F,T,F,T,F,F,T,T⟩,⟨F,F,F,T,F,F,T,F,F,T,T,F,F,T,T⟩])))))
private def uTbl_6 (o : Nat) : List Mask15 := (if o <= 16 then (if o <= 8 then (if o <= 4 then (if o <= 2 then (if o <= 1 then (if o <= 0 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 3 then [⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 6 then (if o <= 5 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 7 then [⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩]))) else (if o <= 12 then (if o <= 10 then (if o <= 9 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 11 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,F,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 14 then (if o <= 13 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 15 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,F,F,T,F,F⟩,⟨T,T,T,T,T,T,T,T,T,T,F,F,F,T,F⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,F,F,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,T,F,T⟩,⟨T,T,T,T,T,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,F,T,T⟩,⟨T,T,T,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,F,T,F,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,F,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,F,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩])))) else (if o <= 24 then (if o <= 20 then (if o <= 18 then (if o <= 17 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,F,T⟩,⟨T,T,T,T,T,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,F,T,T,T,T,F,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,T,F,T,T,T,T,F,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,F,T,T⟩,⟨T,T,T,T,F,T,T,T,T,F,T,T,F,T,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,F,T,T⟩,⟨T,T,T,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,F,T,T⟩,⟨T,T,F,T,T,T,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,F,T,T,T,F,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 19 then [⟨T,T,T,T,T,F,T,T,F,F,T,T,F,F,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 22 then (if o <= 21 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,F,T,T,F,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,F,T,T,F,T,F,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 23 then [⟨T,T,T,T,T,T,T,T,T,F,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,F,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,F,F,F,F,F⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩]))) else (if o <= 28 then (if o <= 26 then (if o <= 25 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 27 then [⟨T,T,T,T,F,T,T,T,F,T,T,T,T,F,F⟩,⟨T,T,T,T,T,T,T,T,F,F,T,T,F,T,F⟩,⟨T,T,T,T,F,T,T,T,T,F,T,F,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,F,F,F,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,F,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,F,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,F,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩])) else (if o <= 30 then (if o <= 29 then [⟨T,T,T,T,T,F,T,T,F,F,T,T,F,F,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,F,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,F,T,F⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,F,F,F,F,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,F,T,F,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,F,T,F,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,F,T,F,T⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,F,F,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,F,F,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,F,F,T,T⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,F,T,F,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,F,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,F,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,F,T,T,T,T,F,F⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,F,F⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,F,F⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,F,F⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,F,F⟩,⟨T,T,T,T,T,T,T,T,F,F,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,T,T,F⟩,⟨T,T,T,T,T,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,F,T,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,F,F,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,F,F,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,F,F,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,F,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,F,F,T,T⟩,⟨T,T,F,T,T,T,T,T,F,T,T,T,F,T,T⟩,⟨T,T,F,T,T,F,T,T,T,T,T,T,F,T,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 31 then [⟨T,T,T,T,T,F,T,T,F,F,T,T,F,F,F⟩,⟨T,T,T,T,F,T,T,F,T,F,T,F,T,F,F⟩,⟨T,T,T,T,T,T,T,T,T,T,F,F,F,T,F⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,F,T,F⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,T,T,F⟩,⟨T,T,T,T,T,T,F,F,F,T,T,T,T,T,F⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,T,F⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,T,F⟩,⟨T,T,F,T,F,F,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,F,F,F,F,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,F,F,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,F,T,F,T⟩,⟨T,T,F,T,T,T,T,F,F,T,T,T,T,F,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,F,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,F,T⟩,⟨T,T,T,F,F,F,T,T,T,T,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,F,F,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,F,F,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,F,F,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,F,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,F,F,T,T⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,T,T,F,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,F,T,T⟩,⟨T,T,F,T,T,T,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,F,F,T,T,T,T,T,T,F,T,T⟩,⟨T,T,F,T,T,F,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,F,F,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,F,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,F,F,T,T,T,T,T,F,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,F,F,F,F,T,T,T,T,T⟩,⟨T,T,T,F,F,F,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,F,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,F,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,T,F,T,T,T,T,T,T⟩,⟨T,T,F,T,T,F,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,F,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,F,T,F,F,F,F⟩,⟨T,T,T,T,T,T,T,T,F,T,T,F,F,F,F⟩,⟨T,T,T,T,T,T,T,F,T,T,T,F,F,F,F⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,F,F,F⟩,⟨T,T,T,T,F,T,T,T,T,T,T,F,F,F,F⟩,⟨T,T,F,T,T,T,T,T,T,T,T,F,F,F,F⟩,⟨T,T,F,T,F,T,T,T,F,F,T,T,F,F,F⟩,⟨T,T,F,T,T,F,T,F,T,F,T,T,F,F,F⟩,⟨T,T,F,T,F,T,T,F,T,F,T,T,F,F,F⟩,⟨T,T,T,T,F,F,T,F,F,T,T,T,F,F,F⟩,⟨T,T,F,T,F,T,T,F,F,T,T,T,F,F,F⟩,⟨T,T,F,T,F,F,T,F,T,T,T,T,F,F,F⟩,⟨T,T,F,T,T,F,T,T,F,F,T,F,T,F,F⟩,⟨T,T,F,T,F,T,T,T,F,F,T,F,T,F,F⟩,⟨T,T,F,T,T,F,T,F,T,F,T,F,T,F,F⟩,⟨T,T,T,T,F,F,T,F,F,T,T,F,T,F,F⟩,⟨T,T,F,T,T,F,T,F,F,T,T,F,T,F,F⟩,⟨T,T,F,T,F,F,T,T,F,T,T,F,T,F,F⟩,⟨T,T,T,T,T,T,T,F,F,F,T,T,T,F,F⟩,⟨T,T,T,T,F,F,T,T,T,F,T,T,T,F,F⟩,⟨T,T,F,T,F,F,T,F,F,T,T,T,T,F,F⟩,⟨T,T,T,T,F,F,T,T,F,F,T,F,F,T,F⟩,⟨T,T,F,T,F,T,T,T,F,F,T,F,F,T,F⟩,⟨T,T,T,T,F,F,T,F,T,F,T,F,F,T,F⟩,⟨T,T,F,T,T,F,T,F,T,F,T,F,F,T,F⟩,⟨T,T,F,T,F,F,T,T,T,F,T,F,F,T,F⟩,⟨T,T,T,T,F,F,T,F,F,T,T,F,F,T,F⟩,⟨T,T,T,T,T,T,T,F,F,F,T,T,F,T,F⟩,⟨T,T,F,T,F,F,T,F,T,F,T,T,F,T,F⟩,⟨T,T,F,T,T,F,T,T,F,T,T,T,F,T,F⟩,⟨T,T,T,T,T,T,T,F,F,F,T,F,T,T,F⟩,⟨T,T,F,T,F,F,T,T,F,F,T,F,T,T,F⟩,⟨T,T,F,T,F,T,T,F,T,T,T,F,T,T,F⟩,⟨T,T,T,T,T,F,T,F,F,F,T,T,T,T,F⟩,⟨T,T,T,T,F,T,T,F,F,F,T,T,T,T,F⟩,⟨T,T,F,T,T,T,T,F,F,F,T,T,T,T,F⟩,⟨T,T,T,T,T,F,T,F,F,F,T,F,F,F,T⟩,⟨T,T,T,T,F,T,T,F,F,F,T,F,F,F,T⟩,⟨T,T,F,T,T,T,T,F,F,F,T,F,F,F,T⟩,⟨T,T,F,T,F,T,T,T,F,F,T,F,F,F,T⟩,⟨T,T,F,T,T,F,T,F,T,F,T,F,F,F,T⟩,⟨T,T,T,T,F,F,T,F,F,T,T,F,F,F,T⟩,⟨T,T,F,T,F,T,T,F,F,F,T,T,F,F,T⟩,⟨T,T,T,T,F,F,T,T,T,F,T,T,F,F,T⟩,⟨T,T,F,T,T,F,T,T,F,T,T,T,F,F,T⟩,⟨T,T,F,T,T,F,T,F,F,F,T,F,T,F,T⟩,⟨T,T,T,T,F,F,T,T,T,F,T,F,T,F,T⟩,⟨T,T,F,T,F,T,T,F,T,T,T,F,T,F,T⟩,⟨T,T,T,T,F,F,T,T,F,F,T,T,T,F,T⟩,⟨T,T,T,T,F,F,T,F,T,F,T,T,T,F,T⟩,⟨T,T,F,T,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,F,F,T,F,F,F,T,F,F,T,T⟩,⟨T,T,F,T,T,F,T,T,F,T,T,F,F,T,T⟩,⟨T,T,F,T,F,T,T,F,T,T,T,F,F,T,T⟩,⟨T,T,F,T,T,F,T,T,F,F,T,T,F,T,T⟩,⟨T,T,F,T,T,F,T,F,F,T,T,T,F,T,T⟩,⟨T,T,F,T,F,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,F,T,F,T,T,F,T,F,T,F,T,T,T⟩,⟨T,T,F,T,F,T,T,F,F,T,T,F,T,T,T⟩,⟨T,T,F,T,F,F,T,F,T,T,T,F,T,T,T⟩])))))
private def uTbl_7 (o : Nat) : List Mask15 := (if o <= 16 then (if o <= 8 then (if o <= 4 then (if o <= 2 then (if o <= 1 then (if o <= 0 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 3 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 6 then (if o <= 5 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 7 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]))) else (if o <= 12 then (if o <= 10 then (if o <= 9 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 11 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 14 then (if o <= 13 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 15 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])))) else (if o <= 24 then (if o <= 20 then (if o <= 18 then (if o <= 17 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,F,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 19 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 22 then (if o <= 21 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 23 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,F,F⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,F,F⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,F,T,F⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,F,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,F,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,F,F,F,F,F⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩]))) else (if o <= 28 then (if o <= 26 then (if o <= 25 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 27 then [⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,F⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 30 then (if o <= 29 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,F,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,F,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 31 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,F,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,F,F⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,F,F⟩,⟨T,T,T,T,T,T,T,T,F,F,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,T,T,F⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,T,F⟩,⟨T,T,T,T,T,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,F,T,T,T,T,F,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,F,T,T⟩,⟨T,T,T,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,F,T,T,T,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,F,T,T⟩,⟨T,T,F,T,T,F,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,T,T⟩,⟨T,T,F,T,T,F,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,F,F,F,F⟩,⟨T,T,T,T,T,F,T,T,F,F,T,T,F,F,F⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,F,F,F⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,F,F,F⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,F,F,F⟩,⟨T,T,T,T,F,T,T,F,T,F,T,F,T,F,F⟩,⟨T,T,T,T,T,T,T,T,F,T,T,F,T,F,F⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,T,F,F⟩,⟨T,T,F,T,T,T,T,T,T,T,T,F,T,F,F⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,F,F⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,F,F⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,F,F⟩,⟨T,T,F,T,T,T,T,T,F,T,T,T,T,F,F⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,F,F⟩,⟨T,T,F,T,T,T,T,F,T,T,T,T,T,F,F⟩,⟨T,T,T,T,F,F,T,T,T,T,T,T,T,F,F⟩,⟨T,T,F,T,T,F,T,T,T,T,T,T,T,F,F⟩,⟨T,T,F,T,F,T,T,T,T,T,T,T,T,F,F⟩,⟨T,T,T,T,T,T,T,T,T,F,T,F,F,T,F⟩,⟨T,T,F,T,T,T,T,F,F,T,T,F,F,T,F⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,F,T,F⟩,⟨T,T,T,T,F,T,T,T,T,T,T,F,F,T,F⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,F,T,F⟩,⟨T,T,T,T,F,T,T,T,T,F,T,T,F,T,F⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,F,T,F⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,F,T,F⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,F,T,F⟩,⟨T,T,T,T,F,T,T,F,T,T,T,T,F,T,F⟩,⟨T,T,T,T,F,F,T,T,T,T,T,T,F,T,F⟩,⟨T,T,F,T,T,F,T,T,T,T,T,T,F,T,F⟩,⟨T,T,F,T,F,T,T,T,T,T,T,T,F,T,F⟩,⟨T,T,T,T,T,T,T,T,F,F,T,F,T,T,F⟩,⟨T,T,T,T,T,F,T,T,T,F,T,F,T,T,F⟩,⟨T,T,F,T,T,T,T,T,T,F,T,F,T,T,F⟩,⟨T,T,T,T,T,F,T,T,F,T,T,F,T,T,F⟩,⟨T,T,T,T,F,T,T,T,F,T,T,F,T,T,F⟩,⟨T,T,T,T,T,F,T,F,T,T,T,F,T,T,F⟩,⟨T,T,T,T,F,F,T,T,T,T,T,F,T,T,F⟩,⟨T,T,F,T,T,F,T,T,T,T,T,F,T,T,F⟩,⟨T,T,F,T,F,T,T,T,T,T,T,F,T,T,F⟩,⟨T,T,T,T,T,T,T,F,F,F,T,T,T,T,F⟩,⟨T,T,T,T,F,T,T,T,F,F,T,T,T,T,F⟩,⟨T,T,F,T,T,T,T,T,F,F,T,T,T,T,F⟩,⟨T,T,T,T,T,F,T,F,T,F,T,T,T,T,F⟩,⟨T,T,F,T,T,T,T,F,T,F,T,T,T,T,F⟩,⟨T,T,T,T,F,F,T,T,T,F,T,T,T,T,F⟩,⟨T,T,F,T,T,F,T,T,T,F,T,T,T,T,F⟩,⟨T,T,F,T,F,T,T,T,T,F,T,T,T,T,F⟩,⟨T,T,T,T,T,F,T,F,F,T,T,T,T,T,F⟩,⟨T,T,T,T,F,T,T,F,F,T,T,T,T,T,F⟩,⟨T,T,T,T,F,F,T,T,F,T,T,T,T,T,F⟩,⟨T,T,F,T,T,F,T,T,F,T,T,T,T,T,F⟩,⟨T,T,F,T,F,T,T,T,F,T,T,T,T,T,F⟩,⟨T,T,T,T,F,F,T,F,T,T,T,T,T,T,F⟩,⟨T,T,F,T,T,F,T,F,T,T,T,T,T,T,F⟩,⟨T,T,F,T,F,T,T,F,T,T,T,T,T,T,F⟩,⟨T,T,F,T,F,F,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,F,T,F,F,F,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,F,F,F,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,F,F,F,T⟩,⟨T,T,F,T,F,F,T,T,T,T,T,F,F,F,T⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,F,F,T⟩,⟨T,T,T,T,F,T,T,T,T,F,T,T,F,F,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,F,F,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,F,F,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,F,F,T⟩,⟨T,T,F,T,T,T,T,T,F,T,T,T,F,F,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,F,F,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,T,F,F,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,T,F,F,T⟩,⟨T,T,T,T,T,T,T,T,F,F,T,F,T,F,T⟩,⟨T,T,T,T,T,F,T,T,T,F,T,F,T,F,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,F,T,F,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,F,T,F,T⟩,⟨T,T,T,T,T,F,T,T,F,T,T,F,T,F,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,F,T,F,T⟩,⟨T,T,F,T,T,T,T,T,F,T,T,F,T,F,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,F,T,F,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,F,T,F,T⟩,⟨T,T,T,T,T,T,T,F,F,F,T,T,T,F,T⟩,⟨T,T,T,T,F,T,T,T,F,F,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,T,F,F,T,T,T,F,T⟩,⟨T,T,T,T,T,F,T,F,T,F,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,F,T,F,T,T,T,F,T⟩,⟨T,T,T,T,F,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,F,T,T,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,F,T,F,T,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,T,F,T,F,F,T,T,T,T,F,T⟩,⟨T,T,T,T,F,T,T,F,F,T,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,F,F,T,T,T,T,F,T⟩,⟨T,T,T,T,F,F,T,T,F,T,T,T,T,F,T⟩,⟨T,T,F,T,T,F,T,T,F,T,T,T,T,F,T⟩,⟨T,T,F,T,F,T,T,T,F,T,T,T,T,F,T⟩,⟨T,T,T,T,F,F,T,F,T,T,T,T,T,F,T⟩,⟨T,T,F,T,T,F,T,F,T,T,T,T,T,F,T⟩,⟨T,T,F,T,F,T,T,F,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,F,F,T,F,F,T,T⟩,⟨T,T,T,T,T,T,T,F,T,F,T,F,F,T,T⟩,⟨T,T,T,T,T,F,T,T,T,F,T,F,F,T,T⟩,⟨T,T,T,T,F,T,T,T,T,F,T,F,F,T,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,F,F,T,T⟩,⟨T,T,T,T,T,F,T,T,F,T,T,F,F,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,F,F,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,F,F,T,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,F,F,T,T⟩,⟨T,T,T,T,T,T,T,F,F,F,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,T,F,F,T,T,F,T,T⟩,⟨T,T,F,T,T,T,T,T,F,F,T,T,F,T,T⟩,⟨T,T,T,T,T,F,T,F,T,F,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,F,T,F,T,T,F,T,T⟩,⟨T,T,F,T,T,T,T,F,T,F,T,T,F,T,T⟩,⟨T,T,T,T,F,F,T,T,T,F,T,T,F,T,T⟩,⟨T,T,F,T,T,F,T,T,T,F,T,T,F,T,T⟩,⟨T,T,F,T,F,T,T,T,T,F,T,T,F,T,T⟩,⟨T,T,T,T,T,F,T,F,F,T,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,F,F,T,T,T,F,T,T⟩,⟨T,T,T,T,F,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,F,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,F,T,F,T,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,F,F,T,F,T,T,T,T,F,T,T⟩,⟨T,T,F,T,T,F,T,F,T,T,T,T,F,T,T⟩,⟨T,T,F,T,F,T,T,F,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,F,F,F,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,F,F,T,F,T,T,T⟩,⟨T,T,T,T,F,T,T,T,F,F,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,T,F,F,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,F,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,F,T,F,T,F,T,T,T⟩,⟨T,T,T,T,F,F,T,T,T,F,T,F,T,T,T⟩,⟨T,T,F,T,T,F,T,T,T,F,T,F,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,F,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,F,F,T,T,F,T,T,T⟩,⟨T,T,T,T,F,T,T,F,F,T,T,F,T,T,T⟩,⟨T,T,T,T,F,F,T,T,F,T,T,F,T,T,T⟩,⟨T,T,F,T,T,F,T,T,F,T,T,F,T,T,T⟩,⟨T,T,F,T,F,T,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,F,F,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,F,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,F,F,T,F,F,F,T,T,T,T,T⟩])))))
private def uTbl_8 (o : Nat) : List Mask15 := (if o <= 16 then (if o <= 8 then (if o <= 4 then (if o <= 2 then (if o <= 1 then (if o <= 0 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 3 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 6 then (if o <= 5 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 7 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]))) else (if o <= 12 then (if o <= 10 then (if o <= 9 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 11 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 14 then (if o <= 13 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 15 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])))) else (if o <= 24 then (if o <= 20 then (if o <= 18 then (if o <= 17 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 19 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 22 then (if o <= 21 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 23 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩]))) else (if o <= 28 then (if o <= 26 then (if o <= 25 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 27 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 30 then (if o <= 29 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 31 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,F,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,F,F⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,F,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,F,T,F⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,F,T,F⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,T,T,F⟩,⟨T,T,T,T,T,T,T,T,F,F,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,T,T,F⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,T,F⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,T,F⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,T,F⟩,⟨T,T,T,T,F,F,T,T,T,T,T,T,T,T,F⟩,⟨T,T,F,T,T,F,T,T,T,T,T,T,T,T,F⟩,⟨T,T,F,T,F,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,F,F,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,F,F,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,F,T,F,T⟩,⟨T,T,T,T,T,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,F,T,T,T,T,F,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,F,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,T,F,T,T,T,T,F,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,T,T,F,T⟩,⟨T,T,T,T,F,F,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,F,F,T,T⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,T,T,F,T,T,F,T,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,F,T,T⟩,⟨T,T,T,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,F,T,T⟩,⟨T,T,F,T,T,T,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,T,F,T,T⟩,⟨T,T,F,T,T,F,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,F,F,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,F,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,F,F,F,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,T,T,F,T,T,T,T,T⟩,⟨T,T,F,T,T,F,T,T,F,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,F,T,T,T,T,T,T,T⟩])))))
private def uTbl_9 (o : Nat) : List Mask15 := (if o <= 16 then (if o <= 8 then (if o <= 4 then (if o <= 2 then (if o <= 1 then (if o <= 0 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 3 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 6 then (if o <= 5 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 7 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]))) else (if o <= 12 then (if o <= 10 then (if o <= 9 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 11 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 14 then (if o <= 13 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 15 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])))) else (if o <= 24 then (if o <= 20 then (if o <= 18 then (if o <= 17 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 19 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 22 then (if o <= 21 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 23 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]))) else (if o <= 28 then (if o <= 26 then (if o <= 25 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 27 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 30 then (if o <= 29 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 31 then [⟨T,T,T,T,T,T,T,T,T,F,T,T,T,F,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,F,F,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,F,F⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,F,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,F,T,F⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,F,T,F⟩,⟨T,T,T,T,T,T,T,F,T,T,T,F,T,T,F⟩,⟨T,T,T,T,T,T,T,T,F,F,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,T,F⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,F,F,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,F,F,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,F,T,F,T⟩,⟨T,T,T,T,T,F,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,F,T,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,F,T⟩,⟨T,T,T,T,F,F,T,T,T,T,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,F,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,F,T,T⟩,⟨T,T,T,T,T,F,T,T,F,T,T,T,F,T,T⟩,⟨T,T,F,T,T,T,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,F,T,T⟩,⟨T,T,F,T,T,F,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,F,F,F,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,F,F,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,F,T,F,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,T,T,F,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,F,F,T,T,T,T,T,T⟩,⟨T,T,F,T,T,F,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,F,F,T,T,T,T,T,T,T,T,T⟩])))))
private def uTbl_10 (o : Nat) : List Mask15 := (if o <= 16 then (if o <= 8 then (if o <= 4 then (if o <= 2 then (if o <= 1 then (if o <= 0 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 3 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 6 then (if o <= 5 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 7 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]))) else (if o <= 12 then (if o <= 10 then (if o <= 9 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 11 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 14 then (if o <= 13 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 15 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])))) else (if o <= 24 then (if o <= 20 then (if o <= 18 then (if o <= 17 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 19 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 22 then (if o <= 21 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 23 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]))) else (if o <= 28 then (if o <= 26 then (if o <= 25 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 27 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 30 then (if o <= 29 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 31 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,F,T,T,T,T,T,T,T,T,T,T⟩])))))
private def uTbl_11 (o : Nat) : List Mask15 := (if o <= 16 then (if o <= 8 then (if o <= 4 then (if o <= 2 then (if o <= 1 then (if o <= 0 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 3 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 6 then (if o <= 5 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 7 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]))) else (if o <= 12 then (if o <= 10 then (if o <= 9 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 11 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 14 then (if o <= 13 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 15 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])))) else (if o <= 24 then (if o <= 20 then (if o <= 18 then (if o <= 17 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 19 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 22 then (if o <= 21 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 23 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]))) else (if o <= 28 then (if o <= 26 then (if o <= 25 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 27 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 30 then (if o <= 29 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 31 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩])))))
private def uTbl_12 (o : Nat) : List Mask15 := (if o <= 16 then (if o <= 8 then (if o <= 4 then (if o <= 2 then (if o <= 1 then (if o <= 0 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 3 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 6 then (if o <= 5 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 7 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]))) else (if o <= 12 then (if o <= 10 then (if o <= 9 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 11 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 14 then (if o <= 13 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 15 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])))) else (if o <= 24 then (if o <= 20 then (if o <= 18 then (if o <= 17 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 19 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 22 then (if o <= 21 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 23 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]))) else (if o <= 28 then (if o <= 26 then (if o <= 25 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 27 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 30 then (if o <= 29 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 31 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩])))))
private def uTbl_13 (o : Nat) : List Mask15 := (if o <= 16 then (if o <= 8 then (if o <= 4 then (if o <= 2 then (if o <= 1 then (if o <= 0 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 3 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 6 then (if o <= 5 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 7 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]))) else (if o <= 12 then (if o <= 10 then (if o <= 9 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 11 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 14 then (if o <= 13 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 15 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])))) else (if o <= 24 then (if o <= 20 then (if o <= 18 then (if o <= 17 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 19 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 22 then (if o <= 21 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 23 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]))) else (if o <= 28 then (if o <= 26 then (if o <= 25 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 27 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩])) else (if o <= 30 then (if o <= 29 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩]) else (if o <= 31 then [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,T⟩] else [⟨T,T,T,T,T,T,T,T,T,T,T,T,T,T,F⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,T,F,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,T,F,T,T⟩,⟨T,T,T,T,T,T,T,T,T,T,T,F,T,T,T⟩,⟨T,T,T,T,T,T,T,T,T,F,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,T,F,T,T,T,T,T,T⟩,⟨T,T,T,T,T,T,T,F,T,T,T,T,T,T,T⟩,⟨T,T,T,T,T,F,T,T,T,T,T,T,T,T,T⟩,⟨T,T,T,T,F,T,T,T,T,T,T,T,T,T,T⟩,⟨T,T,F,T,T,T,T,T,T,T,T,T,T,T,T⟩])))))
private def uTbl (s o : Nat) : List Mask15 := (if s <= 6 then (if s <= 3 then (if s <= 1 then (if s <= 0 then [] else uTbl_1 o) else (if s <= 2 then uTbl_2 o else uTbl_3 o)) else (if s <= 5 then (if s <= 4 then uTbl_4 o else uTbl_5 o) else uTbl_6 o)) else (if s <= 10 then (if s <= 8 then (if s <= 7 then uTbl_7 o else uTbl_8 o) else (if s <= 9 then uTbl_9 o else uTbl_10 o)) else (if s <= 12 then (if s <= 11 then uTbl_11 o else uTbl_12 o) else uTbl_13 o)))

private def allDomMap (p : Nat) (L target : List Mask15) : Bool :=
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

private theorem stab_ok_1 : (allBelowD 6 33 fun o => checkStabSO 1 o) = true := rfl
private theorem stab_ok_2 : (allBelowD 6 33 fun o => checkStabSO 2 o) = true := rfl
private theorem stab_ok_3 : (allBelowD 6 33 fun o => checkStabSO 3 o) = true := rfl
private theorem stab_ok_4 : (allBelowD 6 33 fun o => checkStabSO 4 o) = true := rfl
private theorem stab_ok_5 : (allBelowD 6 33 fun o => checkStabSO 5 o) = true := rfl
private theorem stab_ok_6 : (allBelowD 6 33 fun o => checkStabSO 6 o) = true := rfl
private theorem stab_ok_7 : (allBelowD 6 33 fun o => checkStabSO 7 o) = true := rfl
private theorem stab_ok_8 : (allBelowD 6 33 fun o => checkStabSO 8 o) = true := rfl
private theorem stab_ok_9 : (allBelowD 6 33 fun o => checkStabSO 9 o) = true := rfl
private theorem stab_ok_10 : (allBelowD 6 33 fun o => checkStabSO 10 o) = true := rfl
private theorem stab_ok_11 : (allBelowD 6 33 fun o => checkStabSO 11 o) = true := rfl
private theorem stab_ok_12 : (allBelowD 6 33 fun o => checkStabSO 12 o) = true := rfl
private theorem stab_ok_13 : (allBelowD 6 33 fun o => checkStabSO 13 o) = true := rfl
private theorem stab_ok (s : Fin 14) (o : Fin 33) (hs : 1 ≤ s.val) : checkStabSO s.val o.val = true := by
  fin_cases s
  · omega
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) stab_ok_1 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) stab_ok_2 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) stab_ok_3 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) stab_ok_4 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) stab_ok_5 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) stab_ok_6 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) stab_ok_7 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) stab_ok_8 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) stab_ok_9 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) stab_ok_10 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) stab_ok_11 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) stab_ok_12 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) stab_ok_13 o.val o.isLt

private theorem checkMono_ok : (allBelowD 4 14 fun s => allBelowD 6 33 fun o => checkMonoSO s o) = true := rfl
private theorem mono_ok (s : Fin 14) (o : Fin 33) : checkMonoSO s.val o.val = true :=
  allBelowD_spec (by omega : 33 ≤ 2 ^ 6) (allBelowD_spec (by omega : 14 ≤ 2 ^ 4) checkMono_ok s.val s.isLt) o.val o.isLt

private theorem and_ok_2 : (allBelowD 6 33 fun o => checkAndSO 2 o) = true := rfl
private theorem and_ok_3 : (allBelowD 6 33 fun o => checkAndSO 3 o) = true := rfl
private theorem and_ok_4 : (allBelowD 6 33 fun o => checkAndSO 4 o) = true := rfl
private theorem and_ok_5 : (allBelowD 6 33 fun o => checkAndSO 5 o) = true := rfl
private theorem and_ok_6 : (allBelowD 6 33 fun o => checkAndSO 6 o) = true := rfl
private theorem and_ok_7 : (allBelowD 6 33 fun o => checkAndSO 7 o) = true := rfl
private theorem and_ok_8 : (allBelowD 6 33 fun o => checkAndSO 8 o) = true := rfl
private theorem and_ok_9 : (allBelowD 6 33 fun o => checkAndSO 9 o) = true := rfl
private theorem and_ok_10 : (allBelowD 6 33 fun o => checkAndSO 10 o) = true := rfl
private theorem and_ok_11 : (allBelowD 6 33 fun o => checkAndSO 11 o) = true := rfl
private theorem and_ok_12 : (allBelowD 6 33 fun o => checkAndSO 12 o) = true := rfl
private theorem and_ok_13 : (allBelowD 6 33 fun o => checkAndSO 13 o) = true := rfl
private theorem and_ok (s : Fin 14) (o : Fin 33) : checkAndSO s.val o.val = true := by
  fin_cases s
  · rfl
  · rfl
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) and_ok_2 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) and_ok_3 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) and_ok_4 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) and_ok_5 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) and_ok_6 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) and_ok_7 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) and_ok_8 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) and_ok_9 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) and_ok_10 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) and_ok_11 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) and_ok_12 o.val o.isLt
  · exact allBelowD_spec (by omega : 33 ≤ 2 ^ 6) and_ok_13 o.val o.isLt

private theorem or_ok_2_0 : checkOrSO 2 0 = true := rfl
private theorem or_ok_2_1 : checkOrSO 2 1 = true := rfl
private theorem or_ok_2_2 : checkOrSO 2 2 = true := rfl
private theorem or_ok_2_3 : checkOrSO 2 3 = true := rfl
private theorem or_ok_2_4 : checkOrSO 2 4 = true := rfl
private theorem or_ok_2_5 : checkOrSO 2 5 = true := rfl
private theorem or_ok_2_6 : checkOrSO 2 6 = true := rfl
private theorem or_ok_2_7 : checkOrSO 2 7 = true := rfl
private theorem or_ok_2_8 : checkOrSO 2 8 = true := rfl
private theorem or_ok_2_9 : checkOrSO 2 9 = true := rfl
private theorem or_ok_2_10 : checkOrSO 2 10 = true := rfl
private theorem or_ok_2_11 : checkOrSO 2 11 = true := rfl
private theorem or_ok_2_12 : checkOrSO 2 12 = true := rfl
private theorem or_ok_2_13 : checkOrSO 2 13 = true := rfl
private theorem or_ok_2_14 : checkOrSO 2 14 = true := rfl
private theorem or_ok_2_15 : checkOrSO 2 15 = true := rfl
private theorem or_ok_2_16 : checkOrSO 2 16 = true := rfl
private theorem or_ok_2_17 : checkOrSO 2 17 = true := rfl
private theorem or_ok_2_18 : checkOrSO 2 18 = true := rfl
private theorem or_ok_2_19 : checkOrSO 2 19 = true := rfl
private theorem or_ok_2_20 : checkOrSO 2 20 = true := rfl
private theorem or_ok_2_21 : checkOrSO 2 21 = true := rfl
private theorem or_ok_2_22 : checkOrSO 2 22 = true := rfl
private theorem or_ok_2_23 : checkOrSO 2 23 = true := rfl
private theorem or_ok_2_24 : checkOrSO 2 24 = true := rfl
private theorem or_ok_2_25 : checkOrSO 2 25 = true := rfl
private theorem or_ok_2_26 : checkOrSO 2 26 = true := rfl
private theorem or_ok_2_27 : checkOrSO 2 27 = true := rfl
private theorem or_ok_2_28 : checkOrSO 2 28 = true := rfl
private theorem or_ok_2_29 : checkOrSO 2 29 = true := rfl
private theorem or_ok_2_30 : checkOrSO 2 30 = true := rfl
private theorem or_ok_2_31 : checkOrSO 2 31 = true := rfl
private theorem or_ok_2_32 : checkOrSO 2 32 = true := rfl
private theorem or_ok_3_1 : checkOrSO 3 1 = true := rfl
private theorem or_ok_3_2 : checkOrSO 3 2 = true := rfl
private theorem or_ok_3_3 : checkOrSO 3 3 = true := rfl
private theorem or_ok_3_4 : checkOrSO 3 4 = true := rfl
private theorem or_ok_3_5 : checkOrSO 3 5 = true := rfl
private theorem or_ok_3_6 : checkOrSO 3 6 = true := rfl
private theorem or_ok_3_7 : checkOrSO 3 7 = true := rfl
private theorem or_ok_3_8 : checkOrSO 3 8 = true := rfl
private theorem or_ok_3_9 : checkOrSO 3 9 = true := rfl
private theorem or_ok_3_10 : checkOrSO 3 10 = true := rfl
private theorem or_ok_3_11 : checkOrSO 3 11 = true := rfl
private theorem or_ok_3_12 : checkOrSO 3 12 = true := rfl
private theorem or_ok_3_13 : checkOrSO 3 13 = true := rfl
private theorem or_ok_3_14 : checkOrSO 3 14 = true := rfl
private theorem or_ok_3_15 : checkOrSO 3 15 = true := rfl
private theorem or_ok_3_16 : checkOrSO 3 16 = true := rfl
private theorem or_ok_3_17 : checkOrSO 3 17 = true := rfl
private theorem or_ok_3_18 : checkOrSO 3 18 = true := rfl
private theorem or_ok_3_19 : checkOrSO 3 19 = true := rfl
private theorem or_ok_3_20 : checkOrSO 3 20 = true := rfl
private theorem or_ok_3_21 : checkOrSO 3 21 = true := rfl
private theorem or_ok_3_22 : checkOrSO 3 22 = true := rfl
private theorem or_ok_3_23 : checkOrSO 3 23 = true := rfl
private theorem or_ok_3_24 : checkOrSO 3 24 = true := rfl
private theorem or_ok_3_25 : checkOrSO 3 25 = true := rfl
private theorem or_ok_3_26 : checkOrSO 3 26 = true := rfl
private theorem or_ok_3_27 : checkOrSO 3 27 = true := rfl
private theorem or_ok_3_28 : checkOrSO 3 28 = true := rfl
private theorem or_ok_3_29 : checkOrSO 3 29 = true := rfl
private theorem or_ok_3_30 : checkOrSO 3 30 = true := rfl
private theorem or_ok_3_31 : checkOrSO 3 31 = true := rfl
private theorem or_ok_3_32 : checkOrSO 3 32 = true := rfl
private theorem or_ok_4_2 : checkOrSO 4 2 = true := rfl
private theorem or_ok_4_3 : checkOrSO 4 3 = true := rfl
private theorem or_ok_4_4 : checkOrSO 4 4 = true := rfl
private theorem or_ok_4_5 : checkOrSO 4 5 = true := rfl
private theorem or_ok_4_6 : checkOrSO 4 6 = true := rfl
private theorem or_ok_4_7 : checkOrSO 4 7 = true := rfl
private theorem or_ok_4_8 : checkOrSO 4 8 = true := rfl
private theorem or_ok_4_9 : checkOrSO 4 9 = true := rfl
private theorem or_ok_4_10 : checkOrSO 4 10 = true := rfl
private theorem or_ok_4_11 : checkOrSO 4 11 = true := rfl
private theorem or_ok_4_12 : checkOrSO 4 12 = true := rfl
private theorem or_ok_4_13 : checkOrSO 4 13 = true := rfl
private theorem or_ok_4_14 : checkOrSO 4 14 = true := rfl
private theorem or_ok_4_15 : checkOrSO 4 15 = true := rfl
private theorem or_ok_4_16 : checkOrSO 4 16 = true := rfl
private theorem or_ok_4_17 : checkOrSO 4 17 = true := rfl
private theorem or_ok_4_18 : checkOrSO 4 18 = true := rfl
private theorem or_ok_4_19 : checkOrSO 4 19 = true := rfl
private theorem or_ok_4_20 : checkOrSO 4 20 = true := rfl
private theorem or_ok_4_21 : checkOrSO 4 21 = true := rfl
private theorem or_ok_4_22 : checkOrSO 4 22 = true := rfl
private theorem or_ok_4_23 : checkOrSO 4 23 = true := rfl
private theorem or_ok_4_24 : checkOrSO 4 24 = true := rfl
private theorem or_ok_4_25 : checkOrSO 4 25 = true := rfl
private theorem or_ok_4_26 : checkOrSO 4 26 = true := rfl
private theorem or_ok_4_27 : checkOrSO 4 27 = true := rfl
private theorem or_ok_4_28 : checkOrSO 4 28 = true := rfl
private theorem or_ok_4_29 : checkOrSO 4 29 = true := rfl
private theorem or_ok_4_30 : checkOrSO 4 30 = true := rfl
private theorem or_ok_4_31 : checkOrSO 4 31 = true := rfl
private theorem or_ok_4_32 : checkOrSO 4 32 = true := rfl
private theorem or_ok_5_2 : checkOrSO 5 2 = true := rfl
private theorem or_ok_5_3 : checkOrSO 5 3 = true := rfl
private theorem or_ok_5_7 : checkOrSO 5 7 = true := rfl
private theorem or_ok_5_8 : checkOrSO 5 8 = true := rfl
private theorem or_ok_5_9 : checkOrSO 5 9 = true := rfl
private theorem or_ok_5_10 : checkOrSO 5 10 = true := rfl
private theorem or_ok_5_12 : checkOrSO 5 12 = true := rfl
private theorem or_ok_5_13 : checkOrSO 5 13 = true := rfl
private theorem or_ok_5_14 : checkOrSO 5 14 = true := rfl
private theorem or_ok_5_15 : checkOrSO 5 15 = true := rfl
private theorem or_ok_5_16 : checkOrSO 5 16 = true := rfl
private theorem or_ok_5_17 : checkOrSO 5 17 = true := rfl
private theorem or_ok_5_18 : checkOrSO 5 18 = true := rfl
private theorem or_ok_5_19 : checkOrSO 5 19 = true := rfl
private theorem or_ok_5_20 : checkOrSO 5 20 = true := rfl
private theorem or_ok_5_21 : checkOrSO 5 21 = true := rfl
private theorem or_ok_5_22 : checkOrSO 5 22 = true := rfl
private theorem or_ok_5_23 : checkOrSO 5 23 = true := rfl
private theorem or_ok_5_24 : checkOrSO 5 24 = true := rfl
private theorem or_ok_5_25 : checkOrSO 5 25 = true := rfl
private theorem or_ok_5_26 : checkOrSO 5 26 = true := rfl
private theorem or_ok_5_27 : checkOrSO 5 27 = true := rfl
private theorem or_ok_5_28 : checkOrSO 5 28 = true := rfl
private theorem or_ok_5_29 : checkOrSO 5 29 = true := rfl
private theorem or_ok_5_30 : checkOrSO 5 30 = true := rfl
private theorem or_ok_5_31 : checkOrSO 5 31 = true := rfl
private theorem or_ok_5_32 : checkOrSO 5 32 = true := rfl
private theorem or_ok_6_3 : checkOrSO 6 3 = true := rfl
private theorem or_ok_6_7 : checkOrSO 6 7 = true := rfl
private theorem or_ok_6_8 : checkOrSO 6 8 = true := rfl
private theorem or_ok_6_9 : checkOrSO 6 9 = true := rfl
private theorem or_ok_6_10 : checkOrSO 6 10 = true := rfl
private theorem or_ok_6_12 : checkOrSO 6 12 = true := rfl
private theorem or_ok_6_13 : checkOrSO 6 13 = true := rfl
private theorem or_ok_6_14 : checkOrSO 6 14 = true := rfl
private theorem or_ok_6_15 : checkOrSO 6 15 = true := rfl
private theorem or_ok_6_16 : checkOrSO 6 16 = true := rfl
private theorem or_ok_6_17 : checkOrSO 6 17 = true := rfl
private theorem or_ok_6_18 : checkOrSO 6 18 = true := rfl
private theorem or_ok_6_19 : checkOrSO 6 19 = true := rfl
private theorem or_ok_6_20 : checkOrSO 6 20 = true := rfl
private theorem or_ok_6_21 : checkOrSO 6 21 = true := rfl
private theorem or_ok_6_22 : checkOrSO 6 22 = true := rfl
private theorem or_ok_6_23 : checkOrSO 6 23 = true := rfl
private theorem or_ok_6_24 : checkOrSO 6 24 = true := rfl
private theorem or_ok_6_25 : checkOrSO 6 25 = true := rfl
private theorem or_ok_6_26 : checkOrSO 6 26 = true := rfl
private theorem or_ok_6_27 : checkOrSO 6 27 = true := rfl
private theorem or_ok_6_28 : checkOrSO 6 28 = true := rfl
private theorem or_ok_6_29 : checkOrSO 6 29 = true := rfl
private theorem or_ok_6_30 : checkOrSO 6 30 = true := rfl
private theorem or_ok_6_31 : checkOrSO 6 31 = true := rfl
private theorem or_ok_6_32 : checkOrSO 6 32 = true := rfl
private theorem or_ok_7_18 : checkOrSO 7 18 = true := rfl
private theorem or_ok_7_23 : checkOrSO 7 23 = true := rfl
private theorem or_ok_7_24 : checkOrSO 7 24 = true := rfl
private theorem or_ok_7_27 : checkOrSO 7 27 = true := rfl
private theorem or_ok_7_29 : checkOrSO 7 29 = true := rfl
private theorem or_ok_7_30 : checkOrSO 7 30 = true := rfl
private theorem or_ok_7_31 : checkOrSO 7 31 = true := rfl
private theorem or_ok_7_32 : checkOrSO 7 32 = true := rfl
private theorem or_ok_8_18 : checkOrSO 8 18 = true := rfl
private theorem or_ok_8_24 : checkOrSO 8 24 = true := rfl
private theorem or_ok_8_27 : checkOrSO 8 27 = true := rfl
private theorem or_ok_8_29 : checkOrSO 8 29 = true := rfl
private theorem or_ok_8_30 : checkOrSO 8 30 = true := rfl
private theorem or_ok_8_31 : checkOrSO 8 31 = true := rfl
private theorem or_ok_8_32 : checkOrSO 8 32 = true := rfl
private theorem or_ok_9_29 : checkOrSO 9 29 = true := rfl
private theorem or_ok_9_31 : checkOrSO 9 31 = true := rfl
private theorem or_ok_9_32 : checkOrSO 9 32 = true := rfl
private theorem or_ok_10_31 : checkOrSO 10 31 = true := rfl
private theorem or_ok_10_32 : checkOrSO 10 32 = true := rfl
private theorem or_ok_11_32 : checkOrSO 11 32 = true := rfl
private theorem or_ok_12_32 : checkOrSO 12 32 = true := rfl
private theorem or_ok_13_32 : checkOrSO 13 32 = true := rfl

private theorem or_ok_2 (o : Fin 33) : checkOrSO 2 o.val = true := by
  fin_cases o
  · exact or_ok_2_0
  · exact or_ok_2_1
  · exact or_ok_2_2
  · exact or_ok_2_3
  · exact or_ok_2_4
  · exact or_ok_2_5
  · exact or_ok_2_6
  · exact or_ok_2_7
  · exact or_ok_2_8
  · exact or_ok_2_9
  · exact or_ok_2_10
  · exact or_ok_2_11
  · exact or_ok_2_12
  · exact or_ok_2_13
  · exact or_ok_2_14
  · exact or_ok_2_15
  · exact or_ok_2_16
  · exact or_ok_2_17
  · exact or_ok_2_18
  · exact or_ok_2_19
  · exact or_ok_2_20
  · exact or_ok_2_21
  · exact or_ok_2_22
  · exact or_ok_2_23
  · exact or_ok_2_24
  · exact or_ok_2_25
  · exact or_ok_2_26
  · exact or_ok_2_27
  · exact or_ok_2_28
  · exact or_ok_2_29
  · exact or_ok_2_30
  · exact or_ok_2_31
  · exact or_ok_2_32
private theorem or_ok_3 (o : Fin 33) : checkOrSO 3 o.val = true := by
  fin_cases o
  · rfl
  · exact or_ok_3_1
  · exact or_ok_3_2
  · exact or_ok_3_3
  · exact or_ok_3_4
  · exact or_ok_3_5
  · exact or_ok_3_6
  · exact or_ok_3_7
  · exact or_ok_3_8
  · exact or_ok_3_9
  · exact or_ok_3_10
  · exact or_ok_3_11
  · exact or_ok_3_12
  · exact or_ok_3_13
  · exact or_ok_3_14
  · exact or_ok_3_15
  · exact or_ok_3_16
  · exact or_ok_3_17
  · exact or_ok_3_18
  · exact or_ok_3_19
  · exact or_ok_3_20
  · exact or_ok_3_21
  · exact or_ok_3_22
  · exact or_ok_3_23
  · exact or_ok_3_24
  · exact or_ok_3_25
  · exact or_ok_3_26
  · exact or_ok_3_27
  · exact or_ok_3_28
  · exact or_ok_3_29
  · exact or_ok_3_30
  · exact or_ok_3_31
  · exact or_ok_3_32
private theorem or_ok_4 (o : Fin 33) : checkOrSO 4 o.val = true := by
  fin_cases o
  · rfl
  · rfl
  · exact or_ok_4_2
  · exact or_ok_4_3
  · exact or_ok_4_4
  · exact or_ok_4_5
  · exact or_ok_4_6
  · exact or_ok_4_7
  · exact or_ok_4_8
  · exact or_ok_4_9
  · exact or_ok_4_10
  · exact or_ok_4_11
  · exact or_ok_4_12
  · exact or_ok_4_13
  · exact or_ok_4_14
  · exact or_ok_4_15
  · exact or_ok_4_16
  · exact or_ok_4_17
  · exact or_ok_4_18
  · exact or_ok_4_19
  · exact or_ok_4_20
  · exact or_ok_4_21
  · exact or_ok_4_22
  · exact or_ok_4_23
  · exact or_ok_4_24
  · exact or_ok_4_25
  · exact or_ok_4_26
  · exact or_ok_4_27
  · exact or_ok_4_28
  · exact or_ok_4_29
  · exact or_ok_4_30
  · exact or_ok_4_31
  · exact or_ok_4_32
private theorem or_ok_5 (o : Fin 33) : checkOrSO 5 o.val = true := by
  fin_cases o
  · rfl
  · rfl
  · exact or_ok_5_2
  · exact or_ok_5_3
  · rfl
  · rfl
  · rfl
  · exact or_ok_5_7
  · exact or_ok_5_8
  · exact or_ok_5_9
  · exact or_ok_5_10
  · rfl
  · exact or_ok_5_12
  · exact or_ok_5_13
  · exact or_ok_5_14
  · exact or_ok_5_15
  · exact or_ok_5_16
  · exact or_ok_5_17
  · exact or_ok_5_18
  · exact or_ok_5_19
  · exact or_ok_5_20
  · exact or_ok_5_21
  · exact or_ok_5_22
  · exact or_ok_5_23
  · exact or_ok_5_24
  · exact or_ok_5_25
  · exact or_ok_5_26
  · exact or_ok_5_27
  · exact or_ok_5_28
  · exact or_ok_5_29
  · exact or_ok_5_30
  · exact or_ok_5_31
  · exact or_ok_5_32
private theorem or_ok_6 (o : Fin 33) : checkOrSO 6 o.val = true := by
  fin_cases o
  · rfl
  · rfl
  · rfl
  · exact or_ok_6_3
  · rfl
  · rfl
  · rfl
  · exact or_ok_6_7
  · exact or_ok_6_8
  · exact or_ok_6_9
  · exact or_ok_6_10
  · rfl
  · exact or_ok_6_12
  · exact or_ok_6_13
  · exact or_ok_6_14
  · exact or_ok_6_15
  · exact or_ok_6_16
  · exact or_ok_6_17
  · exact or_ok_6_18
  · exact or_ok_6_19
  · exact or_ok_6_20
  · exact or_ok_6_21
  · exact or_ok_6_22
  · exact or_ok_6_23
  · exact or_ok_6_24
  · exact or_ok_6_25
  · exact or_ok_6_26
  · exact or_ok_6_27
  · exact or_ok_6_28
  · exact or_ok_6_29
  · exact or_ok_6_30
  · exact or_ok_6_31
  · exact or_ok_6_32
private theorem or_ok_7 (o : Fin 33) : checkOrSO 7 o.val = true := by
  fin_cases o
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact or_ok_7_18
  · rfl
  · rfl
  · rfl
  · rfl
  · exact or_ok_7_23
  · exact or_ok_7_24
  · rfl
  · rfl
  · exact or_ok_7_27
  · rfl
  · exact or_ok_7_29
  · exact or_ok_7_30
  · exact or_ok_7_31
  · exact or_ok_7_32
private theorem or_ok_8 (o : Fin 33) : checkOrSO 8 o.val = true := by
  fin_cases o
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact or_ok_8_18
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact or_ok_8_24
  · rfl
  · rfl
  · exact or_ok_8_27
  · rfl
  · exact or_ok_8_29
  · exact or_ok_8_30
  · exact or_ok_8_31
  · exact or_ok_8_32
private theorem or_ok_9 (o : Fin 33) : checkOrSO 9 o.val = true := by
  fin_cases o
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact or_ok_9_29
  · rfl
  · exact or_ok_9_31
  · exact or_ok_9_32
private theorem or_ok_10 (o : Fin 33) : checkOrSO 10 o.val = true := by
  fin_cases o
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact or_ok_10_31
  · exact or_ok_10_32
private theorem or_ok_11 (o : Fin 33) : checkOrSO 11 o.val = true := by
  fin_cases o
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact or_ok_11_32
private theorem or_ok_12 (o : Fin 33) : checkOrSO 12 o.val = true := by
  fin_cases o
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact or_ok_12_32
private theorem or_ok_13 (o : Fin 33) : checkOrSO 13 o.val = true := by
  fin_cases o
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact or_ok_13_32
private theorem or_ok (s : Fin 14) (o : Fin 33) : checkOrSO s.val o.val = true := by
  fin_cases s
  · rfl
  · rfl
  · exact or_ok_2 o
  · exact or_ok_3 o
  · exact or_ok_4 o
  · exact or_ok_5 o
  · exact or_ok_6 o
  · exact or_ok_7 o
  · exact or_ok_8 o
  · exact or_ok_9 o
  · exact or_ok_10 o
  · exact or_ok_11 o
  · exact or_ok_12 o
  · exact or_ok_13 o

private theorem allDomMap_spec (p : Nat) (L target : List Mask15) (h : allDomMap p L target = true) :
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

  ∀ φ : PEqualNP.MetaComplexity.DMFormula 5, φ.leaves ≤ 13 →
    ∃ x : Fin 5 → Bool, 1 ≤ (Finset.univ.filter (fun i : Fin 5 => x i = true)).card ∧
      (Finset.univ.filter (fun i : Fin 5 => x i = true)).card ≤ 3 ∧
      ¬ (φ.eval x = true ↔ 3 ≤ (Finset.univ.filter (fun i : Fin 5 => x i = true)).card)
  := by
  intro φ hφ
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
