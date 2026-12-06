import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95624__k12

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 2 ^ 128 - 1


abbrev Masked (mask w : Nat) : Prop := w &&& mask = w

def bsel {α : Type} (c : Bool) (t f : α) : α := Bool.rec f t c

theorem bsel_true {α : Type} (t f : α) : bsel true t f = t := rfl
theorem bsel_false {α : Type} (t f : α) : bsel false t f = f := rfl

theorem beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h

theorem masked_zero (mask : Nat) : Masked mask 0 := by
  unfold Masked; simp

theorem masked_self (mask : Nat) : Masked mask mask := by
  unfold Masked; simp

theorem masked_land_right (mask w : Nat) : Masked mask (w &&& mask) := by
  unfold Masked; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]

theorem masked_xor {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (a ^^^ b) := by
  unfold Masked at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_xor] at ea eb ⊢
  cases hm : mask.testBit i <;> simp_all

theorem xor_cancel_left (mask v : Nat) : mask ^^^ (mask ^^^ v) = v := by
  apply Nat.eq_of_testBit_eq; intro i; simp

theorem masked_sub_and {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (w &&& mask) &&& cut = w &&& cut := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and] at es ⊢
  cases hc : cut.testBit i <;> simp_all

theorem masked_sub_xor {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (mask ^^^ w) &&& cut = cut ^^^ (w &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at es ⊢
  cases hc : cut.testBit i <;> simp_all

def canon (mask w : Nat) : Nat :=
  let v := w &&& mask
  bsel (Nat.beq v 0 || Nat.beq v mask) 0
    (let iv := mask ^^^ v; bsel (Nat.blt v iv) v iv)

theorem canon_zero (mask : Nat) : canon mask 0 = 0 := by
  unfold canon; simp [bsel]

theorem canon_self (mask : Nat) : canon mask mask = 0 := by
  unfold canon; simp [bsel]

theorem canon_land (mask w : Nat) : canon mask (w &&& mask) = canon mask w := by
  unfold canon; dsimp only; rw [masked_land_right mask w]

theorem canon_cases (mask w : Nat) :
    (canon mask w = 0 ∧ (w &&& mask = 0 ∨ w &&& mask = mask)) ∨
    (canon mask w ≠ 0 ∧ (canon mask w = w &&& mask ∨ canon mask w = mask ^^^ (w &&& mask))) := by
  unfold canon; dsimp only
  set v := w &&& mask
  by_cases hv0 : v = 0
  · left; rw [hv0]; simp [bsel]
  · by_cases hvm : v = mask
    · left; rw [hvm]; simp [bsel]
    · right
      rw [beq_false_ne hv0, beq_false_ne hvm]
      simp only [Bool.or_false, bsel_false]
      cases hlt : Nat.blt v (mask ^^^ v)
      · rw [bsel_false]
        refine ⟨?_, Or.inr rfl⟩
        intro hz
        have e := congrArg (fun x => mask ^^^ x) hz
        rw [xor_cancel_left] at e
        exact hvm (by simpa using e)
      · rw [bsel_true]; exact ⟨hv0, Or.inl rfl⟩

theorem canon_masked (mask w : Nat) : Masked mask (canon mask w) := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0]; exact masked_zero mask
  · rw [h1]; exact masked_land_right mask w
  · rw [h2]; exact masked_xor (masked_self mask) (masked_land_right mask w)

theorem canon_xor_mask (mask w : Nat) : canon mask (mask ^^^ w) = canon mask w := by
  have hsub : (mask ^^^ w) &&& mask = mask ^^^ (w &&& mask) := masked_sub_xor (masked_self mask)
  unfold canon; dsimp only
  rw [hsub]
  generalize hv : w &&& mask = v
  set iv := mask ^^^ v
  have hiv : mask ^^^ iv = v := xor_cancel_left mask v
  rw [hiv]
  by_cases hv0 : v = 0
  · have hivm : iv = mask := by simp [iv, hv0]
    rw [hv0, hivm]; simp [bsel]
  · by_cases hvm : v = mask
    · have hiv0 : iv = 0 := by simp [iv, hvm]
      rw [hvm, hiv0]; simp [bsel]
    · have hiv0 : iv ≠ 0 := by
        intro h; apply hvm
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      have hivm : iv ≠ mask := by
        intro h; apply hv0
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      rw [beq_false_ne hv0, beq_false_ne hvm, beq_false_ne hiv0, beq_false_ne hivm]
      simp only [Bool.or_false, bsel_false]
      have hne : v ≠ iv := by
        intro h
        have hm0 : mask = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have ei := congrArg (fun x => x.testBit i) h
          simp only [iv, Nat.testBit_xor] at ei
          cases hv' : v.testBit i <;> cases hm' : mask.testBit i <;> simp_all
        have : v = 0 := by rw [← hv, hm0]; simp
        exact hv0 this
      by_cases hlt : v < iv
      · have h1 : Nat.blt v iv = true := Nat.blt_eq.mpr hlt
        have h2 : Nat.blt iv v = false := by cases h : Nat.blt iv v; rfl; have := Nat.blt_eq.mp h; omega
        rw [h1, h2, bsel_true, bsel_false]
      · have hgt : iv < v := by omega
        have h1 : Nat.blt v iv = false := by cases h : Nat.blt v iv; rfl; have := Nat.blt_eq.mp h; omega
        have h2 : Nat.blt iv v = true := Nat.blt_eq.mpr hgt
        rw [h1, h2, bsel_false, bsel_true]

theorem canon_idem (mask w : Nat) : canon mask (canon mask w) = canon mask w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0, canon_zero]
  · calc canon mask (canon mask w) = canon mask (w &&& mask) := by rw [h1]
      _ = canon mask w := canon_land mask w
  · calc canon mask (canon mask w) = canon mask (mask ^^^ (w &&& mask)) := by rw [h2]
      _ = canon mask (w &&& mask) := canon_xor_mask mask (w &&& mask)
      _ = canon mask w := canon_land mask w

theorem canon_submask {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w ≠ 0) :
    canon cut (canon mask w) = canon cut w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · exact absurd h0 hc
  · rw [h1, ← canon_land cut (w &&& mask), masked_sub_and sub, canon_land]
  · rw [h2, ← canon_land cut (mask ^^^ (w &&& mask)), masked_sub_xor sub, masked_sub_and sub]
    rw [← masked_sub_xor (masked_self cut), canon_land, canon_xor_mask]

theorem canon_submask_zero {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w = 0) :
    canon cut w = 0 := by
  rcases canon_cases mask w with ⟨_, h0 | hm⟩ | ⟨hne, _⟩
  · rw [← canon_land cut w, ← masked_sub_and sub, h0]; simp [canon_zero]
  · rw [← canon_land cut w, ← masked_sub_and sub, hm, sub, canon_self]
  · exact absurd hc hne

theorem canon_testBit_eq {mask w p n : Nat} (hp : mask.testBit p = true) (hn : mask.testBit n = true) :
    ((canon mask w).testBit p = (canon mask w).testBit n) ↔ (w.testBit p = w.testBit n) := by
  rcases canon_cases mask w with ⟨h0, h1 | h2⟩ | ⟨_, h1 | h2⟩
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h1
    have e2 := congrArg (fun x => x.testBit n) h1
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h2
    have e2 := congrArg (fun x => x.testBit n) h2
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h1]; simp [Nat.testBit_and, hp, hn]
  · rw [h2]; simp [Nat.testBit_xor, Nat.testBit_and, hp, hn]

def binOp (mask op a b : Nat) : Nat :=
  bsel (Nat.beq op 0) (canon mask (a &&& b))
    (bsel (Nat.beq op 1) (canon mask (a ||| b))
      (bsel (Nat.beq op 2) (canon mask (a &&& (mask ^^^ b)))
        (canon mask ((mask ^^^ a) &&& b))))

theorem binOp_canon (mask op a b : Nat) : canon mask (binOp mask op a b) = binOp mask op a b := by
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false] <;> exact canon_idem mask _

theorem binOp_comm (mask op a b : Nat) (hop : op < 4) :
    ∃ op' < 4, binOp mask op a b = binOp mask op' b a := by
  have hland : a &&& b = b &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have hlor : a ||| b = b ||| a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
  have h23 : a &&& (mask ^^^ b) = (mask ^^^ b) &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have h32 : (mask ^^^ a) &&& b = b &&& (mask ^^^ a) := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  rcases (show op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by change canon mask (a &&& b) = canon mask (b &&& a); rw [hland]⟩
  · exact ⟨1, by omega, by change canon mask (a ||| b) = canon mask (b ||| a); rw [hlor]⟩
  · exact ⟨3, by omega, by change canon mask (a &&& (mask ^^^ b)) = canon mask ((mask ^^^ b) &&& a); rw [h23]⟩
  · exact ⟨2, by omega, by change canon mask ((mask ^^^ a) &&& b) = canon mask (b &&& (mask ^^^ a)); rw [h32]⟩

theorem binOp_zero_left (mask op b : Nat) : binOp mask op 0 b = 0 ∨ binOp mask op 0 b = canon mask b := by
  unfold binOp
  have hmb : (mask ^^^ 0) &&& b = b &&& mask := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · right; rw [hmb, canon_land]
  · left; simp [canon_zero]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_zero_right (mask op a : Nat) : binOp mask op a 0 = 0 ∨ binOp mask op a 0 = canon mask a := by
  unfold binOp
  have hma : a &&& (mask ^^^ 0) = a &&& mask := by simp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; simp [canon_zero]
  · right; rw [hma, canon_land]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_self (mask op a : Nat) : binOp mask op a a = 0 ∨ binOp mask op a a = canon mask a := by
  have h2 : canon mask (a &&& (mask ^^^ a)) = 0 := by
    rw [← canon_land]
    have : (a &&& (mask ^^^ a)) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  have h3 : canon mask ((mask ^^^ a) &&& a) = 0 := by
    rw [← canon_land]
    have : ((mask ^^^ a) &&& a) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; exact h3
  · left; exact h2
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp

theorem deMorgan_or_mask {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  unfold Masked at ha hb
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and] at ea eb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases hm : mask.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem canon_and_in_binOp (mask x y : Nat) :
    canon mask (x &&& y) = 0 ∨
    canon mask (x &&& y) = canon mask x ∨
    canon mask (x &&& y) = canon mask y ∨
    ∃ op < 4, canon mask (x &&& y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x &&& y) = canon mask ((x &&& mask) &&& (y &&& mask)) := by
    rw [← canon_land mask (x &&& y), ← canon_land mask ((x &&& mask) &&& (y &&& mask))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> cases mask.testBit i <;> rfl
  rw [hxy]
  have hvxm : Masked mask (x &&& mask) := masked_land_right mask x
  have hvym : Masked mask (y &&& mask) := masked_land_right mask y
  rcases canon_cases mask x with ⟨hx0, hx1 | hx2⟩ | ⟨_, hx1 | hx2⟩
  · left; rw [hx1]; simp [canon_zero]
  · right; right; left; rw [hx2]
    have : mask &&& (y &&& mask) = y &&& mask := by
      apply Nat.eq_of_testBit_eq; intro i
      have e := congrArg (fun t => t.testBit i) hvym
      simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
    rw [this, canon_land]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨0, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& canon mask y)
      rw [hx1, hy1]
    · right; right; right; refine ⟨2, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& (mask ^^^ canon mask y))
      rw [hx1, hy2, xor_cancel_left]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨3, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask ((mask ^^^ canon mask x) &&& canon mask y)
      rw [hx2, hy1, xor_cancel_left]
    · right; right; right; refine ⟨1, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x ||| canon mask y)
      rw [hx2, hy2, ← deMorgan_or_mask hvxm hvym, canon_xor_mask]

theorem canon_or_in_binOp (mask x y : Nat) :
    canon mask (x ||| y) = 0 ∨
    canon mask (x ||| y) = canon mask x ∨
    canon mask (x ||| y) = canon mask y ∨
    ∃ op < 4, canon mask (x ||| y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x ||| y) = canon mask ((mask ^^^ x) &&& (mask ^^^ y)) := by
    rw [← canon_xor_mask mask (x ||| y), ← canon_land mask (mask ^^^ (x ||| y))]
    rw [← canon_land mask ((mask ^^^ x) &&& (mask ^^^ y))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases mask.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [hxy]
  have h := canon_and_in_binOp mask (mask ^^^ x) (mask ^^^ y)
  rwa [canon_xor_mask, canon_xor_mask] at h

theorem canon_sub_binOp {mask cut op a b : Nat} (sub : mask &&& cut = cut) :
    canon cut (binOp mask op a b) = 0 ∨
    canon cut (binOp mask op a b) = canon cut a ∨
    canon cut (binOp mask op a b) = canon cut b ∨
    ∃ op' < 4, canon cut (binOp mask op a b) = binOp cut op' (canon cut a) (canon cut b) := by
  have go (u : Nat) : canon cut (canon mask u) = canon cut u := by
    by_cases h : canon mask u = 0
    · rw [h, canon_zero, (canon_submask_zero sub h).symm]
    · exact canon_submask sub h
  have hmx1 : canon cut ((mask ^^^ a) &&& b) = canon cut ((cut ^^^ a) &&& b) := by
    rw [← canon_land cut ((mask ^^^ a) &&& b), ← canon_land cut ((cut ^^^ a) &&& b)]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hmx2 : canon cut (a &&& (mask ^^^ b)) = canon cut (a &&& (cut ^^^ b)) := by
    rw [← canon_land cut (a &&& (mask ^^^ b)), ← canon_land cut (a &&& (cut ^^^ b))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hsub_case1 : canon cut ((cut ^^^ a) &&& b) = 0 ∨ canon cut ((cut ^^^ a) &&& b) = canon cut a ∨
      canon cut ((cut ^^^ a) &&& b) = canon cut b ∨
      ∃ op' < 4, canon cut ((cut ^^^ a) &&& b) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut (cut ^^^ a) b
    rwa [canon_xor_mask] at h
  have hsub_case2 : canon cut (a &&& (cut ^^^ b)) = 0 ∨ canon cut (a &&& (cut ^^^ b)) = canon cut a ∨
      canon cut (a &&& (cut ^^^ b)) = canon cut b ∨
      ∃ op' < 4, canon cut (a &&& (cut ^^^ b)) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut a (cut ^^^ b)
    rwa [canon_xor_mask] at h
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨ binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨ binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp
    cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, go]
  · exact canon_and_in_binOp cut a b
  · exact canon_or_in_binOp cut a b
  · rw [hmx2]; exact hsub_case2
  · rw [hmx1]; exact hsub_case1

def Avail (bank : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ bank

def GateBin (mask : Nat) (bank : List Nat) (v : Nat) : Prop :=
  ∃ a b op, op < 4 ∧ Avail bank a ∧ Avail bank b ∧ v = binOp mask op a b

def BuildsBin (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | v :: vs => GateBin mask bank v ∧ BuildsBin mask (v :: bank) vs

def LowerBin (mask : Nat) (stock : List Nat) (goal m : Nat) : Prop :=
  ∀ vs, BuildsBin mask stock vs → Avail (vs ++ stock) goal → m ≤ vs.length

theorem avail_weaken {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {w : Nat} (h : Avail b1 w) :
    Avail b2 w := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (sub w h)

theorem gate_weaken {mask : Nat} {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {v : Nat}
    (h : GateBin mask b1 v) : GateBin mask b2 v := by
  obtain ⟨a, b, op, hop, ha, hb, hv⟩ := h
  exact ⟨a, b, op, hop, avail_weaken sub ha, avail_weaken sub hb, hv⟩

theorem builds_weaken {mask : Nat} {b1 b2 vs : List Nat} (sub : ∀ w ∈ b1, w ∈ b2)
    (h : BuildsBin mask b1 vs) : BuildsBin mask b2 vs := by
  induction vs generalizing b1 b2 with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_weaken sub h.1, ih ?_ h.2⟩
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub w hw)

theorem builds_append {mask : Nat} {roots first second : List Nat}
    (h1 : BuildsBin mask roots first) (h2 : BuildsBin mask (first ++ roots) second) :
    BuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact h2
  | cons v vs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    exact builds_weaken (fun w hw => by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto) h2

def dropIf (drop : Bool) (x : Nat) (S : Finset Nat) : Finset Nat :=
  if drop then S.erase x else S

theorem dropIf_subset (drop : Bool) (x : Nat) (S : Finset Nat) : dropIf drop x S ⊆ S := by
  unfold dropIf; split; exact Finset.erase_subset _ _; exact Finset.Subset.refl _

theorem dropIf_card_le (drop : Bool) (x : Nat) (S : Finset Nat) :
    S.card ≤ (dropIf drop x S).card + 1 := by
  unfold dropIf; split
  · by_cases hx : x ∈ S
    · have := Finset.card_erase_add_one hx; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  · omega

inductive LiveBin (mask goal : Nat) : Nat → Finset Nat → Prop
  | done : LiveBin mask goal 0 {goal}
  | step {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hop : op < 4)
      (hz : binOp mask op a b ≠ 0) (hf : binOp mask op a b ∉ S)
      (keepA keepB : Bool) :
      LiveBin mask goal k (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      LiveBin mask goal (k + 1) S

theorem liveBin_zero_not_mem {mask goal k : Nat} {S : Finset Nat} (hg : goal ≠ 0)
    (h : LiveBin mask goal k S) : 0 ∉ S := by
  induction h with
  | done => simp [hg.symm]
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    intro h0; apply ih
    apply Finset.mem_insert_of_mem
    unfold dropIf
    split
    · apply Finset.mem_erase.mpr; refine ⟨ha0.symm, ?_⟩
      split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0
    · split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0

theorem liveBin_card_le {mask goal k : Nat} {S : Finset Nat} (h : LiveBin mask goal k S) :
    S.card ≤ k + 1 := by
  induction h with
  | done => simp
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm =>
      hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega

theorem extractLiveBin_aux {mask goal : Nat} (hg : goal ≠ 0) :
    ∀ (vs bank : List Nat) (k : Nat) (L : Finset Nat),
      BuildsBin mask bank vs → (∀ w ∈ bank, canon mask w = w) →
      L ⊆ (vs ++ bank).toFinset → LiveBin mask goal k L →
      ∃ k' S, k' ≤ k + vs.length ∧ S ⊆ bank.toFinset ∧ LiveBin mask goal k' S
  | [], bank, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | v :: vs, bank, k, L, hbuild, hcb, hsub, hlive => by
    have hcv : canon mask v = v := by
      obtain ⟨a, b, op, _, _, _, rfl⟩ := hbuild.1; exact binOp_canon mask op a b
    have hcb' : ∀ w ∈ v :: bank, canon mask w = w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hcv; exact hcb w hw
    have hsub' : L ⊆ (vs ++ (v :: bank)).toFinset := by
      intro w hw
      have := hsub hw
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢
      tauto
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLiveBin_aux hg vs (v :: bank) k L hbuild.2 hcb' hsub' hlive
    by_cases hv : v ∈ L1 ∧ v ∉ bank
    · obtain ⟨hvL, hvb⟩ := hv
      have hv0 : v ≠ 0 := fun h0 => liveBin_zero_not_mem hg hlive1 (h0 ▸ hvL)
      obtain ⟨a, b, op, hop, haA, hbA, hvEq⟩ := hbuild.1
      have ha0 : a ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_left mask op b with h | h
        · exact hv0 (hvEq.trans h)
        · rcases hbA with rfl | hbM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb b hbM] at h; exact hvb ((hvEq.trans h) ▸ hbM)
      have hb0 : b ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_right mask op a with h | h
        · exact hv0 (hvEq.trans h)
        · rcases haA with rfl | haM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb a haM] at h; exact hvb ((hvEq.trans h) ▸ haM)
      have haM : a ∈ bank := haA.resolve_left ha0
      have hbM : b ∈ bank := hbA.resolve_left hb0
      have hab : a ≠ b := by
        intro h; subst h
        rcases binOp_self mask op a with h0 | ha'
        · exact hv0 (hvEq.trans h0)
        · rw [hcb a haM] at ha'; exact hvb ((hvEq.trans ha') ▸ haM)
      set R := L1.erase v
      set S := insert a (insert b R)
      have hSsub : S ⊆ bank.toFinset := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_toFinset.mpr haM
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_toFinset.mpr hbM
          · have h1 := hL1sub (Finset.mem_of_mem_erase hw)
            simp only [List.toFinset_cons, Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hw)
      have hvNotS : v ∉ S := by
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hvb haM
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · exact hvb hbM
          · exact (Finset.notMem_erase v L1) hm
      have hL1eq : insert v (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext w
        by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hw⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hw⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            · intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
            · intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply LiveBin.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 hb0 hop (hvEq ▸ hv0) (hvEq ▸ hvNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hvEq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro w hw
      have h1 := hL1sub hw
      simp only [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · have hvb : w ∈ bank := by by_contra hnb; exact hv ⟨hw, hnb⟩
        exact List.mem_toFinset.mpr hvb
      · exact h1

theorem extractLiveBin {mask goal : Nat} {stock vs : List Nat}
    (hg : goal ≠ 0) (hcs : ∀ w ∈ stock, canon mask w = w)
    (hbuild : BuildsBin mask stock vs) (hhit : Avail (vs ++ stock) goal) :
    ∃ k S, k ≤ vs.length ∧ S ⊆ stock.toFinset ∧ LiveBin mask goal k S := by
  have hmem : goal ∈ vs ++ stock := hhit.resolve_left hg
  have hsub : ({goal} : Finset Nat) ⊆ (vs ++ stock).toFinset := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hmem
  obtain ⟨k, S, hk, hS, hL⟩ := extractLiveBin_aux hg vs stock 0 {goal} hbuild hcs hsub LiveBin.done
  exact ⟨k, S, by omega, hS, hL⟩

theorem liveBin_agrees {mask goal k p n : Nat} {S : Finset Nat}
    (hp : mask.testBit p = true) (hn : mask.testBit n = true)
    (h : LiveBin mask goal k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    goal.testBit p = goal.testBit n := by
  induction h with
  | done => exact hag goal (Finset.mem_singleton_self goal)
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    apply ih; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha
      have eb := hag b hb
      unfold binOp
      cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
      all_goals rw [canon_testBit_eq hp hn]
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hp, hn, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

def forceW {α : Type} (w : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun m _ => k (m + 1)) w

theorem forceW_eq {α : Type} (w : Nat) (k : Nat → α) : forceW w k = k w := by
  cases w <;> rfl

def forceWs (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k

theorem forceWs_eq (ws : List Nat) (k : List Nat → Bool) : forceWs ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW w (fun v => forceWs ws (fun rest => k (v :: rest))) = _
    rw [forceW_eq, ih]

def dagPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      (Nat.beq p 0 || Nat.beq n 0) ||
        forceW (p &&& w) (fun up =>
          forceW (n &&& w) (fun down =>
            rest up down &&
              forceW (p ^^^ up) (fun offP =>
                forceW (n ^^^ down) (rest offP))))) ws

theorem offBits {v w i : Nat} (h : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at h ⊢

theorem dagPart_sound {ws : List Nat} {pos neg : Nat} (fail : dagPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧ ∀ w ∈ ws, w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change (Nat.beq pos 0 || Nat.beq neg 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false fail.1)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail.2)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change ((Nat.beq pos 0 || Nat.beq neg 0) ||
      forceW (pos &&& w) (fun up =>
        forceW (neg &&& w) (fun down =>
          dagPart ws up down &&
            forceW (pos ^^^ up) (fun offP =>
              forceW (neg ^^^ down) (dagPart ws offP))))) = false at fail
    simp only [forceW_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, ag⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp.2, hn.2]
      · exact ag a ha
    · obtain ⟨p, n, hp, hn, ag⟩ := ih off
      have hp' := offBits hp
      have hn' := offBits hn
      refine ⟨p, n, hp'.1, hn'.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp'.2, hn'.2]
      · exact ag a ha

theorem dagPart_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    dagPart ws goal (mask ^^^ goal) = true := by
  by_contra hf
  have hfalse : dagPart ws goal (mask ^^^ goal) = false := by
    cases h : dagPart ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : mask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm
    simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : goal.testBit n = true → mask.testBit n = true := by
      intro hg
      have e := congrArg (fun x => x.testBit n) hgm
      simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
    cases hm : mask.testBit n <;> cases hg : goal.testBit n <;> simp_all
  have eq := liveBin_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw))
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq

def flatSet (cut : Nat) (S : Finset Nat) : Finset Nat :=
  S.filter (fun w => Nat.beq (canon cut w) 0)

theorem flatSet_insert_notMem {cut w : Nat} {S : Finset Nat} (hw : w ∉ S) :
    (flatSet cut (insert w S)).card =
      if canon cut w = 0 then (flatSet cut S).card + 1 else (flatSet cut S).card := by
  unfold flatSet
  rw [Finset.filter_insert]
  by_cases hc : canon cut w = 0
  · simp only [hc, Nat.beq_refl, ite_true]
    exact Finset.card_insert_of_notMem (fun h => hw (Finset.mem_filter.mp h).1)
  · simp only [beq_false_ne hc, Bool.false_eq_true, ite_false, hc]

theorem flatSet_erase {cut w : Nat} {S : Finset Nat} :
    (flatSet cut S).card ≤ (flatSet cut (S.erase w)).card + (if canon cut w = 0 then 1 else 0) := by
  unfold flatSet
  rw [Finset.filter_erase]
  by_cases hm : w ∈ S.filter (fun x => Nat.beq (canon cut x) 0)
  · have hcw : canon cut w = 0 := Nat.eq_of_beq_eq_true (Finset.mem_filter.mp hm).2
    have hcard := Finset.card_erase_add_one hm
    simp only [hcw, ite_true]; omega
  · rw [Finset.erase_eq_of_notMem hm]; omega

theorem maskedBuildBin {mask cut goal k : Nat} {S : Finset Nat}
    (sub : mask &&& cut = cut) (hgnf : canon cut goal ≠ 0)
    (h : LiveBin mask goal k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k ∧ BuildsBin cut bank vs ∧
        Avail (vs ++ bank) (canon cut goal) := by
  induction h with
  | done =>
    intro bank hsup
    have hfl : (flatSet cut {goal}).card = 0 := by
      unfold flatSet
      simp [hgnf]
    exact ⟨[], by simp [hfl], trivial, hsup goal (Finset.mem_singleton_self goal)⟩
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB tail ih =>
    intro bank hsup
    set z := binOp mask op a b
    set S1 := dropIf (!keepB) b S
    set S2 := dropIf (!keepA) a S1
    set S' := insert z S2
    have hS2sub : S2 ⊆ S := Finset.Subset.trans (dropIf_subset _ _ _) (dropIf_subset _ _ _)
    have hzNotS2 : z ∉ S2 := fun hm => hf (hS2sub hm)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut b = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have hfl2 : (flatSet cut S1).card ≤ (flatSet cut S2).card + (if canon cut a = 0 then 1 else 0) := by
      unfold S2 dropIf; split; exact flatSet_erase; omega
    have hfl3 : (flatSet cut S').card =
        if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz : canon cut z = 0 ∨ canon cut z = canon cut a ∨ canon cut z = canon cut b ∨
        ∃ op' < 4, canon cut z = binOp cut op' (canon cut a) (canon cut b) :=
      canon_sub_binOp sub
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h
            rcases binOp_zero_left cut op' 0 with h0 | h0
            · exact h.trans h0
            · exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Or.inl hfz
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, hhit⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h
            rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'
            · exact Or.inl h0
            · rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h
            rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'
            · exact Or.inl h0
            · rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inl h0
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [ha']; exact hsup a ha
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [hb']; exact hsup b hb
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inr List.mem_cons_self
            · exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩, ?_⟩
          exact avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) hhit

def flatCount (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt => bsel (Nat.beq (canon cut w) 0) (cnt + 1) cnt) ws

theorem flatCount_card (cut : Nat) {ws : List Nat} (nd : ws.Nodup) :
    flatCount cut ws = (flatSet cut ws.toFinset).card := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp nd
    have fresh : w ∉ ws.toFinset := by simpa using hnd.1
    change bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws) = _
    rw [List.toFinset_cons, flatSet_insert_notMem fresh, ih hnd.2]
    by_cases hc : canon cut w = 0
    · simp [hc, bsel]
    · rw [beq_false_ne hc, bsel_false]; simp [hc]

def availB (bank : List Nat) (w : Nat) : Bool :=
  Nat.beq w 0 || bank.contains w

theorem availB_spec {bank : List Nat} {w : Nat} : availB bank w = true ↔ Avail bank w := by
  unfold availB Avail; simp [Nat.beq_eq]

def recipeGateBin (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  availB bank ac && availB bank bc &&
    (Nat.beq vc (binOp cut 0 ac bc) || Nat.beq vc (binOp cut 1 ac bc) ||
     Nat.beq vc (binOp cut 2 ac bc) || Nat.beq vc (binOp cut 3 ac bc))

theorem recipeGateBin_spec {cut : Nat} {bank : List Nat} {vc ac bc : Nat}
    (h : recipeGateBin cut bank vc ac bc = true) : GateBin cut bank vc := by
  unfold recipeGateBin at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, availB_spec] at h
  obtain ⟨⟨ha, hb⟩, ((h0 | h1) | h2) | h3⟩ := h
  · exact ⟨ac, bc, 0, by omega, ha, hb, h0⟩
  · exact ⟨ac, bc, 1, by omega, ha, hb, h1⟩
  · exact ⟨ac, bc, 2, by omega, ha, hb, h2⟩
  · exact ⟨ac, bc, 3, by omega, ha, hb, h3⟩

def addUniq (w : Nat) (l : List Nat) : List Nat :=
  if l.contains w then l else w :: l

def recipeStart (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canon cut w
    if availB stock v then acc else addUniq v acc) ws

def recipeClose (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canon cut w
      if acc.contains v then
        let va := canon cut a
        let vb := canon cut b
        let acc1 := if availB stock va then acc else addUniq va acc
        let acc2 := if availB stock vb then acc1 else addUniq vb acc1
        next acc2
      else next acc) hist needed

def replayRec (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canon cut w
      if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
        v :: next (v :: bank)
      else next bank) hist bank

theorem replayRec_builds (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    BuildsBin cut bank (replayRec cut needed hist bank) := by
  induction hist generalizing bank with
  | nil => trivial
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    change BuildsBin cut bank
      (if needed.contains (canon cut w) && !(availB bank (canon cut w)) &&
          recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) then
        canon cut w :: replayRec cut needed hist (canon cut w :: bank)
      else replayRec cut needed hist bank)
    split
    · rename_i hyes
      exact ⟨recipeGateBin_spec (Bool.and_eq_true_iff.mp hyes).2, ih _⟩
    · exact ih _

def boundCloses (target : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, goal) := bound
  let (fuel, ws, hist) := state
  Nat.beq (canon cut target) goal && !(Nat.beq goal 0) &&
    forceW (fuel - flatCount cut ws) (fun rem =>
      if Nat.blt rem lower then
        forceWs (recipeStart cut stock ws) (fun start =>
          if Nat.blt (start.length + rem) lower then
            forceWs (recipeClose cut stock hist start) (fun needed =>
              if Nat.blt (needed.length + rem) lower then
                forceWs (replayRec cut needed hist.reverse stock) (fun replay =>
                  Nat.blt (replay.length + rem) lower &&
                    ws.all (fun w => availB (replay ++ stock) (canon cut w)))
              else false)
          else false)
      else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => boundCloses target state b || rest) bounds

def KnownBin (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ b ∈ bounds, LowerBin b.1 b.2.1 b.2.2.2 b.2.2.1

theorem boundCloses_sound {mask goal : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hlow : LowerBin bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (sub : mask &&& bound.1 = bound.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    boundCloses goal state bound = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hlow sub nd hk hlive
  apply Bool.eq_false_iff.mpr
  intro hc
  unfold boundCloses at hc
  simp only [forceW_eq, forceWs_eq, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hgeq, hgnz⟩, scan⟩ := hc
  have hgnz' : bgoal ≠ 0 := ne_of_beq_false hgnz
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  simp only [Bool.and_eq_true, Nat.blt_eq] at scan
  obtain ⟨hlen, hsrc⟩ := scan
  set replay := replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock
  have hgnf : canon cut goal ≠ 0 := hgeq.symm ▸ hgnz'
  have hsup : ∀ w ∈ ws.toFinset, Avail (replay ++ stock) (canon cut w) := by
    intro w hw
    exact availB_spec.mp (List.all_eq_true.mp hsrc w (List.mem_toFinset.mp hw))
  obtain ⟨ys, hylen, hybd, hyhit⟩ := maskedBuildBin sub hgnf hlive (replay ++ stock) hsup
  rw [← flatCount_card cut nd] at hylen
  have hboth := builds_append (replayRec_builds cut _ hist.reverse stock) hybd
  have hfinal : Avail ((replay ++ ys) ++ stock) bgoal := by
    rw [← hgeq]
    exact avail_weaken (fun u hu => by simp only [List.mem_append] at hu ⊢; tauto) hyhit
  have heno := hlow (replay ++ ys) hboth hfinal
  simp only [List.length_append] at heno
  omega

theorem knownCloses_sound {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    knownCloses goal bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change (boundCloses goal state b || knownCloses goal bs state) = false
    rw [boundCloses_sound (hknown b List.mem_cons_self) (hsub b List.mem_cons_self) nd hk hlive]
    exact ih (fun x hx => hknown x (List.mem_cons_of_mem _ hx)) (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

def insertSorted (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => bsel (Nat.ble x y) (x :: y :: ys) (y :: ih)) l

theorem insertSorted_mem {x w : Nat} {l : List Nat} :
    w ∈ insertSorted x l ↔ w = x ∨ w ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    change w ∈ bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys) ↔ _
    cases Nat.ble x y
    · rw [bsel_false]; simp only [List.mem_cons, ih]; tauto
    · rw [bsel_true]; simp only [List.mem_cons]

theorem insertSorted_nodup {x : Nat} {l : List Nat} (hx : x ∉ l) (nd : l.Nodup) :
    (insertSorted x l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp nd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change (bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)).Nodup
    cases Nat.ble x y
    · rw [bsel_false]
      apply List.nodup_cons.mpr
      refine ⟨fun hm => ?_, ih hxs hnd.2⟩
      rcases insertSorted_mem.mp hm with h | h
      · exact hxy h.symm
      · exact hnd.1 h
    · rw [bsel_true]; exact List.nodup_cons.mpr ⟨hx, nd⟩

def dropVal (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  bsel drop (List.rec [] (fun y _ ih => bsel (Nat.beq y x) ih (y :: ih)) l) l

theorem dropVal_mem {drop : Bool} {x w : Nat} {l : List Nat} :
    w ∈ dropVal drop x l ↔ w ∈ l ∧ (drop = true → w ≠ x) := by
  cases drop
  · simp [dropVal, bsel]
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      change w ∈ bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys) ↔ _
      cases hb : Nat.beq y x
      · rw [bsel_false]
        have hne : y ≠ x := ne_of_beq_false hb
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro (rfl | ⟨hw, hwx⟩); exact ⟨Or.inl rfl, hne⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact Or.inl rfl; exact Or.inr ⟨hw, hwx⟩
      · rw [bsel_true]
        have heq : y = x := Nat.eq_of_beq_eq_true hb
        subst heq
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro ⟨hw, hwx⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact absurd rfl hwx; exact ⟨hw, hwx⟩

theorem dropVal_nodup {drop : Bool} {x : Nat} {l : List Nat} (nd : l.Nodup) :
    (dropVal drop x l).Nodup := by
  cases drop
  · exact nd
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      have hnd := List.nodup_cons.mp nd
      change (bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)).Nodup
      cases Nat.beq y x
      · rw [bsel_false]
        exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (dropVal_mem.mp hm).1, ih hnd.2⟩
      · rw [bsel_true]; exact ih hnd.2

theorem dropVal_toFinset (drop : Bool) (x : Nat) (l : List Nat) :
    (dropVal drop x l).toFinset = dropIf drop x l.toFinset := by
  ext w; simp only [List.mem_toFinset, dropVal_mem, dropIf]
  cases drop <;> simp [Finset.mem_erase, and_comm]

def subsetWords (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (b >>> 1)
      bsel (Nat.beq (b &&& 1) 1) (insertSorted w rest) rest) stock) bits

theorem subsetWords_subset (stock : List Nat) (bits : Nat) :
    ∀ w ∈ subsetWords stock bits, w ∈ stock := by
  induction stock generalizing bits with
  | nil => intro w hw; simp [subsetWords] at hw
  | cons x xs ih =>
    intro w hw
    change w ∈ bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1)) at hw
    cases hb : Nat.beq (bits &&& 1) 1
    · rw [hb, bsel_false] at hw; exact List.mem_cons_of_mem _ (ih _ w hw)
    · rw [hb, bsel_true] at hw
      rcases insertSorted_mem.mp hw with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ w hm)

theorem subsetWords_nodup {stock : List Nat} (nd : stock.Nodup) (bits : Nat) :
    (subsetWords stock bits).Nodup := by
  induction stock generalizing bits with
  | nil => simp [subsetWords]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    change (bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))).Nodup
    cases Nat.beq (bits &&& 1) 1
    · rw [bsel_false]; exact ih hnd.2 _
    · rw [bsel_true]; exact insertSorted_nodup (fun hm => hnd.1 (subsetWords_subset xs _ x hm)) (ih hnd.2 _)

theorem exists_subsetToken (stock : List Nat) (S : Finset Nat) :
    ∃ bits < 2 ^ stock.length, (subsetWords stock bits).toFinset = S ∩ stock.toFinset := by
  induction stock with
  | nil => exact ⟨0, by simp, by simp [subsetWords]⟩
  | cons x xs ih =>
    obtain ⟨b, hb, heq⟩ := ih
    by_cases hx : x ∈ S
    · refine ⟨2 * b + 1, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b + 1) >>> 1 = b := by change (2 * b + 1) / 2 = b; omega
      have hmod : ((2 * b + 1) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b + 1) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b + 1) >>> 1)))
        (subsetWords xs ((2 * b + 1) >>> 1))).toFinset = _
      rw [hdiv, hmod, Nat.beq_refl, bsel_true]
      ext w; simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro (rfl | ⟨hs, hxs⟩); exact ⟨hx, Or.inl rfl⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hs, hxs⟩
    · refine ⟨2 * b, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b) >>> 1 = b := by change (2 * b) / 2 = b; omega
      have hmod : ((2 * b) &&& 1) = 0 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b) >>> 1)))
        (subsetWords xs ((2 * b) >>> 1))).toFinset = _
      rw [hdiv, hmod]
      change (subsetWords xs b).toFinset = _
      ext w; simp only [List.mem_toFinset, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro ⟨hs, hxs⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact absurd hs hx; exact ⟨hs, hxs⟩

def rootState (stock : List Nat) (fuel token : Nat) : Nat × List Nat × List (Nat × Nat × Nat) :=
  (fuel, subsetWords stock token, [])

def makeToken (a b op keep : Nat) : Nat := ((a * 16 + b) * 4 + op) * 4 + keep

def childState (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := token &&& 3
  let op := (token >>> 2) &&& 3
  let b := (token >>> 4) &&& 15
  let a := token >>> 8
  if Nat.beq fuel 0 || !(Nat.blt a b) || !(Nat.blt b ws.length) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let z := binOp mask op x y
    if Nat.beq z 0 || ws.contains z then none
    else
      let keepA := Nat.beq (keep &&& 1) 1
      let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
      let rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
      some (fuel - 1, insertSorted z rest, (z, x, y) :: hist)

theorem childState_wf {mask token : Nat} {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (nd : st.2.1.Nodup) (h : childState mask token st = some ch) :
    ch.1 < st.1 ∧ ch.2.1.Nodup := by
  obtain ⟨fuel, ws, hist⟩ := st
  dsimp only at nd
  unfold childState at h; dsimp only at h
  split at h
  · contradiction
  · rename_i hok
    split at h
    · contradiction
    · rename_i hfresh
      have heq := Option.some.inj h
      subst ch
      simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hok hfresh
      have hfpos : fuel ≠ 0 := fun hf => hok (Or.inl (Or.inl hf))
      have hznot : ¬(ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0)
          (ws.getD ((token >>> 4) &&& 15) 0)) = true) := fun hm => hfresh (Or.inr hm)
      refine ⟨by dsimp; omega, ?_⟩
      apply insertSorted_nodup
      · intro hm
        have hmem := (dropVal_mem.mp (dropVal_mem.mp hm).1).1
        exact hznot (List.contains_iff_mem.mpr hmem)
      · exact dropVal_nodup (dropVal_nodup nd)

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then
        if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
      else (prev (parent - 1)).bind (childState mask token)) (fuel + 1)) i

theorem dagTrace_nodup {mask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace mask stock fuel forest i = some st) : st.2.1.Nodup := by
  unfold dagTrace at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j = some s → s.2.1.Nodup from
    this (fuel + 1) i st h
  intro steps
  induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    split at h
    · split at h
      · have e := Option.some.inj h; subst s; exact subsetWords_nodup nd _
      · contradiction
    · cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) n) ((forest j).1 - 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact (childState_wf (ih _ _ hp) h).2

def dagLocal (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Nat.blt (fuel + 1) ws.length ||
    !(dagPart ws goal (mask ^^^ goal)) ||
    knownCloses goal bounds state

theorem dagLocal_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    dagLocal mask goal bounds state = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  dsimp only at nd hk hlive
  unfold dagLocal
  have hcard : ws.length ≤ fuel + 1 := by
    have := liveBin_card_le hlive
    rw [List.toFinset_card_of_nodup nd] at this; omega
  have h1 : Nat.blt (fuel + 1) ws.length = false := by
    cases h : Nat.blt (fuel + 1) ws.length; rfl; have := Nat.blt_eq.mp h; omega
  have h2 : dagPart ws goal (mask ^^^ goal) = true := dagPart_live hgm hlive
  have h3 : knownCloses goal bounds (fuel, ws, hist) = false :=
    knownCloses_sound hknown hsub nd hk hlive
  simp [h1, h2, h3]

def treeBlock (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      if Nat.blt a b then
        let m := (a + b) / 2
        if Nat.beq a m then f a else next a m && next m b
      else true) (hi - lo + 1)) lo hi

theorem treeBlock_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlock lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  unfold treeBlock at h
  suffices ∀ steps a b, b - a ≤ steps →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      ∀ i, a ≤ i → i < b → f i = true by
    intro i h1 h2; exact this (hi - lo + 1) lo hi (by omega) h i h1 h2
  intro steps
  induction steps with
  | zero => intro a b hba _ i h1 h2; omega
  | succ s ih =>
    intro a b hba h i h1 h2
    dsimp only at h
    have hab : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
    simp only [hab, ite_true] at h
    set m := (a + b) / 2
    by_cases ham : a = m
    · have hbm : Nat.beq a m = true := Nat.beq_eq.mpr ham
      simp only [hbm, ite_true] at h
      have hia : i = a := by omega
      subst hia; exact h
    · have hbm : Nat.beq a m = false := beq_false_ne ham
      simp only [hbm, Bool.false_eq_true, ite_false] at h
      rcases Bool.and_eq_true_iff.mp h with ⟨hl, hr⟩
      by_cases him : i < m
      · exact ih a m (by omega) hl i h1 him
      · exact ih m b (by omega) hr i (by omega) h2

theorem block_join {a m b : Nat} {f : Nat → Bool}
    (h1 : ∀ i, a ≤ i → i < m → f i = true)
    (h2 : ∀ i, m ≤ i → i < b → f i = true) :
    ∀ i, a ≤ i → i < b → f i = true := by
  intro i hi1 hi2
  by_cases h : i < m
  · exact h1 i hi1 h
  · exact h2 i (by omega) hi2

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Nat.blt dest count &&
      match states dest with
      | none => false
      | some saved => Nat.beq saved.1 state.1 && (saved.2.1 == state.2.1)

def dagCheckChildren (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := ws.length
  !(ws.contains goal) &&
    (Nat.beq fuel 0 ||
      (Nat.blt n 17 &&
        treeBlock 0 n (fun a =>
          let x := ws.getD a 0
          treeBlock (a + 1) n (fun b =>
            let y := ws.getD b 0
            treeBlock 0 4 (fun op =>
              forceW (binOp mask op x y) (fun z =>
                Nat.beq z 0 || ws.contains z ||
                  treeBlock 0 4 (fun keep =>
                    let keepA := Nat.beq (keep &&& 1) 1
                    let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
                    let newLen := n - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0)
                    Nat.blt fuel newLen ||
                      forceWs (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))) (fun ws' =>
                        let ch := (fuel - 1, ws', (z, x, y) :: hist)
                        dagLocal mask goal bounds ch || ref (makeToken a b op keep) ch))))))))

def dagCheckNode (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren mask goal bounds (dagRef count states links (i + 1)) st

def dagCheckRoots (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) (fun token =>
    forceWs (subsetWords stock token) (fun ws =>
      let st := (fuel, ws, [])
      dagLocal mask goal bounds st || ref token st))

theorem getElem_index_lt {l : List Nat} {x : Nat} (hx : x ∈ l) :
    ∃ i < l.length, l.getD i 0 = x := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
  refine ⟨i, hi, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]

theorem list_len_child {x y z : Nat} {ws : List Nat} {keepA keepB : Bool}
    (nd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hxy : x ≠ y) (hz : z ∉ ws) :
    (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).length =
      ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) := by
  have nd' : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).Nodup :=
    insertSorted_nodup (fun hm => hz (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
  have h1 := List.toFinset_card_of_nodup nd'
  have h2 := List.toFinset_card_of_nodup nd
  have hset : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).toFinset =
      insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
    ext w
    simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
  rw [hset] at h1
  have hz' : z ∉ dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset) :=
    fun hm => hz (List.mem_toFinset.mp (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm)))
  rw [Finset.card_insert_of_notMem hz'] at h1
  set T := dropIf (!keepB) y ws.toFinset
  have hxb : x ∈ T := by
    unfold T dropIf; split
    · exact Finset.mem_erase.mpr ⟨hxy, List.mem_toFinset.mpr hx⟩
    · exact List.mem_toFinset.mpr hx
  have hcb : T.card = ws.toFinset.card - (if keepB then 0 else 1) := by
    unfold T dropIf; cases keepB
    · have := Finset.card_erase_add_one (List.mem_toFinset.mpr hy); simp; omega
    · simp
  have hca : (dropIf (!keepA) x T).card = T.card - (if keepA then 0 else 1) := by
    unfold dropIf; cases keepA
    · have := Finset.card_erase_add_one hxb; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp
  have hlen2 : 2 ≤ ws.toFinset.card := by
    have hsub : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact List.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hy
    have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
    have := Finset.card_le_card hsub; omega
  rw [← h1, hca, hcb, h2]
  cases keepA <;> cases keepB <;> simp <;> omega

theorem dagAllNodes {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1) (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNode at hchk
    rw [htr] at hchk
    unfold dagCheckChildren at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hchk
    obtain ⟨hnohit, hstep⟩ := hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hnohit; exact Bool.noConfusion hnohit
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      rcases hstep with hrem0 | ⟨hn17, hblock⟩
      · exact hrem_pos hrem0
      · have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
        have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
        obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
        obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
        have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
        have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
            ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
              ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
              ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
              binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
              LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
          by_cases hlt : ia0 < ib0
          · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
              by simp only [hlt, ite_true]; exact hea0,
              by simp only [hlt, ite_true]; exact heb0,
              by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
          · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
            have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
              ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
            exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
              by simp only [hlt, ite_false]; exact heb0,
              by simp only [hlt, ite_false]; exact hea0,
              by rw [hea0, heb0, hopEq],
              by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
        set x := ws.getD a 0
        set y := ws.getD b 0
        set z := binOp mask op x y
        set keep := (if keepA then 1 else 0) + (if keepB then 2 else 0)
        have hkeep_lt : keep < 4 := by cases keepA <;> cases keepB <;> simp [keep]
        have hkA : Nat.beq (keep &&& 1) 1 = keepA := by cases keepA <;> cases keepB <;> decide
        have hkB : Nat.beq ((keep >>> 1) &&& 1) 1 = keepB := by cases keepA <;> cases keepB <;> decide
        have hkA' : (keep &&& 1 = 1) ↔ keepA = true := by cases keepA <;> cases keepB <;> decide
        have hkB' : ((keep >>> 1) &&& 1 = 1) ↔ keepB = true := by cases keepA <;> cases keepB <;> decide
        have hA := treeBlock_at hblock (Nat.zero_le a) ha_lt
        have hB := treeBlock_at hA (by omega : a + 1 ≤ b) hb_lt
        have hO := treeBlock_at hB (Nat.zero_le op) hop_lt
        simp only [forceW_eq, Bool.or_eq_true, Nat.beq_eq] at hO
        have hznz : z ≠ 0 := hzeq.symm ▸ hz0
        have hznm : ws.contains z = false := by
          cases h : ws.contains z
          · rfl
          · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
        rcases hO with (hz' | hcm) | hK
        · exact hznz hz'
        · rw [hznm] at hcm; exact Bool.noConfusion hcm
        · have hKe := treeBlock_at hK (Nat.zero_le keep) hkeep_lt
          simp only [hkA, hkB, hkA', hkB', forceWs_eq, Bool.or_eq_true, Nat.blt_eq] at hKe
          set ws' := insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))
          have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
          have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
          have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
          have hzNotW : z ∉ ws := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
          have hnd' : ws'.Nodup :=
            insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
          have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
            ext w; simp only [ws', List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
          have hlive' : LiveBin mask goal k' ws'.toFinset := by rwa [hset']
          have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
          have hcard' : ws'.length ≤ rem := by
            have := liveBin_card_le hlive'
            rw [List.toFinset_card_of_nodup hnd'] at this; omega
          rcases hKe with hwide | hloc | href
          · change ws'.length = _ at hlen'; rw [← hlen'] at hwide; omega
          · have hopen := dagLocal_open (state := (rem - 1, ws', (z, x, y) :: hist)) hgm hknown hsub hnd' (k := k') (by omega) hlive'
            rw [hopen] at hloc; exact Bool.noConfusion hloc
          · unfold dagRef at href
            split at href
            · contradiction
            · rename_i dest _
              simp only [Bool.and_eq_true, Nat.blt_eq] at href
              obtain ⟨hdest, hst⟩ := href
              cases htr2 : dagTrace mask stock fuel forest dest with
              | none => rw [htr2] at hst; contradiction
              | some saved =>
                rw [htr2] at hst
                simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
                obtain ⟨hfEq, hwEq⟩ := hst
                have hbelow : rem - 1 < cap := by omega
                exact ih (rem - 1) hbelow dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive')

theorem lowerDag {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hroots : dagCheckRoots mask goal bounds
      (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hchk := treeBlock_at hroots (Nat.zero_le tok) htok
  simp only [forceWs_eq, Bool.or_eq_true] at hchk
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  rcases hchk with hloc | href
  · have hopen := dagLocal_open (state := (fuel, subsetWords stock tok, [])) hgm hknown hsub hnd (k := k) (by omega) hlive'
    rw [hopen] at hloc; exact Bool.noConfusion hloc
  · unfold dagRef at href
    split at href
    · contradiction
    · rename_i dest _
      simp only [Bool.and_eq_true, Nat.blt_eq] at href
      obtain ⟨hdest, hst⟩ := href
      cases htr : dagTrace mask stock fuel forest dest with
      | none => rw [htr] at hst; contradiction
      | some saved =>
        rw [htr] at hst
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
        obtain ⟨hfEq, hwEq⟩ := hst
        exact dagAllNodes hgm hknown hsub snd hnodes fuel dest saved hdest htr hfEq k (by omega) (hwEq ▸ hlive')

def unpack (data width idx : Nat) : Nat :=
  (data >>> (idx * width)) &&& ((1 <<< width) - 1)

def unpackForest (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := pBits + tBits
  let code := unpack data w i
  (code >>> tBits, code &&& ((1 <<< tBits) - 1))

def unpackLinks (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpack index idxW parent
    let sz := entry &&& ((1 <<< sizeBits) - 1)
    let off := entry >>> sizeBits
    let w := tokBits + destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        if Nat.blt lo hi then
          let mid := (lo + hi) / 2
          let code := unpack data w mid
          let key := code &&& ((1 <<< tokBits) - 1)
          if Nat.beq tok key then some (code >>> tokBits)
          else if Nat.blt tok key then next lo mid else next (mid + 1) hi
        else none) steps) off (off + sz)

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

def binaryCost (gs : List Gate) : Nat := (gs.filter isBinary).length

def legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def evalBit (k : Nat) (w : Nat) : Bool := w.testBit k

def stepBool (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def actionWord (w : List Nat) (g : Gate) : Nat := match g.op with
  | .not => fullMask ^^^ ((g.inputs.head?.map (fun i => w.getD i 0)).getD 0)
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) fullMask
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0


theorem fullMask_eq : fullMask = 2 ^ 128 - 1 := by decide

theorem fullMask_bit {k : Nat} (hk : k < 128) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {k : Nat} (hk : k < 128) :
    stepBool (w.map (evalBit k)) g = (w ++ [actionWord w g]).map (evalBit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hcap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hcap
  have hfm := fullMask_bit hk
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [stepBool, List.map_cons, List.map_nil, readBit, List.map_append, actionWord,
      GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq,
      Bool.and_true, Bool.or_false, evalBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.zero_testBit, hfm, Bool.true_xor]

set_option maxRecDepth 10000 in
def packedNum_0 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa, 0xaaaaaaaa])
set_option maxRecDepth 10000 in
def packedNum_1 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccccccc, 0xcccccccc, 0xcccccccc, 0xcccccccc])
set_option maxRecDepth 10000 in
def packedNum_2 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0xf0f0f0f0, 0xf0f0f0f0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_3 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff00, 0xff00ff00, 0xff00ff00, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_4 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff0000, 0xffff0000, 0xffff0000, 0xffff0000])
set_option maxRecDepth 10000 in
def packedNum_5 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffffffff, 0x0, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_6 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffffffff, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_7 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x55555555, 0x55555555, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_8 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x33333333, 0x33333333, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_9 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0xf0f0f0f, 0xf0f0f0f, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_10 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0xff00ff, 0xff00ff, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0xffff, 0xffff, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0x0, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7773777, 0x7571757, 0x5553777, 0x5551557])
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x1111113])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc209800f, 0xf0836105, 0x9c211841, 0x2f085610, 0xdc21984, 0x43f08761, 0x149c2918, 0x852f0a56, 0x614dc299, 0x9853f0a7, 0x7618dc31, 0x92063f0c, 0x7840d04, 0xa9e15342, 0x404864d0, 0x1292202c, 0xc504894a, 0xf141a282, 0x4c5a80a0, 0x9317202d, 0x147468b, 0x109200c4, 0x48148851, 0x924d240c, 0x64c40927, 0x99390262, 0x1458249c, 0x2516492c, 0xe265c40b, 0xba997502])
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21038001, 0x23623413, 0x4013e13a, 0xa4462422, 0x5a05244, 0x5c15a15a, 0x646225e2, 0x7606e46, 0x7e476476, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x860])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0xc1b0817, 0x1423101f, 0x1c2b1827, 0x2433202f, 0x2c3b2837, 0x3523303f, 0x3d2b3927, 0x4533412f, 0x4d3b4937, 0x5633513f, 0x5e3b5a37, 0x6524623f, 0x68346410, 0x71346c3c, 0x7934753c, 0x7c247820, 0x8524802c, 0x8c248928, 0x9434902c, 0x9d40983c, 0xa640a14c, 0xae34aa4c, 0xb014ad20, 0xb824b418, 0xc014bc28, 0xc934c418, 0xd040cd3c, 0xda40d44c, 0xe024de4c, 0xe924e428, 0xf040ed28, 0xf940f44c, 0xfd4c])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33333333, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x1113333, 0x1111113])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11111111, 0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030303, 0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330033, 0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3333, 0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3131313, 0x0, 0x1111113])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222, 0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020202, 0x2020202, 0x2020202, 0x2020202])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220022, 0x220022, 0x220022, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2222, 0x2222, 0x2222, 0x2222])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x0, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2222222, 0x2020202, 0x2222, 0x2])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1026001f, 0x40d8205c, 0x46081f0, 0x158209c1, 0x66082f04, 0xd820dc10, 0x6083f041, 0x8211c108, 0x84f0425, 0x249c1246, 0x92f04958, 0x4dc12660, 0x3f049d82, 0x1c128609, 0xf04a5825, 0xc1466094, 0x51d828d, 0x14860a3f, 0x5258291c, 0x6860a4f0, 0xa582d1c1, 0x680b4f05, 0x2080f040, 0x8204c102, 0xa530528, 0x295c14aa, 0xc1306088, 0x93c1c980, 0xd2076803, 0x581da80e, 0xf0a0683b, 0x82e28140, 0xe0485c5, 0x381a1c0b, 0xe088703c, 0xda81c130, 0x287b5c3, 0xa2240612, 0xa8914c48, 0x2457122, 0x89b484da, 0x2c57162a, 0xba4c5d20, 0x4531a288, 0x85c6c283, 0x971b4a0d, 0x5c6da836, 0xa1e048db, 0xc7ca03c0, 0x24048f94, 0x9122480a, 0x5289224c, 0x5a24a522, 0x2692b489, 0x284c4e26, 0x1385c9c])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd0001, 0xa4452029, 0x33109688, 0xc80e4066, 0x7613909, 0xd19e80f4, 0x11408613, 0x61451a28, 0xa6813409, 0x409e14d0, 0x510a8814, 0x81640a63, 0xb61590ac, 0x2e81740, 0x744ba05d, 0x1650b089, 0x481a40ce, 0xd206903, 0x903481a4, 0x1a40d206, 0x20690348, 0x3481a40d, 0x40d20690, 0x6903481a, 0x81a40d20, 0xd2069034, 0x3481a40, 0xa40d2069, 0x6903481, 0x481a40d2, 0xd206903, 0x903481a4, 0x1a40d206, 0x20690348, 0x3481a40d, 0x40d20690, 0x6903481a, 0x81a40d20, 0xd2069034, 0x3481a40, 0xa40d2069, 0x6903481, 0x481a40d2, 0x3])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x204c001f, 0x6c10170, 0x8c201f06, 0xc30270a0, 0x402f0e0a, 0x37120cc, 0x3f160ec5, 0x71a10c60, 0x1e12c704, 0x248c804f, 0x4ac91272, 0xcca12f26, 0xcb1372a4, 0xc13f2e4e, 0x1473250c, 0x4f3652cd, 0x73a8cce1, 0x3e8ecf23, 0x290d023f, 0x92d12474, 0xd224f46, 0xd33474ad, 0x434f4ed2, 0x3c520d1, 0x4c561115, 0xc5a51160, 0x5e551714, 0x2111815c, 0x4c1904c6, 0x1a13c66, 0x1b3486ad, 0xc3586ed4, 0x3c720d1, 0x5877141d, 0xc7a091e4, 0x7e0d1f02, 0x2112003c, 0xd42104c8, 0x52235c86, 0x230188a0, 0x414c8e51, 0x15c92552, 0x4896d025, 0xc9a55263, 0x9e902715, 0x2512824c, 0x142914ca, 0x42a05ca6, 0x2b25caa9, 0xc35caed4, 0x28b2092, 0x4cb6502d, 0x8ba092e1, 0xbe912f02, 0x2513024c, 0xd131148c, 0xd32348c6, 0x33138ca4, 0x405cce14, 0x3])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33330000, 0x0, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11110000, 0x0, 0x11110000])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030000, 0x0, 0x3030000])
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330000, 0x0, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3130000, 0x0, 0x1110000])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000, 0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11110000, 0x11110000, 0x11110000, 0x11110000])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030000, 0x3030000, 0x3030000, 0x3030000])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330000, 0x330000, 0x330000, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x0, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3330000, 0x3130000, 0x1110000, 0x1110000])
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x11001100, 0x11001100])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3000300, 0x3000300])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3300, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x1003300, 0x1001100])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300, 0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11001100, 0x11001100, 0x11001100, 0x11001100])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000300, 0x3000300, 0x3000300, 0x3000300])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3300, 0x3300, 0x3300, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3003300, 0x3001300, 0x1003300, 0x1001100])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x10101010, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x300030, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x103030, 0x101010])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030, 0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10101010, 0x10101010, 0x10101010, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300030, 0x300030, 0x300030, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030, 0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x0, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x303030, 0x101010, 0x103030, 0x101010])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111, 0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x3030303, 0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x330033, 0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333, 0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333333, 0x3131313, 0x1113333, 0x1111113])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1466003f, 0x51d828dc, 0x4860a3f0, 0x258291c1, 0x860a4f05, 0x582d1c16, 0x80b4f05a, 0x4958204, 0x194c0a2b, 0x6d48329c, 0xc560daf0, 0x91838b41, 0x56112b08, 0x5848b424, 0x6162f0ad, 0x76ba324, 0x21221009, 0x84984246, 0x4a210958, 0x68a4b442, 0x9a12d209, 0xb8523528, 0xe96178b0, 0xc62352d2, 0x1a914c6a, 0x825c39a3, 0x6d313268, 0x95c542e2, 0x5315ad0a, 0x3c6c2e2e, 0x2e0b969])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x34c0e001, 0xd196420c, 0x53c4744, 0xaca8d2aa, 0x85b23335, 0x83b2760e, 0x7a4f41e, 0x3081f9bf, 0x61843084, 0x4518830c, 0x8c118230, 0x18230460, 0x304608c1, 0x618c1182, 0xe11c2384, 0x638c708, 0x84909212, 0x9212424, 0x12424849, 0x24849092, 0x124])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1466003f, 0xd1d848dc, 0x486223f0, 0x258c91c5, 0x86424f1d, 0x594d1c96, 0x8634f2da, 0x1c958d04, 0x814c3e2b, 0x4d49129c, 0x4564daf2, 0x91958b4a, 0x565d2b2c, 0xd598b4c4, 0xe69ab2c8, 0x5c48cdc5, 0x75aea8d5, 0xf488f024, 0x52640919, 0x28912568, 0xa2449163, 0x912b4591, 0xace4d266, 0x89245a11, 0xd417a90b, 0xc2393d18, 0x697544aa, 0xa49b11ad, 0x8d6d6acc, 0x456d1ea6, 0x1ad68b72, 0xcbc125ed, 0x31269825, 0xcc2e64d3, 0x5ad1a15c, 0x9226c533, 0x689b85cc, 0x9e624d70, 0x1c85ce0])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x1557])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x5551557])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff, 0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5555, 0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f, 0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff, 0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1757, 0x0, 0x1557])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1700])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1757])
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x7571757])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x7001700])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff00, 0x0, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55005500, 0x0, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33003300, 0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f00, 0x0, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00, 0x0, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x7001700, 0x0, 0x5001500])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff0000])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x7570000])
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff0000, 0x0, 0xffff0000])
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55550000, 0x0, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0000, 0x0, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff0000, 0x0, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x7570000, 0x0, 0x5550000])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555, 0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f, 0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff, 0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x7571757, 0x0, 0x5551557])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20f8003f, 0x8dc08560, 0x5c0a3f02, 0xc0a5f029, 0xb5702d4, 0xb5f02d6c, 0x53049580, 0xb04d5c13, 0x4d7c135, 0x691c1a43, 0x93c1a4b0, 0xf81a5106, 0x82266088, 0x236a08d9, 0x46609188, 0x6e091a82, 0xa0a4e024, 0xa9b8293, 0xad982b62, 0xdb82b6a0, 0xa82c660a, 0x831600b1, 0x325e0c58, 0x36d0cd84, 0x590ed543, 0x8100d83b, 0x104e8413, 0x8d44234, 0x8e842361, 0x38434d10, 0x4435c10d, 0x436d10d7, 0x46510db8, 0x6e111984, 0x21258048, 0x12988496, 0x29b44a6c, 0xd644a6e1, 0x804b5e12, 0x84c62131, 0x5235140f, 0x36614d38, 0x6e151b45, 0x51615854, 0x181485a5, 0x8904615e, 0x49062491, 0xb06a5c1a, 0x726c1c5, 0x82541d18, 0xa4c22490, 0x6c229b08, 0x2494091, 0x26d80936, 0xa0a8a46c, 0x4a0a9262, 0x80b9602c, 0xc4602ed, 0xda6c34d7, 0x25e37180, 0x6042d70f, 0x4e9792c, 0x5c491646, 0x8d1725c])
set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd7182386, 0x698b5660, 0x19a5c62d, 0xb84e68d7, 0xb6c6e509, 0x6078db1d, 0x7a5b1e4, 0x7e981eb6, 0xf181fa6c, 0xd8204607, 0x3a2b6086, 0x231428c1, 0x5c6094d7, 0xb50bcd42, 0x3a])
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_153, packedNum_154])
set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x94054001, 0x2a910285, 0x394a4796, 0x36c73432, 0x4726b1bd, 0x30e0c6fe, 0x7141890c, 0x10c70e2c, 0x64c92419, 0x419814b8, 0x4d8a6c13, 0xc13e09d1, 0xa10cf8a7, 0x6905442, 0x4e0a7053, 0x154029c3, 0xac3541a8, 0x2ad05606, 0x78abc15a, 0x9623b105, 0x825c02d0, 0x2fc3783b, 0x84c02600, 0xe4032018, 0x5923c80, 0xce1e7033, 0x3505a23, 0xb20d61eb, 0x2ed23643, 0xa41ce2e2, 0x1eb1748b, 0x783b83da, 0x1de0ef07, 0xf07783bc, 0x3bc1de0e, 0xe0ef0778, 0x7783bc1d, 0xc1de0ef0, 0xf00f787b, 0x83c41e20, 0xe20f1078, 0x7883c41, 0xc41e20f1, 0xf107883, 0x883c41e2, 0x1e20f107, 0x107883c4, 0x3c43e20f, 0x40f20790, 0x7903c81e, 0x83e40f20, 0xf307983c, 0x83cc1e60, 0xe60f3079, 0x7983cc1, 0xcc1e60f3, 0xf307983])
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x41f0003f, 0x6e041580, 0x8223f034, 0xc97c152b, 0x57076a60, 0xc25ad843, 0xb4ac14d7, 0xab863530, 0xe1cd6c35, 0x82430f6b, 0x92c45238, 0x11349e24, 0x551f0a25, 0x4cc2a938, 0x50bb6616, 0x3318861b, 0xc6a1a8cc, 0xe072370d, 0x1e2743a4, 0x5230aa36, 0xc43e9b85, 0x10b66206, 0x6db889b5, 0x6a248cc4, 0x898b012c, 0x646c4e58, 0x371425e1, 0xa52d84a1, 0x13691a6c, 0x8f8a9b69, 0x6284ac3e, 0x81a89426, 0x6b256d54, 0xb0e35d2c, 0x18138b41, 0x138100cc, 0xd0bc9d17, 0x3146a608, 0xd1d19236, 0x9a408f4c, 0x1ab4e346, 0xed74d9ae, 0x6e386da6, 0x8ea329cb, 0x48d47719, 0x1f1c46d3, 0xc2215834, 0xe9603c0d, 0x8d4f8b11, 0x22447a2e, 0x69329fa6, 0x4da809b0, 0x8a126e41, 0x76d48e9a, 0x35e436b2, 0xb8e5b6a2, 0x458c088d, 0x6b6a3462, 0x7c875b8d, 0x704e470, 0x8d44833, 0x452247a9, 0x495268c2, 0x969c68d3])
set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb321b654, 0xa6918929, 0x5c6d438c, 0xf932372, 0x64d0ac1e, 0x392a8986, 0x6aa38975, 0xa23564a, 0x88d98e1b, 0x36a4b6d2, 0xb8e2b6a6, 0x4f0a4935, 0x520a815e, 0x48a49254, 0x2a25c532, 0xa5b145b2, 0x60564d8a, 0x149b22bc, 0x9248b095, 0x362d24c5, 0xb85b16d, 0xf3605d4a, 0x1b17db02, 0x661054c1, 0x75ab3112, 0x250bed69, 0x3216063, 0xcd18195b, 0xb5c65468, 0x81a13633, 0x6346cd31, 0xd1a3525e, 0xa8d44a18, 0x32a34684, 0x9b1adae, 0x366c8c0d, 0x1b52f322, 0xd2c0da9b, 0x3632a346, 0x8dd181a1, 0x825c6f24, 0x8e1c51a3, 0xe736b8e4, 0x642b2983, 0x6b4e8d59, 0x43782475, 0xea931c49, 0x138764b8, 0x71951a39, 0x75468eed, 0x272a03e, 0x84b4159e, 0x38034792, 0xc8d1cc9c, 0x6c77470e, 0x1d11a3d3, 0xc8c0f6db, 0xb03e96c7, 0x8fe981f9, 0xc60804d, 0x9b1fcb04, 0xe828c0d0, 0x70232a82, 0x2c0fa1b1])
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x41b6080, 0xae0fa11b, 0x568509c, 0xd618a12f, 0x6c47acc8, 0x1af3e352, 0xc0fc1b21, 0x41260812, 0x8db20d36, 0x645f4990, 0x1951a292, 0x84d90ed7, 0xb2444606, 0xf6d51e9, 0x4a50896a, 0x8d229a84, 0x114])
set_option maxRecDepth 10000 in
def packedNum_160 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_157, packedNum_158, packedNum_159])
set_option maxRecDepth 10000 in
def packedNum_161 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x55555555, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_162 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0f0f, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_163 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff00ff, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_164 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffff, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_165 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_166 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5553777, 0x5551557])
set_option maxRecDepth 10000 in
def packedNum_167 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_168 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_169 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_170 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_171 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3777, 0x1557])
set_option maxRecDepth 10000 in
def packedNum_172 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555, 0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_173 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f, 0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_174 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff, 0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_175 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_176 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_177 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3777, 0x1757, 0x3777, 0x1557])
set_option maxRecDepth 10000 in
def packedNum_178 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a, 0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_179 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa, 0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_180 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa, 0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_181 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0x0, 0xaaaaaaaa])
set_option maxRecDepth 10000 in
def packedNum_182 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0xaaaaaaaa])
set_option maxRecDepth 10000 in
def packedNum_183 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_184 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_185 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_186 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7773777, 0x7571757])
set_option maxRecDepth 10000 in
def packedNum_187 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff00, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_188 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_189 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_190 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_191 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7003700, 0x7001700])
set_option maxRecDepth 10000 in
def packedNum_192 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500, 0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_193 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0xf000f00, 0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_194 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00, 0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_195 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff00, 0x0, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_196 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7003700, 0x7001700, 0x5003700, 0x5001500])
set_option maxRecDepth 10000 in
def packedNum_197 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_198 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_199 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_200 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_201 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x703070, 0x501050])
set_option maxRecDepth 10000 in
def packedNum_202 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_203 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_204 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_205 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_206 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3070, 0x1050])
set_option maxRecDepth 10000 in
def packedNum_207 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0f0f0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_208 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_209 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_210 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_211 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x503070, 0x501050])
set_option maxRecDepth 10000 in
def packedNum_212 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0x0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_213 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x0, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_214 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0x0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_215 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0x0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_216 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x703070, 0x0, 0x503070])
set_option maxRecDepth 10000 in
def packedNum_217 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050, 0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_218 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0, 0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_219 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0, 0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_220 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x703070, 0x501050, 0x503070, 0x501050])
set_option maxRecDepth 10000 in
def packedNum_221 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_222 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_223 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_224 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7773777, 0x0, 0x5553777])
set_option maxRecDepth 10000 in
def packedNum_225 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff0000, 0xffff0000])
set_option maxRecDepth 10000 in
def packedNum_226 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_227 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_228 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_229 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7770000, 0x7570000])
set_option maxRecDepth 10000 in
def packedNum_230 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000, 0x55550000, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_231 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0xf0f0000, 0xf0f0000, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_232 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0xff0000, 0xff0000, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_233 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff0000, 0x0, 0xffff0000])
set_option maxRecDepth 10000 in
def packedNum_234 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7770000, 0x7570000, 0x5550000, 0x5550000])
set_option maxRecDepth 10000 in
def packedNum_235 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_236 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3300, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_237 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_238 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3700, 0x1700])
set_option maxRecDepth 10000 in
def packedNum_239 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500, 0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_240 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00, 0xf00, 0xf00, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_241 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0x0, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_242 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3700, 0x1700, 0x3700, 0x1500])
set_option maxRecDepth 10000 in
def packedNum_243 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_244 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_245 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_246 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_247 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3777, 0x1757])
set_option maxRecDepth 10000 in
def packedNum_248 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x0, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_249 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0x0, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_250 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7003700, 0x0, 0x5003700])
set_option maxRecDepth 10000 in
def packedNum_251 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_252 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_253 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf00, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_254 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_255 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3700, 0x1500])
set_option maxRecDepth 10000 in
def packedNum_256 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff00ff00, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_257 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_258 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_259 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_260 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5003700, 0x5001500])
set_option maxRecDepth 10000 in
def packedNum_261 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_262 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8370007f, 0x70083f00, 0x84f0084, 0x67008660, 0x86a008, 0xa3300966, 0x300a3b00, 0xa4b00a4, 0x4300a6b0, 0xb4700b, 0xb4f00b4b, 0xb00b6700, 0xc6700b6, 0x7600c6b0, 0x1356011, 0x47a0145a, 0x60157701, 0x1b560197, 0x5601b760, 0x1d7701c, 0x47702176, 0x60257a02, 0x2c760297, 0x330312b0, 0x313b031, 0x23f03237, 0xf0336303, 0x3c7d0336, 0x47043430, 0x434b043, 0x8670434f, 0x30486f04, 0x492b0492, 0x3b049330, 0x4963049, 0xa330496b, 0xb04a3704, 0x4a3f04a3, 0x6704a630, 0x4a6b04a, 0xb6304a6f, 0xb04b6704, 0x4b6f04b6, 0x56050240, 0x5276052, 0x57705456, 0xa0557b05, 0x5a7a05a5, 0x5605b7a0, 0x5d7705c, 0x24605d7b, 0x70627606, 0x68240647, 0x46068260, 0x6a4706a, 0xa7706a76, 0xa06a7a06, 0x6c5706b7, 0x7706c770, 0x724606d, 0x25607247, 0xf0725707, 0x74570725, 0x340745f0])
set_option maxRecDepth 10000 in
def packedNum_263 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7b76079, 0x5c08052, 0x10805e08, 0x82530825, 0x760825b0, 0x8377083, 0x4760837a, 0xa0847708, 0x85760847, 0x7a085770, 0x857b085, 0xb7608b56, 0x708c7608, 0x924908d7, 0x76093770, 0x9576094, 0xa7309a71, 0x309a7b09, 0x9c7709c7, 0x7d09c7b0, 0x9c7f09c, 0x8770a356, 0x10a87f0a, 0xaa730aa7, 0x730aa7b0, 0xab770ab, 0xb7d0ab7b, 0x90ab7f0a, 0xb3450b24, 0x4a0ba460, 0xc37a0bb, 0x3560c476, 0x60e2460d, 0xec760e34, 0x460ed760, 0xf47d0f3, 0x38c0fc76, 0x61334610, 0x41361393, 0x701417c1, 0x14c7114c, 0x93815834, 0x415a3415, 0x785c1713, 0x561785e1, 0x19b65183, 0x1419b7d, 0x61a1461a, 0xa94a1a34, 0x461a9721, 0x1ab7e1ab, 0x8141b136, 0x61b8161b, 0xb9721b93, 0x141b97e1, 0x1c0161c0, 0x1461c136, 0xd1c4751c, 0xd2741c47, 0x421d27c1, 0x1d84c1d8, 0x9411d84e, 0x91dc681d, 0xdc721dc6])
set_option maxRecDepth 10000 in
def packedNum_264 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x461dc7e1, 0x1e9391e2, 0x2461f244, 0x1f24c1f, 0xf9711f97, 0x7d202641, 0x2113920b, 0x23521234, 0xc2123821, 0x19702187, 0x70219712, 0x21a7c21a, 0xd7c21c70, 0x42213921, 0x316a2236, 0x67233462, 0x23c76234, 0xd7623c7a, 0x623d7a23, 0x447d2434, 0x7624a5e2, 0x24c7a24c, 0xa542528c, 0x625c5425, 0x6a562627, 0x5626c562, 0x2785e274, 0xc7627b52, 0x427c7a27, 0x937628c5, 0x7a294762, 0x29b7d294, 0x96a2a28c, 0x62ac672a, 0xb1762b14, 0x7a2b27a2, 0x2bb562ba, 0xc7a2bc76, 0xd2c8762b, 0xcc652cb7, 0x462da442, 0x2da562da, 0x14c2f28c, 0xe3014e30, 0x4563035, 0x5c3045a3, 0x3135d309, 0x45432154, 0x832a6c32, 0x325432e8, 0x76341763, 0x34b76348, 0xc7634b7a, 0x634c7a34, 0x4d7a34d7, 0x66353673, 0x35a76354, 0xb7a35b76, 0x635c7635, 0x5d7a35d7, 0x71362763, 0x37b7237a, 0xc6937b7e, 0x83848c37])
set_option maxRecDepth 10000 in
def packedNum_265 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8b5e3857, 0x7e393723, 0x39469393, 0xd7839b8c, 0x23a45e39, 0xa87e3a87, 0x7e3ab7d3, 0x3ac7d3ab, 0xe7e3ac7e, 0xe3b8423a, 0xc8523b84, 0x763cb763, 0x3cd763cc, 0x4653cd7a, 0xc3db7e3d, 0xea763e48, 0x8c3f4743, 0x4047e3f5, 0xa4440a56, 0x44214441, 0x2b8c4258, 0x8c433444, 0x44852435, 0x38c45380, 0x64548c45, 0x70244624, 0x4c472444, 0x47254472, 0xc8447934, 0xc4808c47, 0x8b544848, 0x4648c8c4, 0x4a8424a2, 0xc704a84e, 0xa5393651, 0x3a365393, 0x365785c5, 0x5a964592, 0xd705fb6d, 0x863c6861, 0x583264c6, 0x686583e6, 0x6883267c, 0x46868b59, 0x96a01a69, 0x8426ca5, 0x4e709427, 0x71032709, 0x36672b46, 0x88296873, 0xb5c8fc6, 0x7c91c5c9, 0x9237c920, 0xc689247c, 0x49647c95, 0xb1349813, 0x7c9e37c9, 0xaa47c9e4, 0xb50b137c, 0xbe854b5, 0x9830be94, 0xc])
set_option maxRecDepth 10000 in
def packedNum_266 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_262, packedNum_263, packedNum_264, packedNum_265])
set_option maxRecDepth 10000 in
def packedNum_267 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x401a8001, 0x306ca0b1, 0x9c231040, 0xa40b0212, 0x49c31c05, 0xb0514102, 0x35ac5d70, 0xf5a1d88, 0x4d24943, 0xb166228e, 0x46594b5, 0x509a4334, 0x6026b08d, 0xdb19b223, 0x38466f0c, 0xe801c84, 0x3a00740, 0x4e801d0, 0x423a4274, 0x780ec19d, 0xe403bc67, 0x7904f201, 0x9ea13cc4, 0x47b80f60, 0x21f233dc, 0x4c8004fc, 0xf020e840, 0x45a87890, 0x1f123c14, 0x4904908d, 0x127224c1, 0x24bd0959, 0x11392a6e, 0xe3508a9f, 0x8154a328, 0xb225548a, 0xae855b12, 0x2cc15790, 0x4b495671, 0x1ae035b8, 0x8cbb1173, 0x1230015e, 0x186c2858, 0x8a0b1216, 0x6344c589, 0x9940b1e5, 0x365c0ca8, 0x899a2b2e, 0x626844cf, 0x68da5434, 0x7026c10d, 0xdd85ba0b, 0x38626f0e, 0x6e3a5c51, 0x3ba65740, 0xeef95d8, 0x13bd6679, 0xe84fc09f, 0x13f847, 0x81850112, 0x20a14102, 0x48303060, 0x9211241a, 0xa386490a])
set_option maxRecDepth 10000 in
def packedNum_268 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8e200c3, 0x48189011, 0x12962504, 0x45c58a89, 0x71b92332, 0x247c18ec, 0xc121823f, 0x30486090, 0xc121824, 0x43048609, 0x90c12182, 0x24304860, 0x90c3218, 0x2440488, 0x910922, 0x40248049, 0x92092032, 0x24824904, 0x49409243, 0x125064a0, 0xc96192c, 0x4126824c, 0xd049a093, 0x34126824, 0x4d049a09, 0x93432682, 0x24e049c0, 0x19383270, 0x250049e, 0x20940328, 0x902510ca, 0xa8294852, 0x2b025604, 0x4ae09583, 0x12c86571, 0x4b41968, 0xc12d825b, 0xb0cb6096, 0x7012e025, 0x5c04b809, 0x97012e02, 0x65c24b80, 0x9841300, 0xe610cc2, 0xc0994331, 0x3026604c, 0xcc099813, 0x33026604, 0x4ce09983, 0x13382670, 0x4ce199c, 0x1340268, 0x804d009a, 0xa0134026, 0x6804d009, 0x9a013402, 0x26804d00, 0x9a01340, 0x86680cd0, 0x409a8134, 0x5026a04d, 0xd609a833, 0x35826b04, 0x4d609ac1])
set_option maxRecDepth 10000 in
def packedNum_269 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x135826b0, 0x4d609ac, 0xc135826b, 0xb04d609a, 0xac135826, 0x6b04d609, 0x9ac33582, 0x26c0cd80, 0x39b43368, 0x827114dc, 0x609cc139, 0x9827304e, 0xe819cc33, 0x3b827514, 0x4ee19dc1, 0x13c02780, 0xcf009e0, 0x813c8678, 0xa04f409e, 0xe833d027, 0x7d04f629, 0x9f433e82, 0x27e0cfc0, 0x29fc53f8, 0x82830502, 0x60a0c141, 0x202830d0, 0x80a1014, 0x42028405, 0x5080a101, 0x34202840, 0x50a1a10, 0x83430286, 0x7050e0a1, 0x1c143828, 0x87050e0a, 0xa1c14382, 0x6870d0e0, 0xa241440, 0x86890512, 0x40a28144, 0x5028a051, 0x160a2834, 0x45828b05, 0x5160a2c1, 0x145828b0, 0x5160a2c, 0xc145828b, 0xb05160a2, 0x2c145828, 0x8b15160a, 0xa3814686, 0x28e051c0, 0xa381470, 0x28e051c, 0xc0a38147, 0x7028e051, 0x1c0a3814, 0x47028e05, 0x51c0a381, 0x347028e0, 0x51e1a38, 0x290])
set_option maxRecDepth 10000 in
def packedNum_270 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_267, packedNum_268, packedNum_269])
set_option maxRecDepth 10000 in
def packedNum_271 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8370007f, 0x70103f00, 0x204f0184, 0x67028660, 0x386a030, 0xa3304166, 0x30523b04, 0x624b05a4, 0x4306a6b0, 0x7b47073, 0xb4f0834b, 0xb0936708, 0xa46709b6, 0x760ac6b0, 0xbb560b1, 0xc7a0c45a, 0x60d5770c, 0xe3560d97, 0x560eb760, 0xfd770f4, 0xc7710176, 0x61157a10, 0x24761197, 0x331292b1, 0x1393b131, 0xa3f14237, 0xf1536314, 0x647d15b6, 0x4716b431, 0x17b4b173, 0x271834f, 0x70d82f0b, 0x183f1003, 0x6f188671, 0x19923190, 0x9331a12b, 0x31b13b1a, 0xc16b1b96, 0x371ca331, 0x1da3b1d2, 0xa631e23f, 0xb1f2671e, 0x26f1fa6, 0x6720b632, 0x21b6b213, 0x8242236f, 0x61997622, 0x3a762325, 0x77244562, 0x2557b24d, 0x17612876, 0xa25a5a1a, 0x6b7a2627, 0x77274562, 0x2857b27d, 0x97613076, 0x628a461a, 0x9c772927, 0x262a0242, 0x138762a8, 0x2461b176, 0xa2ba472b, 0xc27625a4, 0x7a2ca772])
set_option maxRecDepth 10000 in
def packedNum_272 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2db7a2d2, 0xc772e457, 0x62f5772e, 0x2472fa4, 0x562624a3, 0x3125730a, 0xa5f2d25a, 0xa26b4a31, 0x24572db5, 0x7a32c5f3, 0x33134168, 0xb761c976, 0xd0b83533, 0x40520f03, 0x5e3485c3, 0x14076350, 0x1761707a, 0x9242311d, 0xe24b2723, 0x5335a512, 0x25a59362, 0x27b36a5b, 0x73737632, 0x837a37b7, 0x7738c763, 0x39c7a394, 0xd773a576, 0xb3b57a3a, 0x787a3bd7, 0x561d9761, 0x3cb763c3, 0xd773d476, 0xa148763d, 0xe1761807, 0x7b3e2491, 0x3c34532a, 0x4763eb77, 0x33fd763f, 0xea4b29a4, 0x73402712, 0x2627940a, 0x3464127b, 0xa37b4737, 0xeb4f3d34, 0x7541c733, 0x424773a4, 0x47d42c7b, 0x643c7f43, 0x84564435, 0x3f0d0373, 0x108470f8, 0x7f44877, 0xb24a3345, 0xf24b27a3, 0x7345a712, 0x2d279462, 0xb4546a7b, 0xb3934738, 0xfb4d3db4, 0x75473733, 0x47b773a3, 0xb7d4837b, 0x34937f48, 0x823b2523])
set_option maxRecDepth 10000 in
def packedNum_273 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4549a492, 0x39b554a3, 0x34a4aa46, 0xa4a9764b, 0xc4764bb7, 0x564b1764, 0x4bc564cb, 0x2464c354, 0x64db464d, 0xe4764d17, 0x464ed764, 0x4ec754f3, 0x9764fc7d, 0x64f3764d, 0xe3545047, 0x8c4eb844, 0x5045450b, 0x93651346, 0xc5213651, 0x11295297, 0x71534705, 0x5403453c, 0x23454938, 0xc5593455, 0x685e5605, 0x45573565, 0x57b65573, 0x8145837d, 0x65914658, 0xa14a59b4, 0x465a9725, 0x5bb7e5b3, 0x8145c136, 0x65d0165c, 0xa13a5d93, 0x7e5e1725, 0x5f0145e9, 0x1365f816, 0x65a93a60, 0xe14a6094, 0x7d614755, 0x6227461c, 0x82562a7c, 0x24d82d4a, 0x384c6304, 0x216404e6, 0x5b129599, 0x14964941, 0x9654685a, 0x647265c6, 0x4666c7e6, 0x67939672, 0x24467235, 0xc68a4668, 0x99706924, 0x646a1716, 0x5b9296aa, 0xb5d5a951, 0x96b37d66, 0xc2346b93, 0x386ca356, 0x6d87c6d2, 0x17061161, 0x6e9716e])
set_option maxRecDepth 10000 in
def packedNum_274 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xfa7c6f27, 0x7c704706, 0x7113970d, 0x7d71b64, 0x15e15158, 0x6a5d6197, 0x666b27d6, 0x7216a588, 0x46772b46, 0x65917673, 0x447a73c7, 0x7a74d767, 0x75b46755, 0x47d74c75, 0x67282476, 0x6a5e5997, 0x7675a767, 0x77c7a774, 0xa5473024, 0xc74a8473, 0x74547828, 0x6478a547, 0x79454742, 0x17677c64, 0x679a765a, 0xac567a25, 0x5e7b4567, 0x510767b8, 0xa7a5b176, 0xa7c3527a, 0xcc767b37, 0x547d47a7, 0x7dc547cc, 0x8767d464, 0x65c17651, 0xec767e37, 0x757f47a7, 0x7fb7d7eb, 0xa847e244, 0x68028c7e, 0x96a5c86, 0x76814678, 0x819465d0, 0xa7a82176, 0x65207682, 0x327a5d97, 0x7683b568, 0x84c7a844, 0x7681824, 0xd8437585, 0x646585b7, 0x44820248, 0x8724686a, 0x34687a56, 0x483a4483, 0x828c8428, 0x74810248, 0x8894c862, 0xb5e8914e, 0xa8a45689, 0xb15c8ac5, 0x5d8a3558, 0x8c1548bb, 0xc5487a54])
set_option maxRecDepth 10000 in
def packedNum_275 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x47aa488c, 0xd26c8a26, 0x887b3488, 0x89a448de, 0x86a8e254, 0x46226655, 0xe9766217, 0x768f0768, 0x8fb76631, 0xc769037a, 0x69147a90, 0x257a91d7, 0x67638669, 0x9346692b, 0x92964076, 0x693a767b, 0x4b7a9437, 0x76954769, 0x9657a95d, 0xa7664976, 0x47c34896, 0xf84283a4, 0x719384e8, 0x7aa79972, 0x37e97b72, 0xc98c6998, 0x9d789948, 0x5e900529, 0x4c0359a3, 0x8425003d, 0x19404e90, 0xca397723, 0x7e9ab727, 0x9bc699b3, 0x38c9285c, 0x29cd789c, 0x485e9105, 0x3977a319, 0x9d45e7d2, 0x7e9d872, 0xe9eb7d9e, 0xfc7d9f37, 0x7ea047e9, 0x91850a0e, 0x38c9585c, 0x89948c9c, 0x1042a0d7, 0x74a184ea, 0x8da79651, 0xc7599b75, 0x9cd75a0, 0x606c9206, 0x84659849, 0x9bd8498b, 0x52a0e84, 0x65707aa2, 0x2b766717, 0x76a3476a, 0xa457aa3d, 0xc75a4c65, 0xea2b46a3, 0x3354a537, 0x84a4b74a, 0xa5c8ca3b])
set_option maxRecDepth 10000 in
def packedNum_276 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x27667976, 0x4a2b44a6, 0x3c84a6c7, 0x65a758ca, 0xa3b75a6b, 0xc7ea3345, 0x6a8256a7, 0x8a449745, 0x54a9144a, 0x9fc8c97b, 0x38ca9d84, 0xca9c70aa, 0x9e8ca047, 0x74aab449, 0xa3c84a6c, 0x345ab58c, 0x5a734d99, 0x466a3c6, 0x8498344a, 0xab488a04, 0x380ab852, 0xcacb8cac, 0xda46ad48, 0x44ae024a, 0xaf24caea, 0x274afa54, 0xcb013486, 0xac549eb8, 0x8cb0c849, 0xb0b70b10, 0xc8c9f37c, 0x49ce8cb1, 0x4b74b235, 0x8ca3b84a, 0x9c346b2c, 0xb75a5b4a, 0x49f376a3, 0xf3849b34, 0x46b2b889, 0xb3842b32, 0x231b404e, 0x7da3979, 0x4929b4c7, 0x3ab5136b, 0xb6236b59, 0x85cb6261, 0x4b7236b6, 0x7964b701, 0x70b836db, 0xb8014b8d, 0xc68b9468, 0xeba032b9, 0x9050ba83, 0x68b985cb, 0xbb832bb4, 0xc68bc359, 0x9bd01abc, 0xe042bda5, 0x4ebe942b, 0xb8961bf1, 0x346bf832, 0xab7066c0, 0xb66c016, 0x24c0b44c])
set_option maxRecDepth 10000 in
def packedNum_277 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb7964c08, 0x274c1168, 0x8c157cc1, 0x235cc1c6, 0x7cc2c5cc, 0xc3b7cc30, 0x874c447c, 0x8b9174c1, 0x547cc4c6, 0x74b9874c, 0xc5934c4d, 0x134c2050, 0xcc2850c6, 0x747cc6b7, 0x70c6870c, 0xc1874c70, 0x874ba174, 0x4c4b74ba, 0x5a44bb17, 0x64c7c7cc, 0xc6344c7c, 0x374c837c, 0x4c8b50c8, 0x9940c905, 0x30c9840c, 0xca044ca0])
set_option maxRecDepth 10000 in
def packedNum_278 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_271, packedNum_272, packedNum_273, packedNum_274, packedNum_275, packedNum_276, packedNum_277])

def rawVars : List Nat :=
  [packedNum_0, packedNum_1, packedNum_2, packedNum_3, packedNum_4, packedNum_5, packedNum_6]

def rootStock : List Nat :=
  [packedNum_7, packedNum_8, packedNum_9, packedNum_10, packedNum_11, packedNum_12, packedNum_13]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)

theorem compileBin_aux (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w bank : List Nat)
    (hw : ∀ u ∈ w, Avail bank (canon fullMask u)) :
    ∃ vs, vs.length ≤ binaryCost gs ∧ BuildsBin fullMask bank vs ∧
      ∀ u ∈ gs.foldl (fun acc g => acc ++ [actionWord acc g]) w, Avail (vs ++ bank) (canon fullMask u) := by
  induction gs generalizing w bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, by simpa using hw⟩
  | cons g gs ih =>
    have hg0 := hg g List.mem_cons_self
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    set z := actionWord w g
    have hread (i : Nat) : Avail bank (canon fullMask (w.getD i 0)) := by
      by_cases hi : i < w.length
      · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hstep : Avail bank (canon fullMask z) ∨ (isBinary g = true ∧ GateBin fullMask bank (canon fullMask z)) := by
      obtain ⟨op, args⟩ := g
      obtain ⟨hop, hcap⟩ := hg0
      change op = .and ∨ op = .or ∨ op = .not at hop
      change args.length ≤ 2 at hcap
      rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
      · rcases hop with rfl | rfl | rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_zero]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
      · rcases hop with rfl | rfl | rfl
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          rw [canon_land]; exact hread i
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          exact hread i
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
      · rcases hop with rfl | rfl | rfl
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          have h1 : canon fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask)) =
              canon fullMask (w.getD i 0 &&& w.getD j 0) := by
            rw [← canon_land fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask))]
            rw [← canon_land fullMask (w.getD i 0 &&& w.getD j 0)]
            congr 1; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
            cases (w.getD i 0).testBit k <;> cases (w.getD j 0).testBit k <;> cases fullMask.testBit k <;> rfl
          rw [h1]
          rcases canon_and_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          rcases canon_or_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
    rcases hstep with hav | ⟨hbin, hgate⟩
    · have hw' : ∀ u ∈ w ++ [z], Avail bank (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hav
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) bank hw'
      have hbc : binaryCost gs ≤ binaryCost (g :: gs) := by
        unfold binaryCost; simp only [List.filter]; cases isBinary g <;> simp
      exact ⟨vs, Nat.le_trans hlen hbc, hbd, hall⟩
    · set cz := canon fullMask z
      have hw' : ∀ u ∈ w ++ [z], Avail (cz :: bank) (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact avail_weaken (fun a ha => List.mem_cons_of_mem _ ha) (hw u hu)
        · rw [List.mem_singleton.mp hu]; exact Or.inr List.mem_cons_self
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) (cz :: bank) hw'
      have hbc : binaryCost (g :: gs) = binaryCost gs + 1 := by
        unfold binaryCost; simp [hbin]
      refine ⟨cz :: vs, by simp only [List.length_cons, hbc]; omega, ⟨hgate, hbd⟩, ?_⟩
      intro u hu
      exact avail_weaken (fun a ha => by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto) (hall u hu)


theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {k : Nat} (hk : k < 128) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

set_option maxHeartbeats 0 in
theorem rawVars_ofFn (x : Fin 7 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 7, if x i then 2 ^ (i : Nat) else 0)) := by
  revert x
  decide +kernel

set_option maxHeartbeats 0 in
theorem sum_bits_n (m : Nat) (hm : m < 128) :
    (∑ i : Fin 7, if m.testBit i.val then 2 ^ (i : Nat) else 0) = m := by
  revert m
  decide +kernel

abbrev BoolImp (a b : Bool) : Prop := a = true → b = true

theorem related_get {a b : List Bool} (h : List.Forall₂ BoolImp a b) (i : Nat) :
    BoolImp (a.getD i false) (b.getD i false) := by
  induction h generalizing i with
  | nil => simp [BoolImp]
  | cons hab h ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

theorem related_reads {a b : List Bool} (h : List.Forall₂ BoolImp a b) (is : List Nat) :
    List.Forall₂ BoolImp (is.map fun i => a.getD i false) (is.map fun i => b.getD i false) := by
  induction is with
  | nil => exact .nil
  | cons i is ih => exact .cons (related_get h i) ih

theorem related_all {a b : List Bool} (h : List.Forall₂ BoolImp a b) :
    BoolImp (a.all id) (b.all id) := by
  induction h with
  | nil => intro h; rfl
  | cons hab h ih =>
    intro hz
    simp only [List.all_cons, id_eq, Bool.and_eq_true] at hz ⊢
    exact ⟨hab hz.1, ih hz.2⟩

theorem related_any {a b : List Bool} (h : List.Forall₂ BoolImp a b) :
    BoolImp (a.any id) (b.any id) := by
  induction h with
  | nil => simp [BoolImp]
  | cons hab h ih =>
    intro hz
    simp only [List.any_cons, id_eq, Bool.or_eq_true] at hz ⊢
    exact hz.elim (fun hx => Or.inl (hab hx)) (fun hx => Or.inr (ih hx))

theorem related_append {a b c d : List Bool}
    (h : List.Forall₂ BoolImp a b) (k : List.Forall₂ BoolImp c d) :
    List.Forall₂ BoolImp (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact k
  | cons hab h ih => exact .cons hab ih

def monoStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem related_step {a b : List Bool} {g : Gate}
    (hg : g.op = .and ∨ g.op = .or) (h : List.Forall₂ BoolImp a b) :
    List.Forall₂ BoolImp (monoStep a g) (monoStep b g) := by
  have hr := related_reads h g.inputs
  apply related_append h
  apply List.Forall₂.cons _ List.Forall₂.nil
  rcases hg with hg | hg
  · simpa [hg, GateOp.eval] using related_all hr
  · simpa [hg, GateOp.eval] using related_any hr

theorem related_fold (gs : List Gate) (hg : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    {a b : List Bool} (h : List.Forall₂ BoolImp a b) :
    List.Forall₂ BoolImp (gs.foldl monoStep a) (gs.foldl monoStep b) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    simp only [List.foldl_cons]
    exact ih (fun g hmem => hg g (List.mem_cons_of_mem _ hmem))
      (related_step (hg g List.mem_cons_self) h)


theorem necessary_not (C : Circuit) (hfan : FanInTwo C)
    (hzero : C.eval (List.ofFn (fun i : Fin 7 => (0 : Nat).testBit i.val)) = true)
    (hone : C.eval (List.ofFn (fun i : Fin 7 => (127 : Nat).testBit i.val)) = false) :
    ∃ g ∈ C.gates, g.op = GateOp.not := by
  classical
  by_contra hn
  have hm : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or := by
    intro g hg
    have hop := (hfan g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with ha | ho | hnot
    · exact Or.inl ha
    · exact Or.inr ho
    · exact (hn ⟨g, hg, hnot⟩).elim
  have hi : List.Forall₂ BoolImp (List.ofFn (fun i : Fin 7 => (0 : Nat).testBit i.val))
      (List.ofFn (fun i : Fin 7 => (127 : Nat).testBit i.val)) := by decide +kernel
  have hr := related_get (related_fold C.gates hm hi) C.output
  change BoolImp (C.eval (List.ofFn (fun i : Fin 7 => (0 : Nat).testBit i.val)))
    (C.eval (List.ofFn (fun i : Fin 7 => (127 : Nat).testBit i.val))) at hr
  have ht := hr hzero
  rw [hone] at ht
  cases ht

theorem size_from_lowerBin_not (target k : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) k)
    (hz : target.testBit 0 = true) (ho : target.testBit 127 = false) :
    ∀ s : Nat, HasCircuitSize 7 (fun x : Fin 7 → Bool =>
      Nat.testBit target (∑ i : Fin 7, if x i then 2 ^ (i : Nat) else 0)) s → k + 1 ≤ s := by
  intro s ⟨C, hfan, hsize, hC⟩
  have hx0 : (∑ i : Fin 7, if (0 : Nat).testBit i.val then 2 ^ (i : Nat) else 0) = 0 :=
    sum_bits_n 0 (by omega)
  have hx1 : (∑ i : Fin 7, if (127 : Nat).testBit i.val then 2 ^ (i : Nat) else 0) = 127 :=
    sum_bits_n 127 (by omega)
  have hzero : C.eval (List.ofFn (fun i : Fin 7 => (0 : Nat).testBit i.val)) = target.testBit 0 := by
    have h1 := hC (fun i : Fin 7 => (0 : Nat).testBit i.val)
    dsimp only at h1
    rwa [hx0] at h1
  have hone : C.eval (List.ofFn (fun i : Fin 7 => (127 : Nat).testBit i.val)) = target.testBit 127 := by
    have h1 := hC (fun i : Fin 7 => (127 : Nat).testBit i.val)
    dsimp only at h1
    rwa [hx1] at h1
  obtain ⟨g, hgm, hgop⟩ := necessary_not C hfan (hzero.trans hz) (hone.trans ho)
  have hshort : binaryCost C.gates < C.gates.length :=
    (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, hgm, by simp [isBinary, hgop]⟩
  have hleg : ∀ g ∈ C.gates, legal g := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    exact ⟨hop, hlen⟩
  obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
  set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
  have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 128
    · have hfm := fullMask_bit hk
      simp only [Nat.testBit_and, hfm, Bool.and_true]
      let x : Fin 7 → Bool := fun i => k.testBit i.val
      have hxidx : (∑ i : Fin 7, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_n k hk
      have h1 := hC x
      dsimp only at h1
      rw [hxidx, rawVars_ofFn x, hxidx] at h1
      change (C.gates.foldl stepBool (rawVars.map (evalBit k))).getD C.output false = target.testBit k at h1
      rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
      exact h1
    · have hfm0 : fullMask.testBit k = false := by
        rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
      simp [Nat.testBit_and, hfm0]
  have hout_avail : Avail (vs ++ rootStock) (canon fullMask target) := by
    rw [← canon_land fullMask target, ← hout_eq, canon_land]
    by_cases hi : C.output < finalW.length
    · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
  have hge := hlow vs hvbd hout_avail
  have hcsz : C.size = C.gates.length := rfl
  omega

def memN (z : Nat) (l : List Nat) : Bool :=
  List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l

theorem memN_eq (z : Nat) (l : List Nat) : memN z l = l.contains z := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction l with
  | nil => simp [memN]
  | cons w ws ih =>
    change Bool.rec (memN z ws) true (Nat.beq z w) = true ↔ z ∈ w :: ws
    cases h : Nat.beq z w
    · have hne : z ≠ w := ne_of_beq_false h
      simp [ih, hne]
    · have heq : z = w := Nat.eq_of_beq_eq_true h
      simp [heq]

def allN (p : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun w _ ih => Bool.rec false ih (p w)) l

theorem allN_eq (p : Nat → Bool) (l : List Nat) : allN p l = l.all p := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec false (allN p ws) (p w) = (p w && ws.all p)
    rw [ih]; cases p w <;> rfl

def lenN (l : List Nat) : Nat :=
  List.rec 0 (fun _ _ ih => Nat.add ih 1) l

theorem lenN_eq (l : List Nat) : lenN l = l.length := by
  induction l with
  | nil => rfl
  | cons _ ws ih => change Nat.add (lenN ws) 1 = ws.length + 1; rw [ih]

def appN (l r : List Nat) : List Nat :=
  List.rec r (fun w _ ih => w :: ih) l

theorem appN_eq (l r : List Nat) : appN l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons w ws ih => change w :: appN ws r = w :: (ws ++ r); rw [ih]

def revAccN {α : Type} (l acc : List α) : List α :=
  (List.rec (motive := fun _ => List α → List α) (fun a => a) (fun w _ ih a => ih (w :: a)) l) acc

theorem revAccN_eq {α : Type} (l acc : List α) : revAccN l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    change revAccN ws (w :: acc) = (w :: ws).reverse ++ acc
    rw [ih, List.reverse_cons, List.append_assoc]; rfl

def getDN (l : List Nat) (i : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun w _ ih k => Nat.rec w (fun m _ => ih m) k) l) i

theorem getDN_eq (l : List Nat) (i : Nat) : getDN l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ m => change getDN ws m = (w :: ws).getD (m + 1) 0; rw [ih]; rfl

def eqListN (l1 : List Nat) : List Nat → Bool :=
  List.rec
    (fun l2 => List.rec true (fun _ _ _ => false) l2)
    (fun x _ ih l2 => List.rec false (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) l2) l1

theorem eqListN_eq (l1 l2 : List Nat) : eqListN l1 l2 = (l1 == l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      change Bool.rec false (eqListN xs ys) (Nat.beq x y) = ((x :: xs) == (y :: ys))
      rw [ih]
      by_cases h : x = y
      · subst h; simp [Nat.beq_refl]
      · have h1 : Nat.beq x y = false := beq_false_ne h
        have h2 : (x == y) = false := beq_false_of_ne h
        simp [h1, h2]

def canonF (mask w : Nat) : Nat :=
  let v := Nat.land w mask
  Bool.rec
    (Bool.rec
      (let iv := Nat.xor mask v
       Bool.rec iv v (Nat.blt v iv))
      0 (Nat.beq v mask))
    0 (Nat.beq v 0)

theorem canonF_eq (mask w : Nat) : canonF mask w = canon mask w := by
  unfold canonF canon bsel; dsimp only
  change (Bool.rec (Bool.rec (Bool.rec (mask ^^^ (w &&& mask)) (w &&& mask) ((w &&& mask).blt (mask ^^^ (w &&& mask)))) 0 ((w &&& mask).beq mask)) 0 ((w &&& mask).beq 0) : Nat) = _
  cases Nat.beq (w &&& mask) 0 <;> cases Nat.beq (w &&& mask) mask <;> rfl

def binOpF (mask op a b : Nat) : Nat :=
  Bool.rec
    (Bool.rec
      (Bool.rec (canonF mask (Nat.land (Nat.xor mask a) b))
        (canonF mask (Nat.land a (Nat.xor mask b))) (Nat.beq op 2))
      (canonF mask (Nat.lor a b)) (Nat.beq op 1))
    (canonF mask (Nat.land a b)) (Nat.beq op 0)

theorem binOpF_eq (mask op a b : Nat) : binOpF mask op a b = binOp mask op a b := by
  unfold binOpF binOp bsel
  simp only [canonF_eq]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> rfl

def dagPartF (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
    (fun w _ rest p n =>
      Bool.rec
        (Bool.rec
          (forceW (Nat.land p w) (fun up =>
            forceW (Nat.land n w) (fun down =>
              Bool.rec false
                (forceW (Nat.xor p up) (fun offP =>
                  forceW (Nat.xor n down) (rest offP)))
                (rest up down))))
          true (Nat.beq n 0))
        true (Nat.beq p 0)) ws

theorem dagPartF_eq (ws : List Nat) (p n : Nat) : dagPartF ws p n = dagPart ws p n := by
  induction ws generalizing p n with
  | nil =>
    change Bool.rec (Nat.beq n 0) true (Nat.beq p 0) = (Nat.beq p 0 || Nat.beq n 0)
    cases Nat.beq p 0 <;> rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land p w) (fun up =>
      forceW (Nat.land n w) (fun down =>
        Bool.rec false (forceW (Nat.xor p up) (fun offP => forceW (Nat.xor n down) (dagPartF ws offP)))
          (dagPartF ws up down)))) true (Nat.beq n 0)) true (Nat.beq p 0) =
      ((Nat.beq p 0 || Nat.beq n 0) || forceW (p &&& w) (fun up =>
        forceW (n &&& w) (fun down => dagPart ws up down &&
          forceW (p ^^^ up) (fun offP => forceW (n ^^^ down) (dagPart ws offP)))))
    simp only [forceW_eq]
    cases Nat.beq p 0
    · cases Nat.beq n 0
      · change Bool.rec false (dagPartF ws _ _) (dagPartF ws _ _) = (dagPart ws _ _ && dagPart ws _ _)
        rw [ih, ih]; cases dagPart ws (p &&& w) (n &&& w) <;> rfl
      · rfl
    · rfl

def flatCountF (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt =>
    let v := Nat.land w cut
    Bool.rec (Bool.rec cnt (Nat.add cnt 1) (Nat.beq v cut)) (Nat.add cnt 1) (Nat.beq v 0)) ws

theorem flatCountF_eq (cut : Nat) (ws : List Nat) : flatCountF cut ws = flatCount cut ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (flatCountF cut ws) (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) cut))
      (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) 0) =
      bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws)
    rw [ih]
    rcases canon_cases cut w with ⟨h0, h1 | h2⟩ | ⟨hne, _⟩
    · have hb : Nat.beq (Nat.land w cut) 0 = true := Nat.beq_eq.mpr h1
      rw [h0, hb, Nat.beq_refl]; rfl
    · have hb : Nat.beq (Nat.land w cut) cut = true := Nat.beq_eq.mpr h2
      rw [h0, hb, Nat.beq_refl]; cases Nat.beq (Nat.land w cut) 0 <;> rfl
    · have h1 : Nat.beq (Nat.land w cut) 0 = false := beq_false_ne (fun e => by
        change w &&& cut = 0 at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      have h2 : Nat.beq (Nat.land w cut) cut = false := beq_false_ne (fun e => by
        change w &&& cut = cut at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      rw [h1, h2, beq_false_ne hne]; rfl

def availBF (bank : List Nat) (w : Nat) : Bool :=
  Bool.rec (memN w bank) true (Nat.beq w 0)

theorem availBF_eq (bank : List Nat) (w : Nat) : availBF bank w = availB bank w := by
  unfold availBF availB; rw [memN_eq]; cases Nat.beq w 0 <;> rfl

def recipeGateBinF (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false
      (Bool.rec
        (Bool.rec
          (Bool.rec (Nat.beq vc (binOpF cut 3 ac bc)) true (Nat.beq vc (binOpF cut 2 ac bc)))
          true (Nat.beq vc (binOpF cut 1 ac bc)))
        true (Nat.beq vc (binOpF cut 0 ac bc)))
      (availBF bank bc))
    (availBF bank ac)

theorem recipeGateBinF_eq (cut : Nat) (bank : List Nat) (vc ac bc : Nat) :
    recipeGateBinF cut bank vc ac bc = recipeGateBin cut bank vc ac bc := by
  unfold recipeGateBinF recipeGateBin
  simp only [availBF_eq, binOpF_eq]
  cases availB bank ac <;> cases availB bank bc <;>
    cases Nat.beq vc (binOp cut 0 ac bc) <;> cases Nat.beq vc (binOp cut 1 ac bc) <;>
    cases Nat.beq vc (binOp cut 2 ac bc) <;> cases Nat.beq vc (binOp cut 3 ac bc) <;> rfl

def addUniqF (w : Nat) (l : List Nat) : List Nat :=
  Bool.rec (w :: l) l (memN w l)

theorem addUniqF_eq (w : Nat) (l : List Nat) : addUniqF w l = addUniq w l := by
  unfold addUniqF addUniq; rw [memN_eq]; cases l.contains w <;> rfl

def recipeStartF (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canonF cut w
    Bool.rec (addUniqF v acc) acc (availBF stock v)) ws

theorem recipeStartF_eq (cut : Nat) (stock ws : List Nat) : recipeStartF cut stock ws = recipeStart cut stock ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (addUniqF (canonF cut w) (recipeStartF cut stock ws)) (recipeStartF cut stock ws) (availBF stock (canonF cut w)) =
      (if availB stock (canon cut w) then recipeStart cut stock ws else addUniq (canon cut w) (recipeStart cut stock ws))
    rw [ih, canonF_eq, availBF_eq, addUniqF_eq]; cases availB stock (canon cut w) <;> rfl

def recipeCloseF (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canonF cut w
      Bool.rec (next acc)
        (let va := canonF cut a
         let vb := canonF cut b
         let acc1 := Bool.rec (addUniqF va acc) acc (availBF stock va)
         let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
         next acc2)
        (memN v acc)) hist needed

theorem recipeCloseF_eq (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) :
    recipeCloseF cut stock hist needed = recipeClose cut stock hist needed := by
  induction hist generalizing needed with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : recipeCloseF cut stock ((w, a, b) :: hist) needed =
        Bool.rec (recipeCloseF cut stock hist needed)
          (let va := canonF cut a; let vb := canonF cut b
           let acc1 := Bool.rec (addUniqF va needed) needed (availBF stock va)
           let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
           recipeCloseF cut stock hist acc2)
          (memN (canonF cut w) needed) := rfl
    have hR : recipeClose cut stock ((w, a, b) :: hist) needed =
        (if needed.contains (canon cut w) then
          let va := canon cut a; let vb := canon cut b
          let acc1 := if availB stock va then needed else addUniq va needed
          let acc2 := if availB stock vb then acc1 else addUniq vb acc1
          recipeClose cut stock hist acc2
        else recipeClose cut stock hist needed) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, addUniqF_eq]
    cases needed.contains (canon cut w)
    · exact ih needed
    · dsimp only; rw [ih]
      cases availB stock (canon cut a) <;> cases availB stock (canon cut b) <;> rfl

def replayRecF (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canonF cut w
      Bool.rec (next bank)
        (Bool.rec
          (Bool.rec (next bank) (v :: next (v :: bank))
            (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
          (next bank) (availBF bank v))
        (memN v needed)) hist bank

theorem replayRecF_eq (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    replayRecF cut needed hist bank = replayRec cut needed hist bank := by
  induction hist generalizing bank with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : replayRecF cut needed ((w, a, b) :: hist) bank =
        let v := canonF cut w
        Bool.rec (replayRecF cut needed hist bank)
          (Bool.rec
            (Bool.rec (replayRecF cut needed hist bank) (v :: replayRecF cut needed hist (v :: bank))
              (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
            (replayRecF cut needed hist bank) (availBF bank v))
          (memN v needed) := rfl
    have hR : replayRec cut needed ((w, a, b) :: hist) bank =
        (let v := canon cut w
         if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
           v :: replayRec cut needed hist (v :: bank)
         else replayRec cut needed hist bank) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, recipeGateBinF_eq]
    rw [ih bank, ih (canon cut w :: bank)]
    cases needed.contains (canon cut w) <;> cases availB bank (canon cut w) <;>
      cases recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) <;> rfl

def boundClosesF (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, _) := bound
  let (fuel, ws, hist) := state
  forceW (Nat.sub fuel (flatCountF cut ws)) (fun rem =>
    Bool.rec false
      (forceWs (recipeStartF cut stock ws) (fun start =>
        Bool.rec false
          (forceWs (recipeCloseF cut stock hist start) (fun needed =>
            Bool.rec false
              (forceWs (replayRecF cut needed (revAccN hist []) stock) (fun replay =>
                Bool.rec false
                  (allN (fun w => availBF (appN replay stock) (canonF cut w)) ws)
                  (Nat.blt (Nat.add (lenN replay) rem) lower)))
              (Nat.blt (Nat.add (lenN needed) rem) lower)))
          (Nat.blt (Nat.add (lenN start) rem) lower)))
      (Nat.blt rem lower))

theorem boundClosesF_eq {target : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hg : canon bound.1 target = bound.2.2.2) (hnz : bound.2.2.2 ≠ 0) :
    boundClosesF state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hg hnz
  unfold boundClosesF boundCloses
  simp only [forceW_eq, forceWs_eq, flatCountF_eq, recipeStartF_eq, recipeCloseF_eq,
    replayRecF_eq, revAccN_eq, List.append_nil, lenN_eq, allN_eq, appN_eq, availBF_eq, canonF_eq,
    hg, Nat.beq_refl, beq_false_ne hnz, Bool.not_false, Bool.and_true, Bool.true_and]
  cases Nat.blt (fuel - flatCount cut ws) lower
  · rfl
  · cases Nat.blt ((recipeStart cut stock ws).length + (fuel - flatCount cut ws)) lower
    · rfl
    · cases Nat.blt ((recipeClose cut stock hist (recipeStart cut stock ws)).length + (fuel - flatCount cut ws)) lower
      · rfl
      · cases Nat.blt ((replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock).length + (fuel - flatCount cut ws)) lower <;> rfl

def knownClosesF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => Bool.rec rest true (boundClosesF state b)) bounds

theorem knownClosesF_eq {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    knownClosesF bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change Bool.rec (knownClosesF bs state) true (boundClosesF state b) =
      (boundCloses target state b || knownCloses target bs state)
    have h0 := hgoals b List.mem_cons_self
    rw [boundClosesF_eq h0.1 h0.2, ih (fun x hx => hgoals x (List.mem_cons_of_mem _ hx))]
    cases boundCloses target state b <;> rfl

def insertSortedF (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) l

theorem insertSortedF_eq (x : Nat) (l : List Nat) : insertSortedF x l = insertSorted x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    change Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) =
      bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)
    rw [ih]; cases Nat.ble x y <;> rfl

def dropValF (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  Bool.rec l (List.rec [] (fun y _ ih => Bool.rec (y :: ih) ih (Nat.beq y x)) l) drop

theorem dropValF_eq (drop : Bool) (x : Nat) (l : List Nat) : dropValF drop x l = dropVal drop x l := by
  cases drop
  · rfl
  · induction l with
    | nil => rfl
    | cons y ys ih =>
      change Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) =
        bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)
      rw [ih]; cases Nat.beq y x <;> rfl

def subsetWordsF (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (Nat.shiftRight b 1)
      Bool.rec rest (insertSortedF w rest) (Nat.beq (Nat.land b 1) 1)) stock) bits

theorem subsetWordsF_eq (stock : List Nat) (bits : Nat) : subsetWordsF stock bits = subsetWords stock bits := by
  induction stock generalizing bits with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) =
      bsel (Nat.beq (bits &&& 1) 1) (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))
    rw [ih, insertSortedF_eq]; cases Nat.beq (bits &&& 1) 1 <;> rfl

def childStateF (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := Nat.land token 3
  let op := Nat.land (Nat.shiftRight token 2) 3
  let b := Nat.land (Nat.shiftRight token 4) 15
  let a := Nat.shiftRight token 8
  Bool.rec
    (Bool.rec none
      (Bool.rec none
        (let x := getDN ws a
         let y := getDN ws b
         let z := binOpF mask op x y
         Bool.rec
           (Bool.rec
             (let keepA := Nat.beq (Nat.land keep 1) 1
              let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
              let rest := dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws)
              some (Nat.sub fuel 1, insertSortedF z rest, (z, x, y) :: hist))
             none (memN z ws))
           none (Nat.beq z 0))
        (Nat.blt b (lenN ws)))
      (Nat.blt a b))
    none (Nat.beq fuel 0)

theorem childStateF_eq (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    childStateF mask token state = childState mask token state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold childStateF childState
  simp only [lenN_eq, getDN_eq, binOpF_eq, memN_eq, dropValF_eq, insertSortedF_eq]
  cases Nat.beq fuel 0
  · cases Nat.blt (token >>> 8) ((token >>> 4) &&& 15)
    · rfl
    · cases Nat.blt ((token >>> 4) &&& 15) ws.length
      · rfl
      · cases Nat.beq (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0)) 0
        · cases ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0))
          · cases Nat.beq ((token &&& 3) &&& 1) 1 <;> cases Nat.beq (((token &&& 3) >>> 1) &&& 1) 1 <;> rfl
          · rfl
        · rfl
  · rfl

def dagTraceF (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with
         | none => none
         | some st => childStateF mask token st)
        (Bool.rec none (some (fuel, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 1)) i

theorem dagTraceF_eq (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    dagTraceF mask stock fuel forest i = dagTrace mask stock fuel forest i := by
  unfold dagTraceF dagTrace
  suffices ∀ steps j,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec
            (match prev (Nat.sub parent 1) with
             | none => none
             | some st => childStateF mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, []))
              (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j =
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j from
    this (fuel + 1) i
  intro steps
  induction steps with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    dsimp only
    have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
      rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    cases Nat.beq (forest j).1 0
    · dsimp only
      rw [ih]
      cases (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          if Nat.beq (forest k).1 0 then
            if Nat.blt (forest k).2 (2 ^ stock.length) then some (rootState stock fuel (forest k).2) else none
          else (prev ((forest k).1 - 1)).bind (childState mask (forest k).2)) n) ((forest j).1 - 1)
      · rfl
      · exact childStateF_eq mask (forest j).2 _
    · dsimp only
      rw [hpow, subsetWordsF_eq]
      cases Nat.blt (forest j).2 (2 ^ stock.length) <;> rfl

def dagLocalF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Bool.rec
    (Bool.rec true
      (knownClosesF bounds state)
      (dagPartF ws goal (Nat.xor mask goal)))
    true (Nat.blt (Nat.add fuel 1) (lenN ws))

theorem dagLocalF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagLocalF mask goal bounds state = dagLocal mask goal bounds state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagLocalF dagLocal; dsimp only
  rw [lenN_eq, dagPartF_eq, knownClosesF_eq hgoals]
  cases Nat.blt (fuel + 1) ws.length <;> cases dagPart ws goal (mask ^^^ goal) <;> rfl

def dagRefF (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Bool.rec false
      (match states dest with
       | none => false
       | some saved => Bool.rec false (eqListN saved.2.1 state.2.1) (Nat.beq saved.1 state.1))
      (Nat.blt dest count)

theorem dagRefF_eq (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagRefF count states links parent token state = dagRef count states links parent token state := by
  unfold dagRefF dagRef
  cases links parent token with
  | none => rfl
  | some dest =>
    dsimp only
    cases Nat.blt dest count
    · rfl
    · dsimp only
      cases states dest with
      | none => rfl
      | some saved =>
        dsimp only
        rw [eqListN_eq]; cases Nat.beq saved.1 state.1 <;> rfl

def treeBlockF (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      Bool.rec true
        (let m := Nat.shiftRight (Nat.add a b) 1
         Bool.rec (Bool.rec false (next m b) (next a m)) (f a) (Nat.beq a m))
        (Nat.blt a b)) (Nat.add (Nat.sub hi lo) 1)) lo hi

theorem treeBlockF_eq (lo hi : Nat) (f : Nat → Bool) : treeBlockF lo hi f = treeBlock lo hi f := by
  unfold treeBlockF treeBlock
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          Bool.rec true
            (let m := Nat.shiftRight (Nat.add x y) 1
             Bool.rec (Bool.rec false (next m y) (next x m)) (f x) (Nat.beq x m))
            (Nat.blt x y)) steps) a b =
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b from
    this (hi - lo + 1) lo hi
  intro steps
  induction steps with
  | zero => intro a b; rfl
  | succ s ih =>
    intro a b
    dsimp only
    have hdiv : Nat.shiftRight (Nat.add a b) 1 = (a + b) / 2 := by
      change (a + b) >>> 1 = (a + b) / 2; rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv]
    cases Nat.blt a b
    · rfl
    · cases Nat.beq a ((a + b) / 2)
      · rw [ih, ih]
        change Bool.rec false _ _ = (_ && _)
        cases (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) _ s) a ((a + b) / 2) <;> rfl
      · rfl

def dagCheckChildrenF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := lenN ws
  Bool.rec
    (Bool.rec
      (Bool.rec false
        (treeBlockF 0 n (fun a =>
          let x := getDN ws a
          treeBlockF (Nat.add a 1) n (fun b =>
            let y := getDN ws b
            treeBlockF 0 4 (fun op =>
              forceW (binOpF mask op x y) (fun z =>
                Bool.rec
                  (Bool.rec
                    (treeBlockF 0 4 (fun keep =>
                      let keepA := Nat.beq (Nat.land keep 1) 1
                      let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
                      let newLen := Nat.add (Nat.add (Nat.sub n 1) (Bool.rec 0 1 keepA)) (Bool.rec 0 1 keepB)
                      Bool.rec
                        (forceWs (insertSortedF z (dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws))) (fun ws' =>
                          let ch := (Nat.sub fuel 1, ws', (z, x, y) :: hist)
                          let tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep
                          Bool.rec (dagLocalF mask goal bounds ch) true (ref tok ch)))
                        true (Nat.blt fuel newLen)))
                    true (memN z ws))
                  true (Nat.beq z 0))))))
        (Nat.blt n 17))
      true (Nat.beq fuel 0))
    false (memN goal ws)

theorem makeTokenF_eq (a b op keep : Nat) :
    Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep =
    makeToken a b op keep := by
  unfold makeToken
  change ((((a <<< 4) + b) <<< 2) + op) <<< 2 + keep = _
  simp only [Nat.shiftLeft_eq]

theorem dagCheckChildrenF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    dagCheckChildrenF mask goal bounds ref state = dagCheckChildren mask goal bounds ref state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold dagCheckChildrenF dagCheckChildren; dsimp only
  simp only [lenN_eq, memN_eq, treeBlockF_eq]
  cases ws.contains goal
  · cases Nat.beq fuel 0
    · cases Nat.blt ws.length 17
      · rfl
      · dsimp only
        simp only [Bool.not_false, Bool.true_and, Bool.false_or]
        congr 1; funext a
        simp only [getDN_eq]
        congr 1; funext b
        congr 1; funext op
        simp only [binOpF_eq, forceW_eq]
        cases Nat.beq (binOp mask op (ws.getD a 0) (ws.getD b 0)) 0
        · cases ws.contains (binOp mask op (ws.getD a 0) (ws.getD b 0))
          · dsimp only; simp only [Bool.false_or]
            congr 1; funext keep
            simp only [insertSortedF_eq, dropValF_eq, forceWs_eq, makeTokenF_eq, dagLocalF_eq hgoals]
            cases Nat.beq (keep &&& 1) 1 <;> cases Nat.beq ((keep >>> 1) &&& 1) 1
            all_goals dsimp only
            all_goals simp only [Bool.false_eq_true, ite_true, ite_false, Bool.not_true, Bool.not_false]
            all_goals cases Nat.blt fuel _
            all_goals try rfl
            all_goals cases ref (makeToken a b op keep) _ <;> cases dagLocal mask goal bounds _ <;> rfl
          · rfl
        · rfl
    · rfl
  · rfl

def dagCheckNodeF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildrenF mask goal bounds (dagRefF count states links (Nat.add i 1)) st

theorem dagCheckNodeF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) :
    dagCheckNodeF mask goal bounds count states links i = dagCheckNode mask goal bounds count states links i := by
  unfold dagCheckNodeF dagCheckNode
  cases states i with
  | none => rfl
  | some st =>
    have href : dagRefF count states links (Nat.add i 1) = dagRef count states links (i + 1) := by
      funext tok s; exact dagRefF_eq count states links (i + 1) tok s
    rw [href]; exact dagCheckChildrenF_eq hgoals _ st

def dagCheckRootsF (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlockF 0 (Nat.shiftLeft 1 (lenN stock)) (fun token =>
    forceWs (subsetWordsF stock token) (fun ws =>
      let st := (fuel, ws, [])
      Bool.rec (dagLocalF mask goal bounds st) true (ref token st)))

theorem dagCheckRootsF_eq {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) :
    dagCheckRootsF mask goal bounds ref stock fuel = dagCheckRoots mask goal bounds ref stock fuel := by
  unfold dagCheckRootsF dagCheckRoots
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow, treeBlockF_eq]
  congr 1; funext tok
  simp only [subsetWordsF_eq, forceWs_eq, dagLocalF_eq hgoals]
  cases ref tok (fuel, subsetWords stock tok, []) <;> cases dagLocal mask goal bounds (fuel, subsetWords stock tok, []) <;> rfl

def unpackF (data width idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul idx width)) (Nat.sub (Nat.shiftLeft 1 width) 1)

def unpackForestF (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := Nat.add pBits tBits
  let code := unpackF data w i
  (Nat.shiftRight code tBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))

def unpackLinksF (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpackF index idxW parent
    let sz := Nat.land entry (Nat.sub (Nat.shiftLeft 1 sizeBits) 1)
    let off := Nat.shiftRight entry sizeBits
    let w := Nat.add tokBits destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        Bool.rec none
          (let mid := Nat.shiftRight (Nat.add lo hi) 1
           let code := unpackF data w mid
           let key := Nat.land code (Nat.sub (Nat.shiftLeft 1 tokBits) 1)
           Bool.rec
             (Bool.rec (next (Nat.add mid 1) hi) (next lo mid) (Nat.blt tok key))
             (some (Nat.shiftRight code tokBits)) (Nat.beq tok key))
          (Nat.blt lo hi)) steps) off (Nat.add off sz)

theorem lowerDagF {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsF mask goal bounds
      (dagRefF count (dagTraceF mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeF mask goal bounds count
      (dagTraceF mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr] at hroots hnodes
  have hr : dagCheckRoots mask goal bounds (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true := by
    have href : dagRefF count (dagTrace mask stock fuel forest) links 0 = dagRef count (dagTrace mask stock fuel forest) links 0 := by
      funext t s; exact dagRefF_eq count _ links 0 t s
    rw [href, dagCheckRootsF_eq hgoals] at hroots; exact hroots
  have hn : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count (dagTrace mask stock fuel forest) links i = true := by
    intro i h1 h2
    have h := hnodes i h1 h2
    rwa [dagCheckNodeF_eq hgoals] at h
  exact lowerDag hgm hgnz hcs snd hknown hsub hr hn

theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  rw [treeBlockF_eq] at h; exact treeBlock_at h

def targetTable : Nat := packedNum_14

def m_1050 : Nat := packedNum_15
def s_1050 : List Nat := [packedNum_16, packedNum_17, packedNum_18, packedNum_19]
def g_1050 : Nat := packedNum_20
def bds_1050 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1050 : KnownBin bds_1050 := by intro b hb; simp [bds_1050] at hb
theorem sub_1050 : ∀ b ∈ bds_1050, m_1050 &&& b.1 = b.1 := by intro b hb; simp [bds_1050] at hb
theorem gl_1050 : ∀ b ∈ bds_1050, canon b.1 g_1050 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1050] at hb
set_option maxRecDepth 10000 in
def f_1050 : Nat → Nat × Nat := unpackForestF packedNum_21 5 10
set_option maxRecDepth 10000 in
def l_1050 : Nat → Nat → Option Nat := unpackLinksF packedNum_22 packedNum_23 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_1050 : dagCheckRootsF m_1050 g_1050 bds_1050 (dagRefF 64 (dagTraceF m_1050 s_1050 5 f_1050) l_1050 0) s_1050 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1050_0 : treeBlockF 0 16 (dagCheckNodeF m_1050 g_1050 bds_1050 64 (dagTraceF m_1050 s_1050 5 f_1050) l_1050) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1050_1 : treeBlockF 16 32 (dagCheckNodeF m_1050 g_1050 bds_1050 64 (dagTraceF m_1050 s_1050 5 f_1050) l_1050) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1050_2 : treeBlockF 32 48 (dagCheckNodeF m_1050 g_1050 bds_1050 64 (dagTraceF m_1050 s_1050 5 f_1050) l_1050) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1050_3 : treeBlockF 48 64 (dagCheckNodeF m_1050 g_1050 bds_1050 64 (dagTraceF m_1050 s_1050 5 f_1050) l_1050) = true := by decide +kernel
theorem nj_1050_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1050 g_1050 bds_1050 64 (dagTraceF m_1050 s_1050 5 f_1050) l_1050) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1050_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1050_1 h1 h2)
theorem nj_1050_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_1050 g_1050 bds_1050 64 (dagTraceF m_1050 s_1050 5 f_1050) l_1050) k = true := block_join nj_1050_1 (fun _ h1 h2 => treeBlockF_at nb_1050_2 h1 h2)
theorem nj_1050_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_1050 g_1050 bds_1050 64 (dagTraceF m_1050 s_1050 5 f_1050) l_1050) k = true := block_join nj_1050_2 (fun _ h1 h2 => treeBlockF_at nb_1050_3 h1 h2)
theorem nc_1050 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_1050 g_1050 bds_1050 64 (dagTraceF m_1050 s_1050 5 f_1050) l_1050) k = true := nj_1050_3
theorem lb_1050 : LowerBin m_1050 s_1050 g_1050 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1050 sub_1050 gl_1050 rc_1050 nc_1050
def m_1143 : Nat := packedNum_24
def s_1143 : List Nat := [packedNum_25, packedNum_26, packedNum_27, packedNum_28, packedNum_29]
def g_1143 : Nat := packedNum_30
def bds_1143 : List (Nat × List Nat × Nat × Nat) := [(m_1050, s_1050, 6, g_1050)]
theorem kn_1143 : KnownBin bds_1143 := by
  intro b hb; simp only [bds_1143, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1050
theorem sub_1143 : ∀ b ∈ bds_1143, m_1143 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1143, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1143 : ∀ b ∈ bds_1143, canon b.1 g_1143 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1143, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1143 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1143 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1143 : dagCheckRootsF m_1143 g_1143 bds_1143 (dagRefF 0 (dagTraceF m_1143 s_1143 6 f_1143) l_1143 0) s_1143 6 = true := by decide +kernel
theorem nc_1143 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1143 g_1143 bds_1143 0 (dagTraceF m_1143 s_1143 6 f_1143) l_1143) k = true := by omega
theorem lb_1143 : LowerBin m_1143 s_1143 g_1143 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1143 sub_1143 gl_1143 rc_1143 nc_1143
def m_1123 : Nat := packedNum_31
def s_1123 : List Nat := [packedNum_32, packedNum_33, packedNum_34, packedNum_35, packedNum_36]
def g_1123 : Nat := packedNum_37
def bds_1123 : List (Nat × List Nat × Nat × Nat) := [(m_1050, s_1050, 6, g_1050)]
theorem kn_1123 : KnownBin bds_1123 := by
  intro b hb; simp only [bds_1123, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1050
theorem sub_1123 : ∀ b ∈ bds_1123, m_1123 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1123, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1123 : ∀ b ∈ bds_1123, canon b.1 g_1123 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1123, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1123 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1123 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1123 : dagCheckRootsF m_1123 g_1123 bds_1123 (dagRefF 0 (dagTraceF m_1123 s_1123 6 f_1123) l_1123 0) s_1123 6 = true := by decide +kernel
theorem nc_1123 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1123 g_1123 bds_1123 0 (dagTraceF m_1123 s_1123 6 f_1123) l_1123) k = true := by omega
theorem lb_1123 : LowerBin m_1123 s_1123 g_1123 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1123 sub_1123 gl_1123 rc_1123 nc_1123
def m_1082 : Nat := packedNum_38
def s_1082 : List Nat := [packedNum_39, packedNum_40, packedNum_41, packedNum_42, packedNum_43]
def g_1082 : Nat := packedNum_44
def bds_1082 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1082 : KnownBin bds_1082 := by intro b hb; simp [bds_1082] at hb
theorem sub_1082 : ∀ b ∈ bds_1082, m_1082 &&& b.1 = b.1 := by intro b hb; simp [bds_1082] at hb
theorem gl_1082 : ∀ b ∈ bds_1082, canon b.1 g_1082 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1082] at hb
set_option maxRecDepth 10000 in
def f_1082 : Nat → Nat × Nat := unpackForestF packedNum_45 6 11
set_option maxRecDepth 10000 in
def l_1082 : Nat → Nat → Option Nat := unpackLinksF packedNum_46 packedNum_47 13 6 11 7 7
set_option maxHeartbeats 0 in
theorem rc_1082 : dagCheckRootsF m_1082 g_1082 bds_1082 (dagRefF 105 (dagTraceF m_1082 s_1082 6 f_1082) l_1082 0) s_1082 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1082_0 : treeBlockF 0 16 (dagCheckNodeF m_1082 g_1082 bds_1082 105 (dagTraceF m_1082 s_1082 6 f_1082) l_1082) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1082_1 : treeBlockF 16 32 (dagCheckNodeF m_1082 g_1082 bds_1082 105 (dagTraceF m_1082 s_1082 6 f_1082) l_1082) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1082_2 : treeBlockF 32 48 (dagCheckNodeF m_1082 g_1082 bds_1082 105 (dagTraceF m_1082 s_1082 6 f_1082) l_1082) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1082_3 : treeBlockF 48 64 (dagCheckNodeF m_1082 g_1082 bds_1082 105 (dagTraceF m_1082 s_1082 6 f_1082) l_1082) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1082_4 : treeBlockF 64 80 (dagCheckNodeF m_1082 g_1082 bds_1082 105 (dagTraceF m_1082 s_1082 6 f_1082) l_1082) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1082_5 : treeBlockF 80 96 (dagCheckNodeF m_1082 g_1082 bds_1082 105 (dagTraceF m_1082 s_1082 6 f_1082) l_1082) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1082_6 : treeBlockF 96 105 (dagCheckNodeF m_1082 g_1082 bds_1082 105 (dagTraceF m_1082 s_1082 6 f_1082) l_1082) = true := by decide +kernel
theorem nj_1082_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1082 g_1082 bds_1082 105 (dagTraceF m_1082 s_1082 6 f_1082) l_1082) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1082_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1082_1 h1 h2)
theorem nj_1082_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_1082 g_1082 bds_1082 105 (dagTraceF m_1082 s_1082 6 f_1082) l_1082) k = true := block_join nj_1082_1 (fun _ h1 h2 => treeBlockF_at nb_1082_2 h1 h2)
theorem nj_1082_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_1082 g_1082 bds_1082 105 (dagTraceF m_1082 s_1082 6 f_1082) l_1082) k = true := block_join nj_1082_2 (fun _ h1 h2 => treeBlockF_at nb_1082_3 h1 h2)
theorem nj_1082_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_1082 g_1082 bds_1082 105 (dagTraceF m_1082 s_1082 6 f_1082) l_1082) k = true := block_join nj_1082_3 (fun _ h1 h2 => treeBlockF_at nb_1082_4 h1 h2)
theorem nj_1082_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_1082 g_1082 bds_1082 105 (dagTraceF m_1082 s_1082 6 f_1082) l_1082) k = true := block_join nj_1082_4 (fun _ h1 h2 => treeBlockF_at nb_1082_5 h1 h2)
theorem nj_1082_6 : ∀ k, 0 ≤ k → k < 105 → (dagCheckNodeF m_1082 g_1082 bds_1082 105 (dagTraceF m_1082 s_1082 6 f_1082) l_1082) k = true := block_join nj_1082_5 (fun _ h1 h2 => treeBlockF_at nb_1082_6 h1 h2)
theorem nc_1082 : ∀ k, 0 ≤ k → k < 105 → (dagCheckNodeF m_1082 g_1082 bds_1082 105 (dagTraceF m_1082 s_1082 6 f_1082) l_1082) k = true := nj_1082_6
theorem lb_1082 : LowerBin m_1082 s_1082 g_1082 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1082 sub_1082 gl_1082 rc_1082 nc_1082
def m_947 : Nat := packedNum_48
def s_947 : List Nat := [packedNum_49, packedNum_50, packedNum_51, packedNum_52]
def g_947 : Nat := packedNum_53
def bds_947 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_947 : KnownBin bds_947 := by intro b hb; simp [bds_947] at hb
theorem sub_947 : ∀ b ∈ bds_947, m_947 &&& b.1 = b.1 := by intro b hb; simp [bds_947] at hb
theorem gl_947 : ∀ b ∈ bds_947, canon b.1 g_947 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_947] at hb
set_option maxRecDepth 10000 in
def f_947 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_947 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_947 : dagCheckRootsF m_947 g_947 bds_947 (dagRefF 1 (dagTraceF m_947 s_947 3 f_947) l_947 0) s_947 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_947_0 : treeBlockF 0 1 (dagCheckNodeF m_947 g_947 bds_947 1 (dagTraceF m_947 s_947 3 f_947) l_947) = true := by decide +kernel
theorem nc_947 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_947 g_947 bds_947 1 (dagTraceF m_947 s_947 3 f_947) l_947) k = true := (fun _ h1 h2 => treeBlockF_at nb_947_0 h1 h2)
theorem lb_947 : LowerBin m_947 s_947 g_947 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_947 sub_947 gl_947 rc_947 nc_947
def m_1107 : Nat := packedNum_54
def s_1107 : List Nat := [packedNum_55, packedNum_56, packedNum_57, packedNum_58, packedNum_59]
def g_1107 : Nat := packedNum_60
def bds_1107 : List (Nat × List Nat × Nat × Nat) := [(m_947, s_947, 4, g_947)]
theorem kn_1107 : KnownBin bds_1107 := by
  intro b hb; simp only [bds_1107, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_947
theorem sub_1107 : ∀ b ∈ bds_1107, m_1107 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1107, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1107 : ∀ b ∈ bds_1107, canon b.1 g_1107 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1107, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1107 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1107 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1107 : dagCheckRootsF m_1107 g_1107 bds_1107 (dagRefF 0 (dagTraceF m_1107 s_1107 4 f_1107) l_1107 0) s_1107 4 = true := by decide +kernel
theorem nc_1107 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1107 g_1107 bds_1107 0 (dagTraceF m_1107 s_1107 4 f_1107) l_1107) k = true := by omega
theorem lb_1107 : LowerBin m_1107 s_1107 g_1107 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1107 sub_1107 gl_1107 rc_1107 nc_1107
def m_995 : Nat := packedNum_61
def s_995 : List Nat := [packedNum_62, packedNum_63, packedNum_64, packedNum_65]
def g_995 : Nat := packedNum_66
def bds_995 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_995 : KnownBin bds_995 := by intro b hb; simp [bds_995] at hb
theorem sub_995 : ∀ b ∈ bds_995, m_995 &&& b.1 = b.1 := by intro b hb; simp [bds_995] at hb
theorem gl_995 : ∀ b ∈ bds_995, canon b.1 g_995 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_995] at hb
set_option maxRecDepth 10000 in
def f_995 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_995 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_995 : dagCheckRootsF m_995 g_995 bds_995 (dagRefF 1 (dagTraceF m_995 s_995 3 f_995) l_995 0) s_995 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_995_0 : treeBlockF 0 1 (dagCheckNodeF m_995 g_995 bds_995 1 (dagTraceF m_995 s_995 3 f_995) l_995) = true := by decide +kernel
theorem nc_995 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_995 g_995 bds_995 1 (dagTraceF m_995 s_995 3 f_995) l_995) k = true := (fun _ h1 h2 => treeBlockF_at nb_995_0 h1 h2)
theorem lb_995 : LowerBin m_995 s_995 g_995 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_995 sub_995 gl_995 rc_995 nc_995
def m_1095 : Nat := packedNum_67
def s_1095 : List Nat := [packedNum_68, packedNum_69, packedNum_70, packedNum_71, packedNum_72]
def g_1095 : Nat := packedNum_73
def bds_1095 : List (Nat × List Nat × Nat × Nat) := [(m_995, s_995, 4, g_995)]
theorem kn_1095 : KnownBin bds_1095 := by
  intro b hb; simp only [bds_1095, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_995
theorem sub_1095 : ∀ b ∈ bds_1095, m_1095 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1095, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1095 : ∀ b ∈ bds_1095, canon b.1 g_1095 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1095, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1095 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1095 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1095 : dagCheckRootsF m_1095 g_1095 bds_1095 (dagRefF 0 (dagTraceF m_1095 s_1095 4 f_1095) l_1095 0) s_1095 4 = true := by decide +kernel
theorem nc_1095 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1095 g_1095 bds_1095 0 (dagTraceF m_1095 s_1095 4 f_1095) l_1095) k = true := by omega
theorem lb_1095 : LowerBin m_1095 s_1095 g_1095 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1095 sub_1095 gl_1095 rc_1095 nc_1095
def m_982 : Nat := packedNum_74
def s_982 : List Nat := [packedNum_75, packedNum_76, packedNum_77, packedNum_78]
def g_982 : Nat := packedNum_79
def bds_982 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_982 : KnownBin bds_982 := by intro b hb; simp [bds_982] at hb
theorem sub_982 : ∀ b ∈ bds_982, m_982 &&& b.1 = b.1 := by intro b hb; simp [bds_982] at hb
theorem gl_982 : ∀ b ∈ bds_982, canon b.1 g_982 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_982] at hb
set_option maxRecDepth 10000 in
def f_982 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_982 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_982 : dagCheckRootsF m_982 g_982 bds_982 (dagRefF 1 (dagTraceF m_982 s_982 3 f_982) l_982 0) s_982 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_982_0 : treeBlockF 0 1 (dagCheckNodeF m_982 g_982 bds_982 1 (dagTraceF m_982 s_982 3 f_982) l_982) = true := by decide +kernel
theorem nc_982 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_982 g_982 bds_982 1 (dagTraceF m_982 s_982 3 f_982) l_982) k = true := (fun _ h1 h2 => treeBlockF_at nb_982_0 h1 h2)
theorem lb_982 : LowerBin m_982 s_982 g_982 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_982 sub_982 gl_982 rc_982 nc_982
def m_1088 : Nat := packedNum_80
def s_1088 : List Nat := [packedNum_81, packedNum_82, packedNum_83, packedNum_84, packedNum_85]
def g_1088 : Nat := packedNum_86
def bds_1088 : List (Nat × List Nat × Nat × Nat) := [(m_982, s_982, 4, g_982)]
theorem kn_1088 : KnownBin bds_1088 := by
  intro b hb; simp only [bds_1088, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_982
theorem sub_1088 : ∀ b ∈ bds_1088, m_1088 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1088, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1088 : ∀ b ∈ bds_1088, canon b.1 g_1088 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1088, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1088 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1088 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1088 : dagCheckRootsF m_1088 g_1088 bds_1088 (dagRefF 0 (dagTraceF m_1088 s_1088 4 f_1088) l_1088 0) s_1088 4 = true := by decide +kernel
theorem nc_1088 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1088 g_1088 bds_1088 0 (dagTraceF m_1088 s_1088 4 f_1088) l_1088) k = true := by omega
theorem lb_1088 : LowerBin m_1088 s_1088 g_1088 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1088 sub_1088 gl_1088 rc_1088 nc_1088
def m_1165 : Nat := packedNum_8
def s_1165 : List Nat := [packedNum_87, packedNum_88, packedNum_89, packedNum_90, packedNum_91, packedNum_92]
def g_1165 : Nat := packedNum_93
def bds_1165 : List (Nat × List Nat × Nat × Nat) := [(m_1143, s_1143, 7, g_1143), (m_1123, s_1123, 7, g_1123), (m_1082, s_1082, 7, g_1082), (m_1107, s_1107, 5, g_1107), (m_1095, s_1095, 5, g_1095), (m_1088, s_1088, 5, g_1088)]
theorem kn_1165 : KnownBin bds_1165 := by
  intro b hb; simp only [bds_1165, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1143
  · exact lb_1123
  · exact lb_1082
  · exact lb_1107
  · exact lb_1095
  · exact lb_1088
theorem sub_1165 : ∀ b ∈ bds_1165, m_1165 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1165, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1165 : ∀ b ∈ bds_1165, canon b.1 g_1165 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1165, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1165 : Nat → Nat × Nat := unpackForestF packedNum_94 6 11
set_option maxRecDepth 10000 in
def l_1165 : Nat → Nat → Option Nat := unpackLinksF packedNum_95 packedNum_96 11 4 11 6 5
set_option maxHeartbeats 0 in
theorem rc_1165 : dagCheckRootsF m_1165 g_1165 bds_1165 (dagRefF 58 (dagTraceF m_1165 s_1165 8 f_1165) l_1165 0) s_1165 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_0 : treeBlockF 0 16 (dagCheckNodeF m_1165 g_1165 bds_1165 58 (dagTraceF m_1165 s_1165 8 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_1 : treeBlockF 16 32 (dagCheckNodeF m_1165 g_1165 bds_1165 58 (dagTraceF m_1165 s_1165 8 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_2 : treeBlockF 32 48 (dagCheckNodeF m_1165 g_1165 bds_1165 58 (dagTraceF m_1165 s_1165 8 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_3 : treeBlockF 48 58 (dagCheckNodeF m_1165 g_1165 bds_1165 58 (dagTraceF m_1165 s_1165 8 f_1165) l_1165) = true := by decide +kernel
theorem nj_1165_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1165 g_1165 bds_1165 58 (dagTraceF m_1165 s_1165 8 f_1165) l_1165) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1165_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1165_1 h1 h2)
theorem nj_1165_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_1165 g_1165 bds_1165 58 (dagTraceF m_1165 s_1165 8 f_1165) l_1165) k = true := block_join nj_1165_1 (fun _ h1 h2 => treeBlockF_at nb_1165_2 h1 h2)
theorem nj_1165_3 : ∀ k, 0 ≤ k → k < 58 → (dagCheckNodeF m_1165 g_1165 bds_1165 58 (dagTraceF m_1165 s_1165 8 f_1165) l_1165) k = true := block_join nj_1165_2 (fun _ h1 h2 => treeBlockF_at nb_1165_3 h1 h2)
theorem nc_1165 : ∀ k, 0 ≤ k → k < 58 → (dagCheckNodeF m_1165 g_1165 bds_1165 58 (dagTraceF m_1165 s_1165 8 f_1165) l_1165) k = true := nj_1165_3
theorem lb_1165 : LowerBin m_1165 s_1165 g_1165 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1165 sub_1165 gl_1165 rc_1165 nc_1165
def m_1074 : Nat := packedNum_97
def s_1074 : List Nat := [packedNum_98, packedNum_19, packedNum_99, packedNum_100]
def g_1074 : Nat := packedNum_101
def bds_1074 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1074 : KnownBin bds_1074 := by intro b hb; simp [bds_1074] at hb
theorem sub_1074 : ∀ b ∈ bds_1074, m_1074 &&& b.1 = b.1 := by intro b hb; simp [bds_1074] at hb
theorem gl_1074 : ∀ b ∈ bds_1074, canon b.1 g_1074 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1074] at hb
set_option maxRecDepth 10000 in
def f_1074 : Nat → Nat × Nat := unpackForestF packedNum_21 5 10
set_option maxRecDepth 10000 in
def l_1074 : Nat → Nat → Option Nat := unpackLinksF packedNum_22 packedNum_23 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_1074 : dagCheckRootsF m_1074 g_1074 bds_1074 (dagRefF 64 (dagTraceF m_1074 s_1074 5 f_1074) l_1074 0) s_1074 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1074_0 : treeBlockF 0 16 (dagCheckNodeF m_1074 g_1074 bds_1074 64 (dagTraceF m_1074 s_1074 5 f_1074) l_1074) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1074_1 : treeBlockF 16 32 (dagCheckNodeF m_1074 g_1074 bds_1074 64 (dagTraceF m_1074 s_1074 5 f_1074) l_1074) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1074_2 : treeBlockF 32 48 (dagCheckNodeF m_1074 g_1074 bds_1074 64 (dagTraceF m_1074 s_1074 5 f_1074) l_1074) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1074_3 : treeBlockF 48 64 (dagCheckNodeF m_1074 g_1074 bds_1074 64 (dagTraceF m_1074 s_1074 5 f_1074) l_1074) = true := by decide +kernel
theorem nj_1074_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1074 g_1074 bds_1074 64 (dagTraceF m_1074 s_1074 5 f_1074) l_1074) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1074_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1074_1 h1 h2)
theorem nj_1074_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_1074 g_1074 bds_1074 64 (dagTraceF m_1074 s_1074 5 f_1074) l_1074) k = true := block_join nj_1074_1 (fun _ h1 h2 => treeBlockF_at nb_1074_2 h1 h2)
theorem nj_1074_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_1074 g_1074 bds_1074 64 (dagTraceF m_1074 s_1074 5 f_1074) l_1074) k = true := block_join nj_1074_2 (fun _ h1 h2 => treeBlockF_at nb_1074_3 h1 h2)
theorem nc_1074 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_1074 g_1074 bds_1074 64 (dagTraceF m_1074 s_1074 5 f_1074) l_1074) k = true := nj_1074_3
theorem lb_1074 : LowerBin m_1074 s_1074 g_1074 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1074 sub_1074 gl_1074 rc_1074 nc_1074
def m_1158 : Nat := packedNum_102
def s_1158 : List Nat := [packedNum_103, packedNum_15, packedNum_104, packedNum_105, packedNum_97]
def g_1158 : Nat := packedNum_106
def bds_1158 : List (Nat × List Nat × Nat × Nat) := [(m_1074, s_1074, 6, g_1074)]
theorem kn_1158 : KnownBin bds_1158 := by
  intro b hb; simp only [bds_1158, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1074
theorem sub_1158 : ∀ b ∈ bds_1158, m_1158 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1158, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1158 : ∀ b ∈ bds_1158, canon b.1 g_1158 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1158, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1158 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1158 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1158 : dagCheckRootsF m_1158 g_1158 bds_1158 (dagRefF 0 (dagTraceF m_1158 s_1158 6 f_1158) l_1158 0) s_1158 6 = true := by decide +kernel
theorem nc_1158 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1158 g_1158 bds_1158 0 (dagTraceF m_1158 s_1158 6 f_1158) l_1158) k = true := by omega
theorem lb_1158 : LowerBin m_1158 s_1158 g_1158 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1158 sub_1158 gl_1158 rc_1158 nc_1158
def m_1135 : Nat := packedNum_107
def s_1135 : List Nat := [packedNum_108, packedNum_35, packedNum_109, packedNum_110, packedNum_111]
def g_1135 : Nat := packedNum_112
def bds_1135 : List (Nat × List Nat × Nat × Nat) := [(m_1074, s_1074, 6, g_1074)]
theorem kn_1135 : KnownBin bds_1135 := by
  intro b hb; simp only [bds_1135, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1074
theorem sub_1135 : ∀ b ∈ bds_1135, m_1135 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1135, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1135 : ∀ b ∈ bds_1135, canon b.1 g_1135 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1135, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1135 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1135 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1135 : dagCheckRootsF m_1135 g_1135 bds_1135 (dagRefF 0 (dagTraceF m_1135 s_1135 6 f_1135) l_1135 0) s_1135 6 = true := by decide +kernel
theorem nc_1135 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1135 g_1135 bds_1135 0 (dagTraceF m_1135 s_1135 6 f_1135) l_1135) k = true := by omega
theorem lb_1135 : LowerBin m_1135 s_1135 g_1135 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1135 sub_1135 gl_1135 rc_1135 nc_1135
def m_831 : Nat := packedNum_113
def s_831 : List Nat := [packedNum_114, packedNum_115, packedNum_116]
def g_831 : Nat := packedNum_117
def bds_831 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_831 : KnownBin bds_831 := by intro b hb; simp [bds_831] at hb
theorem sub_831 : ∀ b ∈ bds_831, m_831 &&& b.1 = b.1 := by intro b hb; simp [bds_831] at hb
theorem gl_831 : ∀ b ∈ bds_831, canon b.1 g_831 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_831] at hb
set_option maxRecDepth 10000 in
def f_831 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_831 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_831 : dagCheckRootsF m_831 g_831 bds_831 (dagRefF 1 (dagTraceF m_831 s_831 3 f_831) l_831 0) s_831 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_831_0 : treeBlockF 0 1 (dagCheckNodeF m_831 g_831 bds_831 1 (dagTraceF m_831 s_831 3 f_831) l_831) = true := by decide +kernel
theorem nc_831 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_831 g_831 bds_831 1 (dagTraceF m_831 s_831 3 f_831) l_831) k = true := (fun _ h1 h2 => treeBlockF_at nb_831_0 h1 h2)
theorem lb_831 : LowerBin m_831 s_831 g_831 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_831 sub_831 gl_831 rc_831 nc_831
def m_1078 : Nat := packedNum_111
def s_1078 : List Nat := [packedNum_118, packedNum_119, packedNum_120, packedNum_121]
def g_1078 : Nat := packedNum_122
def bds_1078 : List (Nat × List Nat × Nat × Nat) := [(m_831, s_831, 4, g_831)]
theorem kn_1078 : KnownBin bds_1078 := by
  intro b hb; simp only [bds_1078, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_831
theorem sub_1078 : ∀ b ∈ bds_1078, m_1078 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1078, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1078 : ∀ b ∈ bds_1078, canon b.1 g_1078 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1078, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1078 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1078 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1078 : dagCheckRootsF m_1078 g_1078 bds_1078 (dagRefF 0 (dagTraceF m_1078 s_1078 4 f_1078) l_1078 0) s_1078 4 = true := by decide +kernel
theorem nc_1078 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1078 g_1078 bds_1078 0 (dagTraceF m_1078 s_1078 4 f_1078) l_1078) k = true := by omega
theorem lb_1078 : LowerBin m_1078 s_1078 g_1078 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1078 sub_1078 gl_1078 rc_1078 nc_1078
def m_1160 : Nat := packedNum_123
def s_1160 : List Nat := [packedNum_124, packedNum_36, packedNum_125, packedNum_126, packedNum_111]
def g_1160 : Nat := packedNum_127
def bds_1160 : List (Nat × List Nat × Nat × Nat) := [(m_1078, s_1078, 5, g_1078)]
theorem kn_1160 : KnownBin bds_1160 := by
  intro b hb; simp only [bds_1160, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1078
theorem sub_1160 : ∀ b ∈ bds_1160, m_1160 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1160, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1160 : ∀ b ∈ bds_1160, canon b.1 g_1160 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1160, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1160 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1160 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1160 : dagCheckRootsF m_1160 g_1160 bds_1160 (dagRefF 0 (dagTraceF m_1160 s_1160 5 f_1160) l_1160 0) s_1160 5 = true := by decide +kernel
theorem nc_1160 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1160 g_1160 bds_1160 0 (dagTraceF m_1160 s_1160 5 f_1160) l_1160) k = true := by omega
theorem lb_1160 : LowerBin m_1160 s_1160 g_1160 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1160 sub_1160 gl_1160 rc_1160 nc_1160
def m_1069 : Nat := packedNum_128
def s_1069 : List Nat := [packedNum_129, packedNum_130, packedNum_131, packedNum_113]
def g_1069 : Nat := packedNum_132
def bds_1069 : List (Nat × List Nat × Nat × Nat) := [(m_831, s_831, 4, g_831)]
theorem kn_1069 : KnownBin bds_1069 := by
  intro b hb; simp only [bds_1069, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_831
theorem sub_1069 : ∀ b ∈ bds_1069, m_1069 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1069, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1069 : ∀ b ∈ bds_1069, canon b.1 g_1069 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1069, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1069 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1069 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1069 : dagCheckRootsF m_1069 g_1069 bds_1069 (dagRefF 0 (dagTraceF m_1069 s_1069 4 f_1069) l_1069 0) s_1069 4 = true := by decide +kernel
theorem nc_1069 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1069 g_1069 bds_1069 0 (dagTraceF m_1069 s_1069 4 f_1069) l_1069) k = true := by omega
theorem lb_1069 : LowerBin m_1069 s_1069 g_1069 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1069 sub_1069 gl_1069 rc_1069 nc_1069
def m_1130 : Nat := packedNum_133
def s_1130 : List Nat := [packedNum_134, packedNum_135, packedNum_136, packedNum_137, packedNum_128]
def g_1130 : Nat := packedNum_138
def bds_1130 : List (Nat × List Nat × Nat × Nat) := [(m_1069, s_1069, 5, g_1069)]
theorem kn_1130 : KnownBin bds_1130 := by
  intro b hb; simp only [bds_1130, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1069
theorem sub_1130 : ∀ b ∈ bds_1130, m_1130 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1130, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1130 : ∀ b ∈ bds_1130, canon b.1 g_1130 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1130, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1130 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1130 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1130 : dagCheckRootsF m_1130 g_1130 bds_1130 (dagRefF 0 (dagTraceF m_1130 s_1130 5 f_1130) l_1130 0) s_1130 5 = true := by decide +kernel
theorem nc_1130 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1130 g_1130 bds_1130 0 (dagTraceF m_1130 s_1130 5 f_1130) l_1130) k = true := by omega
theorem lb_1130 : LowerBin m_1130 s_1130 g_1130 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1130 sub_1130 gl_1130 rc_1130 nc_1130
def m_1077 : Nat := packedNum_139
def s_1077 : List Nat := [packedNum_140, packedNum_52, packedNum_141, packedNum_142]
def g_1077 : Nat := packedNum_143
def bds_1077 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1077 : KnownBin bds_1077 := by intro b hb; simp [bds_1077] at hb
theorem sub_1077 : ∀ b ∈ bds_1077, m_1077 &&& b.1 = b.1 := by intro b hb; simp [bds_1077] at hb
theorem gl_1077 : ∀ b ∈ bds_1077, canon b.1 g_1077 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1077] at hb
set_option maxRecDepth 10000 in
def f_1077 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1077 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1077 : dagCheckRootsF m_1077 g_1077 bds_1077 (dagRefF 1 (dagTraceF m_1077 s_1077 3 f_1077) l_1077 0) s_1077 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1077_0 : treeBlockF 0 1 (dagCheckNodeF m_1077 g_1077 bds_1077 1 (dagTraceF m_1077 s_1077 3 f_1077) l_1077) = true := by decide +kernel
theorem nc_1077 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1077 g_1077 bds_1077 1 (dagTraceF m_1077 s_1077 3 f_1077) l_1077) k = true := (fun _ h1 h2 => treeBlockF_at nb_1077_0 h1 h2)
theorem lb_1077 : LowerBin m_1077 s_1077 g_1077 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1077 sub_1077 gl_1077 rc_1077 nc_1077
def m_1134 : Nat := packedNum_144
def s_1134 : List Nat := [packedNum_145, packedNum_48, packedNum_146, packedNum_147, packedNum_139]
def g_1134 : Nat := packedNum_148
def bds_1134 : List (Nat × List Nat × Nat × Nat) := [(m_1077, s_1077, 4, g_1077)]
theorem kn_1134 : KnownBin bds_1134 := by
  intro b hb; simp only [bds_1134, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1077
theorem sub_1134 : ∀ b ∈ bds_1134, m_1134 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1134, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1134 : ∀ b ∈ bds_1134, canon b.1 g_1134 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1134, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1134 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1134 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1134 : dagCheckRootsF m_1134 g_1134 bds_1134 (dagRefF 0 (dagTraceF m_1134 s_1134 4 f_1134) l_1134 0) s_1134 4 = true := by decide +kernel
theorem nc_1134 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1134 g_1134 bds_1134 0 (dagTraceF m_1134 s_1134 4 f_1134) l_1134) k = true := by omega
theorem lb_1134 : LowerBin m_1134 s_1134 g_1134 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1134 sub_1134 gl_1134 rc_1134 nc_1134
def m_1172 : Nat := packedNum_5
def s_1172 : List Nat := [packedNum_149, packedNum_31, packedNum_150, packedNum_151, packedNum_107, packedNum_123]
def g_1172 : Nat := packedNum_152
def bds_1172 : List (Nat × List Nat × Nat × Nat) := [(m_1158, s_1158, 7, g_1158), (m_1135, s_1135, 7, g_1135), (m_1123, s_1123, 7, g_1123), (m_1160, s_1160, 6, g_1160), (m_1130, s_1130, 6, g_1130), (m_1134, s_1134, 5, g_1134), (m_1069, s_1069, 5, g_1069), (m_1077, s_1077, 4, g_1077)]
theorem kn_1172 : KnownBin bds_1172 := by
  intro b hb; simp only [bds_1172, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1158
  · exact lb_1135
  · exact lb_1123
  · exact lb_1160
  · exact lb_1130
  · exact lb_1134
  · exact lb_1069
  · exact lb_1077
theorem sub_1172 : ∀ b ∈ bds_1172, m_1172 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1172, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1172 : ∀ b ∈ bds_1172, canon b.1 g_1172 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1172, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1172 : Nat → Nat × Nat := unpackForestF packedNum_155 7 11
set_option maxRecDepth 10000 in
def l_1172 : Nat → Nat → Option Nat := unpackLinksF packedNum_156 packedNum_160 13 5 11 8 6
set_option maxHeartbeats 0 in
theorem rc_1172 : dagCheckRootsF m_1172 g_1172 bds_1172 (dagRefF 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172 0) s_1172 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1172_0 : treeBlockF 0 16 (dagCheckNodeF m_1172 g_1172 bds_1172 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1172_1 : treeBlockF 16 32 (dagCheckNodeF m_1172 g_1172 bds_1172 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1172_2 : treeBlockF 32 48 (dagCheckNodeF m_1172 g_1172 bds_1172 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1172_3 : treeBlockF 48 64 (dagCheckNodeF m_1172 g_1172 bds_1172 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1172_4 : treeBlockF 64 80 (dagCheckNodeF m_1172 g_1172 bds_1172 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1172_5 : treeBlockF 80 96 (dagCheckNodeF m_1172 g_1172 bds_1172 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1172_6 : treeBlockF 96 112 (dagCheckNodeF m_1172 g_1172 bds_1172 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1172_7 : treeBlockF 112 128 (dagCheckNodeF m_1172 g_1172 bds_1172 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1172_8 : treeBlockF 128 139 (dagCheckNodeF m_1172 g_1172 bds_1172 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172) = true := by decide +kernel
theorem nj_1172_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1172 g_1172 bds_1172 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1172_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1172_1 h1 h2)
theorem nj_1172_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_1172 g_1172 bds_1172 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172) k = true := block_join nj_1172_1 (fun _ h1 h2 => treeBlockF_at nb_1172_2 h1 h2)
theorem nj_1172_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_1172 g_1172 bds_1172 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172) k = true := block_join nj_1172_2 (fun _ h1 h2 => treeBlockF_at nb_1172_3 h1 h2)
theorem nj_1172_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_1172 g_1172 bds_1172 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172) k = true := block_join nj_1172_3 (fun _ h1 h2 => treeBlockF_at nb_1172_4 h1 h2)
theorem nj_1172_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_1172 g_1172 bds_1172 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172) k = true := block_join nj_1172_4 (fun _ h1 h2 => treeBlockF_at nb_1172_5 h1 h2)
theorem nj_1172_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_1172 g_1172 bds_1172 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172) k = true := block_join nj_1172_5 (fun _ h1 h2 => treeBlockF_at nb_1172_6 h1 h2)
theorem nj_1172_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_1172 g_1172 bds_1172 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172) k = true := block_join nj_1172_6 (fun _ h1 h2 => treeBlockF_at nb_1172_7 h1 h2)
theorem nj_1172_8 : ∀ k, 0 ≤ k → k < 139 → (dagCheckNodeF m_1172 g_1172 bds_1172 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172) k = true := block_join nj_1172_7 (fun _ h1 h2 => treeBlockF_at nb_1172_8 h1 h2)
theorem nc_1172 : ∀ k, 0 ≤ k → k < 139 → (dagCheckNodeF m_1172 g_1172 bds_1172 139 (dagTraceF m_1172 s_1172 8 f_1172) l_1172) k = true := nj_1172_8
theorem lb_1172 : LowerBin m_1172 s_1172 g_1172 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1172 sub_1172 gl_1172 rc_1172 nc_1172
def m_1174 : Nat := packedNum_6
def s_1174 : List Nat := [packedNum_161, packedNum_24, packedNum_162, packedNum_163, packedNum_164, packedNum_165]
def g_1174 : Nat := packedNum_166
def bds_1174 : List (Nat × List Nat × Nat × Nat) := [(m_1158, s_1158, 7, g_1158)]
theorem kn_1174 : KnownBin bds_1174 := by
  intro b hb; simp only [bds_1174, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1158
theorem sub_1174 : ∀ b ∈ bds_1174, m_1174 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1174, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1174 : ∀ b ∈ bds_1174, canon b.1 g_1174 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1174, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1174 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1174 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1174 : dagCheckRootsF m_1174 g_1174 bds_1174 (dagRefF 0 (dagTraceF m_1174 s_1174 7 f_1174) l_1174 0) s_1174 7 = true := by decide +kernel
theorem nc_1174 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1174 g_1174 bds_1174 0 (dagTraceF m_1174 s_1174 7 f_1174) l_1174) k = true := by omega
theorem lb_1174 : LowerBin m_1174 s_1174 g_1174 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1174 sub_1174 gl_1174 rc_1174 nc_1174
def m_1155 : Nat := packedNum_164
def s_1155 : List Nat := [packedNum_167, packedNum_28, packedNum_168, packedNum_169, packedNum_170]
def g_1155 : Nat := packedNum_171
def bds_1155 : List (Nat × List Nat × Nat × Nat) := [(m_1074, s_1074, 6, g_1074)]
theorem kn_1155 : KnownBin bds_1155 := by
  intro b hb; simp only [bds_1155, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1074
theorem sub_1155 : ∀ b ∈ bds_1155, m_1155 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1155, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1155 : ∀ b ∈ bds_1155, canon b.1 g_1155 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1155, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1155 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1155 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1155 : dagCheckRootsF m_1155 g_1155 bds_1155 (dagRefF 0 (dagTraceF m_1155 s_1155 6 f_1155) l_1155 0) s_1155 6 = true := by decide +kernel
theorem nc_1155 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1155 g_1155 bds_1155 0 (dagTraceF m_1155 s_1155 6 f_1155) l_1155) k = true := by omega
theorem lb_1155 : LowerBin m_1155 s_1155 g_1155 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1155 sub_1155 gl_1155 rc_1155 nc_1155
def m_1171 : Nat := packedNum_11
def s_1171 : List Nat := [packedNum_172, packedNum_90, packedNum_173, packedNum_174, packedNum_175, packedNum_176]
def g_1171 : Nat := packedNum_177
def bds_1171 : List (Nat × List Nat × Nat × Nat) := [(m_1155, s_1155, 7, g_1155)]
theorem kn_1171 : KnownBin bds_1171 := by
  intro b hb; simp only [bds_1171, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1155
theorem sub_1171 : ∀ b ∈ bds_1171, m_1171 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1171, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1171 : ∀ b ∈ bds_1171, canon b.1 g_1171 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1171, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1171 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1171 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1171 : dagCheckRootsF m_1171 g_1171 bds_1171 (dagRefF 0 (dagTraceF m_1171 s_1171 7 f_1171) l_1171 0) s_1171 7 = true := by decide +kernel
theorem nc_1171 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1171 g_1171 bds_1171 0 (dagTraceF m_1171 s_1171 7 f_1171) l_1171) k = true := by omega
theorem lb_1171 : LowerBin m_1171 s_1171 g_1171 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1171 sub_1171 gl_1171 rc_1171 nc_1171
def m_1162 : Nat := packedNum_0
def s_1162 : List Nat := [packedNum_38, packedNum_178, packedNum_179, packedNum_180, packedNum_181, packedNum_182]
def g_1162 : Nat := packedNum_44
def bds_1162 : List (Nat × List Nat × Nat × Nat) := [(m_1082, s_1082, 7, g_1082)]
theorem kn_1162 : KnownBin bds_1162 := by
  intro b hb; simp only [bds_1162, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1082
theorem sub_1162 : ∀ b ∈ bds_1162, m_1162 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1162, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1162 : ∀ b ∈ bds_1162, canon b.1 g_1162 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1162, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1162 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1162 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1162 : dagCheckRootsF m_1162 g_1162 bds_1162 (dagRefF 0 (dagTraceF m_1162 s_1162 7 f_1162) l_1162 0) s_1162 7 = true := by decide +kernel
theorem nc_1162 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1162 g_1162 bds_1162 0 (dagTraceF m_1162 s_1162 7 f_1162) l_1162) k = true := by omega
theorem lb_1162 : LowerBin m_1162 s_1162 g_1162 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1162 sub_1162 gl_1162 rc_1162 nc_1162
def m_1175 : Nat := packedNum_13
def s_1175 : List Nat := [packedNum_183, packedNum_92, packedNum_184, packedNum_185, packedNum_176, 0xffffffff]
def g_1175 : Nat := packedNum_186
def bds_1175 : List (Nat × List Nat × Nat × Nat) := [(m_1160, s_1160, 6, g_1160)]
theorem kn_1175 : KnownBin bds_1175 := by
  intro b hb; simp only [bds_1175, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1160
theorem sub_1175 : ∀ b ∈ bds_1175, m_1175 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1175, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1175 : ∀ b ∈ bds_1175, canon b.1 g_1175 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1175, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1175 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1175 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1175 : dagCheckRootsF m_1175 g_1175 bds_1175 (dagRefF 0 (dagTraceF m_1175 s_1175 6 f_1175) l_1175 0) s_1175 6 = true := by decide +kernel
theorem nc_1175 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1175 g_1175 bds_1175 0 (dagTraceF m_1175 s_1175 6 f_1175) l_1175) k = true := by omega
theorem lb_1175 : LowerBin m_1175 s_1175 g_1175 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1175 sub_1175 gl_1175 rc_1175 nc_1175
def m_1152 : Nat := packedNum_187
def s_1152 : List Nat := [packedNum_188, packedNum_72, packedNum_189, packedNum_190, 0xff00ff00]
def g_1152 : Nat := packedNum_191
def bds_1152 : List (Nat × List Nat × Nat × Nat) := [(m_1069, s_1069, 5, g_1069)]
theorem kn_1152 : KnownBin bds_1152 := by
  intro b hb; simp only [bds_1152, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1069
theorem sub_1152 : ∀ b ∈ bds_1152, m_1152 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1152, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1152 : ∀ b ∈ bds_1152, canon b.1 g_1152 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1152, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1152 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1152 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1152 : dagCheckRootsF m_1152 g_1152 bds_1152 (dagRefF 0 (dagTraceF m_1152 s_1152 5 f_1152) l_1152 0) s_1152 5 = true := by decide +kernel
theorem nc_1152 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1152 g_1152 bds_1152 0 (dagTraceF m_1152 s_1152 5 f_1152) l_1152) k = true := by omega
theorem lb_1152 : LowerBin m_1152 s_1152 g_1152 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1152 sub_1152 gl_1152 rc_1152 nc_1152
def m_1168 : Nat := packedNum_3
def s_1168 : List Nat := [packedNum_192, packedNum_67, packedNum_193, packedNum_194, packedNum_195, packedNum_187]
def g_1168 : Nat := packedNum_196
def bds_1168 : List (Nat × List Nat × Nat × Nat) := [(m_1152, s_1152, 6, g_1152)]
theorem kn_1168 : KnownBin bds_1168 := by
  intro b hb; simp only [bds_1168, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1152
theorem sub_1168 : ∀ b ∈ bds_1168, m_1168 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1168, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1168 : ∀ b ∈ bds_1168, canon b.1 g_1168 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1168, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1168 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1168 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1168 : dagCheckRootsF m_1168 g_1168 bds_1168 (dagRefF 0 (dagTraceF m_1168 s_1168 6 f_1168) l_1168 0) s_1168 6 = true := by decide +kernel
theorem nc_1168 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1168 g_1168 bds_1168 0 (dagTraceF m_1168 s_1168 6 f_1168) l_1168) k = true := by omega
theorem lb_1168 : LowerBin m_1168 s_1168 g_1168 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1168 sub_1168 gl_1168 rc_1168 nc_1168
def m_1063 : Nat := 0xf0f0f0f0
def s_1063 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_1063 : Nat := 0x703070
def bds_1063 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1063 : KnownBin bds_1063 := by intro b hb; simp [bds_1063] at hb
theorem sub_1063 : ∀ b ∈ bds_1063, m_1063 &&& b.1 = b.1 := by intro b hb; simp [bds_1063] at hb
theorem gl_1063 : ∀ b ∈ bds_1063, canon b.1 g_1063 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1063] at hb
set_option maxRecDepth 10000 in
def f_1063 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1063 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1063 : dagCheckRootsF m_1063 g_1063 bds_1063 (dagRefF 1 (dagTraceF m_1063 s_1063 3 f_1063) l_1063 0) s_1063 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1063_0 : treeBlockF 0 1 (dagCheckNodeF m_1063 g_1063 bds_1063 1 (dagTraceF m_1063 s_1063 3 f_1063) l_1063) = true := by decide +kernel
theorem nc_1063 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1063 g_1063 bds_1063 1 (dagTraceF m_1063 s_1063 3 f_1063) l_1063) k = true := (fun _ h1 h2 => treeBlockF_at nb_1063_0 h1 h2)
theorem lb_1063 : LowerBin m_1063 s_1063 g_1063 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1063 sub_1063 gl_1063 rc_1063 nc_1063
def m_1148 : Nat := packedNum_197
def s_1148 : List Nat := [packedNum_198, packedNum_85, packedNum_199, packedNum_200, 0xf0f0f0f0]
def g_1148 : Nat := packedNum_201
def bds_1148 : List (Nat × List Nat × Nat × Nat) := [(m_1063, s_1063, 4, g_1063)]
theorem kn_1148 : KnownBin bds_1148 := by
  intro b hb; simp only [bds_1148, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1063
theorem sub_1148 : ∀ b ∈ bds_1148, m_1148 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1148, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1148 : ∀ b ∈ bds_1148, canon b.1 g_1148 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1148, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1148 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1148 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1148 : dagCheckRootsF m_1148 g_1148 bds_1148 (dagRefF 0 (dagTraceF m_1148 s_1148 4 f_1148) l_1148 0) s_1148 4 = true := by decide +kernel
theorem nc_1148 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1148 g_1148 bds_1148 0 (dagTraceF m_1148 s_1148 4 f_1148) l_1148) k = true := by omega
theorem lb_1148 : LowerBin m_1148 s_1148 g_1148 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1148 sub_1148 gl_1148 rc_1148 nc_1148
def m_1027 : Nat := packedNum_202
def s_1027 : List Nat := [packedNum_203, packedNum_77, packedNum_204, packedNum_205]
def g_1027 : Nat := packedNum_206
def bds_1027 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1027 : KnownBin bds_1027 := by intro b hb; simp [bds_1027] at hb
theorem sub_1027 : ∀ b ∈ bds_1027, m_1027 &&& b.1 = b.1 := by intro b hb; simp [bds_1027] at hb
theorem gl_1027 : ∀ b ∈ bds_1027, canon b.1 g_1027 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1027] at hb
set_option maxRecDepth 10000 in
def f_1027 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1027 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1027 : dagCheckRootsF m_1027 g_1027 bds_1027 (dagRefF 1 (dagTraceF m_1027 s_1027 3 f_1027) l_1027 0) s_1027 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1027_0 : treeBlockF 0 1 (dagCheckNodeF m_1027 g_1027 bds_1027 1 (dagTraceF m_1027 s_1027 3 f_1027) l_1027) = true := by decide +kernel
theorem nc_1027 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1027 g_1027 bds_1027 1 (dagTraceF m_1027 s_1027 3 f_1027) l_1027) k = true := (fun _ h1 h2 => treeBlockF_at nb_1027_0 h1 h2)
theorem lb_1027 : LowerBin m_1027 s_1027 g_1027 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1027 sub_1027 gl_1027 rc_1027 nc_1027
def m_1146 : Nat := packedNum_207
def s_1146 : List Nat := [packedNum_208, packedNum_74, packedNum_209, packedNum_202, packedNum_210]
def g_1146 : Nat := packedNum_211
def bds_1146 : List (Nat × List Nat × Nat × Nat) := [(m_1027, s_1027, 4, g_1027)]
theorem kn_1146 : KnownBin bds_1146 := by
  intro b hb; simp only [bds_1146, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1027
theorem sub_1146 : ∀ b ∈ bds_1146, m_1146 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1146, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1146 : ∀ b ∈ bds_1146, canon b.1 g_1146 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1146, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1146 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1146 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1146 : dagCheckRootsF m_1146 g_1146 bds_1146 (dagRefF 0 (dagTraceF m_1146 s_1146 4 f_1146) l_1146 0) s_1146 4 = true := by decide +kernel
theorem nc_1146 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1146 g_1146 bds_1146 0 (dagTraceF m_1146 s_1146 4 f_1146) l_1146) k = true := by omega
theorem lb_1146 : LowerBin m_1146 s_1146 g_1146 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1146 sub_1146 gl_1146 rc_1146 nc_1146
def m_1128 : Nat := packedNum_212
def s_1128 : List Nat := [packedNum_213, packedNum_84, packedNum_214, packedNum_215, 0xf0f0f0f0]
def g_1128 : Nat := packedNum_216
def bds_1128 : List (Nat × List Nat × Nat × Nat) := [(m_1063, s_1063, 4, g_1063)]
theorem kn_1128 : KnownBin bds_1128 := by
  intro b hb; simp only [bds_1128, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1063
theorem sub_1128 : ∀ b ∈ bds_1128, m_1128 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1128, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1128 : ∀ b ∈ bds_1128, canon b.1 g_1128 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1128, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1128 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1128 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1128 : dagCheckRootsF m_1128 g_1128 bds_1128 (dagRefF 0 (dagTraceF m_1128 s_1128 4 f_1128) l_1128 0) s_1128 4 = true := by decide +kernel
theorem nc_1128 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1128 g_1128 bds_1128 0 (dagTraceF m_1128 s_1128 4 f_1128) l_1128) k = true := by omega
theorem lb_1128 : LowerBin m_1128 s_1128 g_1128 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1128 sub_1128 gl_1128 rc_1128 nc_1128
def m_1166 : Nat := packedNum_2
def s_1166 : List Nat := [packedNum_217, packedNum_80, packedNum_218, packedNum_219, packedNum_212, packedNum_197]
def g_1166 : Nat := packedNum_220
def bds_1166 : List (Nat × List Nat × Nat × Nat) := [(m_1148, s_1148, 5, g_1148), (m_1146, s_1146, 5, g_1146), (m_1128, s_1128, 5, g_1128), (m_1088, s_1088, 5, g_1088)]
theorem kn_1166 : KnownBin bds_1166 := by
  intro b hb; simp only [bds_1166, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_1148
  · exact lb_1146
  · exact lb_1128
  · exact lb_1088
theorem sub_1166 : ∀ b ∈ bds_1166, m_1166 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1166, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1166 : ∀ b ∈ bds_1166, canon b.1 g_1166 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1166, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1166 : Nat → Nat × Nat := unpackForestF 0xd683f 1 9
set_option maxRecDepth 10000 in
def l_1166 : Nat → Nat → Option Nat := unpackLinksF 0x119 0xd683f 3 1 9 1 2
set_option maxHeartbeats 0 in
theorem rc_1166 : dagCheckRootsF m_1166 g_1166 bds_1166 (dagRefF 2 (dagTraceF m_1166 s_1166 6 f_1166) l_1166 0) s_1166 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1166_0 : treeBlockF 0 2 (dagCheckNodeF m_1166 g_1166 bds_1166 2 (dagTraceF m_1166 s_1166 6 f_1166) l_1166) = true := by decide +kernel
theorem nc_1166 : ∀ k, 0 ≤ k → k < 2 → (dagCheckNodeF m_1166 g_1166 bds_1166 2 (dagTraceF m_1166 s_1166 6 f_1166) l_1166) k = true := (fun _ h1 h2 => treeBlockF_at nb_1166_0 h1 h2)
theorem lb_1166 : LowerBin m_1166 s_1166 g_1166 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1166 sub_1166 gl_1166 rc_1166 nc_1166
def m_1071 : Nat := 0xff00ff00
def s_1071 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_1071 : Nat := 0x7003700
def bds_1071 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1071 : KnownBin bds_1071 := by intro b hb; simp [bds_1071] at hb
theorem sub_1071 : ∀ b ∈ bds_1071, m_1071 &&& b.1 = b.1 := by intro b hb; simp [bds_1071] at hb
theorem gl_1071 : ∀ b ∈ bds_1071, canon b.1 g_1071 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1071] at hb
set_option maxRecDepth 10000 in
def f_1071 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1071 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1071 : dagCheckRootsF m_1071 g_1071 bds_1071 (dagRefF 1 (dagTraceF m_1071 s_1071 3 f_1071) l_1071 0) s_1071 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1071_0 : treeBlockF 0 1 (dagCheckNodeF m_1071 g_1071 bds_1071 1 (dagTraceF m_1071 s_1071 3 f_1071) l_1071) = true := by decide +kernel
theorem nc_1071 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1071 g_1071 bds_1071 1 (dagTraceF m_1071 s_1071 3 f_1071) l_1071) k = true := (fun _ h1 h2 => treeBlockF_at nb_1071_0 h1 h2)
theorem lb_1071 : LowerBin m_1071 s_1071 g_1071 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1071 sub_1071 gl_1071 rc_1071 nc_1071
def m_1161 : Nat := 0xffffffff
def s_1161 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_1161 : Nat := 0x7773777
def bds_1161 : List (Nat × List Nat × Nat × Nat) := [(m_1071, s_1071, 4, g_1071)]
theorem kn_1161 : KnownBin bds_1161 := by
  intro b hb; simp only [bds_1161, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1071
theorem sub_1161 : ∀ b ∈ bds_1161, m_1161 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1161, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1161 : ∀ b ∈ bds_1161, canon b.1 g_1161 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1161, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1161 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1161 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1161 : dagCheckRootsF m_1161 g_1161 bds_1161 (dagRefF 0 (dagTraceF m_1161 s_1161 4 f_1161) l_1161 0) s_1161 4 = true := by decide +kernel
theorem nc_1161 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1161 g_1161 bds_1161 0 (dagTraceF m_1161 s_1161 4 f_1161) l_1161) k = true := by omega
theorem lb_1161 : LowerBin m_1161 s_1161 g_1161 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1161 sub_1161 gl_1161 rc_1161 nc_1161
def m_1173 : Nat := packedNum_12
def s_1173 : List Nat := [packedNum_221, packedNum_91, packedNum_222, packedNum_223, packedNum_175, 0xffffffff]
def g_1173 : Nat := packedNum_224
def bds_1173 : List (Nat × List Nat × Nat × Nat) := [(m_1161, s_1161, 5, g_1161)]
theorem kn_1173 : KnownBin bds_1173 := by
  intro b hb; simp only [bds_1173, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1161
theorem sub_1173 : ∀ b ∈ bds_1173, m_1173 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1173, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1173 : ∀ b ∈ bds_1173, canon b.1 g_1173 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1173, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1173 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1173 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1173 : dagCheckRootsF m_1173 g_1173 bds_1173 (dagRefF 0 (dagTraceF m_1173 s_1173 5 f_1173) l_1173 0) s_1173 5 = true := by decide +kernel
theorem nc_1173 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1173 g_1173 bds_1173 0 (dagTraceF m_1173 s_1173 5 f_1173) l_1173) k = true := by omega
theorem lb_1173 : LowerBin m_1173 s_1173 g_1173 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1173 sub_1173 gl_1173 rc_1173 nc_1173
def m_1156 : Nat := packedNum_225
def s_1156 : List Nat := [packedNum_226, packedNum_59, packedNum_227, packedNum_228, 0xffff0000]
def g_1156 : Nat := packedNum_229
def bds_1156 : List (Nat × List Nat × Nat × Nat) := [(m_1077, s_1077, 4, g_1077)]
theorem kn_1156 : KnownBin bds_1156 := by
  intro b hb; simp only [bds_1156, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1077
theorem sub_1156 : ∀ b ∈ bds_1156, m_1156 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1156, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1156 : ∀ b ∈ bds_1156, canon b.1 g_1156 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1156, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1156 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1156 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1156 : dagCheckRootsF m_1156 g_1156 bds_1156 (dagRefF 0 (dagTraceF m_1156 s_1156 4 f_1156) l_1156 0) s_1156 4 = true := by decide +kernel
theorem nc_1156 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1156 g_1156 bds_1156 0 (dagTraceF m_1156 s_1156 4 f_1156) l_1156) k = true := by omega
theorem lb_1156 : LowerBin m_1156 s_1156 g_1156 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1156 sub_1156 gl_1156 rc_1156 nc_1156
def m_1170 : Nat := packedNum_4
def s_1170 : List Nat := [packedNum_230, packedNum_54, packedNum_231, packedNum_232, packedNum_233, packedNum_225]
def g_1170 : Nat := packedNum_234
def bds_1170 : List (Nat × List Nat × Nat × Nat) := [(m_1156, s_1156, 5, g_1156)]
theorem kn_1170 : KnownBin bds_1170 := by
  intro b hb; simp only [bds_1170, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1156
theorem sub_1170 : ∀ b ∈ bds_1170, m_1170 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1170, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1170 : ∀ b ∈ bds_1170, canon b.1 g_1170 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1170, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1170 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1170 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1170 : dagCheckRootsF m_1170 g_1170 bds_1170 (dagRefF 0 (dagTraceF m_1170 s_1170 5 f_1170) l_1170 0) s_1170 5 = true := by decide +kernel
theorem nc_1170 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1170 g_1170 bds_1170 0 (dagTraceF m_1170 s_1170 5 f_1170) l_1170) k = true := by omega
theorem lb_1170 : LowerBin m_1170 s_1170 g_1170 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1170 sub_1170 gl_1170 rc_1170 nc_1170
def m_1039 : Nat := packedNum_190
def s_1039 : List Nat := [packedNum_235, packedNum_236, packedNum_237, 0xff00]
def g_1039 : Nat := packedNum_238
def bds_1039 : List (Nat × List Nat × Nat × Nat) := [(m_831, s_831, 4, g_831)]
theorem kn_1039 : KnownBin bds_1039 := by
  intro b hb; simp only [bds_1039, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_831
theorem sub_1039 : ∀ b ∈ bds_1039, m_1039 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1039, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1039 : ∀ b ∈ bds_1039, canon b.1 g_1039 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1039, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1039 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1039 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1039 : dagCheckRootsF m_1039 g_1039 bds_1039 (dagRefF 0 (dagTraceF m_1039 s_1039 4 f_1039) l_1039 0) s_1039 4 = true := by decide +kernel
theorem nc_1039 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1039 g_1039 bds_1039 0 (dagTraceF m_1039 s_1039 4 f_1039) l_1039) k = true := by omega
theorem lb_1039 : LowerBin m_1039 s_1039 g_1039 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1039 sub_1039 gl_1039 rc_1039 nc_1039
def m_1116 : Nat := packedNum_194
def s_1116 : List Nat := [packedNum_239, packedNum_70, packedNum_240, packedNum_241, packedNum_190]
def g_1116 : Nat := packedNum_242
def bds_1116 : List (Nat × List Nat × Nat × Nat) := [(m_1039, s_1039, 5, g_1039)]
theorem kn_1116 : KnownBin bds_1116 := by
  intro b hb; simp only [bds_1116, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1039
theorem sub_1116 : ∀ b ∈ bds_1116, m_1116 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1116, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1116 : ∀ b ∈ bds_1116, canon b.1 g_1116 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1116, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1116 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1116 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1116 : dagCheckRootsF m_1116 g_1116 bds_1116 (dagRefF 0 (dagTraceF m_1116 s_1116 5 f_1116) l_1116 0) s_1116 5 = true := by decide +kernel
theorem nc_1116 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1116 g_1116 bds_1116 0 (dagTraceF m_1116 s_1116 5 f_1116) l_1116) k = true := by omega
theorem lb_1116 : LowerBin m_1116 s_1116 g_1116 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1116 sub_1116 gl_1116 rc_1116 nc_1116
def m_1157 : Nat := packedNum_176
def s_1157 : List Nat := [packedNum_243, packedNum_244, packedNum_245, packedNum_246, 0xffff]
def g_1157 : Nat := packedNum_247
def bds_1157 : List (Nat × List Nat × Nat × Nat) := [(m_1078, s_1078, 5, g_1078)]
theorem kn_1157 : KnownBin bds_1157 := by
  intro b hb; simp only [bds_1157, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1078
theorem sub_1157 : ∀ b ∈ bds_1157, m_1157 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1157, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1157 : ∀ b ∈ bds_1157, canon b.1 g_1157 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1157, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1157 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1157 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1157 : dagCheckRootsF m_1157 g_1157 bds_1157 (dagRefF 0 (dagTraceF m_1157 s_1157 5 f_1157) l_1157 0) s_1157 5 = true := by decide +kernel
theorem nc_1157 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1157 g_1157 bds_1157 0 (dagTraceF m_1157 s_1157 5 f_1157) l_1157) k = true := by omega
theorem lb_1157 : LowerBin m_1157 s_1157 g_1157 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1157 sub_1157 gl_1157 rc_1157 nc_1157
def m_1132 : Nat := packedNum_195
def s_1132 : List Nat := [packedNum_248, packedNum_71, packedNum_249, packedNum_241, 0xff00ff00]
def g_1132 : Nat := packedNum_250
def bds_1132 : List (Nat × List Nat × Nat × Nat) := [(m_1071, s_1071, 4, g_1071)]
theorem kn_1132 : KnownBin bds_1132 := by
  intro b hb; simp only [bds_1132, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1071
theorem sub_1132 : ∀ b ∈ bds_1132, m_1132 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1132, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1132 : ∀ b ∈ bds_1132, canon b.1 g_1132 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1132, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1132 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1132 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1132 : dagCheckRootsF m_1132 g_1132 bds_1132 (dagRefF 0 (dagTraceF m_1132 s_1132 4 f_1132) l_1132 0) s_1132 4 = true := by decide +kernel
theorem nc_1132 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1132 g_1132 bds_1132 0 (dagTraceF m_1132 s_1132 4 f_1132) l_1132) k = true := by omega
theorem lb_1132 : LowerBin m_1132 s_1132 g_1132 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1132 sub_1132 gl_1132 rc_1132 nc_1132
def m_1035 : Nat := packedNum_251
def s_1035 : List Nat := [packedNum_252, packedNum_64, packedNum_253, packedNum_254]
def g_1035 : Nat := packedNum_255
def bds_1035 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1035 : KnownBin bds_1035 := by intro b hb; simp [bds_1035] at hb
theorem sub_1035 : ∀ b ∈ bds_1035, m_1035 &&& b.1 = b.1 := by intro b hb; simp [bds_1035] at hb
theorem gl_1035 : ∀ b ∈ bds_1035, canon b.1 g_1035 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1035] at hb
set_option maxRecDepth 10000 in
def f_1035 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1035 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1035 : dagCheckRootsF m_1035 g_1035 bds_1035 (dagRefF 1 (dagTraceF m_1035 s_1035 3 f_1035) l_1035 0) s_1035 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1035_0 : treeBlockF 0 1 (dagCheckNodeF m_1035 g_1035 bds_1035 1 (dagTraceF m_1035 s_1035 3 f_1035) l_1035) = true := by decide +kernel
theorem nc_1035 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1035 g_1035 bds_1035 1 (dagTraceF m_1035 s_1035 3 f_1035) l_1035) k = true := (fun _ h1 h2 => treeBlockF_at nb_1035_0 h1 h2)
theorem lb_1035 : LowerBin m_1035 s_1035 g_1035 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1035 sub_1035 gl_1035 rc_1035 nc_1035
def m_1150 : Nat := packedNum_256
def s_1150 : List Nat := [packedNum_257, packedNum_61, packedNum_258, packedNum_251, packedNum_259]
def g_1150 : Nat := packedNum_260
def bds_1150 : List (Nat × List Nat × Nat × Nat) := [(m_1035, s_1035, 4, g_1035)]
theorem kn_1150 : KnownBin bds_1150 := by
  intro b hb; simp only [bds_1150, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1035
theorem sub_1150 : ∀ b ∈ bds_1150, m_1150 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1150, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1150 : ∀ b ∈ bds_1150, canon b.1 g_1150 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1150, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1150 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1150 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1150 : dagCheckRootsF m_1150 g_1150 bds_1150 (dagRefF 0 (dagTraceF m_1150 s_1150 4 f_1150) l_1150 0) s_1150 4 = true := by decide +kernel
theorem nc_1150 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1150 g_1150 bds_1150 0 (dagTraceF m_1150 s_1150 4 f_1150) l_1150) k = true := by omega
theorem lb_1150 : LowerBin m_1150 s_1150 g_1150 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1150 sub_1150 gl_1150 rc_1150 nc_1150
def m_1176 : Nat := packedNum_261
def s_1176 : List Nat := [packedNum_7, packedNum_8, packedNum_9, packedNum_10, packedNum_11, packedNum_12, packedNum_13]
def g_1176 : Nat := packedNum_14
def bds_1176 : List (Nat × List Nat × Nat × Nat) := [(m_1165, s_1165, 9, g_1165), (m_1172, s_1172, 9, g_1172), (m_1174, s_1174, 8, g_1174), (m_1171, s_1171, 8, g_1171), (m_1162, s_1162, 8, g_1162), (m_1175, s_1175, 7, g_1175), (m_1168, s_1168, 7, g_1168), (m_1166, s_1166, 7, g_1166), (m_1158, s_1158, 7, g_1158), (m_1155, s_1155, 7, g_1155), (m_1135, s_1135, 7, g_1135), (m_1173, s_1173, 6, g_1173), (m_1170, s_1170, 6, g_1170), (m_1116, s_1116, 6, g_1116), (m_1152, s_1152, 6, g_1152), (m_1157, s_1157, 6, g_1157), (m_1130, s_1130, 6, g_1130), (m_1146, s_1146, 5, g_1146), (m_1132, s_1132, 5, g_1132), (m_1156, s_1156, 5, g_1156), (m_1128, s_1128, 5, g_1128), (m_1150, s_1150, 5, g_1150), (m_1161, s_1161, 5, g_1161), (m_1148, s_1148, 5, g_1148)]
theorem kn_1176 : KnownBin bds_1176 := by
  intro b hb; simp only [bds_1176, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1165
  · exact lb_1172
  · exact lb_1174
  · exact lb_1171
  · exact lb_1162
  · exact lb_1175
  · exact lb_1168
  · exact lb_1166
  · exact lb_1158
  · exact lb_1155
  · exact lb_1135
  · exact lb_1173
  · exact lb_1170
  · exact lb_1116
  · exact lb_1152
  · exact lb_1157
  · exact lb_1130
  · exact lb_1146
  · exact lb_1132
  · exact lb_1156
  · exact lb_1128
  · exact lb_1150
  · exact lb_1161
  · exact lb_1148
theorem sub_1176 : ∀ b ∈ bds_1176, m_1176 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1176, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1176 : ∀ b ∈ bds_1176, canon b.1 g_1176 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1176, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1176 : Nat → Nat × Nat := unpackForestF packedNum_266 9 11
set_option maxRecDepth 10000 in
def l_1176 : Nat → Nat → Option Nat := unpackLinksF packedNum_270 packedNum_278 15 5 11 9 6
set_option maxHeartbeats 0 in
theorem rc_1176 : dagCheckRootsF m_1176 g_1176 bds_1176 (dagRefF 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176 0) s_1176 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_0 : treeBlockF 0 16 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_1 : treeBlockF 16 32 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_2 : treeBlockF 32 48 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_3 : treeBlockF 48 64 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_4 : treeBlockF 64 80 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_5 : treeBlockF 80 96 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_6 : treeBlockF 96 112 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_7 : treeBlockF 112 128 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_8 : treeBlockF 128 144 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_9 : treeBlockF 144 160 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_10 : treeBlockF 160 176 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_11 : treeBlockF 176 192 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_12 : treeBlockF 192 208 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_13 : treeBlockF 208 224 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_14 : treeBlockF 224 240 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_15 : treeBlockF 240 256 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_16 : treeBlockF 256 272 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_17 : treeBlockF 272 288 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_18 : treeBlockF 288 304 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_19 : treeBlockF 304 320 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_20 : treeBlockF 320 336 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_21 : treeBlockF 336 352 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_22 : treeBlockF 352 368 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_23 : treeBlockF 368 384 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_24 : treeBlockF 384 400 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1176_25 : treeBlockF 400 405 (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) = true := by decide +kernel
theorem nj_1176_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1176_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1176_1 h1 h2)
theorem nj_1176_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_1 (fun _ h1 h2 => treeBlockF_at nb_1176_2 h1 h2)
theorem nj_1176_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_2 (fun _ h1 h2 => treeBlockF_at nb_1176_3 h1 h2)
theorem nj_1176_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_3 (fun _ h1 h2 => treeBlockF_at nb_1176_4 h1 h2)
theorem nj_1176_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_4 (fun _ h1 h2 => treeBlockF_at nb_1176_5 h1 h2)
theorem nj_1176_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_5 (fun _ h1 h2 => treeBlockF_at nb_1176_6 h1 h2)
theorem nj_1176_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_6 (fun _ h1 h2 => treeBlockF_at nb_1176_7 h1 h2)
theorem nj_1176_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_7 (fun _ h1 h2 => treeBlockF_at nb_1176_8 h1 h2)
theorem nj_1176_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_8 (fun _ h1 h2 => treeBlockF_at nb_1176_9 h1 h2)
theorem nj_1176_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_9 (fun _ h1 h2 => treeBlockF_at nb_1176_10 h1 h2)
theorem nj_1176_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_10 (fun _ h1 h2 => treeBlockF_at nb_1176_11 h1 h2)
theorem nj_1176_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_11 (fun _ h1 h2 => treeBlockF_at nb_1176_12 h1 h2)
theorem nj_1176_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_12 (fun _ h1 h2 => treeBlockF_at nb_1176_13 h1 h2)
theorem nj_1176_14 : ∀ k, 0 ≤ k → k < 240 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_13 (fun _ h1 h2 => treeBlockF_at nb_1176_14 h1 h2)
theorem nj_1176_15 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_14 (fun _ h1 h2 => treeBlockF_at nb_1176_15 h1 h2)
theorem nj_1176_16 : ∀ k, 0 ≤ k → k < 272 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_15 (fun _ h1 h2 => treeBlockF_at nb_1176_16 h1 h2)
theorem nj_1176_17 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_16 (fun _ h1 h2 => treeBlockF_at nb_1176_17 h1 h2)
theorem nj_1176_18 : ∀ k, 0 ≤ k → k < 304 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_17 (fun _ h1 h2 => treeBlockF_at nb_1176_18 h1 h2)
theorem nj_1176_19 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_18 (fun _ h1 h2 => treeBlockF_at nb_1176_19 h1 h2)
theorem nj_1176_20 : ∀ k, 0 ≤ k → k < 336 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_19 (fun _ h1 h2 => treeBlockF_at nb_1176_20 h1 h2)
theorem nj_1176_21 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_20 (fun _ h1 h2 => treeBlockF_at nb_1176_21 h1 h2)
theorem nj_1176_22 : ∀ k, 0 ≤ k → k < 368 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_21 (fun _ h1 h2 => treeBlockF_at nb_1176_22 h1 h2)
theorem nj_1176_23 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_22 (fun _ h1 h2 => treeBlockF_at nb_1176_23 h1 h2)
theorem nj_1176_24 : ∀ k, 0 ≤ k → k < 400 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_23 (fun _ h1 h2 => treeBlockF_at nb_1176_24 h1 h2)
theorem nj_1176_25 : ∀ k, 0 ≤ k → k < 405 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := block_join nj_1176_24 (fun _ h1 h2 => treeBlockF_at nb_1176_25 h1 h2)
theorem nc_1176 : ∀ k, 0 ≤ k → k < 405 → (dagCheckNodeF m_1176 g_1176 bds_1176 405 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := nj_1176_25
theorem lb_1176 : LowerBin m_1176 s_1176 g_1176 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1176 sub_1176 gl_1176 rc_1176 nc_1176

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_1176

def wg : List Gate := [⟨.or, [1, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [9, 16]⟩, ⟨.not, [17]⟩]
def witness : Circuit := ⟨wg, 18⟩
theorem witness_fan : FanInTwo witness := by simp [FanInTwo, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = targetTable.testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.V_meta_95624__k12

theorem PEqualNP.Outside.V_meta_95624__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7087918037002300808642389589177612151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7087918037002300808642389589177612151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_95624__k12.witness, PEqualNP.Outside.V_meta_95624__k12.witness_fan, by decide +kernel, PEqualNP.Outside.V_meta_95624__k12.witness_eval⟩
  · exact PEqualNP.Outside.V_meta_95624__k12.size_from_lowerBin_not PEqualNP.Outside.V_meta_95624__k12.targetTable 11 PEqualNP.Outside.V_meta_95624__k12.root_lb (by decide +kernel) (by decide +kernel)
