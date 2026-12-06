import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97288__k12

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
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55577777, 0x5573777, 0x5573777, 0x5571557])
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003000, 0x30003000, 0x30003000, 0x30003000])
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10001000, 0x10001000, 0x10001000, 0x10001000])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000, 0x3000, 0x3000, 0x3000])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003000, 0x0, 0x30003000])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003000, 0x30003000])
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10003000, 0x3000, 0x3000, 0x1000])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc209800f, 0xf0836105, 0x9c211841, 0x2f085610, 0xdc21984, 0x43f08761, 0x149c2918, 0x852f0a56, 0x614dc299, 0x9853f0a7, 0x7618dc31, 0x92063f0c, 0x9841104, 0xaa615442, 0x30586090, 0xc261844, 0x3a7874c, 0x10fa41f4, 0x2c6048a5, 0x4e1a9a30, 0x8187028d, 0xe531ca23, 0x3c3c7860, 0x8fd21fa0, 0xc5014948, 0x7150d280, 0x145824a8, 0x2516492c, 0xe265c40b, 0xba997502])
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21038001, 0x23623413, 0x4643e43a, 0xe14e04e0, 0x25225014, 0x6245a456, 0xa16a06a0, 0x26e26c16, 0x7e476472, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x860])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0xc1b0817, 0x1423101f, 0x1c2b1827, 0x2433202f, 0x2c3b2837, 0x3523303f, 0x3d2b3927, 0x4533412f, 0x4d3b4937, 0x5633513f, 0x5e3b5a37, 0x6524623f, 0x68446410, 0x71446c4c, 0x7824754c, 0x80447c2c, 0x8930844c, 0x93408d3c, 0x99449748, 0x9c249830, 0xa534a02c, 0xac14a938, 0xb544b018, 0xbc30b94c, 0xc740c03c, 0xce44cb48, 0xd014cd30, 0xd834d418, 0xe024dc38, 0xe924e428, 0xf040ed28, 0xf940f44c, 0xfd4c])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300, 0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11001100, 0x11001100, 0x11001100, 0x11001100])
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000300, 0x3000300, 0x3000300, 0x3000300])
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3300, 0x3300, 0x3300, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11003300, 0x1003300, 0x1003300, 0x1001100])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030, 0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10101010, 0x10101010, 0x10101010, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300030, 0x300030, 0x300030, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030, 0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x0, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10103030, 0x103030, 0x103030, 0x101010])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x11110000])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3030000])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x1130000])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x1133333])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x11110000])
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x3030000])
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x1130000])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x1131113])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x11110000, 0x11110000])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3030000, 0x3030000])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x330000, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x1130000, 0x1130000])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x11001100, 0x11001100])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3000300, 0x3000300])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3300, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x1003300, 0x1001100])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x10101010, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x300030, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x103030, 0x101010])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33333333, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x1133333, 0x1131113])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1cc6e01f, 0x74732799, 0xe3d70e9e, 0xb2])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x862c0681, 0x408101cb])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1cc6e01f, 0x347727a9, 0xe6d72e9f, 0xf2])
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11110000])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030000])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1130000])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1133333])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33330000, 0x0, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11110000, 0x0, 0x11110000])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030000, 0x0, 0x3030000])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330000, 0x0, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1130000, 0x0, 0x1130000])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33003300, 0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11001100, 0x0, 0x11001100])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3000300, 0x0, 0x3000300])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3300, 0x0, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1003300, 0x0, 0x1001100])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x30303030, 0x0, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10101010, 0x0, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x300030, 0x0, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030, 0x0, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x103030, 0x0, 0x101010])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11111111, 0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030303, 0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330033, 0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3333, 0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1133333, 0x0, 0x1131113])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11133333, 0x1133333])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11133333, 0x0, 0x1133333])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11110000, 0x11110000])
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030000, 0x3030000])
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330000, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11130000, 0x1130000])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000, 0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11110000, 0x11110000, 0x11110000, 0x11110000])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030000, 0x3030000, 0x3030000, 0x3030000])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330000, 0x330000, 0x330000, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x0, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11130000, 0x1130000, 0x1130000, 0x1130000])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11110000, 0x0, 0x11110000])
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030000, 0x0, 0x3030000])
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330000, 0x0, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11130000, 0x0, 0x1130000])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111, 0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x3030303, 0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x330033, 0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333, 0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11133333, 0x1133333, 0x1133333, 0x1131113])
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2e0003f, 0x80209c01, 0x83700417, 0xc0108e00, 0x42f80215, 0xe0092700, 0x24dc0125, 0x7004a380, 0x12be0095, 0xd8028dc0, 0xa470051, 0x4c014960, 0x52b8029, 0xbe00a5b0, 0x2d5c014, 0x57005af8, 0x18be00c, 0x3780519c, 0x156700a, 0x4f002ade, 0xda5006, 0x6c401b5a, 0x806da803, 0xc6f00e33, 0xc03ace01, 0x1230075b, 0xc0225601, 0x89b8044c, 0xf0123380, 0x4ace0246, 0x10095bc0, 0x2c6a0163, 0xa806ac40, 0x1dab80d5, 0xda03b5f0, 0xf15c076, 0x6d01e2f8, 0x82a803c, 0xb3810d54, 0x436f021, 0x19c088aa, 0x2237811, 0x6940483c, 0x12d6809, 0xb6a025b1, 0xc098ce04, 0x6b38131b, 0xc04d6f02, 0x49580a48, 0xe0293301, 0xa8ce0526, 0x38151bc0, 0x556f02ab, 0xa80b8c40, 0x32b10171, 0xae0656a0, 0x1ad7c0d6, 0x57035b68, 0xd8be06c, 0x2a01b1b4, 0x7355038, 0xdbc0e6ce, 0x3a2a81c, 0x8de07467])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x81e9980e, 0xa6a03d33, 0x80f4de07, 0xe3101ed9, 0xc07c6303, 0xf19c0f8c, 0xb03e3501, 0xf8dc07c6, 0xa01f1bc0, 0x82660412, 0x98104dc0, 0x4533020d, 0xd408a670, 0x229bc114, 0x62046330, 0x11ac608d, 0xb3823598, 0x8d6a046, 0x5b811ad6, 0x46b7823, 0x4cc09244, 0x249b812, 0x824049b3, 0x1324809, 0xd2302691, 0xc09a5404, 0x69b8134a, 0x704db302, 0x38de09c6, 0x782759c1, 0xa06204eb, 0xb8140d80, 0x50b10281, 0xdc0a16c0, 0x28978142, 0x570512f8, 0x146be0a3, 0xb6828d9c, 0xa36f051, 0x17c148ae, 0x5233829, 0x8de0a46d, 0x2a91814, 0xa660552b, 0xc156dc0a, 0x63782b19, 0xe0ad6705, 0xcd5415ad, 0xf059ab82, 0x66ce0b35, 0xa82cdbc1, 0xb45705a2, 0x9c168be0, 0x5a3782d1, 0xde0b8670, 0x2e59c170, 0x6305cb78, 0x174ce0ba, 0x3682e9ac, 0xba6f05d, 0x1b0176bc, 0x5e3702f, 0xbe0c057, 0x83055c18])
set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x253060af, 0xc184aa0c, 0x12d83095, 0xe0c25f06, 0x21bc190c, 0xf064b383, 0x94c60c96, 0x583299c1, 0xca6d0653, 0xb0194de0, 0x65b7032d, 0xae0cc5e0, 0x3417c1a0, 0x5f068ab8, 0x1a4a60d1, 0x2b834954, 0xd25b069, 0x5f01a4be, 0x763e037, 0x6be0fb57, 0x83f15c1f, 0x26607e2f, 0x8204dc10, 0x53704299, 0xc1124608, 0x6918224a, 0xc08d2b04, 0x68f81257, 0x1050d982, 0x44660a23, 0xb8288d41, 0xa6330511, 0xcc14d620, 0x535a829a, 0x6d0a6b70, 0x2a8da153, 0x2a856d54, 0x1627c0ae, 0x9902caf8, 0xb93e05a, 0x4c81747c, 0x68db02f, 0xb7c0d23e, 0xc378d81b, 0x92787491, 0xe1d3470e, 0x6d783a69, 0xe0f23e07, 0xf6f81f45, 0xf882d5c3, 0xc57105a, 0x98418be2, 0x9370849, 0xdc21a661, 0x88918434, 0x461112b0, 0x454ac22a, 0x3e08d5f0, 0x25366122, 0x1984a8c4, 0x12a35095, 0x8cc2546e, 0x975884b, 0xd6a12eb3])
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44badc25, 0x236898db, 0xa26b5513, 0xc9f04d8a, 0x413abe09, 0x4f827a6, 0x20a11f05, 0xb36c1453, 0xf0568f82, 0x66360b2d, 0xbe2e2571, 0xb8d5c5c4, 0x5e171af8, 0x5e8f82eb, 0xbe0c1178, 0x31862185, 0x588630dc, 0x18cb70c6, 0x4dc31a56, 0xc6d4463, 0xb5918da9, 0x636bc31, 0x2300c8df, 0x83246819, 0xa938648f, 0x6195330c, 0x58c432b6, 0x20cb1b86, 0x3464199b, 0xe0668e03, 0x9d310cd1, 0xa233a6e1, 0xced48676, 0x5e19dac8, 0x676c433b, 0x1b0cf1b8, 0x3403a1a0, 0x4e86826c, 0x1a1a28d0, 0x6aa34354, 0xd0db468, 0xb641a5ae, 0x869ae834, 0x8370d418, 0xc351621a, 0x49b46a2d, 0xe1a9370d, 0xa8d83536, 0x70d51b86, 0x5a7c1aab, 0x706baf83, 0xb6be0dad, 0xac372551, 0xdcd586e4, 0x561bd320, 0x708a6382, 0x2d8e115c, 0x3845f1c2, 0x188724ac, 0x1ccb10e6, 0xc439a6e, 0xe81b874, 0x16e1d0b1, 0x8746ac3a])
set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2288e8db, 0x23a4521d, 0x9178748b, 0x1d63e0e, 0x5ad03ad6, 0xf0eb5f07, 0xb2661d92, 0x88768cc3, 0xdab70ed5, 0xc83bc641, 0xef5c077a, 0x621debc0, 0x784dc3c2, 0x288f0db8, 0x3c4521e2, 0x178788b2, 0x1e2310f1, 0x943c846, 0xf251879, 0xb441e4a5, 0x47968c3c, 0x6368f315, 0x83d3441e, 0x59d07a8d, 0xe1ec310f, 0xb2c43d86, 0x68f65b87, 0xda6e1ed3, 0xb87b6d83, 0xee370f6d, 0xf83dd6e1, 0xf8df07c4, 0x7c1fa360, 0x7f4aa3f6, 0x2b0fe958, 0x402641fe, 0xd4c814ac, 0x205ab902, 0x6be40b5b, 0x10695881, 0x16221031, 0xc844dc42, 0x5af90ad5, 0xe42c5721, 0xcd5c858b, 0x7219af90, 0x68be4345, 0x390e9588, 0x3b4b21da, 0x5c876be4, 0x1e2f90f1, 0xdc442662, 0x12958886, 0x4f225a39, 0x896ae44b, 0x2f912d7c, 0x45266226, 0x9588a8dc, 0x22daa916, 0xc445c55, 0x1185888c, 0x26e23136, 0x8d4f846, 0x9b211b5f])
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x847a7c23, 0xd908f8f, 0xe244b112, 0x14bc4896, 0x29229b49, 0x8b6d245b, 0xb4918ca4, 0x49239231, 0x8e4924f2, 0x24d3c926, 0x6c24c311, 0x930dc498, 0x32926538, 0x49a6d24d, 0xdb4936ca, 0x2512f126, 0x6ca4a26d, 0x928db494, 0x46d25232, 0xc9548e4a, 0x5a392a93, 0xc4ab4f25, 0xc9949629, 0x52593692, 0x66da4b36, 0x292e9149, 0xca7c25da, 0xf0996d84, 0x6abe1331, 0xf84dc7c2, 0x3cdf09e4, 0x7c27a361, 0xa06f84fd, 0x33146d98, 0x52862292, 0xdb4a52c4, 0x2963694a, 0x6aa53256, 0x14d154a6, 0xd7c29dbe, 0xa84c853, 0x63e152df, 0xc552642a, 0x71b0ab6b, 0xc2ae3715, 0xd4a85647, 0xe15d1f0a, 0x836c2bab, 0x78b06dc5, 0xc5be1611, 0xf8592542, 0x675f0b36, 0x7c2d6361, 0xb68f85ac, 0x3e16f1b0, 0x5c47c2de, 0x5f0b96e8, 0x2e83e173, 0x8d85d17c, 0x1751f0ba, 0xa542eabe, 0xbb4c85d, 0xebe176df, 0xa5ec7c2e])
set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcdb8be48, 0xf2fc2397, 0xf28e5f84, 0x197e53cb, 0xfa472fd2, 0x3cbf4965, 0x1a717e9, 0xa8611543, 0x8a090c40, 0x54314921, 0xc54f862a, 0x2918ad90, 0x6305e318, 0x578c62a4, 0x31c3618c, 0x6d86396c, 0x1935f0c8, 0x37c329b6, 0xcb6f865, 0x1be198db, 0x866b7c33, 0xd1f0ce6e, 0xc33c3e19, 0xf6d86797, 0xe19edf0c, 0x824433eb, 0xf0d04c86, 0x423e1a0d, 0xae6937c3, 0xa617cd30, 0x5f34cab9, 0xd34a6699, 0x2d9a695c, 0x69a5f34d, 0xd78d469c, 0x355229a8, 0xa86b954, 0x1b4090d9, 0x24436892, 0xda4f86d, 0xc291b4d9, 0x46d85e36, 0x6578db2a, 0xc370361b, 0xd6d86e16, 0x61bd5f0d, 0x1b6c3863, 0xb0f06a87, 0xd5a21e31, 0xd87b36c3, 0xf8db0fb8, 0x6c41db61, 0xf8d884a, 0xaa222db1, 0x8fc6c479, 0xdb123688, 0x4a636248, 0x6d89536c, 0x26e9b135, 0x26c51122, 0x14e6a8a2, 0x9aa2a31b, 0x8abb4455, 0x51b1576d])
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4570122b, 0xd6a8ae25, 0xa2bc9515, 0x35457da, 0xb16169cb, 0x9e362ccd, 0xd8b406c5, 0xd31b1686, 0x545a9b62, 0x790a4b9b, 0xa22f2549, 0xbdb6c5e9, 0x8d17d4a8, 0x625b6312, 0x6d8c9b44, 0x336d8196, 0xb44671a2, 0x19d8d8ce, 0x51a3420d, 0x8d134468, 0x8d11a346, 0x4695a4b4, 0xb8d8d335, 0x6358db1a, 0x6a6c6b43, 0xb1ae6d8d, 0xe1a235e9, 0xa4df0526, 0x7ed51be2, 0x54702363, 0xc78d8e12, 0x36392db1, 0xe6b6c72e, 0x549cf0a4, 0x7492a39e, 0x4a8e9b6c, 0x3ae149d4, 0x46c75ca9, 0x1db4a8ed, 0x2363b895, 0x8f0b6c78, 0x69b1e24d, 0x2790293c, 0xc4d8f215, 0x63e01b1e, 0x906c7c23, 0xb1f26d8f, 0xd9363e8d, 0xd8fe36c7, 0x45b1fe4, 0x6c80a364, 0x46d9021, 0x3640cdb2, 0x5b6c821, 0xdb20d4d9, 0x8413641e, 0x6d91146c, 0x47c9b223, 0xb5c901ae, 0x2428d920, 0x12249095, 0x92885c94, 0x2952512b, 0xc96d2e4b])
set_option maxRecDepth 10000 in
def packedNum_160 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x36a92e85, 0xe4d49b26, 0x6a5c9b12, 0x926ead93, 0xe9224e89, 0xd93d86c9, 0xa9527b2, 0x5ca1d2e5, 0x8f689448, 0x2])
set_option maxRecDepth 10000 in
def packedNum_161 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_152, packedNum_153, packedNum_154, packedNum_155, packedNum_156, packedNum_157, packedNum_158, packedNum_159, packedNum_160])
set_option maxRecDepth 10000 in
def packedNum_162 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x390001, 0x3c90344, 0x5e204e8, 0x6660622, 0x8090727, 0xa220928, 0xaa60a62, 0xc4d0b67, 0xe6d0de4, 0x108c1004, 0x15ca121e, 0x199c1714, 0x203c1d19, 0x26c123b9, 0x26e126e0, 0x27042700, 0x27c22782, 0x28422802, 0x28c12882, 0x292128e2, 0x29e52945, 0x2b042a84, 0x2c022b84, 0x2cc22c44, 0x2d002d00, 0x2d002d00, 0x2d402d02, 0x2d622d41, 0x2da12da0, 0x2e412dc4, 0x2ea22e62, 0x2f022ee1, 0x2f842f42, 0x30423002, 0x30c23082, 0x31413102, 0x31a13162, 0x326531c5, 0x33843304, 0x34823404, 0x354234c4, 0x35803580, 0x35803580, 0x35c03582, 0x35e235c1, 0x36213620, 0x36c13644, 0x372236e2, 0x37823761, 0x380b37c2, 0x39e53964, 0x3b2b3a85, 0x3e663c8f, 0x40863f2b, 0x41c54144, 0x43654268, 0x44a04405, 0x44e544a2, 0x46e4458b, 0x48054765, 0x4a0f48ab, 0x4cab4be6, 0x4ec44e06, 0x4fe84f45])
set_option maxRecDepth 10000 in
def packedNum_163 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x518550e5, 0x52225220, 0x53045265, 0x54085384, 0x55885504, 0x57065684, 0x58e657c9, 0x5a6659a6, 0x5bee5b26, 0x5e2b5da4, 0x61445f8e, 0x632861cb, 0x64266420, 0x656864e4, 0x66e76664, 0x688467c6, 0x6a046908, 0x6b626a87, 0x6bea6ba2, 0x6e056d27, 0x6ee56ea2, 0x6fc86f82, 0x712470c3, 0x720271a3, 0x73437248, 0x742373a4, 0x74c37482, 0x75437521, 0x75c575a1, 0x77667668, 0x78a57824, 0x79b57943, 0x7dc07c4c, 0x7e007dc2, 0x7e477e02, 0x80457f29, 0x812580e2, 0x822181c3, 0x82a18243, 0x836882c5, 0x85248466, 0x865585a5, 0x8a6388ec, 0x8ac28ac0, 0x8b028b00, 0x8c298b47, 0x8de28d45, 0x8ec08e25, 0x8ec18ec0, 0x8ee18ee0, 0x8f008f00, 0x8f008f00, 0x8f008f00, 0x8f008f00, 0x8f018f00, 0x8f408f21, 0x8f618f41, 0x8f808f80, 0x8f818f80, 0x8fc08fa1, 0x8fc08fc0, 0x8fc18fc0, 0x90008fe1, 0x90009000])
set_option maxRecDepth 10000 in
def packedNum_164 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x90009000, 0x90009000, 0x90009000, 0x90019000, 0x90219020, 0x90409040, 0x90609041, 0x90819061, 0x90a190a0, 0x90c090c0, 0x90c090c0, 0x90c090c0, 0x90c090c0, 0x90c190c0, 0x910090e1, 0x91219101, 0x91409140, 0x91419140, 0x91809161, 0x91809180, 0x91819180, 0x91c091a1, 0x91c091c0, 0x91c091c0, 0x91c091c0, 0x91c091c0, 0x91c191c0, 0x91e191e0, 0x92009200, 0x92209201, 0x92409221, 0x92409240, 0x92409240, 0x92409240, 0x92809242, 0x92809280, 0x92809280, 0x92809280, 0x92809280, 0x92a19281, 0x92c192c0, 0x92e092e0, 0x92e092e0, 0x930292e1, 0x93409340, 0x93619341, 0x93c19382, 0x942193e2, 0x94649441, 0x95a094e6, 0x95a195a0, 0x95e195c1, 0x96419602, 0x96a09662, 0x96a096a0, 0x96a496a0, 0x97209720, 0x97219720, 0x97609741, 0x97609760, 0x97629760, 0x97c197a1, 0x97e197e0, 0x98019800])
set_option maxRecDepth 10000 in
def packedNum_165 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x98409821, 0x98409840, 0x98409840, 0x98409840, 0x98429840, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98819880, 0x98c098a1, 0x98e098c1, 0x98e098e0, 0x98e198e0, 0x99229901, 0x99609960, 0x99829961, 0x99e299c1, 0x9a449a21, 0x9b819ac6, 0x9ba19ba0, 0x9bc19bc0, 0x9c029be1, 0x9c629c41, 0x9ca09ca0, 0x9ca49ca0, 0x9d209d20, 0x9d209d20, 0x9d419d21, 0x9d609d60, 0x9d609d60, 0x9da19d62, 0x9de09dc1, 0x9e009de1, 0x9e219e01, 0x9e419e40, 0x9e619e60, 0x9e819e80, 0x9ea19ea0, 0x9ec29ec0, 0x9f009f00, 0x9f219f01, 0x9f609f41, 0x9f829f61, 0x9fc09fc0, 0x9fe19fc1, 0xa020a001, 0xa040a021, 0xa061a041, 0xa0e3a083, 0xa182a142, 0xa1e4a1c1, 0xa2c1a263, 0xa363a2e4, 0xa3e0a3c1, 0xa3e0a3e0, 0xa420a3e2, 0xa460a422, 0xa480a461, 0xa4a0a481, 0xa4a0a4a0, 0xa4a0a4a0, 0xa4c0a4a1, 0xa4e0a4c1])
set_option maxRecDepth 10000 in
def packedNum_166 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa4e0a4e0, 0xa520a4e2, 0xa560a522, 0xa580a561, 0xa5a0a581, 0xa5a1a5a0, 0xa5c1a5c0, 0xa5e1a5e0, 0xa620a601, 0xa622a620, 0xa664a660, 0xa6e2a6e0, 0xa720a720, 0xa7a0a724, 0xa7a0a7a0, 0xa7a0a7a0, 0xa7a0a7a0, 0xa7c1a7a1, 0xa7e0a7e0, 0xa7e0a7e0, 0xa7e0a7e0, 0xa7e2a7e0, 0xa821a820, 0xa840a840, 0xa842a840, 0xa880a880, 0xa8a0a881, 0xa8a0a8a0, 0xa8a0a8a0, 0xa8a0a8a0, 0xa8a0a8a0, 0xa8c1a8a1, 0xa901a8e1, 0xa980a923, 0xa980a980, 0xa981a980, 0xa9c0a9a1, 0xa9c0a9c0, 0xa9c0a9c0, 0xa9c0a9c0, 0xa9e2a9c1, 0xaa20aa20, 0xaa20aa20, 0xaa20aa20, 0xaa21aa20, 0xaa43aa40, 0xaaa1aaa0, 0xaac1aac0, 0xaae0aae0, 0xab01aae1, 0xab20ab20, 0xab20ab20, 0xab20ab20, 0xab41ab21, 0xab81ab61, 0xac00aba3, 0xac00ac00, 0xac01ac00, 0xac40ac21, 0xac40ac40, 0xac40ac40, 0xac62ac41, 0xaca0aca0, 0xaca0aca0])
set_option maxRecDepth 10000 in
def packedNum_167 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaca0aca0, 0xaca0aca0, 0xaca1aca0, 0xacc3acc0, 0xad21ad20, 0xad41ad40, 0xad60ad60, 0xad81ad61, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0])
set_option maxRecDepth 10000 in
def packedNum_168 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0])
set_option maxRecDepth 10000 in
def packedNum_169 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_162, packedNum_163, packedNum_164, packedNum_165, packedNum_166, packedNum_167, packedNum_168])
set_option maxRecDepth 10000 in
def packedNum_170 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2e0003f, 0x80409c01, 0x3700c17, 0xc0508e02, 0xc2f80c15, 0xe0412701, 0x44dc0925, 0x702ca381, 0xd2be0615, 0xd81c8dc0, 0x824703d1, 0x4c114960, 0x4d2b8249, 0xbe0a25b0, 0x2cd5c154, 0x5705daf8, 0x198be0c4, 0x3783519c, 0xe56706e, 0x4f01dade, 0x7da503c, 0x6c41035a, 0x844da821, 0x46f08e33, 0xc25ace12, 0xd2304d5b, 0xc1425609, 0x49b8294c, 0xf0ae3385, 0xdace1646, 0x105d5bc2, 0x846a0be3, 0xa831ac41, 0xcdab8655, 0xda1a35f0, 0x6d15c356, 0x6d0de2f8, 0x392a81c4, 0xb3874d54, 0x1e36f0ed, 0x19c3d8aa, 0xfe3787d, 0x6942003c, 0x84d6841, 0x36a10db1, 0xc458ce22, 0xeb388d1b, 0xc2456f11, 0x49584948, 0xe12d3309, 0xd8ce2626, 0x389d1bc4, 0x856f13eb, 0xa8518c42, 0x4eb10a51, 0xae2a56a1, 0xacd7c556, 0x5715db68, 0x598be2c4, 0x2a0b51b4, 0x2e35516c, 0xdbc5d6ce, 0x17e2a8bc, 0x8de30467])
set_option maxRecDepth 10000 in
def packedNum_171 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8c499861, 0x26a18d33, 0x8654de32, 0xe310ccd9, 0xc3446319, 0x519c698c, 0xb1ae350d, 0xd8dc3646, 0xa0dd1bc6, 0x82661bd2, 0x98714dc3, 0xcd330e4d, 0xd43a2671, 0xec9bc754, 0x621de330, 0x79ac63c5, 0xb38f5598, 0x3e56a1ee, 0x5b87dad6, 0x1feb78fd, 0x4cc40244, 0x1049b881, 0x2420db3, 0x8524842, 0xd2310c91, 0xc4425421, 0x49b8894a, 0x722db311, 0xd8de4646, 0x791d59c8, 0x806223eb, 0xb8910d84, 0x4cb11241, 0xdc4a16c2, 0xc48d8952, 0x3a18d1b8, 0x7348c392, 0x250e891c, 0x45a5220d, 0x97c964bc, 0x2293692e, 0x4de4b26e, 0x930d5c97, 0xb65265af, 0x49a6ce34, 0x1b7936db, 0xe4ec5727, 0x51949e8b, 0xd27e338f, 0x18de5046, 0xb144918a, 0x226628d2, 0x586468c5, 0x95b70ead, 0xde534672, 0x5159ca78, 0x372a6b79, 0x7648e32a, 0x2b148954, 0x4ba57259, 0x99c964cc, 0x2953512e, 0x6ae55355, 0x8dad74ab])
set_option maxRecDepth 10000 in
def packedNum_172 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb672b1af, 0x4ae6de56, 0x22b95f15, 0xe3f45d2c, 0x519cb18b, 0x72ce3796, 0x304e0d01, 0xb8560bc2, 0xd85f0cc2, 0xbcb40ce1, 0x149396a1, 0xae2692f1, 0xba57c552, 0x6f2d8b38, 0x6646a5b9, 0x2b91894c, 0x5325b261, 0x98cad4be, 0x1a532970, 0x4d65ca67, 0x9769b4ba, 0xb5e2f137, 0xbd6dc5e, 0xe3717d1b, 0xe0d8172f, 0x80bc2404, 0xf3002b85, 0x40ce6085, 0x38781bc3, 0x712f1189, 0x7cc22ae2, 0x58b39865, 0xa62f16f1, 0x8a954c44, 0x5b3192b9, 0x6d4ba63a, 0x3199097c, 0x4ca67235, 0x9bca74d6, 0x2f5ab15c, 0x2e5eb66, 0x84a09c1c, 0x570b417, 0xc3e0be1b, 0x83799219, 0xe2392732, 0x55c4f25, 0x7180af8b, 0xc2de6596, 0x98ee914c, 0xea572392, 0x7ca84b64, 0x35319649, 0xce3d2653, 0x9e9acce4, 0x6f341369, 0xd26d868a, 0x2f1a6db8, 0x6a46e352, 0x9c1d02e, 0xb81784c, 0xbe6a857, 0x86e19cd6, 0x1270fc37])
set_option maxRecDepth 10000 in
def packedNum_173 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc5025e24, 0xaf9ae55, 0xe2c96736, 0x294c612d, 0x73692a9b, 0xc4b66da5, 0xf8fc974d, 0x7a633752, 0xac9e4ce4, 0xcd379529, 0xcc6a4562, 0xbd5f0d48, 0x5737e3e1, 0xe16be703, 0x2f9c515c, 0x7226638e, 0x998e54dc, 0x39d371cc, 0x4ac74246, 0x1d4918e9, 0x13c3ad2b, 0xecaf870, 0x89e1c24f, 0x876c7c38, 0xcd98e327, 0x63be311d, 0x18d47846, 0x31e51b8f, 0xa5623ce3, 0xa8f5acc7, 0xdeb71ed5, 0xda783653, 0xeb194f86, 0x553e6369, 0xf26ba7d3, 0x2e9f7154, 0x772443de, 0x9f0f04e8, 0x3f6be1f8, 0x4d87f264, 0x1e6950f2, 0xa7c3d53a, 0x1008f87f, 0xd3620299, 0x88136c3d, 0x4d99038f, 0xc411be20, 0x58cc82c6, 0x7a0c91d0, 0x434741d2, 0x790969e8, 0x18aa214d, 0xc885c7c4, 0x14d91072, 0x544322f2, 0xd6f8841, 0x32212591, 0x87357432, 0x15d0f6be, 0x4462fa21, 0x4dc89266, 0x22899913, 0x24645537, 0x9174ac8b])
set_option maxRecDepth 10000 in
def packedNum_174 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x52b23091, 0x88703c46, 0xe0f11aaf, 0xc4401e21, 0x10788dc7, 0x1238d991, 0xf4664763, 0xb91f8d48, 0x86332411, 0xcc915624, 0x495a923a, 0x65496b72, 0x266da8f3, 0x36a47195, 0x9435549e, 0x155206ba, 0x4962ea53, 0x4e88e244, 0x2549f11e, 0x2644aebe, 0x1204d896, 0xd3a24295, 0x896a7c48, 0xe9912e8f, 0xc4953625, 0x18f89836, 0xe260d993, 0x9c6c4c9b, 0x5d338cc9, 0xd52fa689, 0xbe9b3574, 0x70d79376, 0x7c4d02a2, 0x350c89cc, 0x2f270d91, 0x9b0544ea, 0x1913b6f8, 0x4ea3226e, 0xdc9e062, 0x27c5893d, 0x2564fcb7, 0x5414dca0, 0xda9284d4, 0xca235950, 0xadb9456b, 0x519be28, 0x88d0a3c6, 0x72931f14, 0x5a665292, 0x894c6cca, 0x3a3729b1, 0xc8a5a645, 0xa11914f6, 0x78546382, 0x404aca94, 0x31298969, 0xaa26e54d, 0xd49556a2, 0x55dacaac, 0x6c4ac35e, 0x2b0db959, 0x83656a37, 0x95c074ad, 0x89d2ba4d])
set_option maxRecDepth 10000 in
def packedNum_175 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa6a3a57, 0x6999474c, 0xd5353528, 0xf68aa8a6, 0xaac0d515, 0x136d585a, 0x99496dcb, 0x93a2ad1, 0xc8b1b5c5, 0xab1d1646, 0x7c596ba2, 0x660c4b15, 0xb12ce1b9, 0xb496e5a0, 0x9b96a4da, 0x5b1b72d6, 0x8dcb6c6c, 0x2c75b56e, 0x27c5beb7, 0x1466f8b8, 0xe342cb18, 0x8a4c7c5b, 0x99571af, 0x554936a9, 0x6ccb7b6, 0xe2889d15, 0xbc745c9a, 0xf16fae8a, 0xd12aae75, 0xccbaa565, 0x9c9a9454, 0x665d9ab2, 0x62adaac3, 0x322e55b9, 0xa7b645dd, 0x1c1508c8, 0x5ce3c2c5, 0x8a6bc256, 0xaf515d79, 0x45f5ee2d, 0x97d4acbe, 0x8312fa99, 0x8bf9625f, 0xa9797848, 0x2601372f, 0x20dcc086, 0x73065898, 0x2b56610b, 0x45866dcc, 0x222930f1, 0xbcc4c596, 0x151b98a8, 0x6062e3e3, 0x8dad0c65, 0x2f31d5f1, 0xc826663d, 0x589918cc, 0x64eb7325, 0x8c8c8264, 0x32b59194, 0xd7865ab8, 0x9854accb, 0x13132296, 0xccca6e66])
set_option maxRecDepth 10000 in
def packedNum_176 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x71459a6d, 0x96722933, 0xe8bccec5, 0x733f1899, 0x4667a3, 0x19a1094d, 0x8ca53445, 0xcac924a6, 0x109998c4, 0x6d649353, 0xa4688cb2, 0x2ab4ad19, 0xd3c6d69a, 0x5998e8dc, 0x61d3a339, 0x8d8d4344, 0x3375d1a9, 0xe7c6ab3a, 0x9ab0c4d3, 0x4b13581b, 0xad716e6b, 0x9b9af4d, 0xe6c5b636, 0x38dcd936, 0x73535b5b, 0xaa7c6d2b, 0xf1b66f8d, 0xaab03171, 0xf8da5686, 0x1a9958ea, 0x6565d36b, 0x958ccda4, 0x363129d1, 0xced746de, 0x9f1b4ce8, 0x6e52ab71, 0x4ccdd256, 0x3269a98a, 0x4666ee2b, 0x9a7adacf, 0x13236f5b, 0x8ca4646f, 0xf5c195ac, 0x66e2bc34, 0xe6a6dea5, 0xdb7ed5db, 0xb5f701a, 0x99c24ace, 0xc313849, 0x68e21627, 0x84979bd4, 0x57715373, 0xc76bee33, 0x2fb9115d, 0xe5357726, 0x15dcb6be, 0x7362fb99, 0x68ee7256, 0xba0d2dcf, 0xb5757da9, 0xdd16beac, 0xe2fba515, 0xcea26674, 0xadb9596c])
set_option maxRecDepth 10000 in
def packedNum_177 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6526373a, 0x768eeb25, 0xbbb0d3dd, 0xd35f765a, 0x5da68a6e, 0x6e2fb3f1, 0xccee2667, 0xbb1b99f8, 0x5663ab73, 0xde4ccef2, 0xaebbed55, 0xf0455525, 0x1898e8ba, 0x788b13c2, 0x46ce7234, 0x3ac911d4, 0x25e77123, 0x9e34d8ef, 0x8123c89b, 0x8e512471, 0x29515948, 0xc7953e3b, 0x7048f357, 0x2396491c, 0xd2547552, 0x91494d8e, 0x20123ced, 0x88e61247, 0x3e951d24, 0x7c7a13e3, 0xc9048f4c, 0x2239a491, 0xeea5474d, 0xd918e4d8, 0x7acb13d4, 0x46cf616e, 0x2fc8e93c, 0xa4a60523, 0x9e14a4e1, 0x936bda97, 0xaf6a6e7b, 0xdb5ef6c, 0xd7c632be, 0x348ef946, 0x3be893df, 0xb34f7d5a, 0xb1f70c4f, 0xe4373f01, 0x6c9e9267, 0xf4539822, 0x657e8b73, 0xfc4dafda, 0xb6bfad95, 0xf58627f9, 0x8d9f70dc, 0x5fd1d27c, 0x494c1a46, 0x3c4949c4, 0x26d7fd2f, 0x5ff4dd00, 0x9b6c02d9, 0xb01c6580, 0xa91e048d, 0x781927c0])
set_option maxRecDepth 10000 in
def packedNum_178 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x869f03b4, 0x63d818a0, 0xc86e7e03, 0xd93f24cf, 0x24a73084, 0xcb0496e8, 0x169b60a4, 0x6d831b2c, 0xed0c506b, 0xb13f41b9, 0x496e7fc, 0x9360e48b, 0x83da2a8a, 0xd8c534d, 0x40a5b1f3, 0x27c5011a, 0x2116d908, 0x3e4251f, 0x90317c7d, 0x75f1454b, 0xc7bc3042, 0x12c0fd86, 0xe4145b20, 0x636c8413, 0xf2148f8b, 0x191aa915, 0xaca4a5d5, 0x22d996c6, 0x7c7c0384, 0x22e0fe0, 0x1a4165f2, 0xa2a5c505, 0x1b16c6e8, 0x81cb63ea, 0x4f8c2a44, 0x42cdf215, 0x7c85e36, 0x2082f8fb, 0x2be31497, 0x8f886086, 0x6581fd0d, 0xc830b640, 0x96f90aa7, 0xe3671b21, 0x5a45636b, 0x598e4bac, 0x5e333671, 0xf8f90708, 0x85c1fe0, 0x44834be4, 0x8a4b8c32, 0xb33671d1, 0xa8466869, 0x59a1b8cc, 0x8703132b, 0x46d0e962, 0x3209194b, 0x26e7792f, 0x5506caef, 0x632c3cdb, 0x90fc6d65, 0x959e34a, 0x57793344, 0xe6bb10b5])
set_option maxRecDepth 10000 in
def packedNum_179 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xec451554, 0xd24464e2, 0x11504e90, 0x8dbe298d, 0xc91257c8, 0x9cdb2254, 0x7486d2a2, 0x916a8caa, 0x3e44cdf1, 0x1426489e, 0x8d5936d9, 0x8392b29e, 0x4cb10a5a, 0x452d7950, 0x46c5d9b7, 0x22b8dd15, 0x9ae41c95, 0x91647c5d, 0xa9922d4a, 0xc5d9b228, 0x86b8a8d7, 0xe45d1f15, 0x6a548beb, 0x16296c91, 0x3d2b3289, 0xcb1125a8, 0x60db1954, 0x5e8c5b74, 0xbb8dd194, 0xbe41e951, 0xddc5c8cd, 0x992344a8, 0x6ee32314, 0x6f8cb57c, 0x33d17235, 0x2548dabe, 0x2328c91a, 0xe36204df, 0x91c47c8d, 0xdf2398f, 0xc8ea3626, 0xc8f91dc7, 0xe2b29123, 0x9b445a93, 0xf23d6e8a, 0xfc3e47d5, 0xc12017c8, 0xd69b23d4, 0x6c845be2, 0x428f920c, 0x224875f2, 0x22254869, 0x9d2454c9, 0x919be2a0, 0x4ad23d7c, 0xc4696a10, 0xa6654132, 0x154468b5, 0x93c2d69d, 0x8ac36c91, 0x2916488f, 0xe56126c9, 0xe02f2536, 0x79d809cd])
set_option maxRecDepth 10000 in
def packedNum_180 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x58473f41, 0x5e4c09f2, 0x2c2fa061, 0x5e8d1274, 0x9a51d2b2, 0x57938a7c, 0x392be989, 0x23c9e90d, 0x28a4b941, 0x94e5249f, 0x8492bbcc, 0x4bf1225b, 0xc6e1962e, 0x1658e436, 0x63c2db1d, 0x930ab48d, 0x320a658f, 0x9b6474d, 0xe94da749, 0xa6dd2535, 0xa4a85524, 0xa854429a, 0x91386a92, 0x5c924ac0, 0xa8eaa449, 0x929b2584, 0x649653e2, 0x5b0a52d3, 0xa94b817a, 0x2f15e974, 0x979494bb, 0x79d312ea, 0x6cd16a6e, 0x4be1b249, 0x250980b6, 0x1754b92d, 0x132492d5, 0x930b6c5d, 0x29a1754c, 0x48a5aa4c, 0x2af8ac36, 0xe4c6db26, 0x2c7c991b, 0xb2656f88, 0x9dbe4ccd, 0xf899c7c9, 0x3e952686, 0x546bd3e3, 0x696e8cc3, 0x3e4d51f2, 0x3617c9ac, 0x9b2694c1, 0x9b5b6360, 0x8f93737c, 0x4df5f217, 0xa549c122, 0x2714c90d, 0x9be32a9d, 0xd39c7c9c, 0xc96a154a, 0x665532c4, 0x9488d826, 0xc3609d19, 0xa37c9c93])
set_option maxRecDepth 10000 in
def packedNum_181 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5d9e8d93, 0xb4139be0, 0x8e8002f3, 0x1a13d040, 0x5f9d42ba, 0x1b24f3b0, 0xa3a5c4bd, 0x9d94f4c8, 0x57e772ae, 0x7a521cf0, 0x4970b247, 0xc6a93e27, 0x2579e529, 0xe7b4b73d, 0xc32cf897, 0xb3286d98, 0x5b6662c, 0x16691acd, 0xd4cb3526, 0x6ce69a66, 0xeb4e9d13, 0xba7e6bd3, 0xfd22cfad, 0xdccf24d9, 0x5527d6, 0x544322a5, 0x3a8a9408, 0x92504091, 0x42244a0c, 0x9b1dd4a9, 0xa153e31c, 0xa543364, 0x51017a87, 0x15ea24a9, 0x98e4bb45, 0x93137497, 0xd1a26e7a, 0x61b27f8c, 0xa30b651, 0xa4b94325, 0x24ff151b, 0x6b6c6e53, 0xa1ba4c94, 0xca2a51a9, 0xf8cf4648, 0x1f1b28ea, 0x3ca41b65, 0x90279479, 0x36522d52, 0x49b44a4a, 0x1b2946d9, 0xa59b652b, 0x4d94bb6c, 0x52e55298, 0xc6ca60a2, 0x29a6d94c, 0x81e5320f, 0x94db54a6, 0xad129c8d, 0xca79b653, 0x6d94fc6, 0x6542db2a, 0x854a893, 0x12a20895])
set_option maxRecDepth 10000 in
def packedNum_182 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x91365469, 0xa952b54a, 0x4d1b2a44, 0x44a9daa5, 0xa96d9543, 0xb05551b2, 0x55824aa9, 0xd52ac4a9, 0xaac1255a, 0x6a957254, 0x560d52af, 0xa5aa8d2b, 0xab169d52, 0x1a550d5, 0x956838ab, 0xe4e2ae26, 0x4a951c55, 0x76c95834, 0x6564db2a, 0xa06cace3, 0xb2b56d95, 0xd03656d1, 0xc15bb6ca, 0x6a1b2b30, 0x6cad8b05, 0xb86a95b9, 0x29564d92, 0x5d152ae4, 0xdb2bb689, 0xaf52a578, 0x4895ca44, 0x57c8d2ba, 0x344afdb6, 0x2bf4a960, 0x9b0582db, 0x961b44b0, 0xb1b2c468, 0x4b09b658, 0x74696303, 0xa590d12c, 0x4a34b181, 0x5aca6896, 0x12d57c9, 0xad65b49b, 0x8e0d2c48, 0x34b201c5, 0xca271649, 0xaa5808e2, 0x66344b31, 0x1b2c38c9, 0xb39b659b, 0x4d96786c, 0x5a2db2d0, 0x26cb3c36, 0x2ce0c169, 0x4b05a01b, 0x96916cb4, 0xb192d368, 0x2b502959, 0x66a96a95, 0xa5af1b2d, 0xa234b612, 0xb2d54696, 0x69b65b31])
set_option maxRecDepth 10000 in
def packedNum_183 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd96dc6cb, 0xba14adc6, 0x54b78a95, 0xe06d96fa, 0x2a5c2952, 0x71052b7d, 0x1b2e32a5, 0xb952a5c9, 0x4a973254, 0x5cf1b2e6, 0xa34ba1b6, 0x2e24896e, 0x91a5d29b, 0x971a44b7, 0x614aea4d, 0xbb0a95d, 0xa2c17486, 0x25c91b2e, 0xd924b641, 0x72aa4896, 0x7d1a5c89, 0xb972a44b, 0xc0db2a44, 0x24b68125, 0xc24896e1, 0x1a5c09b2, 0x73244b85, 0x9b2bf4b9, 0xbb8365da, 0xd977c6c, 0x5e2db2f0, 0xa6cbc9b6, 0x2f46d979, 0x8b65ea9b, 0x97bc6cbd, 0x2db2f82d, 0xcbe9b65f, 0xc6d97da6, 0x65fa9b2f, 0xfa6cbf9b, 0xb2f20d97, 0xbc305f45, 0xc17a06cb, 0xf85b2f72, 0x5cbcc2e5, 0xf10a17d9, 0xa85ea172, 0x7e95cbe4, 0xdb3008d9, 0xbf92b602, 0x4a98025a, 0x5fe91afe, 0xa44c0525, 0x3024d97f, 0xdae55491, 0x98235cc0, 0x85b3030d, 0x4c163660, 0x64a98126, 0xe60e9130, 0x495cc202, 0xd30a4a98, 0x29225be8, 0xb985a5cc])
set_option maxRecDepth 10000 in
def packedNum_184 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x181730c0, 0x54c2d2a6, 0xe4d986b, 0x2e584913, 0x8825cc3d, 0x5b30f0d9, 0xc46b6620, 0x4c987264, 0x62691312, 0x96cc5036, 0x3164a98a, 0x92262c8d, 0x98ba5cb9, 0x173180b, 0x4c5d2a63, 0x18cb4])
set_option maxRecDepth 10000 in
def packedNum_185 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_170, packedNum_171, packedNum_172, packedNum_173, packedNum_174, packedNum_175, packedNum_176, packedNum_177, packedNum_178, packedNum_179, packedNum_180, packedNum_181, packedNum_182, packedNum_183, packedNum_184])
set_option maxRecDepth 10000 in
def packedNum_186 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff])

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

def m_851 : Nat := packedNum_15
def s_851 : List Nat := [packedNum_16, packedNum_17, packedNum_18, packedNum_19]
def g_851 : Nat := packedNum_20
def bds_851 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_851 : KnownBin bds_851 := by intro b hb; simp [bds_851] at hb
theorem sub_851 : ∀ b ∈ bds_851, m_851 &&& b.1 = b.1 := by intro b hb; simp [bds_851] at hb
theorem gl_851 : ∀ b ∈ bds_851, canon b.1 g_851 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_851] at hb
set_option maxRecDepth 10000 in
def f_851 : Nat → Nat × Nat := unpackForestF packedNum_21 5 10
set_option maxRecDepth 10000 in
def l_851 : Nat → Nat → Option Nat := unpackLinksF packedNum_22 packedNum_23 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_851 : dagCheckRootsF m_851 g_851 bds_851 (dagRefF 64 (dagTraceF m_851 s_851 5 f_851) l_851 0) s_851 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_851_0 : treeBlockF 0 16 (dagCheckNodeF m_851 g_851 bds_851 64 (dagTraceF m_851 s_851 5 f_851) l_851) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_851_1 : treeBlockF 16 32 (dagCheckNodeF m_851 g_851 bds_851 64 (dagTraceF m_851 s_851 5 f_851) l_851) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_851_2 : treeBlockF 32 48 (dagCheckNodeF m_851 g_851 bds_851 64 (dagTraceF m_851 s_851 5 f_851) l_851) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_851_3 : treeBlockF 48 64 (dagCheckNodeF m_851 g_851 bds_851 64 (dagTraceF m_851 s_851 5 f_851) l_851) = true := by decide +kernel
theorem nj_851_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_851 g_851 bds_851 64 (dagTraceF m_851 s_851 5 f_851) l_851) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_851_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_851_1 h1 h2)
theorem nj_851_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_851 g_851 bds_851 64 (dagTraceF m_851 s_851 5 f_851) l_851) k = true := block_join nj_851_1 (fun _ h1 h2 => treeBlockF_at nb_851_2 h1 h2)
theorem nj_851_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_851 g_851 bds_851 64 (dagTraceF m_851 s_851 5 f_851) l_851) k = true := block_join nj_851_2 (fun _ h1 h2 => treeBlockF_at nb_851_3 h1 h2)
theorem nc_851 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_851 g_851 bds_851 64 (dagTraceF m_851 s_851 5 f_851) l_851) k = true := nj_851_3
theorem lb_851 : LowerBin m_851 s_851 g_851 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_851 sub_851 gl_851 rc_851 nc_851
def m_1095 : Nat := packedNum_24
def s_1095 : List Nat := [packedNum_25, packedNum_26, packedNum_27, packedNum_28, packedNum_29]
def g_1095 : Nat := packedNum_30
def bds_1095 : List (Nat × List Nat × Nat × Nat) := [(m_851, s_851, 6, g_851)]
theorem kn_1095 : KnownBin bds_1095 := by
  intro b hb; simp only [bds_1095, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_851
theorem sub_1095 : ∀ b ∈ bds_1095, m_1095 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1095, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1095 : ∀ b ∈ bds_1095, canon b.1 g_1095 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1095, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1095 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1095 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1095 : dagCheckRootsF m_1095 g_1095 bds_1095 (dagRefF 0 (dagTraceF m_1095 s_1095 6 f_1095) l_1095 0) s_1095 6 = true := by decide +kernel
theorem nc_1095 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1095 g_1095 bds_1095 0 (dagTraceF m_1095 s_1095 6 f_1095) l_1095) k = true := by omega
theorem lb_1095 : LowerBin m_1095 s_1095 g_1095 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1095 sub_1095 gl_1095 rc_1095 nc_1095
def m_1088 : Nat := packedNum_31
def s_1088 : List Nat := [packedNum_32, packedNum_33, packedNum_34, packedNum_35, packedNum_36]
def g_1088 : Nat := packedNum_37
def bds_1088 : List (Nat × List Nat × Nat × Nat) := [(m_851, s_851, 6, g_851)]
theorem kn_1088 : KnownBin bds_1088 := by
  intro b hb; simp only [bds_1088, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_851
theorem sub_1088 : ∀ b ∈ bds_1088, m_1088 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1088, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1088 : ∀ b ∈ bds_1088, canon b.1 g_1088 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1088, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1088 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1088 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1088 : dagCheckRootsF m_1088 g_1088 bds_1088 (dagRefF 0 (dagTraceF m_1088 s_1088 6 f_1088) l_1088 0) s_1088 6 = true := by decide +kernel
theorem nc_1088 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1088 g_1088 bds_1088 0 (dagTraceF m_1088 s_1088 6 f_1088) l_1088) k = true := by omega
theorem lb_1088 : LowerBin m_1088 s_1088 g_1088 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1088 sub_1088 gl_1088 rc_1088 nc_1088
def m_797 : Nat := packedNum_38
def s_797 : List Nat := [packedNum_39, packedNum_40, packedNum_41]
def g_797 : Nat := packedNum_42
def bds_797 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_797 : KnownBin bds_797 := by intro b hb; simp [bds_797] at hb
theorem sub_797 : ∀ b ∈ bds_797, m_797 &&& b.1 = b.1 := by intro b hb; simp [bds_797] at hb
theorem gl_797 : ∀ b ∈ bds_797, canon b.1 g_797 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_797] at hb
set_option maxRecDepth 10000 in
def f_797 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_797 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_797 : dagCheckRootsF m_797 g_797 bds_797 (dagRefF 1 (dagTraceF m_797 s_797 3 f_797) l_797 0) s_797 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_797_0 : treeBlockF 0 1 (dagCheckNodeF m_797 g_797 bds_797 1 (dagTraceF m_797 s_797 3 f_797) l_797) = true := by decide +kernel
theorem nc_797 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_797 g_797 bds_797 1 (dagTraceF m_797 s_797 3 f_797) l_797) k = true := (fun _ h1 h2 => treeBlockF_at nb_797_0 h1 h2)
theorem lb_797 : LowerBin m_797 s_797 g_797 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_797 sub_797 gl_797 rc_797 nc_797
def m_1052 : Nat := packedNum_43
def s_1052 : List Nat := [packedNum_44, packedNum_45, packedNum_46, packedNum_47]
def g_1052 : Nat := packedNum_48
def bds_1052 : List (Nat × List Nat × Nat × Nat) := [(m_797, s_797, 4, g_797)]
theorem kn_1052 : KnownBin bds_1052 := by
  intro b hb; simp only [bds_1052, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_797
theorem sub_1052 : ∀ b ∈ bds_1052, m_1052 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1052, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1052 : ∀ b ∈ bds_1052, canon b.1 g_1052 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1052, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1052 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1052 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1052 : dagCheckRootsF m_1052 g_1052 bds_1052 (dagRefF 0 (dagTraceF m_1052 s_1052 4 f_1052) l_1052 0) s_1052 4 = true := by decide +kernel
theorem nc_1052 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1052 g_1052 bds_1052 0 (dagTraceF m_1052 s_1052 4 f_1052) l_1052) k = true := by omega
theorem lb_1052 : LowerBin m_1052 s_1052 g_1052 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1052 sub_1052 gl_1052 rc_1052 nc_1052
def m_793 : Nat := packedNum_49
def s_793 : List Nat := [packedNum_50, packedNum_51, packedNum_52]
def g_793 : Nat := packedNum_53
def bds_793 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_793 : KnownBin bds_793 := by intro b hb; simp [bds_793] at hb
theorem sub_793 : ∀ b ∈ bds_793, m_793 &&& b.1 = b.1 := by intro b hb; simp [bds_793] at hb
theorem gl_793 : ∀ b ∈ bds_793, canon b.1 g_793 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_793] at hb
set_option maxRecDepth 10000 in
def f_793 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_793 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_793 : dagCheckRootsF m_793 g_793 bds_793 (dagRefF 1 (dagTraceF m_793 s_793 3 f_793) l_793 0) s_793 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_793_0 : treeBlockF 0 1 (dagCheckNodeF m_793 g_793 bds_793 1 (dagTraceF m_793 s_793 3 f_793) l_793) = true := by decide +kernel
theorem nc_793 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_793 g_793 bds_793 1 (dagTraceF m_793 s_793 3 f_793) l_793) k = true := (fun _ h1 h2 => treeBlockF_at nb_793_0 h1 h2)
theorem lb_793 : LowerBin m_793 s_793 g_793 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_793 sub_793 gl_793 rc_793 nc_793
def m_1050 : Nat := packedNum_54
def s_1050 : List Nat := [packedNum_55, packedNum_56, packedNum_57, packedNum_58]
def g_1050 : Nat := packedNum_59
def bds_1050 : List (Nat × List Nat × Nat × Nat) := [(m_793, s_793, 4, g_793)]
theorem kn_1050 : KnownBin bds_1050 := by
  intro b hb; simp only [bds_1050, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_793
theorem sub_1050 : ∀ b ∈ bds_1050, m_1050 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1050, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1050 : ∀ b ∈ bds_1050, canon b.1 g_1050 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1050, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1050 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1050 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1050 : dagCheckRootsF m_1050 g_1050 bds_1050 (dagRefF 0 (dagTraceF m_1050 s_1050 4 f_1050) l_1050 0) s_1050 4 = true := by decide +kernel
theorem nc_1050 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1050 g_1050 bds_1050 0 (dagTraceF m_1050 s_1050 4 f_1050) l_1050) k = true := by omega
theorem lb_1050 : LowerBin m_1050 s_1050 g_1050 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1050 sub_1050 gl_1050 rc_1050 nc_1050
def m_1020 : Nat := packedNum_60
def s_1020 : List Nat := [packedNum_61, packedNum_62, packedNum_63, packedNum_38]
def g_1020 : Nat := packedNum_64
def bds_1020 : List (Nat × List Nat × Nat × Nat) := [(m_797, s_797, 4, g_797)]
theorem kn_1020 : KnownBin bds_1020 := by
  intro b hb; simp only [bds_1020, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_797
theorem sub_1020 : ∀ b ∈ bds_1020, m_1020 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1020, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1020 : ∀ b ∈ bds_1020, canon b.1 g_1020 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1020, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1020 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1020 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1020 : dagCheckRootsF m_1020 g_1020 bds_1020 (dagRefF 0 (dagTraceF m_1020 s_1020 3 f_1020) l_1020 0) s_1020 3 = true := by decide +kernel
theorem nc_1020 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1020 g_1020 bds_1020 0 (dagTraceF m_1020 s_1020 3 f_1020) l_1020) k = true := by omega
theorem lb_1020 : LowerBin m_1020 s_1020 g_1020 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1020 sub_1020 gl_1020 rc_1020 nc_1020
def m_996 : Nat := packedNum_65
def s_996 : List Nat := [packedNum_66, packedNum_67, packedNum_68, packedNum_69]
def g_996 : Nat := packedNum_70
def bds_996 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_996 : KnownBin bds_996 := by intro b hb; simp [bds_996] at hb
theorem sub_996 : ∀ b ∈ bds_996, m_996 &&& b.1 = b.1 := by intro b hb; simp [bds_996] at hb
theorem gl_996 : ∀ b ∈ bds_996, canon b.1 g_996 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_996] at hb
set_option maxRecDepth 10000 in
def f_996 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_996 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_996 : dagCheckRootsF m_996 g_996 bds_996 (dagRefF 1 (dagTraceF m_996 s_996 3 f_996) l_996 0) s_996 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_996_0 : treeBlockF 0 1 (dagCheckNodeF m_996 g_996 bds_996 1 (dagTraceF m_996 s_996 3 f_996) l_996) = true := by decide +kernel
theorem nc_996 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_996 g_996 bds_996 1 (dagTraceF m_996 s_996 3 f_996) l_996) k = true := (fun _ h1 h2 => treeBlockF_at nb_996_0 h1 h2)
theorem lb_996 : LowerBin m_996 s_996 g_996 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_996 sub_996 gl_996 rc_996 nc_996
def m_982 : Nat := packedNum_71
def s_982 : List Nat := [packedNum_72, packedNum_73, packedNum_74, packedNum_75]
def g_982 : Nat := packedNum_76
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
def m_1143 : Nat := packedNum_77
def s_1143 : List Nat := [packedNum_78, packedNum_79, packedNum_80, packedNum_81, packedNum_43]
def g_1143 : Nat := packedNum_82
def bds_1143 : List (Nat × List Nat × Nat × Nat) := [(m_1052, s_1052, 5, g_1052), (m_1050, s_1050, 5, g_1050), (m_1020, s_1020, 4, g_1020), (m_996, s_996, 4, g_996), (m_982, s_982, 4, g_982), (m_793, s_793, 4, g_793)]
theorem kn_1143 : KnownBin bds_1143 := by
  intro b hb; simp only [bds_1143, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1052
  · exact lb_1050
  · exact lb_1020
  · exact lb_996
  · exact lb_982
  · exact lb_793
theorem sub_1143 : ∀ b ∈ bds_1143, m_1143 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1143, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1143 : ∀ b ∈ bds_1143, canon b.1 g_1143 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1143, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1143 : Nat → Nat × Nat := unpackForestF packedNum_83 3 10
set_option maxRecDepth 10000 in
def l_1143 : Nat → Nat → Option Nat := unpackLinksF packedNum_84 packedNum_85 7 3 10 3 4
set_option maxHeartbeats 0 in
theorem rc_1143 : dagCheckRootsF m_1143 g_1143 bds_1143 (dagRefF 8 (dagTraceF m_1143 s_1143 6 f_1143) l_1143 0) s_1143 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1143_0 : treeBlockF 0 8 (dagCheckNodeF m_1143 g_1143 bds_1143 8 (dagTraceF m_1143 s_1143 6 f_1143) l_1143) = true := by decide +kernel
theorem nc_1143 : ∀ k, 0 ≤ k → k < 8 → (dagCheckNodeF m_1143 g_1143 bds_1143 8 (dagTraceF m_1143 s_1143 6 f_1143) l_1143) k = true := (fun _ h1 h2 => treeBlockF_at nb_1143_0 h1 h2)
theorem lb_1143 : LowerBin m_1143 s_1143 g_1143 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1143 sub_1143 gl_1143 rc_1143 nc_1143
def m_800 : Nat := packedNum_86
def s_800 : List Nat := [packedNum_87, packedNum_88, packedNum_89]
def g_800 : Nat := packedNum_90
def bds_800 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_800 : KnownBin bds_800 := by intro b hb; simp [bds_800] at hb
theorem sub_800 : ∀ b ∈ bds_800, m_800 &&& b.1 = b.1 := by intro b hb; simp [bds_800] at hb
theorem gl_800 : ∀ b ∈ bds_800, canon b.1 g_800 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_800] at hb
set_option maxRecDepth 10000 in
def f_800 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_800 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_800 : dagCheckRootsF m_800 g_800 bds_800 (dagRefF 1 (dagTraceF m_800 s_800 3 f_800) l_800 0) s_800 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_800_0 : treeBlockF 0 1 (dagCheckNodeF m_800 g_800 bds_800 1 (dagTraceF m_800 s_800 3 f_800) l_800) = true := by decide +kernel
theorem nc_800 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_800 g_800 bds_800 1 (dagTraceF m_800 s_800 3 f_800) l_800) k = true := (fun _ h1 h2 => treeBlockF_at nb_800_0 h1 h2)
theorem lb_800 : LowerBin m_800 s_800 g_800 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_800 sub_800 gl_800 rc_800 nc_800
def m_1054 : Nat := packedNum_91
def s_1054 : List Nat := [packedNum_92, packedNum_93, packedNum_94, packedNum_95]
def g_1054 : Nat := packedNum_96
def bds_1054 : List (Nat × List Nat × Nat × Nat) := [(m_800, s_800, 4, g_800)]
theorem kn_1054 : KnownBin bds_1054 := by
  intro b hb; simp only [bds_1054, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_800
theorem sub_1054 : ∀ b ∈ bds_1054, m_1054 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1054, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1054 : ∀ b ∈ bds_1054, canon b.1 g_1054 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1054, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1054 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1054 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1054 : dagCheckRootsF m_1054 g_1054 bds_1054 (dagRefF 0 (dagTraceF m_1054 s_1054 4 f_1054) l_1054 0) s_1054 4 = true := by decide +kernel
theorem nc_1054 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1054 g_1054 bds_1054 0 (dagTraceF m_1054 s_1054 4 f_1054) l_1054) k = true := by omega
theorem lb_1054 : LowerBin m_1054 s_1054 g_1054 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1054 sub_1054 gl_1054 rc_1054 nc_1054
def m_947 : Nat := packedNum_97
def s_947 : List Nat := [packedNum_98, packedNum_99, packedNum_100, packedNum_86]
def g_947 : Nat := packedNum_101
def bds_947 : List (Nat × List Nat × Nat × Nat) := [(m_800, s_800, 4, g_800)]
theorem kn_947 : KnownBin bds_947 := by
  intro b hb; simp only [bds_947, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_800
theorem sub_947 : ∀ b ∈ bds_947, m_947 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_947, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_947 : ∀ b ∈ bds_947, canon b.1 g_947 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_947, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_947 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_947 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_947 : dagCheckRootsF m_947 g_947 bds_947 (dagRefF 0 (dagTraceF m_947 s_947 3 f_947) l_947 0) s_947 3 = true := by decide +kernel
theorem nc_947 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_947 g_947 bds_947 0 (dagTraceF m_947 s_947 3 f_947) l_947) k = true := by omega
theorem lb_947 : LowerBin m_947 s_947 g_947 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_947 sub_947 gl_947 rc_947 nc_947
def m_923 : Nat := packedNum_102
def s_923 : List Nat := [packedNum_103, packedNum_104, packedNum_105, packedNum_106]
def g_923 : Nat := packedNum_107
def bds_923 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_923 : KnownBin bds_923 := by intro b hb; simp [bds_923] at hb
theorem sub_923 : ∀ b ∈ bds_923, m_923 &&& b.1 = b.1 := by intro b hb; simp [bds_923] at hb
theorem gl_923 : ∀ b ∈ bds_923, canon b.1 g_923 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_923] at hb
set_option maxRecDepth 10000 in
def f_923 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_923 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_923 : dagCheckRootsF m_923 g_923 bds_923 (dagRefF 1 (dagTraceF m_923 s_923 3 f_923) l_923 0) s_923 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_923_0 : treeBlockF 0 1 (dagCheckNodeF m_923 g_923 bds_923 1 (dagTraceF m_923 s_923 3 f_923) l_923) = true := by decide +kernel
theorem nc_923 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_923 g_923 bds_923 1 (dagTraceF m_923 s_923 3 f_923) l_923) k = true := (fun _ h1 h2 => treeBlockF_at nb_923_0 h1 h2)
theorem lb_923 : LowerBin m_923 s_923 g_923 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_923 sub_923 gl_923 rc_923 nc_923
def m_909 : Nat := packedNum_108
def s_909 : List Nat := [packedNum_109, packedNum_110, packedNum_111, packedNum_112]
def g_909 : Nat := packedNum_113
def bds_909 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_909 : KnownBin bds_909 := by intro b hb; simp [bds_909] at hb
theorem sub_909 : ∀ b ∈ bds_909, m_909 &&& b.1 = b.1 := by intro b hb; simp [bds_909] at hb
theorem gl_909 : ∀ b ∈ bds_909, canon b.1 g_909 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_909] at hb
set_option maxRecDepth 10000 in
def f_909 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_909 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_909 : dagCheckRootsF m_909 g_909 bds_909 (dagRefF 1 (dagTraceF m_909 s_909 3 f_909) l_909 0) s_909 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_909_0 : treeBlockF 0 1 (dagCheckNodeF m_909 g_909 bds_909 1 (dagTraceF m_909 s_909 3 f_909) l_909) = true := by decide +kernel
theorem nc_909 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_909 g_909 bds_909 1 (dagTraceF m_909 s_909 3 f_909) l_909) k = true := (fun _ h1 h2 => treeBlockF_at nb_909_0 h1 h2)
theorem lb_909 : LowerBin m_909 s_909 g_909 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_909 sub_909 gl_909 rc_909 nc_909
def m_1123 : Nat := packedNum_114
def s_1123 : List Nat := [packedNum_115, packedNum_116, packedNum_117, packedNum_118, packedNum_91]
def g_1123 : Nat := packedNum_119
def bds_1123 : List (Nat × List Nat × Nat × Nat) := [(m_1054, s_1054, 5, g_1054), (m_1050, s_1050, 5, g_1050), (m_947, s_947, 4, g_947), (m_923, s_923, 4, g_923), (m_909, s_909, 4, g_909), (m_793, s_793, 4, g_793)]
theorem kn_1123 : KnownBin bds_1123 := by
  intro b hb; simp only [bds_1123, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1054
  · exact lb_1050
  · exact lb_947
  · exact lb_923
  · exact lb_909
  · exact lb_793
theorem sub_1123 : ∀ b ∈ bds_1123, m_1123 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1123, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1123 : ∀ b ∈ bds_1123, canon b.1 g_1123 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1123, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1123 : Nat → Nat × Nat := unpackForestF packedNum_83 3 10
set_option maxRecDepth 10000 in
def l_1123 : Nat → Nat → Option Nat := unpackLinksF packedNum_84 packedNum_85 7 3 10 3 4
set_option maxHeartbeats 0 in
theorem rc_1123 : dagCheckRootsF m_1123 g_1123 bds_1123 (dagRefF 8 (dagTraceF m_1123 s_1123 6 f_1123) l_1123 0) s_1123 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1123_0 : treeBlockF 0 8 (dagCheckNodeF m_1123 g_1123 bds_1123 8 (dagTraceF m_1123 s_1123 6 f_1123) l_1123) = true := by decide +kernel
theorem nc_1123 : ∀ k, 0 ≤ k → k < 8 → (dagCheckNodeF m_1123 g_1123 bds_1123 8 (dagTraceF m_1123 s_1123 6 f_1123) l_1123) k = true := (fun _ h1 h2 => treeBlockF_at nb_1123_0 h1 h2)
theorem lb_1123 : LowerBin m_1123 s_1123 g_1123 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1123 sub_1123 gl_1123 rc_1123 nc_1123
def m_1145 : Nat := packedNum_120
def s_1145 : List Nat := [packedNum_121, packedNum_122, packedNum_123, packedNum_124, 0x33333333]
def g_1145 : Nat := packedNum_125
def bds_1145 : List (Nat × List Nat × Nat × Nat) := [(m_1054, s_1054, 5, g_1054)]
theorem kn_1145 : KnownBin bds_1145 := by
  intro b hb; simp only [bds_1145, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1054
theorem sub_1145 : ∀ b ∈ bds_1145, m_1145 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1145, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1145 : ∀ b ∈ bds_1145, canon b.1 g_1145 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1145, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1145 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1145 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1145 : dagCheckRootsF m_1145 g_1145 bds_1145 (dagRefF 0 (dagTraceF m_1145 s_1145 5 f_1145) l_1145 0) s_1145 5 = true := by decide +kernel
theorem nc_1145 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1145 g_1145 bds_1145 0 (dagTraceF m_1145 s_1145 5 f_1145) l_1145) k = true := by omega
theorem lb_1145 : LowerBin m_1145 s_1145 g_1145 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1145 sub_1145 gl_1145 rc_1145 nc_1145
def m_1125 : Nat := packedNum_126
def s_1125 : List Nat := [packedNum_127, packedNum_128, packedNum_129, packedNum_130, 0x33333333]
def g_1125 : Nat := packedNum_131
def bds_1125 : List (Nat × List Nat × Nat × Nat) := [(m_1052, s_1052, 5, g_1052)]
theorem kn_1125 : KnownBin bds_1125 := by
  intro b hb; simp only [bds_1125, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1052
theorem sub_1125 : ∀ b ∈ bds_1125, m_1125 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1125, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1125 : ∀ b ∈ bds_1125, canon b.1 g_1125 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1125, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1125 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1125 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1125 : dagCheckRootsF m_1125 g_1125 bds_1125 (dagRefF 0 (dagTraceF m_1125 s_1125 5 f_1125) l_1125 0) s_1125 5 = true := by decide +kernel
theorem nc_1125 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1125 g_1125 bds_1125 0 (dagTraceF m_1125 s_1125 5 f_1125) l_1125) k = true := by omega
theorem lb_1125 : LowerBin m_1125 s_1125 g_1125 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1125 sub_1125 gl_1125 rc_1125 nc_1125
def m_1024 : Nat := packedNum_132
def s_1024 : List Nat := [packedNum_133, packedNum_134, packedNum_135, 0x33330000]
def g_1024 : Nat := packedNum_136
def bds_1024 : List (Nat × List Nat × Nat × Nat) := [(m_800, s_800, 4, g_800)]
theorem kn_1024 : KnownBin bds_1024 := by
  intro b hb; simp only [bds_1024, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_800
theorem sub_1024 : ∀ b ∈ bds_1024, m_1024 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1024, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1024 : ∀ b ∈ bds_1024, canon b.1 g_1024 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1024, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1024 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1024 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1024 : dagCheckRootsF m_1024 g_1024 bds_1024 (dagRefF 0 (dagTraceF m_1024 s_1024 4 f_1024) l_1024 0) s_1024 4 = true := by decide +kernel
theorem nc_1024 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1024 g_1024 bds_1024 0 (dagTraceF m_1024 s_1024 4 f_1024) l_1024) k = true := by omega
theorem lb_1024 : LowerBin m_1024 s_1024 g_1024 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1024 sub_1024 gl_1024 rc_1024 nc_1024
def m_1107 : Nat := packedNum_137
def s_1107 : List Nat := [packedNum_138, packedNum_139, packedNum_140, packedNum_141, packedNum_132]
def g_1107 : Nat := packedNum_142
def bds_1107 : List (Nat × List Nat × Nat × Nat) := [(m_1024, s_1024, 5, g_1024)]
theorem kn_1107 : KnownBin bds_1107 := by
  intro b hb; simp only [bds_1107, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1024
theorem sub_1107 : ∀ b ∈ bds_1107, m_1107 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1107, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1107 : ∀ b ∈ bds_1107, canon b.1 g_1107 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1107, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1107 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1107 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1107 : dagCheckRootsF m_1107 g_1107 bds_1107 (dagRefF 0 (dagTraceF m_1107 s_1107 5 f_1107) l_1107 0) s_1107 5 = true := by decide +kernel
theorem nc_1107 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1107 g_1107 bds_1107 0 (dagTraceF m_1107 s_1107 5 f_1107) l_1107) k = true := by omega
theorem lb_1107 : LowerBin m_1107 s_1107 g_1107 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1107 sub_1107 gl_1107 rc_1107 nc_1107
def m_951 : Nat := packedNum_141
def s_951 : List Nat := [packedNum_143, packedNum_144, packedNum_145, 0x33330000]
def g_951 : Nat := packedNum_146
def bds_951 : List (Nat × List Nat × Nat × Nat) := [(m_797, s_797, 4, g_797)]
theorem kn_951 : KnownBin bds_951 := by
  intro b hb; simp only [bds_951, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_797
theorem sub_951 : ∀ b ∈ bds_951, m_951 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_951, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_951 : ∀ b ∈ bds_951, canon b.1 g_951 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_951, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_951 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_951 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_951 : dagCheckRootsF m_951 g_951 bds_951 (dagRefF 0 (dagTraceF m_951 s_951 4 f_951) l_951 0) s_951 4 = true := by decide +kernel
theorem nc_951 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_951 g_951 bds_951 0 (dagTraceF m_951 s_951 4 f_951) l_951) k = true := by omega
theorem lb_951 : LowerBin m_951 s_951 g_951 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_951 sub_951 gl_951 rc_951 nc_951
def m_1165 : Nat := packedNum_8
def s_1165 : List Nat := [packedNum_147, packedNum_148, packedNum_149, packedNum_150, packedNum_126, packedNum_120]
def g_1165 : Nat := packedNum_151
def bds_1165 : List (Nat × List Nat × Nat × Nat) := [(m_1095, s_1095, 7, g_1095), (m_1088, s_1088, 7, g_1088), (m_1143, s_1143, 7, g_1143), (m_1123, s_1123, 7, g_1123), (m_1145, s_1145, 6, g_1145), (m_1125, s_1125, 6, g_1125), (m_1107, s_1107, 6, g_1107), (m_851, s_851, 6, g_851), (m_1052, s_1052, 5, g_1052), (m_951, s_951, 5, g_951), (m_1024, s_1024, 5, g_1024), (m_1050, s_1050, 5, g_1050), (m_1054, s_1054, 5, g_1054), (m_947, s_947, 4, g_947), (m_1020, s_1020, 4, g_1020), (m_996, s_996, 4, g_996), (m_923, s_923, 4, g_923), (m_982, s_982, 4, g_982), (m_909, s_909, 4, g_909)]
theorem kn_1165 : KnownBin bds_1165 := by
  intro b hb; simp only [bds_1165, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1095
  · exact lb_1088
  · exact lb_1143
  · exact lb_1123
  · exact lb_1145
  · exact lb_1125
  · exact lb_1107
  · exact lb_851
  · exact lb_1052
  · exact lb_951
  · exact lb_1024
  · exact lb_1050
  · exact lb_1054
  · exact lb_947
  · exact lb_1020
  · exact lb_996
  · exact lb_923
  · exact lb_982
  · exact lb_909
theorem sub_1165 : ∀ b ∈ bds_1165, m_1165 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1165, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1165 : ∀ b ∈ bds_1165, canon b.1 g_1165 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1165, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1165 : Nat → Nat × Nat := unpackForestF packedNum_161 10 11
set_option maxRecDepth 10000 in
def l_1165 : Nat → Nat → Option Nat := unpackLinksF packedNum_169 packedNum_185 16 5 11 10 6
set_option maxHeartbeats 0 in
theorem rc_1165 : dagCheckRootsF m_1165 g_1165 bds_1165 (dagRefF 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165 0) s_1165 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_0 : treeBlockF 0 16 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_1 : treeBlockF 16 32 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_2 : treeBlockF 32 48 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_3 : treeBlockF 48 64 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_4 : treeBlockF 64 80 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_5 : treeBlockF 80 96 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_6 : treeBlockF 96 112 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_7 : treeBlockF 112 128 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_8 : treeBlockF 128 144 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_9 : treeBlockF 144 160 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_10 : treeBlockF 160 176 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_11 : treeBlockF 176 192 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_12 : treeBlockF 192 208 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_13 : treeBlockF 208 224 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_14 : treeBlockF 224 240 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_15 : treeBlockF 240 256 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_16 : treeBlockF 256 272 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_17 : treeBlockF 272 288 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_18 : treeBlockF 288 304 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_19 : treeBlockF 304 320 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_20 : treeBlockF 320 336 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_21 : treeBlockF 336 352 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_22 : treeBlockF 352 368 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_23 : treeBlockF 368 384 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_24 : treeBlockF 384 400 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_25 : treeBlockF 400 416 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_26 : treeBlockF 416 432 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_27 : treeBlockF 432 448 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_28 : treeBlockF 448 464 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_29 : treeBlockF 464 480 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_30 : treeBlockF 480 496 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_31 : treeBlockF 496 512 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_32 : treeBlockF 512 528 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_33 : treeBlockF 528 544 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_34 : treeBlockF 544 560 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_35 : treeBlockF 560 576 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_36 : treeBlockF 576 592 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_37 : treeBlockF 592 608 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_38 : treeBlockF 608 624 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_39 : treeBlockF 624 640 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_40 : treeBlockF 640 656 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_41 : treeBlockF 656 672 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_42 : treeBlockF 672 688 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_43 : treeBlockF 688 704 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_44 : treeBlockF 704 720 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_45 : treeBlockF 720 736 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_46 : treeBlockF 736 752 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_47 : treeBlockF 752 768 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_48 : treeBlockF 768 784 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1165_49 : treeBlockF 784 794 (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) = true := by decide +kernel
theorem nj_1165_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1165_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1165_1 h1 h2)
theorem nj_1165_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_1 (fun _ h1 h2 => treeBlockF_at nb_1165_2 h1 h2)
theorem nj_1165_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_2 (fun _ h1 h2 => treeBlockF_at nb_1165_3 h1 h2)
theorem nj_1165_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_3 (fun _ h1 h2 => treeBlockF_at nb_1165_4 h1 h2)
theorem nj_1165_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_4 (fun _ h1 h2 => treeBlockF_at nb_1165_5 h1 h2)
theorem nj_1165_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_5 (fun _ h1 h2 => treeBlockF_at nb_1165_6 h1 h2)
theorem nj_1165_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_6 (fun _ h1 h2 => treeBlockF_at nb_1165_7 h1 h2)
theorem nj_1165_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_7 (fun _ h1 h2 => treeBlockF_at nb_1165_8 h1 h2)
theorem nj_1165_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_8 (fun _ h1 h2 => treeBlockF_at nb_1165_9 h1 h2)
theorem nj_1165_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_9 (fun _ h1 h2 => treeBlockF_at nb_1165_10 h1 h2)
theorem nj_1165_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_10 (fun _ h1 h2 => treeBlockF_at nb_1165_11 h1 h2)
theorem nj_1165_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_11 (fun _ h1 h2 => treeBlockF_at nb_1165_12 h1 h2)
theorem nj_1165_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_12 (fun _ h1 h2 => treeBlockF_at nb_1165_13 h1 h2)
theorem nj_1165_14 : ∀ k, 0 ≤ k → k < 240 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_13 (fun _ h1 h2 => treeBlockF_at nb_1165_14 h1 h2)
theorem nj_1165_15 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_14 (fun _ h1 h2 => treeBlockF_at nb_1165_15 h1 h2)
theorem nj_1165_16 : ∀ k, 0 ≤ k → k < 272 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_15 (fun _ h1 h2 => treeBlockF_at nb_1165_16 h1 h2)
theorem nj_1165_17 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_16 (fun _ h1 h2 => treeBlockF_at nb_1165_17 h1 h2)
theorem nj_1165_18 : ∀ k, 0 ≤ k → k < 304 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_17 (fun _ h1 h2 => treeBlockF_at nb_1165_18 h1 h2)
theorem nj_1165_19 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_18 (fun _ h1 h2 => treeBlockF_at nb_1165_19 h1 h2)
theorem nj_1165_20 : ∀ k, 0 ≤ k → k < 336 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_19 (fun _ h1 h2 => treeBlockF_at nb_1165_20 h1 h2)
theorem nj_1165_21 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_20 (fun _ h1 h2 => treeBlockF_at nb_1165_21 h1 h2)
theorem nj_1165_22 : ∀ k, 0 ≤ k → k < 368 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_21 (fun _ h1 h2 => treeBlockF_at nb_1165_22 h1 h2)
theorem nj_1165_23 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_22 (fun _ h1 h2 => treeBlockF_at nb_1165_23 h1 h2)
theorem nj_1165_24 : ∀ k, 0 ≤ k → k < 400 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_23 (fun _ h1 h2 => treeBlockF_at nb_1165_24 h1 h2)
theorem nj_1165_25 : ∀ k, 0 ≤ k → k < 416 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_24 (fun _ h1 h2 => treeBlockF_at nb_1165_25 h1 h2)
theorem nj_1165_26 : ∀ k, 0 ≤ k → k < 432 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_25 (fun _ h1 h2 => treeBlockF_at nb_1165_26 h1 h2)
theorem nj_1165_27 : ∀ k, 0 ≤ k → k < 448 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_26 (fun _ h1 h2 => treeBlockF_at nb_1165_27 h1 h2)
theorem nj_1165_28 : ∀ k, 0 ≤ k → k < 464 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_27 (fun _ h1 h2 => treeBlockF_at nb_1165_28 h1 h2)
theorem nj_1165_29 : ∀ k, 0 ≤ k → k < 480 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_28 (fun _ h1 h2 => treeBlockF_at nb_1165_29 h1 h2)
theorem nj_1165_30 : ∀ k, 0 ≤ k → k < 496 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_29 (fun _ h1 h2 => treeBlockF_at nb_1165_30 h1 h2)
theorem nj_1165_31 : ∀ k, 0 ≤ k → k < 512 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_30 (fun _ h1 h2 => treeBlockF_at nb_1165_31 h1 h2)
theorem nj_1165_32 : ∀ k, 0 ≤ k → k < 528 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_31 (fun _ h1 h2 => treeBlockF_at nb_1165_32 h1 h2)
theorem nj_1165_33 : ∀ k, 0 ≤ k → k < 544 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_32 (fun _ h1 h2 => treeBlockF_at nb_1165_33 h1 h2)
theorem nj_1165_34 : ∀ k, 0 ≤ k → k < 560 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_33 (fun _ h1 h2 => treeBlockF_at nb_1165_34 h1 h2)
theorem nj_1165_35 : ∀ k, 0 ≤ k → k < 576 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_34 (fun _ h1 h2 => treeBlockF_at nb_1165_35 h1 h2)
theorem nj_1165_36 : ∀ k, 0 ≤ k → k < 592 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_35 (fun _ h1 h2 => treeBlockF_at nb_1165_36 h1 h2)
theorem nj_1165_37 : ∀ k, 0 ≤ k → k < 608 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_36 (fun _ h1 h2 => treeBlockF_at nb_1165_37 h1 h2)
theorem nj_1165_38 : ∀ k, 0 ≤ k → k < 624 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_37 (fun _ h1 h2 => treeBlockF_at nb_1165_38 h1 h2)
theorem nj_1165_39 : ∀ k, 0 ≤ k → k < 640 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_38 (fun _ h1 h2 => treeBlockF_at nb_1165_39 h1 h2)
theorem nj_1165_40 : ∀ k, 0 ≤ k → k < 656 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_39 (fun _ h1 h2 => treeBlockF_at nb_1165_40 h1 h2)
theorem nj_1165_41 : ∀ k, 0 ≤ k → k < 672 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_40 (fun _ h1 h2 => treeBlockF_at nb_1165_41 h1 h2)
theorem nj_1165_42 : ∀ k, 0 ≤ k → k < 688 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_41 (fun _ h1 h2 => treeBlockF_at nb_1165_42 h1 h2)
theorem nj_1165_43 : ∀ k, 0 ≤ k → k < 704 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_42 (fun _ h1 h2 => treeBlockF_at nb_1165_43 h1 h2)
theorem nj_1165_44 : ∀ k, 0 ≤ k → k < 720 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_43 (fun _ h1 h2 => treeBlockF_at nb_1165_44 h1 h2)
theorem nj_1165_45 : ∀ k, 0 ≤ k → k < 736 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_44 (fun _ h1 h2 => treeBlockF_at nb_1165_45 h1 h2)
theorem nj_1165_46 : ∀ k, 0 ≤ k → k < 752 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_45 (fun _ h1 h2 => treeBlockF_at nb_1165_46 h1 h2)
theorem nj_1165_47 : ∀ k, 0 ≤ k → k < 768 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_46 (fun _ h1 h2 => treeBlockF_at nb_1165_47 h1 h2)
theorem nj_1165_48 : ∀ k, 0 ≤ k → k < 784 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_47 (fun _ h1 h2 => treeBlockF_at nb_1165_48 h1 h2)
theorem nj_1165_49 : ∀ k, 0 ≤ k → k < 794 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := block_join nj_1165_48 (fun _ h1 h2 => treeBlockF_at nb_1165_49 h1 h2)
theorem nc_1165 : ∀ k, 0 ≤ k → k < 794 → (dagCheckNodeF m_1165 g_1165 bds_1165 794 (dagTraceF m_1165 s_1165 9 f_1165) l_1165) k = true := nj_1165_49
theorem lb_1165 : LowerBin m_1165 s_1165 g_1165 10 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1165 sub_1165 gl_1165 rc_1165 nc_1165
def m_1176 : Nat := packedNum_186
def s_1176 : List Nat := [packedNum_7, packedNum_8, packedNum_9, packedNum_10, packedNum_11, packedNum_12, packedNum_13]
def g_1176 : Nat := packedNum_14
def bds_1176 : List (Nat × List Nat × Nat × Nat) := [(m_1165, s_1165, 10, g_1165)]
theorem kn_1176 : KnownBin bds_1176 := by
  intro b hb; simp only [bds_1176, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1165
theorem sub_1176 : ∀ b ∈ bds_1176, m_1176 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1176, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1176 : ∀ b ∈ bds_1176, canon b.1 g_1176 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1176, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1176 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1176 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1176 : dagCheckRootsF m_1176 g_1176 bds_1176 (dagRefF 0 (dagTraceF m_1176 s_1176 10 f_1176) l_1176 0) s_1176 10 = true := by decide +kernel
theorem nc_1176 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1176 g_1176 bds_1176 0 (dagTraceF m_1176 s_1176 10 f_1176) l_1176) k = true := by omega
theorem lb_1176 : LowerBin m_1176 s_1176 g_1176 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1176 sub_1176 gl_1176 rc_1176 nc_1176

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_1176

def wg : List Gate := [⟨.or, [5, 6]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [1, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.not, [17]⟩]
def witness : Circuit := ⟨wg, 18⟩
theorem witness_fan : FanInTwo witness := by simp [FanInTwo, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = targetTable.testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.V_meta_97288__k12

theorem PEqualNP.Outside.V_meta_97288__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7098302630721788315394599975227193207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (7098302630721788315394599975227193207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_97288__k12.witness, PEqualNP.Outside.V_meta_97288__k12.witness_fan, by decide +kernel, PEqualNP.Outside.V_meta_97288__k12.witness_eval⟩
  · exact PEqualNP.Outside.V_meta_97288__k12.size_from_lowerBin_not PEqualNP.Outside.V_meta_97288__k12.targetTable 11 PEqualNP.Outside.V_meta_97288__k12.root_lb (by decide +kernel) (by decide +kernel)
