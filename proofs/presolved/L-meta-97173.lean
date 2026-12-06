import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97173__k12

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
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x357ffff, 0x357575f, 0x357337f, 0x357035f])
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc000c])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc0c])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4040c])
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcccccccc])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x44444c])
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x357575f])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccccccc, 0xcccccccc])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44cccc, 0x44444c])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x307070f])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3070f0f, 0x307070f])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220022, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x200aa, 0x2000a])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0xaaaaaaaa])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x202aaaa, 0x202020a])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5700ff, 0x57005f])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10101010, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300030, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x103030, 0x101010])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3133333, 0x3131313])
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x357ffff, 0x357575f])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6107803f, 0x2f148c45, 0x55b155c5, 0x485a2158, 0x90c51311, 0x98186c50, 0x29506])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4b3a0e01, 0x816b6160, 0x90898888, 0x98919090])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6107803f, 0x2f348c85, 0x95b555d1, 0x605a7159, 0x66851911, 0x152c2481, 0xd98306c9, 0x4e54201c, 0x385])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x2002a])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaaaaaaaa])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x202222a])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x357337f])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0x0, 0xaaaaaaaa])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x0, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0x0, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0x0, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0x0, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x202aaaa, 0x0, 0x202222a])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x57007f])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f, 0x0, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5700ff, 0x0, 0x57007f])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x0, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11001100, 0x0, 0x11001100])
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000500, 0x0, 0x5000500])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x0, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1005500, 0x0, 0x1001100])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1555555, 0x0, 0x1551155])
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0x0, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040404, 0x0, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c, 0x0, 0xc000c])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c, 0x0, 0xc0c])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40c0c, 0x0, 0x4000c])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccccccc, 0x0, 0xcccccccc])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x0, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0x0, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0x0, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44cccc, 0x0, 0x44004c])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3070f0f, 0x0, 0x307030f])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x357ffff, 0x0, 0x357337f])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6107803f, 0x3f14cc44, 0x54b151c5, 0x484a2118, 0xd0c4130d, 0xd4185c50, 0x2a406])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6107803f, 0x3f34cc84, 0x94b551d1, 0x604a7119, 0x2684190d, 0x112c3481, 0xdd4305c9, 0x4e90201c, 0x384])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00, 0xaa00, 0xaa00, 0xaa00])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2200, 0x2200, 0x2200, 0x2200])
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa00, 0xa00, 0xa00, 0xa00])
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00, 0x0, 0xaa00])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00, 0xaa00])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00, 0x200, 0x2200, 0x200])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00, 0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500, 0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3300, 0x3300, 0x3300, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00, 0xf00, 0xf00, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0x0, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0x5700, 0x3300, 0x300])
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x2222, 0x2222])
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa0a, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaa, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x222a, 0x20a])
set_option maxRecDepth 10000 in
def packedNum_160 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffff, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_161 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_162 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_163 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_164 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_165 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x337f, 0x35f])
set_option maxRecDepth 10000 in
def packedNum_166 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0, 0xc0c0, 0xc0c0, 0xc0c0])
set_option maxRecDepth 10000 in
def packedNum_167 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040, 0x4040, 0x4040, 0x4040])
set_option maxRecDepth 10000 in
def packedNum_168 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0, 0xc0, 0xc0, 0xc0])
set_option maxRecDepth 10000 in
def packedNum_169 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0, 0x0, 0xc0c0])
set_option maxRecDepth 10000 in
def packedNum_170 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0, 0xc0c0])
set_option maxRecDepth 10000 in
def packedNum_171 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0, 0x4040, 0x40, 0x40])
set_option maxRecDepth 10000 in
def packedNum_172 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0, 0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_173 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x5050, 0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_174 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030, 0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_175 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0, 0xf0, 0xf0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_176 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0x0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_177 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_178 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0x5050, 0x3070, 0x50])
set_option maxRecDepth 10000 in
def packedNum_179 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0xcccc, 0xcccc, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_180 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4444, 0x4444, 0x4444, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_181 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c, 0xc0c, 0xc0c, 0xc0c])
set_option maxRecDepth 10000 in
def packedNum_182 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc, 0xcc, 0xcc, 0xcc])
set_option maxRecDepth 10000 in
def packedNum_183 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0x444c, 0x4c, 0x4c])
set_option maxRecDepth 10000 in
def packedNum_184 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa, 0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_185 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2222, 0x2222, 0x2222, 0x2222])
set_option maxRecDepth 10000 in
def packedNum_186 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a, 0xa0a, 0xa0a, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_187 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa, 0xaa, 0xaa, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_188 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0x20a, 0x222a, 0x20a])
set_option maxRecDepth 10000 in
def packedNum_189 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_190 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_191 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_192 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_193 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_194 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x35f])
set_option maxRecDepth 10000 in
def packedNum_195 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff, 0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_196 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5555, 0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_197 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3333, 0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_198 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f, 0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_199 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff, 0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_200 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x575f, 0x0, 0x35f])
set_option maxRecDepth 10000 in
def packedNum_201 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000, 0xf000, 0xf000, 0xf000])
set_option maxRecDepth 10000 in
def packedNum_202 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000, 0x5000, 0x5000, 0x5000])
set_option maxRecDepth 10000 in
def packedNum_203 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000, 0x3000, 0x3000, 0x3000])
set_option maxRecDepth 10000 in
def packedNum_204 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000, 0x0, 0xf000])
set_option maxRecDepth 10000 in
def packedNum_205 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000, 0xf000])
set_option maxRecDepth 10000 in
def packedNum_206 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000, 0x5000, 0x3000])
set_option maxRecDepth 10000 in
def packedNum_207 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcccc, 0x0, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_208 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4444, 0x0, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_209 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc0c, 0x0, 0xc0c])
set_option maxRecDepth 10000 in
def packedNum_210 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcc, 0x0, 0xcc])
set_option maxRecDepth 10000 in
def packedNum_211 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x444c, 0x0, 0x4c])
set_option maxRecDepth 10000 in
def packedNum_212 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555, 0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_213 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333, 0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_214 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f, 0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_215 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff, 0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_216 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0x575f, 0x337f, 0x35f])
set_option maxRecDepth 10000 in
def packedNum_217 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc413803f, 0x7108e20d, 0x5c49b892, 0x57148e25, 0xda062b8b, 0x45842b84, 0xd71c363, 0x94d9])
set_option maxRecDepth 10000 in
def packedNum_218 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x82843201, 0xb0580b15, 0x1e2e168, 0x20100804, 0x1008040])
set_option maxRecDepth 10000 in
def packedNum_219 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc413803f, 0x7308e40d, 0x5d49ba12, 0x57748ec5, 0xda262bc3, 0x458b2b94, 0xcd734366, 0xf4d9])
set_option maxRecDepth 10000 in
def packedNum_220 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x55555555, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_221 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33333333, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_222 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0f0f, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_223 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff00ff, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_224 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x357337f, 0x357035f])
set_option maxRecDepth 10000 in
def packedNum_225 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555, 0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_226 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_227 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f, 0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_228 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff, 0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_229 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x357575f, 0x0, 0x357035f])
set_option maxRecDepth 10000 in
def packedNum_230 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x550055, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_231 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_232 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf000f, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_233 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x57007f, 0x57005f])
set_option maxRecDepth 10000 in
def packedNum_234 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x550055, 0x550055, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_235 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x330033, 0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_236 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f, 0xf000f, 0xf000f, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_237 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5700ff, 0x57005f, 0x57007f, 0x57005f])
set_option maxRecDepth 10000 in
def packedNum_238 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaaaaaaaa, 0xaaaaaaaa])
set_option maxRecDepth 10000 in
def packedNum_239 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_240 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_241 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_242 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x202222a, 0x202020a])
set_option maxRecDepth 10000 in
def packedNum_243 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222, 0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_244 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a, 0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_245 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa, 0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_246 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x202aaaa, 0x202020a, 0x202222a, 0x202020a])
set_option maxRecDepth 10000 in
def packedNum_247 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x44444444, 0x44444444, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_248 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0xc0c0c0c, 0xc0c0c0c, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_249 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0xcc00cc, 0xcc00cc, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_250 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44cccc, 0x44444c, 0x44004c, 0x44004c])
set_option maxRecDepth 10000 in
def packedNum_251 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x5050505, 0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_252 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x3030303, 0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_253 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3070f0f, 0x307070f, 0x307030f, 0x307030f])
set_option maxRecDepth 10000 in
def packedNum_254 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f000, 0xf000f000, 0xf000f000, 0xf000f000])
set_option maxRecDepth 10000 in
def packedNum_255 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005000, 0x50005000, 0x50005000, 0x50005000])
set_option maxRecDepth 10000 in
def packedNum_256 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003000, 0x30003000, 0x30003000, 0x30003000])
set_option maxRecDepth 10000 in
def packedNum_257 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f000, 0x0, 0xf000f000])
set_option maxRecDepth 10000 in
def packedNum_258 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f000, 0xf000f000])
set_option maxRecDepth 10000 in
def packedNum_259 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500, 0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_260 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11001100, 0x11001100, 0x11001100, 0x11001100])
set_option maxRecDepth 10000 in
def packedNum_261 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000500, 0x5000500, 0x5000500, 0x5000500])
set_option maxRecDepth 10000 in
def packedNum_262 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_263 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1005500, 0x1005500, 0x1001100, 0x1000100])
set_option maxRecDepth 10000 in
def packedNum_264 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa00, 0x0, 0xaa00aa00])
set_option maxRecDepth 10000 in
def packedNum_265 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22002200, 0x0, 0x22002200])
set_option maxRecDepth 10000 in
def packedNum_266 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a00, 0x0, 0xa000a00])
set_option maxRecDepth 10000 in
def packedNum_267 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x200aa00, 0x0, 0x2002200])
set_option maxRecDepth 10000 in
def packedNum_268 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa00, 0xaa00aa00, 0xaa00aa00, 0xaa00aa00])
set_option maxRecDepth 10000 in
def packedNum_269 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22002200, 0x22002200, 0x22002200, 0x22002200])
set_option maxRecDepth 10000 in
def packedNum_270 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a00, 0xa000a00, 0xa000a00, 0xa000a00])
set_option maxRecDepth 10000 in
def packedNum_271 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa00, 0xaa00aa00])
set_option maxRecDepth 10000 in
def packedNum_272 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x200aa00, 0x2000200, 0x2002200, 0x2000200])
set_option maxRecDepth 10000 in
def packedNum_273 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300, 0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_274 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0xf000f00, 0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_275 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff00, 0x0, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_276 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff00, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_277 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300ff00, 0x3005700, 0x3003300, 0x3000300])
set_option maxRecDepth 10000 in
def packedNum_278 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030, 0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_279 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10101010, 0x10101010, 0x10101010, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_280 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300030, 0x300030, 0x300030, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_281 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x0, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_282 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x103030, 0x101010, 0x103030, 0x100010])
set_option maxRecDepth 10000 in
def packedNum_283 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c0, 0xc0c0c0c0])
set_option maxRecDepth 10000 in
def packedNum_284 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40404040, 0x40404040])
set_option maxRecDepth 10000 in
def packedNum_285 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c0, 0xc000c0])
set_option maxRecDepth 10000 in
def packedNum_286 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40c0c0, 0x404040])
set_option maxRecDepth 10000 in
def packedNum_287 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c0, 0xc0c0c0c0, 0xc0c0c0c0, 0xc0c0c0c0])
set_option maxRecDepth 10000 in
def packedNum_288 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40404040, 0x40404040, 0x40404040, 0x40404040])
set_option maxRecDepth 10000 in
def packedNum_289 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c0, 0xc000c0, 0xc000c0, 0xc000c0])
set_option maxRecDepth 10000 in
def packedNum_290 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c0, 0x0, 0xc0c0c0c0])
set_option maxRecDepth 10000 in
def packedNum_291 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40c0c0, 0x404040, 0x400040, 0x400040])
set_option maxRecDepth 10000 in
def packedNum_292 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050, 0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_293 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0, 0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_294 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0x0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_295 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_296 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50f0f0, 0x505050, 0x503070, 0x500050])
set_option maxRecDepth 10000 in
def packedNum_297 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111, 0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_298 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1555555, 0x1555555, 0x1551155, 0x1550155])
set_option maxRecDepth 10000 in
def packedNum_299 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3133333, 0x3131313, 0x3133333, 0x3130313])
set_option maxRecDepth 10000 in
def packedNum_300 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcccccccc, 0x0, 0xcccccccc])
set_option maxRecDepth 10000 in
def packedNum_301 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x44444444, 0x0, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_302 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc0c0c0c, 0x0, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_303 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcc00cc, 0x0, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_304 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x44444c, 0x0, 0x44004c])
set_option maxRecDepth 10000 in
def packedNum_305 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050505, 0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_306 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030303, 0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_307 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f, 0x0, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_308 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x307070f, 0x0, 0x307030f])
set_option maxRecDepth 10000 in
def packedNum_309 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040404, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_310 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c, 0xc000c])
set_option maxRecDepth 10000 in
def packedNum_311 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c, 0xc0c])
set_option maxRecDepth 10000 in
def packedNum_312 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40c0c, 0x4040c])
set_option maxRecDepth 10000 in
def packedNum_313 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040404, 0x4040404, 0x4040404, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_314 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c, 0xc000c, 0xc000c, 0xc000c])
set_option maxRecDepth 10000 in
def packedNum_315 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40c0c, 0x4040c, 0x4000c, 0x4000c])
set_option maxRecDepth 10000 in
def packedNum_316 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x220022, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_317 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xa000a, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_318 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x2002a, 0x2000a])
set_option maxRecDepth 10000 in
def packedNum_319 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220022, 0x220022, 0x220022, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_320 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a, 0xa000a, 0xa000a, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_321 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x200aa, 0x2000a, 0x2002a, 0x2000a])
set_option maxRecDepth 10000 in
def packedNum_322 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_323 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8130007f, 0x30082200, 0x82e0082, 0x3b008330, 0x843008, 0x8530084b, 0x30085b00, 0x86b0086, 0x23009220, 0x92e009, 0x93b00933, 0xb0094300, 0x9530094, 0x630095b0, 0x96b009, 0xa3b00a33, 0xb00a4300, 0xa5300a4, 0x6300a5b0, 0xa6b00a, 0xb4700b43, 0xf00b4b00, 0xb5300b4, 0x5b00b570, 0xb5f00b, 0xb6700b63, 0xf00b6b00, 0xc5300b6, 0x5b00c570, 0xc5f00c, 0xc6700c63, 0xf00c6b00, 0xd6300c6, 0x6b00d670, 0xd6f00d, 0x8470103e, 0x70184f01, 0x185f0185, 0x43019330, 0x194b019, 0x95b01953, 0x30196b01, 0x1b4b01b4, 0x5b01b530, 0x1b6b01b, 0xc5701c53, 0xf01c5b01, 0x1c6701c5, 0x6701c6b0, 0x1d6b01d, 0x56b02066, 0xf02b4302, 0x2b5702b4, 0x6302b5b0, 0x2b6702b, 0xb6f02b6b, 0x302c5b02, 0x2c6b02c6, 0x6f02d670, 0x303e02d, 0x23203066, 0xe0336b03, 0x38660383, 0x5303a320])
set_option maxRecDepth 10000 in
def packedNum_324 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3b6b03b, 0x23203d6b, 0x40483e04, 0x486c0486, 0x320503e0, 0x602c05a, 0x660603e, 0x30623206, 0x636b0635, 0x3e0656b0, 0x6866068, 0xb5306a32, 0xb06b6b06, 0x713706d6, 0x670713f0, 0x716f071, 0x34f07343, 0xb0735707, 0x73630735, 0x6b073670, 0x736f073, 0x4630745b, 0x70746b07, 0x756f0756, 0x7b079760, 0x834307c, 0x3530834b, 0xb0835b08, 0x84530836, 0x5b084570, 0x845f084, 0x46b08467, 0xb0856708, 0x913e0856, 0x7c091740, 0x993e091, 0xb7b09976, 0x60a13e09, 0xa3430a17, 0x7b0a37b0, 0xa8180a4, 0x9760a93e, 0xb0ab430a, 0xac7b0ab7, 0x760b13e0, 0xb3430b1, 0x47b0b37b, 0x60b93e0b, 0xca760ca6, 0x670cc7e0, 0xcd6f0cd, 0x5630d266, 0xb0d5670d, 0xd56f0d56, 0x760da660, 0xdc770da, 0xd6e0dc7f, 0x30e2760d, 0xe4770e47, 0x7f0e47b0, 0xea760e4, 0xc770ec73, 0xf0ec7b0e, 0xf2760ec7])
set_option maxRecDepth 10000 in
def packedNum_325 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x730f27a0, 0xf4770f4, 0x47f0f47b, 0x90f5610f, 0xfa660f56, 0x670fd630, 0xfd6b0fd, 0x2660fd6f, 0x91047110, 0x5631047, 0x6b105671, 0x1056f105, 0x93810838, 0x610a3910, 0xb7610b6, 0x6e10c7e1, 0x1125110d, 0xb7611a39, 0x61224911, 0x28381246, 0x7612a391, 0x1326112b, 0x46c13460, 0x613a3913, 0x3c7e13b7, 0x38142591, 0x14938148, 0xa3914a38, 0xc14b5414, 0x4b6414b5, 0x6c14b661, 0x14d6714b, 0x27114d6f, 0x71545315, 0x545b1545, 0x7d1545f1, 0x15d67155, 0x26915d6f, 0x71645316, 0x645b1645, 0x651645f1, 0x16848165, 0xa4816948, 0x416a4916, 0x6b4816b4, 0x7616c741, 0x16c7c16c, 0x67a17261, 0xa1825917, 0x85761847, 0x49189481, 0x18c6618a, 0x37019271, 0x91937c19, 0x9c6619a4, 0x591a2691, 0x1b2711aa, 0x8581b273, 0x41ba591b, 0xbb581bb5, 0x681bd761, 0x1c2691c1, 0x4681c464, 0x61d9481c])
set_option maxRecDepth 10000 in
def packedNum_326 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe1601dc6, 0x511e1621, 0x1e4591e4, 0x1761f976, 0x62081420, 0x11762097, 0x38220342, 0x22366221, 0x56e22376, 0x422b7622, 0x33762303, 0x4423b762, 0x24845248, 0xa4824948, 0x424b4824, 0x4c7624c7, 0x602506d2, 0x2567a252, 0x47a26055, 0x2657626, 0x746626b7, 0x58280542, 0x29934283, 0xc7e29b76, 0x62ac6029, 0xb47e2b37, 0x382b9342, 0x2bb5c2ba, 0xc682bb64, 0x1309222f, 0x292230a6, 0x3432a613, 0x39122338, 0x82439261, 0x43a03439, 0xc1223a38, 0x383c2613, 0x3f3763f0, 0x8723f870, 0x93fb613f, 0x8383fb6, 0x66409344, 0x40b7640b, 0x46640c7e, 0x641c6041, 0x247e4237, 0x34428384, 0x42935429, 0xb5c42a38, 0x642b6442, 0x317d42b6, 0x7d432704, 0x44165435, 0x14444565, 0x64546645, 0x696445c6, 0x3446c684, 0x48366481, 0x9444856e, 0x84aa484a, 0xac744ab4, 0x704c47a4, 0x4d4664cb, 0xa714e358])
set_option maxRecDepth 10000 in
def packedNum_327 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x45227150, 0x52715293, 0x74559345, 0x57a7155b, 0x1585a37e, 0x45d3585d, 0xfc5e5d58, 0x48620485, 0x62474623, 0xa4464848, 0x464b4864, 0x784864c7, 0x5867b486, 0x6b2546b1, 0x5846b358, 0x86e9586b, 0x82e6eb5, 0x7e7112e7, 0x71d6e71c, 0xc5e7237e, 0xe7345e72, 0xb82e79c7, 0x5f7bc577, 0x7c82e7bc, 0xa4b7c922, 0xb7ca537c, 0xcc577ca5, 0x537cc5f7, 0x7f2617ea, 0xa4881948, 0x883a6981, 0x5a488594, 0x2e87a718, 0x89022889, 0x23b8912e, 0xb8926389, 0xb2638926, 0x598ba718, 0x8e2498d2, 0x2718ea71, 0x49ba4897, 0xe87c9bc7, 0x38b696c9, 0xb9b64b9a, 0x55e0965, 0xe8])
set_option maxRecDepth 10000 in
def packedNum_328 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_323, packedNum_324, packedNum_325, packedNum_326, packedNum_327])
set_option maxRecDepth 10000 in
def packedNum_329 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x770001, 0xe570e01, 0x148d1402, 0x18c617c4, 0x1a831a41, 0x1b811b41, 0x1d861bc7, 0x24c21f17, 0x2881254d, 0x298428c3, 0x2c072a86, 0x2f412dc6, 0x2fc82f81, 0x330831c5, 0x36453505, 0x3a85378c, 0x3ecb3bcc, 0x41c44181, 0x43c542c4, 0x46474505, 0x48514801, 0x4f8e4c8c, 0x56d1530f, 0x5e0e5b0c, 0x6545618f, 0x67c76685, 0x69c16981, 0x6bc76a07, 0x6f406d87, 0x6f426f40, 0x70c06fc4, 0x70c170c0, 0x71427101, 0x720071c1, 0x73417205, 0x74017382, 0x74487440, 0x77017643, 0x78417744, 0x79007882, 0x79807902, 0x79837980, 0x7a417a40, 0x7b047a82, 0x7c007c00, 0x7c807c02, 0x7c807c80, 0x7c817c80, 0x7cc27cc0, 0x7d807d41, 0x7d827d80, 0x7e417e01, 0x7e807e80, 0x7e807e80, 0x7e807e80, 0x7e807e80, 0x7e807e80, 0x7f027e82, 0x80007f82, 0x80008000, 0x80818002, 0x80c080c0, 0x80c080c0, 0x814480c2])
set_option maxRecDepth 10000 in
def packedNum_330 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x82458240, 0x83c18381, 0x84888402, 0x87418683, 0x88808784, 0x89018882, 0x89428940, 0x89c089c0, 0x8a8089c3, 0x8a808a80, 0x8a848a80, 0x8b808b80, 0x8c018b82, 0x8cc08c42, 0x8d008cc1, 0x8d008d00, 0x8d028d00, 0x8d808d80, 0x8e018d82, 0x8e408e40, 0x8e408e40, 0x8ec28e42, 0x8f408f40, 0x8f428f40, 0x8fc08fc0, 0x8fc08fc0, 0x90408fc2, 0x90809041, 0x90809080, 0x91409083, 0x91409140, 0x91429140, 0x91c091c0, 0x920091c1, 0x92c09203, 0x92c092c0, 0x92c492c0, 0x93c093c0, 0x93c093c0, 0x93c293c0, 0x94409440, 0x94409440, 0x94409440, 0x95409444, 0x95409540, 0x95409540, 0x95429540, 0x95c095c0, 0x95c295c0, 0x96c29642, 0x98449744, 0x9a859945, 0x9bc09bc0, 0x9c009bc1, 0x9c409c01, 0x9c419c40, 0x9c829c80, 0x9d019d00, 0x9e039d43, 0x9ec79ec0, 0xa087a080, 0xa380a245, 0xa404a382, 0xa5c0a503])
set_option maxRecDepth 10000 in
def packedNum_331 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa642a5c2, 0xa702a6c1, 0xa780a780, 0xa782a780, 0xa800a800, 0xa802a800, 0xa880a880, 0xa8c2a881, 0xa947a940, 0xacc5ab07, 0xae02ae00, 0xaf83ae84, 0xb041b040, 0xb100b082, 0xb1c2b103, 0xb240b240, 0xb280b241, 0xb300b282, 0xb343b301, 0xb400b400, 0xb400b400, 0xb400b400, 0xb402b400, 0xb4c0b481, 0xb4c0b4c0, 0xb540b4c2, 0xb540b540, 0xb542b540, 0xb5c0b5c0, 0xb5c0b5c0, 0xb5c1b5c0, 0xb600b600, 0xb600b600, 0xb600b600, 0xb600b600, 0xb600b600, 0xb600b600, 0xb640b601, 0xb680b641, 0xb680b680, 0xb680b680, 0xb680b680, 0xb680b680, 0xb680b680, 0xb680b680, 0xb680b680, 0xb680b680, 0xb680b680, 0xb680b680, 0xb680b680, 0xb680b680, 0xb680b680, 0xb680b680, 0xb680b680, 0xb681b680, 0xb6c0b6c0, 0xb6c0b6c0, 0xb6c2b6c0, 0xb740b740, 0xb740b740, 0xb740b740, 0xb740b740, 0xb740b740, 0xb740b740])
set_option maxRecDepth 10000 in
def packedNum_332 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb741b740, 0xb781b780, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c0b7c0, 0xb7c1b7c0, 0xb800b800, 0xb800b800, 0xb800b800, 0xb800b800, 0xb800b800, 0xb800b800, 0xb800b800, 0xb840b801, 0xb840b840, 0xb840b840, 0xb840b840, 0xb840b840, 0xb840b840, 0xb840b840, 0xb840b840, 0xb840b840, 0xb840])
set_option maxRecDepth 10000 in
def packedNum_333 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_329, packedNum_330, packedNum_331, packedNum_332])
set_option maxRecDepth 10000 in
def packedNum_334 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8130007f, 0x30102200, 0x202e0182, 0x3b028330, 0x3843030, 0x8530404b, 0x30505b04, 0x606b0586, 0x23069220, 0x792e071, 0x93b08133, 0xb0914308, 0xa1530994, 0x630a95b0, 0xb96b0b1, 0xa3b0c233, 0xb0d2430c, 0xe2530da4, 0x630ea5b0, 0xfa6b0f2, 0xb4710343, 0xf1134b10, 0x235311b4, 0x5b12b571, 0x13b5f133, 0xb6714363, 0xf1536b14, 0x645315b6, 0x5b16c571, 0x17c5f174, 0xc6718463, 0xf1946b18, 0xa56319c6, 0x6b1ad671, 0x1bd6f1b5, 0x8471c03e, 0x71d04f1c, 0xe05f1d85, 0x431e9331, 0x1f94b1f1, 0x95b20153, 0x32116b20, 0x234b21b4, 0x5b22b532, 0x23b6b233, 0xc5724453, 0xf2545b24, 0x646725c5, 0x6726c6b2, 0x27d6b275, 0xd6b28066, 0xf2934328, 0xa35729b4, 0x632ab5b2, 0x2bb672b3, 0xb6f2c36b, 0x32d45b2c, 0xe46b2dc6, 0x6f2ed672, 0x2f83e2f5, 0xa3230066, 0xe3136b30, 0x20663183, 0x5332a323])
set_option maxRecDepth 10000 in
def packedNum_335 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33b6b333, 0xa323456b, 0x43503e34, 0x606c3586, 0x323683e3, 0x3782c372, 0x8663803e, 0x33923238, 0xa36b39b5, 0x3e3ad6b3, 0x3b8663b0, 0xb533c232, 0xb3d36b3c, 0x8333dd6, 0x433283b3, 0x3705b348, 0x6b39063, 0xf3e1373c, 0xf1673e93, 0x433f96f3, 0x40b4f403, 0xb5b41357, 0x74236341, 0x336b42b6, 0x5b43b6f4, 0x44c63444, 0xd674546b, 0x64656f45, 0x747b4697, 0x4b47b434, 0x48b53483, 0xb6b4935b, 0x74a45349, 0xb45b4ac5, 0x674bc5f4, 0x4cc6b4c4, 0xd6b4d567, 0xe1e8324d, 0xe9744e13, 0x324f17c4, 0x4f93e1f0, 0xb7b50176, 0xe1f83250, 0x19765113, 0x7b523435, 0x5347b52b, 0x3253818, 0x65413e20, 0x53435497, 0x7b55b7b5, 0x20832564, 0x1765693e, 0xb57b4357, 0x8c7b5837, 0x325913e5, 0x5215b210, 0x96b55163, 0x659a6657, 0xac7e5a27, 0x6f5b5675, 0x5c2665bd, 0x5675cd63, 0xf5dd6b5d, 0x304b5e56])
set_option maxRecDepth 10000 in
def packedNum_336 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7b398733, 0x5ea663c8, 0xc775f276, 0xe6047f5f, 0x127660d6, 0x7761c736, 0x62c7b624, 0xa766347f, 0x76447363, 0x547b64c7, 0x4365c7f6, 0x3384b310, 0x7b3a073, 0xa662763d, 0x747366a7, 0x7b67c776, 0x68c7f684, 0xd6969561, 0x36a26669, 0xb5676ad6, 0x6f6bd6b6, 0x509536c5, 0x9635295b, 0x65816b55, 0x6a6a6ca6, 0x796d4716, 0x6e5636dc, 0x56b6ed67, 0x26fd6f6f, 0x902e2182, 0x22700382, 0x4792e401, 0x23970938, 0x671b6671, 0x2c7e7237, 0x517356e7, 0x2202273a, 0x2394812e, 0xe74b7674, 0x9222982, 0x66752494, 0x2282275c, 0x92e76038, 0x676a3948, 0xa02e7737, 0x61411222, 0x7846077a, 0x2278c6c, 0x22a82e23, 0x912e4192, 0x76792394, 0x7a47e79b, 0x2e7aa59, 0x27b0382b, 0xb9384212, 0x397c2387, 0x61a5b7ca, 0x26b64263, 0x46d27967, 0xdb5c7d35, 0x667e3647, 0x7f36c7eb, 0x56f7fd67, 0x22b82e80])
set_option maxRecDepth 10000 in
def packedNum_337 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xfa434292, 0x536224b5, 0x67a5b64a, 0x45380a71, 0xb81c5781, 0x2c5f8245, 0x228357d8, 0x2c02e238, 0x12343122, 0xb4992e47, 0x61635315, 0x5b5896b5, 0x6526362a, 0xa796826b, 0xf83d676d, 0xc82e8456, 0x31439222, 0x602435aa, 0xa536324b, 0x968a5b65, 0x2b4284a6, 0x537a35a7, 0x85c57854, 0xc5f8645b, 0x28756586, 0x78482402, 0x484a12e8, 0x5ca3b881, 0x24988a48, 0x36926989, 0xe27b6aa7, 0x4889b446, 0x813778a3, 0xc748537f, 0xc8b4768a, 0x48228bc7, 0x334a92e2, 0x5d23b5b2, 0x2738c261, 0x36ea7b6b, 0x1b777fb7, 0x7f83b7b8, 0x8ce7a85b, 0x82325022, 0xb2d02e28, 0xa8733403, 0x223d87b3, 0x4b12e441, 0xa695da3b, 0xb6ba7369, 0x23776f27, 0x228637f8, 0x4b92e258, 0x23b5ba33, 0x960a415e, 0xc2738d25, 0x416fa7b6, 0x80373733, 0x37b82b77, 0xa86b7f84, 0xe5768dc7, 0x222d82e8, 0x8e948449, 0xc668f249])
set_option maxRecDepth 10000 in
def packedNum_338 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe260228f, 0x2714c12, 0x7c90b709, 0x26822913, 0x1222e02e, 0x94c92e45, 0x246691a4, 0x698dd6e9, 0x9325992a, 0x82e27022, 0xe459222e, 0x3a714d12, 0x79942739, 0x2782266a, 0x92e94858, 0x4952594d, 0x635895b5, 0x2e96d769, 0x461222f0, 0xa6997168, 0x89846497, 0x6d6598c6, 0x66991489, 0x9a16099c, 0x4519a962, 0x69bc599b, 0xc9769c17, 0x769d0149, 0x9e1769d9, 0x1389e834, 0x69fb669f, 0xd6ea037, 0x34a1376a, 0xa2376a18, 0x44a2b76, 0x5a3845a3, 0x41489b06, 0x48a4a48a, 0xa5c74a53, 0x86da6476, 0xaa7260a6, 0xb865a7e7, 0x41a80559, 0xa8c7aa0b, 0xb70a9576, 0xeaa466a9, 0xa854a8d6, 0x34ab358a, 0xac376ab9, 0x460acc7e, 0xeadb76ad, 0xe934ae47, 0x5caf238a, 0xb0364afb, 0x35aacb42, 0x2b0c68ae, 0x1a61b112, 0x22b1066b, 0xb2a61b21, 0x34b2066, 0x1b3922b3, 0x4824b426, 0x34b3866b, 0xb5b84b50])
set_option maxRecDepth 10000 in
def packedNum_339 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa61b6122, 0x8b6066b6, 0x7b76b703, 0x72b8070b, 0xb9361b88, 0x38b9b69, 0x6ba934ba, 0xbb76bb36, 0x66bc47eb, 0xbd460bcc, 0x47ebdb76, 0x4be838be, 0xf935bf13, 0x38b9175b, 0xc0b5cc02, 0xb66c1364, 0xc217dc1, 0x357dc2a7, 0x65b9975c, 0xbc342c39, 0x565be35a, 0x6c4944c4, 0x5c66c546, 0x68c6164c, 0xc7134c6c, 0x56ec7b66, 0x8c8944c8, 0x9b48c924, 0x41ca474c, 0xcac7ac83, 0xc66cb370, 0x8cad6ecb, 0xc022cc35, 0x22cca719, 0xcd2719c8, 0x822cd934, 0x4ce2719d, 0xf374ce93, 0x719e022c, 0xcf151cfa, 0x256d037e, 0x8d0958d0, 0x1d84d135, 0x5eb5861d, 0xd2276d24, 0x348d2848, 0x8d3c74d3, 0x4a44d404, 0x74d5348d, 0xd6048d5c, 0x158d6b48, 0x8d7a54d7, 0x8d84d835, 0x58d9158d, 0xda02ed9b, 0x22ba122, 0xeda92e9f, 0xbd6edb47, 0x229f822d, 0xc792ebb1, 0x22dc37e, 0x2ac02ea0, 0xcc5ebb92, 0x22ac82ed])
set_option maxRecDepth 10000 in
def packedNum_340 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xdb239bc1, 0x45edc356, 0xea0822dd, 0xba39c812, 0x7edcb76d, 0xa1022dd4, 0x22bc922, 0x2ad02ea2, 0xdc7ebd12, 0x2ea2822d, 0xbd922ad8, 0x122ae02e, 0xedda39be, 0xe922de02, 0x53d2a4bb, 0xd625bd42, 0x45fdec57, 0x2df82edf, 0xa4be012, 0x5be1253e, 0xe2457e1a, 0x3ce2c5f, 0xac0130af, 0x5362d335, 0x2ed6b6ad, 0xc0922af8, 0x122b002e, 0x3d3a4bc1, 0x1922e325, 0x61d5a51c, 0xde838e3a, 0x38e2238, 0xe2a38df, 0x4148c293, 0x22e4a48e, 0xe5269c31, 0x248e5948, 0x2dd340e6, 0x6a71c412, 0x2ea4022e, 0xd0a3be71, 0x26bd7263, 0xfe4367d9, 0x7822e5b6, 0x3be812ee, 0xe9263e8a, 0xb67e9a6b, 0xe636fe4, 0x913ca483, 0x72d134ac, 0xd9b7ad83, 0x92ea5022, 0xea5822c9, 0x1a3bca12, 0x22ea263d, 0xd8a61a60, 0x30eaa71, 0x9a7822a7, 0x8822eb25, 0x49ca92ea, 0xa9022eba, 0x122ec271, 0xea9822c5, 0xbd6ecb12])
set_option maxRecDepth 10000 in
def packedNum_341 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22aa022e, 0xcb92ec59, 0x12eab022, 0xeeca71cc, 0x6922b082, 0x74ed248c, 0xee07cedc, 0x855ed055, 0x8ee96ced, 0xfb64ef23, 0x65ef165e, 0xf0165ef9, 0xf0855])
set_option maxRecDepth 10000 in
def packedNum_342 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_334, packedNum_335, packedNum_336, packedNum_337, packedNum_338, packedNum_339, packedNum_340, packedNum_341])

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

def m_767 : Nat := packedNum_15
def s_767 : List Nat := [packedNum_16, packedNum_17, packedNum_18]
def g_767 : Nat := packedNum_19
def bds_767 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_767 : KnownBin bds_767 := by intro b hb; simp [bds_767] at hb
theorem sub_767 : ∀ b ∈ bds_767, m_767 &&& b.1 = b.1 := by intro b hb; simp [bds_767] at hb
theorem gl_767 : ∀ b ∈ bds_767, canon b.1 g_767 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_767] at hb
set_option maxRecDepth 10000 in
def f_767 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_767 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_767 : dagCheckRootsF m_767 g_767 bds_767 (dagRefF 1 (dagTraceF m_767 s_767 3 f_767) l_767 0) s_767 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_767_0 : treeBlockF 0 1 (dagCheckNodeF m_767 g_767 bds_767 1 (dagTraceF m_767 s_767 3 f_767) l_767) = true := by decide +kernel
theorem nc_767 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_767 g_767 bds_767 1 (dagTraceF m_767 s_767 3 f_767) l_767) k = true := (fun _ h1 h2 => treeBlockF_at nb_767_0 h1 h2)
theorem lb_767 : LowerBin m_767 s_767 g_767 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_767 sub_767 gl_767 rc_767 nc_767
def m_1089 : Nat := packedNum_20
def s_1089 : List Nat := [packedNum_21, packedNum_15, packedNum_22, packedNum_23]
def g_1089 : Nat := packedNum_24
def bds_1089 : List (Nat × List Nat × Nat × Nat) := [(m_767, s_767, 4, g_767)]
theorem kn_1089 : KnownBin bds_1089 := by
  intro b hb; simp only [bds_1089, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_767
theorem sub_1089 : ∀ b ∈ bds_1089, m_1089 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1089, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1089 : ∀ b ∈ bds_1089, canon b.1 g_1089 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1089, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1089 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1089 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1089 : dagCheckRootsF m_1089 g_1089 bds_1089 (dagRefF 0 (dagTraceF m_1089 s_1089 4 f_1089) l_1089 0) s_1089 4 = true := by decide +kernel
theorem nc_1089 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1089 g_1089 bds_1089 0 (dagTraceF m_1089 s_1089 4 f_1089) l_1089) k = true := by omega
theorem lb_1089 : LowerBin m_1089 s_1089 g_1089 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1089 sub_1089 gl_1089 rc_1089 nc_1089
def m_1196 : Nat := packedNum_25
def s_1196 : List Nat := [packedNum_26, packedNum_27, packedNum_28, packedNum_29, packedNum_30]
def g_1196 : Nat := packedNum_31
def bds_1196 : List (Nat × List Nat × Nat × Nat) := [(m_1089, s_1089, 5, g_1089)]
theorem kn_1196 : KnownBin bds_1196 := by
  intro b hb; simp only [bds_1196, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1089
theorem sub_1196 : ∀ b ∈ bds_1196, m_1196 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1196, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1196 : ∀ b ∈ bds_1196, canon b.1 g_1196 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1196, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1196 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1196 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1196 : dagCheckRootsF m_1196 g_1196 bds_1196 (dagRefF 0 (dagTraceF m_1196 s_1196 5 f_1196) l_1196 0) s_1196 5 = true := by decide +kernel
theorem nc_1196 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1196 g_1196 bds_1196 0 (dagTraceF m_1196 s_1196 5 f_1196) l_1196) k = true := by omega
theorem lb_1196 : LowerBin m_1196 s_1196 g_1196 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1196 sub_1196 gl_1196 rc_1196 nc_1196
def m_1180 : Nat := packedNum_32
def s_1180 : List Nat := [packedNum_33, packedNum_34, packedNum_35, packedNum_36, 0xcccccccc]
def g_1180 : Nat := packedNum_37
def bds_1180 : List (Nat × List Nat × Nat × Nat) := [(m_1089, s_1089, 5, g_1089)]
theorem kn_1180 : KnownBin bds_1180 := by
  intro b hb; simp only [bds_1180, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1089
theorem sub_1180 : ∀ b ∈ bds_1180, m_1180 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1180, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1180 : ∀ b ∈ bds_1180, canon b.1 g_1180 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1180, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1180 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1180 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1180 : dagCheckRootsF m_1180 g_1180 bds_1180 (dagRefF 0 (dagTraceF m_1180 s_1180 5 f_1180) l_1180 0) s_1180 5 = true := by decide +kernel
theorem nc_1180 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1180 g_1180 bds_1180 0 (dagTraceF m_1180 s_1180 5 f_1180) l_1180) k = true := by omega
theorem lb_1180 : LowerBin m_1180 s_1180 g_1180 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1180 sub_1180 gl_1180 rc_1180 nc_1180
def m_1098 : Nat := packedNum_28
def s_1098 : List Nat := [packedNum_38, packedNum_39, packedNum_40, packedNum_41]
def g_1098 : Nat := packedNum_42
def bds_1098 : List (Nat × List Nat × Nat × Nat) := [(m_767, s_767, 4, g_767)]
theorem kn_1098 : KnownBin bds_1098 := by
  intro b hb; simp only [bds_1098, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_767
theorem sub_1098 : ∀ b ∈ bds_1098, m_1098 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1098, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1098 : ∀ b ∈ bds_1098, canon b.1 g_1098 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1098, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1098 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1098 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1098 : dagCheckRootsF m_1098 g_1098 bds_1098 (dagRefF 0 (dagTraceF m_1098 s_1098 4 f_1098) l_1098 0) s_1098 4 = true := by decide +kernel
theorem nc_1098 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1098 g_1098 bds_1098 0 (dagTraceF m_1098 s_1098 4 f_1098) l_1098) k = true := by omega
theorem lb_1098 : LowerBin m_1098 s_1098 g_1098 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1098 sub_1098 gl_1098 rc_1098 nc_1098
def m_1185 : Nat := packedNum_43
def s_1185 : List Nat := [packedNum_44, packedNum_45, packedNum_46, packedNum_47, 0xf0f0f0f]
def g_1185 : Nat := packedNum_48
def bds_1185 : List (Nat × List Nat × Nat × Nat) := [(m_1098, s_1098, 5, g_1098)]
theorem kn_1185 : KnownBin bds_1185 := by
  intro b hb; simp only [bds_1185, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1098
theorem sub_1185 : ∀ b ∈ bds_1185, m_1185 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1185, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1185 : ∀ b ∈ bds_1185, canon b.1 g_1185 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1185, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1185 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1185 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1185 : dagCheckRootsF m_1185 g_1185 bds_1185 (dagRefF 0 (dagTraceF m_1185 s_1185 5 f_1185) l_1185 0) s_1185 5 = true := by decide +kernel
theorem nc_1185 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1185 g_1185 bds_1185 0 (dagTraceF m_1185 s_1185 5 f_1185) l_1185) k = true := by omega
theorem lb_1185 : LowerBin m_1185 s_1185 g_1185 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1185 sub_1185 gl_1185 rc_1185 nc_1185
def m_1030 : Nat := packedNum_49
def s_1030 : List Nat := [packedNum_50, packedNum_51, packedNum_52, 0xaa00aa]
def g_1030 : Nat := packedNum_53
def bds_1030 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1030 : KnownBin bds_1030 := by intro b hb; simp [bds_1030] at hb
theorem sub_1030 : ∀ b ∈ bds_1030, m_1030 &&& b.1 = b.1 := by intro b hb; simp [bds_1030] at hb
theorem gl_1030 : ∀ b ∈ bds_1030, canon b.1 g_1030 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1030] at hb
set_option maxRecDepth 10000 in
def f_1030 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1030 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1030 : dagCheckRootsF m_1030 g_1030 bds_1030 (dagRefF 1 (dagTraceF m_1030 s_1030 3 f_1030) l_1030 0) s_1030 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1030_0 : treeBlockF 0 1 (dagCheckNodeF m_1030 g_1030 bds_1030 1 (dagTraceF m_1030 s_1030 3 f_1030) l_1030) = true := by decide +kernel
theorem nc_1030 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1030 g_1030 bds_1030 1 (dagTraceF m_1030 s_1030 3 f_1030) l_1030) k = true := (fun _ h1 h2 => treeBlockF_at nb_1030_0 h1 h2)
theorem lb_1030 : LowerBin m_1030 s_1030 g_1030 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1030 sub_1030 gl_1030 rc_1030 nc_1030
def m_1176 : Nat := packedNum_54
def s_1176 : List Nat := [packedNum_55, packedNum_56, packedNum_49, packedNum_57, 0xaaaaaaaa]
def g_1176 : Nat := packedNum_58
def bds_1176 : List (Nat × List Nat × Nat × Nat) := [(m_1030, s_1030, 4, g_1030)]
theorem kn_1176 : KnownBin bds_1176 := by
  intro b hb; simp only [bds_1176, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1030
theorem sub_1176 : ∀ b ∈ bds_1176, m_1176 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1176, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1176 : ∀ b ∈ bds_1176, canon b.1 g_1176 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1176, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1176 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1176 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1176 : dagCheckRootsF m_1176 g_1176 bds_1176 (dagRefF 0 (dagTraceF m_1176 s_1176 4 f_1176) l_1176 0) s_1176 4 = true := by decide +kernel
theorem nc_1176 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1176 g_1176 bds_1176 0 (dagTraceF m_1176 s_1176 4 f_1176) l_1176) k = true := by omega
theorem lb_1176 : LowerBin m_1176 s_1176 g_1176 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1176 sub_1176 gl_1176 rc_1176 nc_1176
def m_1189 : Nat := packedNum_59
def s_1189 : List Nat := [packedNum_60, packedNum_61, packedNum_46, packedNum_62, 0xff00ff]
def g_1189 : Nat := packedNum_63
def bds_1189 : List (Nat × List Nat × Nat × Nat) := [(m_1030, s_1030, 4, g_1030)]
theorem kn_1189 : KnownBin bds_1189 := by
  intro b hb; simp only [bds_1189, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1030
theorem sub_1189 : ∀ b ∈ bds_1189, m_1189 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1189, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1189 : ∀ b ∈ bds_1189, canon b.1 g_1189 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1189, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1189 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1189 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1189 : dagCheckRootsF m_1189 g_1189 bds_1189 (dagRefF 0 (dagTraceF m_1189 s_1189 4 f_1189) l_1189 0) s_1189 4 = true := by decide +kernel
theorem nc_1189 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1189 g_1189 bds_1189 0 (dagTraceF m_1189 s_1189 4 f_1189) l_1189) k = true := by omega
theorem lb_1189 : LowerBin m_1189 s_1189 g_1189 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1189 sub_1189 gl_1189 rc_1189 nc_1189
def m_1023 : Nat := packedNum_64
def s_1023 : List Nat := [packedNum_65, packedNum_66, packedNum_67, 0x30303030]
def g_1023 : Nat := packedNum_68
def bds_1023 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1023 : KnownBin bds_1023 := by intro b hb; simp [bds_1023] at hb
theorem sub_1023 : ∀ b ∈ bds_1023, m_1023 &&& b.1 = b.1 := by intro b hb; simp [bds_1023] at hb
theorem gl_1023 : ∀ b ∈ bds_1023, canon b.1 g_1023 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1023] at hb
set_option maxRecDepth 10000 in
def f_1023 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1023 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1023 : dagCheckRootsF m_1023 g_1023 bds_1023 (dagRefF 1 (dagTraceF m_1023 s_1023 3 f_1023) l_1023 0) s_1023 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1023_0 : treeBlockF 0 1 (dagCheckNodeF m_1023 g_1023 bds_1023 1 (dagTraceF m_1023 s_1023 3 f_1023) l_1023) = true := by decide +kernel
theorem nc_1023 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1023 g_1023 bds_1023 1 (dagTraceF m_1023 s_1023 3 f_1023) l_1023) k = true := (fun _ h1 h2 => treeBlockF_at nb_1023_0 h1 h2)
theorem lb_1023 : LowerBin m_1023 s_1023 g_1023 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1023 sub_1023 gl_1023 rc_1023 nc_1023
def m_1181 : Nat := packedNum_69
def s_1181 : List Nat := [packedNum_70, packedNum_45, packedNum_61, packedNum_71, 0x33333333]
def g_1181 : Nat := packedNum_72
def bds_1181 : List (Nat × List Nat × Nat × Nat) := [(m_1023, s_1023, 4, g_1023)]
theorem kn_1181 : KnownBin bds_1181 := by
  intro b hb; simp only [bds_1181, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1023
theorem sub_1181 : ∀ b ∈ bds_1181, m_1181 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1181, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1181 : ∀ b ∈ bds_1181, canon b.1 g_1181 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1181, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1181 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1181 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1181 : dagCheckRootsF m_1181 g_1181 bds_1181 (dagRefF 0 (dagTraceF m_1181 s_1181 4 f_1181) l_1181 0) s_1181 4 = true := by decide +kernel
theorem nc_1181 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1181 g_1181 bds_1181 0 (dagTraceF m_1181 s_1181 4 f_1181) l_1181) k = true := by omega
theorem lb_1181 : LowerBin m_1181 s_1181 g_1181 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1181 sub_1181 gl_1181 rc_1181 nc_1181
def m_1211 : Nat := packedNum_13
def s_1211 : List Nat := [packedNum_73, packedNum_69, packedNum_43, packedNum_59, packedNum_74, 0xffffffff]
def g_1211 : Nat := packedNum_75
def bds_1211 : List (Nat × List Nat × Nat × Nat) := [(m_1196, s_1196, 6, g_1196), (m_1180, s_1180, 6, g_1180), (m_1185, s_1185, 6, g_1185), (m_1176, s_1176, 5, g_1176), (m_1189, s_1189, 5, g_1189), (m_1181, s_1181, 5, g_1181), (m_1030, s_1030, 4, g_1030)]
theorem kn_1211 : KnownBin bds_1211 := by
  intro b hb; simp only [bds_1211, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1196
  · exact lb_1180
  · exact lb_1185
  · exact lb_1176
  · exact lb_1189
  · exact lb_1181
  · exact lb_1030
theorem sub_1211 : ∀ b ∈ bds_1211, m_1211 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1211, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1211 : ∀ b ∈ bds_1211, canon b.1 g_1211 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1211, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1211 : Nat → Nat × Nat := unpackForestF packedNum_76 4 10
set_option maxRecDepth 10000 in
def l_1211 : Nat → Nat → Option Nat := unpackLinksF packedNum_77 packedNum_78 8 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_1211 : dagCheckRootsF m_1211 g_1211 bds_1211 (dagRefF 15 (dagTraceF m_1211 s_1211 7 f_1211) l_1211 0) s_1211 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1211_0 : treeBlockF 0 15 (dagCheckNodeF m_1211 g_1211 bds_1211 15 (dagTraceF m_1211 s_1211 7 f_1211) l_1211) = true := by decide +kernel
theorem nc_1211 : ∀ k, 0 ≤ k → k < 15 → (dagCheckNodeF m_1211 g_1211 bds_1211 15 (dagTraceF m_1211 s_1211 7 f_1211) l_1211) k = true := (fun _ h1 h2 => treeBlockF_at nb_1211_0 h1 h2)
theorem lb_1211 : LowerBin m_1211 s_1211 g_1211 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1211 sub_1211 gl_1211 rc_1211 nc_1211
def m_776 : Nat := packedNum_79
def s_776 : List Nat := [packedNum_80, packedNum_81, packedNum_82]
def g_776 : Nat := packedNum_83
def bds_776 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_776 : KnownBin bds_776 := by intro b hb; simp [bds_776] at hb
theorem sub_776 : ∀ b ∈ bds_776, m_776 &&& b.1 = b.1 := by intro b hb; simp [bds_776] at hb
theorem gl_776 : ∀ b ∈ bds_776, canon b.1 g_776 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_776] at hb
set_option maxRecDepth 10000 in
def f_776 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_776 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_776 : dagCheckRootsF m_776 g_776 bds_776 (dagRefF 1 (dagTraceF m_776 s_776 3 f_776) l_776 0) s_776 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_776_0 : treeBlockF 0 1 (dagCheckNodeF m_776 g_776 bds_776 1 (dagTraceF m_776 s_776 3 f_776) l_776) = true := by decide +kernel
theorem nc_776 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_776 g_776 bds_776 1 (dagTraceF m_776 s_776 3 f_776) l_776) k = true := (fun _ h1 h2 => treeBlockF_at nb_776_0 h1 h2)
theorem lb_776 : LowerBin m_776 s_776 g_776 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_776 sub_776 gl_776 rc_776 nc_776
def m_1079 : Nat := packedNum_84
def s_1079 : List Nat := [packedNum_85, packedNum_86, packedNum_79, packedNum_87]
def g_1079 : Nat := packedNum_88
def bds_1079 : List (Nat × List Nat × Nat × Nat) := [(m_776, s_776, 4, g_776)]
theorem kn_1079 : KnownBin bds_1079 := by
  intro b hb; simp only [bds_1079, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_776
theorem sub_1079 : ∀ b ∈ bds_1079, m_1079 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1079, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1079 : ∀ b ∈ bds_1079, canon b.1 g_1079 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1079, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1079 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1079 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1079 : dagCheckRootsF m_1079 g_1079 bds_1079 (dagRefF 0 (dagTraceF m_1079 s_1079 4 f_1079) l_1079 0) s_1079 4 = true := by decide +kernel
theorem nc_1079 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1079 g_1079 bds_1079 0 (dagTraceF m_1079 s_1079 4 f_1079) l_1079) k = true := by omega
theorem lb_1079 : LowerBin m_1079 s_1079 g_1079 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1079 sub_1079 gl_1079 rc_1079 nc_1079
def m_1195 : Nat := packedNum_89
def s_1195 : List Nat := [packedNum_90, packedNum_91, packedNum_92, packedNum_93, packedNum_94]
def g_1195 : Nat := packedNum_95
def bds_1195 : List (Nat × List Nat × Nat × Nat) := [(m_1079, s_1079, 5, g_1079)]
theorem kn_1195 : KnownBin bds_1195 := by
  intro b hb; simp only [bds_1195, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1079
theorem sub_1195 : ∀ b ∈ bds_1195, m_1195 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1195, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1195 : ∀ b ∈ bds_1195, canon b.1 g_1195 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1195, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1195 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1195 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1195 : dagCheckRootsF m_1195 g_1195 bds_1195 (dagRefF 0 (dagTraceF m_1195 s_1195 5 f_1195) l_1195 0) s_1195 5 = true := by decide +kernel
theorem nc_1195 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1195 g_1195 bds_1195 0 (dagTraceF m_1195 s_1195 5 f_1195) l_1195) k = true := by omega
theorem lb_1195 : LowerBin m_1195 s_1195 g_1195 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1195 sub_1195 gl_1195 rc_1195 nc_1195
def m_1156 : Nat := packedNum_96
def s_1156 : List Nat := [packedNum_97, packedNum_98, packedNum_99, packedNum_100, 0xaaaaaaaa]
def g_1156 : Nat := packedNum_101
def bds_1156 : List (Nat × List Nat × Nat × Nat) := [(m_1079, s_1079, 5, g_1079)]
theorem kn_1156 : KnownBin bds_1156 := by
  intro b hb; simp only [bds_1156, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1079
theorem sub_1156 : ∀ b ∈ bds_1156, m_1156 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1156, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1156 : ∀ b ∈ bds_1156, canon b.1 g_1156 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1156, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1156 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1156 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1156 : dagCheckRootsF m_1156 g_1156 bds_1156 (dagRefF 0 (dagTraceF m_1156 s_1156 5 f_1156) l_1156 0) s_1156 5 = true := by decide +kernel
theorem nc_1156 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1156 g_1156 bds_1156 0 (dagTraceF m_1156 s_1156 5 f_1156) l_1156) k = true := by omega
theorem lb_1156 : LowerBin m_1156 s_1156 g_1156 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1156 sub_1156 gl_1156 rc_1156 nc_1156
def m_1104 : Nat := packedNum_93
def s_1104 : List Nat := [packedNum_102, packedNum_103, packedNum_104, packedNum_105]
def g_1104 : Nat := packedNum_106
def bds_1104 : List (Nat × List Nat × Nat × Nat) := [(m_776, s_776, 4, g_776)]
theorem kn_1104 : KnownBin bds_1104 := by
  intro b hb; simp only [bds_1104, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_776
theorem sub_1104 : ∀ b ∈ bds_1104, m_1104 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1104, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1104 : ∀ b ∈ bds_1104, canon b.1 g_1104 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1104, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1104 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1104 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1104 : dagCheckRootsF m_1104 g_1104 bds_1104 (dagRefF 0 (dagTraceF m_1104 s_1104 4 f_1104) l_1104 0) s_1104 4 = true := by decide +kernel
theorem nc_1104 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1104 g_1104 bds_1104 0 (dagTraceF m_1104 s_1104 4 f_1104) l_1104) k = true := by omega
theorem lb_1104 : LowerBin m_1104 s_1104 g_1104 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1104 sub_1104 gl_1104 rc_1104 nc_1104
def m_1169 : Nat := packedNum_107
def s_1169 : List Nat := [packedNum_108, packedNum_109, packedNum_110, packedNum_111, 0xff00ff]
def g_1169 : Nat := packedNum_112
def bds_1169 : List (Nat × List Nat × Nat × Nat) := [(m_1104, s_1104, 5, g_1104)]
theorem kn_1169 : KnownBin bds_1169 := by
  intro b hb; simp only [bds_1169, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1104
theorem sub_1169 : ∀ b ∈ bds_1169, m_1169 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1169, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1169 : ∀ b ∈ bds_1169, canon b.1 g_1169 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1169, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1169 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1169 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1169 : dagCheckRootsF m_1169 g_1169 bds_1169 (dagRefF 0 (dagTraceF m_1169 s_1169 5 f_1169) l_1169 0) s_1169 5 = true := by decide +kernel
theorem nc_1169 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1169 g_1169 bds_1169 0 (dagTraceF m_1169 s_1169 5 f_1169) l_1169) k = true := by omega
theorem lb_1169 : LowerBin m_1169 s_1169 g_1169 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1169 sub_1169 gl_1169 rc_1169 nc_1169
def m_954 : Nat := packedNum_113
def s_954 : List Nat := [packedNum_114, packedNum_115, packedNum_116, 0x55005500]
def g_954 : Nat := packedNum_117
def bds_954 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_954 : KnownBin bds_954 := by intro b hb; simp [bds_954] at hb
theorem sub_954 : ∀ b ∈ bds_954, m_954 &&& b.1 = b.1 := by intro b hb; simp [bds_954] at hb
theorem gl_954 : ∀ b ∈ bds_954, canon b.1 g_954 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_954] at hb
set_option maxRecDepth 10000 in
def f_954 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_954 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_954 : dagCheckRootsF m_954 g_954 bds_954 (dagRefF 1 (dagTraceF m_954 s_954 3 f_954) l_954 0) s_954 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_954_0 : treeBlockF 0 1 (dagCheckNodeF m_954 g_954 bds_954 1 (dagTraceF m_954 s_954 3 f_954) l_954) = true := by decide +kernel
theorem nc_954 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_954 g_954 bds_954 1 (dagTraceF m_954 s_954 3 f_954) l_954) k = true := (fun _ h1 h2 => treeBlockF_at nb_954_0 h1 h2)
theorem lb_954 : LowerBin m_954 s_954 g_954 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_954 sub_954 gl_954 rc_954 nc_954
def m_1157 : Nat := packedNum_118
def s_1157 : List Nat := [packedNum_119, packedNum_120, packedNum_108, packedNum_121, 0x55555555]
def g_1157 : Nat := packedNum_122
def bds_1157 : List (Nat × List Nat × Nat × Nat) := [(m_954, s_954, 4, g_954)]
theorem kn_1157 : KnownBin bds_1157 := by
  intro b hb; simp only [bds_1157, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_954
theorem sub_1157 : ∀ b ∈ bds_1157, m_1157 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1157, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1157 : ∀ b ∈ bds_1157, canon b.1 g_1157 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1157, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1157 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1157 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1157 : dagCheckRootsF m_1157 g_1157 bds_1157 (dagRefF 0 (dagTraceF m_1157 s_1157 4 f_1157) l_1157 0) s_1157 4 = true := by decide +kernel
theorem nc_1157 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1157 g_1157 bds_1157 0 (dagTraceF m_1157 s_1157 4 f_1157) l_1157) k = true := by omega
theorem lb_1157 : LowerBin m_1157 s_1157 g_1157 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1157 sub_1157 gl_1157 rc_1157 nc_1157
def m_949 : Nat := packedNum_123
def s_949 : List Nat := [packedNum_124, packedNum_125, packedNum_126, 0xc0c0c0c]
def g_949 : Nat := packedNum_127
def bds_949 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_949 : KnownBin bds_949 := by intro b hb; simp [bds_949] at hb
theorem sub_949 : ∀ b ∈ bds_949, m_949 &&& b.1 = b.1 := by intro b hb; simp [bds_949] at hb
theorem gl_949 : ∀ b ∈ bds_949, canon b.1 g_949 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_949] at hb
set_option maxRecDepth 10000 in
def f_949 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_949 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_949 : dagCheckRootsF m_949 g_949 bds_949 (dagRefF 1 (dagTraceF m_949 s_949 3 f_949) l_949 0) s_949 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_949_0 : treeBlockF 0 1 (dagCheckNodeF m_949 g_949 bds_949 1 (dagTraceF m_949 s_949 3 f_949) l_949) = true := by decide +kernel
theorem nc_949 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_949 g_949 bds_949 1 (dagTraceF m_949 s_949 3 f_949) l_949) k = true := (fun _ h1 h2 => treeBlockF_at nb_949_0 h1 h2)
theorem lb_949 : LowerBin m_949 s_949 g_949 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_949 sub_949 gl_949 rc_949 nc_949
def m_1160 : Nat := packedNum_128
def s_1160 : List Nat := [packedNum_129, packedNum_123, packedNum_130, packedNum_131, 0xcccccccc]
def g_1160 : Nat := packedNum_132
def bds_1160 : List (Nat × List Nat × Nat × Nat) := [(m_949, s_949, 4, g_949)]
theorem kn_1160 : KnownBin bds_1160 := by
  intro b hb; simp only [bds_1160, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_949
theorem sub_1160 : ∀ b ∈ bds_1160, m_1160 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1160, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1160 : ∀ b ∈ bds_1160, canon b.1 g_1160 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1160, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1160 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1160 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1160 : dagCheckRootsF m_1160 g_1160 bds_1160 (dagRefF 0 (dagTraceF m_1160 s_1160 4 f_1160) l_1160 0) s_1160 4 = true := by decide +kernel
theorem nc_1160 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1160 g_1160 bds_1160 0 (dagTraceF m_1160 s_1160 4 f_1160) l_1160) k = true := by omega
theorem lb_1160 : LowerBin m_1160 s_1160 g_1160 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1160 sub_1160 gl_1160 rc_1160 nc_1160
def m_1165 : Nat := packedNum_133
def s_1165 : List Nat := [packedNum_120, packedNum_134, packedNum_110, packedNum_135, 0xf0f0f0f]
def g_1165 : Nat := packedNum_136
def bds_1165 : List (Nat × List Nat × Nat × Nat) := [(m_949, s_949, 4, g_949)]
theorem kn_1165 : KnownBin bds_1165 := by
  intro b hb; simp only [bds_1165, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_949
theorem sub_1165 : ∀ b ∈ bds_1165, m_1165 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1165, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1165 : ∀ b ∈ bds_1165, canon b.1 g_1165 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1165, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1165 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1165 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1165 : dagCheckRootsF m_1165 g_1165 bds_1165 (dagRefF 0 (dagTraceF m_1165 s_1165 4 f_1165) l_1165 0) s_1165 4 = true := by decide +kernel
theorem nc_1165 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1165 g_1165 bds_1165 0 (dagTraceF m_1165 s_1165 4 f_1165) l_1165) k = true := by omega
theorem lb_1165 : LowerBin m_1165 s_1165 g_1165 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1165 sub_1165 gl_1165 rc_1165 nc_1165
def m_1209 : Nat := packedNum_12
def s_1209 : List Nat := [packedNum_118, packedNum_137, packedNum_133, packedNum_107, packedNum_138, 0xffffffff]
def g_1209 : Nat := packedNum_139
def bds_1209 : List (Nat × List Nat × Nat × Nat) := [(m_1195, s_1195, 6, g_1195), (m_1156, s_1156, 6, g_1156), (m_1169, s_1169, 6, g_1169), (m_1157, s_1157, 5, g_1157), (m_1160, s_1160, 5, g_1160), (m_1165, s_1165, 5, g_1165), (m_949, s_949, 4, g_949)]
theorem kn_1209 : KnownBin bds_1209 := by
  intro b hb; simp only [bds_1209, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1195
  · exact lb_1156
  · exact lb_1169
  · exact lb_1157
  · exact lb_1160
  · exact lb_1165
  · exact lb_949
theorem sub_1209 : ∀ b ∈ bds_1209, m_1209 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1209, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1209 : ∀ b ∈ bds_1209, canon b.1 g_1209 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1209, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1209 : Nat → Nat × Nat := unpackForestF packedNum_140 4 10
set_option maxRecDepth 10000 in
def l_1209 : Nat → Nat → Option Nat := unpackLinksF packedNum_77 packedNum_141 8 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_1209 : dagCheckRootsF m_1209 g_1209 bds_1209 (dagRefF 15 (dagTraceF m_1209 s_1209 7 f_1209) l_1209 0) s_1209 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1209_0 : treeBlockF 0 15 (dagCheckNodeF m_1209 g_1209 bds_1209 15 (dagTraceF m_1209 s_1209 7 f_1209) l_1209) = true := by decide +kernel
theorem nc_1209 : ∀ k, 0 ≤ k → k < 15 → (dagCheckNodeF m_1209 g_1209 bds_1209 15 (dagTraceF m_1209 s_1209 7 f_1209) l_1209) k = true := (fun _ h1 h2 => treeBlockF_at nb_1209_0 h1 h2)
theorem lb_1209 : LowerBin m_1209 s_1209 g_1209 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1209 sub_1209 gl_1209 rc_1209 nc_1209
def m_913 : Nat := packedNum_142
def s_913 : List Nat := [packedNum_143, packedNum_144, packedNum_145, packedNum_146]
def g_913 : Nat := packedNum_147
def bds_913 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_913 : KnownBin bds_913 := by intro b hb; simp [bds_913] at hb
theorem sub_913 : ∀ b ∈ bds_913, m_913 &&& b.1 = b.1 := by intro b hb; simp [bds_913] at hb
theorem gl_913 : ∀ b ∈ bds_913, canon b.1 g_913 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_913] at hb
set_option maxRecDepth 10000 in
def f_913 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_913 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_913 : dagCheckRootsF m_913 g_913 bds_913 (dagRefF 1 (dagTraceF m_913 s_913 3 f_913) l_913 0) s_913 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_913_0 : treeBlockF 0 1 (dagCheckNodeF m_913 g_913 bds_913 1 (dagTraceF m_913 s_913 3 f_913) l_913) = true := by decide +kernel
theorem nc_913 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_913 g_913 bds_913 1 (dagTraceF m_913 s_913 3 f_913) l_913) k = true := (fun _ h1 h2 => treeBlockF_at nb_913_0 h1 h2)
theorem lb_913 : LowerBin m_913 s_913 g_913 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_913 sub_913 gl_913 rc_913 nc_913
def m_1152 : Nat := packedNum_148
def s_1152 : List Nat := [packedNum_149, packedNum_150, packedNum_151, packedNum_152, packedNum_153]
def g_1152 : Nat := packedNum_154
def bds_1152 : List (Nat × List Nat × Nat × Nat) := [(m_913, s_913, 4, g_913)]
theorem kn_1152 : KnownBin bds_1152 := by
  intro b hb; simp only [bds_1152, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_913
theorem sub_1152 : ∀ b ∈ bds_1152, m_1152 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1152, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1152 : ∀ b ∈ bds_1152, canon b.1 g_1152 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1152, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1152 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1152 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1152 : dagCheckRootsF m_1152 g_1152 bds_1152 (dagRefF 0 (dagTraceF m_1152 s_1152 4 f_1152) l_1152 0) s_1152 4 = true := by decide +kernel
theorem nc_1152 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1152 g_1152 bds_1152 0 (dagTraceF m_1152 s_1152 4 f_1152) l_1152) k = true := by omega
theorem lb_1152 : LowerBin m_1152 s_1152 g_1152 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1152 sub_1152 gl_1152 rc_1152 nc_1152
def m_1048 : Nat := packedNum_155
def s_1048 : List Nat := [packedNum_156, packedNum_157, packedNum_158, packedNum_87]
def g_1048 : Nat := packedNum_159
def bds_1048 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1048 : KnownBin bds_1048 := by intro b hb; simp [bds_1048] at hb
theorem sub_1048 : ∀ b ∈ bds_1048, m_1048 &&& b.1 = b.1 := by intro b hb; simp [bds_1048] at hb
theorem gl_1048 : ∀ b ∈ bds_1048, canon b.1 g_1048 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1048] at hb
set_option maxRecDepth 10000 in
def f_1048 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1048 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1048 : dagCheckRootsF m_1048 g_1048 bds_1048 (dagRefF 1 (dagTraceF m_1048 s_1048 3 f_1048) l_1048 0) s_1048 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1048_0 : treeBlockF 0 1 (dagCheckNodeF m_1048 g_1048 bds_1048 1 (dagTraceF m_1048 s_1048 3 f_1048) l_1048) = true := by decide +kernel
theorem nc_1048 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1048 g_1048 bds_1048 1 (dagTraceF m_1048 s_1048 3 f_1048) l_1048) k = true := (fun _ h1 h2 => treeBlockF_at nb_1048_0 h1 h2)
theorem lb_1048 : LowerBin m_1048 s_1048 g_1048 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1048 sub_1048 gl_1048 rc_1048 nc_1048
def m_1191 : Nat := packedNum_160
def s_1191 : List Nat := [packedNum_161, packedNum_162, packedNum_163, packedNum_164, packedNum_94]
def g_1191 : Nat := packedNum_165
def bds_1191 : List (Nat × List Nat × Nat × Nat) := [(m_1048, s_1048, 4, g_1048)]
theorem kn_1191 : KnownBin bds_1191 := by
  intro b hb; simp only [bds_1191, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1048
theorem sub_1191 : ∀ b ∈ bds_1191, m_1191 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1191, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1191 : ∀ b ∈ bds_1191, canon b.1 g_1191 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1191, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1191 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1191 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1191 : dagCheckRootsF m_1191 g_1191 bds_1191 (dagRefF 0 (dagTraceF m_1191 s_1191 4 f_1191) l_1191 0) s_1191 4 = true := by decide +kernel
theorem nc_1191 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1191 g_1191 bds_1191 0 (dagTraceF m_1191 s_1191 4 f_1191) l_1191) k = true := by omega
theorem lb_1191 : LowerBin m_1191 s_1191 g_1191 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1191 sub_1191 gl_1191 rc_1191 nc_1191
def m_907 : Nat := packedNum_166
def s_907 : List Nat := [packedNum_167, packedNum_168, packedNum_169, packedNum_170]
def g_907 : Nat := packedNum_171
def bds_907 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_907 : KnownBin bds_907 := by intro b hb; simp [bds_907] at hb
theorem sub_907 : ∀ b ∈ bds_907, m_907 &&& b.1 = b.1 := by intro b hb; simp [bds_907] at hb
theorem gl_907 : ∀ b ∈ bds_907, canon b.1 g_907 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_907] at hb
set_option maxRecDepth 10000 in
def f_907 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_907 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_907 : dagCheckRootsF m_907 g_907 bds_907 (dagRefF 1 (dagTraceF m_907 s_907 3 f_907) l_907 0) s_907 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_907_0 : treeBlockF 0 1 (dagCheckNodeF m_907 g_907 bds_907 1 (dagTraceF m_907 s_907 3 f_907) l_907) = true := by decide +kernel
theorem nc_907 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_907 g_907 bds_907 1 (dagTraceF m_907 s_907 3 f_907) l_907) k = true := (fun _ h1 h2 => treeBlockF_at nb_907_0 h1 h2)
theorem lb_907 : LowerBin m_907 s_907 g_907 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_907 sub_907 gl_907 rc_907 nc_907
def m_1148 : Nat := packedNum_172
def s_1148 : List Nat := [packedNum_173, packedNum_174, packedNum_175, packedNum_176, packedNum_177]
def g_1148 : Nat := packedNum_178
def bds_1148 : List (Nat × List Nat × Nat × Nat) := [(m_907, s_907, 4, g_907)]
theorem kn_1148 : KnownBin bds_1148 := by
  intro b hb; simp only [bds_1148, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_907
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
def m_1144 : Nat := packedNum_179
def s_1144 : List Nat := [packedNum_180, packedNum_181, packedNum_182, packedNum_131, packedNum_36]
def g_1144 : Nat := packedNum_183
def bds_1144 : List (Nat × List Nat × Nat × Nat) := [(m_907, s_907, 4, g_907)]
theorem kn_1144 : KnownBin bds_1144 := by
  intro b hb; simp only [bds_1144, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_907
theorem sub_1144 : ∀ b ∈ bds_1144, m_1144 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1144, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1144 : ∀ b ∈ bds_1144, canon b.1 g_1144 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1144, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1144 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1144 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1144 : dagCheckRootsF m_1144 g_1144 bds_1144 (dagRefF 0 (dagTraceF m_1144 s_1144 4 f_1144) l_1144 0) s_1144 4 = true := by decide +kernel
theorem nc_1144 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1144 g_1144 bds_1144 0 (dagTraceF m_1144 s_1144 4 f_1144) l_1144) k = true := by omega
theorem lb_1144 : LowerBin m_1144 s_1144 g_1144 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1144 sub_1144 gl_1144 rc_1144 nc_1144
def m_1140 : Nat := packedNum_184
def s_1140 : List Nat := [packedNum_185, packedNum_186, packedNum_187, packedNum_100, packedNum_57]
def g_1140 : Nat := packedNum_188
def bds_1140 : List (Nat × List Nat × Nat × Nat) := [(m_1048, s_1048, 4, g_1048)]
theorem kn_1140 : KnownBin bds_1140 := by
  intro b hb; simp only [bds_1140, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1048
theorem sub_1140 : ∀ b ∈ bds_1140, m_1140 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1140, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1140 : ∀ b ∈ bds_1140, canon b.1 g_1140 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1140, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1140 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1140 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1140 : dagCheckRootsF m_1140 g_1140 bds_1140 (dagRefF 0 (dagTraceF m_1140 s_1140 4 f_1140) l_1140 0) s_1140 4 = true := by decide +kernel
theorem nc_1140 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1140 g_1140 bds_1140 0 (dagTraceF m_1140 s_1140 4 f_1140) l_1140) k = true := by omega
theorem lb_1140 : LowerBin m_1140 s_1140 g_1140 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1140 sub_1140 gl_1140 rc_1140 nc_1140
def m_1110 : Nat := packedNum_189
def s_1110 : List Nat := [packedNum_190, packedNum_191, packedNum_192, packedNum_193]
def g_1110 : Nat := packedNum_194
def bds_1110 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1110 : KnownBin bds_1110 := by intro b hb; simp [bds_1110] at hb
theorem sub_1110 : ∀ b ∈ bds_1110, m_1110 &&& b.1 = b.1 := by intro b hb; simp [bds_1110] at hb
theorem gl_1110 : ∀ b ∈ bds_1110, canon b.1 g_1110 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1110] at hb
set_option maxRecDepth 10000 in
def f_1110 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1110 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1110 : dagCheckRootsF m_1110 g_1110 bds_1110 (dagRefF 1 (dagTraceF m_1110 s_1110 3 f_1110) l_1110 0) s_1110 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1110_0 : treeBlockF 0 1 (dagCheckNodeF m_1110 g_1110 bds_1110 1 (dagTraceF m_1110 s_1110 3 f_1110) l_1110) = true := by decide +kernel
theorem nc_1110 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1110 g_1110 bds_1110 1 (dagTraceF m_1110 s_1110 3 f_1110) l_1110) k = true := (fun _ h1 h2 => treeBlockF_at nb_1110_0 h1 h2)
theorem lb_1110 : LowerBin m_1110 s_1110 g_1110 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1110 sub_1110 gl_1110 rc_1110 nc_1110
def m_1171 : Nat := packedNum_195
def s_1171 : List Nat := [packedNum_196, packedNum_197, packedNum_198, packedNum_199, packedNum_30]
def g_1171 : Nat := packedNum_200
def bds_1171 : List (Nat × List Nat × Nat × Nat) := [(m_1110, s_1110, 4, g_1110)]
theorem kn_1171 : KnownBin bds_1171 := by
  intro b hb; simp only [bds_1171, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1110
theorem sub_1171 : ∀ b ∈ bds_1171, m_1171 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1171, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1171 : ∀ b ∈ bds_1171, canon b.1 g_1171 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1171, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1171 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1171 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1171 : dagCheckRootsF m_1171 g_1171 bds_1171 (dagRefF 0 (dagTraceF m_1171 s_1171 4 f_1171) l_1171 0) s_1171 4 = true := by decide +kernel
theorem nc_1171 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1171 g_1171 bds_1171 0 (dagTraceF m_1171 s_1171 4 f_1171) l_1171) k = true := by omega
theorem lb_1171 : LowerBin m_1171 s_1171 g_1171 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1171 sub_1171 gl_1171 rc_1171 nc_1171
def m_926 : Nat := packedNum_201
def s_926 : List Nat := [packedNum_202, packedNum_203, packedNum_204, packedNum_205]
def g_926 : Nat := packedNum_206
def bds_926 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_926 : KnownBin bds_926 := by intro b hb; simp [bds_926] at hb
theorem sub_926 : ∀ b ∈ bds_926, m_926 &&& b.1 = b.1 := by intro b hb; simp [bds_926] at hb
theorem gl_926 : ∀ b ∈ bds_926, canon b.1 g_926 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_926] at hb
set_option maxRecDepth 10000 in
def f_926 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_926 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_926 : dagCheckRootsF m_926 g_926 bds_926 (dagRefF 1 (dagTraceF m_926 s_926 3 f_926) l_926 0) s_926 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_926_0 : treeBlockF 0 1 (dagCheckNodeF m_926 g_926 bds_926 1 (dagTraceF m_926 s_926 3 f_926) l_926) = true := by decide +kernel
theorem nc_926 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_926 g_926 bds_926 1 (dagTraceF m_926 s_926 3 f_926) l_926) k = true := (fun _ h1 h2 => treeBlockF_at nb_926_0 h1 h2)
theorem lb_926 : LowerBin m_926 s_926 g_926 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_926 sub_926 gl_926 rc_926 nc_926
def m_982 : Nat := packedNum_207
def s_982 : List Nat := [packedNum_208, packedNum_209, packedNum_210, packedNum_23]
def g_982 : Nat := packedNum_211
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
def m_1207 : Nat := packedNum_11
def s_1207 : List Nat := [packedNum_212, packedNum_213, packedNum_214, packedNum_215, packedNum_138, packedNum_74]
def g_1207 : Nat := packedNum_216
def bds_1207 : List (Nat × List Nat × Nat × Nat) := [(m_1152, s_1152, 5, g_1152), (m_1191, s_1191, 5, g_1191), (m_1148, s_1148, 5, g_1148), (m_1144, s_1144, 5, g_1144), (m_1140, s_1140, 5, g_1140), (m_1171, s_1171, 5, g_1171), (m_913, s_913, 4, g_913), (m_1048, s_1048, 4, g_1048), (m_907, s_907, 4, g_907), (m_926, s_926, 4, g_926), (m_1110, s_1110, 4, g_1110), (m_982, s_982, 4, g_982)]
theorem kn_1207 : KnownBin bds_1207 := by
  intro b hb; simp only [bds_1207, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1152
  · exact lb_1191
  · exact lb_1148
  · exact lb_1144
  · exact lb_1140
  · exact lb_1171
  · exact lb_913
  · exact lb_1048
  · exact lb_907
  · exact lb_926
  · exact lb_1110
  · exact lb_982
theorem sub_1207 : ∀ b ∈ bds_1207, m_1207 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1207, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1207 : ∀ b ∈ bds_1207, canon b.1 g_1207 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1207, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1207 : Nat → Nat × Nat := unpackForestF packedNum_217 4 11
set_option maxRecDepth 10000 in
def l_1207 : Nat → Nat → Option Nat := unpackLinksF packedNum_218 packedNum_219 9 4 11 4 5
set_option maxHeartbeats 0 in
theorem rc_1207 : dagCheckRootsF m_1207 g_1207 bds_1207 (dagRefF 16 (dagTraceF m_1207 s_1207 7 f_1207) l_1207 0) s_1207 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1207_0 : treeBlockF 0 16 (dagCheckNodeF m_1207 g_1207 bds_1207 16 (dagTraceF m_1207 s_1207 7 f_1207) l_1207) = true := by decide +kernel
theorem nc_1207 : ∀ k, 0 ≤ k → k < 16 → (dagCheckNodeF m_1207 g_1207 bds_1207 16 (dagTraceF m_1207 s_1207 7 f_1207) l_1207) k = true := (fun _ h1 h2 => treeBlockF_at nb_1207_0 h1 h2)
theorem lb_1207 : LowerBin m_1207 s_1207 g_1207 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1207 sub_1207 gl_1207 rc_1207 nc_1207
def m_1210 : Nat := packedNum_6
def s_1210 : List Nat := [packedNum_220, packedNum_221, packedNum_222, packedNum_223, packedNum_160, packedNum_89]
def g_1210 : Nat := packedNum_224
def bds_1210 : List (Nat × List Nat × Nat × Nat) := [(m_1195, s_1195, 6, g_1195)]
theorem kn_1210 : KnownBin bds_1210 := by
  intro b hb; simp only [bds_1210, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1195
theorem sub_1210 : ∀ b ∈ bds_1210, m_1210 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1210, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1210 : ∀ b ∈ bds_1210, canon b.1 g_1210 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1210, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1210 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1210 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1210 : dagCheckRootsF m_1210 g_1210 bds_1210 (dagRefF 0 (dagTraceF m_1210 s_1210 6 f_1210) l_1210 0) s_1210 6 = true := by decide +kernel
theorem nc_1210 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1210 g_1210 bds_1210 0 (dagTraceF m_1210 s_1210 6 f_1210) l_1210) k = true := by omega
theorem lb_1210 : LowerBin m_1210 s_1210 g_1210 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1210 sub_1210 gl_1210 rc_1210 nc_1210
def m_1208 : Nat := packedNum_5
def s_1208 : List Nat := [packedNum_225, packedNum_226, packedNum_227, packedNum_228, packedNum_195, packedNum_25]
def g_1208 : Nat := packedNum_229
def bds_1208 : List (Nat × List Nat × Nat × Nat) := [(m_1196, s_1196, 6, g_1196)]
theorem kn_1208 : KnownBin bds_1208 := by
  intro b hb; simp only [bds_1208, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1196
theorem sub_1208 : ∀ b ∈ bds_1208, m_1208 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1208, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1208 : ∀ b ∈ bds_1208, canon b.1 g_1208 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1208, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1208 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1208 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1208 : dagCheckRootsF m_1208 g_1208 bds_1208 (dagRefF 0 (dagTraceF m_1208 s_1208 6 f_1208) l_1208 0) s_1208 6 = true := by decide +kernel
theorem nc_1208 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1208 g_1208 bds_1208 0 (dagTraceF m_1208 s_1208 6 f_1208) l_1208) k = true := by omega
theorem lb_1208 : LowerBin m_1208 s_1208 g_1208 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1208 sub_1208 gl_1208 rc_1208 nc_1208
def m_1187 : Nat := packedNum_223
def s_1187 : List Nat := [packedNum_230, packedNum_231, packedNum_232, packedNum_164, packedNum_93]
def g_1187 : Nat := packedNum_233
def bds_1187 : List (Nat × List Nat × Nat × Nat) := [(m_1104, s_1104, 5, g_1104)]
theorem kn_1187 : KnownBin bds_1187 := by
  intro b hb; simp only [bds_1187, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1104
theorem sub_1187 : ∀ b ∈ bds_1187, m_1187 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1187, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1187 : ∀ b ∈ bds_1187, canon b.1 g_1187 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1187, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1187 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1187 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1187 : dagCheckRootsF m_1187 g_1187 bds_1187 (dagRefF 0 (dagTraceF m_1187 s_1187 5 f_1187) l_1187 0) s_1187 5 = true := by decide +kernel
theorem nc_1187 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1187 g_1187 bds_1187 0 (dagTraceF m_1187 s_1187 5 f_1187) l_1187) k = true := by omega
theorem lb_1187 : LowerBin m_1187 s_1187 g_1187 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1187 sub_1187 gl_1187 rc_1187 nc_1187
def m_1205 : Nat := packedNum_10
def s_1205 : List Nat := [packedNum_234, packedNum_235, packedNum_236, packedNum_215, packedNum_107, packedNum_59]
def g_1205 : Nat := packedNum_237
def bds_1205 : List (Nat × List Nat × Nat × Nat) := [(m_1187, s_1187, 6, g_1187)]
theorem kn_1205 : KnownBin bds_1205 := by
  intro b hb; simp only [bds_1205, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1187
theorem sub_1205 : ∀ b ∈ bds_1205, m_1205 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1205, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1205 : ∀ b ∈ bds_1205, canon b.1 g_1205 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1205, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1205 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1205 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1205 : dagCheckRootsF m_1205 g_1205 bds_1205 (dagRefF 0 (dagTraceF m_1205 s_1205 6 f_1205) l_1205 0) s_1205 6 = true := by decide +kernel
theorem nc_1205 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1205 g_1205 bds_1205 0 (dagTraceF m_1205 s_1205 6 f_1205) l_1205) k = true := by omega
theorem lb_1205 : LowerBin m_1205 s_1205 g_1205 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1205 sub_1205 gl_1205 rc_1205 nc_1205
def m_1174 : Nat := packedNum_238
def s_1174 : List Nat := [packedNum_239, packedNum_240, packedNum_241, packedNum_155, packedNum_84]
def g_1174 : Nat := packedNum_242
def bds_1174 : List (Nat × List Nat × Nat × Nat) := [(m_1079, s_1079, 5, g_1079)]
theorem kn_1174 : KnownBin bds_1174 := by
  intro b hb; simp only [bds_1174, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1079
theorem sub_1174 : ∀ b ∈ bds_1174, m_1174 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1174, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1174 : ∀ b ∈ bds_1174, canon b.1 g_1174 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1174, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1174 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1174 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1174 : dagCheckRootsF m_1174 g_1174 bds_1174 (dagRefF 0 (dagTraceF m_1174 s_1174 5 f_1174) l_1174 0) s_1174 5 = true := by decide +kernel
theorem nc_1174 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1174 g_1174 bds_1174 0 (dagTraceF m_1174 s_1174 5 f_1174) l_1174) k = true := by omega
theorem lb_1174 : LowerBin m_1174 s_1174 g_1174 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1174 sub_1174 gl_1174 rc_1174 nc_1174
def m_1198 : Nat := packedNum_0
def s_1198 : List Nat := [packedNum_243, packedNum_244, packedNum_245, packedNum_184, packedNum_96, packedNum_54]
def g_1198 : Nat := packedNum_246
def bds_1198 : List (Nat × List Nat × Nat × Nat) := [(m_1174, s_1174, 6, g_1174)]
theorem kn_1198 : KnownBin bds_1198 := by
  intro b hb; simp only [bds_1198, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1174
theorem sub_1198 : ∀ b ∈ bds_1198, m_1198 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1198, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1198 : ∀ b ∈ bds_1198, canon b.1 g_1198 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1198, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1198 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1198 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1198 : dagCheckRootsF m_1198 g_1198 bds_1198 (dagRefF 0 (dagTraceF m_1198 s_1198 6 f_1198) l_1198 0) s_1198 6 = true := by decide +kernel
theorem nc_1198 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1198 g_1198 bds_1198 0 (dagTraceF m_1198 s_1198 6 f_1198) l_1198) k = true := by omega
theorem lb_1198 : LowerBin m_1198 s_1198 g_1198 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1198 sub_1198 gl_1198 rc_1198 nc_1198
def m_1200 : Nat := packedNum_1
def s_1200 : List Nat := [packedNum_247, packedNum_248, packedNum_249, packedNum_179, packedNum_128, packedNum_32]
def g_1200 : Nat := packedNum_250
def bds_1200 : List (Nat × List Nat × Nat × Nat) := [(m_1180, s_1180, 6, g_1180)]
theorem kn_1200 : KnownBin bds_1200 := by
  intro b hb; simp only [bds_1200, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1180
theorem sub_1200 : ∀ b ∈ bds_1200, m_1200 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1200, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1200 : ∀ b ∈ bds_1200, canon b.1 g_1200 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1200, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1200 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1200 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1200 : dagCheckRootsF m_1200 g_1200 bds_1200 (dagRefF 0 (dagTraceF m_1200 s_1200 6 f_1200) l_1200 0) s_1200 6 = true := by decide +kernel
theorem nc_1200 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1200 g_1200 bds_1200 0 (dagTraceF m_1200 s_1200 6 f_1200) l_1200) k = true := by omega
theorem lb_1200 : LowerBin m_1200 s_1200 g_1200 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1200 sub_1200 gl_1200 rc_1200 nc_1200
def m_1203 : Nat := packedNum_9
def s_1203 : List Nat := [packedNum_251, packedNum_252, packedNum_236, packedNum_214, packedNum_133, packedNum_43]
def g_1203 : Nat := packedNum_253
def bds_1203 : List (Nat × List Nat × Nat × Nat) := [(m_1185, s_1185, 6, g_1185)]
theorem kn_1203 : KnownBin bds_1203 := by
  intro b hb; simp only [bds_1203, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1185
theorem sub_1203 : ∀ b ∈ bds_1203, m_1203 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1203, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1203 : ∀ b ∈ bds_1203, canon b.1 g_1203 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1203, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1203 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1203 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1203 : dagCheckRootsF m_1203 g_1203 bds_1203 (dagRefF 0 (dagTraceF m_1203 s_1203 6 f_1203) l_1203 0) s_1203 6 = true := by decide +kernel
theorem nc_1203 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1203 g_1203 bds_1203 0 (dagTraceF m_1203 s_1203 6 f_1203) l_1203) k = true := by omega
theorem lb_1203 : LowerBin m_1203 s_1203 g_1203 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1203 sub_1203 gl_1203 rc_1203 nc_1203
def m_1134 : Nat := packedNum_254
def s_1134 : List Nat := [packedNum_255, packedNum_256, packedNum_201, packedNum_257, packedNum_258]
def g_1134 : Nat := packedNum_206
def bds_1134 : List (Nat × List Nat × Nat × Nat) := [(m_926, s_926, 4, g_926)]
theorem kn_1134 : KnownBin bds_1134 := by
  intro b hb; simp only [bds_1134, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_926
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
def m_1128 : Nat := packedNum_259
def s_1128 : List Nat := [packedNum_260, packedNum_261, packedNum_149, packedNum_113, packedNum_262]
def g_1128 : Nat := packedNum_263
def bds_1128 : List (Nat × List Nat × Nat × Nat) := [(m_954, s_954, 4, g_954)]
theorem kn_1128 : KnownBin bds_1128 := by
  intro b hb; simp only [bds_1128, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_954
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
def m_953 : Nat := packedNum_264
def s_953 : List Nat := [packedNum_265, packedNum_266, packedNum_145, 0xaa00aa00]
def g_953 : Nat := packedNum_267
def bds_953 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_953 : KnownBin bds_953 := by intro b hb; simp [bds_953] at hb
theorem sub_953 : ∀ b ∈ bds_953, m_953 &&& b.1 = b.1 := by intro b hb; simp [bds_953] at hb
theorem gl_953 : ∀ b ∈ bds_953, canon b.1 g_953 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_953] at hb
set_option maxRecDepth 10000 in
def f_953 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_953 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_953 : dagCheckRootsF m_953 g_953 bds_953 (dagRefF 1 (dagTraceF m_953 s_953 3 f_953) l_953 0) s_953 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_953_0 : treeBlockF 0 1 (dagCheckNodeF m_953 g_953 bds_953 1 (dagTraceF m_953 s_953 3 f_953) l_953) = true := by decide +kernel
theorem nc_953 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_953 g_953 bds_953 1 (dagTraceF m_953 s_953 3 f_953) l_953) k = true := (fun _ h1 h2 => treeBlockF_at nb_953_0 h1 h2)
theorem lb_953 : LowerBin m_953 s_953 g_953 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_953 sub_953 gl_953 rc_953 nc_953
def m_1127 : Nat := packedNum_268
def s_1127 : List Nat := [packedNum_269, packedNum_270, packedNum_142, packedNum_264, packedNum_271]
def g_1127 : Nat := packedNum_272
def bds_1127 : List (Nat × List Nat × Nat × Nat) := [(m_953, s_953, 4, g_953)]
theorem kn_1127 : KnownBin bds_1127 := by
  intro b hb; simp only [bds_1127, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_953
theorem sub_1127 : ∀ b ∈ bds_1127, m_1127 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1127, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1127 : ∀ b ∈ bds_1127, canon b.1 g_1127 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1127, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1127 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1127 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1127 : dagCheckRootsF m_1127 g_1127 bds_1127 (dagRefF 0 (dagTraceF m_1127 s_1127 4 f_1127) l_1127 0) s_1127 4 = true := by decide +kernel
theorem nc_1127 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1127 g_1127 bds_1127 0 (dagTraceF m_1127 s_1127 4 f_1127) l_1127) k = true := by omega
theorem lb_1127 : LowerBin m_1127 s_1127 g_1127 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1127 sub_1127 gl_1127 rc_1127 nc_1127
def m_1204 : Nat := packedNum_3
def s_1204 : List Nat := [packedNum_259, packedNum_273, packedNum_274, packedNum_148, packedNum_275, packedNum_276]
def g_1204 : Nat := packedNum_277
def bds_1204 : List (Nat × List Nat × Nat × Nat) := [(m_1152, s_1152, 5, g_1152), (m_1134, s_1134, 5, g_1134), (m_1128, s_1128, 5, g_1128), (m_1127, s_1127, 5, g_1127)]
theorem kn_1204 : KnownBin bds_1204 := by
  intro b hb; simp only [bds_1204, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_1152
  · exact lb_1134
  · exact lb_1128
  · exact lb_1127
theorem sub_1204 : ∀ b ∈ bds_1204, m_1204 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1204, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1204 : ∀ b ∈ bds_1204, canon b.1 g_1204 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1204, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1204 : Nat → Nat × Nat := unpackForestF 0x3a703f 1 10
set_option maxRecDepth 10000 in
def l_1204 : Nat → Nat → Option Nat := unpackLinksF 0x119 0x3a703f 3 1 10 1 2
set_option maxHeartbeats 0 in
theorem rc_1204 : dagCheckRootsF m_1204 g_1204 bds_1204 (dagRefF 2 (dagTraceF m_1204 s_1204 6 f_1204) l_1204 0) s_1204 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1204_0 : treeBlockF 0 2 (dagCheckNodeF m_1204 g_1204 bds_1204 2 (dagTraceF m_1204 s_1204 6 f_1204) l_1204) = true := by decide +kernel
theorem nc_1204 : ∀ k, 0 ≤ k → k < 2 → (dagCheckNodeF m_1204 g_1204 bds_1204 2 (dagTraceF m_1204 s_1204 6 f_1204) l_1204) k = true := (fun _ h1 h2 => treeBlockF_at nb_1204_0 h1 h2)
theorem lb_1204 : LowerBin m_1204 s_1204 g_1204 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1204 sub_1204 gl_1204 rc_1204 nc_1204
def m_1125 : Nat := packedNum_278
def s_1125 : List Nat := [packedNum_279, packedNum_280, packedNum_174, packedNum_281, packedNum_64]
def g_1125 : Nat := packedNum_282
def bds_1125 : List (Nat × List Nat × Nat × Nat) := [(m_1023, s_1023, 4, g_1023)]
theorem kn_1125 : KnownBin bds_1125 := by
  intro b hb; simp only [bds_1125, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1023
theorem sub_1125 : ∀ b ∈ bds_1125, m_1125 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1125, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1125 : ∀ b ∈ bds_1125, canon b.1 g_1125 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1125, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1125 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1125 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1125 : dagCheckRootsF m_1125 g_1125 bds_1125 (dagRefF 0 (dagTraceF m_1125 s_1125 4 f_1125) l_1125 0) s_1125 4 = true := by decide +kernel
theorem nc_1125 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1125 g_1125 bds_1125 0 (dagTraceF m_1125 s_1125 4 f_1125) l_1125) k = true := by omega
theorem lb_1125 : LowerBin m_1125 s_1125 g_1125 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1125 sub_1125 gl_1125 rc_1125 nc_1125
def m_1022 : Nat := packedNum_283
def s_1022 : List Nat := [packedNum_284, packedNum_285, packedNum_170, 0xc0c0c0c0]
def g_1022 : Nat := packedNum_286
def bds_1022 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1022 : KnownBin bds_1022 := by intro b hb; simp [bds_1022] at hb
theorem sub_1022 : ∀ b ∈ bds_1022, m_1022 &&& b.1 = b.1 := by intro b hb; simp [bds_1022] at hb
theorem gl_1022 : ∀ b ∈ bds_1022, canon b.1 g_1022 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1022] at hb
set_option maxRecDepth 10000 in
def f_1022 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1022 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1022 : dagCheckRootsF m_1022 g_1022 bds_1022 (dagRefF 1 (dagTraceF m_1022 s_1022 3 f_1022) l_1022 0) s_1022 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1022_0 : treeBlockF 0 1 (dagCheckNodeF m_1022 g_1022 bds_1022 1 (dagTraceF m_1022 s_1022 3 f_1022) l_1022) = true := by decide +kernel
theorem nc_1022 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1022 g_1022 bds_1022 1 (dagTraceF m_1022 s_1022 3 f_1022) l_1022) k = true := (fun _ h1 h2 => treeBlockF_at nb_1022_0 h1 h2)
theorem lb_1022 : LowerBin m_1022 s_1022 g_1022 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1022 sub_1022 gl_1022 rc_1022 nc_1022
def m_1124 : Nat := packedNum_287
def s_1124 : List Nat := [packedNum_288, packedNum_289, packedNum_166, packedNum_290, packedNum_283]
def g_1124 : Nat := packedNum_291
def bds_1124 : List (Nat × List Nat × Nat × Nat) := [(m_1022, s_1022, 4, g_1022)]
theorem kn_1124 : KnownBin bds_1124 := by
  intro b hb; simp only [bds_1124, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1022
theorem sub_1124 : ∀ b ∈ bds_1124, m_1124 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1124, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1124 : ∀ b ∈ bds_1124, canon b.1 g_1124 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1124, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1124 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1124 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1124 : dagCheckRootsF m_1124 g_1124 bds_1124 (dagRefF 0 (dagTraceF m_1124 s_1124 4 f_1124) l_1124 0) s_1124 4 = true := by decide +kernel
theorem nc_1124 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1124 g_1124 bds_1124 0 (dagTraceF m_1124 s_1124 4 f_1124) l_1124) k = true := by omega
theorem lb_1124 : LowerBin m_1124 s_1124 g_1124 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1124 sub_1124 gl_1124 rc_1124 nc_1124
def m_1202 : Nat := packedNum_2
def s_1202 : List Nat := [packedNum_292, packedNum_278, packedNum_293, packedNum_172, packedNum_294, packedNum_295]
def g_1202 : Nat := packedNum_296
def bds_1202 : List (Nat × List Nat × Nat × Nat) := [(m_1148, s_1148, 5, g_1148), (m_1134, s_1134, 5, g_1134), (m_1125, s_1125, 5, g_1125), (m_1124, s_1124, 5, g_1124)]
theorem kn_1202 : KnownBin bds_1202 := by
  intro b hb; simp only [bds_1202, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_1148
  · exact lb_1134
  · exact lb_1125
  · exact lb_1124
theorem sub_1202 : ∀ b ∈ bds_1202, m_1202 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1202, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1202 : ∀ b ∈ bds_1202, canon b.1 g_1202 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1202, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1202 : Nat → Nat × Nat := unpackForestF 0x3af03f 1 10
set_option maxRecDepth 10000 in
def l_1202 : Nat → Nat → Option Nat := unpackLinksF 0x119 0x3af03f 3 1 10 1 2
set_option maxHeartbeats 0 in
theorem rc_1202 : dagCheckRootsF m_1202 g_1202 bds_1202 (dagRefF 2 (dagTraceF m_1202 s_1202 6 f_1202) l_1202 0) s_1202 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1202_0 : treeBlockF 0 2 (dagCheckNodeF m_1202 g_1202 bds_1202 2 (dagTraceF m_1202 s_1202 6 f_1202) l_1202) = true := by decide +kernel
theorem nc_1202 : ∀ k, 0 ≤ k → k < 2 → (dagCheckNodeF m_1202 g_1202 bds_1202 2 (dagTraceF m_1202 s_1202 6 f_1202) l_1202) k = true := (fun _ h1 h2 => treeBlockF_at nb_1202_0 h1 h2)
theorem lb_1202 : LowerBin m_1202 s_1202 g_1202 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1202 sub_1202 gl_1202 rc_1202 nc_1202
def m_1199 : Nat := packedNum_7
def s_1199 : List Nat := [packedNum_297, packedNum_251, packedNum_234, packedNum_212, packedNum_118, packedNum_73]
def g_1199 : Nat := packedNum_298
def bds_1199 : List (Nat × List Nat × Nat × Nat) := [(m_1157, s_1157, 5, g_1157)]
theorem kn_1199 : KnownBin bds_1199 := by
  intro b hb; simp only [bds_1199, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1157
theorem sub_1199 : ∀ b ∈ bds_1199, m_1199 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1199, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1199 : ∀ b ∈ bds_1199, canon b.1 g_1199 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1199, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1199 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1199 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1199 : dagCheckRootsF m_1199 g_1199 bds_1199 (dagRefF 0 (dagTraceF m_1199 s_1199 5 f_1199) l_1199 0) s_1199 5 = true := by decide +kernel
theorem nc_1199 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1199 g_1199 bds_1199 0 (dagTraceF m_1199 s_1199 5 f_1199) l_1199) k = true := by omega
theorem lb_1199 : LowerBin m_1199 s_1199 g_1199 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1199 sub_1199 gl_1199 rc_1199 nc_1199
def m_1201 : Nat := packedNum_8
def s_1201 : List Nat := [packedNum_297, packedNum_252, packedNum_235, packedNum_213, packedNum_137, packedNum_69]
def g_1201 : Nat := packedNum_299
def bds_1201 : List (Nat × List Nat × Nat × Nat) := [(m_1181, s_1181, 5, g_1181)]
theorem kn_1201 : KnownBin bds_1201 := by
  intro b hb; simp only [bds_1201, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1181
theorem sub_1201 : ∀ b ∈ bds_1201, m_1201 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1201, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1201 : ∀ b ∈ bds_1201, canon b.1 g_1201 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1201, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1201 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1201 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1201 : dagCheckRootsF m_1201 g_1201 bds_1201 (dagRefF 0 (dagTraceF m_1201 s_1201 5 f_1201) l_1201 0) s_1201 5 = true := by decide +kernel
theorem nc_1201 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1201 g_1201 bds_1201 0 (dagTraceF m_1201 s_1201 5 f_1201) l_1201) k = true := by omega
theorem lb_1201 : LowerBin m_1201 s_1201 g_1201 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1201 sub_1201 gl_1201 rc_1201 nc_1201
def m_1158 : Nat := packedNum_300
def s_1158 : List Nat := [packedNum_301, packedNum_302, packedNum_303, packedNum_207, packedNum_20]
def g_1158 : Nat := packedNum_304
def bds_1158 : List (Nat × List Nat × Nat × Nat) := [(m_1089, s_1089, 5, g_1089)]
theorem kn_1158 : KnownBin bds_1158 := by
  intro b hb; simp only [bds_1158, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1089
theorem sub_1158 : ∀ b ∈ bds_1158, m_1158 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1158, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1158 : ∀ b ∈ bds_1158, canon b.1 g_1158 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1158, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1158 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1158 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1158 : dagCheckRootsF m_1158 g_1158 bds_1158 (dagRefF 0 (dagTraceF m_1158 s_1158 5 f_1158) l_1158 0) s_1158 5 = true := by decide +kernel
theorem nc_1158 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1158 g_1158 bds_1158 0 (dagTraceF m_1158 s_1158 5 f_1158) l_1158) k = true := by omega
theorem lb_1158 : LowerBin m_1158 s_1158 g_1158 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1158 sub_1158 gl_1158 rc_1158 nc_1158
def m_1163 : Nat := packedNum_227
def s_1163 : List Nat := [packedNum_305, packedNum_306, packedNum_307, packedNum_198, packedNum_28]
def g_1163 : Nat := packedNum_308
def bds_1163 : List (Nat × List Nat × Nat × Nat) := [(m_1098, s_1098, 5, g_1098)]
theorem kn_1163 : KnownBin bds_1163 := by
  intro b hb; simp only [bds_1163, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1098
theorem sub_1163 : ∀ b ∈ bds_1163, m_1163 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1163, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1163 : ∀ b ∈ bds_1163, canon b.1 g_1163 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1163, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1163 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1163 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1163 : dagCheckRootsF m_1163 g_1163 bds_1163 (dagRefF 0 (dagTraceF m_1163 s_1163 5 f_1163) l_1163 0) s_1163 5 = true := by decide +kernel
theorem nc_1163 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1163 g_1163 bds_1163 0 (dagTraceF m_1163 s_1163 5 f_1163) l_1163) k = true := by omega
theorem lb_1163 : LowerBin m_1163 s_1163 g_1163 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1163 sub_1163 gl_1163 rc_1163 nc_1163
def m_1024 : Nat := packedNum_34
def s_1024 : List Nat := [packedNum_309, packedNum_310, packedNum_311, 0xc0c0c0c]
def g_1024 : Nat := packedNum_312
def bds_1024 : List (Nat × List Nat × Nat × Nat) := [(m_767, s_767, 4, g_767)]
theorem kn_1024 : KnownBin bds_1024 := by
  intro b hb; simp only [bds_1024, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_767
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
def m_1126 : Nat := packedNum_248
def s_1126 : List Nat := [packedNum_313, packedNum_314, packedNum_181, packedNum_123, packedNum_34]
def g_1126 : Nat := packedNum_315
def bds_1126 : List (Nat × List Nat × Nat × Nat) := [(m_1024, s_1024, 5, g_1024)]
theorem kn_1126 : KnownBin bds_1126 := by
  intro b hb; simp only [bds_1126, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1024
theorem sub_1126 : ∀ b ∈ bds_1126, m_1126 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1126, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1126 : ∀ b ∈ bds_1126, canon b.1 g_1126 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1126, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1126 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1126 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1126 : dagCheckRootsF m_1126 g_1126 bds_1126 (dagRefF 0 (dagTraceF m_1126 s_1126 5 f_1126) l_1126 0) s_1126 5 = true := by decide +kernel
theorem nc_1126 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1126 g_1126 bds_1126 0 (dagTraceF m_1126 s_1126 5 f_1126) l_1126) k = true := by omega
theorem lb_1126 : LowerBin m_1126 s_1126 g_1126 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1126 sub_1126 gl_1126 rc_1126 nc_1126
def m_1027 : Nat := packedNum_241
def s_1027 : List Nat := [packedNum_316, packedNum_317, packedNum_158, packedNum_79]
def g_1027 : Nat := packedNum_318
def bds_1027 : List (Nat × List Nat × Nat × Nat) := [(m_776, s_776, 4, g_776)]
theorem kn_1027 : KnownBin bds_1027 := by
  intro b hb; simp only [bds_1027, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_776
theorem sub_1027 : ∀ b ∈ bds_1027, m_1027 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1027, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1027 : ∀ b ∈ bds_1027, canon b.1 g_1027 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1027, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1027 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1027 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1027 : dagCheckRootsF m_1027 g_1027 bds_1027 (dagRefF 0 (dagTraceF m_1027 s_1027 4 f_1027) l_1027 0) s_1027 4 = true := by decide +kernel
theorem nc_1027 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1027 g_1027 bds_1027 0 (dagTraceF m_1027 s_1027 4 f_1027) l_1027) k = true := by omega
theorem lb_1027 : LowerBin m_1027 s_1027 g_1027 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1027 sub_1027 gl_1027 rc_1027 nc_1027
def m_1129 : Nat := packedNum_245
def s_1129 : List Nat := [packedNum_319, packedNum_320, packedNum_187, packedNum_99, packedNum_49]
def g_1129 : Nat := packedNum_321
def bds_1129 : List (Nat × List Nat × Nat × Nat) := [(m_1027, s_1027, 5, g_1027)]
theorem kn_1129 : KnownBin bds_1129 := by
  intro b hb; simp only [bds_1129, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1027
theorem sub_1129 : ∀ b ∈ bds_1129, m_1129 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1129, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1129 : ∀ b ∈ bds_1129, canon b.1 g_1129 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1129, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1129 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1129 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1129 : dagCheckRootsF m_1129 g_1129 bds_1129 (dagRefF 0 (dagTraceF m_1129 s_1129 5 f_1129) l_1129 0) s_1129 5 = true := by decide +kernel
theorem nc_1129 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1129 g_1129 bds_1129 0 (dagTraceF m_1129 s_1129 5 f_1129) l_1129) k = true := by omega
theorem lb_1129 : LowerBin m_1129 s_1129 g_1129 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1129 sub_1129 gl_1129 rc_1129 nc_1129
def m_1212 : Nat := packedNum_322
def s_1212 : List Nat := [packedNum_7, packedNum_8, packedNum_9, packedNum_10, packedNum_11, packedNum_12, packedNum_13]
def g_1212 : Nat := packedNum_14
def bds_1212 : List (Nat × List Nat × Nat × Nat) := [(m_1211, s_1211, 8, g_1211), (m_1209, s_1209, 8, g_1209), (m_1207, s_1207, 8, g_1207), (m_1210, s_1210, 7, g_1210), (m_1208, s_1208, 7, g_1208), (m_1205, s_1205, 7, g_1205), (m_1198, s_1198, 7, g_1198), (m_1200, s_1200, 7, g_1200), (m_1203, s_1203, 7, g_1203), (m_1204, s_1204, 7, g_1204), (m_1202, s_1202, 7, g_1202), (m_1199, s_1199, 6, g_1199), (m_1201, s_1201, 6, g_1201), (m_1195, s_1195, 6, g_1195), (m_1169, s_1169, 6, g_1169), (m_1187, s_1187, 6, g_1187), (m_1185, s_1185, 6, g_1185), (m_1180, s_1180, 6, g_1180), (m_1156, s_1156, 6, g_1156), (m_1158, s_1158, 6, g_1158), (m_1174, s_1174, 6, g_1174), (m_1163, s_1163, 6, g_1163), (m_1196, s_1196, 6, g_1196), (m_1126, s_1126, 6, g_1126), (m_1129, s_1129, 6, g_1129), (m_1124, s_1124, 5, g_1124), (m_1160, s_1160, 5, g_1160), (m_1176, s_1176, 5, g_1176), (m_1157, s_1157, 5, g_1157), (m_1127, s_1127, 5, g_1127), (m_1125, s_1125, 5, g_1125), (m_1128, s_1128, 5, g_1128), (m_1181, s_1181, 5, g_1181), (m_1152, s_1152, 5, g_1152), (m_1140, s_1140, 5, g_1140), (m_1148, s_1148, 5, g_1148), (m_1134, s_1134, 5, g_1134), (m_1189, s_1189, 5, g_1189), (m_1144, s_1144, 5, g_1144)]
theorem kn_1212 : KnownBin bds_1212 := by
  intro b hb; simp only [bds_1212, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1211
  · exact lb_1209
  · exact lb_1207
  · exact lb_1210
  · exact lb_1208
  · exact lb_1205
  · exact lb_1198
  · exact lb_1200
  · exact lb_1203
  · exact lb_1204
  · exact lb_1202
  · exact lb_1199
  · exact lb_1201
  · exact lb_1195
  · exact lb_1169
  · exact lb_1187
  · exact lb_1185
  · exact lb_1180
  · exact lb_1156
  · exact lb_1158
  · exact lb_1174
  · exact lb_1163
  · exact lb_1196
  · exact lb_1126
  · exact lb_1129
  · exact lb_1124
  · exact lb_1160
  · exact lb_1176
  · exact lb_1157
  · exact lb_1127
  · exact lb_1125
  · exact lb_1128
  · exact lb_1181
  · exact lb_1152
  · exact lb_1140
  · exact lb_1148
  · exact lb_1134
  · exact lb_1189
  · exact lb_1144
theorem sub_1212 : ∀ b ∈ bds_1212, m_1212 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1212, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1212 : ∀ b ∈ bds_1212, canon b.1 g_1212 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1212, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1212 : Nat → Nat × Nat := unpackForestF packedNum_328 9 11
set_option maxRecDepth 10000 in
def l_1212 : Nat → Nat → Option Nat := unpackLinksF packedNum_333 packedNum_342 16 6 11 9 7
set_option maxHeartbeats 0 in
theorem rc_1212 : dagCheckRootsF m_1212 g_1212 bds_1212 (dagRefF 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212 0) s_1212 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_0 : treeBlockF 0 16 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_1 : treeBlockF 16 32 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_2 : treeBlockF 32 48 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_3 : treeBlockF 48 64 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_4 : treeBlockF 64 80 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_5 : treeBlockF 80 96 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_6 : treeBlockF 96 112 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_7 : treeBlockF 112 128 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_8 : treeBlockF 128 144 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_9 : treeBlockF 144 160 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_10 : treeBlockF 160 176 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_11 : treeBlockF 176 192 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_12 : treeBlockF 192 208 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_13 : treeBlockF 208 224 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_14 : treeBlockF 224 240 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_15 : treeBlockF 240 256 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_16 : treeBlockF 256 272 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_17 : treeBlockF 272 288 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_18 : treeBlockF 288 304 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_19 : treeBlockF 304 320 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_20 : treeBlockF 320 336 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_21 : treeBlockF 336 352 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_22 : treeBlockF 352 368 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_23 : treeBlockF 368 384 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_24 : treeBlockF 384 400 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_25 : treeBlockF 400 416 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_26 : treeBlockF 416 432 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_27 : treeBlockF 432 448 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_28 : treeBlockF 448 464 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_29 : treeBlockF 464 480 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1212_30 : treeBlockF 480 482 (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) = true := by decide +kernel
theorem nj_1212_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1212_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1212_1 h1 h2)
theorem nj_1212_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_1 (fun _ h1 h2 => treeBlockF_at nb_1212_2 h1 h2)
theorem nj_1212_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_2 (fun _ h1 h2 => treeBlockF_at nb_1212_3 h1 h2)
theorem nj_1212_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_3 (fun _ h1 h2 => treeBlockF_at nb_1212_4 h1 h2)
theorem nj_1212_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_4 (fun _ h1 h2 => treeBlockF_at nb_1212_5 h1 h2)
theorem nj_1212_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_5 (fun _ h1 h2 => treeBlockF_at nb_1212_6 h1 h2)
theorem nj_1212_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_6 (fun _ h1 h2 => treeBlockF_at nb_1212_7 h1 h2)
theorem nj_1212_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_7 (fun _ h1 h2 => treeBlockF_at nb_1212_8 h1 h2)
theorem nj_1212_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_8 (fun _ h1 h2 => treeBlockF_at nb_1212_9 h1 h2)
theorem nj_1212_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_9 (fun _ h1 h2 => treeBlockF_at nb_1212_10 h1 h2)
theorem nj_1212_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_10 (fun _ h1 h2 => treeBlockF_at nb_1212_11 h1 h2)
theorem nj_1212_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_11 (fun _ h1 h2 => treeBlockF_at nb_1212_12 h1 h2)
theorem nj_1212_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_12 (fun _ h1 h2 => treeBlockF_at nb_1212_13 h1 h2)
theorem nj_1212_14 : ∀ k, 0 ≤ k → k < 240 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_13 (fun _ h1 h2 => treeBlockF_at nb_1212_14 h1 h2)
theorem nj_1212_15 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_14 (fun _ h1 h2 => treeBlockF_at nb_1212_15 h1 h2)
theorem nj_1212_16 : ∀ k, 0 ≤ k → k < 272 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_15 (fun _ h1 h2 => treeBlockF_at nb_1212_16 h1 h2)
theorem nj_1212_17 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_16 (fun _ h1 h2 => treeBlockF_at nb_1212_17 h1 h2)
theorem nj_1212_18 : ∀ k, 0 ≤ k → k < 304 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_17 (fun _ h1 h2 => treeBlockF_at nb_1212_18 h1 h2)
theorem nj_1212_19 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_18 (fun _ h1 h2 => treeBlockF_at nb_1212_19 h1 h2)
theorem nj_1212_20 : ∀ k, 0 ≤ k → k < 336 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_19 (fun _ h1 h2 => treeBlockF_at nb_1212_20 h1 h2)
theorem nj_1212_21 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_20 (fun _ h1 h2 => treeBlockF_at nb_1212_21 h1 h2)
theorem nj_1212_22 : ∀ k, 0 ≤ k → k < 368 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_21 (fun _ h1 h2 => treeBlockF_at nb_1212_22 h1 h2)
theorem nj_1212_23 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_22 (fun _ h1 h2 => treeBlockF_at nb_1212_23 h1 h2)
theorem nj_1212_24 : ∀ k, 0 ≤ k → k < 400 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_23 (fun _ h1 h2 => treeBlockF_at nb_1212_24 h1 h2)
theorem nj_1212_25 : ∀ k, 0 ≤ k → k < 416 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_24 (fun _ h1 h2 => treeBlockF_at nb_1212_25 h1 h2)
theorem nj_1212_26 : ∀ k, 0 ≤ k → k < 432 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_25 (fun _ h1 h2 => treeBlockF_at nb_1212_26 h1 h2)
theorem nj_1212_27 : ∀ k, 0 ≤ k → k < 448 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_26 (fun _ h1 h2 => treeBlockF_at nb_1212_27 h1 h2)
theorem nj_1212_28 : ∀ k, 0 ≤ k → k < 464 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_27 (fun _ h1 h2 => treeBlockF_at nb_1212_28 h1 h2)
theorem nj_1212_29 : ∀ k, 0 ≤ k → k < 480 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_28 (fun _ h1 h2 => treeBlockF_at nb_1212_29 h1 h2)
theorem nj_1212_30 : ∀ k, 0 ≤ k → k < 482 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := block_join nj_1212_29 (fun _ h1 h2 => treeBlockF_at nb_1212_30 h1 h2)
theorem nc_1212 : ∀ k, 0 ≤ k → k < 482 → (dagCheckNodeF m_1212 g_1212 bds_1212 482 (dagTraceF m_1212 s_1212 10 f_1212) l_1212) k = true := nj_1212_30
theorem lb_1212 : LowerBin m_1212 s_1212 g_1212 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1212 sub_1212 gl_1212 rc_1212 nc_1212

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_1212

def wg : List Gate := [⟨.or, [1, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.not, [17]⟩]
def witness : Circuit := ⟨wg, 18⟩
theorem witness_fan : FanInTwo witness := by simp [FanInTwo, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = targetTable.testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.V_meta_97173__k12

theorem PEqualNP.Outside.V_meta_97173__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439482188985402191955306417982275583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439482188985402191955306417982275583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_97173__k12.witness, PEqualNP.Outside.V_meta_97173__k12.witness_fan, by decide +kernel, PEqualNP.Outside.V_meta_97173__k12.witness_eval⟩
  · exact PEqualNP.Outside.V_meta_97173__k12.size_from_lowerBin_not PEqualNP.Outside.V_meta_97173__k12.targetTable 11 PEqualNP.Outside.V_meta_97173__k12.root_lb (by decide +kernel) (by decide +kernel)
