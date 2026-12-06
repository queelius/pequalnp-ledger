import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97387__k12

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
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55575757, 0x130357, 0x31357, 0x30357])
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x1010101])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x50005])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x505])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x10105])
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x11155])
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x1010101])
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x110011])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x1111])
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x10111])
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x1010101, 0x1010101])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x110011, 0x110011])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x1111, 0x1111])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x11111, 0x10111])
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x50005])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x505])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x10105])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x10155])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x50005, 0x50005])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x505, 0x505])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x10105, 0x10105])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x55555555, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x550055, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x11155, 0x10155])
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2752301f, 0xc52f52b5, 0xf4095c94, 0xf50])
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x874a8601, 0x48912244, 0x24])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7148c01f, 0x2f34ac92, 0x95c55311, 0x23507d01])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1010101])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x50005])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x505])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10105])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x110155])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11111111, 0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1010101, 0x0, 0x1010101])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x110011, 0x0, 0x110011])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1111, 0x0, 0x1111])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x110111, 0x0, 0x10111])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050505, 0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x50005, 0x0, 0x50005])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x505, 0x0, 0x505])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10105, 0x0, 0x10105])
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555, 0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x550055, 0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5555, 0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x110155, 0x0, 0x10155])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050, 0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10101010, 0x10101010, 0x10101010, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500050, 0x500050, 0x500050, 0x500050])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x5050, 0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x0, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x100050, 0x1050, 0x50])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1026001f, 0x40d8205c, 0x46081f0, 0x158209c1, 0x66082f04, 0xd820dc10, 0x6083f041, 0x8211c108, 0x84f0425, 0x249c1246, 0x92f04958, 0x4dc12660, 0x3f049d82, 0x1c128609, 0xf04a5825, 0xc1466094, 0x51d828d, 0x14860a3f, 0x5258291c, 0x6860a4f0, 0xa582d1c1, 0x680b4f05, 0x2040f020, 0x8104c082, 0x417020a, 0x1a580d28, 0xc17060a8, 0x93c1c980, 0xd2076803, 0x581da80e, 0xf0c0683b, 0xc302a180, 0xd268605, 0x35aa1a4e, 0xe0686b5c, 0xca81c0f0, 0x288795c3, 0xaa285314, 0x48a15c50, 0xa2a0a150, 0x8aa5c552, 0x2c57162a, 0xb84c5c20, 0xe9317480, 0xc585e282, 0x531a288b, 0x5c6c2834, 0xa1e048d8, 0x878923c0, 0x1e4a8f12, 0x7e283c97, 0x2048fc58, 0xda8440a2, 0x2691b5c8, 0x284c4e26, 0x13a5c9d])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x180d0001, 0xc405e129, 0x33109880, 0xc80e4066, 0x47203901, 0x109e88e4, 0x11408614, 0xa0450228, 0xa4891448, 0x409e34d0, 0x550aa815, 0x81640ae1, 0xbe1591ac, 0xb081840, 0x940c6161, 0x1650b281, 0x481a40ce, 0xd206903, 0x903481a4, 0x1a40d206, 0x20690348, 0x3481a40d, 0x40d20690, 0x6903481a, 0x81a40d20, 0xd2069034, 0x3481a40, 0xa40d2069, 0x6903481, 0x481a40d2, 0xd206903, 0x903481a4, 0x1a40d206, 0x20690348, 0x3481a40d, 0x40d20690, 0x6903481a, 0x81a40d20, 0xd2069034, 0x3481a40, 0xa40d2069, 0x6903481, 0x481a40d2, 0x3])
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x204c001f, 0x6c10170, 0x8c201f06, 0xc30270a0, 0x402f0e0a, 0x37120cc, 0x3f160ec5, 0x71a10c60, 0x1e12c704, 0x248c804f, 0x4ac91272, 0xcca12f26, 0xcb1372a4, 0xc13f2e4e, 0x1473250c, 0x4f3652cd, 0x73a8cce1, 0x3e8ecf23, 0x290d023f, 0x92d12474, 0xd224f46, 0xd33474ad, 0x434f4ed2, 0x3c520d1, 0x4c561115, 0xc5a15160, 0x5e941705, 0x21518258, 0x4c1905c6, 0x1a13c66, 0x1b3486ad, 0xc3586ed4, 0x3c720d1, 0x5c76151d, 0x87a4d1e0, 0x7ed51f13, 0x20d2035c, 0x542103c8, 0x12215c86, 0x2314c8a5, 0x415c8e55, 0x2892092, 0x5c969525, 0xc9a55262, 0x9e102715, 0x2902804c, 0x142924ca, 0x12a458a7, 0x2b14caa5, 0xc05cae14, 0x28b2092, 0x28b6492d, 0xcba952e1, 0xbf142f25, 0x20930458, 0xd431028c, 0xd3235cc6, 0x33138ca4, 0x425cce94, 0x3])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x110155])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x0, 0x11155])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1010101, 0x1010101])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005, 0x50005])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x505, 0x505])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x10105])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x5050505, 0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1010101, 0x1010101, 0x1010101, 0x1010101])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005, 0x50005, 0x50005, 0x50005])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x505, 0x505, 0x505, 0x505])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x10105, 0x10105, 0x10105])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111, 0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x110011, 0x110011, 0x110011, 0x110011])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1111, 0x1111, 0x1111, 0x1111])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x110111, 0x11111, 0x10111])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500, 0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1100, 0x1100, 0x1100, 0x1100])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500, 0x500, 0x500, 0x500])
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x0, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x100, 0x1100, 0x100])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555, 0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55, 0x55, 0x55, 0x55])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x155, 0x1155, 0x155])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11110000, 0x11110000, 0x11110000, 0x11110000])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1010000, 0x1010000, 0x1010000, 0x1010000])
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x110000, 0x110000, 0x110000, 0x110000])
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11110000, 0x0, 0x11110000])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11110000, 0x11110000])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11110000, 0x110000, 0x10000, 0x10000])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000, 0x55550000, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050000, 0x5050000, 0x5050000, 0x5050000])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550000, 0x550000, 0x550000, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x0, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x110000, 0x10000, 0x10000])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50000, 0x50000, 0x50000, 0x50000])
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550000, 0x0, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550000, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550000, 0x110000, 0x10000, 0x10000])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x550055, 0x550055, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x110055, 0x10055, 0x10055])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11001100, 0x11001100, 0x11001100, 0x11001100])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1000100, 0x1000100, 0x1000100, 0x1000100])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11001100, 0x0, 0x11001100])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11001100, 0x11001100])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11001100, 0x100, 0x1100, 0x100])
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500, 0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000500, 0x5000500, 0x5000500, 0x5000500])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x0, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x100, 0x1100, 0x100])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1010101, 0x0, 0x1010101])
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005, 0x0, 0x50005])
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x505, 0x0, 0x505])
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x0, 0x10105])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x110155, 0x11155, 0x10155])
set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2e0003f, 0x80209c01, 0x83700417, 0xc0107e00, 0x42b80211, 0xe0085f00, 0x24bc0124, 0xf0049b80, 0x128e0093, 0xf80255c0, 0xa33004a, 0xec0146e0, 0x51f8028, 0x9600a470, 0x294c014, 0x5b0052b8, 0x14be00a, 0xa5802d1c, 0xb53005, 0xd6c016ae, 0x5af802, 0x8ae00c52, 0x80317801, 0x3430062f, 0xc0268e01, 0x9a7804d2, 0xe0136300, 0x518c026d, 0x200a3780, 0x32780156, 0x100698c0, 0x1b4a00da, 0xbc036c40, 0xeb10071, 0x9c022460, 0x89b8044, 0x62012318, 0x5482025, 0x3780a934, 0x2b63015, 0x588058c4, 0x189a00b, 0x47203235, 0xc98c06, 0x562019b7, 0xc0746603, 0xd1d80e8d, 0x203a3f01, 0xe974074a, 0xf01d3180, 0x76a203a6, 0x180ed740, 0x3b6f01db, 0xb007ac40, 0x211b8105, 0xda042610, 0x10d84084, 0x6c021b68, 0x9466044, 0x1d8128dc, 0x4a3f025, 0xd080a4c6, 0x29a5014, 0x8de05362])
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x155880a, 0xa4602c12, 0x80b49c05, 0xe318169b, 0x805d6202, 0x89040c09, 0xf0312681, 0xc6c60626, 0x10191880, 0x6a35032b, 0x8c0d4720, 0x35b701a9, 0x6606d620, 0x1c8dc0e4, 0x3f0391d8, 0xe4a2072, 0x3181c974, 0x726f039, 0xd740e6a2, 0x39b181c, 0xac40736f, 0x81e1b00e, 0xa6103d1b, 0x40f4da07, 0xdb681ed8, 0x607c6c03, 0x8dc1046, 0xf0411d82, 0x10480823, 0x38220981, 0x882a0441, 0x98112480, 0x44938224, 0x7a0892a0, 0x228f8114, 0x4e045268, 0x114a808a, 0x2b822954, 0x8a5d045, 0x990114c4, 0x4532822, 0x4da08a6c, 0x8229b811, 0xb46045a2, 0x8116c408, 0x631022db, 0x408c6e04, 0x35b811ac, 0xf046b782, 0x229e0904, 0xf0248e41, 0x94510491, 0x64128b00, 0x4a2d8251, 0xc2094600, 0x25188128, 0x6804a318, 0x128d2094, 0x370251ac, 0x956204a, 0x5b812ace, 0x4ab7825, 0x48c09a3e, 0x2698813])
set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb4d04d37, 0x81369c09, 0xe3702718, 0xc09d6204, 0x75bc13ad, 0xe0513102, 0x46c40a26, 0x1028db81, 0xa56e052b, 0x8c14ade0, 0x553582a9, 0xba0ab510, 0x2ad9c156, 0x62055b78, 0x1648c0ad, 0x3702c938, 0xb463059, 0x9817048, 0x5c1382e, 0x24e0b82a, 0x2e91817, 0xa5705d27, 0x8174da0b, 0xdb282e9b, 0x20bc5b05, 0xf18c178c, 0x205e3482, 0x7adc0bd6, 0x382f5bc1, 0xc35d061a, 0x84186c00, 0x61b6030d, 0xd80c36d0, 0x328f8188, 0x4e065230, 0x194a80ca, 0x30832db4, 0xd347066, 0xd641a6aa, 0x69b2834, 0x6de0d36d, 0x351881a, 0x46f06a37, 0x41b4a20d, 0xdb183697, 0x40db6b06, 0x88d41bac, 0xe0711c83, 0xd06e0e36, 0xb03a4d01, 0xe9370749, 0xd41d2740, 0x751c83a8, 0xda0eb570, 0x3adb81d6, 0x62076328, 0x1dadc0ed, 0x3003b5bc, 0xf261079, 0x9b41e4d8, 0x7a3603c, 0x4720fa35, 0x3ed381f, 0xc6d07daa])
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4204aa0f, 0x23104096, 0xe1046e08, 0x3178208d, 0xd0893084, 0x26c21126, 0x3844db42, 0x1a4b08d2, 0x2c2368e1, 0x912a846d, 0xaa122590, 0x48d64246, 0x70095be0, 0x2e4a6135, 0x2905cd7c, 0x18d620ba, 0x18832ac0, 0xd6b106b, 0x6881c244, 0x87758838, 0x452100a9, 0x8418c420, 0xd2208358, 0x82246010, 0xc9f0464d, 0x11e3008, 0xb8dc23c7, 0x80989b04, 0x7c6e1333, 0xc0506d82, 0x4c938a35, 0xe02a4601, 0xa95f0548, 0x701693e0, 0x60ac42dc, 0x290c8d4c, 0x32c62192, 0x18065ac4, 0x1a1220cf, 0x4a63515f, 0xd51486a, 0xd601b2b1, 0x8718c437, 0xd220e358, 0x839a541c, 0xc9f0764d, 0x1de300e, 0xb8dc3bc7, 0x80f89b07, 0xfc6e1f6b, 0xc0806d83, 0xc939019, 0xe0424602, 0x95f0848, 0x702293e1, 0x8e8a445c, 0xa91e050, 0x4795c23c, 0x5b08f2c8, 0x2409211e, 0x4e84826c, 0x1209f090, 0xa5c2452a, 0x8914d848])
set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcae12514, 0x84996424, 0x89b0932d, 0xc2513a12, 0x54a84a27, 0x612a9709, 0xd4522553, 0xb09b4c84, 0x713a1369, 0xc84e27c2, 0x3a9b09d4, 0x5f279361, 0xa12be508, 0x2f143148, 0x50c5f286, 0x1b0a38c0, 0x28e36947, 0x8c05224c, 0x14a930a4, 0x46029630, 0xa76d853, 0xd2a15495, 0x855a562a, 0xb580ac4c, 0x82b6b815, 0xeac056d7, 0xc15d5c0a, 0x7c602bab, 0xb8b08c05, 0xc6b0162d, 0xd058d622, 0x635a8b1a, 0x622c9af1, 0xb36dc59b, 0xb1167580, 0x59d682ce, 0x5c0b3ad4, 0x2d2bc169, 0x7e5a837, 0x96a4dcb5, 0xb512d49f, 0x4b56ae5a, 0x5ad96ad6, 0x25b35d2d, 0xcda4b66c, 0x92dda896, 0x7ac05bb5, 0x296f588b, 0xbd6c2deb, 0xb8b7ada5, 0xe33816f5, 0xb85c67c2, 0x74d94ba6, 0x5c2e9b69, 0xbb6c85db, 0x3e1779c0, 0x5e4622ef, 0x160bc8dc, 0x2f62c97b, 0x8e05ed6e, 0x17f158be, 0xc592fe2c, 0xbf8b45f, 0xab11811a])
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc6525630, 0x69b0d16a, 0x351361a, 0x7ae06ba7, 0x21b5188d, 0xeb443752, 0x48de6a66, 0x7c0a9bd1, 0x5c6f8223, 0xc04f0df0, 0x6238dad1, 0xe3ac471b, 0x361c75b8, 0x744603a1, 0x510e9488, 0x3ada21d6, 0xcf875e70, 0x1d8910eb, 0xb643b9ab, 0xf06e077, 0x5b01e15c, 0xc78d6c3c, 0x4d1cf226, 0x401301e, 0x28f88147, 0x62089190, 0x4b6c421b, 0xd10b6c48, 0x3e2921c4, 0x7c880324, 0x22131100, 0x6e44eb12, 0x184c089d, 0x2b230db1, 0x8dc6446a, 0x91d1c04c, 0x4a5a3238, 0x6ba98345, 0xa6291930, 0x25d4c62c, 0x13346a99, 0xe2c27f58, 0x8aa36051, 0xf16155ad, 0x57a2c2a, 0x46a0b356, 0xc2eb5b17, 0x14515de2, 0x45a28b2d, 0x91acb48d, 0xa2d3c5d6, 0x63165b18, 0x596c928b, 0xb38b0d92, 0x34367181, 0xda34e6ce, 0x5a1b668c, 0x6ea2c373, 0x8d0dd460, 0x37ad15ba, 0xc68704a6, 0x1c3098e0, 0x5b03871a, 0x8e4c6472])
set_option maxRecDepth 10000 in
def packedNum_160 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6db1ca6d, 0x173eb639, 0x86b8eb35, 0x8bb3581d, 0x903477da, 0x81f2468f, 0xe49a3e55, 0xb0fcd6c7, 0xf7161fa8, 0x6c7feb03, 0xa07d005, 0xac430d62, 0xf02e865, 0x182236b1, 0x891a2447, 0x48913360, 0x4668d231, 0xc5094410, 0x26468128])
set_option maxRecDepth 10000 in
def packedNum_161 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_154, packedNum_155, packedNum_156, packedNum_157, packedNum_158, packedNum_159, packedNum_160])
set_option maxRecDepth 10000 in
def packedNum_162 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc60001, 0x5a382424, 0xc8c0d050, 0xa683f181, 0x88148708, 0x305d182c, 0xa1a470c6, 0x87534380, 0x22441043, 0xb38446cc, 0xa141a8a0, 0x3107e0e3, 0x8920ef90, 0x58978e49, 0x42983936, 0x4abbe54c, 0x2fe39762, 0xce246196, 0x6861ae18, 0x602700c3, 0xc01cd04e, 0x738039, 0x1ce00e7, 0x738039c, 0x9ce0ce70, 0x74803a20, 0xd304e902, 0x5433a809, 0xa00ec047, 0x823b401d, 0xee0276, 0x3ba09dd, 0xef00778, 0x3bc09de0, 0xf08477c2, 0xc611e300, 0x30679413, 0x611e908f, 0x807b403d, 0x9ed00f6, 0x7b823da, 0x9f000f80, 0x7c413e00, 0xf308f902, 0xd843ea09, 0xa00fd007, 0x803f401f, 0x4fd027e, 0x3f809fb, 0xfe807f4, 0x3fa01fd0, 0xff007f41, 0xfc09fe00, 0x847fc23, 0x60a03010, 0x6810240, 0x2090d03, 0x28301418, 0xa0e05068, 0x840341e0, 0x15010984, 0x5c042a12, 0x8090b828, 0x434121])
set_option maxRecDepth 10000 in
def packedNum_163 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10e0087, 0x14380a1c, 0x10f02874, 0x43e0a1f0, 0x11008802, 0x480a2209, 0x48089444, 0x20229011, 0x828a4045, 0xa2a0514, 0x8b00456, 0xa2c05160, 0x8c8445a2, 0x39051b06, 0xfc44742a, 0x60121868, 0x8048c024, 0x5230091, 0x248e2246, 0x5269092c, 0x4ac02550, 0x2f109588, 0xde2a6625, 0xb049d024, 0x20a78053, 0x829e814f, 0x1a7c113d, 0x6a0c2500, 0xa880d428, 0xa3015160, 0x9405468e, 0x6c252a32, 0xc294e9ea, 0x8656c62a, 0x256400b0, 0x45a23ac8, 0xd6e10b60, 0x5ce52e40, 0x7982bc42, 0xf002f411, 0xc02be005, 0x402f9057, 0x2be805f, 0x2fb097d, 0xbf405fa, 0x2fd017e8, 0xbf415fa0, 0x17f04, 0x416000b, 0x2018100c, 0x604130, 0x58200c1, 0x60a0304, 0x98284c14, 0x6121b070, 0x8680c301, 0x1c3b0d05, 0xa80c5406, 0xa0315018, 0x84c54262, 0x3b19098b, 0x6c881636, 0xb260d918, 0xca826520])
set_option maxRecDepth 10000 in
def packedNum_164 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2e119604, 0xd0066413, 0x4019a00c, 0x668033, 0x19a00cd, 0x16680b34, 0x19b00cd4, 0x66c0b360, 0x9c84cdc2, 0x7a133b09, 0x100cfc36, 0x4034201a, 0x82d08168, 0xb4401a1, 0xd140688, 0x34505a28, 0xd20368c1, 0x4c01a582, 0x4c06983b, 0x301a980d, 0xc26a6035, 0xdaa86d4, 0x46b60b58, 0x1b004d70, 0x6c403620, 0xb100d880, 0xc4036201, 0x102d8806, 0x60b6301b, 0x6d9026c, 0xb6901b3, 0xda806d2, 0x36a01b50, 0xda856d40, 0x7115b784, 0xe016ec13, 0x905bc80d, 0x806f4037, 0x1bd00de, 0x6f4037a, 0x1bd00de8, 0x6f40b7a0, 0xbe00dec1, 0xf8037c01, 0xe00df006, 0x80b7c01b, 0x80df406f, 0x37d01be, 0xdf406fa, 0x37d01be8, 0xdf406fa0, 0x7d01be80, 0xf416fa03, 0x1bf04d, 0x80700138, 0x1c100e0, 0x7040382, 0x5c100e08, 0x70603820, 0xc180e0c0, 0x6038301, 0x180e0c07, 0x80b8305c, 0x80e14070])
set_option maxRecDepth 10000 in
def packedNum_165 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x38501c2, 0xe14070a, 0x38501c28, 0xe14070a0, 0x8501c280, 0x14170a03, 0x801c304e, 0x80710138, 0x1c500e2, 0x714038a, 0x1c500e28, 0x714038a0, 0xc500e280, 0x14038a01, 0x500e2807, 0x4038a01c, 0xe28071, 0x38a01c5, 0xe280714, 0x38a01c50, 0xe2807140, 0x8a01c500, 0x28071403, 0xa01c500e, 0x80714038, 0x1c500e2, 0x714038a, 0x1c500e28, 0x714038a0, 0xc500e280, 0x18038a09, 0x700e3027, 0xc0b8e01c, 0x80e3c071, 0x38f01c7, 0xe3c071e, 0x38f01c78, 0xe3c071e0, 0x9109c784, 0x5817261b, 0x805cb82e, 0xc0732139, 0xdcd86e6, 0x27420b9e, 0xdd204e88, 0x75203a60, 0xd484ea40, 0x5613ab01, 0x68aeb407, 0x623b205d, 0x86edc076, 0x23ba11db, 0x2f08177c, 0xbc405e18, 0xf18178a0, 0xc801e382, 0x20179003, 0xb09e484f, 0x279a1bc, 0x9e904f4, 0x37ac13d4, 0x5ed82f60, 0x7ba13dc0, 0xf084f7c2])
set_option maxRecDepth 10000 in
def packedNum_166 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc60be301, 0x284f9017, 0xe03e701f, 0x80f9c27c, 0x3e901f4, 0xfa407d2, 0x3e901f48, 0xfa407d20, 0xe90df480, 0xb407d80b, 0xd01f680f, 0x407da03e, 0x9f684fb, 0x7e21bef, 0x1fa00fd0, 0x7e81bf40, 0xfc86fdc2, 0xfe03fc0d, 0xf80ffc07, 0xe03ff01f, 0x80ffc07f, 0x3ff05ff, 0x10000800, 0x40002000, 0x8000, 0x20001, 0x180004, 0x10200810, 0x42802040, 0x2018700, 0x80c0406, 0x60301018, 0x80e04060, 0x38101c0, 0xe1c0702, 0x68102838, 0x40d0e0, 0x1040082, 0x4100208, 0x10400820, 0x41002080, 0x4008200, 0x11020803, 0x4808220c, 0x20209010, 0x80824041, 0x2090104, 0x8240412, 0x20901048, 0x82404120, 0x9010480, 0x24041202, 0x90104808, 0x40412020, 0x1048082, 0x4120209, 0x10480824, 0x41202090, 0x4808240, 0x14020905, 0x5408280c, 0x5020a810, 0x4182a041, 0x20b0105])
set_option maxRecDepth 10000 in
def packedNum_167 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x82c0416, 0x20b01058, 0x82c04160, 0xb010580, 0x2c041602, 0xb8305818, 0x418020])
set_option maxRecDepth 10000 in
def packedNum_168 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_162, packedNum_163, packedNum_164, packedNum_165, packedNum_166, packedNum_167])
set_option maxRecDepth 10000 in
def packedNum_169 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2e0003f, 0x80409c01, 0x3700c17, 0xc0507e02, 0xc2b80c11, 0xe0405f01, 0x44bc0924, 0xf02c9b81, 0xd28e0613, 0xf81c55c0, 0x823303ca, 0xec1146e0, 0x4d1f8248, 0x960a2470, 0x2c94c154, 0x5b05d2b8, 0x194be0c2, 0xa5834d1c, 0xe35306d, 0xd6c1d6ae, 0x7daf83c, 0x8ae10452, 0x84517821, 0x34308e2f, 0xc2568e12, 0xda784cd2, 0xe1436309, 0x518c296d, 0x20ae3785, 0xd2781656, 0x105c98c2, 0x834a0bda, 0xbc316c41, 0xceb10651, 0x9c1a2460, 0x6c9b8354, 0x620de318, 0x394821c5, 0x37874934, 0x1e3630ed, 0x5883d8c4, 0xfc9a07d, 0x47220235, 0x8498c41, 0x56210db7, 0xc4546622, 0xd1d88c8d, 0x22423f11, 0x4974494a, 0xf12d3189, 0xd6a22626, 0x189cd744, 0x836f13db, 0xb051ac42, 0x4d1b8a45, 0xda2a2611, 0xacd84554, 0x6c15db68, 0x594662c4, 0x1d8b48dc, 0x2e23f16d, 0xd085d4c6, 0x17da50bc, 0x8de30362])
set_option maxRecDepth 10000 in
def packedNum_170 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc558861, 0x24618c12, 0x86549c32, 0xe318cc9b, 0x83456219, 0x49046909, 0xf1ad268d, 0xd6c63626, 0x10dd1886, 0x82351beb, 0x8c714723, 0xcdb70e49, 0x663a5621, 0xec8dc754, 0x3f1dd1d8, 0x794a23c2, 0x318f4974, 0x3e26f1ed, 0xd747d6a2, 0x1fdb18fc, 0xac44036f, 0x9041b081, 0x26120d1b, 0x4854da42, 0xdb690cd8, 0x64446c21, 0x48dc8946, 0xf22d1d91, 0x402e4623, 0x311a0902, 0x78272381, 0x5c900544, 0x643788a1, 0x4c489241, 0x2649c922, 0x57250951, 0x892de3a9, 0x1f12a8f4, 0x4ba4d259, 0x9509849c, 0x2692a932, 0x4ba4da57, 0x13a9889c, 0xa6527932, 0x4a04d84f, 0x9371429b, 0xc51b4528, 0xad28a468, 0x225da692, 0x66dc52b6, 0x714f188a, 0x4d622a23, 0xbcaaadc5, 0x940b9575, 0xae5604f0, 0xa619c460, 0x4f168378, 0x762ae569, 0xb790659c, 0x51a31228, 0x8e4a4464, 0x2bd1f15c, 0x49c4c24d, 0x12cd34af])
set_option maxRecDepth 10000 in
def packedNum_171 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4512b9a7, 0x4b18b058, 0xe2d96516, 0x25a4602c, 0xd188b58c, 0x82de3196, 0x98d25c46, 0x71751acb, 0xe5622ee3, 0xb8bdace5, 0xfeb797d5, 0xae130172, 0xb61bc470, 0x6f1dcab8, 0x9547a459, 0x229808f8, 0x60a462b9, 0x9b8c24c4, 0x255a1186, 0x69a57345, 0x18ad38c4, 0xc6e31a31, 0x8c8ac463, 0xab79935b, 0xe1381732, 0x81bc480a, 0xf1e0ab8b, 0x146a4616, 0x95e8d8c, 0x7a4625d2, 0x28c44925, 0x2d3118a9, 0x9a6626e3, 0x80d38976, 0x6e335b11, 0xcfac4673, 0xb79a15b8, 0x69263346, 0xd44d34d6, 0x355ae9a8, 0x6de6b367, 0x1b1588d7, 0x24e36523, 0xcdb4dc6d, 0xb9b918, 0xc6e8240a, 0xe09cde04, 0x7380151b, 0x209e1703, 0x389615c4, 0xe9373849, 0x5c7229e2, 0x75210f65, 0x94712462, 0xc6938c24, 0x6d3912b9, 0xe64dc72a, 0xa714ad08, 0x6935732d, 0xdb4e76ca, 0x3a22d9ca, 0x8c674c61, 0x1d71a4ea, 0xd6e3b2b1])
set_option maxRecDepth 10000 in
def packedNum_172 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4eeade76, 0x9369ce94, 0xa77b4739, 0x2d80f06b, 0xc3c9b09e, 0x46da79b6, 0xf1eb1b0f, 0xba463d91, 0x50f849c7, 0x4dab9f29, 0xc27d36d3, 0x5205cfb8, 0x470ec1b8, 0x6c26e260, 0x190f851c, 0x6623e299, 0x9a4e54c2, 0x3f1a39f4, 0x6aa66b51, 0x9fcd64fd, 0xb652edae, 0xd006da7f, 0xa31202db, 0xe81c6e40, 0xb5b5048d, 0x13dab71c, 0x64ba82a5, 0x79de99d0, 0x3b633f13, 0x89086d68, 0x291aa135, 0xc685a394, 0x18db8e84, 0x2f0a80ba, 0xd06e1b8, 0x2b87811d, 0x3392f13c, 0x4d90e268, 0x4409ba1e, 0x28e8893a, 0x8fe55c6d, 0x23527518, 0x51347289, 0xd2099a8f, 0x66324929, 0x2984dc4b, 0x93a9319d, 0x46ae7da6, 0x722adb51, 0x3c57459b, 0xb5178ca8, 0x62b122b1, 0xde8cd6e4, 0xac91d1aa, 0x603fd2e9, 0x1c4c28da, 0x36a3a9b1, 0x8bb51479, 0x1b1166da, 0x4811aa3f, 0x4c290a39, 0x244d38eb, 0x45748daa, 0xd248da84])
set_option maxRecDepth 10000 in
def packedNum_173 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x81385605, 0xe280470c, 0x51c6124, 0x92a11890, 0x748e63a3, 0xa984944d, 0x32594952, 0x94bb4ba9, 0x1369e09, 0xc280a6f4, 0x48da5156, 0x6e49e312, 0x298de944, 0xb722b5b5, 0x1601748a, 0xbc3304e, 0xf81b870, 0x24e2203f, 0x8d04bc62, 0x13f1bc9b, 0xca94663a, 0x11d9788d, 0x667a3f32, 0x497cec4a, 0xf461a9a0, 0xa8bc93b5, 0x97a8dd2, 0x626d4ad3, 0xb52d6c29, 0xaa3625cd, 0x6e552334, 0x928ecbe4, 0x473411f9, 0x3049697a, 0x2f9da94d, 0x98b4740d, 0xd4d32696, 0x4a1afa32, 0x46e55a33, 0x9948ecbf, 0xa553451f, 0xd344b299, 0x1379dc98, 0x29ab5541, 0x4d8d366b, 0xc4a5b7a3, 0x8ae09bb7, 0xfa7294d3, 0xdc524e9a, 0x89392989, 0xf6b02795, 0x789d13c4, 0x78d293b2, 0x624f5b02, 0x3fac49f4, 0xa2280911, 0x9fa46505, 0x93542ac4, 0x50ca9a84, 0x8c4a2452, 0x28d58945, 0xa4450ca2, 0x1488c0a3, 0x91aa884d])
set_option maxRecDepth 10000 in
def packedNum_174 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8a436c51, 0x49f1494d, 0x52e3029, 0xd8dca647, 0x829c9b14, 0x846e53f3, 0xc1516d8a, 0x3d30aa55, 0x4ea936d5, 0xa65f1532, 0x70552302, 0x56af8aac, 0x3e2ac8dd, 0xac47055d, 0xd2959ac4, 0x569a9ab2, 0x8c4adc52, 0x2bb5895c, 0x2457a30, 0x15f488ad, 0x5232b609, 0xeaf26c57, 0x294d602b, 0x258a292c, 0x98b1d6, 0x2c21716, 0x104c592b, 0x816349ab, 0x96312c91, 0x88b35625, 0xd0951674, 0x6c5991aa, 0x6a4f8b4a, 0x382d7181, 0xb6c6e5b2, 0x5c16e4d8, 0x5c2372df, 0xce0b8b6c, 0xade9b572, 0x9275c9b0, 0x1730f8b9, 0x6382e918, 0xebb57c5d, 0xe9f17646, 0x25e2382e, 0xa028bcc5, 0xe2f60557, 0xe9645f0a, 0x917e2d8b, 0x1362fe4, 0xf8c0a746, 0x6951824, 0x6c6112e3, 0x868a4c2a, 0xaaf4051, 0xc395c5fc, 0x5b1882c8, 0x5ec12312, 0x4e8c526c, 0x3189f18b, 0x25c6352a, 0x98f4d8c7, 0xc1432114, 0x8c692860])
set_option maxRecDepth 10000 in
def packedNum_175 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x49b1914c, 0xc64d3a32, 0xc048ca27, 0x43000957, 0x39246101, 0xa18a24ac, 0x553231c4, 0xd8cb26c6, 0xfa091974, 0x2460412a, 0x8b24ac41, 0x2b322951, 0xcaa5c64d, 0x5d974d8, 0x52823a6e, 0x28ecc05f, 0x33257d6a, 0xc5e66a29, 0x19c8becd, 0x812afc09, 0x8c282860, 0x84958924, 0x463c9431, 0x44acc925, 0x6b2c9719, 0xb96d55c3, 0xb19d8c0b, 0x7e36b3d1, 0xc0d024c6, 0x44931a18, 0x6068e303, 0xa56d8d24, 0xb6348d81, 0xbc824695, 0x95186248, 0x6753634c, 0x4acd3a54, 0x33c9b1a8, 0xa7c6a532, 0x1aaac0cf, 0x2bc3575c, 0xd6d606b, 0xf5e1aeae, 0x6c23035, 0xa0bad8c6, 0x735a575a, 0x9d606c9b, 0xa1b4ac4d, 0xdab536b5, 0xc4dbb5e6, 0x72db9b86, 0x626eab03, 0xbcad0ddd, 0xb837b5a9, 0xdfd786fa, 0xdd3802e, 0x7041fb80, 0x26ea6057, 0xb864fdc2, 0xa415b0ab, 0x5a3484d0, 0x52736092, 0xee23516c, 0xcd65c56a])
set_option maxRecDepth 10000 in
def packedNum_176 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd71dadb8, 0xe2bad585, 0xeb62971a, 0x4b61721a, 0x71ca6d2e, 0xceb03611, 0xd4dd5686, 0xa8195bea, 0x6556036a, 0x782daba1, 0xacb96d45, 0xe6d60731, 0x595ceac4, 0x742b639f, 0xadce8d6d, 0x370da1d2, 0xd686d2b0, 0x1c8af0dd, 0x33e3a79c, 0xad605d75, 0xad71af2b, 0x5721aeba, 0x76daeb36, 0x436b581d, 0xfd6a6f2b, 0x91d86b8d, 0xdab03b2d, 0xe0ded686, 0xb59c1c8a, 0x6276f3e3, 0xdd8dcee4, 0xb73ab5b1, 0xef458762, 0x181df8b2, 0x74e30b9b, 0x8d2e7462, 0x3b91b9da, 0xc60782b7, 0x1e18e0e7, 0x228bc15f, 0xf14566e, 0x9165e38b, 0x7962d3c, 0x48c2e846, 0x4ba5189d, 0xec6e76e3, 0xc1e68d0e, 0x5d363a31, 0xc4eac606, 0xcf589d88, 0x44782b73, 0xa2468d02, 0x233ce919, 0xf4256781, 0x8d5e746a, 0x7a5ab3c0, 0x4d8f526c, 0x3d89c1eb, 0x4627b6b8, 0x1ef488f7, 0x5a9be0d1, 0xaf94527c, 0x8089f302, 0xc7d4173e])
set_option maxRecDepth 10000 in
def packedNum_177 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3048fb13, 0xd2d04f5f, 0xc3627dda, 0x89d58c0f, 0xe6b13b11, 0xd8fd56e7, 0xf9181fb4, 0x547f5223, 0xd5488fba, 0x12348d41, 0xff1447c4, 0x951d8488, 0x7fda23f0, 0xcf900670, 0x40491201, 0xa467c812, 0xa008c2fc, 0xdab3f491, 0x900c6180, 0xadc2046c, 0x81ab840, 0x8ad903b6, 0x8c124da0, 0x53477f12, 0x5a076bb0, 0x1e3640b1, 0x88fda648, 0x2edb2084, 0x6c82d303, 0xa5461015, 0x3832f591, 0x6c7c832, 0xdb5dc6bb, 0x83923418, 0x6daeeb5d, 0x41edb20d, 0xb62841b6, 0xe1226908, 0xe293fc54, 0x50902584, 0xa0fa1406, 0xd8582642, 0x4b4a082, 0x3fe989f, 0xc362755b, 0xba17ac4e, 0x65304315, 0x690d36c8, 0x2e8d6132, 0x3580130c, 0x14c30c2, 0x3243715a, 0xe826872, 0x9761e48f, 0x865a8c16, 0x6d8f6356, 0x434d920b, 0x25d65d36, 0x60c4daee, 0x536bba97, 0xf0fb4683, 0x6989e046, 0x58393740, 0x26ab1034])
set_option maxRecDepth 10000 in
def packedNum_178 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3442d75e, 0x1c598892, 0x562048b1, 0x912ebc49, 0xdd0db628, 0x4a8d61f6, 0x6288d2cc, 0x1c6c5022, 0x3044d582, 0x13c5889a, 0x5b2286c1, 0x8a6b6450, 0x8c115458, 0x45716229, 0x4608b2b0, 0x22d6a116, 0xab645a1b, 0x117c588b, 0x11462e8c, 0x18c62cc6, 0x36b31935, 0x8c691763, 0xb4598d62, 0x66374a31, 0xe62c4709, 0xd11d4608, 0x78d3a3b8, 0x468e9b64, 0x396891eb, 0xae476db2, 0x1e5608e5, 0x1623ead1, 0x9023047f, 0x68320c68, 0x4791823c, 0x34590236, 0x23e69b21, 0xa3047ed1, 0x920c6c8f, 0x91a24329, 0x89142648, 0x4a32346, 0xcc6494a3, 0xba5e8d52, 0xb23c69d1, 0xc528c795, 0xb319a528, 0x7097a364, 0x6891db04, 0x488c91f3, 0xb646e9b2, 0x23c6c925, 0x9b235ad9, 0x929b6470, 0xad91f46c, 0x474db236, 0x359901b6, 0x24bad91e, 0x1a8c975b, 0x124d688f, 0x55a23cac, 0x9931a8c9, 0x86b91e35, 0x447b5824])
set_option maxRecDepth 10000 in
def packedNum_179 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6b5c8fab, 0x8242ad12, 0x2eb649d5, 0xc11cc509, 0x9cd72488, 0x5c90ab44, 0x3eac125b, 0xb647b5a2, 0x25d6c93a, 0xd664f6a3, 0x926b0484, 0x8b121568, 0x49718239, 0xb598e62e, 0x24aac11e, 0xe2c47b5a, 0x9274608f, 0x28d25006, 0x194ab04a, 0x32692935, 0xc4a95b25, 0x74609562, 0x62546c12, 0x2e304ad1, 0x89280149, 0xaf582532, 0x6c944124, 0x520492c5, 0x224ae512, 0x25a44939, 0xd12544a9, 0x9641f4b0, 0x6b12b951, 0x49cd825a, 0xb5896130, 0xa4b6c12d, 0x5ac4b80b, 0x11cc5897, 0x29125e8c, 0x49752a47, 0xf4b12fb4, 0x472d625, 0xa44981b, 0x82624693, 0x92284c60, 0x29320349, 0xcad02640, 0x994104])
set_option maxRecDepth 10000 in
def packedNum_180 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_169, packedNum_170, packedNum_171, packedNum_172, packedNum_173, packedNum_174, packedNum_175, packedNum_176, packedNum_177, packedNum_178, packedNum_179])
set_option maxRecDepth 10000 in
def packedNum_181 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff])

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

def m_736 : Nat := packedNum_15
def s_736 : List Nat := [packedNum_16, packedNum_17, packedNum_18]
def g_736 : Nat := packedNum_19
def bds_736 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_736 : KnownBin bds_736 := by intro b hb; simp [bds_736] at hb
theorem sub_736 : ∀ b ∈ bds_736, m_736 &&& b.1 = b.1 := by intro b hb; simp [bds_736] at hb
theorem gl_736 : ∀ b ∈ bds_736, canon b.1 g_736 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_736] at hb
set_option maxRecDepth 10000 in
def f_736 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_736 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_736 : dagCheckRootsF m_736 g_736 bds_736 (dagRefF 1 (dagTraceF m_736 s_736 3 f_736) l_736 0) s_736 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_736_0 : treeBlockF 0 1 (dagCheckNodeF m_736 g_736 bds_736 1 (dagTraceF m_736 s_736 3 f_736) l_736) = true := by decide +kernel
theorem nc_736 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_736 g_736 bds_736 1 (dagTraceF m_736 s_736 3 f_736) l_736) k = true := (fun _ h1 h2 => treeBlockF_at nb_736_0 h1 h2)
theorem lb_736 : LowerBin m_736 s_736 g_736 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_736 sub_736 gl_736 rc_736 nc_736
def m_1064 : Nat := packedNum_20
def s_1064 : List Nat := [packedNum_21, packedNum_15, packedNum_22, packedNum_23]
def g_1064 : Nat := packedNum_24
def bds_1064 : List (Nat × List Nat × Nat × Nat) := [(m_736, s_736, 4, g_736)]
theorem kn_1064 : KnownBin bds_1064 := by
  intro b hb; simp only [bds_1064, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_736
theorem sub_1064 : ∀ b ∈ bds_1064, m_1064 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1064, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1064 : ∀ b ∈ bds_1064, canon b.1 g_1064 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1064, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1064 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1064 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1064 : dagCheckRootsF m_1064 g_1064 bds_1064 (dagRefF 0 (dagTraceF m_1064 s_1064 4 f_1064) l_1064 0) s_1064 4 = true := by decide +kernel
theorem nc_1064 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1064 g_1064 bds_1064 0 (dagTraceF m_1064 s_1064 4 f_1064) l_1064) k = true := by omega
theorem lb_1064 : LowerBin m_1064 s_1064 g_1064 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1064 sub_1064 gl_1064 rc_1064 nc_1064
def m_723 : Nat := packedNum_25
def s_723 : List Nat := [packedNum_26, packedNum_27, packedNum_28]
def g_723 : Nat := packedNum_29
def bds_723 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_723 : KnownBin bds_723 := by intro b hb; simp [bds_723] at hb
theorem sub_723 : ∀ b ∈ bds_723, m_723 &&& b.1 = b.1 := by intro b hb; simp [bds_723] at hb
theorem gl_723 : ∀ b ∈ bds_723, canon b.1 g_723 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_723] at hb
set_option maxRecDepth 10000 in
def f_723 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_723 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_723 : dagCheckRootsF m_723 g_723 bds_723 (dagRefF 1 (dagTraceF m_723 s_723 3 f_723) l_723 0) s_723 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_723_0 : treeBlockF 0 1 (dagCheckNodeF m_723 g_723 bds_723 1 (dagTraceF m_723 s_723 3 f_723) l_723) = true := by decide +kernel
theorem nc_723 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_723 g_723 bds_723 1 (dagTraceF m_723 s_723 3 f_723) l_723) k = true := (fun _ h1 h2 => treeBlockF_at nb_723_0 h1 h2)
theorem lb_723 : LowerBin m_723 s_723 g_723 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_723 sub_723 gl_723 rc_723 nc_723
def m_991 : Nat := packedNum_30
def s_991 : List Nat := [packedNum_31, packedNum_32, packedNum_33, packedNum_21]
def g_991 : Nat := packedNum_34
def bds_991 : List (Nat × List Nat × Nat × Nat) := [(m_723, s_723, 4, g_723)]
theorem kn_991 : KnownBin bds_991 := by
  intro b hb; simp only [bds_991, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_723
theorem sub_991 : ∀ b ∈ bds_991, m_991 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_991, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_991 : ∀ b ∈ bds_991, canon b.1 g_991 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_991, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_991 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_991 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_991 : dagCheckRootsF m_991 g_991 bds_991 (dagRefF 0 (dagTraceF m_991 s_991 4 f_991) l_991 0) s_991 4 = true := by decide +kernel
theorem nc_991 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_991 g_991 bds_991 0 (dagTraceF m_991 s_991 4 f_991) l_991) k = true := by omega
theorem lb_991 : LowerBin m_991 s_991 g_991 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_991 sub_991 gl_991 rc_991 nc_991
def m_733 : Nat := packedNum_35
def s_733 : List Nat := [packedNum_26, packedNum_36, packedNum_37]
def g_733 : Nat := packedNum_38
def bds_733 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_733 : KnownBin bds_733 := by intro b hb; simp [bds_733] at hb
theorem sub_733 : ∀ b ∈ bds_733, m_733 &&& b.1 = b.1 := by intro b hb; simp [bds_733] at hb
theorem gl_733 : ∀ b ∈ bds_733, canon b.1 g_733 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_733] at hb
set_option maxRecDepth 10000 in
def f_733 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_733 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_733 : dagCheckRootsF m_733 g_733 bds_733 (dagRefF 1 (dagTraceF m_733 s_733 3 f_733) l_733 0) s_733 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_733_0 : treeBlockF 0 1 (dagCheckNodeF m_733 g_733 bds_733 1 (dagTraceF m_733 s_733 3 f_733) l_733) = true := by decide +kernel
theorem nc_733 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_733 g_733 bds_733 1 (dagTraceF m_733 s_733 3 f_733) l_733) k = true := (fun _ h1 h2 => treeBlockF_at nb_733_0 h1 h2)
theorem lb_733 : LowerBin m_733 s_733 g_733 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_733 sub_733 gl_733 rc_733 nc_733
def m_1062 : Nat := packedNum_39
def s_1062 : List Nat := [packedNum_25, packedNum_35, packedNum_40, packedNum_41]
def g_1062 : Nat := packedNum_42
def bds_1062 : List (Nat × List Nat × Nat × Nat) := [(m_733, s_733, 4, g_733)]
theorem kn_1062 : KnownBin bds_1062 := by
  intro b hb; simp only [bds_1062, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_733
theorem sub_1062 : ∀ b ∈ bds_1062, m_1062 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1062, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1062 : ∀ b ∈ bds_1062, canon b.1 g_1062 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1062, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1062 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1062 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1062 : dagCheckRootsF m_1062 g_1062 bds_1062 (dagRefF 0 (dagTraceF m_1062 s_1062 4 f_1062) l_1062 0) s_1062 4 = true := by decide +kernel
theorem nc_1062 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1062 g_1062 bds_1062 0 (dagTraceF m_1062 s_1062 4 f_1062) l_1062) k = true := by omega
theorem lb_1062 : LowerBin m_1062 s_1062 g_1062 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1062 sub_1062 gl_1062 rc_1062 nc_1062
def m_997 : Nat := packedNum_43
def s_997 : List Nat := [packedNum_31, packedNum_44, packedNum_45, packedNum_15]
def g_997 : Nat := packedNum_46
def bds_997 : List (Nat × List Nat × Nat × Nat) := [(m_736, s_736, 4, g_736)]
theorem kn_997 : KnownBin bds_997 := by
  intro b hb; simp only [bds_997, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_736
theorem sub_997 : ∀ b ∈ bds_997, m_997 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_997, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_997 : ∀ b ∈ bds_997, canon b.1 g_997 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_997, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_997 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_997 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_997 : dagCheckRootsF m_997 g_997 bds_997 (dagRefF 0 (dagTraceF m_997 s_997 3 f_997) l_997 0) s_997 3 = true := by decide +kernel
theorem nc_997 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_997 g_997 bds_997 0 (dagTraceF m_997 s_997 3 f_997) l_997) k = true := by omega
theorem lb_997 : LowerBin m_997 s_997 g_997 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_997 sub_997 gl_997 rc_997 nc_997
def m_1159 : Nat := packedNum_47
def s_1159 : List Nat := [packedNum_30, packedNum_43, packedNum_48, packedNum_49, packedNum_20]
def g_1159 : Nat := packedNum_50
def bds_1159 : List (Nat × List Nat × Nat × Nat) := [(m_1064, s_1064, 5, g_1064), (m_991, s_991, 5, g_991), (m_1062, s_1062, 5, g_1062), (m_997, s_997, 4, g_997), (m_733, s_733, 4, g_733)]
theorem kn_1159 : KnownBin bds_1159 := by
  intro b hb; simp only [bds_1159, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_1064
  · exact lb_991
  · exact lb_1062
  · exact lb_997
  · exact lb_733
theorem sub_1159 : ∀ b ∈ bds_1159, m_1159 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1159, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1159 : ∀ b ∈ bds_1159, canon b.1 g_1159 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1159, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1159 : Nat → Nat × Nat := unpackForestF packedNum_51 2 10
set_option maxRecDepth 10000 in
def l_1159 : Nat → Nat → Option Nat := unpackLinksF packedNum_52 packedNum_53 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_1159 : dagCheckRootsF m_1159 g_1159 bds_1159 (dagRefF 9 (dagTraceF m_1159 s_1159 6 f_1159) l_1159 0) s_1159 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1159_0 : treeBlockF 0 9 (dagCheckNodeF m_1159 g_1159 bds_1159 9 (dagTraceF m_1159 s_1159 6 f_1159) l_1159) = true := by decide +kernel
theorem nc_1159 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_1159 g_1159 bds_1159 9 (dagTraceF m_1159 s_1159 6 f_1159) l_1159) k = true := (fun _ h1 h2 => treeBlockF_at nb_1159_0 h1 h2)
theorem lb_1159 : LowerBin m_1159 s_1159 g_1159 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1159 sub_1159 gl_1159 rc_1159 nc_1159
def m_739 : Nat := packedNum_54
def s_739 : List Nat := [packedNum_55, packedNum_56, packedNum_57]
def g_739 : Nat := packedNum_58
def bds_739 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_739 : KnownBin bds_739 := by intro b hb; simp [bds_739] at hb
theorem sub_739 : ∀ b ∈ bds_739, m_739 &&& b.1 = b.1 := by intro b hb; simp [bds_739] at hb
theorem gl_739 : ∀ b ∈ bds_739, canon b.1 g_739 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_739] at hb
set_option maxRecDepth 10000 in
def f_739 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_739 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_739 : dagCheckRootsF m_739 g_739 bds_739 (dagRefF 1 (dagTraceF m_739 s_739 3 f_739) l_739 0) s_739 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_739_0 : treeBlockF 0 1 (dagCheckNodeF m_739 g_739 bds_739 1 (dagTraceF m_739 s_739 3 f_739) l_739) = true := by decide +kernel
theorem nc_739 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_739 g_739 bds_739 1 (dagTraceF m_739 s_739 3 f_739) l_739) k = true := (fun _ h1 h2 => treeBlockF_at nb_739_0 h1 h2)
theorem lb_739 : LowerBin m_739 s_739 g_739 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_739 sub_739 gl_739 rc_739 nc_739
def m_1066 : Nat := packedNum_59
def s_1066 : List Nat := [packedNum_60, packedNum_54, packedNum_61, packedNum_62]
def g_1066 : Nat := packedNum_63
def bds_1066 : List (Nat × List Nat × Nat × Nat) := [(m_739, s_739, 4, g_739)]
theorem kn_1066 : KnownBin bds_1066 := by
  intro b hb; simp only [bds_1066, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_739
theorem sub_1066 : ∀ b ∈ bds_1066, m_1066 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1066, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1066 : ∀ b ∈ bds_1066, canon b.1 g_1066 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1066, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1066 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1066 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1066 : dagCheckRootsF m_1066 g_1066 bds_1066 (dagRefF 0 (dagTraceF m_1066 s_1066 4 f_1066) l_1066 0) s_1066 4 = true := by decide +kernel
theorem nc_1066 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1066 g_1066 bds_1066 0 (dagTraceF m_1066 s_1066 4 f_1066) l_1066) k = true := by omega
theorem lb_1066 : LowerBin m_1066 s_1066 g_1066 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1066 sub_1066 gl_1066 rc_1066 nc_1066
def m_919 : Nat := packedNum_64
def s_919 : List Nat := [packedNum_65, packedNum_66, packedNum_67, packedNum_60]
def g_919 : Nat := packedNum_68
def bds_919 : List (Nat × List Nat × Nat × Nat) := [(m_723, s_723, 4, g_723)]
theorem kn_919 : KnownBin bds_919 := by
  intro b hb; simp only [bds_919, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_723
theorem sub_919 : ∀ b ∈ bds_919, m_919 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_919, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_919 : ∀ b ∈ bds_919, canon b.1 g_919 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_919, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_919 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_919 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_919 : dagCheckRootsF m_919 g_919 bds_919 (dagRefF 0 (dagTraceF m_919 s_919 4 f_919) l_919 0) s_919 4 = true := by decide +kernel
theorem nc_919 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_919 g_919 bds_919 0 (dagTraceF m_919 s_919 4 f_919) l_919) k = true := by omega
theorem lb_919 : LowerBin m_919 s_919 g_919 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_919 sub_919 gl_919 rc_919 nc_919
def m_925 : Nat := packedNum_69
def s_925 : List Nat := [packedNum_65, packedNum_70, packedNum_71, packedNum_54]
def g_925 : Nat := packedNum_72
def bds_925 : List (Nat × List Nat × Nat × Nat) := [(m_739, s_739, 4, g_739)]
theorem kn_925 : KnownBin bds_925 := by
  intro b hb; simp only [bds_925, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_739
theorem sub_925 : ∀ b ∈ bds_925, m_925 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_925, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_925 : ∀ b ∈ bds_925, canon b.1 g_925 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_925, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_925 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_925 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_925 : dagCheckRootsF m_925 g_925 bds_925 (dagRefF 0 (dagTraceF m_925 s_925 3 f_925) l_925 0) s_925 3 = true := by decide +kernel
theorem nc_925 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_925 g_925 bds_925 0 (dagTraceF m_925 s_925 3 f_925) l_925) k = true := by omega
theorem lb_925 : LowerBin m_925 s_925 g_925 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_925 sub_925 gl_925 rc_925 nc_925
def m_1139 : Nat := packedNum_73
def s_1139 : List Nat := [packedNum_64, packedNum_69, packedNum_74, packedNum_75, packedNum_59]
def g_1139 : Nat := packedNum_76
def bds_1139 : List (Nat × List Nat × Nat × Nat) := [(m_1066, s_1066, 5, g_1066), (m_1062, s_1062, 5, g_1062), (m_919, s_919, 5, g_919), (m_925, s_925, 4, g_925), (m_739, s_739, 4, g_739)]
theorem kn_1139 : KnownBin bds_1139 := by
  intro b hb; simp only [bds_1139, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_1066
  · exact lb_1062
  · exact lb_919
  · exact lb_925
  · exact lb_739
theorem sub_1139 : ∀ b ∈ bds_1139, m_1139 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1139, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1139 : ∀ b ∈ bds_1139, canon b.1 g_1139 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1139, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1139 : Nat → Nat × Nat := unpackForestF packedNum_51 2 10
set_option maxRecDepth 10000 in
def l_1139 : Nat → Nat → Option Nat := unpackLinksF packedNum_52 packedNum_53 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_1139 : dagCheckRootsF m_1139 g_1139 bds_1139 (dagRefF 9 (dagTraceF m_1139 s_1139 6 f_1139) l_1139 0) s_1139 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1139_0 : treeBlockF 0 9 (dagCheckNodeF m_1139 g_1139 bds_1139 9 (dagTraceF m_1139 s_1139 6 f_1139) l_1139) = true := by decide +kernel
theorem nc_1139 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_1139 g_1139 bds_1139 9 (dagTraceF m_1139 s_1139 6 f_1139) l_1139) k = true := (fun _ h1 h2 => treeBlockF_at nb_1139_0 h1 h2)
theorem lb_1139 : LowerBin m_1139 s_1139 g_1139 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1139 sub_1139 gl_1139 rc_1139 nc_1139
def m_1103 : Nat := packedNum_77
def s_1103 : List Nat := [packedNum_78, packedNum_79, packedNum_80, packedNum_81, packedNum_82]
def g_1103 : Nat := packedNum_83
def bds_1103 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1103 : KnownBin bds_1103 := by intro b hb; simp [bds_1103] at hb
theorem sub_1103 : ∀ b ∈ bds_1103, m_1103 &&& b.1 = b.1 := by intro b hb; simp [bds_1103] at hb
theorem gl_1103 : ∀ b ∈ bds_1103, canon b.1 g_1103 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1103] at hb
set_option maxRecDepth 10000 in
def f_1103 : Nat → Nat × Nat := unpackForestF packedNum_84 6 11
set_option maxRecDepth 10000 in
def l_1103 : Nat → Nat → Option Nat := unpackLinksF packedNum_85 packedNum_86 13 6 11 7 7
set_option maxHeartbeats 0 in
theorem rc_1103 : dagCheckRootsF m_1103 g_1103 bds_1103 (dagRefF 105 (dagTraceF m_1103 s_1103 6 f_1103) l_1103 0) s_1103 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1103_0 : treeBlockF 0 16 (dagCheckNodeF m_1103 g_1103 bds_1103 105 (dagTraceF m_1103 s_1103 6 f_1103) l_1103) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1103_1 : treeBlockF 16 32 (dagCheckNodeF m_1103 g_1103 bds_1103 105 (dagTraceF m_1103 s_1103 6 f_1103) l_1103) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1103_2 : treeBlockF 32 48 (dagCheckNodeF m_1103 g_1103 bds_1103 105 (dagTraceF m_1103 s_1103 6 f_1103) l_1103) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1103_3 : treeBlockF 48 64 (dagCheckNodeF m_1103 g_1103 bds_1103 105 (dagTraceF m_1103 s_1103 6 f_1103) l_1103) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1103_4 : treeBlockF 64 80 (dagCheckNodeF m_1103 g_1103 bds_1103 105 (dagTraceF m_1103 s_1103 6 f_1103) l_1103) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1103_5 : treeBlockF 80 96 (dagCheckNodeF m_1103 g_1103 bds_1103 105 (dagTraceF m_1103 s_1103 6 f_1103) l_1103) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1103_6 : treeBlockF 96 105 (dagCheckNodeF m_1103 g_1103 bds_1103 105 (dagTraceF m_1103 s_1103 6 f_1103) l_1103) = true := by decide +kernel
theorem nj_1103_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1103 g_1103 bds_1103 105 (dagTraceF m_1103 s_1103 6 f_1103) l_1103) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1103_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1103_1 h1 h2)
theorem nj_1103_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_1103 g_1103 bds_1103 105 (dagTraceF m_1103 s_1103 6 f_1103) l_1103) k = true := block_join nj_1103_1 (fun _ h1 h2 => treeBlockF_at nb_1103_2 h1 h2)
theorem nj_1103_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_1103 g_1103 bds_1103 105 (dagTraceF m_1103 s_1103 6 f_1103) l_1103) k = true := block_join nj_1103_2 (fun _ h1 h2 => treeBlockF_at nb_1103_3 h1 h2)
theorem nj_1103_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_1103 g_1103 bds_1103 105 (dagTraceF m_1103 s_1103 6 f_1103) l_1103) k = true := block_join nj_1103_3 (fun _ h1 h2 => treeBlockF_at nb_1103_4 h1 h2)
theorem nj_1103_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_1103 g_1103 bds_1103 105 (dagTraceF m_1103 s_1103 6 f_1103) l_1103) k = true := block_join nj_1103_4 (fun _ h1 h2 => treeBlockF_at nb_1103_5 h1 h2)
theorem nj_1103_6 : ∀ k, 0 ≤ k → k < 105 → (dagCheckNodeF m_1103 g_1103 bds_1103 105 (dagTraceF m_1103 s_1103 6 f_1103) l_1103) k = true := block_join nj_1103_5 (fun _ h1 h2 => treeBlockF_at nb_1103_6 h1 h2)
theorem nc_1103 : ∀ k, 0 ≤ k → k < 105 → (dagCheckNodeF m_1103 g_1103 bds_1103 105 (dagTraceF m_1103 s_1103 6 f_1103) l_1103) k = true := nj_1103_6
theorem lb_1103 : LowerBin m_1103 s_1103 g_1103 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1103 sub_1103 gl_1103 rc_1103 nc_1103
def m_1161 : Nat := packedNum_87
def s_1161 : List Nat := [packedNum_88, packedNum_89, packedNum_90, packedNum_91, 0x55555555]
def g_1161 : Nat := packedNum_92
def bds_1161 : List (Nat × List Nat × Nat × Nat) := [(m_1066, s_1066, 5, g_1066)]
theorem kn_1161 : KnownBin bds_1161 := by
  intro b hb; simp only [bds_1161, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1066
theorem sub_1161 : ∀ b ∈ bds_1161, m_1161 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1161, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1161 : ∀ b ∈ bds_1161, canon b.1 g_1161 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1161, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1161 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1161 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1161 : dagCheckRootsF m_1161 g_1161 bds_1161 (dagRefF 0 (dagTraceF m_1161 s_1161 5 f_1161) l_1161 0) s_1161 5 = true := by decide +kernel
theorem nc_1161 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1161 g_1161 bds_1161 0 (dagTraceF m_1161 s_1161 5 f_1161) l_1161) k = true := by omega
theorem lb_1161 : LowerBin m_1161 s_1161 g_1161 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1161 sub_1161 gl_1161 rc_1161 nc_1161
def m_1141 : Nat := packedNum_93
def s_1141 : List Nat := [packedNum_94, packedNum_95, packedNum_96, packedNum_97, 0x55555555]
def g_1141 : Nat := packedNum_98
def bds_1141 : List (Nat × List Nat × Nat × Nat) := [(m_1064, s_1064, 5, g_1064)]
theorem kn_1141 : KnownBin bds_1141 := by
  intro b hb; simp only [bds_1141, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1064
theorem sub_1141 : ∀ b ∈ bds_1141, m_1141 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1141, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1141 : ∀ b ∈ bds_1141, canon b.1 g_1141 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1141, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1141 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1141 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1141 : dagCheckRootsF m_1141 g_1141 bds_1141 (dagRefF 0 (dagTraceF m_1141 s_1141 5 f_1141) l_1141 0) s_1141 5 = true := by decide +kernel
theorem nc_1141 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1141 g_1141 bds_1141 0 (dagTraceF m_1141 s_1141 5 f_1141) l_1141) k = true := by omega
theorem lb_1141 : LowerBin m_1141 s_1141 g_1141 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1141 sub_1141 gl_1141 rc_1141 nc_1141
def m_1000 : Nat := packedNum_89
def s_1000 : List Nat := [packedNum_99, packedNum_100, packedNum_101, 0x5050505]
def g_1000 : Nat := packedNum_102
def bds_1000 : List (Nat × List Nat × Nat × Nat) := [(m_739, s_739, 4, g_739)]
theorem kn_1000 : KnownBin bds_1000 := by
  intro b hb; simp only [bds_1000, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_739
theorem sub_1000 : ∀ b ∈ bds_1000, m_1000 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1000, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1000 : ∀ b ∈ bds_1000, canon b.1 g_1000 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1000, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1000 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1000 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1000 : dagCheckRootsF m_1000 g_1000 bds_1000 (dagRefF 0 (dagTraceF m_1000 s_1000 4 f_1000) l_1000 0) s_1000 4 = true := by decide +kernel
theorem nc_1000 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1000 g_1000 bds_1000 0 (dagTraceF m_1000 s_1000 4 f_1000) l_1000) k = true := by omega
theorem lb_1000 : LowerBin m_1000 s_1000 g_1000 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1000 sub_1000 gl_1000 rc_1000 nc_1000
def m_1105 : Nat := packedNum_103
def s_1105 : List Nat := [packedNum_104, packedNum_105, packedNum_106, packedNum_95, packedNum_89]
def g_1105 : Nat := packedNum_107
def bds_1105 : List (Nat × List Nat × Nat × Nat) := [(m_1000, s_1000, 5, g_1000)]
theorem kn_1105 : KnownBin bds_1105 := by
  intro b hb; simp only [bds_1105, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1000
theorem sub_1105 : ∀ b ∈ bds_1105, m_1105 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1105, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1105 : ∀ b ∈ bds_1105, canon b.1 g_1105 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1105, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1105 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1105 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1105 : dagCheckRootsF m_1105 g_1105 bds_1105 (dagRefF 0 (dagTraceF m_1105 s_1105 5 f_1105) l_1105 0) s_1105 5 = true := by decide +kernel
theorem nc_1105 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1105 g_1105 bds_1105 0 (dagTraceF m_1105 s_1105 5 f_1105) l_1105) k = true := by omega
theorem lb_1105 : LowerBin m_1105 s_1105 g_1105 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1105 sub_1105 gl_1105 rc_1105 nc_1105
def m_1102 : Nat := packedNum_108
def s_1102 : List Nat := [packedNum_104, packedNum_109, packedNum_110, packedNum_94, packedNum_88]
def g_1102 : Nat := packedNum_111
def bds_1102 : List (Nat × List Nat × Nat × Nat) := [(m_991, s_991, 5, g_991)]
theorem kn_1102 : KnownBin bds_1102 := by
  intro b hb; simp only [bds_1102, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_991
theorem sub_1102 : ∀ b ∈ bds_1102, m_1102 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1102, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1102 : ∀ b ∈ bds_1102, canon b.1 g_1102 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1102, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1102 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1102 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1102 : dagCheckRootsF m_1102 g_1102 bds_1102 (dagRefF 0 (dagTraceF m_1102 s_1102 5 f_1102) l_1102 0) s_1102 5 = true := by decide +kernel
theorem nc_1102 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1102 g_1102 bds_1102 0 (dagTraceF m_1102 s_1102 5 f_1102) l_1102) k = true := by omega
theorem lb_1102 : LowerBin m_1102 s_1102 g_1102 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1102 sub_1102 gl_1102 rc_1102 nc_1102
def m_899 : Nat := packedNum_112
def s_899 : List Nat := [packedNum_113, packedNum_114, packedNum_115, packedNum_116]
def g_899 : Nat := packedNum_117
def bds_899 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_899 : KnownBin bds_899 := by intro b hb; simp [bds_899] at hb
theorem sub_899 : ∀ b ∈ bds_899, m_899 &&& b.1 = b.1 := by intro b hb; simp [bds_899] at hb
theorem gl_899 : ∀ b ∈ bds_899, canon b.1 g_899 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_899] at hb
set_option maxRecDepth 10000 in
def f_899 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_899 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_899 : dagCheckRootsF m_899 g_899 bds_899 (dagRefF 1 (dagTraceF m_899 s_899 3 f_899) l_899 0) s_899 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_899_0 : treeBlockF 0 1 (dagCheckNodeF m_899 g_899 bds_899 1 (dagTraceF m_899 s_899 3 f_899) l_899) = true := by decide +kernel
theorem nc_899 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_899 g_899 bds_899 1 (dagTraceF m_899 s_899 3 f_899) l_899) k = true := (fun _ h1 h2 => treeBlockF_at nb_899_0 h1 h2)
theorem lb_899 : LowerBin m_899 s_899 g_899 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_899 sub_899 gl_899 rc_899 nc_899
def m_1125 : Nat := packedNum_118
def s_1125 : List Nat := [packedNum_110, packedNum_106, packedNum_119, packedNum_97, packedNum_91]
def g_1125 : Nat := packedNum_120
def bds_1125 : List (Nat × List Nat × Nat × Nat) := [(m_899, s_899, 4, g_899)]
theorem kn_1125 : KnownBin bds_1125 := by
  intro b hb; simp only [bds_1125, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_899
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
def m_878 : Nat := packedNum_121
def s_878 : List Nat := [packedNum_122, packedNum_123, packedNum_124, packedNum_125]
def g_878 : Nat := packedNum_126
def bds_878 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_878 : KnownBin bds_878 := by intro b hb; simp [bds_878] at hb
theorem sub_878 : ∀ b ∈ bds_878, m_878 &&& b.1 = b.1 := by intro b hb; simp [bds_878] at hb
theorem gl_878 : ∀ b ∈ bds_878, canon b.1 g_878 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_878] at hb
set_option maxRecDepth 10000 in
def f_878 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_878 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_878 : dagCheckRootsF m_878 g_878 bds_878 (dagRefF 1 (dagTraceF m_878 s_878 3 f_878) l_878 0) s_878 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_878_0 : treeBlockF 0 1 (dagCheckNodeF m_878 g_878 bds_878 1 (dagTraceF m_878 s_878 3 f_878) l_878) = true := by decide +kernel
theorem nc_878 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_878 g_878 bds_878 1 (dagTraceF m_878 s_878 3 f_878) l_878) k = true := (fun _ h1 h2 => treeBlockF_at nb_878_0 h1 h2)
theorem lb_878 : LowerBin m_878 s_878 g_878 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_878 sub_878 gl_878 rc_878 nc_878
def m_1123 : Nat := packedNum_127
def s_1123 : List Nat := [packedNum_121, packedNum_128, packedNum_129, packedNum_130, packedNum_131]
def g_1123 : Nat := packedNum_132
def bds_1123 : List (Nat × List Nat × Nat × Nat) := [(m_878, s_878, 4, g_878)]
theorem kn_1123 : KnownBin bds_1123 := by
  intro b hb; simp only [bds_1123, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_878
theorem sub_1123 : ∀ b ∈ bds_1123, m_1123 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1123, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1123 : ∀ b ∈ bds_1123, canon b.1 g_1123 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1123, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1123 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1123 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1123 : dagCheckRootsF m_1123 g_1123 bds_1123 (dagRefF 0 (dagTraceF m_1123 s_1123 4 f_1123) l_1123 0) s_1123 4 = true := by decide +kernel
theorem nc_1123 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1123 g_1123 bds_1123 0 (dagTraceF m_1123 s_1123 4 f_1123) l_1123) k = true := by omega
theorem lb_1123 : LowerBin m_1123 s_1123 g_1123 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1123 sub_1123 gl_1123 rc_1123 nc_1123
def m_897 : Nat := packedNum_129
def s_897 : List Nat := [packedNum_123, packedNum_133, packedNum_134, packedNum_135]
def g_897 : Nat := packedNum_136
def bds_897 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_897 : KnownBin bds_897 := by intro b hb; simp [bds_897] at hb
theorem sub_897 : ∀ b ∈ bds_897, m_897 &&& b.1 = b.1 := by intro b hb; simp [bds_897] at hb
theorem gl_897 : ∀ b ∈ bds_897, canon b.1 g_897 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_897] at hb
set_option maxRecDepth 10000 in
def f_897 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_897 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_897 : dagCheckRootsF m_897 g_897 bds_897 (dagRefF 1 (dagTraceF m_897 s_897 3 f_897) l_897 0) s_897 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_897_0 : treeBlockF 0 1 (dagCheckNodeF m_897 g_897 bds_897 1 (dagTraceF m_897 s_897 3 f_897) l_897) = true := by decide +kernel
theorem nc_897 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_897 g_897 bds_897 1 (dagTraceF m_897 s_897 3 f_897) l_897) k = true := (fun _ h1 h2 => treeBlockF_at nb_897_0 h1 h2)
theorem lb_897 : LowerBin m_897 s_897 g_897 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_897 sub_897 gl_897 rc_897 nc_897
def m_1113 : Nat := packedNum_137
def s_1113 : List Nat := [packedNum_109, packedNum_105, packedNum_119, packedNum_96, packedNum_90]
def g_1113 : Nat := packedNum_138
def bds_1113 : List (Nat × List Nat × Nat × Nat) := [(m_897, s_897, 4, g_897)]
theorem kn_1113 : KnownBin bds_1113 := by
  intro b hb; simp only [bds_1113, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_897
theorem sub_1113 : ∀ b ∈ bds_1113, m_1113 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1113, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1113 : ∀ b ∈ bds_1113, canon b.1 g_1113 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1113, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1113 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1113 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1113 : dagCheckRootsF m_1113 g_1113 bds_1113 (dagRefF 0 (dagTraceF m_1113 s_1113 4 f_1113) l_1113 0) s_1113 4 = true := by decide +kernel
theorem nc_1113 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1113 g_1113 bds_1113 0 (dagTraceF m_1113 s_1113 4 f_1113) l_1113) k = true := by omega
theorem lb_1113 : LowerBin m_1113 s_1113 g_1113 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1113 sub_1113 gl_1113 rc_1113 nc_1113
def m_859 : Nat := packedNum_139
def s_859 : List Nat := [packedNum_140, packedNum_113, packedNum_141, packedNum_142]
def g_859 : Nat := packedNum_143
def bds_859 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_859 : KnownBin bds_859 := by intro b hb; simp [bds_859] at hb
theorem sub_859 : ∀ b ∈ bds_859, m_859 &&& b.1 = b.1 := by intro b hb; simp [bds_859] at hb
theorem gl_859 : ∀ b ∈ bds_859, canon b.1 g_859 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_859] at hb
set_option maxRecDepth 10000 in
def f_859 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_859 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_859 : dagCheckRootsF m_859 g_859 bds_859 (dagRefF 1 (dagTraceF m_859 s_859 3 f_859) l_859 0) s_859 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_859_0 : treeBlockF 0 1 (dagCheckNodeF m_859 g_859 bds_859 1 (dagTraceF m_859 s_859 3 f_859) l_859) = true := by decide +kernel
theorem nc_859 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_859 g_859 bds_859 1 (dagTraceF m_859 s_859 3 f_859) l_859) k = true := (fun _ h1 h2 => treeBlockF_at nb_859_0 h1 h2)
theorem lb_859 : LowerBin m_859 s_859 g_859 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_859 sub_859 gl_859 rc_859 nc_859
def m_1111 : Nat := packedNum_144
def s_1111 : List Nat := [packedNum_139, packedNum_145, packedNum_112, packedNum_146, packedNum_147]
def g_1111 : Nat := packedNum_148
def bds_1111 : List (Nat × List Nat × Nat × Nat) := [(m_859, s_859, 4, g_859)]
theorem kn_1111 : KnownBin bds_1111 := by
  intro b hb; simp only [bds_1111, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_859
theorem sub_1111 : ∀ b ∈ bds_1111, m_1111 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1111, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1111 : ∀ b ∈ bds_1111, canon b.1 g_1111 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1111, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1111 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1111 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1111 : dagCheckRootsF m_1111 g_1111 bds_1111 (dagRefF 0 (dagTraceF m_1111 s_1111 4 f_1111) l_1111 0) s_1111 4 = true := by decide +kernel
theorem nc_1111 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1111 g_1111 bds_1111 0 (dagTraceF m_1111 s_1111 4 f_1111) l_1111) k = true := by omega
theorem lb_1111 : LowerBin m_1111 s_1111 g_1111 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1111 sub_1111 gl_1111 rc_1111 nc_1111
def m_928 : Nat := packedNum_95
def s_928 : List Nat := [packedNum_149, packedNum_150, packedNum_151, 0x5050505]
def g_928 : Nat := packedNum_152
def bds_928 : List (Nat × List Nat × Nat × Nat) := [(m_736, s_736, 4, g_736)]
theorem kn_928 : KnownBin bds_928 := by
  intro b hb; simp only [bds_928, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_736
theorem sub_928 : ∀ b ∈ bds_928, m_928 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_928, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_928 : ∀ b ∈ bds_928, canon b.1 g_928 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_928, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_928 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_928 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_928 : dagCheckRootsF m_928 g_928 bds_928 (dagRefF 0 (dagTraceF m_928 s_928 4 f_928) l_928 0) s_928 4 = true := by decide +kernel
theorem nc_928 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_928 g_928 bds_928 0 (dagTraceF m_928 s_928 4 f_928) l_928) k = true := by omega
theorem lb_928 : LowerBin m_928 s_928 g_928 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_928 sub_928 gl_928 rc_928 nc_928
def m_1183 : Nat := packedNum_7
def s_1183 : List Nat := [packedNum_108, packedNum_103, packedNum_137, packedNum_118, packedNum_93, packedNum_87]
def g_1183 : Nat := packedNum_153
def bds_1183 : List (Nat × List Nat × Nat × Nat) := [(m_1159, s_1159, 7, g_1159), (m_1139, s_1139, 7, g_1139), (m_1103, s_1103, 7, g_1103), (m_1161, s_1161, 6, g_1161), (m_1141, s_1141, 6, g_1141), (m_1105, s_1105, 6, g_1105), (m_1102, s_1102, 6, g_1102), (m_1125, s_1125, 5, g_1125), (m_1123, s_1123, 5, g_1123), (m_1113, s_1113, 5, g_1113), (m_1111, s_1111, 5, g_1111), (m_1062, s_1062, 5, g_1062), (m_991, s_991, 5, g_991), (m_928, s_928, 5, g_928), (m_1000, s_1000, 5, g_1000), (m_919, s_919, 5, g_919), (m_1064, s_1064, 5, g_1064), (m_1066, s_1066, 5, g_1066), (m_997, s_997, 4, g_997), (m_925, s_925, 4, g_925), (m_859, s_859, 4, g_859), (m_897, s_897, 4, g_897), (m_899, s_899, 4, g_899), (m_878, s_878, 4, g_878)]
theorem kn_1183 : KnownBin bds_1183 := by
  intro b hb; simp only [bds_1183, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1159
  · exact lb_1139
  · exact lb_1103
  · exact lb_1161
  · exact lb_1141
  · exact lb_1105
  · exact lb_1102
  · exact lb_1125
  · exact lb_1123
  · exact lb_1113
  · exact lb_1111
  · exact lb_1062
  · exact lb_991
  · exact lb_928
  · exact lb_1000
  · exact lb_919
  · exact lb_1064
  · exact lb_1066
  · exact lb_997
  · exact lb_925
  · exact lb_859
  · exact lb_897
  · exact lb_899
  · exact lb_878
theorem sub_1183 : ∀ b ∈ bds_1183, m_1183 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1183, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1183 : ∀ b ∈ bds_1183, canon b.1 g_1183 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1183, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1183 : Nat → Nat × Nat := unpackForestF packedNum_161 10 11
set_option maxRecDepth 10000 in
def l_1183 : Nat → Nat → Option Nat := unpackLinksF packedNum_168 packedNum_180 17 6 11 10 7
set_option maxHeartbeats 0 in
theorem rc_1183 : dagCheckRootsF m_1183 g_1183 bds_1183 (dagRefF 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183 0) s_1183 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_0 : treeBlockF 0 16 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_1 : treeBlockF 16 32 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_2 : treeBlockF 32 48 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_3 : treeBlockF 48 64 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_4 : treeBlockF 64 80 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_5 : treeBlockF 80 96 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_6 : treeBlockF 96 112 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_7 : treeBlockF 112 128 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_8 : treeBlockF 128 144 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_9 : treeBlockF 144 160 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_10 : treeBlockF 160 176 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_11 : treeBlockF 176 192 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_12 : treeBlockF 192 208 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_13 : treeBlockF 208 224 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_14 : treeBlockF 224 240 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_15 : treeBlockF 240 256 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_16 : treeBlockF 256 272 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_17 : treeBlockF 272 288 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_18 : treeBlockF 288 304 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_19 : treeBlockF 304 320 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_20 : treeBlockF 320 336 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_21 : treeBlockF 336 352 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_22 : treeBlockF 352 368 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_23 : treeBlockF 368 384 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_24 : treeBlockF 384 400 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_25 : treeBlockF 400 416 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_26 : treeBlockF 416 432 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_27 : treeBlockF 432 448 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_28 : treeBlockF 448 464 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_29 : treeBlockF 464 480 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_30 : treeBlockF 480 496 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_31 : treeBlockF 496 512 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_32 : treeBlockF 512 528 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_33 : treeBlockF 528 544 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_34 : treeBlockF 544 560 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_35 : treeBlockF 560 576 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_36 : treeBlockF 576 592 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_37 : treeBlockF 592 608 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1183_38 : treeBlockF 608 614 (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) = true := by decide +kernel
theorem nj_1183_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1183_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1183_1 h1 h2)
theorem nj_1183_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_1 (fun _ h1 h2 => treeBlockF_at nb_1183_2 h1 h2)
theorem nj_1183_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_2 (fun _ h1 h2 => treeBlockF_at nb_1183_3 h1 h2)
theorem nj_1183_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_3 (fun _ h1 h2 => treeBlockF_at nb_1183_4 h1 h2)
theorem nj_1183_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_4 (fun _ h1 h2 => treeBlockF_at nb_1183_5 h1 h2)
theorem nj_1183_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_5 (fun _ h1 h2 => treeBlockF_at nb_1183_6 h1 h2)
theorem nj_1183_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_6 (fun _ h1 h2 => treeBlockF_at nb_1183_7 h1 h2)
theorem nj_1183_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_7 (fun _ h1 h2 => treeBlockF_at nb_1183_8 h1 h2)
theorem nj_1183_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_8 (fun _ h1 h2 => treeBlockF_at nb_1183_9 h1 h2)
theorem nj_1183_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_9 (fun _ h1 h2 => treeBlockF_at nb_1183_10 h1 h2)
theorem nj_1183_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_10 (fun _ h1 h2 => treeBlockF_at nb_1183_11 h1 h2)
theorem nj_1183_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_11 (fun _ h1 h2 => treeBlockF_at nb_1183_12 h1 h2)
theorem nj_1183_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_12 (fun _ h1 h2 => treeBlockF_at nb_1183_13 h1 h2)
theorem nj_1183_14 : ∀ k, 0 ≤ k → k < 240 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_13 (fun _ h1 h2 => treeBlockF_at nb_1183_14 h1 h2)
theorem nj_1183_15 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_14 (fun _ h1 h2 => treeBlockF_at nb_1183_15 h1 h2)
theorem nj_1183_16 : ∀ k, 0 ≤ k → k < 272 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_15 (fun _ h1 h2 => treeBlockF_at nb_1183_16 h1 h2)
theorem nj_1183_17 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_16 (fun _ h1 h2 => treeBlockF_at nb_1183_17 h1 h2)
theorem nj_1183_18 : ∀ k, 0 ≤ k → k < 304 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_17 (fun _ h1 h2 => treeBlockF_at nb_1183_18 h1 h2)
theorem nj_1183_19 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_18 (fun _ h1 h2 => treeBlockF_at nb_1183_19 h1 h2)
theorem nj_1183_20 : ∀ k, 0 ≤ k → k < 336 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_19 (fun _ h1 h2 => treeBlockF_at nb_1183_20 h1 h2)
theorem nj_1183_21 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_20 (fun _ h1 h2 => treeBlockF_at nb_1183_21 h1 h2)
theorem nj_1183_22 : ∀ k, 0 ≤ k → k < 368 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_21 (fun _ h1 h2 => treeBlockF_at nb_1183_22 h1 h2)
theorem nj_1183_23 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_22 (fun _ h1 h2 => treeBlockF_at nb_1183_23 h1 h2)
theorem nj_1183_24 : ∀ k, 0 ≤ k → k < 400 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_23 (fun _ h1 h2 => treeBlockF_at nb_1183_24 h1 h2)
theorem nj_1183_25 : ∀ k, 0 ≤ k → k < 416 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_24 (fun _ h1 h2 => treeBlockF_at nb_1183_25 h1 h2)
theorem nj_1183_26 : ∀ k, 0 ≤ k → k < 432 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_25 (fun _ h1 h2 => treeBlockF_at nb_1183_26 h1 h2)
theorem nj_1183_27 : ∀ k, 0 ≤ k → k < 448 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_26 (fun _ h1 h2 => treeBlockF_at nb_1183_27 h1 h2)
theorem nj_1183_28 : ∀ k, 0 ≤ k → k < 464 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_27 (fun _ h1 h2 => treeBlockF_at nb_1183_28 h1 h2)
theorem nj_1183_29 : ∀ k, 0 ≤ k → k < 480 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_28 (fun _ h1 h2 => treeBlockF_at nb_1183_29 h1 h2)
theorem nj_1183_30 : ∀ k, 0 ≤ k → k < 496 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_29 (fun _ h1 h2 => treeBlockF_at nb_1183_30 h1 h2)
theorem nj_1183_31 : ∀ k, 0 ≤ k → k < 512 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_30 (fun _ h1 h2 => treeBlockF_at nb_1183_31 h1 h2)
theorem nj_1183_32 : ∀ k, 0 ≤ k → k < 528 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_31 (fun _ h1 h2 => treeBlockF_at nb_1183_32 h1 h2)
theorem nj_1183_33 : ∀ k, 0 ≤ k → k < 544 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_32 (fun _ h1 h2 => treeBlockF_at nb_1183_33 h1 h2)
theorem nj_1183_34 : ∀ k, 0 ≤ k → k < 560 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_33 (fun _ h1 h2 => treeBlockF_at nb_1183_34 h1 h2)
theorem nj_1183_35 : ∀ k, 0 ≤ k → k < 576 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_34 (fun _ h1 h2 => treeBlockF_at nb_1183_35 h1 h2)
theorem nj_1183_36 : ∀ k, 0 ≤ k → k < 592 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_35 (fun _ h1 h2 => treeBlockF_at nb_1183_36 h1 h2)
theorem nj_1183_37 : ∀ k, 0 ≤ k → k < 608 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_36 (fun _ h1 h2 => treeBlockF_at nb_1183_37 h1 h2)
theorem nj_1183_38 : ∀ k, 0 ≤ k → k < 614 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := block_join nj_1183_37 (fun _ h1 h2 => treeBlockF_at nb_1183_38 h1 h2)
theorem nc_1183 : ∀ k, 0 ≤ k → k < 614 → (dagCheckNodeF m_1183 g_1183 bds_1183 614 (dagTraceF m_1183 s_1183 9 f_1183) l_1183) k = true := nj_1183_38
theorem lb_1183 : LowerBin m_1183 s_1183 g_1183 10 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1183 sub_1183 gl_1183 rc_1183 nc_1183
def m_1196 : Nat := packedNum_181
def s_1196 : List Nat := [packedNum_7, packedNum_8, packedNum_9, packedNum_10, packedNum_11, packedNum_12, packedNum_13]
def g_1196 : Nat := packedNum_14
def bds_1196 : List (Nat × List Nat × Nat × Nat) := [(m_1183, s_1183, 10, g_1183)]
theorem kn_1196 : KnownBin bds_1196 := by
  intro b hb; simp only [bds_1196, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1183
theorem sub_1196 : ∀ b ∈ bds_1196, m_1196 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1196, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1196 : ∀ b ∈ bds_1196, canon b.1 g_1196 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1196, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1196 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1196 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1196 : dagCheckRootsF m_1196 g_1196 bds_1196 (dagRefF 0 (dagTraceF m_1196 s_1196 10 f_1196) l_1196 0) s_1196 10 = true := by decide +kernel
theorem nc_1196 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1196 g_1196 bds_1196 0 (dagTraceF m_1196 s_1196 10 f_1196) l_1196) k = true := by omega
theorem lb_1196 : LowerBin m_1196 s_1196 g_1196 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1196 sub_1196 gl_1196 rc_1196 nc_1196

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_1196

def wg : List Gate := [⟨.or, [4, 3]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [14, 0]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [15, 16]⟩, ⟨.not, [17]⟩]
def witness : Circuit := ⟨wg, 18⟩
theorem witness_fan : FanInTwo witness := by simp [FanInTwo, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = targetTable.testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.V_meta_97387__k12

theorem PEqualNP.Outside.V_meta_97387__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (15644630658272286188338490765694807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (15644630658272286188338490765694807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_97387__k12.witness, PEqualNP.Outside.V_meta_97387__k12.witness_fan, by decide +kernel, PEqualNP.Outside.V_meta_97387__k12.witness_eval⟩
  · exact PEqualNP.Outside.V_meta_97387__k12.size_from_lowerBin_not PEqualNP.Outside.V_meta_97387__k12.targetTable 11 PEqualNP.Outside.V_meta_97387__k12.root_lb (by decide +kernel) (by decide +kernel)
