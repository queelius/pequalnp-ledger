import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96426__k12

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
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x57577777, 0x3575777, 0x57575777, 0x3571377])
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000, 0xf000, 0xf000, 0xf000])
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000, 0x5000, 0x5000, 0x5000])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000, 0x3000, 0x3000, 0x3000])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000, 0x0, 0xf000])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000, 0xf000])
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7000, 0x5000, 0x5000, 0x1000])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc209800f, 0xf0836105, 0x9c211841, 0x2f085610, 0xdc21984, 0x43f08761, 0x149c2918, 0x852f0a56, 0x614dc299, 0x9853f0a7, 0x7618dc31, 0x92063f0c, 0x7840d04, 0xa9e15342, 0x404864d0, 0x1292202c, 0xc504894a, 0xf141a282, 0x4c5a80a0, 0x9317202d, 0x147468b, 0x109200c4, 0x48148851, 0x924d240c, 0x64c40927, 0x99390262, 0x1458249c, 0x2516492c, 0xe265c40b, 0xba997502])
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21038001, 0x23623413, 0x4013e13a, 0xa4462422, 0x5a05244, 0x5c15a15a, 0x646225e2, 0x7606e46, 0x7e476476, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x860])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0xc1b0817, 0x1423101f, 0x1c2b1827, 0x2433202f, 0x2c3b2837, 0x3523303f, 0x3d2b3927, 0x4533412f, 0x4d3b4937, 0x5633513f, 0x5e3b5a37, 0x6524623f, 0x68346410, 0x71346c3c, 0x7934753c, 0x7c247820, 0x8524802c, 0x8c248928, 0x9434902c, 0x9d40983c, 0xa640a14c, 0xae34aa4c, 0xb014ad20, 0xb824b418, 0xc014bc28, 0xc934c418, 0xd040cd3c, 0xda40d44c, 0xe024de4c, 0xe924e428, 0xf040ed28, 0xf940f44c, 0xfd4c])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x1070])
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5070, 0x1070])
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0, 0x0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050, 0x0, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030, 0x0, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0, 0x0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5070, 0x0, 0x1070])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0, 0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x5050, 0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030, 0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0, 0xf0, 0xf0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0x0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7070, 0x5070, 0x5070, 0x1070])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x41b8001f, 0x8e020fc0, 0x8084f010, 0x24fc049b, 0x4f0128e0, 0xc05a1809, 0x169602d1, 0x1f00b4f0, 0xc0415808, 0x135a026a, 0x1580a290, 0xe028b405, 0xc2f0145, 0x26c064d0, 0xb01b5203, 0x6d680da, 0xc56036bc, 0x380e2d01, 0x42b8081, 0x1a88215e, 0x8a08d741, 0x2b49056, 0xc558189f, 0x5a066ac0, 0x81a29033, 0x68b40d15, 0x1a0345e0, 0xc0e0d81c, 0x3b52072b, 0xd681dab0, 0x6076bc0e, 0x1e2d03c5, 0xbc10170, 0x88414e08, 0x10d7421a, 0xb490968a, 0xd4281a04, 0xa06c140, 0x89a0503a, 0x6c144d42, 0x513a0a2, 0x48d8291a, 0x4e0a69a1, 0x829ae853, 0xa8aa14d7, 0x29054560, 0xa161702c, 0x585e0b0b, 0x5702ca90, 0xe0b2ba16, 0x2d2e0595, 0x69216978, 0xa85b4e0b, 0x184d4301, 0x3560c69c, 0x78322e86, 0xd08a191, 0xda806945, 0x68244d03, 0x985c124, 0x69704cae, 0x4a1748c2, 0x649a0ba, 0xb268328d])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2e1215c1, 0x84ed4091, 0x52342a06, 0x570ac2e1, 0x62b4b856, 0xb9a51734, 0x468620d0, 0xe1983431, 0x78970f02, 0x34a3e68c, 0xa100121f, 0x40248800, 0x51a20934, 0x9484d190, 0x22124426, 0xc099151a, 0x26460548, 0x51895231, 0x668c8cd1, 0xa6a334a4, 0x898d7119, 0x715c4d6b, 0x141392e2, 0xc510b8a2, 0x492e2895, 0x84aa571, 0x12b04e56, 0xac53958a, 0xa5c5c468, 0x3180a62e, 0x87028c21, 0x4c84c])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_48, packedNum_49])
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x900b0001, 0x290b2c1a, 0x629151c4, 0xc8a91d2c, 0xe0ab4271, 0x8b103034, 0x4e853a04, 0x34f013c0, 0x80508d3c, 0x48152014, 0xd4e05289, 0x85541538, 0x60558055, 0x57015a15, 0x157015c0, 0xe357815c, 0x64059015, 0x16605905, 0xd663598, 0xc817205b, 0x5d817225, 0x15e0d761, 0x2060057e, 0x84160858, 0x18606181, 0x1861618, 0x38188362, 0x64818e26, 0x2668d924, 0x446901a0, 0xb286b0da, 0x1ce37099, 0x81d41750, 0x691d6275, 0x7a01e237, 0x37a0de80, 0x407d01ee, 0xfa47d0df, 0x20a08091, 0x820a0828, 0x40e0a382, 0x86061618, 0x87061a1, 0xe087821e, 0x1e087821, 0x21e08782, 0x821e0878, 0x7821e087, 0x87821e08, 0x87821e0, 0xe087821e, 0x1e087821, 0x21e08782, 0x821e0878, 0x7821e087, 0x87821e08, 0x87821e0, 0xe087821e, 0x1e087821, 0x62008786, 0x82220880, 0x88222088, 0x88822208, 0x8882220])
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20888222, 0x22088822, 0x62208882, 0x6240888, 0x98226089, 0x89822608, 0x8982260])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_51, packedNum_52])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x41b8001f, 0x8e040fc0, 0x8204f030, 0xc4fc149b, 0x4f0728e0, 0xc25a1841, 0xb69614d1, 0x1f0634f0, 0xc1a13834, 0x7b560e0a, 0x14841ad0, 0xa128ac23, 0x522f09c5, 0x8c1a0d8, 0xa0a85e0d, 0x2e4d8589, 0xb56186a4, 0x7869ad0c, 0x1c8ac36d, 0x81b0ec5a, 0xbc3c1383, 0xf95c1e0, 0x2d4480af, 0x59126aa4, 0x889ae8d3, 0xe08c2a0f, 0xa08f0561, 0x246d1461, 0xa34d2469, 0x538949f0, 0x6262ac4a, 0xa1ad13b5, 0x8ac53148, 0xf15c5a2a, 0x5a0d0b22, 0x9362e06c, 0x7894a312, 0x306a45e5, 0x9ad18b56, 0xac66d78c, 0x1ac5a348, 0xe178d82e, 0x4e2626c6, 0x4e0af1c1, 0xa6aa72d4, 0xae993592, 0xc5e4f8e9, 0xc1563828, 0xd14c1a09, 0xd3c69276, 0xf41a1634, 0x6c7c0d4, 0xea003a3f, 0x824d0601, 0x9364226a, 0xf5109d21, 0x45468604, 0xda6a3236, 0xba90d391, 0xa535e496, 0x91592e2a, 0x5d478b49, 0x43c1aa4c, 0xd0a4380f])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2e090554, 0xc9e17538, 0x3935500b, 0x548d09e9, 0xc2a2aaa2, 0x4caea915, 0x4b8a8579, 0xab25e55, 0x98d092da, 0x34e57692, 0x7929aeac, 0x488bab0d, 0x41aabc5e, 0x8a340f56, 0x8e84d100, 0x44f5689a, 0x4d2828a6, 0x91da69a9, 0x76aab6d3, 0x292e3565, 0xaaf1551e, 0xf45e5d8b, 0x1357c22a, 0xd6028a28, 0x71a29614, 0x6a2b0d19, 0xcac35649, 0xbcd6975a, 0xc5e498ba, 0xd185a82d, 0x62268c20, 0x2e31a34, 0xb8ca5719, 0x32244664, 0x9299d23, 0x3461068d, 0x1a91a349, 0xb268c817, 0xa2339346, 0x8c20d1a0, 0x615c640b, 0xd41b52e3, 0x46f068dc, 0xc11a3713, 0x2b8e2171, 0x339a5c72, 0xead29d1a, 0x3472488, 0xd1b89a3b, 0x722b8ee8, 0x1a3c034, 0x68ea111d, 0x3c85c6e2, 0x4971c8ae, 0x4a7b68cf, 0x1f4123e3, 0xf248fc0a, 0x1a3e24c7, 0x9004d184, 0x13468146, 0x920da54, 0x480050fa, 0xd264212, 0x268fc0d2])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x342a346e, 0xe0aa181, 0x92a8824d, 0x1a29a2c4, 0x8c69516d, 0xc1246b4d, 0x49020a1f, 0x42928842, 0xa9723126, 0x347c0691, 0x2311a419, 0xa4691a8d, 0x1a4735c8, 0x9044d1ec, 0x7b5c8b46, 0x571902e4, 0x914b920, 0x4c2e4905, 0xb928572, 0xe3915c92, 0x20142552, 0x15c930b9, 0x3a5c214b, 0x99285301, 0x4284d14e, 0xa1281724, 0x4b15c952, 0xc4d1841a, 0x5c9b468d, 0x1c8ae320, 0xe6a93897, 0xa647b448, 0x93c13274, 0xf8149f02, 0x13280264, 0x140])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_54, packedNum_55, packedNum_56])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003000, 0x30003000])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10001000, 0x10001000])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000, 0x3000])
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10003000, 0x1000])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f000, 0xf000f000])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005000, 0x50005000])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50007000, 0x5000])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003000, 0x30003000, 0x30003000, 0x30003000])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10001000, 0x10001000, 0x10001000, 0x10001000])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003000, 0x0, 0x30003000])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10003000, 0x1000, 0x10001000, 0x1000])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f000, 0xf000f000, 0xf000f000, 0xf000f000])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005000, 0x50005000, 0x50005000, 0x50005000])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f000, 0x0, 0xf000f000])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50007000, 0x5000, 0x50005000, 0x1000])
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4098001f, 0x860206c0, 0x8084b010, 0x24fc0499, 0x47012860, 0xc04a5809, 0x16860253, 0xe80b4b0, 0xc0414808, 0x105a020a, 0x548082f0, 0xe024a404, 0xc260125, 0xa406134, 0xd0185603, 0x61780c2, 0xa52032b4, 0x740d2f01, 0x404c080, 0x260202e, 0x4c081341, 0x8282e050, 0xc54818a6, 0x5a062ac0, 0x818af031, 0x64bc0c94, 0x1c034520, 0x40e0e81c, 0x395e072a, 0xd581da90, 0xe076b40e, 0x1e2d03b5, 0x3010058, 0xd0401908, 0x104b4200, 0x13c0825c, 0x14209e84, 0x8298105, 0xa70414d, 0xbc105742, 0x4255082, 0x2140212b, 0x52090a21, 0x4242f048, 0x929c1252, 0x2904a500, 0x212d4025, 0x4b52096a, 0x6425af0, 0xe0a25c14, 0x28ab0514, 0x4bc14974, 0x4858490a, 0x180e02da, 0x1350c074, 0x34309c86, 0xd26a18d, 0xc0e06939, 0x981e0f03, 0x80500f0, 0xd404128, 0x4e162842, 0x60260b1, 0xa098340f])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa61293c1, 0x84e06094, 0x394c2727, 0x940a0281, 0x2286a050, 0xb8a71714, 0x70640e0, 0xe1a23834, 0x6e130dc1, 0x1443a278, 0x88e8a61d, 0x3d05c7a0, 0x51c9ea31, 0x987c510f, 0x2295c3e2, 0xc14115a8, 0x50462b88, 0x919a8232, 0x94a08e53, 0xae24b504, 0x9454125, 0x5b504a4a, 0x94130a82, 0xe4d04498, 0x3518a682, 0x6a09a8e5, 0x62735c4e, 0xa84f14c2, 0x25055070, 0xf1840c2b, 0x7f460c24, 0x4a230])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_73, packedNum_74])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x900b0001, 0x290b2c1a, 0x629151c4, 0x8b81d2c, 0xc0e2c2ed, 0xb1d1a93e, 0x4e8d3a04, 0x5181403, 0x80518546, 0x48252014, 0x14c15301, 0x54e3538, 0x60556155, 0x57015a15, 0x57815c1, 0xe057815e, 0x640578d5, 0x16a3590d, 0x17005c0, 0xc057005c, 0x5d817225, 0x15e05761, 0xc35f017a, 0x84160857, 0x18c0618d, 0x818c3630, 0x49192064, 0x688d9a46, 0x6a0da80, 0xe06b81ae, 0xb246b89a, 0x1be06e89, 0x5c636f9, 0x521ce373, 0x7c09e467, 0x37d11f40, 0x438085fc, 0xc382860, 0x21418486, 0x82160858, 0x58616085, 0x86021808, 0x860e180, 0xe087821e, 0x1e087821, 0x21e08782, 0x821e0878, 0x7821e087, 0x87821e08, 0x87821e0, 0xe087821e, 0x1e087821, 0x21e08782, 0x821e0878, 0x7821e087, 0x87861e08, 0x8806200, 0x20888222, 0x22088822, 0x22208882, 0x82220888, 0x88222088, 0x88822208, 0x8882220])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21888222, 0x24189022, 0x22608982, 0x82260898, 0x98226089, 0x89822608, 0x8982260])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_76, packedNum_77])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4098001f, 0x860406c0, 0x8204b030, 0xc4fc1499, 0x47072860, 0xc24a5841, 0xb6861453, 0xe8634b0, 0xc1c14834, 0x805a0f0a, 0x4a8442f0, 0x2122a41a, 0x512f09a5, 0x981a074, 0x90b04d15, 0x301585c2, 0x5e190b4, 0x6834910d, 0x1c4a4365, 0x80e8ea5e, 0x4c1c0887, 0xb82a1f0, 0x21308017, 0x222209a4, 0x478ad091, 0x443c07, 0x15118261, 0x4480b864, 0xf1521b25, 0x54894a68, 0xa272ac4c, 0xa4af1415, 0x4a44a934, 0x915a5e2a, 0x5a0e0b22, 0x9412e074, 0x78bca912, 0x2569a605, 0x9ab18b52, 0xbc66d68c, 0x9ac5a346, 0xc0583808, 0x19370306, 0x4e40d1c0, 0xc0522608, 0x971d12d1, 0xa784f0ec, 0x31423d27, 0x530f8a29, 0xe4029a7e, 0x8aea094, 0x48486579, 0xa97a4e2a, 0x8a959112, 0x25d3a4b4, 0x45182821, 0x480a48e1, 0x42f0c859, 0x84885052, 0x25149452, 0x65752ca7, 0x504b2bc8, 0x13529262, 0xf6a29cd4])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaca83524, 0xaa2d78cd, 0x545e3b8b, 0x644008a, 0xe3a25aa4, 0xa0a12992, 0x2aaa8538, 0x92a9564a, 0x94954e92, 0xa5e564ba, 0x645008ab, 0x170823a0, 0xc992c049, 0x8a604f8a, 0xa5946552, 0x655908a8, 0x5a562b29, 0x4c5a0ab9, 0x28bab2d2, 0x1c29c5e4, 0x2b60e968, 0xe1352626, 0x4f5749ca, 0xd2c28262, 0x7a2d2f34, 0x26a504c5, 0xeb01395f, 0x6a534cc9, 0x4525e69a, 0xf1840e2f, 0x63098c40, 0x52832050, 0x28ccd419, 0x33942640, 0x2131a0a7, 0x3c64038d, 0x1ac26350, 0x1028c212, 0x1e3384c6, 0xc8081a0, 0x613c6103, 0x61b4a63, 0xc6f278dc, 0xc4283814, 0x6a0e4941, 0x13994473, 0xea539d0a, 0x82874070, 0xe1d81c3a, 0x78470ee0, 0x1a439b4c, 0x38e0d11c, 0x3c83c610, 0x64f1e826, 0x4c7c288f, 0x9f8113e9, 0x462fe0b, 0xa40a398, 0x8f6061e4, 0x194c8228, 0x4f1f00c4, 0x47029904, 0xf40c3d01, 0x2b9064f1])
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x842b5084, 0xe572182, 0xb50884a1, 0x3a18a144, 0x8a2b9145, 0x1a845a50, 0xa11ad723, 0x47a508e2, 0xd41922e, 0x508a0a12, 0xa4928489, 0x405d2608, 0xa1429419, 0xd2052620, 0xaa319129, 0x142591cc, 0xc8e0b916, 0x5da84895, 0x8b930d72, 0x74494290, 0x1814248a, 0x15c8f0b9, 0x425d2849, 0x984a11a1, 0x42639b5c, 0x78c20626, 0x3814c9a2, 0x81426c1c, 0x509c4a0c, 0x210aa39b, 0x36810e51, 0x9e4e8187, 0xe053278, 0xf8309f46, 0xc281184, 0x140])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_79, packedNum_80, packedNum_81])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x101030])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x505070])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x501070])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x30303030, 0x0, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10101010, 0x0, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x300030, 0x0, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x101030, 0x0, 0x101030])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f0, 0x0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x50505050, 0x0, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f0, 0x0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x505070, 0x0, 0x501070])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4764301f, 0x864f64b6, 0xd50a4c92, 0xf50])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x874a8601, 0x48912244, 0x24])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7190c01f, 0x4f392ca4, 0xa4c54a12, 0x23507541])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10101010, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300030, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10103030, 0x101030])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x101030])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x10101010, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x300030, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x10101030, 0x101030])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030, 0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10101010, 0x10101010, 0x10101010, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300030, 0x300030, 0x300030, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x0, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10103030, 0x101030, 0x10101030, 0x101030])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4764301f, 0x464f64b6, 0xd5ca4492, 0xf5c])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7190c01f, 0x4f392ca4, 0xa4454912, 0x235c7571])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50507070, 0x505070])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0f0f0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x50505070, 0x501070])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050, 0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0, 0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0x0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50507070, 0x505070, 0x50505070, 0x501070])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x205c003f, 0x10c081b0, 0x4c084f02, 0xc0857021, 0x85f0216, 0x9570253c, 0x530257c0, 0xe0316c0c, 0xb5a81a6, 0xc598305c, 0x5b8396c0, 0x20504410, 0x8516e141, 0x54631518, 0x46a15198, 0x6e151ac5, 0x155a854, 0x16188586, 0x61b8586c, 0x14c595e1, 0x845c5b17, 0xc5c63171, 0x6453171a, 0x45b19164, 0x6b1918c6, 0x61a11064, 0x1a120684, 0xa514684a, 0x53c69471, 0x146c5d1a, 0xc71471c5, 0x906c1c53, 0x15e2b168, 0x662ed68b, 0xa2f168bb, 0x30118bc6, 0x518c04a, 0x5a8c45d3, 0x70c94431, 0x8cc6c331, 0xd84a3611, 0xc5d36518, 0x5c38510d, 0xa391b0e4, 0x3c518ec6, 0x578f95e, 0x1a504614, 0x85104e41, 0x5136944d, 0x294446d8, 0x9444b5c1, 0x5a555894, 0xd5e0d574, 0x5ed75783, 0x25358945, 0x5a98c5d6, 0x71ec6c65, 0x2494480d, 0xa1449f15, 0xbed72])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe001d001, 0x10f00e10, 0x1221020f, 0x6a151141, 0xc2ca20c1, 0x4c042a36, 0xc14c04c0, 0x14d14d04, 0x5064f14e, 0xe25b3565, 0x26536055, 0x7016a668, 0x64760715, 0x27f07a57, 0x8448137f, 0xf28d2885, 0x39429138, 0x9a599196, 0x339f49f0, 0x5aa5a64a, 0xb63b42af, 0xb0bb0b92, 0x1bb0bb0b, 0xbc0bc0bb, 0xd0bd0bc1, 0xbe0bd1b, 0xbe0be0be, 0xf1be1be0, 0xc00c00b, 0xc01c00c0, 0x10c10c10, 0xc11c10c, 0xc20c20c2, 0x20c20c20, 0xc20c20c, 0xc21c20c2, 0x30c30c30, 0xc30c30c, 0xc30c30c3, 0x30c30c30, 0xc])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x205c003f, 0x10c101b0, 0x4c204f06, 0xc30570a1, 0x405f0e16, 0x1571253c, 0x531657c5, 0xe1b16c64, 0x1f5a8726, 0x2598805c, 0x5b088522, 0xa8996e24, 0xa044261, 0xb16e2a12, 0x4632f188, 0x6a33198c, 0xe371acd4, 0x3b5a8e46, 0xe188f060, 0x1b9006c3, 0xb9115e42, 0xd1c53445, 0x2c614916, 0x4694d18d, 0x194f1acd, 0x62c53870, 0x44599115, 0x114cbc51, 0x16d4c595, 0xad5c6355, 0x96844591, 0x78485c11, 0x94560129, 0x4d6451d8, 0x76653cb9, 0x565bd196, 0x95a9a45d, 0x514785d6, 0x35b1476a, 0x5b94f345, 0x21673a57, 0x45d585bd, 0x6c69589a, 0xa70151c0, 0x74579cc5, 0x6d69d038, 0xda9e3667, 0xa9ec5a76, 0x9f8467d1, 0x9468012, 0xd6a85176, 0x5c885121, 0xe8d1b22c, 0x8b5b5e15, 0x12a3846, 0x5ba49469, 0x12545d76, 0x2645c965, 0x746a9b1b, 0x854995ba, 0x6e9e519c, 0x287175f1, 0x9d5ba1d6, 0x257a815e])
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5ba816ca, 0xa69461a2, 0xaa04ea71, 0xab61a81b, 0x60acda6, 0x6ea218a8, 0x9aed86a0, 0xb0511db6, 0xe5bacd70, 0x5aa545da, 0xf29070b3, 0x2b97caa1, 0x9870955e, 0x144ac1f2, 0x70765f2c, 0x8b451255, 0x85176156, 0x6532dd62, 0x581e95c7, 0xa2d14485, 0x1d94cb75, 0x1d607c57, 0x835b916a, 0x5cbc0f6e, 0xabed76e3, 0xc0516fd6, 0x5177094d, 0x53b156ac, 0xaad16e82, 0x2e844c75, 0x94cc012, 0x54c71b2, 0x54c2162f, 0xcb71b209, 0xb81121d6, 0x412af846, 0x5371945c, 0x9a494e86, 0x2494cb05, 0x1d6c9e5b, 0xc6c92552, 0x5cc91b2c, 0x4ca1132b, 0xcc0e3314, 0x5133c54, 0x34b5cd])
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_143, packedNum_144])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff])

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

def m_856 : Nat := packedNum_15
def s_856 : List Nat := [packedNum_16, packedNum_17, packedNum_18, packedNum_19]
def g_856 : Nat := packedNum_20
def bds_856 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_856 : KnownBin bds_856 := by intro b hb; simp [bds_856] at hb
theorem sub_856 : ∀ b ∈ bds_856, m_856 &&& b.1 = b.1 := by intro b hb; simp [bds_856] at hb
theorem gl_856 : ∀ b ∈ bds_856, canon b.1 g_856 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_856] at hb
set_option maxRecDepth 10000 in
def f_856 : Nat → Nat × Nat := unpackForestF packedNum_21 5 10
set_option maxRecDepth 10000 in
def l_856 : Nat → Nat → Option Nat := unpackLinksF packedNum_22 packedNum_23 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_856 : dagCheckRootsF m_856 g_856 bds_856 (dagRefF 64 (dagTraceF m_856 s_856 5 f_856) l_856 0) s_856 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_856_0 : treeBlockF 0 16 (dagCheckNodeF m_856 g_856 bds_856 64 (dagTraceF m_856 s_856 5 f_856) l_856) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_856_1 : treeBlockF 16 32 (dagCheckNodeF m_856 g_856 bds_856 64 (dagTraceF m_856 s_856 5 f_856) l_856) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_856_2 : treeBlockF 32 48 (dagCheckNodeF m_856 g_856 bds_856 64 (dagTraceF m_856 s_856 5 f_856) l_856) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_856_3 : treeBlockF 48 64 (dagCheckNodeF m_856 g_856 bds_856 64 (dagTraceF m_856 s_856 5 f_856) l_856) = true := by decide +kernel
theorem nj_856_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_856 g_856 bds_856 64 (dagTraceF m_856 s_856 5 f_856) l_856) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_856_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_856_1 h1 h2)
theorem nj_856_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_856 g_856 bds_856 64 (dagTraceF m_856 s_856 5 f_856) l_856) k = true := block_join nj_856_1 (fun _ h1 h2 => treeBlockF_at nb_856_2 h1 h2)
theorem nj_856_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_856 g_856 bds_856 64 (dagTraceF m_856 s_856 5 f_856) l_856) k = true := block_join nj_856_2 (fun _ h1 h2 => treeBlockF_at nb_856_3 h1 h2)
theorem nc_856 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_856 g_856 bds_856 64 (dagTraceF m_856 s_856 5 f_856) l_856) k = true := nj_856_3
theorem lb_856 : LowerBin m_856 s_856 g_856 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_856 sub_856 gl_856 rc_856 nc_856
def m_771 : Nat := packedNum_24
def s_771 : List Nat := [packedNum_25, packedNum_26, packedNum_27]
def g_771 : Nat := packedNum_28
def bds_771 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_771 : KnownBin bds_771 := by intro b hb; simp [bds_771] at hb
theorem sub_771 : ∀ b ∈ bds_771, m_771 &&& b.1 = b.1 := by intro b hb; simp [bds_771] at hb
theorem gl_771 : ∀ b ∈ bds_771, canon b.1 g_771 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_771] at hb
set_option maxRecDepth 10000 in
def f_771 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_771 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_771 : dagCheckRootsF m_771 g_771 bds_771 (dagRefF 1 (dagTraceF m_771 s_771 3 f_771) l_771 0) s_771 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_771_0 : treeBlockF 0 1 (dagCheckNodeF m_771 g_771 bds_771 1 (dagTraceF m_771 s_771 3 f_771) l_771) = true := by decide +kernel
theorem nc_771 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_771 g_771 bds_771 1 (dagTraceF m_771 s_771 3 f_771) l_771) k = true := (fun _ h1 h2 => treeBlockF_at nb_771_0 h1 h2)
theorem lb_771 : LowerBin m_771 s_771 g_771 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_771 sub_771 gl_771 rc_771 nc_771
def m_986 : Nat := packedNum_29
def s_986 : List Nat := [packedNum_30, packedNum_31, packedNum_32, packedNum_33]
def g_986 : Nat := packedNum_34
def bds_986 : List (Nat × List Nat × Nat × Nat) := [(m_771, s_771, 4, g_771)]
theorem kn_986 : KnownBin bds_986 := by
  intro b hb; simp only [bds_986, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_771
theorem sub_986 : ∀ b ∈ bds_986, m_986 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_986, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_986 : ∀ b ∈ bds_986, canon b.1 g_986 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_986, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_986 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_986 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_986 : dagCheckRootsF m_986 g_986 bds_986 (dagRefF 0 (dagTraceF m_986 s_986 4 f_986) l_986 0) s_986 4 = true := by decide +kernel
theorem nc_986 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_986 g_986 bds_986 0 (dagTraceF m_986 s_986 4 f_986) l_986) k = true := by omega
theorem lb_986 : LowerBin m_986 s_986 g_986 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_986 sub_986 gl_986 rc_986 nc_986
def m_913 : Nat := packedNum_35
def s_913 : List Nat := [packedNum_36, packedNum_37, packedNum_38, packedNum_39]
def g_913 : Nat := packedNum_40
def bds_913 : List (Nat × List Nat × Nat × Nat) := [(m_771, s_771, 4, g_771)]
theorem kn_913 : KnownBin bds_913 := by
  intro b hb; simp only [bds_913, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_771
theorem sub_913 : ∀ b ∈ bds_913, m_913 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_913, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_913 : ∀ b ∈ bds_913, canon b.1 g_913 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_913, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_913 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_913 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_913 : dagCheckRootsF m_913 g_913 bds_913 (dagRefF 0 (dagTraceF m_913 s_913 4 f_913) l_913 0) s_913 4 = true := by decide +kernel
theorem nc_913 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_913 g_913 bds_913 0 (dagTraceF m_913 s_913 4 f_913) l_913) k = true := by omega
theorem lb_913 : LowerBin m_913 s_913 g_913 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_913 sub_913 gl_913 rc_913 nc_913
def m_1069 : Nat := packedNum_41
def s_1069 : List Nat := [packedNum_42, packedNum_43, packedNum_44, packedNum_45, packedNum_46]
def g_1069 : Nat := packedNum_47
def bds_1069 : List (Nat × List Nat × Nat × Nat) := [(m_856, s_856, 6, g_856), (m_986, s_986, 5, g_986), (m_913, s_913, 5, g_913), (m_771, s_771, 4, g_771)]
theorem kn_1069 : KnownBin bds_1069 := by
  intro b hb; simp only [bds_1069, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_856
  · exact lb_986
  · exact lb_913
  · exact lb_771
theorem sub_1069 : ∀ b ∈ bds_1069, m_1069 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1069, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1069 : ∀ b ∈ bds_1069, canon b.1 g_1069 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1069, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1069 : Nat → Nat × Nat := unpackForestF packedNum_50 8 11
set_option maxRecDepth 10000 in
def l_1069 : Nat → Nat → Option Nat := unpackLinksF packedNum_53 packedNum_57 14 5 11 8 6
set_option maxHeartbeats 0 in
theorem rc_1069 : dagCheckRootsF m_1069 g_1069 bds_1069 (dagRefF 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069 0) s_1069 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1069_0 : treeBlockF 0 16 (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1069_1 : treeBlockF 16 32 (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1069_2 : treeBlockF 32 48 (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1069_3 : treeBlockF 48 64 (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1069_4 : treeBlockF 64 80 (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1069_5 : treeBlockF 80 96 (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1069_6 : treeBlockF 96 112 (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1069_7 : treeBlockF 112 128 (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1069_8 : treeBlockF 128 144 (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1069_9 : treeBlockF 144 160 (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1069_10 : treeBlockF 160 161 (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) = true := by decide +kernel
theorem nj_1069_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1069_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1069_1 h1 h2)
theorem nj_1069_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) k = true := block_join nj_1069_1 (fun _ h1 h2 => treeBlockF_at nb_1069_2 h1 h2)
theorem nj_1069_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) k = true := block_join nj_1069_2 (fun _ h1 h2 => treeBlockF_at nb_1069_3 h1 h2)
theorem nj_1069_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) k = true := block_join nj_1069_3 (fun _ h1 h2 => treeBlockF_at nb_1069_4 h1 h2)
theorem nj_1069_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) k = true := block_join nj_1069_4 (fun _ h1 h2 => treeBlockF_at nb_1069_5 h1 h2)
theorem nj_1069_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) k = true := block_join nj_1069_5 (fun _ h1 h2 => treeBlockF_at nb_1069_6 h1 h2)
theorem nj_1069_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) k = true := block_join nj_1069_6 (fun _ h1 h2 => treeBlockF_at nb_1069_7 h1 h2)
theorem nj_1069_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) k = true := block_join nj_1069_7 (fun _ h1 h2 => treeBlockF_at nb_1069_8 h1 h2)
theorem nj_1069_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) k = true := block_join nj_1069_8 (fun _ h1 h2 => treeBlockF_at nb_1069_9 h1 h2)
theorem nj_1069_10 : ∀ k, 0 ≤ k → k < 161 → (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) k = true := block_join nj_1069_9 (fun _ h1 h2 => treeBlockF_at nb_1069_10 h1 h2)
theorem nc_1069 : ∀ k, 0 ≤ k → k < 161 → (dagCheckNodeF m_1069 g_1069 bds_1069 161 (dagTraceF m_1069 s_1069 7 f_1069) l_1069) k = true := nj_1069_10
theorem lb_1069 : LowerBin m_1069 s_1069 g_1069 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1069 sub_1069 gl_1069 rc_1069 nc_1069
def m_591 : Nat := packedNum_58
def s_591 : List Nat := [packedNum_59, packedNum_60, 0x30003000]
def g_591 : Nat := packedNum_61
def bds_591 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_591 : KnownBin bds_591 := by intro b hb; simp [bds_591] at hb
theorem sub_591 : ∀ b ∈ bds_591, m_591 &&& b.1 = b.1 := by intro b hb; simp [bds_591] at hb
theorem gl_591 : ∀ b ∈ bds_591, canon b.1 g_591 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_591] at hb
set_option maxRecDepth 10000 in
def f_591 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_591 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_591 : dagCheckRootsF m_591 g_591 bds_591 (dagRefF 1 (dagTraceF m_591 s_591 3 f_591) l_591 0) s_591 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_591_0 : treeBlockF 0 1 (dagCheckNodeF m_591 g_591 bds_591 1 (dagTraceF m_591 s_591 3 f_591) l_591) = true := by decide +kernel
theorem nc_591 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_591 g_591 bds_591 1 (dagTraceF m_591 s_591 3 f_591) l_591) k = true := (fun _ h1 h2 => treeBlockF_at nb_591_0 h1 h2)
theorem lb_591 : LowerBin m_591 s_591 g_591 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_591 sub_591 gl_591 rc_591 nc_591
def m_965 : Nat := packedNum_62
def s_965 : List Nat := [packedNum_63, packedNum_58, packedNum_19, 0xf000f000]
def g_965 : Nat := packedNum_64
def bds_965 : List (Nat × List Nat × Nat × Nat) := [(m_591, s_591, 4, g_591)]
theorem kn_965 : KnownBin bds_965 := by
  intro b hb; simp only [bds_965, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_591
theorem sub_965 : ∀ b ∈ bds_965, m_965 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_965, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_965 : ∀ b ∈ bds_965, canon b.1 g_965 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_965, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_965 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_965 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_965 : dagCheckRootsF m_965 g_965 bds_965 (dagRefF 0 (dagTraceF m_965 s_965 4 f_965) l_965 0) s_965 4 = true := by decide +kernel
theorem nc_965 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_965 g_965 bds_965 0 (dagTraceF m_965 s_965 4 f_965) l_965) k = true := by omega
theorem lb_965 : LowerBin m_965 s_965 g_965 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_965 sub_965 gl_965 rc_965 nc_965
def m_816 : Nat := packedNum_65
def s_816 : List Nat := [packedNum_66, packedNum_17, packedNum_67, packedNum_58]
def g_816 : Nat := packedNum_68
def bds_816 : List (Nat × List Nat × Nat × Nat) := [(m_591, s_591, 4, g_591)]
theorem kn_816 : KnownBin bds_816 := by
  intro b hb; simp only [bds_816, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_591
theorem sub_816 : ∀ b ∈ bds_816, m_816 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_816, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_816 : ∀ b ∈ bds_816, canon b.1 g_816 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_816, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_816 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_816 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_816 : dagCheckRootsF m_816 g_816 bds_816 (dagRefF 0 (dagTraceF m_816 s_816 4 f_816) l_816 0) s_816 4 = true := by decide +kernel
theorem nc_816 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_816 g_816 bds_816 0 (dagTraceF m_816 s_816 4 f_816) l_816) k = true := by omega
theorem lb_816 : LowerBin m_816 s_816 g_816 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_816 sub_816 gl_816 rc_816 nc_816
def m_1055 : Nat := packedNum_69
def s_1055 : List Nat := [packedNum_70, packedNum_65, packedNum_15, packedNum_71, packedNum_62]
def g_1055 : Nat := packedNum_72
def bds_1055 : List (Nat × List Nat × Nat × Nat) := [(m_856, s_856, 6, g_856), (m_965, s_965, 5, g_965), (m_816, s_816, 5, g_816), (m_591, s_591, 4, g_591)]
theorem kn_1055 : KnownBin bds_1055 := by
  intro b hb; simp only [bds_1055, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_856
  · exact lb_965
  · exact lb_816
  · exact lb_591
theorem sub_1055 : ∀ b ∈ bds_1055, m_1055 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1055, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1055 : ∀ b ∈ bds_1055, canon b.1 g_1055 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1055, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1055 : Nat → Nat × Nat := unpackForestF packedNum_75 8 11
set_option maxRecDepth 10000 in
def l_1055 : Nat → Nat → Option Nat := unpackLinksF packedNum_78 packedNum_82 14 5 11 8 6
set_option maxHeartbeats 0 in
theorem rc_1055 : dagCheckRootsF m_1055 g_1055 bds_1055 (dagRefF 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055 0) s_1055 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1055_0 : treeBlockF 0 16 (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1055_1 : treeBlockF 16 32 (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1055_2 : treeBlockF 32 48 (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1055_3 : treeBlockF 48 64 (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1055_4 : treeBlockF 64 80 (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1055_5 : treeBlockF 80 96 (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1055_6 : treeBlockF 96 112 (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1055_7 : treeBlockF 112 128 (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1055_8 : treeBlockF 128 144 (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1055_9 : treeBlockF 144 160 (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1055_10 : treeBlockF 160 161 (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) = true := by decide +kernel
theorem nj_1055_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1055_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1055_1 h1 h2)
theorem nj_1055_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) k = true := block_join nj_1055_1 (fun _ h1 h2 => treeBlockF_at nb_1055_2 h1 h2)
theorem nj_1055_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) k = true := block_join nj_1055_2 (fun _ h1 h2 => treeBlockF_at nb_1055_3 h1 h2)
theorem nj_1055_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) k = true := block_join nj_1055_3 (fun _ h1 h2 => treeBlockF_at nb_1055_4 h1 h2)
theorem nj_1055_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) k = true := block_join nj_1055_4 (fun _ h1 h2 => treeBlockF_at nb_1055_5 h1 h2)
theorem nj_1055_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) k = true := block_join nj_1055_5 (fun _ h1 h2 => treeBlockF_at nb_1055_6 h1 h2)
theorem nj_1055_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) k = true := block_join nj_1055_6 (fun _ h1 h2 => treeBlockF_at nb_1055_7 h1 h2)
theorem nj_1055_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) k = true := block_join nj_1055_7 (fun _ h1 h2 => treeBlockF_at nb_1055_8 h1 h2)
theorem nj_1055_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) k = true := block_join nj_1055_8 (fun _ h1 h2 => treeBlockF_at nb_1055_9 h1 h2)
theorem nj_1055_10 : ∀ k, 0 ≤ k → k < 161 → (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) k = true := block_join nj_1055_9 (fun _ h1 h2 => treeBlockF_at nb_1055_10 h1 h2)
theorem nc_1055 : ∀ k, 0 ≤ k → k < 161 → (dagCheckNodeF m_1055 g_1055 bds_1055 161 (dagTraceF m_1055 s_1055 7 f_1055) l_1055) k = true := nj_1055_10
theorem lb_1055 : LowerBin m_1055 s_1055 g_1055 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1055 sub_1055 gl_1055 rc_1055 nc_1055
def m_697 : Nat := packedNum_83
def s_697 : List Nat := [packedNum_84, packedNum_85, packedNum_86]
def g_697 : Nat := packedNum_87
def bds_697 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_697 : KnownBin bds_697 := by intro b hb; simp [bds_697] at hb
theorem sub_697 : ∀ b ∈ bds_697, m_697 &&& b.1 = b.1 := by intro b hb; simp [bds_697] at hb
theorem gl_697 : ∀ b ∈ bds_697, canon b.1 g_697 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_697] at hb
set_option maxRecDepth 10000 in
def f_697 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_697 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_697 : dagCheckRootsF m_697 g_697 bds_697 (dagRefF 1 (dagTraceF m_697 s_697 3 f_697) l_697 0) s_697 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_697_0 : treeBlockF 0 1 (dagCheckNodeF m_697 g_697 bds_697 1 (dagTraceF m_697 s_697 3 f_697) l_697) = true := by decide +kernel
theorem nc_697 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_697 g_697 bds_697 1 (dagTraceF m_697 s_697 3 f_697) l_697) k = true := (fun _ h1 h2 => treeBlockF_at nb_697_0 h1 h2)
theorem lb_697 : LowerBin m_697 s_697 g_697 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_697 sub_697 gl_697 rc_697 nc_697
def m_1018 : Nat := packedNum_88
def s_1018 : List Nat := [packedNum_89, packedNum_83, packedNum_90, packedNum_39]
def g_1018 : Nat := packedNum_91
def bds_1018 : List (Nat × List Nat × Nat × Nat) := [(m_697, s_697, 4, g_697)]
theorem kn_1018 : KnownBin bds_1018 := by
  intro b hb; simp only [bds_1018, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_697
theorem sub_1018 : ∀ b ∈ bds_1018, m_1018 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1018, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1018 : ∀ b ∈ bds_1018, canon b.1 g_1018 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1018, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1018 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1018 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1018 : dagCheckRootsF m_1018 g_1018 bds_1018 (dagRefF 0 (dagTraceF m_1018 s_1018 4 f_1018) l_1018 0) s_1018 4 = true := by decide +kernel
theorem nc_1018 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1018 g_1018 bds_1018 0 (dagTraceF m_1018 s_1018 4 f_1018) l_1018) k = true := by omega
theorem lb_1018 : LowerBin m_1018 s_1018 g_1018 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1018 sub_1018 gl_1018 rc_1018 nc_1018
def m_1014 : Nat := packedNum_92
def s_1014 : List Nat := [packedNum_93, packedNum_94, packedNum_95, packedNum_24]
def g_1014 : Nat := packedNum_96
def bds_1014 : List (Nat × List Nat × Nat × Nat) := [(m_771, s_771, 4, g_771)]
theorem kn_1014 : KnownBin bds_1014 := by
  intro b hb; simp only [bds_1014, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_771
theorem sub_1014 : ∀ b ∈ bds_1014, m_1014 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1014, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1014 : ∀ b ∈ bds_1014, canon b.1 g_1014 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1014, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1014 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1014 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1014 : dagCheckRootsF m_1014 g_1014 bds_1014 (dagRefF 0 (dagTraceF m_1014 s_1014 4 f_1014) l_1014 0) s_1014 4 = true := by decide +kernel
theorem nc_1014 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1014 g_1014 bds_1014 0 (dagTraceF m_1014 s_1014 4 f_1014) l_1014) k = true := by omega
theorem lb_1014 : LowerBin m_1014 s_1014 g_1014 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1014 sub_1014 gl_1014 rc_1014 nc_1014
def m_871 : Nat := packedNum_97
def s_871 : List Nat := [packedNum_98, packedNum_99, packedNum_37, packedNum_83]
def g_871 : Nat := packedNum_100
def bds_871 : List (Nat × List Nat × Nat × Nat) := [(m_697, s_697, 4, g_697)]
theorem kn_871 : KnownBin bds_871 := by
  intro b hb; simp only [bds_871, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_697
theorem sub_871 : ∀ b ∈ bds_871, m_871 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_871, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_871 : ∀ b ∈ bds_871, canon b.1 g_871 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_871, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_871 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_871 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_871 : dagCheckRootsF m_871 g_871 bds_871 (dagRefF 0 (dagTraceF m_871 s_871 3 f_871) l_871 0) s_871 3 = true := by decide +kernel
theorem nc_871 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_871 g_871 bds_871 0 (dagTraceF m_871 s_871 3 f_871) l_871) k = true := by omega
theorem lb_871 : LowerBin m_871 s_871 g_871 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_871 sub_871 gl_871 rc_871 nc_871
def m_1082 : Nat := packedNum_101
def s_1082 : List Nat := [packedNum_102, packedNum_97, packedNum_103, packedNum_35, packedNum_88]
def g_1082 : Nat := packedNum_104
def bds_1082 : List (Nat × List Nat × Nat × Nat) := [(m_1018, s_1018, 5, g_1018), (m_1014, s_1014, 5, g_1014), (m_913, s_913, 5, g_913), (m_871, s_871, 4, g_871), (m_697, s_697, 4, g_697)]
theorem kn_1082 : KnownBin bds_1082 := by
  intro b hb; simp only [bds_1082, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_1018
  · exact lb_1014
  · exact lb_913
  · exact lb_871
  · exact lb_697
theorem sub_1082 : ∀ b ∈ bds_1082, m_1082 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1082, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1082 : ∀ b ∈ bds_1082, canon b.1 g_1082 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1082, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1082 : Nat → Nat × Nat := unpackForestF packedNum_105 2 10
set_option maxRecDepth 10000 in
def l_1082 : Nat → Nat → Option Nat := unpackLinksF packedNum_106 packedNum_107 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_1082 : dagCheckRootsF m_1082 g_1082 bds_1082 (dagRefF 9 (dagTraceF m_1082 s_1082 6 f_1082) l_1082 0) s_1082 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1082_0 : treeBlockF 0 9 (dagCheckNodeF m_1082 g_1082 bds_1082 9 (dagTraceF m_1082 s_1082 6 f_1082) l_1082) = true := by decide +kernel
theorem nc_1082 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_1082 g_1082 bds_1082 9 (dagTraceF m_1082 s_1082 6 f_1082) l_1082) k = true := (fun _ h1 h2 => treeBlockF_at nb_1082_0 h1 h2)
theorem lb_1082 : LowerBin m_1082 s_1082 g_1082 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1082 sub_1082 gl_1082 rc_1082 nc_1082
def m_945 : Nat := packedNum_108
def s_945 : List Nat := [packedNum_109, packedNum_110, packedNum_111, 0x30303030]
def g_945 : Nat := packedNum_112
def bds_945 : List (Nat × List Nat × Nat × Nat) := [(m_697, s_697, 4, g_697)]
theorem kn_945 : KnownBin bds_945 := by
  intro b hb; simp only [bds_945, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_697
theorem sub_945 : ∀ b ∈ bds_945, m_945 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_945, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_945 : ∀ b ∈ bds_945, canon b.1 g_945 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_945, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_945 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_945 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_945 : dagCheckRootsF m_945 g_945 bds_945 (dagRefF 0 (dagTraceF m_945 s_945 4 f_945) l_945 0) s_945 4 = true := by decide +kernel
theorem nc_945 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_945 g_945 bds_945 0 (dagTraceF m_945 s_945 4 f_945) l_945) k = true := by omega
theorem lb_945 : LowerBin m_945 s_945 g_945 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_945 sub_945 gl_945 rc_945 nc_945
def m_691 : Nat := packedNum_94
def s_691 : List Nat := [packedNum_113, packedNum_114, packedNum_26]
def g_691 : Nat := packedNum_115
def bds_691 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_691 : KnownBin bds_691 := by intro b hb; simp [bds_691] at hb
theorem sub_691 : ∀ b ∈ bds_691, m_691 &&& b.1 = b.1 := by intro b hb; simp [bds_691] at hb
theorem gl_691 : ∀ b ∈ bds_691, canon b.1 g_691 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_691] at hb
set_option maxRecDepth 10000 in
def f_691 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_691 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_691 : dagCheckRootsF m_691 g_691 bds_691 (dagRefF 1 (dagTraceF m_691 s_691 3 f_691) l_691 0) s_691 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_691_0 : treeBlockF 0 1 (dagCheckNodeF m_691 g_691 bds_691 1 (dagTraceF m_691 s_691 3 f_691) l_691) = true := by decide +kernel
theorem nc_691 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_691 g_691 bds_691 1 (dagTraceF m_691 s_691 3 f_691) l_691) k = true := (fun _ h1 h2 => treeBlockF_at nb_691_0 h1 h2)
theorem lb_691 : LowerBin m_691 s_691 g_691 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_691 sub_691 gl_691 rc_691 nc_691
def m_942 : Nat := packedNum_116
def s_942 : List Nat := [packedNum_117, packedNum_118, packedNum_31, packedNum_119]
def g_942 : Nat := packedNum_120
def bds_942 : List (Nat × List Nat × Nat × Nat) := [(m_691, s_691, 4, g_691)]
theorem kn_942 : KnownBin bds_942 := by
  intro b hb; simp only [bds_942, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_691
theorem sub_942 : ∀ b ∈ bds_942, m_942 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_942, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_942 : ∀ b ∈ bds_942, canon b.1 g_942 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_942, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_942 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_942 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_942 : dagCheckRootsF m_942 g_942 bds_942 (dagRefF 0 (dagTraceF m_942 s_942 4 f_942) l_942 0) s_942 4 = true := by decide +kernel
theorem nc_942 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_942 g_942 bds_942 0 (dagTraceF m_942 s_942 4 f_942) l_942) k = true := by omega
theorem lb_942 : LowerBin m_942 s_942 g_942 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_942 sub_942 gl_942 rc_942 nc_942
def m_1046 : Nat := packedNum_121
def s_1046 : List Nat := [packedNum_122, packedNum_123, packedNum_43, packedNum_124, packedNum_108]
def g_1046 : Nat := packedNum_125
def bds_1046 : List (Nat × List Nat × Nat × Nat) := [(m_945, s_945, 5, g_945), (m_816, s_816, 5, g_816), (m_942, s_942, 5, g_942), (m_871, s_871, 4, g_871), (m_697, s_697, 4, g_697)]
theorem kn_1046 : KnownBin bds_1046 := by
  intro b hb; simp only [bds_1046, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_945
  · exact lb_816
  · exact lb_942
  · exact lb_871
  · exact lb_697
theorem sub_1046 : ∀ b ∈ bds_1046, m_1046 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1046, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1046 : ∀ b ∈ bds_1046, canon b.1 g_1046 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1046, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1046 : Nat → Nat × Nat := unpackForestF packedNum_126 2 10
set_option maxRecDepth 10000 in
def l_1046 : Nat → Nat → Option Nat := unpackLinksF packedNum_106 packedNum_127 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_1046 : dagCheckRootsF m_1046 g_1046 bds_1046 (dagRefF 9 (dagTraceF m_1046 s_1046 6 f_1046) l_1046 0) s_1046 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1046_0 : treeBlockF 0 9 (dagCheckNodeF m_1046 g_1046 bds_1046 9 (dagTraceF m_1046 s_1046 6 f_1046) l_1046) = true := by decide +kernel
theorem nc_1046 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_1046 g_1046 bds_1046 9 (dagTraceF m_1046 s_1046 6 f_1046) l_1046) k = true := (fun _ h1 h2 => treeBlockF_at nb_1046_0 h1 h2)
theorem lb_1046 : LowerBin m_1046 s_1046 g_1046 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1046 sub_1046 gl_1046 rc_1046 nc_1046
def m_1104 : Nat := packedNum_128
def s_1104 : List Nat := [packedNum_129, packedNum_108, packedNum_130, packedNum_46, 0xf0f0f0f0]
def g_1104 : Nat := packedNum_131
def bds_1104 : List (Nat × List Nat × Nat × Nat) := [(m_1018, s_1018, 5, g_1018)]
theorem kn_1104 : KnownBin bds_1104 := by
  intro b hb; simp only [bds_1104, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1018
theorem sub_1104 : ∀ b ∈ bds_1104, m_1104 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1104, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1104 : ∀ b ∈ bds_1104, canon b.1 g_1104 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1104, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1104 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1104 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1104 : dagCheckRootsF m_1104 g_1104 bds_1104 (dagRefF 0 (dagTraceF m_1104 s_1104 5 f_1104) l_1104 0) s_1104 5 = true := by decide +kernel
theorem nc_1104 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1104 g_1104 bds_1104 0 (dagTraceF m_1104 s_1104 5 f_1104) l_1104) k = true := by omega
theorem lb_1104 : LowerBin m_1104 s_1104 g_1104 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1104 sub_1104 gl_1104 rc_1104 nc_1104
def m_1102 : Nat := packedNum_132
def s_1102 : List Nat := [packedNum_133, packedNum_116, packedNum_134, packedNum_29, packedNum_135]
def g_1102 : Nat := packedNum_136
def bds_1102 : List (Nat × List Nat × Nat × Nat) := [(m_1014, s_1014, 5, g_1014)]
theorem kn_1102 : KnownBin bds_1102 := by
  intro b hb; simp only [bds_1102, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1014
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
def m_1122 : Nat := packedNum_2
def s_1122 : List Nat := [packedNum_137, packedNum_121, packedNum_138, packedNum_41, packedNum_139, packedNum_128]
def g_1122 : Nat := packedNum_140
def bds_1122 : List (Nat × List Nat × Nat × Nat) := [(m_1069, s_1069, 8, g_1069), (m_1055, s_1055, 8, g_1055), (m_1082, s_1082, 7, g_1082), (m_1046, s_1046, 7, g_1046), (m_1104, s_1104, 6, g_1104), (m_1102, s_1102, 6, g_1102), (m_942, s_942, 5, g_942), (m_945, s_945, 5, g_945), (m_1014, s_1014, 5, g_1014), (m_1018, s_1018, 5, g_1018), (m_871, s_871, 4, g_871)]
theorem kn_1122 : KnownBin bds_1122 := by
  intro b hb; simp only [bds_1122, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1069
  · exact lb_1055
  · exact lb_1082
  · exact lb_1046
  · exact lb_1104
  · exact lb_1102
  · exact lb_942
  · exact lb_945
  · exact lb_1014
  · exact lb_1018
  · exact lb_871
theorem sub_1122 : ∀ b ∈ bds_1122, m_1122 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1122, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1122 : ∀ b ∈ bds_1122, canon b.1 g_1122 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1122, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1122 : Nat → Nat × Nat := unpackForestF packedNum_141 7 11
set_option maxRecDepth 10000 in
def l_1122 : Nat → Nat → Option Nat := unpackLinksF packedNum_142 packedNum_145 12 4 11 7 5
set_option maxHeartbeats 0 in
theorem rc_1122 : dagCheckRootsF m_1122 g_1122 bds_1122 (dagRefF 106 (dagTraceF m_1122 s_1122 9 f_1122) l_1122 0) s_1122 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1122_0 : treeBlockF 0 16 (dagCheckNodeF m_1122 g_1122 bds_1122 106 (dagTraceF m_1122 s_1122 9 f_1122) l_1122) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1122_1 : treeBlockF 16 32 (dagCheckNodeF m_1122 g_1122 bds_1122 106 (dagTraceF m_1122 s_1122 9 f_1122) l_1122) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1122_2 : treeBlockF 32 48 (dagCheckNodeF m_1122 g_1122 bds_1122 106 (dagTraceF m_1122 s_1122 9 f_1122) l_1122) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1122_3 : treeBlockF 48 64 (dagCheckNodeF m_1122 g_1122 bds_1122 106 (dagTraceF m_1122 s_1122 9 f_1122) l_1122) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1122_4 : treeBlockF 64 80 (dagCheckNodeF m_1122 g_1122 bds_1122 106 (dagTraceF m_1122 s_1122 9 f_1122) l_1122) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1122_5 : treeBlockF 80 96 (dagCheckNodeF m_1122 g_1122 bds_1122 106 (dagTraceF m_1122 s_1122 9 f_1122) l_1122) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1122_6 : treeBlockF 96 106 (dagCheckNodeF m_1122 g_1122 bds_1122 106 (dagTraceF m_1122 s_1122 9 f_1122) l_1122) = true := by decide +kernel
theorem nj_1122_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1122 g_1122 bds_1122 106 (dagTraceF m_1122 s_1122 9 f_1122) l_1122) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1122_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1122_1 h1 h2)
theorem nj_1122_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_1122 g_1122 bds_1122 106 (dagTraceF m_1122 s_1122 9 f_1122) l_1122) k = true := block_join nj_1122_1 (fun _ h1 h2 => treeBlockF_at nb_1122_2 h1 h2)
theorem nj_1122_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_1122 g_1122 bds_1122 106 (dagTraceF m_1122 s_1122 9 f_1122) l_1122) k = true := block_join nj_1122_2 (fun _ h1 h2 => treeBlockF_at nb_1122_3 h1 h2)
theorem nj_1122_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_1122 g_1122 bds_1122 106 (dagTraceF m_1122 s_1122 9 f_1122) l_1122) k = true := block_join nj_1122_3 (fun _ h1 h2 => treeBlockF_at nb_1122_4 h1 h2)
theorem nj_1122_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_1122 g_1122 bds_1122 106 (dagTraceF m_1122 s_1122 9 f_1122) l_1122) k = true := block_join nj_1122_4 (fun _ h1 h2 => treeBlockF_at nb_1122_5 h1 h2)
theorem nj_1122_6 : ∀ k, 0 ≤ k → k < 106 → (dagCheckNodeF m_1122 g_1122 bds_1122 106 (dagTraceF m_1122 s_1122 9 f_1122) l_1122) k = true := block_join nj_1122_5 (fun _ h1 h2 => treeBlockF_at nb_1122_6 h1 h2)
theorem nc_1122 : ∀ k, 0 ≤ k → k < 106 → (dagCheckNodeF m_1122 g_1122 bds_1122 106 (dagTraceF m_1122 s_1122 9 f_1122) l_1122) k = true := nj_1122_6
theorem lb_1122 : LowerBin m_1122 s_1122 g_1122 10 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1122 sub_1122 gl_1122 rc_1122 nc_1122
def m_1132 : Nat := packedNum_146
def s_1132 : List Nat := [packedNum_7, packedNum_8, packedNum_9, packedNum_10, packedNum_11, packedNum_12, packedNum_13]
def g_1132 : Nat := packedNum_14
def bds_1132 : List (Nat × List Nat × Nat × Nat) := [(m_1122, s_1122, 10, g_1122)]
theorem kn_1132 : KnownBin bds_1132 := by
  intro b hb; simp only [bds_1132, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1122
theorem sub_1132 : ∀ b ∈ bds_1132, m_1132 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1132, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1132 : ∀ b ∈ bds_1132, canon b.1 g_1132 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1132, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1132 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1132 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1132 : dagCheckRootsF m_1132 g_1132 bds_1132 (dagRefF 0 (dagTraceF m_1132 s_1132 10 f_1132) l_1132 0) s_1132 10 = true := by decide +kernel
theorem nc_1132 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1132 g_1132 bds_1132 0 (dagTraceF m_1132 s_1132 10 f_1132) l_1132) k = true := by omega
theorem lb_1132 : LowerBin m_1132 s_1132 g_1132 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1132 sub_1132 gl_1132 rc_1132 nc_1132

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_1132

def wg : List Gate := [⟨.and, [3, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.not, [17]⟩]
def witness : Circuit := ⟨wg, 18⟩
theorem witness_fan : FanInTwo witness := by simp [FanInTwo, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = targetTable.testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.V_meta_96426__k12

theorem PEqualNP.Outside.V_meta_96426__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439808635011871643638608413979015031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439808635011871643638608413979015031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_96426__k12.witness, PEqualNP.Outside.V_meta_96426__k12.witness_fan, by decide +kernel, PEqualNP.Outside.V_meta_96426__k12.witness_eval⟩
  · exact PEqualNP.Outside.V_meta_96426__k12.size_from_lowerBin_not PEqualNP.Outside.V_meta_96426__k12.targetTable 11 PEqualNP.Outside.V_meta_96426__k12.root_lb (by decide +kernel) (by decide +kernel)
