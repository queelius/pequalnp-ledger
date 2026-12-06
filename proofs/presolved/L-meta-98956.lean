import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98956

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Masked (mask w : Nat) : Prop := w &&& mask = w

def bsel {α : Type} (c : Bool) (t f : α) : α := Bool.rec f t c
theorem bsel_true {α : Type} (t f : α) : bsel true t f = t := rfl
theorem bsel_false {α : Type} (t f : α) : bsel false t f = f := rfl

theorem beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h

theorem masked_zero (mask : Nat) : Masked mask 0 := by unfold Masked; simp
theorem masked_self (mask : Nat) : Masked mask mask := by unfold Masked; simp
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

theorem masked_and {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (a &&& b) := by
  unfold Masked at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and] at ea eb ⊢
  cases hm : mask.testBit i <;> simp_all

theorem masked_or {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (a ||| b) := by
  unfold Masked at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_or] at ea eb ⊢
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

theorem canon_zero (mask : Nat) : canon mask 0 = 0 := by unfold canon; simp [bsel]
theorem canon_self (mask : Nat) : canon mask mask = 0 := by unfold canon; simp [bsel]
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
        intro hz; have e := congrArg (fun x => mask ^^^ x) hz
        rw [xor_cancel_left] at e; exact hvm (by simpa using e)
      · rw [bsel_true]; exact ⟨hv0, Or.inl rfl⟩

theorem canon_masked (mask w : Nat) : Masked mask (canon mask w) := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0]; exact masked_zero mask
  · rw [h1]; exact masked_land_right mask w
  · rw [h2]; exact masked_xor (masked_self mask) (masked_land_right mask w)

theorem canon_xor_mask (mask w : Nat) : canon mask (mask ^^^ w) = canon mask w := by
  have hsub : (mask ^^^ w) &&& mask = mask ^^^ (w &&& mask) := masked_sub_xor (masked_self mask)
  unfold canon; dsimp only; rw [hsub]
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
        intro h; apply hvm; have e := congrArg (fun x => mask ^^^ x) h; rw [hiv] at e; simpa using e
      have hivm : iv ≠ mask := by
        intro h; apply hv0; have e := congrArg (fun x => mask ^^^ x) h; rw [hiv] at e; simpa using e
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

theorem canon_submask_any {mask cut w : Nat} (sub : mask &&& cut = cut) :
    canon cut (canon mask w) = canon cut w := by
  by_cases h : canon mask w = 0
  · rw [h, canon_zero, (canon_submask_zero sub h).symm]
  · exact canon_submask sub h

theorem canon_sub_xor {mask cut w : Nat} (sub : mask &&& cut = cut) :
    canon cut (mask ^^^ w) = canon cut w := by
  rw [← canon_land cut (mask ^^^ w), masked_sub_xor sub, ← masked_sub_xor (masked_self cut),
    canon_land, canon_xor_mask]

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
  have hland : a &&& b = b &&& a := by apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have hlor : a ||| b = b ||| a := by apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
  have h23 : a &&& (mask ^^^ b) = (mask ^^^ b) &&& a := by apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have h32 : (mask ^^^ a) &&& b = b &&& (mask ^^^ a) := by apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  rcases (show op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by change canon mask (a &&& b) = canon mask (b &&& a); rw [hland]⟩
  · exact ⟨1, by omega, by change canon mask (a ||| b) = canon mask (b ||| a); rw [hlor]⟩
  · exact ⟨3, by omega, by change canon mask (a &&& (mask ^^^ b)) = canon mask ((mask ^^^ b) &&& a); rw [h23]⟩
  · exact ⟨2, by omega, by change canon mask ((mask ^^^ a) &&& b) = canon mask (b &&& (mask ^^^ a)); rw [h32]⟩

theorem binOp_zero_left (mask op b : Nat) : binOp mask op 0 b = 0 ∨ binOp mask op 0 b = canon mask b := by
  unfold binOp
  have hmb : (mask ^^^ 0) &&& b = b &&& mask := by apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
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
    canon mask (x &&& y) = 0 ∨ canon mask (x &&& y) = canon mask x ∨ canon mask (x &&& y) = canon mask y ∨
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
      apply Nat.eq_of_testBit_eq; intro i; have e := congrArg (fun t => t.testBit i) hvym
      simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
    rw [this, canon_land]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨0, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& canon mask y); rw [hx1, hy1]
    · right; right; right; refine ⟨2, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& (mask ^^^ canon mask y)); rw [hx1, hy2, xor_cancel_left]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨3, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask ((mask ^^^ canon mask x) &&& canon mask y); rw [hx2, hy1, xor_cancel_left]
    · right; right; right; refine ⟨1, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x ||| canon mask y)
      rw [hx2, hy2, ← deMorgan_or_mask hvxm hvym, canon_xor_mask]

theorem canon_or_in_binOp (mask x y : Nat) :
    canon mask (x ||| y) = 0 ∨ canon mask (x ||| y) = canon mask x ∨ canon mask (x ||| y) = canon mask y ∨
    ∃ op < 4, canon mask (x ||| y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x ||| y) = canon mask ((mask ^^^ x) &&& (mask ^^^ y)) := by
    rw [← canon_xor_mask mask (x ||| y), ← canon_land mask (mask ^^^ (x ||| y)), ← canon_land mask ((mask ^^^ x) &&& (mask ^^^ y))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases mask.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [hxy]; have h := canon_and_in_binOp mask (mask ^^^ x) (mask ^^^ y); rwa [canon_xor_mask, canon_xor_mask] at h

theorem canon_sub_binOp {mask cut op a b : Nat} (sub : mask &&& cut = cut) :
    canon cut (binOp mask op a b) = 0 ∨ canon cut (binOp mask op a b) = canon cut a ∨
    canon cut (binOp mask op a b) = canon cut b ∨
    ∃ op' < 4, canon cut (binOp mask op a b) = binOp cut op' (canon cut a) (canon cut b) := by
  have hmx1 : canon cut ((mask ^^^ a) &&& b) = canon cut ((cut ^^^ a) &&& b) := by
    rw [← canon_land cut ((mask ^^^ a) &&& b), ← canon_land cut ((cut ^^^ a) &&& b)]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es; simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i; simp; simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hmx2 : canon cut (a &&& (mask ^^^ b)) = canon cut (a &&& (cut ^^^ b)) := by
    rw [← canon_land cut (a &&& (mask ^^^ b)), ← canon_land cut (a &&& (cut ^^^ b))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es; simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i; simp; simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨ binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨ binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp; cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, canon_submask_any sub]
  · exact canon_and_in_binOp cut a b
  · exact canon_or_in_binOp cut a b
  · rw [hmx2]; have h := canon_and_in_binOp cut a (cut ^^^ b); rwa [canon_xor_mask] at h
  · rw [hmx1]; have h := canon_and_in_binOp cut (cut ^^^ a) b; rwa [canon_xor_mask] at h

-- =========================================================================
-- Core LowerBin2 & LiveBin2
-- =========================================================================

def Avail (bank : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ bank
def GateBin (mask : Nat) (bank : List Nat) (v : Nat) : Prop :=
  ∃ a b op, op < 4 ∧ Avail bank a ∧ Avail bank b ∧ v = binOp mask op a b
def BuildsBin (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | v :: vs => GateBin mask bank v ∧ BuildsBin mask (v :: bank) vs

def LowerBin2 (mask : Nat) (stock : List Nat) (g1 g2 m : Nat) : Prop :=
  ∀ vs, BuildsBin mask stock vs → Avail (vs ++ stock) g1 → Avail (vs ++ stock) g2 → m ≤ vs.length

theorem avail_weaken {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {w : Nat} (h : Avail b1 w) : Avail b2 w := by
  rcases h with rfl | h; exact Or.inl rfl; exact Or.inr (sub w h)
theorem gate_weaken {mask : Nat} {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {v : Nat} (h : GateBin mask b1 v) : GateBin mask b2 v := by
  obtain ⟨a, b, op, hop, ha, hb, hv⟩ := h; exact ⟨a, b, op, hop, avail_weaken sub ha, avail_weaken sub hb, hv⟩
theorem builds_weaken {mask : Nat} {b1 b2 vs : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) (h : BuildsBin mask b1 vs) : BuildsBin mask b2 vs := by
  induction vs generalizing b1 b2 with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_weaken sub h.1, ih ?_ h.2⟩
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (sub w hw)
theorem builds_append {mask : Nat} {roots first second : List Nat}
    (h1 : BuildsBin mask roots first) (h2 : BuildsBin mask (first ++ roots) second) :
    BuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact h2
  | cons v vs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    exact builds_weaken (fun w hw => by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto) h2

def dropIf (drop : Bool) (x : Nat) (S : Finset Nat) : Finset Nat := if drop then S.erase x else S
theorem dropIf_subset (drop : Bool) (x : Nat) (S : Finset Nat) : dropIf drop x S ⊆ S := by
  unfold dropIf; split; exact Finset.erase_subset _ _; exact Finset.Subset.refl _
theorem dropIf_card_le (drop : Bool) (x : Nat) (S : Finset Nat) : S.card ≤ (dropIf drop x S).card + 1 := by
  unfold dropIf; split
  · by_cases hx : x ∈ S; have := Finset.card_erase_add_one hx; omega; rw [Finset.erase_eq_of_notMem hx]; omega
  · omega

def goalSet (g1 g2 : Nat) : Finset Nat :=
  (if g1 = 0 then ∅ else {g1}) ∪ (if g2 = 0 then ∅ else {g2})

def numGoals (g1 g2 : Nat) : Nat :=
  Bool.rec (Bool.rec (Bool.rec 2 1 (Nat.beq g1 g2)) 1 (Nat.beq g2 0)) 1 (Nat.beq g1 0)

theorem zero_not_mem_goalSet (g1 g2 : Nat) : 0 ∉ goalSet g1 g2 := by
  unfold goalSet; by_cases h1 : g1 = 0 <;> by_cases h2 : g2 = 0 <;> simp [h1, h2]
  · exact Ne.symm h2
  · exact Ne.symm h1
  · exact ⟨Ne.symm h1, Ne.symm h2⟩

theorem goalSet_card_le (g1 g2 : Nat) : (goalSet g1 g2).card ≤ numGoals g1 g2 := by
  unfold goalSet numGoals
  by_cases h1 : g1 = 0 <;> by_cases h2 : g2 = 0
  · simp [h1, h2]
  · simp [h1, h2]
  · rw [beq_false_ne h1]; simp [h1, h2]
  · by_cases heq : g1 = g2
    · rw [beq_false_ne h1, beq_false_ne h2]; simp [h2, heq]
    · rw [beq_false_ne h1, beq_false_ne h2, beq_false_ne heq]
      simp only [h1, h2, ite_false]
      exact le_trans (Finset.card_union_le _ _) (by simp)

inductive LiveBin2 (mask g1 g2 : Nat) : Nat → Finset Nat → Prop
  | done : LiveBin2 mask g1 g2 0 (goalSet g1 g2)
  | step {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hop : op < 4)
      (hz : binOp mask op a b ≠ 0) (hf : binOp mask op a b ∉ S) (keepA keepB : Bool) :
      LiveBin2 mask g1 g2 k (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      LiveBin2 mask g1 g2 (k + 1) S

theorem liveBin2_zero_not_mem {mask g1 g2 k : Nat} {S : Finset Nat} (h : LiveBin2 mask g1 g2 k S) : 0 ∉ S := by
  induction h with
  | done => exact zero_not_mem_goalSet g1 g2
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    intro h0; apply ih; apply Finset.mem_insert_of_mem; unfold dropIf; split
    · apply Finset.mem_erase.mpr; refine ⟨ha0.symm, ?_⟩
      split; exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩; exact h0
    · split; exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩; exact h0

theorem liveBin2_card_le {mask g1 g2 k : Nat} {S : Finset Nat} (h : LiveBin2 mask g1 g2 k S) :
    S.card ≤ k + numGoals g1 g2 := by
  induction h with
  | done => have := goalSet_card_le g1 g2; omega
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm => hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega

theorem liveBin2_missing_le {mask g1 g2 k : Nat} {S : Finset Nat} (h : LiveBin2 mask g1 g2 k S) :
    (if g1 ≠ 0 ∧ g1 ∉ S then 1 else 0) + (if g2 ≠ 0 ∧ g2 ≠ g1 ∧ g2 ∉ S then 1 else 0) ≤ k := by
  induction h with
  | done =>
    have h1 : ¬ (g1 ≠ 0 ∧ g1 ∉ goalSet g1 g2) := by rintro ⟨hne, hn⟩; apply hn; unfold goalSet; simp [hne]
    have h2 : ¬ (g2 ≠ 0 ∧ g2 ≠ g1 ∧ g2 ∉ goalSet g1 g2) := by rintro ⟨hne, _, hn⟩; apply hn; unfold goalSet; simp [hne]
    simp [h1, h2]
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    set S' := insert z (dropIf (!keepA) a (dropIf (!keepB) b S))
    have hsub : ∀ w, w ∉ S → w ≠ z → w ∉ S' := by
      intro w hw hne hm; rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hne rfl
      · exact hw (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have hA : (if g1 ≠ 0 ∧ g1 ∉ S then 1 else 0) + (if g2 ≠ 0 ∧ g2 ≠ g1 ∧ g2 ∉ S then 1 else 0) ≤
        (if g1 ≠ 0 ∧ g1 ∉ S' then 1 else 0) + (if g2 ≠ 0 ∧ g2 ≠ g1 ∧ g2 ∉ S' then 1 else 0) + 1 := by
      by_cases h1 : g1 ≠ 0 ∧ g1 ∉ S <;> by_cases h2 : g2 ≠ 0 ∧ g2 ≠ g1 ∧ g2 ∉ S
      · rw [if_pos h1, if_pos h2]
        by_cases e1 : g1 = z
        · have h2' : g2 ≠ 0 ∧ g2 ≠ g1 ∧ g2 ∉ S' := ⟨h2.1, h2.2.1, hsub g2 h2.2.2 (fun h => h2.2.1 (h.trans e1.symm))⟩
          rw [if_pos h2']; omega
        · have h1' : g1 ≠ 0 ∧ g1 ∉ S' := ⟨h1.1, hsub g1 h1.2 e1⟩
          rw [if_pos h1']; omega
      · rw [if_pos h1, if_neg h2]; omega
      · rw [if_neg h1, if_pos h2]; omega
      · rw [if_neg h1, if_neg h2]; omega
    change (if g1 ≠ 0 ∧ g1 ∉ S' then 1 else 0) + (if g2 ≠ 0 ∧ g2 ≠ g1 ∧ g2 ∉ S' then 1 else 0) ≤ k at ih
    omega

theorem extractLiveBin2_aux {mask g1 g2 : Nat} :
    ∀ (vs bank : List Nat) (k : Nat) (L : Finset Nat),
      BuildsBin mask bank vs → (∀ w ∈ bank, canon mask w = w) →
      L ⊆ (vs ++ bank).toFinset → LiveBin2 mask g1 g2 k L →
      ∃ k' S, k' ≤ k + vs.length ∧ S ⊆ bank.toFinset ∧ LiveBin2 mask g1 g2 k' S
  | [], bank, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | v :: vs, bank, k, L, hbuild, hcb, hsub, hlive => by
    have hcv : canon mask v = v := by obtain ⟨a, b, op, _, _, _, rfl⟩ := hbuild.1; exact binOp_canon mask op a b
    have hcb' : ∀ w ∈ v :: bank, canon mask w = w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hcv; exact hcb w hw
    have hsub' : L ⊆ (vs ++ (v :: bank)).toFinset := by
      intro w hw; have := hsub hw
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢; tauto
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLiveBin2_aux vs (v :: bank) k L hbuild.2 hcb' hsub' hlive
    by_cases hv : v ∈ L1 ∧ v ∉ bank
    · obtain ⟨hvL, hvb⟩ := hv
      have hv0 : v ≠ 0 := fun h0 => liveBin2_zero_not_mem hlive1 (h0 ▸ hvL)
      obtain ⟨a, b, op, hop, haA, hbA, hvEq⟩ := hbuild.1
      have ha0 : a ≠ 0 := by
        intro h0; subst h0; rcases binOp_zero_left mask op b with h | h
        · exact hv0 (hvEq.trans h)
        · rcases hbA with rfl | hbM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb b hbM] at h; exact hvb ((hvEq.trans h) ▸ hbM)
      have hb0 : b ≠ 0 := by
        intro h0; subst h0; rcases binOp_zero_right mask op a with h | h
        · exact hv0 (hvEq.trans h)
        · rcases haA with rfl | haM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb a haM] at h; exact hvb ((hvEq.trans h) ▸ haM)
      have haM : a ∈ bank := haA.resolve_left ha0
      have hbM : b ∈ bank := hbA.resolve_left hb0
      have hab : a ≠ b := by
        intro h; subst h; rcases binOp_self mask op a with h0 | ha'
        · exact hv0 (hvEq.trans h0)
        · rw [hcb a haM] at ha'; exact hvb ((hvEq.trans ha') ▸ haM)
      set R := L1.erase v
      set S := insert a (insert b R)
      have hSsub : S ⊆ bank.toFinset := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_toFinset.mpr haM
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_toFinset.mpr hbM
          · have h1 := hL1sub (Finset.mem_of_mem_erase hw)
            simp only [List.toFinset_cons, Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hw)
      have hvNotS : v ∉ S := by
        intro hm; rcases Finset.mem_insert.mp hm with rfl | hm; exact hvb haM
        rcases Finset.mem_insert.mp hm with rfl | hm; exact hvb hbM
        exact (Finset.notMem_erase v L1) hm
      have hL1eq : insert v (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext w; by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hw⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hw⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩; intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩; intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            · intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
            · intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply LiveBin2.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 hb0 hop (hvEq ▸ hv0) (hvEq ▸ hvNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hvEq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro w hw; have h1 := hL1sub hw
      simp only [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · have hvb : w ∈ bank := by by_contra hnb; exact hv ⟨hw, hnb⟩
        exact List.mem_toFinset.mpr hvb
      · exact h1

theorem extractLiveBin2 {mask g1 g2 : Nat} {stock vs : List Nat}
    (hcs : ∀ w ∈ stock, canon mask w = w) (hbuild : BuildsBin mask stock vs)
    (hhit1 : Avail (vs ++ stock) g1) (hhit2 : Avail (vs ++ stock) g2) :
    ∃ k S, k ≤ vs.length ∧ S ⊆ stock.toFinset ∧ LiveBin2 mask g1 g2 k S := by
  have hsub : goalSet g1 g2 ⊆ (vs ++ stock).toFinset := by
    intro w hw; unfold goalSet at hw
    rcases Finset.mem_union.mp hw with h1 | h2
    · by_cases h0 : g1 = 0; simp [h0] at h1
      simp [h0] at h1; subst h1; exact List.mem_toFinset.mpr (hhit1.resolve_left h0)
    · by_cases h0 : g2 = 0; simp [h0] at h2
      simp [h0] at h2; subst h2; exact List.mem_toFinset.mpr (hhit2.resolve_left h0)
  obtain ⟨k, S, hk, hS, hL⟩ := extractLiveBin2_aux vs stock 0 (goalSet g1 g2) hbuild hcs hsub LiveBin2.done
  exact ⟨k, S, by omega, hS, hL⟩

theorem liveBin2_agrees {mask g1 g2 k p n : Nat} {S : Finset Nat}
    (hp : mask.testBit p = true) (hn : mask.testBit n = true)
    (h : LiveBin2 mask g1 g2 k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    ∀ g ∈ goalSet g1 g2, g.testBit p = g.testBit n := by
  induction h with
  | done => exact hag
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    apply ih; intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha; have eb := hag b hb
      unfold binOp; cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
      all_goals rw [canon_testBit_eq hp hn]
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hp, hn, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

-- =========================================================================
-- Partitioning (dagPart & monoPart) & Subcube Projection
-- =========================================================================

def forceW {α : Type} (w : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun m _ => k (m + 1)) w
theorem forceW_eq {α : Type} (w : Nat) (k : Nat → α) : forceW w k = k w := by cases w <;> rfl
def forceWs (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k
theorem forceWs_eq (ws : List Nat) (k : List Nat → Bool) : forceWs ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih => change forceW w (fun v => forceWs ws (fun rest => k (v :: rest))) = _; rw [forceW_eq, ih]

def dagPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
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

theorem offBits {v w i : Nat} (h : (v ^^^ (v &&& w)).testBit i = true) : v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at h ⊢

theorem dagPart_sound {ws : List Nat} {pos neg : Nat} (fail : dagPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧ ∀ w ∈ ws, w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change Bool.rec (Nat.beq neg 0) true (Nat.beq pos 0) = false at fail
    cases hp0 : Nat.beq pos 0; swap; rw [hp0] at fail; contradiction
    rw [hp0] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false hp0)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land pos w) (fun up =>
      forceW (Nat.land neg w) (fun down =>
        Bool.rec false (forceW (Nat.xor pos up) (fun offP => forceW (Nat.xor neg down) (dagPart ws offP)))
          (dagPart ws up down)))) true (Nat.beq neg 0)) true (Nat.beq pos 0) = false at fail
    cases hp0 : Nat.beq pos 0; swap; rw [hp0] at fail; contradiction
    cases hn0 : Nat.beq neg 0; swap; rw [hp0, hn0] at fail; contradiction
    rw [hp0, hn0] at fail; dsimp only at fail; simp only [forceW_eq] at fail
    cases hon : dagPart ws (Nat.land pos w) (Nat.land neg w)
    · obtain ⟨p, n, hp, hn, ag⟩ := ih hon
      change (pos &&& w).testBit p = true at hp
      change (neg &&& w).testBit n = true at hn
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha; rw [hp.2, hn.2]; exact ag a ha
    · rw [hon] at fail; dsimp only at fail
      obtain ⟨p, n, hp, hn, ag⟩ := ih fail
      have hp' := offBits hp; have hn' := offBits hn
      refine ⟨p, n, hp'.1, hn'.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha; rw [hp'.2, hn'.2]; exact ag a ha

theorem dagPart_live2 {mask g1 g2 k : Nat} {ws : List Nat} {g : Nat}
    (hg : g ∈ goalSet g1 g2) (hgm : Masked mask g) (hlive : LiveBin2 mask g1 g2 k ws.toFinset) :
    dagPart ws g (mask ^^^ g) = true := by
  by_contra hf
  have hfalse : dagPart ws g (mask ^^^ g) = false := by cases h : dagPart ws g (mask ^^^ g) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : mask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm; simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : mask.testBit n = true ∧ g.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : g.testBit n = true → mask.testBit n = true := by
      intro hg'; have e := congrArg (fun x => x.testBit n) hgm; simp only [Nat.testBit_and, hg', Bool.true_and] at e; exact e
    cases hm : mask.testBit n <;> cases hg' : g.testBit n <;> simp_all
  have eq := liveBin2_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw)) g hg
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq

def monoPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
    (fun w _ rest p n =>
      Bool.rec
        (Bool.rec
          (forceW (Nat.land p w) (fun p1 =>
            forceW (Nat.land n w) (fun n1 =>
              Bool.rec false
                (forceW (Nat.xor p p1) (fun p0 =>
                  forceW (Nat.xor n n1) (fun n0 =>
                    Bool.rec false (rest p0 n1) (rest p0 n0))))
                (rest p1 n1))))
          true (Nat.beq n 0))
        true (Nat.beq p 0)) ws

theorem monoPart_sound {ws : List Nat} {pos neg : Nat} (fail : monoPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧
      ∀ w ∈ ws, w.testBit p = true → w.testBit n = true := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change Bool.rec (Nat.beq neg 0) true (Nat.beq pos 0) = false at fail
    cases hp0 : Nat.beq pos 0; swap; rw [hp0] at fail; contradiction
    rw [hp0] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false hp0)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land pos w) (fun p1 =>
      forceW (Nat.land neg w) (fun n1 =>
        Bool.rec false (forceW (Nat.xor pos p1) (fun p0 => forceW (Nat.xor neg n1) (fun n0 =>
          Bool.rec false (monoPart ws p0 n1) (monoPart ws p0 n0))))
          (monoPart ws p1 n1)))) true (Nat.beq neg 0)) true (Nat.beq pos 0) = false at fail
    cases hp0 : Nat.beq pos 0; swap; rw [hp0] at fail; contradiction
    cases hn0 : Nat.beq neg 0; swap; rw [hp0, hn0] at fail; contradiction
    rw [hp0, hn0] at fail; dsimp only at fail; simp only [forceW_eq] at fail
    cases h11 : monoPart ws (Nat.land pos w) (Nat.land neg w)
    · obtain ⟨p, n, hp, hn, ag⟩ := ih h11
      change (pos &&& w).testBit p = true at hp
      change (neg &&& w).testBit n = true at hn
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha hwp => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha; exact hn.2; exact ag a ha hwp
    · rw [h11] at fail; dsimp only at fail
      cases h00 : monoPart ws (Nat.xor pos (Nat.land pos w)) (Nat.xor neg (Nat.land neg w))
      · obtain ⟨p, n, hp, hn, ag⟩ := ih h00
        have hp' := offBits hp; have hn' := offBits hn
        refine ⟨p, n, hp'.1, hn'.1, fun a ha hwp => ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha; rw [hp'.2] at hwp; exact Bool.noConfusion hwp; exact ag a ha hwp
      · rw [h00] at fail; dsimp only at fail
        obtain ⟨p, n, hp, hn, ag⟩ := ih fail
        have hp' := offBits hp
        change (neg &&& w).testBit n = true at hn
        rw [Nat.testBit_and, Bool.and_eq_true] at hn
        refine ⟨p, n, hp'.1, hn.1, fun a ha hwp => ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha; exact hn.2; exact ag a ha hwp

-- =========================================================================
-- Flatness, Slack & Recipe Replay
-- =========================================================================

def flatSet (cut : Nat) (S : Finset Nat) : Finset Nat := S.filter (fun w => Nat.beq (canon cut w) 0)
theorem flatSet_insert_notMem {cut w : Nat} {S : Finset Nat} (hw : w ∉ S) :
    (flatSet cut (insert w S)).card = if canon cut w = 0 then (flatSet cut S).card + 1 else (flatSet cut S).card := by
  unfold flatSet; rw [Finset.filter_insert]
  by_cases hc : canon cut w = 0
  · simp only [hc, Nat.beq_refl, ite_true]; exact Finset.card_insert_of_notMem (fun h => hw (Finset.mem_filter.mp h).1)
  · simp only [beq_false_ne hc, Bool.false_eq_true, ite_false, hc]
theorem flatSet_erase {cut w : Nat} {S : Finset Nat} :
    (flatSet cut S).card ≤ (flatSet cut (S.erase w)).card + (if canon cut w = 0 then 1 else 0) := by
  unfold flatSet; rw [Finset.filter_erase]
  by_cases hm : w ∈ S.filter (fun x => Nat.beq (canon cut x) 0)
  · have hcw : canon cut w = 0 := Nat.eq_of_beq_eq_true (Finset.mem_filter.mp hm).2
    have hcard := Finset.card_erase_add_one hm; simp only [hcw, ite_true]; omega
  · rw [Finset.erase_eq_of_notMem hm]; omega

def flatBitF (cut g : Nat) : Nat :=
  Bool.rec (let v := Nat.land g cut; Bool.rec (Bool.rec 0 1 (Nat.beq v cut)) 1 (Nat.beq v 0)) 0 (Nat.beq g 0)

theorem flatBitF_eq (cut g : Nat) :
    flatBitF cut g = if g ≠ 0 ∧ canon cut g = 0 then 1 else 0 := by
  unfold flatBitF
  by_cases hg : g = 0
  · simp [hg]
  · rw [beq_false_ne hg]; dsimp only
    rcases canon_cases cut g with ⟨h0, h1 | h2⟩ | ⟨hne, _⟩
    · have hb : Nat.beq (Nat.land g cut) 0 = true := Nat.beq_eq.mpr h1
      rw [hb]; simp [hg, h0]
    · have hb : Nat.beq (Nat.land g cut) cut = true := Nat.beq_eq.mpr h2
      rw [hb]; cases Nat.beq (Nat.land g cut) 0 <;> simp [hg, h0]
    · have h1 : Nat.beq (Nat.land g cut) 0 = false := beq_false_ne (fun e => by
        change g &&& cut = 0 at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      have h2 : Nat.beq (Nat.land g cut) cut = false := beq_false_ne (fun e => by
        change g &&& cut = cut at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      rw [h1, h2]; simp [hg, hne]

def flatSlack (cut g1 g2 : Nat) : Nat := Nat.add (flatBitF cut g1) (flatBitF cut g2)

theorem flatSet_goalSet_le (cut g1 g2 : Nat) : (flatSet cut (goalSet g1 g2)).card ≤ flatSlack cut g1 g2 := by
  unfold flatSet goalSet flatSlack
  rw [Finset.filter_union]
  have hu := Finset.card_union_le
    ((if g1 = 0 then (∅ : Finset Nat) else {g1}).filter (fun w => Nat.beq (canon cut w) 0))
    ((if g2 = 0 then (∅ : Finset Nat) else {g2}).filter (fun w => Nat.beq (canon cut w) 0))
  have h1 : ((if g1 = 0 then (∅ : Finset Nat) else {g1}).filter (fun w => Nat.beq (canon cut w) 0)).card ≤ flatBitF cut g1 := by
    rw [flatBitF_eq]
    by_cases hg : g1 = 0; simp [hg]
    by_cases hc : canon cut g1 = 0
    · simp only [hg, hc, ne_eq, not_false_eq_true, and_self, ite_true, ite_false]
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    · simp [hg, hc, Nat.beq_eq]
  have h2 : ((if g2 = 0 then (∅ : Finset Nat) else {g2}).filter (fun w => Nat.beq (canon cut w) 0)).card ≤ flatBitF cut g2 := by
    rw [flatBitF_eq]
    by_cases hg : g2 = 0; simp [hg]
    by_cases hc : canon cut g2 = 0
    · simp only [hg, hc, ne_eq, not_false_eq_true, and_self, ite_true, ite_false]
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    · simp [hg, hc, Nat.beq_eq]
  exact le_trans hu (Nat.add_le_add h1 h2)

theorem maskedBuildBin2 {mask cut g1 g2 k : Nat} {S : Finset Nat}
    (sub : mask &&& cut = cut) (h : LiveBin2 mask g1 g2 k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k + flatSlack cut g1 g2 ∧ BuildsBin cut bank vs ∧
        Avail (vs ++ bank) (canon cut g1) ∧ Avail (vs ++ bank) (canon cut g2) := by
  induction h with
  | done =>
    intro bank hsup
    have hfl := flatSet_goalSet_le cut g1 g2
    have ha1 : Avail bank (canon cut g1) := by
      by_cases h0 : g1 = 0; rw [h0, canon_zero]; exact Or.inl rfl
      exact hsup g1 (by unfold goalSet; simp [h0])
    have ha2 : Avail bank (canon cut g2) := by
      by_cases h0 : g2 = 0; rw [h0, canon_zero]; exact Or.inl rfl
      exact hsup g2 (by unfold goalSet; simp [h0])
    exact ⟨[], by simpa using hfl, trivial, ha1, ha2⟩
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
    have hfl3 : (flatSet cut S').card = if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz := canon_sub_binOp (op := op) (a := a) (b := b) sub
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h; rcases binOp_zero_left cut op' 0 with h0 | h0; exact h.trans h0; exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw; exact Or.inl hfz; exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit1, hhit2⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, hhit1, hhit2⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h; rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'; exact Or.inl h0; rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit1, hhit2⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit1, hhit2⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h; rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'; exact Or.inl h0; rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit1, hhit2⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit1, hhit2⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw; exact Or.inl h0; exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, h1, h2⟩ := ih bank hsup'; exact ⟨vs, by omega, hbd, h1, h2⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw; rw [ha']; exact hsup a ha; exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, h1, h2⟩ := ih bank hsup'; exact ⟨vs, by omega, hbd, h1, h2⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw; rw [hb']; exact hsup b hb; exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, h1, h2⟩ := ih bank hsup'; exact ⟨vs, by omega, hbd, h1, h2⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inr List.mem_cons_self
            · exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, h1, h2⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩,
            avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) h1,
            avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) h2⟩

-- =========================================================================
-- Fast Kernel Primitives (direct Bool.rec / List.rec / Nat.land)
-- =========================================================================

def memN (z : Nat) (l : List Nat) : Bool :=
  List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l

theorem memN_eq (z : Nat) (l : List Nat) : memN z l = l.contains z := by
  apply Bool.eq_iff_iff.mpr; rw [List.contains_iff_mem]
  induction l with
  | nil => simp [memN]
  | cons w ws ih =>
    change Bool.rec (memN z ws) true (Nat.beq z w) = true ↔ z ∈ w :: ws
    cases h : Nat.beq z w
    · simp [ih, ne_of_beq_false h]
    · simp [Nat.eq_of_beq_eq_true h]

def allN (p : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun w _ ih => Bool.rec false ih (p w)) l

theorem allN_eq (p : Nat → Bool) (l : List Nat) : allN p l = l.all p := by
  induction l with
  | nil => rfl
  | cons w ws ih => change Bool.rec false (allN p ws) (p w) = (p w && ws.all p); rw [ih]; cases p w <;> rfl

def lenN (l : List Nat) : Nat := List.rec 0 (fun _ _ ih => Nat.add ih 1) l
theorem lenN_eq (l : List Nat) : lenN l = l.length := by
  induction l with | nil => rfl | cons _ ws ih => change Nat.add (lenN ws) 1 = ws.length + 1; rw [ih]

def appN (l r : List Nat) : List Nat := List.rec r (fun w _ ih => w :: ih) l
theorem appN_eq (l r : List Nat) : appN l r = l ++ r := by
  induction l with | nil => rfl | cons w ws ih => change w :: appN ws r = w :: (ws ++ r); rw [ih]

def revAccN {α : Type} (l acc : List α) : List α :=
  (List.rec (motive := fun _ => List α → List α) (fun a => a) (fun w _ ih a => ih (w :: a)) l) acc
theorem revAccN_eq {α : Type} (l acc : List α) : revAccN l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons w ws ih => change revAccN ws (w :: acc) = (w :: ws).reverse ++ acc; rw [ih, List.reverse_cons, List.append_assoc]; rfl

def getDN (l : List Nat) (i : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun w _ ih k => Nat.rec w (fun m _ => ih m) k) l) i
theorem getDN_eq (l : List Nat) (i : Nat) : getDN l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons w ws ih => cases i with | zero => rfl | succ m => change getDN ws m = (w :: ws).getD (m + 1) 0; rw [ih]; rfl

def eqListN (l1 : List Nat) : List Nat → Bool :=
  List.rec (fun l2 => List.rec true (fun _ _ _ => false) l2)
    (fun x _ ih l2 => List.rec false (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) l2) l1
theorem eqListN_eq (l1 l2 : List Nat) : eqListN l1 l2 = (l1 == l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      change Bool.rec false (eqListN xs ys) (Nat.beq x y) = ((x :: xs) == (y :: ys)); rw [ih]
      by_cases h : x = y
      · subst h; simp [Nat.beq_refl]
      · simp [beq_false_ne h, beq_false_of_ne h]

def canonF (mask w : Nat) : Nat :=
  let v := Nat.land w mask
  Bool.rec (Bool.rec (let iv := Nat.xor mask v; Bool.rec iv v (Nat.blt v iv)) 0 (Nat.beq v mask)) 0 (Nat.beq v 0)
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
  unfold binOpF binOp bsel; simp only [canonF_eq]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> rfl

def flatCountF (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt =>
    let v := Nat.land w cut
    Bool.rec (Bool.rec cnt (Nat.add cnt 1) (Nat.beq v cut)) (Nat.add cnt 1) (Nat.beq v 0)) ws

theorem flatCountF_card (cut : Nat) {ws : List Nat} (nd : ws.Nodup) :
    flatCountF cut ws = (flatSet cut ws.toFinset).card := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp nd
    have fresh : w ∉ ws.toFinset := by simpa using hnd.1
    change (Bool.rec (Bool.rec (flatCountF cut ws) (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) cut) : Nat)
      (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) 0) : Nat) = _
    rw [List.toFinset_cons, flatSet_insert_notMem fresh, ih hnd.2]
    rcases canon_cases cut w with ⟨h0, h1 | h2⟩ | ⟨hne, _⟩
    · have hb : Nat.beq (Nat.land w cut) 0 = true := Nat.beq_eq.mpr h1
      rw [h0, hb]; simp
    · have hb : Nat.beq (Nat.land w cut) cut = true := Nat.beq_eq.mpr h2
      rw [h0, hb]; cases Nat.beq (Nat.land w cut) 0 <;> simp
    · have h1 : Nat.beq (Nat.land w cut) 0 = false := beq_false_ne (fun e => by
        change w &&& cut = 0 at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      have h2 : Nat.beq (Nat.land w cut) cut = false := beq_false_ne (fun e => by
        change w &&& cut = cut at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      rw [h1, h2]; simp [hne]

def availBF (bank : List Nat) (w : Nat) : Bool := Bool.rec (memN w bank) true (Nat.beq w 0)
theorem availBF_spec {bank : List Nat} {w : Nat} : availBF bank w = true ↔ Avail bank w := by
  unfold availBF Avail; rw [memN_eq]
  cases h : Nat.beq w 0
  · simp [ne_of_beq_false h, List.contains_iff_mem]
  · simp [Nat.eq_of_beq_eq_true h]

def recipeGateBinF (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false
      (Bool.rec (Bool.rec (Bool.rec (Nat.beq vc (binOpF cut 3 ac bc)) true (Nat.beq vc (binOpF cut 2 ac bc)))
        true (Nat.beq vc (binOpF cut 1 ac bc))) true (Nat.beq vc (binOpF cut 0 ac bc)))
      (availBF bank bc))
    (availBF bank ac)

theorem recipeGateBinF_spec {cut : Nat} {bank : List Nat} {vc ac bc : Nat}
    (h : recipeGateBinF cut bank vc ac bc = true) : GateBin cut bank vc := by
  unfold recipeGateBinF at h
  cases ha : availBF bank ac; rw [ha] at h; contradiction
  cases hb : availBF bank bc; rw [ha, hb] at h; contradiction
  rw [ha, hb] at h; dsimp only at h
  have ha' := availBF_spec.mp ha; have hb' := availBF_spec.mp hb
  cases h0 : Nat.beq vc (binOpF cut 0 ac bc)
  · rw [h0] at h; dsimp only at h
    cases h1 : Nat.beq vc (binOpF cut 1 ac bc)
    · rw [h1] at h; dsimp only at h
      cases h2 : Nat.beq vc (binOpF cut 2 ac bc)
      · rw [h2] at h; dsimp only at h
        exact ⟨ac, bc, 3, by omega, ha', hb', (Nat.eq_of_beq_eq_true h).trans (binOpF_eq cut 3 ac bc)⟩
      · exact ⟨ac, bc, 2, by omega, ha', hb', (Nat.eq_of_beq_eq_true h2).trans (binOpF_eq cut 2 ac bc)⟩
    · exact ⟨ac, bc, 1, by omega, ha', hb', (Nat.eq_of_beq_eq_true h1).trans (binOpF_eq cut 1 ac bc)⟩
  · exact ⟨ac, bc, 0, by omega, ha', hb', (Nat.eq_of_beq_eq_true h0).trans (binOpF_eq cut 0 ac bc)⟩

def addUniqF (w : Nat) (l : List Nat) : List Nat := Bool.rec (w :: l) l (memN w l)
def recipeStartF (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc => let v := canonF cut w; Bool.rec (addUniqF v acc) acc (availBF stock v)) ws
def recipeCloseF (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canonF cut w
      Bool.rec (next acc)
        (let va := canonF cut a; let vb := canonF cut b
         let acc1 := Bool.rec (addUniqF va acc) acc (availBF stock va)
         let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
         next acc2)
        (memN v acc)) hist needed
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

theorem replayRecF_builds (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    BuildsBin cut bank (replayRecF cut needed hist bank) := by
  induction hist generalizing bank with
  | nil => trivial
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    change BuildsBin cut bank (Bool.rec (replayRecF cut needed hist bank)
      (Bool.rec (Bool.rec (replayRecF cut needed hist bank)
          (canonF cut w :: replayRecF cut needed hist (canonF cut w :: bank))
          (recipeGateBinF cut bank (canonF cut w) (canonF cut a) (canonF cut b)))
        (replayRecF cut needed hist bank) (availBF bank (canonF cut w)))
      (memN (canonF cut w) needed))
    cases memN (canonF cut w) needed
    · exact ih bank
    · cases availBF bank (canonF cut w)
      · cases hg : recipeGateBinF cut bank (canonF cut w) (canonF cut a) (canonF cut b)
        · exact ih bank
        · exact ⟨recipeGateBinF_spec hg, ih _⟩
      · exact ih bank

abbrev Bound2 := Nat × List Nat × Nat × Nat × Nat -- (cut, stock, lower, bg1, bg2)
def KnownBin2 (bounds : List Bound2) : Prop :=
  ∀ b ∈ bounds, LowerBin2 b.1 b.2.1 b.2.2.2.1 b.2.2.2.2 b.2.2.1

def boundCloses2F (g1 g2 : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) (b : Bound2) : Bool :=
  let (cut, stock, lower, bg1, bg2) := b
  let (fuel, ws, hist) := state
  let sl := Nat.add (Bool.rec 0 (flatBitF cut g1) (Nat.beq bg1 0)) (Bool.rec 0 (flatBitF cut g2) (Nat.beq bg2 0))
  forceW (Nat.sub (Nat.add fuel sl) (flatCountF cut ws)) (fun rem =>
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

def knownCloses2F (g1 g2 : Nat) (bounds : List Bound2) (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => Bool.rec rest true (boundCloses2F g1 g2 state b)) bounds

def BoundMatch (g1 g2 : Nat) (b : Bound2) : Prop :=
  (b.2.2.2.1 = 0 ∨ canon b.1 g1 = b.2.2.2.1) ∧ (b.2.2.2.2 = 0 ∨ canon b.1 g2 = b.2.2.2.2)

theorem flatSlack_le_bound {g1 g2 : Nat} {b : Bound2} (hm : BoundMatch g1 g2 b) :
    flatSlack b.1 g1 g2 ≤ Nat.add (Bool.rec 0 (flatBitF b.1 g1) (Nat.beq b.2.2.2.1 0)) (Bool.rec 0 (flatBitF b.1 g2) (Nat.beq b.2.2.2.2 0)) := by
  unfold flatSlack
  apply Nat.add_le_add
  · by_cases h0 : b.2.2.2.1 = 0
    · rw [Nat.beq_eq.mpr h0]
    · rw [beq_false_ne h0, flatBitF_eq]
      have hc : canon b.1 g1 ≠ 0 := by rcases hm.1 with h | h; exact absurd h h0; rwa [h]
      simp [hc]
  · by_cases h0 : b.2.2.2.2 = 0
    · rw [Nat.beq_eq.mpr h0]
    · rw [beq_false_ne h0, flatBitF_eq]
      have hc : canon b.1 g2 ≠ 0 := by rcases hm.2 with h | h; exact absurd h h0; rwa [h]
      simp [hc]

theorem boundCloses2F_extract {g1 g2 fuel : Nat} {ws : List Nat} {hist : List (Nat × Nat × Nat)} {b : Bound2}
    (hm : BoundMatch g1 g2 b) (hclose : boundCloses2F g1 g2 (fuel, ws, hist) b = true) :
    (b.2.2.2.1 = 0 ∨ canon b.1 g1 = b.2.2.2.1) ∧
    (b.2.2.2.2 = 0 ∨ canon b.1 g2 = b.2.2.2.2) ∧
    ∃ replay, BuildsBin b.1 b.2.1 replay ∧
      replay.length + (fuel + flatSlack b.1 g1 g2 - flatCountF b.1 ws) < b.2.2.1 ∧
      ∀ w ∈ ws, Avail (replay ++ b.2.1) (canon b.1 w) := by
  have hsl := flatSlack_le_bound hm
  obtain ⟨cut, stock, lower, bg1, bg2⟩ := b
  unfold boundCloses2F at hclose; dsimp only at hclose hsl hm
  simp only [forceW_eq, forceWs_eq] at hclose
  set sl := Nat.add (Bool.rec 0 (flatBitF cut g1) (Nat.beq bg1 0)) (Bool.rec 0 (flatBitF cut g2) (Nat.beq bg2 0))
  cases hlt1 : Nat.blt (Nat.sub (Nat.add fuel sl) (flatCountF cut ws)) lower; rw [hlt1] at hclose; contradiction
  rw [hlt1] at hclose; dsimp only at hclose
  cases hlt2 : Nat.blt (Nat.add (lenN (recipeStartF cut stock ws)) _) lower; rw [hlt2] at hclose; contradiction
  rw [hlt2] at hclose; dsimp only at hclose
  cases hlt3 : Nat.blt (Nat.add (lenN (recipeCloseF cut stock hist (recipeStartF cut stock ws))) _) lower; rw [hlt3] at hclose; contradiction
  rw [hlt3] at hclose; dsimp only at hclose
  set replay := replayRecF cut (recipeCloseF cut stock hist (recipeStartF cut stock ws)) (revAccN hist []) stock
  cases hlt4 : Nat.blt (Nat.add (lenN replay) _) lower; rw [hlt4] at hclose; contradiction
  rw [hlt4] at hclose; dsimp only at hclose
  refine ⟨hm.1, hm.2, replay, replayRecF_builds cut _ _ stock, ?_, ?_⟩
  · rw [lenN_eq] at hlt4
    have hlt' : replay.length + (fuel + sl - flatCountF cut ws) < lower := Nat.blt_eq.mp hlt4
    have hsl' : flatSlack cut g1 g2 ≤ sl := hsl
    dsimp only; omega
  · rw [allN_eq, List.all_eq_true] at hclose
    intro w hw; have h := hclose w hw; rw [appN_eq, canonF_eq] at h; exact availBF_spec.mp h

theorem boundCloses2F_sound {mask g1 g2 fuel k : Nat} {ws : List Nat} {hist : List (Nat × Nat × Nat)} {b : Bound2}
    (sub : mask &&& b.1 = b.1) (hm : BoundMatch g1 g2 b) (hnd : ws.Nodup) (hk : k ≤ fuel)
    (hlow : LowerBin2 b.1 b.2.1 b.2.2.2.1 b.2.2.2.2 b.2.2.1)
    (hclose : boundCloses2F g1 g2 (fuel, ws, hist) b = true) (hlive : LiveBin2 mask g1 g2 k ws.toFinset) : False := by
  obtain ⟨cut, stock, lower, bg1, bg2⟩ := b
  obtain ⟨hg1, hg2, replay, hbuild1, hlt, hsup0⟩ := boundCloses2F_extract hm hclose
  dsimp only at sub hlow hg1 hg2 hbuild1 hlt hsup0
  have hsup : ∀ w ∈ ws.toFinset, Avail (replay ++ stock) (canon cut w) := fun w hw => hsup0 w (List.mem_toFinset.mp hw)
  obtain ⟨vs2, hlen2, hbuild2, hhit1, hhit2⟩ := maskedBuildBin2 sub hlive (replay ++ stock) hsup
  have hfc : flatCountF cut ws = (flatSet cut ws.toFinset).card := flatCountF_card cut hnd
  have hall := builds_append hbuild1 hbuild2
  have ha1 : Avail ((replay ++ vs2) ++ stock) bg1 := by
    rcases hg1 with rfl | heq; exact Or.inl rfl
    rw [← heq]; exact avail_weaken (fun w hw => by simp only [List.mem_append] at hw ⊢; tauto) hhit1
  have ha2 : Avail ((replay ++ vs2) ++ stock) bg2 := by
    rcases hg2 with rfl | heq; exact Or.inl rfl
    rw [← heq]; exact avail_weaken (fun w hw => by simp only [List.mem_append] at hw ⊢; tauto) hhit2
  have hge := hlow (replay ++ vs2) hall ha1 ha2
  rw [List.length_append] at hge; omega

theorem knownCloses2F_sound {mask g1 g2 fuel k : Nat} {ws : List Nat} {hist : List (Nat × Nat × Nat)} {bounds : List Bound2}
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1 ∧ BoundMatch g1 g2 b) (hnd : ws.Nodup) (hk : k ≤ fuel) (hkn : KnownBin2 bounds)
    (hclose : knownCloses2F g1 g2 bounds (fuel, ws, hist) = true) (hlive : LiveBin2 mask g1 g2 k ws.toFinset) : False := by
  induction bounds with
  | nil => exact Bool.noConfusion hclose
  | cons b bs ih =>
    change Bool.rec (knownCloses2F g1 g2 bs (fuel, ws, hist)) true (boundCloses2F g1 g2 (fuel, ws, hist) b) = true at hclose
    cases hb : boundCloses2F g1 g2 (fuel, ws, hist) b
    · rw [hb] at hclose; exact ih (fun c hc => hsub c (List.mem_cons_of_mem _ hc)) (fun c hc => hkn c (List.mem_cons_of_mem _ hc)) hclose
    · exact boundCloses2F_sound (hsub b List.mem_cons_self).1 (hsub b List.mem_cons_self).2 hnd hk (hkn b List.mem_cons_self) hb hlive

-- =========================================================================
-- Sorted Lists, Subset Words, Tree Blocks, & Unpacking
-- =========================================================================

def insertSortedF (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) l

theorem insertSortedF_mem {x w : Nat} {l : List Nat} : w ∈ insertSortedF x l ↔ w = x ∨ w ∈ l := by
  induction l with
  | nil => simp [insertSortedF]
  | cons y ys ih =>
    change w ∈ (Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) : List Nat) ↔ _
    cases Nat.ble x y
    · simp only [List.mem_cons, ih]; tauto
    · simp only [List.mem_cons]

theorem insertSortedF_nodup {x : Nat} {l : List Nat} (hx : x ∉ l) (nd : l.Nodup) : (insertSortedF x l).Nodup := by
  induction l with
  | nil => simp [insertSortedF]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp nd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change (Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) : List Nat).Nodup
    cases Nat.ble x y
    · refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hxs hnd.2⟩
      rcases insertSortedF_mem.mp hm with h | h; exact hxy h.symm; exact hnd.1 h
    · exact List.nodup_cons.mpr ⟨hx, nd⟩

def dropValF (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  Bool.rec l (List.rec [] (fun y _ ih => Bool.rec (y :: ih) ih (Nat.beq y x)) l) drop

theorem dropValF_mem {drop : Bool} {x w : Nat} {l : List Nat} :
    w ∈ dropValF drop x l ↔ w ∈ l ∧ (drop = true → w ≠ x) := by
  cases drop
  · simp [dropValF]
  · induction l with
    | nil => simp [dropValF]
    | cons y ys ih =>
      change w ∈ (Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) : List Nat) ↔ _
      cases hb : Nat.beq y x
      · have hne : y ≠ x := ne_of_beq_false hb
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro (rfl | ⟨hw, hwx⟩); exact ⟨Or.inl rfl, hne⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact Or.inl rfl; exact Or.inr ⟨hw, hwx⟩
      · have heq : y = x := Nat.eq_of_beq_eq_true hb; subst heq
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro ⟨hw, hwx⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact absurd rfl hwx; exact ⟨hw, hwx⟩

theorem dropValF_nodup {drop : Bool} {x : Nat} {l : List Nat} (nd : l.Nodup) : (dropValF drop x l).Nodup := by
  cases drop
  · exact nd
  · induction l with
    | nil => simp [dropValF]
    | cons y ys ih =>
      have hnd := List.nodup_cons.mp nd
      change (Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) : List Nat).Nodup
      cases Nat.beq y x
      · exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (dropValF_mem.mp hm).1, ih hnd.2⟩
      · exact ih hnd.2

theorem dropValF_toFinset (drop : Bool) (x : Nat) (l : List Nat) :
    (dropValF drop x l).toFinset = dropIf drop x l.toFinset := by
  ext w; simp only [List.mem_toFinset, dropValF_mem, dropIf]
  cases drop <;> simp [Finset.mem_erase, and_comm]

theorem list_len_child {x y z : Nat} {ws : List Nat} {keepA keepB : Bool}
    (nd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hxy : x ≠ y) (hz : z ∉ ws) :
    (insertSortedF z (dropValF (!keepA) x (dropValF (!keepB) y ws))).length =
      ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) := by
  have nd' : (insertSortedF z (dropValF (!keepA) x (dropValF (!keepB) y ws))).Nodup :=
    insertSortedF_nodup (fun hm => hz (dropValF_mem.mp (dropValF_mem.mp hm).1).1) (dropValF_nodup (dropValF_nodup nd))
  have h1 := List.toFinset_card_of_nodup nd'
  have h2 := List.toFinset_card_of_nodup nd
  have hset : (insertSortedF z (dropValF (!keepA) x (dropValF (!keepB) y ws))).toFinset =
      insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
    ext w; simp only [List.mem_toFinset, insertSortedF_mem, Finset.mem_insert, ← dropValF_toFinset]
  rw [hset] at h1
  have hz' : z ∉ dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset) :=
    fun hm => hz (List.mem_toFinset.mp (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm)))
  rw [Finset.card_insert_of_notMem hz'] at h1
  set T := dropIf (!keepB) y ws.toFinset
  have hxb : x ∈ T := by unfold T dropIf; split; exact Finset.mem_erase.mpr ⟨hxy, List.mem_toFinset.mpr hx⟩; exact List.mem_toFinset.mpr hx
  have hcb : T.card = ws.toFinset.card - (if keepB then 0 else 1) := by
    unfold T dropIf; cases keepB; have := Finset.card_erase_add_one (List.mem_toFinset.mpr hy); simp; omega; simp
  have hca : (dropIf (!keepA) x T).card = T.card - (if keepA then 0 else 1) := by
    unfold dropIf; cases keepA
    · have := Finset.card_erase_add_one hxb; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp
  have hlen2 : 2 ≤ ws.toFinset.card := by
    have hsub : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact List.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hy
    have := Finset.card_le_card hsub; rw [Finset.card_pair hxy] at this; omega
  rw [← h1, hca, hcb, h2]; cases keepA <;> cases keepB <;> simp <;> omega

def subsetWordsF (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (Nat.shiftRight b 1)
      Bool.rec rest (insertSortedF w rest) (Nat.beq (Nat.land b 1) 1)) stock) bits

theorem subsetWordsF_subset (stock : List Nat) (bits : Nat) :
    ∀ w ∈ subsetWordsF stock bits, w ∈ stock := by
  induction stock generalizing bits with
  | nil => intro w hw; simp [subsetWordsF] at hw
  | cons x xs ih =>
    intro w hw
    change w ∈ (Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) : List Nat) at hw
    cases hb : Nat.beq (Nat.land bits 1) 1
    · rw [hb] at hw; exact List.mem_cons_of_mem _ (ih _ w hw)
    · rw [hb] at hw; rcases insertSortedF_mem.mp hw with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ w hm)

theorem subsetWordsF_nodup {stock : List Nat} (nd : stock.Nodup) (bits : Nat) :
    (subsetWordsF stock bits).Nodup := by
  induction stock generalizing bits with
  | nil => simp [subsetWordsF]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    change (Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) : List Nat).Nodup
    cases Nat.beq (Nat.land bits 1) 1
    · exact ih hnd.2 _
    · exact insertSortedF_nodup (fun hm => hnd.1 (subsetWordsF_subset xs _ x hm)) (ih hnd.2 _)

theorem exists_subsetToken (stock : List Nat) (S : Finset Nat) :
    ∃ bits < 2 ^ stock.length, (subsetWordsF stock bits).toFinset = S ∩ stock.toFinset := by
  induction stock with
  | nil => exact ⟨0, by simp, by simp [subsetWordsF]⟩
  | cons x xs ih =>
    obtain ⟨b, hb, heq⟩ := ih
    by_cases hx : x ∈ S
    · refine ⟨2 * b + 1, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : Nat.shiftRight (2 * b + 1) 1 = b := by change (2 * b + 1) / 2 = b; omega
      have hmod : Nat.land (2 * b + 1) 1 = 1 := by change (2 * b + 1) &&& 1 = 1; rw [Nat.and_one_is_mod]; omega
      change (Bool.rec (subsetWordsF xs (Nat.shiftRight (2 * b + 1) 1))
        (insertSortedF x (subsetWordsF xs (Nat.shiftRight (2 * b + 1) 1))) (Nat.beq (Nat.land (2 * b + 1) 1) 1) : List Nat).toFinset = _
      rw [hdiv, hmod, Nat.beq_refl]; dsimp only
      ext w; simp only [List.mem_toFinset, insertSortedF_mem, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWordsF xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro (rfl | ⟨hs, hxs⟩); exact ⟨hx, Or.inl rfl⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hs, hxs⟩
    · refine ⟨2 * b, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : Nat.shiftRight (2 * b) 1 = b := by change (2 * b) / 2 = b; omega
      have hmod : Nat.land (2 * b) 1 = 0 := by change (2 * b) &&& 1 = 0; rw [Nat.and_one_is_mod]; omega
      change (Bool.rec (subsetWordsF xs (Nat.shiftRight (2 * b) 1))
        (insertSortedF x (subsetWordsF xs (Nat.shiftRight (2 * b) 1))) (Nat.beq (Nat.land (2 * b) 1) 1) : List Nat).toFinset = _
      rw [hdiv, hmod]
      change (subsetWordsF xs b).toFinset = _
      ext w; simp only [List.mem_toFinset, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWordsF xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro ⟨hs, hxs⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact absurd hs hx; exact ⟨hs, hxs⟩

def treeBlockF (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      Bool.rec true
        (let m := Nat.shiftRight (Nat.add a b) 1
         Bool.rec (Bool.rec false (next m b) (next a m)) (f a) (Nat.beq a m))
        (Nat.blt a b)) (Nat.add (Nat.sub hi lo) 1)) lo hi

theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  unfold treeBlockF at h
  suffices ∀ steps a b, b - a ≤ steps →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          Bool.rec true
            (let m := Nat.shiftRight (Nat.add x y) 1
             Bool.rec (Bool.rec false (next m y) (next x m)) (f x) (Nat.beq x m))
            (Nat.blt x y)) steps) a b = true →
      ∀ i, a ≤ i → i < b → f i = true by
    intro i h1 h2; exact this (hi - lo + 1) lo hi (by omega) h i h1 h2
  intro steps; induction steps with
  | zero => intro a b hba _ i h1 h2; omega
  | succ s ih =>
    intro a b hba h i h1 h2; dsimp only at h
    have hab : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
    rw [hab] at h; dsimp only at h
    have hdiv : Nat.shiftRight (Nat.add a b) 1 = (a + b) / 2 := by
      change (a + b) >>> 1 = (a + b) / 2; rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv] at h
    set m := (a + b) / 2
    by_cases ham : a = m
    · have hbm : Nat.beq a ((a + b) / 2) = true := Nat.beq_eq.mpr ham
      rw [hbm] at h; dsimp only at h
      have hia : i = a := by omega
      subst hia; exact h
    · have hbm : Nat.beq a ((a + b) / 2) = false := beq_false_ne ham
      rw [hbm] at h; dsimp only at h
      cases hl : (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) _ s) a m
      · rw [hl] at h; contradiction
      · rw [hl] at h; dsimp only at h
        by_cases him : i < m
        · exact ih a m (by omega) hl i h1 him
        · exact ih m b (by omega) h i (by omega) h2

theorem block_join {a m b : Nat} {f : Nat → Bool}
    (h1 : ∀ i, a ≤ i → i < m → f i = true)
    (h2 : ∀ i, m ≤ i → i < b → f i = true) :
    ∀ i, a ≤ i → i < b → f i = true := by
  intro i hi1 hi2; by_cases h : i < m; exact h1 i hi1 h; exact h2 i (by omega) hi2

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

theorem getElem_index_lt {l : List Nat} {x : Nat} (hx : x ∈ l) :
    ∃ i < l.length, l.getD i 0 = x := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
  exact ⟨i, hi, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]⟩

-- =========================================================================
-- Unified LowerBin2 DAG Checker (fast kernel)
-- =========================================================================

def childState2F (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := Nat.land token 3
  let op := Nat.land (Nat.shiftRight token 2) 3
  let b := Nat.land (Nat.shiftRight token 4) 15
  let a := Nat.shiftRight token 8
  Bool.rec
    (Bool.rec none
      (Bool.rec none
        (let x := getDN ws a; let y := getDN ws b; let z := binOpF mask op x y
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

theorem childState2F_wf {mask token : Nat} {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (nd : st.2.1.Nodup) (h : childState2F mask token st = some ch) : ch.1 < st.1 ∧ ch.2.1.Nodup := by
  obtain ⟨fuel, ws, hist⟩ := st
  unfold childState2F at h; dsimp only at h
  cases hf0 : Nat.beq fuel 0; swap; rw [hf0] at h; contradiction
  rw [hf0] at h; dsimp only at h
  cases hab : Nat.blt (Nat.shiftRight token 8) (Nat.land (Nat.shiftRight token 4) 15); rw [hab] at h; contradiction
  rw [hab] at h; dsimp only at h
  cases hbl : Nat.blt (Nat.land (Nat.shiftRight token 4) 15) (lenN ws); rw [hbl] at h; contradiction
  rw [hbl] at h; dsimp only at h
  set z := binOpF mask (Nat.land (Nat.shiftRight token 2) 3) (getDN ws (Nat.shiftRight token 8)) (getDN ws (Nat.land (Nat.shiftRight token 4) 15))
  cases hz0 : Nat.beq z 0; swap; rw [hz0] at h; contradiction
  rw [hz0] at h; dsimp only at h
  cases hzm : memN z ws; swap; rw [hzm] at h; contradiction
  rw [hzm] at h; dsimp only at h
  have heq := Option.some.inj h; subst ch
  have hfpos : fuel ≠ 0 := ne_of_beq_false hf0
  have hznm : z ∉ ws := fun hm => by rw [memN_eq, List.contains_iff_mem.mpr hm] at hzm; contradiction
  refine ⟨by dsimp; omega, insertSortedF_nodup (fun hm => hznm (dropValF_mem.mp (dropValF_mem.mp hm).1).1) (dropValF_nodup (dropValF_nodup nd))⟩

def dagTrace2F (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with | none => none | some st => childState2F mask token st)
        (Bool.rec none (some (fuel, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 1)) i

theorem dagTrace2F_nodup {mask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace2F mask stock fuel forest i = some st) : st.2.1.Nodup := by
  unfold dagTrace2F at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec (match prev (Nat.sub parent 1) with | none => none | some st => childState2F mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, [])) (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j = some s → s.2.1.Nodup from this (fuel + 1) i st h
  intro steps; induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    cases hp0 : Nat.beq (forest j).1 0
    · rw [hp0] at h; dsimp only at h
      cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec (match prev (Nat.sub parent 1) with | none => none | some st => childState2F mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, [])) (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) n) (Nat.sub (forest j).1 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact (childState2F_wf (ih _ _ hp) h).2
    · rw [hp0] at h; dsimp only at h
      cases ht : Nat.blt (forest j).2 (Nat.shiftLeft 1 (lenN stock))
      · rw [ht] at h; contradiction
      · rw [ht] at h; have e := Option.some.inj h; subst s; exact subsetWordsF_nodup nd _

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

def missCount2F (g1 g2 : Nat) (ws : List Nat) : Nat :=
  Nat.add (Bool.rec (Bool.rec 1 0 (memN g1 ws)) 0 (Nat.beq g1 0))
    (Bool.rec (Bool.rec (Bool.rec 1 0 (memN g2 ws)) 0 (Nat.beq g2 g1)) 0 (Nat.beq g2 0))

theorem missCount2F_eq (g1 g2 : Nat) (ws : List Nat) :
    missCount2F g1 g2 ws =
      (if g1 ≠ 0 ∧ g1 ∉ ws.toFinset then 1 else 0) +
      (if g2 ≠ 0 ∧ g2 ≠ g1 ∧ g2 ∉ ws.toFinset then 1 else 0) := by
  unfold missCount2F; congr 1
  · by_cases h1 : g1 = 0
    · simp [h1]
    · rw [beq_false_ne h1, memN_eq]; by_cases hm : g1 ∈ ws
      · simp [h1, hm, List.contains_iff_mem.mpr hm]
      · have hcf : ws.contains g1 = false := by cases h : ws.contains g1; rfl; exact absurd (List.contains_iff_mem.mp h) hm
        simp [h1, hm, hcf]
  · by_cases h2 : g2 = 0
    · simp [h2]
    · rw [beq_false_ne h2]; by_cases heq : g2 = g1
      · simp [h2, heq]
      · rw [beq_false_ne heq, memN_eq]; by_cases hm : g2 ∈ ws
        · simp [h2, heq, hm, List.contains_iff_mem.mpr hm]
        · have hcf : ws.contains g2 = false := by cases h : ws.contains g2; rfl; exact absurd (List.contains_iff_mem.mp h) hm
          simp [h2, heq, hm, hcf]

def dagLocal2F (mask g1 g2 : Nat) (bounds : List Bound2)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Bool.rec
    (Bool.rec
      (Bool.rec true
        (Bool.rec true
          (knownCloses2F g1 g2 bounds state)
          (Bool.rec (dagPart ws g2 (Nat.xor mask g2)) true (Nat.beq g2 0)))
        (Bool.rec (dagPart ws g1 (Nat.xor mask g1)) true (Nat.beq g1 0)))
      true (Nat.blt (Nat.add fuel (numGoals g1 g2)) (lenN ws)))
    true (Nat.blt fuel (missCount2F g1 g2 ws))

theorem dagLocal2F_open {mask g1 g2 : Nat} {bounds : List Bound2}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm1 : Masked mask g1) (hgm2 : Masked mask g2) (hknown : KnownBin2 bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1 ∧ BoundMatch g1 g2 b)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin2 mask g1 g2 k state.2.1.toFinset) :
    dagLocal2F mask g1 g2 bounds state = false := by
  obtain ⟨fuel, ws, hist⟩ := state; dsimp only at nd hk hlive
  unfold dagLocal2F; dsimp only
  have hm1 : Nat.blt fuel (missCount2F g1 g2 ws) = false := by
    have hm := liveBin2_missing_le hlive; rw [← missCount2F_eq] at hm
    cases h : Nat.blt fuel (missCount2F g1 g2 ws); rfl; have := Nat.blt_eq.mp h; omega
  have hm2 : Nat.blt (Nat.add fuel (numGoals g1 g2)) (lenN ws) = false := by
    have hc := liveBin2_card_le hlive; rw [List.toFinset_card_of_nodup nd] at hc; rw [lenN_eq]
    cases h : Nat.blt (fuel + numGoals g1 g2) ws.length; rfl; have := Nat.blt_eq.mp h; omega
  have hp1 : Bool.rec (dagPart ws g1 (Nat.xor mask g1)) true (Nat.beq g1 0) = true := by
    by_cases h0 : g1 = 0; simp [h0]
    rw [beq_false_ne h0]; exact dagPart_live2 (by unfold goalSet; simp [h0]) hgm1 hlive
  have hp2 : Bool.rec (dagPart ws g2 (Nat.xor mask g2)) true (Nat.beq g2 0) = true := by
    by_cases h0 : g2 = 0; simp [h0]
    rw [beq_false_ne h0]; exact dagPart_live2 (by unfold goalSet; simp [h0]) hgm2 hlive
  have hk0 : knownCloses2F g1 g2 bounds (fuel, ws, hist) = false := by
    cases h : knownCloses2F g1 g2 bounds (fuel, ws, hist); rfl
    exact False.elim (knownCloses2F_sound hsub nd hk hknown h hlive)
  rw [hm1, hm2, hp1, hp2, hk0]

def goalsHit2F (g1 g2 : Nat) (ws : List Nat) : Bool :=
  Bool.rec false (Bool.rec (memN g2 ws) true (Nat.beq g2 0)) (Bool.rec (memN g1 ws) true (Nat.beq g1 0))

def dagCheckChildren2F (mask g1 g2 : Nat) (bounds : List Bound2)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := lenN ws
  let ng := numGoals g1 g2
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
                          Bool.rec (dagLocal2F mask g1 g2 bounds ch) true (ref tok ch)))
                        true (Nat.blt (Nat.add (Nat.sub fuel 1) ng) newLen)))
                    true (memN z ws))
                  true (Nat.beq z 0))))))
        (Nat.blt n 17))
      true (Nat.beq fuel 0))
    false (goalsHit2F g1 g2 ws)

def dagCheckNode2F (mask g1 g2 : Nat) (bounds : List Bound2)
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren2F mask g1 g2 bounds (dagRefF count states links (Nat.add i 1)) st

def dagCheckRoots2F (mask g1 g2 : Nat) (bounds : List Bound2)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlockF 0 (Nat.shiftLeft 1 (lenN stock)) (fun token =>
    forceWs (subsetWordsF stock token) (fun ws =>
      let st := (fuel, ws, [])
      Bool.rec (dagLocal2F mask g1 g2 bounds st) true (ref token st)))

theorem dagAllNodes2F {mask g1 g2 fuel count : Nat} {stock : List Nat}
    {bounds : List Bound2} {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm1 : Masked mask g1) (hgm2 : Masked mask g2) (hknown : KnownBin2 bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1 ∧ BoundMatch g1 g2 b) (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode2F mask g1 g2 bounds count
      (dagTrace2F mask stock fuel forest) links i = true) :
    ∀ cap i st, i < count → dagTrace2F mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin2 mask g1 g2 k st.2.1.toFinset := by
  intro cap; induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st; dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace2F_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNode2F at hchk; rw [htr] at hchk
    unfold dagCheckChildren2F at hchk; dsimp only at hchk
    cases hhit : goalsHit2F g1 g2 ws; swap; rw [hhit] at hchk; contradiction
    rw [hhit] at hchk; dsimp only at hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hg1 : Bool.rec (memN g1 ws) true (Nat.beq g1 0) = true := by
        by_cases h0 : g1 = 0; simp [h0]
        rw [beq_false_ne h0, memN_eq, List.contains_iff_mem]
        exact List.mem_toFinset.mp (hS.symm ▸ (by unfold goalSet; simp [h0]))
      have hg2 : Bool.rec (memN g2 ws) true (Nat.beq g2 0) = true := by
        by_cases h0 : g2 = 0; simp [h0]
        rw [beq_false_ne h0, memN_eq, List.contains_iff_mem]
        exact List.mem_toFinset.mp (hS.symm ▸ (by unfold goalSet; simp [h0]))
      unfold goalsHit2F at hhit; rw [hg1, hg2] at hhit; contradiction
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_ne : rem ≠ 0 := by omega
      have hrem_pos : Nat.beq rem 0 = false := beq_false_ne hrem_ne
      rw [hrem_pos] at hchk; dsimp only at hchk
      cases hn17 : Nat.blt (lenN ws) 17; rw [hn17] at hchk; contradiction
      rw [hn17] at hchk; dsimp only at hchk
      have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
      have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
      obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
      obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
      have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
      have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
          ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
            ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
            ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
            binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
            LiveBin2 mask g1 g2 k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
              (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
        by_cases hlt : ia0 < ib0
        · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
            by simp only [hlt, ite_true]; exact hea0, by simp only [hlt, ite_true]; exact heb0,
            by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
        · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
          have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
              dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
            ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
          exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
            by simp only [hlt, ite_false]; exact heb0, by simp only [hlt, ite_false]; exact hea0,
            by rw [hea0, heb0, hopEq], by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
      set x := ws.getD a 0; set y := ws.getD b 0; set z := binOp mask op x y
      set keep := (if keepA then 1 else 0) + (if keepB then 2 else 0)
      have hkeep_lt : keep < 4 := by cases keepA <;> cases keepB <;> simp [keep]
      have hkA : Nat.beq (Nat.land keep 1) 1 = keepA := by cases keepA <;> cases keepB <;> decide
      have hkB : Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1 = keepB := by cases keepA <;> cases keepB <;> decide
      have hA := treeBlockF_at hchk (Nat.zero_le a) (by rw [lenN_eq]; exact ha_lt)
      have hB := treeBlockF_at hA (by omega : a + 1 ≤ b) (by rw [lenN_eq]; exact hb_lt)
      have hO := treeBlockF_at hB (Nat.zero_le op) hop_lt
      simp only [getDN_eq, binOpF_eq, forceW_eq] at hO
      have hznz : Nat.beq z 0 = false := beq_false_ne (hzeq.symm ▸ hz0)
      have hznm : memN z ws = false := by
        rw [memN_eq]; cases h : ws.contains z; rfl
        exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
      rw [hznz, hznm] at hO; dsimp only at hO
      have hKe := treeBlockF_at hO (Nat.zero_le keep) hkeep_lt
      simp only [hkA, hkB, lenN_eq, forceWs_eq] at hKe
      have hnotA : Bool.rec true false keepA = !keepA := by cases keepA <;> rfl
      have hnotB : Bool.rec true false keepB = !keepB := by cases keepB <;> rfl
      have hiteA : (Bool.rec 0 1 keepA : Nat) = if keepA then 1 else 0 := by cases keepA <;> rfl
      have hiteB : (Bool.rec 0 1 keepB : Nat) = if keepB then 1 else 0 := by cases keepB <;> rfl
      rw [hnotA, hnotB, hiteA, hiteB] at hKe
      set ws' := insertSortedF z (dropValF (!keepA) x (dropValF (!keepB) y ws))
      have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
      have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
      have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
      have hzNotW : z ∉ ws := fun hm => by rw [memN_eq, List.contains_iff_mem.mpr hm] at hznm; contradiction
      have hnd' : ws'.Nodup := insertSortedF_nodup (fun hm => hzNotW (dropValF_mem.mp (dropValF_mem.mp hm).1).1) (dropValF_nodup (dropValF_nodup nd))
      have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
        ext w; simp only [ws', List.mem_toFinset, insertSortedF_mem, Finset.mem_insert, ← dropValF_toFinset]
      have hlive' : LiveBin2 mask g1 g2 k' ws'.toFinset := by rwa [hset']
      have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
      have hcard' : ws'.length ≤ rem - 1 + numGoals g1 g2 := by
        have := liveBin2_card_le hlive'; rw [List.toFinset_card_of_nodup hnd'] at this; omega
      have hwide : Nat.blt (Nat.add (Nat.sub rem 1) (numGoals g1 g2))
          (Nat.add (Nat.add (Nat.sub ws.length 1) (if keepA then 1 else 0)) (if keepB then 1 else 0)) = false := by
        change Nat.blt (rem - 1 + numGoals g1 g2) (ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0)) = false
        rw [← hlen']; cases h : Nat.blt (rem - 1 + numGoals g1 g2) ws'.length; rfl; have := Nat.blt_eq.mp h; omega
      rw [hwide] at hKe; dsimp only at hKe
      set tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) op) 2) keep
      cases href : dagRefF count (dagTrace2F mask stock fuel forest) links (Nat.add i 1) tok (Nat.sub rem 1, ws', (z, x, y) :: hist)
      · rw [href] at hKe; dsimp only at hKe
        have hopen := dagLocal2F_open (state := (Nat.sub rem 1, ws', (z, x, y) :: hist)) hgm1 hgm2 hknown hsub hnd' (k := k') (show k' ≤ Nat.sub rem 1 by change k' ≤ rem - 1; omega) hlive'
        rw [hopen] at hKe; contradiction
      · unfold dagRefF at href
        cases hlk : links (Nat.add i 1) tok with
        | none => rw [hlk] at href; contradiction
        | some dest =>
          rw [hlk] at href; dsimp only at href
          cases hdest : Nat.blt dest count; rw [hdest] at href; contradiction
          rw [hdest] at href; dsimp only at href
          cases htr2 : dagTrace2F mask stock fuel forest dest with
          | none => rw [htr2] at href; contradiction
          | some saved =>
            rw [htr2] at href; dsimp only at href
            cases hfEq : Nat.beq saved.1 (Nat.sub rem 1); rw [hfEq] at href; contradiction
            rw [hfEq] at href; dsimp only at href
            rw [eqListN_eq, beq_iff_eq] at href
            exact ih (rem - 1) (by omega) dest saved (Nat.blt_eq.mp hdest) htr2 (Nat.eq_of_beq_eq_true hfEq) k' (by omega) (href ▸ hlive')

theorem lowerDag2F {mask g1 g2 fuel count : Nat} {stock : List Nat}
    {bounds : List Bound2} {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm1 : Masked mask g1) (hgm2 : Masked mask g2)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true) (snd : stock.Nodup)
    (hknown : KnownBin2 bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1 ∧ BoundMatch g1 g2 b)
    (hroots : dagCheckRoots2F mask g1 g2 bounds
      (dagRefF count (dagTrace2F mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode2F mask g1 g2 bounds count
      (dagTrace2F mask stock fuel forest) links i = true) :
    LowerBin2 mask stock g1 g2 (fuel + 1) := by
  intro vs hbuild hhit1 hhit2
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw => Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin2 hcs' hbuild hhit1 hhit2
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hchk := treeBlockF_at hroots (Nat.zero_le tok) (by rw [hpow]; exact htok)
  simp only [forceWs_eq] at hchk
  have hnd : (subsetWordsF stock tok).Nodup := subsetWordsF_nodup snd tok
  have hlive' : LiveBin2 mask g1 g2 k (subsetWordsF stock tok).toFinset := by rwa [hteq]
  cases href : dagRefF count (dagTrace2F mask stock fuel forest) links 0 tok (fuel, subsetWordsF stock tok, [])
  · rw [href] at hchk; dsimp only at hchk
    have hopen := dagLocal2F_open (state := (fuel, subsetWordsF stock tok, [])) hgm1 hgm2 hknown hsub hnd (k := k) (by omega) hlive'
    rw [hopen] at hchk; contradiction
  · unfold dagRefF at href
    cases hlk : links 0 tok with
    | none => rw [hlk] at href; contradiction
    | some dest =>
      rw [hlk] at href; dsimp only at href
      cases hdest : Nat.blt dest count; rw [hdest] at href; contradiction
      rw [hdest] at href; dsimp only at href
      cases htr : dagTrace2F mask stock fuel forest dest with
      | none => rw [htr] at href; contradiction
      | some saved =>
        rw [htr] at href; dsimp only at href
        cases hfEq : Nat.beq saved.1 fuel; rw [hfEq] at href; contradiction
        rw [hfEq] at href; dsimp only at href
        rw [eqListN_eq, beq_iff_eq] at href
        exact dagAllNodes2F hgm1 hgm2 hknown hsub snd hnodes fuel dest saved (Nat.blt_eq.mp hdest) htr (Nat.eq_of_beq_eq_true hfEq) k (by omega) (href ▸ hlive')

-- =========================================================================
-- 1-NOT Engine (Live1Not, maskedBuild1Not, lowerDag1NF)
-- =========================================================================

def monoOp (op a b : Nat) : Nat := Bool.rec (Nat.lor a b) (Nat.land a b) (Nat.beq op 0)

theorem monoOp_comm (op a b : Nat) : monoOp op a b = monoOp op b a := by
  unfold monoOp; cases Nat.beq op 0 <;> apply Nat.eq_of_testBit_eq <;> intro i
  · simp [Nat.testBit_or, Bool.or_comm]
  · simp [Nat.testBit_and, Bool.and_comm]

theorem monoOp_masked {mask op a b : Nat} (ha : Masked mask a) (hb : Masked mask b) : Masked mask (monoOp op a b) := by
  unfold monoOp; cases Nat.beq op 0; exact masked_or ha hb; exact masked_and ha hb

inductive Live1Not (fullMask T1 T2 : Nat) : Bool → Nat → Finset Nat → Prop
  | done : Live1Not fullMask T1 T2 true 0 ({T1, T2} : Finset Nat)
  | flip {k : Nat} {S : Finset Nat} (hnt : (fullMask ^^^ T1) ∈ S) (htnot : T1 ∉ S) (keep : Bool) :
      Live1Not fullMask T1 T2 true k (insert T1 (dropIf (!keep) (fullMask ^^^ T1) S)) →
      Live1Not fullMask T1 T2 false k S
  | step {fl : Bool} {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
      (ha0 : a ≠ 0) (haf : a ≠ fullMask) (hb0 : b ≠ 0) (hbf : b ≠ fullMask) (hop : op < 2)
      (hz0 : monoOp op a b ≠ 0) (hzf : monoOp op a b ≠ fullMask) (hf : monoOp op a b ∉ S)
      (keepA keepB : Bool) :
      Live1Not fullMask T1 T2 fl k (insert (monoOp op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      Live1Not fullMask T1 T2 fl (k + 1) S

theorem live1Not_not_const {fullMask T1 T2 : Nat} {fl : Bool} {k : Nat} {S : Finset Nat}
    (h10 : T1 ≠ 0) (h1f : T1 ≠ fullMask) (h20 : T2 ≠ 0) (h2f : T2 ≠ fullMask)
    (h : Live1Not fullMask T1 T2 fl k S) : 0 ∉ S ∧ fullMask ∉ S := by
  have hnt0 : fullMask ^^^ T1 ≠ 0 := by
    intro e; apply h1f; have := congrArg (fun x => fullMask ^^^ x) e; rw [xor_cancel_left] at this; simpa using this
  have hntf : fullMask ^^^ T1 ≠ fullMask := by
    intro e; apply h10; have := congrArg (fun x => fullMask ^^^ x) e; rw [xor_cancel_left] at this; simpa using this
  induction h with
  | done => exact ⟨by simp [h10.symm, h20.symm], by simp [h1f.symm, h2f.symm]⟩
  | @flip k S hnt htnot keep _ ih =>
    constructor
    · intro h0; apply ih.1; apply Finset.mem_insert_of_mem; unfold dropIf; split
      exact Finset.mem_erase.mpr ⟨hnt0.symm, h0⟩; exact h0
    · intro hf; apply ih.2; apply Finset.mem_insert_of_mem; unfold dropIf; split
      exact Finset.mem_erase.mpr ⟨hntf.symm, hf⟩; exact hf
  | @step fl k S a b op ha hb hab ha0 haf hb0 hbf hop hz0 hzf hf keepA keepB _ ih =>
    constructor
    · intro h0; apply ih.1; apply Finset.mem_insert_of_mem; unfold dropIf; split
      · apply Finset.mem_erase.mpr ⟨ha0.symm, ?_⟩; split; exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩; exact h0
      · split; exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩; exact h0
    · intro hfS; apply ih.2; apply Finset.mem_insert_of_mem; unfold dropIf; split
      · apply Finset.mem_erase.mpr ⟨haf.symm, ?_⟩; split; exact Finset.mem_erase.mpr ⟨hbf.symm, hfS⟩; exact hfS
      · split; exact Finset.mem_erase.mpr ⟨hbf.symm, hfS⟩; exact hfS

theorem live1Not_card_le {fullMask T1 T2 : Nat} {fl : Bool} {k : Nat} {S : Finset Nat}
    (h : Live1Not fullMask T1 T2 fl k S) : S.card ≤ k + 2 := by
  induction h with
  | done => exact le_trans (Finset.card_insert_le _ _) (by simp)
  | @flip k S hnt htnot keep _ ih =>
    set S1 := dropIf (!keep) (fullMask ^^^ T1) S
    have ht1 : T1 ∉ S1 := fun hm => htnot (dropIf_subset _ _ _ hm)
    have hcard : (insert T1 S1).card = S1.card + 1 := Finset.card_insert_of_notMem ht1
    have h1 : S.card ≤ S1.card + 1 := dropIf_card_le (!keep) (fullMask ^^^ T1) S
    change (insert T1 S1).card ≤ k + 2 at ih
    omega
  | @step fl k S a b op ha hb hab _ _ _ _ hop hz0 hzf hf keepA keepB _ ih =>
    set z := monoOp op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm => hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega

theorem live1Not_missing_le {fullMask T1 T2 : Nat} {fl : Bool} {k : Nat} {S : Finset Nat}
    (hne12 : T1 ≠ T2) (hntne1 : (fullMask ^^^ T1) ≠ T1) (hntne2 : (fullMask ^^^ T1) ≠ T2)
    (h : Live1Not fullMask T1 T2 fl k S) :
    (if fl = false ∧ (fullMask ^^^ T1) ∉ S then 1 else 0) + (if T2 ∉ S then 1 else 0) ≤ k := by
  induction h with
  | done => simp
  | @flip k S hnt htnot keep _ ih =>
    set S' := insert T1 (dropIf (!keep) (fullMask ^^^ T1) S)
    have h2 : T2 ∉ S → T2 ∉ S' := fun h2n hm => by
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hne12 rfl
      · exact h2n (dropIf_subset _ _ _ hm)
    by_cases h2n : T2 ∉ S
    · have := h2 h2n; simp [hnt, h2n, this] at ih ⊢; omega
    · simp [hnt, h2n]
  | @step fl k S a b op ha hb hab _ _ _ _ hop hz0 hzf hf keepA keepB _ ih =>
    set z := monoOp op a b
    set S' := insert z (dropIf (!keepA) a (dropIf (!keepB) b S))
    have hsub : ∀ w, w ∉ S → w ≠ z → w ∉ S' := by
      intro w hw hne hm; rcases Finset.mem_insert.mp hm with rfl | hm; exact hne rfl
      exact hw (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have hA : (if fl = false ∧ (fullMask ^^^ T1) ∉ S then 1 else 0) + (if T2 ∉ S then 1 else 0) ≤
        (if fl = false ∧ (fullMask ^^^ T1) ∉ S' then 1 else 0) + (if T2 ∉ S' then 1 else 0) + 1 := by
      by_cases h1 : fl = false ∧ (fullMask ^^^ T1) ∉ S <;> by_cases h2 : T2 ∉ S
      · rw [if_pos h1, if_pos h2]
        by_cases e1 : (fullMask ^^^ T1) = z
        · have hm2 : T2 ∉ S' := hsub T2 h2 (fun h => hntne2 (e1.trans h.symm))
          rw [if_pos hm2]; omega
        · have h1' : fl = false ∧ (fullMask ^^^ T1) ∉ S' := ⟨h1.1, hsub (fullMask ^^^ T1) h1.2 e1⟩
          rw [if_pos h1']; omega
      · rw [if_pos h1, if_neg h2]; omega
      · rw [if_neg h1, if_pos h2]; omega
      · rw [if_neg h1, if_neg h2]; omega
    change (if fl = false ∧ (fullMask ^^^ T1) ∉ S' then 1 else 0) + (if T2 ∉ S' then 1 else 0) ≤ k at ih
    omega

theorem live1Not_mono {fullMask T1 T2 p n : Nat} {fl : Bool} {k : Nat} {S : Finset Nat}
    (hfl : fl = false) (h : Live1Not fullMask T1 T2 fl k S)
    (himp : ∀ w ∈ S, w.testBit p = true → w.testBit n = true) :
    (fullMask ^^^ T1).testBit p = true → (fullMask ^^^ T1).testBit n = true := by
  induction h with
  | done => cases hfl
  | @flip k S hnt _ _ _ _ => exact himp _ hnt
  | @step fl' k S a b op ha hb hab _ _ _ _ hop _ _ _ keepA keepB _ ih =>
    apply ih hfl; intro w hw hwp; rcases Finset.mem_insert.mp hw with rfl | hw
    · cases hop0 : Nat.beq op 0
      · simp only [monoOp, hop0] at hwp ⊢
        change (a ||| b).testBit p = true at hwp; change (a ||| b).testBit n = true
        simp only [Nat.testBit_or, Bool.or_eq_true] at hwp ⊢
        rcases hwp with h1 | h2; exact Or.inl (himp a ha h1); exact Or.inr (himp b hb h2)
      · simp only [monoOp, hop0] at hwp ⊢
        change (a &&& b).testBit p = true at hwp; change (a &&& b).testBit n = true
        simp only [Nat.testBit_and, Bool.and_eq_true] at hwp ⊢
        exact ⟨himp a ha hwp.1, himp b hb hwp.2⟩
    · exact himp w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw)) hwp

theorem live1Not_agrees {fullMask T1 T2 p n : Nat} {fl : Bool} {k : Nat} {S : Finset Nat}
    (hp : fullMask.testBit p = true) (hn : fullMask.testBit n = true)
    (h : Live1Not fullMask T1 T2 fl k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    T2.testBit p = T2.testBit n := by
  induction h with
  | done => exact hag T2 (by simp)
  | @flip k S hnt _ _ _ ih =>
    apply ih; intro w hw; rcases Finset.mem_insert.mp hw with hwT | hw
    · rw [hwT]
      have e := hag (fullMask ^^^ T1) hnt
      simp only [Nat.testBit_xor, hp, hn] at e
      cases h1 : T1.testBit p <;> cases h2 : T1.testBit n <;> simp_all
    · exact hag w (dropIf_subset _ _ _ hw)
  | @step fl' k S a b op ha hb hab _ _ _ _ hop _ _ _ keepA keepB _ ih =>
    apply ih; intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha; have eb := hag b hb
      cases hop0 : Nat.beq op 0
      · simp only [monoOp, hop0]; change (a ||| b).testBit p = (a ||| b).testBit n; simp [Nat.testBit_or, ea, eb]
      · simp only [monoOp, hop0]; change (a &&& b).testBit p = (a &&& b).testBit n; simp [Nat.testBit_and, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

theorem monoPart_live1Not {fullMask T1 T2 k : Nat} {ws : List Nat}
    (hgm1 : Masked fullMask T1) (hlive : Live1Not fullMask T1 T2 false k ws.toFinset) :
    monoPart ws (fullMask ^^^ T1) T1 = true := by
  by_contra hf
  have hfalse : monoPart ws (fullMask ^^^ T1) T1 = false := by cases h : monoPart ws (fullMask ^^^ T1) T1 <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := monoPart_sound hfalse
  have hnm : fullMask.testBit n = true := by
    have e := congrArg (fun x => x.testBit n) hgm1; simp only [Nat.testBit_and, hn, Bool.true_and] at e; exact e
  have hres := live1Not_mono rfl hlive (fun w hw => ag w (List.mem_toFinset.mp hw)) hp
  rw [Nat.testBit_xor, hnm, hn] at hres; exact Bool.noConfusion hres

theorem dagPart_live1Not {fullMask T1 T2 k : Nat} {ws : List Nat}
    (hgm2 : Masked fullMask T2) (hlive : Live1Not fullMask T1 T2 false k ws.toFinset) :
    dagPart ws T2 (fullMask ^^^ T2) = true := by
  by_contra hf
  have hfalse : dagPart ws T2 (fullMask ^^^ T2) = false := by cases h : dagPart ws T2 (fullMask ^^^ T2) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : fullMask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm2; simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : fullMask.testBit n = true ∧ T2.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : T2.testBit n = true → fullMask.testBit n = true := by
      intro hg'; have e := congrArg (fun x => x.testBit n) hgm2; simp only [Nat.testBit_and, hg', Bool.true_and] at e; exact e
    cases hm : fullMask.testBit n <;> cases hg' : T2.testBit n <;> simp_all
  have eq := live1Not_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw))
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq

theorem maskedBuild1Not {fullMask cut T1 T2 : Nat} {fl : Bool} {k : Nat} {S : Finset Nat}
    (sub : fullMask &&& cut = cut)
    (hcg1 : canon fullMask T1 ≠ 0) (hcg2 : canon fullMask T2 ≠ 0)
    (h : Live1Not fullMask T1 T2 fl k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k + flatSlack cut (canon fullMask T1) (canon fullMask T2) ∧
        BuildsBin cut bank vs ∧
        Avail (vs ++ bank) (canon cut (canon fullMask T1)) ∧
        Avail (vs ++ bank) (canon cut (canon fullMask T2)) := by
  have hc1 : canon cut (canon fullMask T1) = canon cut T1 := canon_submask_any sub
  have hc2 : canon cut (canon fullMask T2) = canon cut T2 := canon_submask_any sub
  induction h with
  | done =>
    intro bank hsup
    rw [hc1, hc2]
    have hfl : (flatSet cut ({T1, T2} : Finset Nat)).card ≤ flatSlack cut (canon fullMask T1) (canon fullMask T2) := by
      have h1 : (flatSet cut ({T1, T2} : Finset Nat)).card ≤
          (if canon cut T1 = 0 then 1 else 0) + (if canon cut T2 = 0 then 1 else 0) := by
        unfold flatSet
        have : ({T1, T2} : Finset Nat) = {T1} ∪ {T2} := by ext x; simp
        rw [this, Finset.filter_union]
        have hu := Finset.card_union_le
          (({T1} : Finset Nat).filter (fun w => Nat.beq (canon cut w) 0))
          (({T2} : Finset Nat).filter (fun w => Nat.beq (canon cut w) 0))
        have ha : (({T1} : Finset Nat).filter (fun w => Nat.beq (canon cut w) 0)).card ≤ if canon cut T1 = 0 then 1 else 0 := by
          by_cases h : canon cut T1 = 0
          · rw [if_pos h]; exact le_trans (Finset.card_filter_le _ _) (by simp)
          · simp [h, Nat.beq_eq]
        have hb : (({T2} : Finset Nat).filter (fun w => Nat.beq (canon cut w) 0)).card ≤ if canon cut T2 = 0 then 1 else 0 := by
          by_cases h : canon cut T2 = 0
          · rw [if_pos h]; exact le_trans (Finset.card_filter_le _ _) (by simp)
          · simp [h, Nat.beq_eq]
        omega
      unfold flatSlack; rw [flatBitF_eq, flatBitF_eq, hc1, hc2]
      simp only [hcg1, hcg2, ne_eq, not_false_eq_true, true_and]; exact h1
    exact ⟨[], by simpa using hfl, trivial, hsup T1 (by simp), hsup T2 (by simp)⟩
  | @flip k S hnt htnot keep _ ih =>
    intro bank hsup
    set S1 := dropIf (!keep) (fullMask ^^^ T1) S
    set S' := insert T1 S1
    have hceq : canon cut (fullMask ^^^ T1) = canon cut T1 := canon_sub_xor sub
    have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · rw [← hceq]; exact hsup _ hnt
      · exact hsup w (dropIf_subset _ _ _ hw)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut (fullMask ^^^ T1) = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have ht1 : T1 ∉ S1 := fun hm => htnot (dropIf_subset _ _ _ hm)
    have hfl2 : (flatSet cut S').card = if canon cut T1 = 0 then (flatSet cut S1).card + 1 else (flatSet cut S1).card :=
      flatSet_insert_notMem ht1
    have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by rw [hceq] at hfl1; split at hfl2 <;> simp_all <;> omega
    obtain ⟨vs, hlen, hbd, h1, h2⟩ := ih bank hsup'
    exact ⟨vs, by omega, hbd, h1, h2⟩
  | @step fl k S a b op ha hb hab _ _ _ _ hop _ _ hf keepA keepB _ ih =>
    intro bank hsup
    set z := monoOp op a b
    set S1 := dropIf (!keepB) b S
    set S2 := dropIf (!keepA) a S1
    set S' := insert z S2
    have hS2sub : S2 ⊆ S := Finset.Subset.trans (dropIf_subset _ _ _) (dropIf_subset _ _ _)
    have hzNotS2 : z ∉ S2 := fun hm => hf (hS2sub hm)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut b = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have hfl2 : (flatSet cut S1).card ≤ (flatSet cut S2).card + (if canon cut a = 0 then 1 else 0) := by
      unfold S2 dropIf; split; exact flatSet_erase; omega
    have hfl3 : (flatSet cut S').card = if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz : canon cut z = 0 ∨ canon cut z = canon cut a ∨ canon cut z = canon cut b ∨
        ∃ op' < 4, canon cut z = binOp cut op' (canon cut a) (canon cut b) := by
      unfold z monoOp; cases Nat.beq op 0; exact canon_or_in_binOp cut a b; exact canon_and_in_binOp cut a b
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h; rcases binOp_zero_left cut op' 0 with h0 | h0; exact h.trans h0; exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw; exact Or.inl hfz; exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, h1, h2⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, h1, h2⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h; rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'; exact Or.inl h0; rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, h1, h2⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, h1, h2⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h; rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'; exact Or.inl h0; rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, h1, h2⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, h1, h2⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw; exact Or.inl h0; exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, h1, h2⟩ := ih bank hsup'; exact ⟨vs, by omega, hbd, h1, h2⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw; rw [ha']; exact hsup a ha; exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, h1, h2⟩ := ih bank hsup'; exact ⟨vs, by omega, hbd, h1, h2⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw; rw [hb']; exact hsup b hb; exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, h1, h2⟩ := ih bank hsup'; exact ⟨vs, by omega, hbd, h1, h2⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inr List.mem_cons_self
            · exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, h1, h2⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩,
            avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) h1,
            avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) h2⟩

theorem boundCloses2F_sound_1N {fullMask T1 T2 fuel k : Nat} {ws : List Nat} {hist : List (Nat × Nat × Nat)} {b : Bound2}
    (sub : fullMask &&& b.1 = b.1) (hm : BoundMatch (canon fullMask T1) (canon fullMask T2) b) (hnd : ws.Nodup) (hk : k ≤ fuel)
    (hcg1 : canon fullMask T1 ≠ 0) (hcg2 : canon fullMask T2 ≠ 0)
    (hlow : LowerBin2 b.1 b.2.1 b.2.2.2.1 b.2.2.2.2 b.2.2.1)
    (hclose : boundCloses2F (canon fullMask T1) (canon fullMask T2) (fuel, ws, hist) b = true)
    (hlive : Live1Not fullMask T1 T2 false k ws.toFinset) : False := by
  obtain ⟨cut, stock, lower, bg1, bg2⟩ := b
  obtain ⟨hg1, hg2, replay, hbuild1, hlt, hsup0⟩ := boundCloses2F_extract hm hclose
  dsimp only at sub hlow hg1 hg2 hbuild1 hlt hsup0
  have hsup : ∀ w ∈ ws.toFinset, Avail (replay ++ stock) (canon cut w) := fun w hw => hsup0 w (List.mem_toFinset.mp hw)
  obtain ⟨vs2, hlen2, hbuild2, hhit1, hhit2⟩ := maskedBuild1Not sub hcg1 hcg2 hlive (replay ++ stock) hsup
  have hfc : flatCountF cut ws = (flatSet cut ws.toFinset).card := flatCountF_card cut hnd
  have hall := builds_append hbuild1 hbuild2
  have ha1 : Avail ((replay ++ vs2) ++ stock) bg1 := by
    rcases hg1 with rfl | heq; exact Or.inl rfl
    rw [← heq]; exact avail_weaken (fun w hw => by simp only [List.mem_append] at hw ⊢; tauto) hhit1
  have ha2 : Avail ((replay ++ vs2) ++ stock) bg2 := by
    rcases hg2 with rfl | heq; exact Or.inl rfl
    rw [← heq]; exact avail_weaken (fun w hw => by simp only [List.mem_append] at hw ⊢; tauto) hhit2
  have hge := hlow (replay ++ vs2) hall ha1 ha2
  rw [List.length_append] at hge; omega

theorem knownCloses2F_sound_1N {fullMask T1 T2 fuel k : Nat} {ws : List Nat} {hist : List (Nat × Nat × Nat)} {bounds : List Bound2}
    (hsub : ∀ b ∈ bounds, fullMask &&& b.1 = b.1 ∧ BoundMatch (canon fullMask T1) (canon fullMask T2) b) (hnd : ws.Nodup) (hk : k ≤ fuel)
    (hcg1 : canon fullMask T1 ≠ 0) (hcg2 : canon fullMask T2 ≠ 0) (hkn : KnownBin2 bounds)
    (hclose : knownCloses2F (canon fullMask T1) (canon fullMask T2) bounds (fuel, ws, hist) = true)
    (hlive : Live1Not fullMask T1 T2 false k ws.toFinset) : False := by
  induction bounds with
  | nil => exact Bool.noConfusion hclose
  | cons b bs ih =>
    change Bool.rec (knownCloses2F (canon fullMask T1) (canon fullMask T2) bs (fuel, ws, hist)) true
      (boundCloses2F (canon fullMask T1) (canon fullMask T2) (fuel, ws, hist) b) = true at hclose
    cases hb : boundCloses2F (canon fullMask T1) (canon fullMask T2) (fuel, ws, hist) b
    · rw [hb] at hclose
      exact ih (fun c hc => hsub c (List.mem_cons_of_mem _ hc)) (fun c hc => hkn c (List.mem_cons_of_mem _ hc)) hclose
    · exact boundCloses2F_sound_1N (hsub b List.mem_cons_self).1 (hsub b List.mem_cons_self).2 hnd hk hcg1 hcg2 (hkn b List.mem_cons_self) hb hlive

def childState1NF (fullMask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := Nat.land token 3
  let op := Nat.land (Nat.shiftRight token 2) 1
  let b := Nat.land (Nat.shiftRight token 3) 15
  let a := Nat.shiftRight token 7
  Bool.rec
    (Bool.rec none
      (Bool.rec none
        (let x := getDN ws a; let y := getDN ws b; let z := monoOp op x y
         Bool.rec
           (Bool.rec
             (Bool.rec
               (let keepA := Nat.beq (Nat.land keep 1) 1
                let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
                let rest := dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws)
                some (Nat.sub fuel 1, insertSortedF z rest, (z, x, y) :: hist))
               none (memN z ws))
             none (Nat.beq z fullMask))
           none (Nat.beq z 0))
        (Nat.blt b (lenN ws)))
      (Nat.blt a b))
    none (Nat.beq fuel 0)

theorem childState1NF_wf {fullMask token : Nat} {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (nd : st.2.1.Nodup) (h : childState1NF fullMask token st = some ch) : ch.1 < st.1 ∧ ch.2.1.Nodup := by
  obtain ⟨fuel, ws, hist⟩ := st
  unfold childState1NF at h; dsimp only at h
  cases hf0 : Nat.beq fuel 0; swap; rw [hf0] at h; contradiction
  rw [hf0] at h; dsimp only at h
  cases hab : Nat.blt (Nat.shiftRight token 7) (Nat.land (Nat.shiftRight token 3) 15); rw [hab] at h; contradiction
  rw [hab] at h; dsimp only at h
  cases hbl : Nat.blt (Nat.land (Nat.shiftRight token 3) 15) (lenN ws); rw [hbl] at h; contradiction
  rw [hbl] at h; dsimp only at h
  set z := monoOp (Nat.land (Nat.shiftRight token 2) 1) (getDN ws (Nat.shiftRight token 7)) (getDN ws (Nat.land (Nat.shiftRight token 3) 15))
  cases hz0 : Nat.beq z 0; swap; rw [hz0] at h; contradiction
  rw [hz0] at h; dsimp only at h
  cases hzf : Nat.beq z fullMask; swap; rw [hzf] at h; contradiction
  rw [hzf] at h; dsimp only at h
  cases hzm : memN z ws; swap; rw [hzm] at h; contradiction
  rw [hzm] at h; dsimp only at h
  have heq := Option.some.inj h; subst ch
  have hfpos : fuel ≠ 0 := ne_of_beq_false hf0
  have hznm : z ∉ ws := fun hm => by rw [memN_eq, List.contains_iff_mem.mpr hm] at hzm; contradiction
  refine ⟨by dsimp; omega, insertSortedF_nodup (fun hm => hznm (dropValF_mem.mp (dropValF_mem.mp hm).1).1) (dropValF_nodup (dropValF_nodup nd))⟩

def dagTrace1NF (fullMask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with | none => none | some st => childState1NF fullMask token st)
        (Bool.rec none (some (fuel, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 1)) i

theorem dagTrace1NF_nodup {fullMask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace1NF fullMask stock fuel forest i = some st) : st.2.1.Nodup := by
  unfold dagTrace1NF at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec (match prev (Nat.sub parent 1) with | none => none | some st => childState1NF fullMask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, [])) (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j = some s → s.2.1.Nodup from this (fuel + 1) i st h
  intro steps; induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    cases hp0 : Nat.beq (forest j).1 0
    · rw [hp0] at h; dsimp only at h
      cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec (match prev (Nat.sub parent 1) with | none => none | some st => childState1NF fullMask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, [])) (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) n) (Nat.sub (forest j).1 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact (childState1NF_wf (ih _ _ hp) h).2
    · rw [hp0] at h; dsimp only at h
      cases ht : Nat.blt (forest j).2 (Nat.shiftLeft 1 (lenN stock))
      · rw [ht] at h; contradiction
      · rw [ht] at h; have e := Option.some.inj h; subst s; exact subsetWordsF_nodup nd _

def missCount1NF (nt1 t2 : Nat) (ws : List Nat) : Nat :=
  Nat.add (Bool.rec 1 0 (memN nt1 ws)) (Bool.rec 1 0 (memN t2 ws))

theorem missCount1NF_eq (nt1 t2 : Nat) (ws : List Nat) :
    missCount1NF nt1 t2 ws = (if nt1 ∉ ws.toFinset then 1 else 0) + (if t2 ∉ ws.toFinset then 1 else 0) := by
  unfold missCount1NF; congr 1
  · rw [memN_eq]; by_cases hm : nt1 ∈ ws
    · simp [hm, List.contains_iff_mem.mpr hm]
    · have hcf : ws.contains nt1 = false := by cases h : ws.contains nt1; rfl; exact absurd (List.contains_iff_mem.mp h) hm
      simp [hm, hcf]
  · rw [memN_eq]; by_cases hm : t2 ∈ ws
    · simp [hm, List.contains_iff_mem.mpr hm]
    · have hcf : ws.contains t2 = false := by cases h : ws.contains t2; rfl; exact absurd (List.contains_iff_mem.mp h) hm
      simp [hm, hcf]

def dagLocal1NF (fullMask T1 T2 cg1 cg2 : Nat) (bounds : List Bound2)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  let nt1 := Nat.xor fullMask T1
  Bool.rec
    (Bool.rec
      (Bool.rec true
        (Bool.rec true
          (knownCloses2F cg1 cg2 bounds state)
          (dagPart ws T2 (Nat.xor fullMask T2)))
        (monoPart ws nt1 T1))
      true (Nat.blt (Nat.add fuel 2) (lenN ws)))
    true (Nat.blt fuel (missCount1NF nt1 T2 ws))

theorem dagLocal1NF_open {fullMask T1 T2 : Nat} {bounds : List Bound2}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm1 : Masked fullMask T1) (hgm2 : Masked fullMask T2)
    (hne12 : T1 ≠ T2) (hntne1 : (fullMask ^^^ T1) ≠ T1) (hntne2 : (fullMask ^^^ T1) ≠ T2)
    (hcg1 : canon fullMask T1 ≠ 0) (hcg2 : canon fullMask T2 ≠ 0)
    (hknown : KnownBin2 bounds) (hsub : ∀ b ∈ bounds, fullMask &&& b.1 = b.1 ∧ BoundMatch (canon fullMask T1) (canon fullMask T2) b)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : Live1Not fullMask T1 T2 false k state.2.1.toFinset) :
    dagLocal1NF fullMask T1 T2 (canon fullMask T1) (canon fullMask T2) bounds state = false := by
  obtain ⟨fuel, ws, hist⟩ := state; dsimp only at nd hk hlive
  unfold dagLocal1NF; dsimp only
  have hm1 : Nat.blt fuel (missCount1NF (Nat.xor fullMask T1) T2 ws) = false := by
    have hm := live1Not_missing_le hne12 hntne1 hntne2 hlive
    simp only [true_and] at hm
    change (if (Nat.xor fullMask T1) ∉ ws.toFinset then 1 else 0) + (if T2 ∉ ws.toFinset then 1 else 0) ≤ k at hm
    rw [← missCount1NF_eq] at hm
    cases h : Nat.blt fuel (missCount1NF (Nat.xor fullMask T1) T2 ws); rfl; have := Nat.blt_eq.mp h; omega
  have hm2 : Nat.blt (Nat.add fuel 2) (lenN ws) = false := by
    have hc := live1Not_card_le hlive; rw [List.toFinset_card_of_nodup nd] at hc; rw [lenN_eq]
    change Nat.blt (fuel + 2) ws.length = false
    cases h : Nat.blt (fuel + 2) ws.length; rfl; have := Nat.blt_eq.mp h; omega
  have hp1 : monoPart ws (Nat.xor fullMask T1) T1 = true := monoPart_live1Not hgm1 hlive
  have hp2 : dagPart ws T2 (Nat.xor fullMask T2) = true := dagPart_live1Not hgm2 hlive
  have hk0 : knownCloses2F (canon fullMask T1) (canon fullMask T2) bounds (fuel, ws, hist) = false := by
    cases h : knownCloses2F (canon fullMask T1) (canon fullMask T2) bounds (fuel, ws, hist); rfl
    exact False.elim (knownCloses2F_sound_1N hsub nd hk hcg1 hcg2 hknown h hlive)
  rw [hm1, hm2, hp1, hp2, hk0]

def dagCheckChildren1NF (fullMask T1 T2 cg1 cg2 : Nat) (bounds : List Bound2)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := lenN ws
  let nt1 := Nat.xor fullMask T1
  Bool.rec
    (Bool.rec
      (Bool.rec false
        (treeBlockF 0 n (fun a =>
          let x := getDN ws a
          treeBlockF (Nat.add a 1) n (fun b =>
            let y := getDN ws b
            treeBlockF 0 2 (fun op =>
              forceW (monoOp op x y) (fun z =>
                Bool.rec
                  (Bool.rec
                    (Bool.rec
                      (treeBlockF 0 4 (fun keep =>
                        let keepA := Nat.beq (Nat.land keep 1) 1
                        let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
                        let newLen := Nat.add (Nat.add (Nat.sub n 1) (Bool.rec 0 1 keepA)) (Bool.rec 0 1 keepB)
                        Bool.rec
                          (forceWs (insertSortedF z (dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws))) (fun ws' =>
                            let ch := (Nat.sub fuel 1, ws', (z, x, y) :: hist)
                            let tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 1) op) 2) keep
                            Bool.rec (dagLocal1NF fullMask T1 T2 cg1 cg2 bounds ch) true (ref tok ch)))
                          true (Nat.blt (Nat.add (Nat.sub fuel 1) 2) newLen)))
                      true (memN z ws))
                    true (Nat.beq z fullMask))
                  true (Nat.beq z 0))))))
        (Nat.blt n 17))
      true (Nat.beq fuel 0))
    false (memN nt1 ws)

def dagCheckNode1NF (fullMask T1 T2 cg1 cg2 : Nat) (bounds : List Bound2)
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren1NF fullMask T1 T2 cg1 cg2 bounds (dagRefF count states links (Nat.add i 1)) st

def dagCheckRoots1NF (fullMask T1 T2 cg1 cg2 : Nat) (bounds : List Bound2)
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlockF 0 (Nat.shiftLeft 1 (lenN stock)) (fun token =>
    forceWs (subsetWordsF stock token) (fun ws =>
      let st := (fuel, ws, [])
      Bool.rec (dagLocal1NF fullMask T1 T2 cg1 cg2 bounds st) true (ref token st)))

theorem dagAllNodes1NF {fullMask T1 T2 fuel count : Nat} {stock : List Nat}
    {bounds : List Bound2} {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm1 : Masked fullMask T1) (hgm2 : Masked fullMask T2)
    (hne12 : T1 ≠ T2) (hntne1 : (fullMask ^^^ T1) ≠ T1) (hntne2 : (fullMask ^^^ T1) ≠ T2)
    (hcg1 : canon fullMask T1 ≠ 0) (hcg2 : canon fullMask T2 ≠ 0)
    (hknown : KnownBin2 bounds) (hsub : ∀ b ∈ bounds, fullMask &&& b.1 = b.1 ∧ BoundMatch (canon fullMask T1) (canon fullMask T2) b) (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode1NF fullMask T1 T2 (canon fullMask T1) (canon fullMask T2) bounds count
      (dagTrace1NF fullMask stock fuel forest) links i = true) :
    ∀ cap i st, i < count → dagTrace1NF fullMask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬Live1Not fullMask T1 T2 false k st.2.1.toFinset := by
  intro cap; induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st; dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace1NF_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNode1NF at hchk; rw [htr] at hchk
    unfold dagCheckChildren1NF at hchk; dsimp only at hchk
    cases hnt : memN (Nat.xor fullMask T1) ws; swap; rw [hnt] at hchk; contradiction
    rw [hnt] at hchk; dsimp only at hchk
    generalize hfl : false = fl at hlive
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done => cases hfl
    | @flip k' _ hntM _ _ _ =>
      have hm : Nat.xor fullMask T1 ∈ ws := List.mem_toFinset.mp (hS.symm ▸ hntM)
      rw [memN_eq, List.contains_iff_mem.mpr hm] at hnt; contradiction
    | @step _ k' _ a0 b0 op0 ha0 hb0 hab0 _ _ _ _ hop0 hz0 hzf hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0; cases hfl
      have hrem_ne : rem ≠ 0 := by omega
      have hrem_pos : Nat.beq rem 0 = false := beq_false_ne hrem_ne
      rw [hrem_pos] at hchk; dsimp only at hchk
      cases hn17 : Nat.blt (lenN ws) 17; rw [hn17] at hchk; contradiction
      rw [hn17] at hchk; dsimp only at hchk
      have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
      have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
      obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
      obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
      have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
      have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
          ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 2 ∧
            ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
            ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
            monoOp op (ws.getD a 0) (ws.getD b 0) = monoOp op0 a0 b0 ∧
            Live1Not fullMask T1 T2 false k' (insert (monoOp op (ws.getD a 0) (ws.getD b 0))
              (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
        by_cases hlt : ia0 < ib0
        · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
            by simp only [hlt, ite_true]; exact hea0, by simp only [hlt, ite_true]; exact heb0,
            by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
        · have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
              dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
            ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
          exact ⟨ib0, ia0, op0, keepB0, keepA0, hib0, by omega, hia0, hop0,
            by simp only [hlt, ite_false]; exact heb0, by simp only [hlt, ite_false]; exact hea0,
            by rw [hea0, heb0, monoOp_comm], by rw [hea0, heb0, monoOp_comm, hswap]; exact tail0⟩
      set x := ws.getD a 0; set y := ws.getD b 0; set z := monoOp op x y
      set keep := (if keepA then 1 else 0) + (if keepB then 2 else 0)
      have hkeep_lt : keep < 4 := by cases keepA <;> cases keepB <;> simp [keep]
      have hkA : Nat.beq (Nat.land keep 1) 1 = keepA := by cases keepA <;> cases keepB <;> decide
      have hkB : Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1 = keepB := by cases keepA <;> cases keepB <;> decide
      have hA := treeBlockF_at hchk (Nat.zero_le a) (by rw [lenN_eq]; exact ha_lt)
      have hB := treeBlockF_at hA (by omega : a + 1 ≤ b) (by rw [lenN_eq]; exact hb_lt)
      have hO := treeBlockF_at hB (Nat.zero_le op) hop_lt
      simp only [getDN_eq, forceW_eq] at hO
      have hznz : Nat.beq z 0 = false := beq_false_ne (hzeq.symm ▸ hz0)
      have hznf : Nat.beq z fullMask = false := beq_false_ne (hzeq.symm ▸ hzf)
      have hznm : memN z ws = false := by
        rw [memN_eq]; cases h : ws.contains z; rfl
        exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
      rw [hznz, hznf, hznm] at hO; dsimp only at hO
      have hKe := treeBlockF_at hO (Nat.zero_le keep) hkeep_lt
      simp only [hkA, hkB, lenN_eq, forceWs_eq] at hKe
      have hnotA : Bool.rec true false keepA = !keepA := by cases keepA <;> rfl
      have hnotB : Bool.rec true false keepB = !keepB := by cases keepB <;> rfl
      have hiteA : (Bool.rec 0 1 keepA : Nat) = if keepA then 1 else 0 := by cases keepA <;> rfl
      have hiteB : (Bool.rec 0 1 keepB : Nat) = if keepB then 1 else 0 := by cases keepB <;> rfl
      rw [hnotA, hnotB, hiteA, hiteB] at hKe
      set ws' := insertSortedF z (dropValF (!keepA) x (dropValF (!keepB) y ws))
      have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
      have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
      have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
      have hzNotW : z ∉ ws := fun hm => by rw [memN_eq, List.contains_iff_mem.mpr hm] at hznm; contradiction
      have hnd' : ws'.Nodup := insertSortedF_nodup (fun hm => hzNotW (dropValF_mem.mp (dropValF_mem.mp hm).1).1) (dropValF_nodup (dropValF_nodup nd))
      have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
        ext w; simp only [ws', List.mem_toFinset, insertSortedF_mem, Finset.mem_insert, ← dropValF_toFinset]
      have hlive' : Live1Not fullMask T1 T2 false k' ws'.toFinset := by rwa [hset']
      have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
      have hcard' : ws'.length ≤ rem - 1 + 2 := by
        have := live1Not_card_le hlive'; rw [List.toFinset_card_of_nodup hnd'] at this; omega
      have hwide : Nat.blt (Nat.add (Nat.sub rem 1) 2)
          (Nat.add (Nat.add (Nat.sub ws.length 1) (if keepA then 1 else 0)) (if keepB then 1 else 0)) = false := by
        change Nat.blt (rem - 1 + 2) (ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0)) = false
        rw [← hlen']; cases h : Nat.blt (rem - 1 + 2) ws'.length; rfl; have := Nat.blt_eq.mp h; omega
      rw [hwide] at hKe; dsimp only at hKe
      set tok := Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 1) op) 2) keep
      cases href : dagRefF count (dagTrace1NF fullMask stock fuel forest) links (Nat.add i 1) tok (Nat.sub rem 1, ws', (z, x, y) :: hist)
      · rw [href] at hKe; dsimp only at hKe
        have hopen := dagLocal1NF_open (state := (Nat.sub rem 1, ws', (z, x, y) :: hist)) hgm1 hgm2 hne12 hntne1 hntne2 hcg1 hcg2 hknown hsub hnd' (k := k') (show k' ≤ Nat.sub rem 1 by change k' ≤ rem - 1; omega) hlive'
        rw [hopen] at hKe; contradiction
      · unfold dagRefF at href
        cases hlk : links (Nat.add i 1) tok with
        | none => rw [hlk] at href; contradiction
        | some dest =>
          rw [hlk] at href; dsimp only at href
          cases hdest : Nat.blt dest count; rw [hdest] at href; contradiction
          rw [hdest] at href; dsimp only at href
          cases htr2 : dagTrace1NF fullMask stock fuel forest dest with
          | none => rw [htr2] at href; contradiction
          | some saved =>
            rw [htr2] at href; dsimp only at href
            cases hfEq : Nat.beq saved.1 (Nat.sub rem 1); rw [hfEq] at href; contradiction
            rw [hfEq] at href; dsimp only at href
            rw [eqListN_eq, beq_iff_eq] at href
            exact ih (rem - 1) (by omega) dest saved (Nat.blt_eq.mp hdest) htr2 (Nat.eq_of_beq_eq_true hfEq) k' (by omega) (href ▸ hlive')

theorem lowerDag1NF {fullMask T1 T2 fuel count : Nat} {stock : List Nat}
    {bounds : List Bound2} {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm1 : Masked fullMask T1) (hgm2 : Masked fullMask T2)
    (hne12 : T1 ≠ T2) (hntne1 : (fullMask ^^^ T1) ≠ T1) (hntne2 : (fullMask ^^^ T1) ≠ T2)
    (hcg1 : canon fullMask T1 ≠ 0) (hcg2 : canon fullMask T2 ≠ 0)
    (snd : stock.Nodup) (hknown : KnownBin2 bounds) (hsub : ∀ b ∈ bounds, fullMask &&& b.1 = b.1 ∧ BoundMatch (canon fullMask T1) (canon fullMask T2) b)
    (hroots : dagCheckRoots1NF fullMask T1 T2 (canon fullMask T1) (canon fullMask T2) bounds
      (dagRefF count (dagTrace1NF fullMask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode1NF fullMask T1 T2 (canon fullMask T1) (canon fullMask T2) bounds count
      (dagTrace1NF fullMask stock fuel forest) links i = true) :
    ∀ k S, k ≤ fuel → S ⊆ stock.toFinset → ¬Live1Not fullMask T1 T2 false k S := by
  intro k S hk hSsub hlive
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hchk := treeBlockF_at hroots (Nat.zero_le tok) (by rw [hpow]; exact htok)
  simp only [forceWs_eq] at hchk
  have hnd : (subsetWordsF stock tok).Nodup := subsetWordsF_nodup snd tok
  have hlive' : Live1Not fullMask T1 T2 false k (subsetWordsF stock tok).toFinset := by rwa [hteq]
  cases href : dagRefF count (dagTrace1NF fullMask stock fuel forest) links 0 tok (fuel, subsetWordsF stock tok, [])
  · rw [href] at hchk; dsimp only at hchk
    have hopen := dagLocal1NF_open (state := (fuel, subsetWordsF stock tok, [])) hgm1 hgm2 hne12 hntne1 hntne2 hcg1 hcg2 hknown hsub hnd (k := k) hk hlive'
    rw [hopen] at hchk; contradiction
  · unfold dagRefF at href
    cases hlk : links 0 tok with
    | none => rw [hlk] at href; contradiction
    | some dest =>
      rw [hlk] at href; dsimp only at href
      cases hdest : Nat.blt dest count; rw [hdest] at href; contradiction
      rw [hdest] at href; dsimp only at href
      cases htr : dagTrace1NF fullMask stock fuel forest dest with
      | none => rw [htr] at href; contradiction
      | some saved =>
        rw [htr] at href; dsimp only at href
        cases hfEq : Nat.beq saved.1 fuel; rw [hfEq] at href; contradiction
        rw [hfEq] at href; dsimp only at href
        rw [eqListN_eq, beq_iff_eq] at href
        exact dagAllNodes1NF hgm1 hgm2 hne12 hntne1 hntne2 hcg1 hcg2 hknown hsub snd hnodes fuel dest saved
          (Nat.blt_eq.mp hdest) htr (Nat.eq_of_beq_eq_true hfEq) k hk (href ▸ hlive')

-- =========================================================================
-- Circuit Semantics, 1-NOT Pinning, & Extraction for 6-Input Shared Circuits
-- =========================================================================

def fullMask : Nat := 0xffffffffffffffff
def varWord : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | _ => 0xffffffff00000000
def rawStock : List Nat := [varWord 0, varWord 1, varWord 2, varWord 3, varWord 4, varWord 5]
def crootStock : List Nat := rawStock.map (canon fullMask)

def isBinary (g : Gate) : Bool := match g.op with | .not => false | _ => true
def binaryCost (gs : List Gate) : Nat := (gs.filter isBinary).length
def notCount (gs : List Gate) : Nat := (gs.filter (fun g => !isBinary g)).length
def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2
def monoLegal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def stepBool (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def actionWord (w : List Nat) (g : Gate) : Nat := match g.op with
  | .not => fullMask ^^^ ((g.inputs.head?.map (fun i => w.getD i 0)).getD 0)
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) fullMask
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem actionWord_masked {w : List Nat} {g : Gate} (hw : ∀ u ∈ w, Masked fullMask u) (hg : legal g) :
    Masked fullMask (actionWord w g) := by
  have hread (i : Nat) : Masked fullMask (w.getD i 0) := by
    by_cases hi : i < w.length
    · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]; exact masked_zero fullMask
  obtain ⟨op, args⟩ := g; obtain ⟨hop, hcap⟩ := hg; clear hcap
  rcases hop with rfl | rfl | rfl
  · simp only [actionWord]
    induction args with
    | nil => exact masked_self fullMask
    | cons a as ih => simp only [List.map_cons, List.foldr_cons]; exact masked_and (hread a) ih
  · simp only [actionWord]
    induction args with
    | nil => exact masked_zero fullMask
    | cons a as ih => simp only [List.map_cons, List.foldr_cons]; exact masked_or (hread a) ih
  · simp only [actionWord]
    cases args with
    | nil => exact masked_xor (masked_self fullMask) (masked_zero fullMask)
    | cons a _ => simp only [List.head?_cons, Option.map_some, Option.getD_some]; exact masked_xor (masked_self fullMask) (hread a)

theorem actionWord_bit {w : List Nat} {wb : List Bool} {g : Gate} {r : Nat}
    (hr : r < 64) (hg : legal g) (hlen : w.length = wb.length)
    (hmatch : ∀ i, (w.getD i 0).testBit r = wb.getD i false) :
    (actionWord w g).testBit r = g.op.eval (g.inputs.map fun i => wb.getD i false) := by
  have hfm : fullMask.testBit r = true := by
    have : ∀ k < 64, fullMask.testBit k = true := by decide
    exact this r hr
  obtain ⟨op, args⟩ := g; obtain ⟨hop, hcap⟩ := hg; clear hcap
  rcases hop with rfl | rfl | rfl
  · simp only [actionWord, GateOp.eval]
    induction args with
    | nil => simp [hfm]
    | cons a as ih => simp only [List.map_cons, List.foldr_cons, List.all_cons, id_eq, Nat.testBit_and, hmatch a, ih]
  · simp only [actionWord, GateOp.eval]
    induction args with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.foldr_cons, List.any_cons, id_eq, Nat.testBit_or, hmatch a, ih]
  · simp only [actionWord, GateOp.eval]
    cases args with
    | nil => simp [hfm]
    | cons a _ => simp only [List.head?_cons, List.map_cons, List.headD_cons, Option.map_some, Option.getD_some, Nat.testBit_xor, hfm, hmatch a, Bool.true_xor]

theorem foldl_actionWord_bit (gs : List Gate) (hgs : ∀ g ∈ gs, legal g) (w : List Nat) (wb : List Bool) {r : Nat}
    (hr : r < 64) (hlen : w.length = wb.length)
    (hmatch : ∀ i, (w.getD i 0).testBit r = wb.getD i false) :
    (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).length = (gs.foldl stepBool wb).length ∧
    ∀ i, ((gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).getD i 0).testBit r =
      (gs.foldl stepBool wb).getD i false := by
  induction gs generalizing w wb with
  | nil => exact ⟨hlen, hmatch⟩
  | cons g gs ih =>
    have hg0 := hgs g List.mem_cons_self
    have hrest := fun x hx => hgs x (List.mem_cons_of_mem _ hx)
    apply ih hrest (w ++ [actionWord w g]) (stepBool wb g) (by simp [stepBool, hlen])
    intro i
    by_cases hi : i < w.length
    · have hi' : i < wb.length := hlen ▸ hi
      simp only [stepBool, List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_append_left hi']
      simpa [List.getD_eq_getElem?_getD] using hmatch i
    · by_cases heq : i = w.length
      · subst heq
        have h1 : (w ++ [actionWord w g]).getD w.length 0 = actionWord w g := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
        have h2 : (stepBool wb g).getD w.length false = g.op.eval (g.inputs.map fun i => wb.getD i false) := by
          simp [stepBool, List.getD_eq_getElem?_getD, hlen, List.getElem?_append_right (Nat.le_refl _)]
        rw [h1, h2]
        exact actionWord_bit hr hg0 hlen hmatch
      · have hgt1 : (w ++ [actionWord w g]).length ≤ i := by simp; omega
        have hgt2 : (stepBool wb g).length ≤ i := by simp [stepBool, hlen]; omega
        rw [List.getD_eq_default _ _ hgt1, List.getD_eq_default _ _ hgt2]; simp

theorem tableIndex_lt64 (x : Fin 6 → Bool) : tableIndex x < 64 := by
  unfold tableIndex
  have h1 : ∀ i : Fin 6, (if x i = true then 2 ^ (i : ℕ) else 0) ≤ 2 ^ (i : ℕ) := by intro i; split; exact Nat.le_refl _; exact Nat.zero_le _
  have h2 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6))) (fun i _ => h1 i)
  have h3 : Finset.univ.sum (fun i : Fin 6 => 2 ^ (i : ℕ)) = 63 := by decide
  omega

theorem tableIndex_testBit (x : Fin 6 → Bool) (j : Fin 6) : (tableIndex x).testBit j.1 = x j := by
  unfold tableIndex
  have hsum : Finset.univ.sum (fun i : Fin 6 => if x i = true then 2 ^ (i : ℕ) else 0) =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
    rw [Fin.sum_univ_six]; simp
  rw [hsum]
  fin_cases j <;> dsimp only <;>
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;> cases h4 : x 4 <;> cases h5 : x 5 <;>
    simp [h0, h1, h2, h3, h4, h5] <;> decide

theorem rawStock_bit (x : Fin 6 → Bool) (i : Nat) :
    (rawStock.getD i 0).testBit (tableIndex x) = (List.ofFn x).getD i false := by
  have hr : tableIndex x < 64 := tableIndex_lt64 x
  have hvw : ∀ j < 6, ∀ r < 64, (varWord j).testBit r = r.testBit j := by decide
  match i with
  | 0 =>
    change (varWord 0).testBit (tableIndex x) = (List.ofFn x).getD 0 false
    rw [hvw 0 (by omega) _ hr, tableIndex_testBit x ⟨0, by omega⟩]; simp [List.ofFn_succ]
  | 1 =>
    change (varWord 1).testBit (tableIndex x) = (List.ofFn x).getD 1 false
    rw [hvw 1 (by omega) _ hr, tableIndex_testBit x ⟨1, by omega⟩]; simp [List.ofFn_succ]
  | 2 =>
    change (varWord 2).testBit (tableIndex x) = (List.ofFn x).getD 2 false
    rw [hvw 2 (by omega) _ hr, tableIndex_testBit x ⟨2, by omega⟩]; simp [List.ofFn_succ]
  | 3 =>
    change (varWord 3).testBit (tableIndex x) = (List.ofFn x).getD 3 false
    rw [hvw 3 (by omega) _ hr, tableIndex_testBit x ⟨3, by omega⟩]; simp [List.ofFn_succ]
  | 4 =>
    change (varWord 4).testBit (tableIndex x) = (List.ofFn x).getD 4 false
    rw [hvw 4 (by omega) _ hr, tableIndex_testBit x ⟨4, by omega⟩]; simp [List.ofFn_succ]
  | 5 =>
    change (varWord 5).testBit (tableIndex x) = (List.ofFn x).getD 5 false
    rw [hvw 5 (by omega) _ hr, tableIndex_testBit x ⟨5, by omega⟩]; simp [List.ofFn_succ]
  | k + 6 =>
    rw [List.getD_eq_default rawStock 0 (by simp [rawStock]),
      List.getD_eq_default (List.ofFn x) false (by rw [List.length_ofFn]; omega)]; simp

theorem word_eq_of_eval {w T : Nat} (hw : Masked fullMask w) (hT : Masked fullMask T)
    (heq : ∀ x : Fin 6 → Bool, w.testBit (tableIndex x) = T.testBit (tableIndex x)) : w = T := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 64
  · let x : Fin 6 → Bool := fun j => r.testBit j.1
    have hti : tableIndex x = r := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 6
      · exact tableIndex_testBit x ⟨k, hk⟩
      · have h6 : (64 : Nat) ≤ 2 ^ k := by
          have : (2 : Nat) ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have h1 : (tableIndex x).testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (tableIndex_lt64 x) h6)
        have h2 : r.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hr h6)
        rw [h1, h2]
    rw [← hti]; exact heq x
  · have hfm : fullMask.testBit r = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : fullMask < 2 ^ 64) (Nat.pow_le_pow_right (by omega) (by omega)))
    have e1 := congrArg (fun u => u.testBit r) hw
    have e2 := congrArg (fun u => u.testBit r) hT
    simp only [Nat.testBit_and, hfm, Bool.and_false] at e1 e2
    rw [← e1, ← e2]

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
      obtain ⟨op, args⟩ := g; obtain ⟨hop, hcap⟩ := hg0
      rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
      · rcases hop with rfl | rfl | rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_zero]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
      · rcases hop with rfl | rfl | rfl
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]; rw [canon_land]; exact hread i
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]; exact hread i
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]; rw [canon_xor_mask]; exact hread i
      · rcases hop with rfl | rfl | rfl
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          have h1 : canon fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask)) = canon fullMask (w.getD i 0 &&& w.getD j 0) := by
            rw [← canon_land fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask)), ← canon_land fullMask (w.getD i 0 &&& w.getD j 0)]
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
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]; rw [canon_xor_mask]; exact hread i
    rcases hstep with hav | ⟨hbin, hgate⟩
    · have hw' : ∀ u ∈ w ++ [z], Avail bank (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu; exact hw u hu; rw [List.mem_singleton.mp hu]; exact hav
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) bank hw'
      have hbc : binaryCost gs ≤ binaryCost (g :: gs) := by unfold binaryCost; simp only [List.filter]; cases isBinary g <;> simp
      exact ⟨vs, Nat.le_trans hlen hbc, hbd, hall⟩
    · set cz := canon fullMask z
      have hw' : ∀ u ∈ w ++ [z], Avail (cz :: bank) (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact avail_weaken (fun a ha => List.mem_cons_of_mem _ ha) (hw u hu)
        · rw [List.mem_singleton.mp hu]; exact Or.inr List.mem_cons_self
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) (cz :: bank) hw'
      have hbc : binaryCost (g :: gs) = binaryCost gs + 1 := by unfold binaryCost; simp [hbin]
      refine ⟨cz :: vs, by simp only [List.length_cons, hbc]; omega, ⟨hgate, hbd⟩, ?_⟩
      intro u hu; exact avail_weaken (fun a ha => by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto) (hall u hu)

-- Monotonicity & 1-NOT Pinning
abbrev BoolImp (a b : Bool) : Prop := a = true → b = true

theorem related_get {a b : List Bool} (h : List.Forall₂ BoolImp a b) (i : Nat) :
    BoolImp (a.getD i false) (b.getD i false) := by
  induction h generalizing i with
  | nil => simp [BoolImp]
  | cons hab _ ih => cases i with | zero => simpa using hab | succ i => simpa using ih i

theorem related_reads {a b : List Bool} (h : List.Forall₂ BoolImp a b) (is : List Nat) :
    List.Forall₂ BoolImp (is.map fun i => a.getD i false) (is.map fun i => b.getD i false) := by
  induction is with | nil => exact .nil | cons i is ih => exact .cons (related_get h i) ih

theorem related_all {a b : List Bool} (h : List.Forall₂ BoolImp a b) : BoolImp (a.all id) (b.all id) := by
  induction h with
  | nil => intro _; rfl
  | cons hab _ ih => intro hz; simp only [List.all_cons, id_eq, Bool.and_eq_true] at hz ⊢; exact ⟨hab hz.1, ih hz.2⟩

theorem related_any {a b : List Bool} (h : List.Forall₂ BoolImp a b) : BoolImp (a.any id) (b.any id) := by
  induction h with
  | nil => simp [BoolImp]
  | cons hab _ ih => intro hz; simp only [List.any_cons, id_eq, Bool.or_eq_true] at hz ⊢; exact hz.elim (fun hx => Or.inl (hab hx)) (fun hx => Or.inr (ih hx))

theorem related_append {a b c d : List Bool} (h : List.Forall₂ BoolImp a b) (k : List.Forall₂ BoolImp c d) :
    List.Forall₂ BoolImp (a ++ c) (b ++ d) := by
  induction h with | nil => exact k | cons hab _ ih => exact .cons hab ih

theorem related_step {a b : List Bool} {g : Gate} (hg : g.op = .and ∨ g.op = .or) (h : List.Forall₂ BoolImp a b) :
    List.Forall₂ BoolImp (stepBool a g) (stepBool b g) := by
  have hr := related_reads h g.inputs
  apply related_append h; apply List.Forall₂.cons _ List.Forall₂.nil
  rcases hg with hg | hg
  · simpa [hg, GateOp.eval] using related_all hr
  · simpa [hg, GateOp.eval] using related_any hr

theorem related_fold (gs : List Gate) (hg : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    {a b : List Bool} (h : List.Forall₂ BoolImp a b) :
    List.Forall₂ BoolImp (gs.foldl stepBool a) (gs.foldl stepBool b) := by
  induction gs generalizing a b with
  | nil => exact h
  | cons g gs ih =>
    simp only [List.foldl_cons]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (related_step (hg g List.mem_cons_self) h)

theorem ofFn_imp {x y : Fin 6 → Bool} (h : ∀ j, BoolImp (x j) (y j)) :
    List.Forall₂ BoolImp (List.ofFn x) (List.ofFn y) := by
  simp only [List.ofFn_succ, List.ofFn_zero]
  exact .cons (h 0) (.cons (h 1) (.cons (h 2) (.cons (h 3) (.cons (h 4) (.cons (h 5) .nil)))))

theorem split_not_count (gs : List Gate) (hg : ∀ g ∈ gs, legal g) :
    (notCount gs = 0 ∧ ∀ g ∈ gs, monoLegal g) ∨
    (notCount gs = 1 ∧ ∃ pre gnot post, gs = pre ++ gnot :: post ∧ gnot.op = .not ∧
      (∀ g ∈ pre, monoLegal g) ∧ (∀ g ∈ post, monoLegal g)) ∨
    2 ≤ notCount gs := by
  by_cases h0 : notCount gs = 0
  · left; refine ⟨h0, fun g hm => ?_⟩
    have hnot : isBinary g = true := by
      by_contra hf
      have hnb : (!isBinary g) = true := by cases h : isBinary g <;> simp_all
      have : g ∈ gs.filter (fun x => !isBinary x) := List.mem_filter.mpr ⟨hm, hnb⟩
      have hpos : 0 < notCount gs := List.length_pos_of_mem this
      omega
    obtain ⟨hop, hlen⟩ := hg g hm
    rcases hop with h | h | h
    · exact ⟨Or.inl h, hlen⟩
    · exact ⟨Or.inr h, hlen⟩
    · simp [isBinary, h] at hnot
  · by_cases h1 : notCount gs = 1
    · right; left; refine ⟨h1, ?_⟩
      clear h0
      induction gs with
      | nil => simp [notCount] at h1
      | cons g gs ih =>
        have hg0 := hg g List.mem_cons_self
        have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
        cases hb : isBinary g
        · have hnot0 : notCount gs = 0 := by unfold notCount at h1 ⊢; simp only [List.filter_cons, hb, Bool.not_false, ite_true, List.length_cons] at h1; omega
          have hgop : g.op = .not := by obtain ⟨hop, _⟩ := hg0; rcases hop with h | h | h <;> simp [isBinary, h] at hb ⊢
          refine ⟨[], g, gs, rfl, hgop, by simp, fun x hx => ?_⟩
          have hxb : isBinary x = true := by
            by_contra hf; have hnb : (!isBinary x) = true := by cases h : isBinary x <;> simp_all
            have : 0 < notCount gs := List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, hnb⟩); omega
          obtain ⟨hop, hlen⟩ := hgs x hx
          rcases hop with h | h | h; exact ⟨Or.inl h, hlen⟩; exact ⟨Or.inr h, hlen⟩; simp [isBinary, h] at hxb
        · have hnot1 : notCount gs = 1 := by unfold notCount at h1 ⊢; simp [hb] at h1; exact h1
          obtain ⟨pre, gnot, post, heq, hgnop, hpre, hpost⟩ := ih hgs hnot1
          have hgm : monoLegal g := by
            obtain ⟨hop, hlen⟩ := hg0
            rcases hop with h | h | h; exact ⟨Or.inl h, hlen⟩; exact ⟨Or.inr h, hlen⟩; simp [isBinary, h] at hb
          exact ⟨g :: pre, gnot, post, by rw [heq]; rfl, hgnop,
            fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact hgm; exact hpre x hx, hpost⟩
    · right; right; omega

theorem binaryCost_add_notCount (gs : List Gate) : binaryCost gs + notCount gs = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    unfold binaryCost notCount at ih ⊢
    cases hb : isBinary g <;> simp [List.filter_cons, hb] <;> omega

-- Extract Live1Not backwards through a monotone gate list!
theorem extractLive1Not_mono {T1 T2 : Nat} {fl : Bool}
    (h10 : T1 ≠ 0) (h1f : T1 ≠ fullMask) (h20 : T2 ≠ 0) (h2f : T2 ≠ fullMask) :
    ∀ (gs : List Gate) (w : List Nat) (k : Nat) (L : Finset Nat),
      (∀ g ∈ gs, monoLegal g) → (∀ u ∈ w, Masked fullMask u) →
      L ⊆ (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).toFinset →
      Live1Not fullMask T1 T2 fl k L →
      ∃ k' S, k' ≤ k + gs.length ∧ S ⊆ w.toFinset ∧ Live1Not fullMask T1 T2 fl k' S
  | [], w, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | g :: gs, w, k, L, hgs, hwm, hsub, hlive => by
    have hg0 := hgs g List.mem_cons_self
    have hrest := fun x hx => hgs x (List.mem_cons_of_mem _ hx)
    set z := actionWord w g
    have hzm : Masked fullMask z := actionWord_masked hwm ⟨by rcases hg0.1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h), hg0.2⟩
    have hwm' : ∀ u ∈ w ++ [z], Masked fullMask u := by
      intro u hu; rcases List.mem_append.mp hu with hu | hu; exact hwm u hu; rw [List.mem_singleton.mp hu]; exact hzm
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLive1Not_mono h10 h1f h20 h2f gs (w ++ [z]) k L hrest hwm' hsub hlive
    by_cases hz : z ∈ L1 ∧ z ∉ w
    · obtain ⟨hzL, hzw⟩ := hz
      have hnc := live1Not_not_const h10 h1f h20 h2f hlive1
      have hz0 : z ≠ 0 := fun h => hnc.1 (h ▸ hzL)
      have hzf : z ≠ fullMask := fun h => hnc.2 (h ▸ hzL)
      have hread_m (idx : Nat) : Masked fullMask (w.getD idx 0) := by
        by_cases hi : idx < w.length; exact hwm _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
        rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]; exact masked_zero fullMask
      have hread_mem (idx : Nat) (h0 : w.getD idx 0 ≠ 0) : w.getD idx 0 ∈ w := by
        by_cases hi : idx < w.length; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)] at h0; exact absurd rfl h0
      have h2op : ∃ a b op, op < 2 ∧ a ∈ w ∧ b ∈ w ∧ a ≠ b ∧ a ≠ 0 ∧ a ≠ fullMask ∧ b ≠ 0 ∧ b ≠ fullMask ∧ z = monoOp op a b := by
        obtain ⟨op, args⟩ := g; obtain ⟨hop, hcap⟩ := hg0
        rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
        · rcases hop with rfl | rfl; exact absurd rfl hzf; exact absurd rfl hz0
        · rcases hop with rfl | rfl
          · have : z = w.getD i 0 := by simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]; exact hread_m i
            exact absurd (this ▸ hread_mem i (this ▸ hz0)) hzw
          · have : z = w.getD i 0 := by simp [z, actionWord]
            exact absurd (this ▸ hread_mem i (this ▸ hz0)) hzw
        · set a := w.getD i 0; set b := w.getD j 0
          have ham := hread_m i; have hbm := hread_m j
          rcases hop with rfl | rfl
          · have hzeq : z = a &&& b := by
              simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
              rw [hbm]
            have ha0 : a ≠ 0 := fun h => hz0 (by rw [hzeq, h]; simp)
            have hb0 : b ≠ 0 := fun h => hz0 (by rw [hzeq, h]; simp)
            have haM : a ∈ w := hread_mem i ha0
            have hbM : b ∈ w := hread_mem j hb0
            have haf : a ≠ fullMask := fun h => hzw (by
              have : z = b := by rw [hzeq, h]; apply Nat.eq_of_testBit_eq; intro k; have := congrArg (fun u => u.testBit k) hbm; simp [Nat.testBit_and, Bool.and_comm] at this ⊢; exact this
              rw [this]; exact hbM)
            have hbf : b ≠ fullMask := fun h => hzw (by rw [hzeq, h, ham]; exact haM)
            have hab : a ≠ b := fun h => hzw (by rw [hzeq, ← h]; simpa using haM)
            exact ⟨a, b, 0, by omega, haM, hbM, hab, ha0, haf, hb0, hbf, hzeq⟩
          · have hzeq : z = a ||| b := by simp [z, actionWord, a, b]
            have ha0 : a ≠ 0 := fun h => hzw (by
              rw [hzeq, h]; simp only [Nat.zero_or]
              exact hread_mem j (fun h' => hz0 (by rw [hzeq, h]; change 0 ||| w.getD j 0 = 0; rw [h']; rfl)))
            have hb0 : b ≠ 0 := fun h => hzw (by rw [hzeq, h]; simp only [Nat.or_zero]; exact hread_mem i ha0)
            have haM : a ∈ w := hread_mem i ha0
            have hbM : b ∈ w := hread_mem j hb0
            have haf : a ≠ fullMask := fun h => hzf (by
              rw [hzeq, h]; apply Nat.eq_of_testBit_eq; intro k
              have e := congrArg (fun u => u.testBit k) hbm; simp only [Nat.testBit_and] at e
              simp only [Nat.testBit_or]; cases hf' : fullMask.testBit k
              · simp [hf'] at e; exact e
              · simp)
            have hbf : b ≠ fullMask := fun h => hzf (by
              rw [hzeq, h]; apply Nat.eq_of_testBit_eq; intro k
              have e := congrArg (fun u => u.testBit k) ham; simp only [Nat.testBit_and] at e
              simp only [Nat.testBit_or]; cases hf' : fullMask.testBit k
              · simp [hf'] at e; simpa [a] using e
              · simp)
            have hab : a ≠ b := fun h => hzw (by rw [hzeq, ← h]; simpa using haM)
            exact ⟨a, b, 1, by omega, haM, hbM, hab, ha0, haf, hb0, hbf, hzeq⟩
      obtain ⟨a, b, op, hop, haM, hbM, hab, ha0, haf, hb0, hbf, hzeq⟩ := h2op
      set R := L1.erase z
      set S := insert a (insert b R)
      have hSsub : S ⊆ w.toFinset := by
        intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu; exact List.mem_toFinset.mpr haM
        rcases Finset.mem_insert.mp hu with rfl | hu; exact List.mem_toFinset.mpr hbM
        have h1 := List.mem_toFinset.mp (hL1sub (Finset.mem_of_mem_erase hu))
        rcases List.mem_append.mp h1 with huw | huz
        · exact List.mem_toFinset.mpr huw
        · exact absurd (List.mem_singleton.mp huz) (Finset.ne_of_mem_erase hu)
      have hzNotS : z ∉ S := by
        intro hm; rcases Finset.mem_insert.mp hm with rfl | hm; exact hzw haM
        rcases Finset.mem_insert.mp hm with rfl | hm; exact hzw hbM
        exact (Finset.notMem_erase z L1) hm
      have hL1eq : insert z (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext u; by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hu⟩); exact hzL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hu
          · intro hu; by_cases h : u = z; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hu⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hub, rfl | rfl | ⟨_, hu⟩⟩); exact hzL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hub; exact hu
          · intro hu; by_cases h : u = z; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hu⟩)⟩; intro hub; subst hub; exact hbR (Finset.mem_erase.mpr ⟨h, hu⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hua, rfl | rfl | ⟨_, hu⟩⟩); exact hzL; exact absurd rfl hua; exact (Finset.mem_erase.mp hbR).2; exact hu
          · intro hu; by_cases h : u = z; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hu⟩)⟩; intro hua; subst hua; exact haR (Finset.mem_erase.mpr ⟨h, hu⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hua, hub, rfl | rfl | ⟨_, hu⟩⟩); exact hzL; exact absurd rfl hua; exact absurd rfl hub; exact hu
          · intro hu; by_cases h : u = z; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hu⟩)⟩
            · intro hua; subst hua; exact haR (Finset.mem_erase.mpr ⟨h, hu⟩)
            · intro hub; subst hub; exact hbR (Finset.mem_erase.mpr ⟨h, hu⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply Live1Not.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 haf hb0 hbf hop (hzeq ▸ hz0) (hzeq ▸ hzf) (hzeq ▸ hzNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hzeq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro u hu; have h1 := List.mem_toFinset.mp (hL1sub hu)
      rcases List.mem_append.mp h1 with huw | huz
      · exact List.mem_toFinset.mpr huw
      · rw [List.mem_singleton.mp huz] at hu ⊢
        have hzw : z ∈ w := by by_contra hnw; exact hz ⟨hu, hnw⟩
        exact List.mem_toFinset.mpr hzw

theorem live1Not_bit0_false {T1 T2 : Nat} {k : Nat} {S : Finset Nat}
    (h : Live1Not fullMask T1 T2 true k S) (h0 : ∀ w ∈ S, w.testBit 0 = false) : T1.testBit 0 = false := by
  generalize hfl : true = fl at h
  induction h with
  | done => exact h0 T1 (by simp)
  | flip => cases hfl
  | @step _ k S a b op ha hb _ _ _ _ _ _ _ _ _ keepA keepB _ ih =>
    apply ih _ hfl
    intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
    · have hzo : (monoOp op a b).testBit 0 = false := by
        cases hop0 : Nat.beq op 0
        · simp only [monoOp, hop0]; change (a ||| b).testBit 0 = false; rw [Nat.testBit_or, h0 a ha, h0 b hb]; rfl
        · simp only [monoOp, hop0]; change (a &&& b).testBit 0 = false; rw [Nat.testBit_and, h0 a ha, h0 b hb]; rfl
      exact hzo
    · exact h0 w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

theorem pre_bit0_false (pre : List Gate) (hpre : ∀ g ∈ pre, monoLegal g) (w : List Nat)
    (hw : ∀ u ∈ w, u ≠ fullMask → u.testBit 0 = false) (hwm : ∀ u ∈ w, Masked fullMask u) :
    ∀ u ∈ pre.foldl (fun acc g => acc ++ [actionWord acc g]) w, u ≠ fullMask → u.testBit 0 = false := by
  induction pre generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    have hg0 := hpre g List.mem_cons_self
    have hrest := fun x hx => hpre x (List.mem_cons_of_mem _ hx)
    set z := actionWord w g
    have hzm : Masked fullMask z := actionWord_masked hwm ⟨by rcases hg0.1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h), hg0.2⟩
    have hz0 : z ≠ fullMask → z.testBit 0 = false := by
      intro hzf
      have hread (idx : Nat) : w.getD idx 0 ≠ fullMask → (w.getD idx 0).testBit 0 = false := by
        by_cases hi : idx < w.length; exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
        rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]; intro _; simp
      have hrm (idx : Nat) : Masked fullMask (w.getD idx 0) := by
        by_cases hi : idx < w.length; exact hwm _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
        rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]; exact masked_zero fullMask
      obtain ⟨op, args⟩ := g; obtain ⟨hop, hcap⟩ := hg0
      rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
      · rcases hop with rfl | rfl; exact absurd rfl hzf; simp [z, actionWord]
      · rcases hop with rfl | rfl
        · have heq : z = w.getD i 0 := by simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]; exact hrm i
          rw [heq]; exact hread i (heq ▸ hzf)
        · have heq : z = w.getD i 0 := by simp [z, actionWord]
          rw [heq]; exact hread i (heq ▸ hzf)
      · rcases hop with rfl | rfl
        · have heq : z = w.getD i 0 &&& w.getD j 0 := by
            simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]; rw [hrm j]
          rw [heq, Nat.testBit_and]
          by_cases hi : w.getD i 0 = fullMask
          · by_cases hj : w.getD j 0 = fullMask
            · exfalso; apply hzf; rw [heq, hi, hj]; simp
            · rw [hread j hj]; simp
          · rw [hread i hi]; simp
        · have heq : z = w.getD i 0 ||| w.getD j 0 := by simp [z, actionWord]
          have hne_i : w.getD i 0 ≠ fullMask := fun h => hzf (by
            rw [heq, h]; apply Nat.eq_of_testBit_eq; intro k
            have e := congrArg (fun u => u.testBit k) (hrm j); simp only [Nat.testBit_and] at e
            simp only [Nat.testBit_or]; cases hf' : fullMask.testBit k
            · simp [hf'] at e; exact e
            · simp)
          have hne_j : w.getD j 0 ≠ fullMask := fun h => hzf (by
            rw [heq, h]; apply Nat.eq_of_testBit_eq; intro k
            have e := congrArg (fun u => u.testBit k) (hrm i); simp only [Nat.testBit_and] at e
            simp only [Nat.testBit_or]; cases hf' : fullMask.testBit k
            · simp [hf'] at e; simpa using e
            · simp)
          rw [heq, Nat.testBit_or, hread i hne_i, hread j hne_j]; rfl
    apply ih hrest (w ++ [z])
    · intro u hu huf; rcases List.mem_append.mp hu with hu | hu; exact hw u hu huf; rw [List.mem_singleton.mp hu] at huf ⊢; exact hz0 huf
    · intro u hu; rcases List.mem_append.mp hu with hu | hu; exact hwm u hu; rw [List.mem_singleton.mp hu]; exact hzm

-- Master Refutation Theorem!
theorem wires_refute {T1 T2 S : Nat} (hS : 2 ≤ S)
    (hT1m : Masked fullMask T1) (hT2m : Masked fullMask T2)
    (hT1_0 : T1.testBit 0 = true) (hT1_63 : T1.testBit 63 = false)
    (hT2_0 : T2 ≠ 0) (hT2_f : T2 ≠ fullMask)
    (hbin : LowerBin2 fullMask crootStock (canon fullMask T1) (canon fullMask T2) (S - 1))
    (h1not : ∀ k L, k ≤ S - 1 → L ⊆ rawStock.toFinset → ¬Live1Not fullMask T1 T2 false k L) :
    ¬ (∃ C : Circuit, FanInTwo C ∧ C.size ≤ S ∧
        (∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧
        ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧
          (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = T1.testBit (tableIndex x)) ∧
          (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = T2.testBit (tableIndex x))) := by
  rintro ⟨C, hfan, hsize, _, i, j, hi_lt, hj_lt, hi_eq, hj_eq⟩
  have hlegal : ∀ g ∈ C.gates, legal g := fun g hg => by
    obtain ⟨hop, hlen⟩ := hfan g hg
    exact ⟨by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hop, hlen⟩
  have hT1_0ne : T1 ≠ 0 := fun h => by rw [h] at hT1_0; simp at hT1_0
  have hT1_fne : T1 ≠ fullMask := fun h => by
    rw [h] at hT1_63; have : fullMask.testBit 63 = true := by decide
    rw [this] at hT1_63; exact Bool.noConfusion hT1_63
  have hraw_m : ∀ u ∈ rawStock, Masked fullMask u := by decide
  have hraw_b0 : ∀ u ∈ rawStock, u ≠ fullMask → u.testBit 0 = false := by decide
  set wFinal := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawStock
  have hfold_m : ∀ (gs : List Gate) (w : List Nat), (∀ g ∈ gs, legal g) → (∀ u ∈ w, Masked fullMask u) →
      ∀ u ∈ gs.foldl (fun acc g => acc ++ [actionWord acc g]) w, Masked fullMask u := by
    intro gs; induction gs with
    | nil => intro w _ hm; exact hm
    | cons g gs ih =>
      intro w hgs hm; apply ih (w ++ [actionWord w g]) (fun x hx => hgs x (List.mem_cons_of_mem _ hx))
      intro u hu; rcases List.mem_append.mp hu with hu | hu; exact hm u hu
      rw [List.mem_singleton.mp hu]; exact actionWord_masked hm (hgs g List.mem_cons_self)
  have hfold_len : ∀ (gs : List Gate) (w : List Nat), (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).length = w.length + gs.length := by
    intro gs; induction gs with
    | nil => intro w; simp
    | cons g gs ih => intro w; simp [List.foldl_cons, ih]; omega
  have hwF_len : wFinal.length = 6 + C.size := by rw [hfold_len]; rfl
  have hwF_m : ∀ u ∈ wFinal, Masked fullMask u := hfold_m C.gates rawStock hlegal hraw_m
  have hw_i_eq : wFinal.getD i 0 = T1 := by
    have him : wFinal.getD i 0 ∈ wFinal := by
      have hi' : i < wFinal.length := by rw [hwF_len]; exact hi_lt
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    apply word_eq_of_eval (hwF_m _ him) hT1m
    intro x
    have hb := (foldl_actionWord_bit C.gates hlegal rawStock (List.ofFn x) (tableIndex_lt64 x) (by simp [rawStock]) (rawStock_bit x)).2 i
    exact hb.trans (hi_eq x)
  have hw_j_eq : wFinal.getD j 0 = T2 := by
    have hjm : wFinal.getD j 0 ∈ wFinal := by
      have hj' : j < wFinal.length := by rw [hwF_len]; exact hj_lt
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    apply word_eq_of_eval (hwF_m _ hjm) hT2m
    intro x
    have hb := (foldl_actionWord_bit C.gates hlegal rawStock (List.ofFn x) (tableIndex_lt64 x) (by simp [rawStock]) (rawStock_bit x)).2 j
    exact hb.trans (hj_eq x)
  have hT1_mem : T1 ∈ wFinal := by
    rw [← hw_i_eq]; have hi' : i < wFinal.length := by rw [hwF_len]; exact hi_lt
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  have hT2_mem : T2 ∈ wFinal := by
    rw [← hw_j_eq]; have hj' : j < wFinal.length := by rw [hwF_len]; exact hj_lt
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
  rcases split_not_count C.gates hlegal with ⟨_, hall_mono⟩ | ⟨_, pre, gnot, post, hsplit, hgnop, hpre, hpost⟩ | hge2
  · -- Case 0: 0 NOT gates -> monotone contradiction on T1(0)=true vs T1(63)=false
    let x0 : Fin 6 → Bool := fun _ => false
    let x1 : Fin 6 → Bool := fun _ => true
    have hti0 : tableIndex x0 = 0 := by decide
    have hti1 : tableIndex x1 = 63 := by decide
    have hrel := related_fold C.gates (fun g hg => (hall_mono g hg).1) (ofFn_imp (x := x0) (y := x1) (fun _ h => by cases h))
    have himp := related_get hrel i
    change BoolImp ((C.wires (List.ofFn x0)).getD i false) ((C.wires (List.ofFn x1)).getD i false) at himp
    rw [hi_eq x0, hi_eq x1, hti0, hti1, hT1_0, hT1_63] at himp
    exact Bool.noConfusion (himp rfl)
  · -- Case 1: exactly 1 NOT gate -> Pinning Theorem + Live1Not extraction + lowerDag1NF!
    have hpre_l : ∀ g ∈ pre, legal g := fun g hg => ⟨by rcases (hpre g hg).1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h), (hpre g hg).2⟩
    have hpost_l : ∀ g ∈ post, legal g := fun g hg => ⟨by rcases (hpost g hg).1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h), (hpost g hg).2⟩
    set wPre := pre.foldl (fun acc g => acc ++ [actionWord acc g]) rawStock
    set zNot := actionWord wPre gnot
    have hwPre_m : ∀ u ∈ wPre, Masked fullMask u := hfold_m pre rawStock hpre_l hraw_m
    have hwPre_b0 : ∀ u ∈ wPre, u ≠ fullMask → u.testBit 0 = false := pre_bit0_false pre hpre rawStock hraw_b0 hraw_m
    have hgn_legal : legal gnot := hlegal gnot (by rw [hsplit]; simp)
    have hzNot_m : Masked fullMask zNot := actionWord_masked hwPre_m hgn_legal
    -- Prove zNot = T1 via 1-NOT monotonicity pinning!
    let evalC (x : Fin 6 → Bool) (c : Bool) : List Bool :=
      post.foldl stepBool (pre.foldl stepBool (List.ofFn x) ++ [c])
    have heval_mono : ∀ {x y : Fin 6 → Bool} {c1 c2 : Bool},
        (∀ t, BoolImp (x t) (y t)) → BoolImp c1 c2 → List.Forall₂ BoolImp (evalC x c1) (evalC y c2) := by
      intro x y c1 c2 hxy hc
      exact related_fold post (fun g hg => (hpost g hg).1)
        (related_append (related_fold pre (fun g hg => (hpre g hg).1) (ofFn_imp hxy)) (.cons hc .nil))
    have hwires_eq (x : Fin 6 → Bool) :
        C.wires (List.ofFn x) = evalC x (gnot.op.eval (gnot.inputs.map fun idx => (pre.foldl stepBool (List.ofFn x)).getD idx false)) := by
      change C.gates.foldl stepBool (List.ofFn x) = _
      rw [hsplit, List.foldl_append, List.foldl_cons]; rfl
    let x0 : Fin 6 → Bool := fun _ => false
    let x1 : Fin 6 → Bool := fun _ => true
    have hti0 : tableIndex x0 = 0 := by decide
    have hti1 : tableIndex x1 = 63 := by decide
    have heval_false (x : Fin 6 → Bool) : (evalC x false).getD i false = false := by
      cases h : (evalC x false).getD i false; rfl
      have hrel := heval_mono (x := x) (y := x1) (c1 := false)
        (c2 := gnot.op.eval (gnot.inputs.map fun idx => (pre.foldl stepBool (List.ofFn x1)).getD idx false))
        (fun _ _ => rfl) (fun hf => by cases hf)
      have h1 := related_get hrel i h
      rw [← hwires_eq x1, hi_eq x1, hti1, hT1_63] at h1; exact Bool.noConfusion h1
    have heval_true (x : Fin 6 → Bool) : (evalC x true).getD i false = true := by
      have hrel := heval_mono (x := x0) (y := x)
        (c1 := gnot.op.eval (gnot.inputs.map fun idx => (pre.foldl stepBool (List.ofFn x0)).getD idx false))
        (c2 := true) (fun _ hf => by cases hf) (fun _ => rfl)
      have h0 : (C.wires (List.ofFn x0)).getD i false = true := by rw [hi_eq x0, hti0, hT1_0]
      rw [hwires_eq x0] at h0
      exact related_get hrel i h0
    have hzNot_eq : zNot = T1 := by
      apply word_eq_of_eval hzNot_m hT1m
      intro x
      have hb := foldl_actionWord_bit pre hpre_l rawStock (List.ofFn x) (tableIndex_lt64 x) (by simp [rawStock]) (rawStock_bit x)
      have hbit := actionWord_bit (tableIndex_lt64 x) hgn_legal hb.1 hb.2
      change zNot.testBit (tableIndex x) = _
      rw [hbit]
      set c := gnot.op.eval (gnot.inputs.map fun idx => (pre.foldl stepBool (List.ofFn x)).getD idx false)
      have hci : (evalC x c).getD i false = T1.testBit (tableIndex x) := by rw [← hwires_eq x, hi_eq x]
      cases hc : c
      · rw [hc, heval_false x] at hci; exact hci
      · rw [hc, heval_true x] at hci; exact hci
    -- Hence gnot's input word in wPre is NT1 = fullMask ^^^ T1!
    have hNT1_mem : (fullMask ^^^ T1) ∈ wPre := by
      have harg : zNot = fullMask ^^^ ((gnot.inputs.head?.map (fun idx => wPre.getD idx 0)).getD 0) := by
        unfold zNot actionWord; rw [hgnop]
      have h_in : (gnot.inputs.head?.map (fun idx => wPre.getD idx 0)).getD 0 = fullMask ^^^ T1 := by
        have e := congrArg (fun u => fullMask ^^^ u) (harg.symm.trans hzNot_eq)
        rw [xor_cancel_left] at e; exact e
      cases hhd : gnot.inputs with
      | nil =>
        rw [hhd] at h_in; simp at h_in
        have hfm63 : fullMask.testBit 63 = true := by decide
        have hbit : (fullMask ^^^ T1).testBit 63 = true := by rw [Nat.testBit_xor, hfm63, hT1_63]; rfl
        rw [← h_in] at hbit; simp at hbit
      | cons idx _ =>
        rw [hhd] at h_in; simp only [List.head?_cons, Option.map_some, Option.getD_some] at h_in
        by_cases hi : idx < wPre.length
        · rw [← h_in]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)] at h_in
          have hfm63 : fullMask.testBit 63 = true := by decide
          have hbit : (fullMask ^^^ T1).testBit 63 = true := by rw [Nat.testBit_xor, hfm63, hT1_63]; rfl
          rw [← h_in] at hbit; simp at hbit
    -- Extract Live1Not backwards through post -> flip -> pre!
    have hwF_split : wFinal = post.foldl (fun acc g => acc ++ [actionWord acc g]) (wPre ++ [T1]) := by
      change C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawStock = _
      rw [hsplit, List.foldl_append, List.foldl_cons]
      change post.foldl (fun acc g => acc ++ [actionWord acc g]) (wPre ++ [zNot]) = _
      rw [hzNot_eq]
    have hsub_done : ({T1, T2} : Finset Nat) ⊆ (post.foldl (fun acc g => acc ++ [actionWord acc g]) (wPre ++ [T1])).toFinset := by
      rw [← hwF_split]; intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu
      · exact List.mem_toFinset.mpr hT1_mem
      · rw [Finset.mem_singleton.mp hu]; exact List.mem_toFinset.mpr hT2_mem
    have hwPre1_m : ∀ u ∈ wPre ++ [T1], Masked fullMask u := by
      intro u hu; rcases List.mem_append.mp hu with hu | hu; exact hwPre_m u hu; rw [List.mem_singleton.mp hu]; exact hT1m
    obtain ⟨kPost, LPost, hkPost, hLPost_sub, hlivePost⟩ :=
      extractLive1Not_mono hT1_0ne hT1_fne hT2_0 hT2_f post (wPre ++ [T1]) 0 {T1, T2} hpost hwPre1_m hsub_done Live1Not.done
    have hT1_not_wPre : T1 ∉ wPre := fun hm => by
      have := hwPre_b0 T1 hm hT1_fne; rw [hT1_0] at this; exact Bool.noConfusion this
    have hT1_in_LPost : T1 ∈ LPost := by
      by_contra hnot
      have hsubPre : ∀ w ∈ LPost, w ∈ wPre := fun w hw => by
        have h1 := List.mem_toFinset.mp (hLPost_sub hw)
        rcases List.mem_append.mp h1 with huw | hut
        · exact huw
        · exact absurd (List.mem_singleton.mp hut ▸ hw) hnot
      have hnc := live1Not_not_const hT1_0ne hT1_fne hT2_0 hT2_f hlivePost
      have hb0 : ∀ w ∈ LPost, w.testBit 0 = false := fun w hw =>
        hwPre_b0 w (hsubPre w hw) (fun hf => hnc.2 (hf ▸ hw))
      have := live1Not_bit0_false hlivePost hb0
      rw [hT1_0] at this; exact Bool.noConfusion this
    set R := LPost.erase T1
    set SPre := insert (fullMask ^^^ T1) R
    have hT1_ne_NT1 : T1 ≠ fullMask ^^^ T1 := fun h => by
      have e := congrArg (fun u => u.testBit 0) h
      have hfm0 : fullMask.testBit 0 = true := by decide
      rw [Nat.testBit_xor, hfm0, hT1_0] at e; exact Bool.noConfusion e
    have hT1_not_SPre : T1 ∉ SPre := by
      intro hm; rcases Finset.mem_insert.mp hm with h | h; exact hT1_ne_NT1 h; exact Finset.notMem_erase T1 LPost h
    have hSPre_sub : SPre ⊆ wPre.toFinset := by
      intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu; exact List.mem_toFinset.mpr hNT1_mem
      have h1 := List.mem_toFinset.mp (hLPost_sub (Finset.mem_of_mem_erase hu))
      rcases List.mem_append.mp h1 with huw | hut
      · exact List.mem_toFinset.mpr huw
      · exact absurd (List.mem_singleton.mp hut) (Finset.ne_of_mem_erase hu)
    have hLPost_eq : insert T1 (dropIf (!(decide ((fullMask ^^^ T1) ∈ R))) (fullMask ^^^ T1) SPre) = LPost := by
      ext u; by_cases hntR : (fullMask ^^^ T1) ∈ R
      · simp only [hntR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, SPre, R, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | rfl | ⟨_, hu⟩); exact hT1_in_LPost; exact (Finset.mem_erase.mp hntR).2; exact hu
        · intro hu; by_cases h : u = T1; exact Or.inl h; exact Or.inr (Or.inr ⟨h, hu⟩)
      · simp only [hntR, decide_false, Bool.not_false, dropIf, ite_true, SPre, R, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hne, rfl | ⟨_, hu⟩⟩); exact hT1_in_LPost; exact absurd rfl hne; exact hu
        · intro hu; by_cases h : u = T1; exact Or.inl h
          refine Or.inr ⟨?_, Or.inr ⟨h, hu⟩⟩; intro hne; subst hne; exact hntR (Finset.mem_erase.mpr ⟨h, hu⟩)
    have hliveFlip : Live1Not fullMask T1 T2 false kPost SPre := by
      apply Live1Not.flip (Finset.mem_insert_self _ _) hT1_not_SPre (decide ((fullMask ^^^ T1) ∈ R))
      rw [hLPost_eq]; exact hlivePost
    obtain ⟨k0, S0, hk0, hS0_sub, hlive0⟩ :=
      extractLive1Not_mono hT1_0ne hT1_fne hT2_0 hT2_f pre rawStock kPost SPre hpre hraw_m hSPre_sub hliveFlip
    have hsz : pre.length + post.length + 1 = C.size := by
      change pre.length + post.length + 1 = C.gates.length
      rw [hsplit, List.length_append, List.length_cons]; omega
    exact h1not k0 S0 (by omega) hS0_sub hlive0
  · -- Case ≥ 2: ≥ 2 NOT gates -> binaryCost ≤ S - 2 -> LowerBin2 contradiction!
    have hbc : binaryCost C.gates ≤ S - 2 := by
      have hsum := binaryCost_add_notCount C.gates
      change C.gates.length ≤ S at hsize; omega
    have hw0 : ∀ u ∈ rawStock, Avail crootStock (canon fullMask u) := fun u hu =>
      Or.inr (List.mem_map.mpr ⟨u, hu, rfl⟩)
    obtain ⟨vs, hlen, hbd, hall⟩ := compileBin_aux C.gates hlegal rawStock crootStock hw0
    have ha1 : Avail (vs ++ crootStock) (canon fullMask T1) := hall T1 hT1_mem
    have ha2 : Avail (vs ++ crootStock) (canon fullMask T2) := hall T2 hT2_mem
    have hge := hbin vs hbd ha1 ha2
    omega

def packW (ws : List Nat) : Nat :=
  ws.foldr (fun x acc => Nat.add (Nat.shiftLeft acc 64) x) 0

theorem knownBin2_nil : KnownBin2 [] := by intro _ h; cases h
theorem knownBin2_cons {b : Bound2} {bs : List Bound2}
    (hb : LowerBin2 b.1 b.2.1 b.2.2.2.1 b.2.2.2.2 b.2.2.1) (hbs : KnownBin2 bs) :
    KnownBin2 (b :: bs) := by
  intro c hc; rcases List.mem_cons.mp hc with rfl | hc; exact hb; exact hbs c hc

def boundOK (mask g1 g2 : Nat) (b : Bound2) : Bool :=
  Nat.beq (mask &&& b.1) b.1 &&
  (Nat.beq b.2.2.2.1 0 || Nat.beq (canon b.1 g1) b.2.2.2.1) &&
  (Nat.beq b.2.2.2.2 0 || Nat.beq (canon b.1 g2) b.2.2.2.2)

theorem submask_all {mask g1 g2 : Nat} {bs : List Bound2}
    (h : bs.all (boundOK mask g1 g2) = true) :
    ∀ b ∈ bs, mask &&& b.1 = b.1 ∧ BoundMatch g1 g2 b := by
  intro b hb
  have h1 := List.all_eq_true.mp h b hb
  unfold boundOK at h1
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

theorem mkE {m g1 g2 f c : Nat} {s : List Nat} {d : List Bound2} {fr : Nat → Nat × Nat} {lk : Nat → Nat → Option Nat}
    (h1 : Masked m g1) (h2 : Masked m g2)
    (h3 : s.all (fun w => Nat.beq (canon m w) w) = true) (h4 : s.Nodup)
    (hk : KnownBin2 d) (hs : d.all (boundOK m g1 g2) = true)
    (hr : dagCheckRoots2F m g1 g2 d (dagRefF c (dagTrace2F m s f fr) lk 0) s f = true)
    (hn : treeBlockF 0 c (dagCheckNode2F m g1 g2 d c (dagTrace2F m s f fr) lk) = true) :
    LowerBin2 m s g1 g2 (f + 1) :=
  lowerDag2F h1 h2 h3 h4 hk (submask_all hs) hr (fun _ a b => treeBlockF_at hn a b)

def p0:Nat:=0x346d630897c49d68081431894bca4600f
def p1:Nat:=0x34d34c6a95b6121c1
def p2:Nat:=0x254098da01488c153174bd9275d0101438c492f148c00f
def p3:Nat:=0x5dc0c2d147966124b2c235800c2be46d5e830ad51e5688d2b346958234abd1a55c8daac07954234a951a5488d2902694794ca35a74fa4d67247d3923c9c5a24e08d26e4693604c9a1a64ce1326604931b4c98c924c45326209930b449649e4b00f2560692a83492d27492d723949d0f85c86d1f424d12122890823483d1b41e8d20f26b070308351b416d460b6a105a36825a941257a0546d02a348141abf6d31fa098fc3447e0923f0091ee688f6b467ada8bd4d45ea6a0f104c78092bbe4d1dd268ec344759a93a84d1d1688e7352735a9396051c82d8e415c7200a38c131c209ce104c6a49c3524d1a8464d413e6a0993444d1978a0cba4c655a232a5119468cca1465fd1fafe8dd7e8c0bec50565a82aa1314d260a313d50da0a844d53a288971454aa30254491152608483740daea06d70ff26a7f34c3f8929fa534fd09c7e84c3f4211fa100fc8a67e13d3f01f1f80c8fb6887d9253ec921f60a0fb0487d2493e9229f48d4f949a7ca3d3e51c9f28d4f94627c23f3e11e9f08ecf846e7c2333e01f9f00dcf728a7b9353d8a61ea534f527a7a9353d0a21e80f0f40687a0243c5221e2120f08b8780383be2f1df14cef8a4779353bc1d1de0d8ed684764543b11a1d2d04e247e7123737da21bb148dc6a46da423651b1b24d4d828a6ba343591a1aad3cd569a6aa363549a9a9160d38c068b5233d2319a514c96b863935319ae18ad74c56b862460311ac187180c38a061b603022d181148bf4965fa432fa2d17d148bd6965eb432f52797a91cbd47c5e3442eda3176d10bb28a5d24c2e820172d64b96a25cb492e4a2970d48b78a65ba522d9a596cd0cb646c5b14f2d8a596c51cb62865b13f2d5a596ad0cb46965a3432c92e164490b18a05894c2c426160970b0248580242b91f95c8ecae46e572352b91995c0fcae06e56b492b230958d80ab8c055a6c2aa30154130a98c254c602a536152490a9048542352a09b14e914a646a531362989a14a8eca546e52a352949b14a0dca48b252359291ac146930a28c451362286311429b8a104850462281b1140d709f8a44f4622793713c9709e2484f0242749f93a4cc9d25e4e92527491936d709846e4c2352601b92c8fc9646e4b03f2581b929180948b049b5224a291251409168c48b44245231229108f6a247b49239a911b1488c6b04635422da5116d208b68c45b4422d251169188b4884594622ca2112d248928c43c5121d2e90e938858a642b5e215a91091708449841c5220d2f105580824b840c52206281011507f8bc3fc531fe290fe9787f4a43fa4d1fc930fe0a87f04c3f3601f8aa0fad407c47c3db5c1eda00f65707a4623ca511e51f0f28c8792743c9361e2290f1140784be3c2311d62f0eb14c758a43a9351d1a10e6d44726b038c601c62c0d3148686a433a5e18a300c31485f29c2f8461782a0ba1b05c6a62e349169228b2d785826a2bb5c159ae8acd70556962ab43151a58a8d0c5349829a4014a300a4d805249829240145a90a257850480271461342a0981b04b4802584c129ac894d444a48a25036125af0929584848823b4611da208e9184748823945119a488c514456a42245210d27085184424d820c62105370825b8408a62035e101a9080d38406842015e0f82f072918394881c9450e09286e978364bc1b1250d5a10691843468419c620ccb706497831078180440bc2305e1102d692164520b1a90571482b6a4151460a823054110290a814240099a884cd242648a130360981704b148256a412452091a9046d782228c1114408522842514208ba1034e0811a8400e0200680fa5d07cae03d1541e6be0f35e079ae83c8fc1e4760f2370791a83c8cc1e27e0f1370789a83c0fc1e0760f0370781983ad7c1d6a60eb4f075a583ad241d68e0eb45075a183a53c1d28e0e9450742583a10c1c49c0e24607092036d741b6a20d85c06c2803514c1a4bc0d24e06923034494198b60cc53065af032d6c196a60cb520652f83295c1927e0c9350622d83114c1869c0c25e06123030494178bc0bc5b05e2982f148176b60bb5305d2f82e95c1747c0b94d05c2702e130170840b84005a2d82d14c1668c0b25e0592702c494162480b0280581202a8fc154760aa3705519828d74146a20a25d0511f8288ec1446e0a23304e29826d78136a609b5204d2f82694c1349e09a4304d1f8268d4134660995e04a2f025164128b00945304a29025144128a0093530492f8249341227c08c53045a30229781149c08a460422f82114c106be0835e041a9820d481069e0834e041a5820d281068e08346041a1820d08104be0824f0412502091c1048c0815e040a301ed7c0f6a607b4903da281e5140f27e079370382701c1180e06c06b5d035a881914c0c6be0604e030230180d80b8b605c5302daf01657c0b2ae0593502a2d81514c0a6be05357028af0145380a0bc0503602629012d6c096a604a4c0252001257c092ae0494d0242901116c088a60435f021ab810518080bc0403601e2d80f14c074bc03a4e01d2300e57c072ae0394f01c9280e148070840345b01a2980cd38058b602c53015a900ad28056840295f014ab80a53c0527a0284a0122d80914c0469c0205e01027008118038a601b5f00ca30064f8030bc0184e00c230060d8028a600b4f005a5802d1c0168600a4f0052580291c0148600a3f0051d8028dc014660094f004a38024fc0126e0092f0049380213c0109600847004218020fc0107600837004198020bc01056008270041180206c0102e0001f
def p4:Nat:=0xaa4055202a9015480aa4055106a8815440aa2055102a8815440aa2055102a8815440aa2055102a8815440aa2055102a8815440aa2055102a8815440aa2055102a8035400aa0055002a78353c0a9e054f02a7815381a9a0d4d02a6815340a9a054d02a6815340a9a054d02a5855281a920d4806a3835181a8c054602a3015180a8a0d4502a1075041a800d3e0a9e834f01a760d3a069c834e01a700538029b054d41a6a05330a99034c41a6205310298814c40a6205310298814c40a6205310298814c40a6205310298814c40a6205310298814bc2a5c0d2e0296834b40a5a052d0296814b40a5a052d0296814b40a5a052d0296814b40a5a052c0695054a41a500d280293054980a4c05260293014980a4c0521168f854742a3a051b0a8d814681a320d18068c014543a241d100a87054380a1815090e83074180a0a0d050282814101a060d030281033fc39fe04fe067e833f409fa04fc067e013f009f60cfb027d033e809f20cf9027c033dc19ee04f7027b813dc09ee04f7027b813dc09ec0cf6027b013d809ea0cf5027a033cc19e604f30279813cc09e604f30279813cc09e604f30279813cc09e604f30279813cc09e604f30279813cc09e604f30279813cc09e40cf20278833bc29d624e90a74813a019d004e80274013a009d004e50e728139019c024dd0e6d0736809ae1cd7026a8535409aa04d502688934409a204d102688134409a00ccf06668533019960cc80e6383310398804c4026201310098804c4026201310098804c10e5f852fc097c0cbc0a5e012f0097804bb065d812e8197404b80a5b832d429680cb30659032c8096404b20258832b8395a0cab0a55032a4195204a9025307290294804a20a5005280093c149e024f0126c3936049a064d01268093404980a4c0126009300498024c0126009300498024c0126009300498024c0126009300498024c0126009300498024c0125c192a14940648872305918048c0246012300918048b06458122c09140c8a02450122809120c89024481224090e148702428520c2906048302418120c0906048302418120c0906048302418120c0906048302418120c0906048302418120818fe1c7e063e831f408fa047d023e811f408fa047d023e811f408fa047d023e811f408fa047c063e011f008f8047c023e011f008f8047c023e011f008f8047c023e011f008f8047c023e011f008f60c7b023d031e808f4047a023c831e408f20478063c011e008f00478023b831dc08ee0477023b811dc08ee0476063a831d408e80c730639811cc08e604730239811cc08e604720639011c808e404720239011c808e404720239011c808e404710638031c008de0c6d0a36811b408da046d0236811b408da046d0236811b408da046d0236811b408da046d0236031b008d8046c0235831ac08d6046b0235811ac08d6046b0235811a038ce0c6606310917848bc045e022f0117808b8145c022e0117008aa3c4e1e1f210b128464c1e16091900907f833fb05fa8cfbc67d81be715f10af7847a26bcf09e702f28479013c705e188f0c07840bc201e100f08078403bc19de00ef0076e2bb509d906ec0275c13ac09d30ce9027421b9f09cb90e542726139205c882e40171c138d05c584e281710138705c206e0826f833790dba88dc446da236c05b408d9826c4235f0dac8cd4c669253460d9f8ecf4266c3b2d259584c985644231f0d8d88c58562c0306418204c08260012fe097c8abd055e60aed197194b7465b80ad90d698cb3c45981ac51d5e90af015760abb015d02ac885620aab195580aa0354e0aa5094f8ca7c05381a9b054d02a5c350e82840d40089f824f22a7709388c9bc24da126815330498844aa6a53092902940249a1a4b09230a90844820a3d111b0e8d4146612320518048c0046002300118008c0045c122d0516028ac14540a2a0115008a80454022905140289c14462221091002878243a0a1b090d02860242a1a11110688818740421fe10fe047ec13f409f808fb047d023e219eb18f4847a013c041db14ec0675c13a429d008e608718638c01c408e200710038801c400e0086fc137c09ba10db866d4236611b204d8826c0135629ab00d48469c234a119e1cce04668233209921cc804638231a098b08bf1a5b512d2213fa8933248c32344914187faa3d891beb8d330631a2ecb152909a3c4a8a20150f040750c39841b070ca385c242896124807a603a0c18140a8604440210400c00001
def p5:Nat:=0x2f206178a34bc51e5e0492ef08d7713fbb09bddc0c2e846976a36bb0185c68d2eb46975a3cba8925d2092ea46974a34ba0925ce092e604974234b9d1a5cc8dae50497283cb8c925c8092e446971924b88125c68d2e24696fa50b849a5c0532df69d6f248b711a5bc4d6d328969134b6016dac096dd47d6e23cb6c92db4492d90496db44a64a25b48d29926b6ca34b541adb0132ab2696ba48b5da65364d2d32496914ca68925ac132992496a824b5124530492d469969924b41185a4532d109968344a5c9a532492cf29967034b3ca259e4f2ce07966824b300a59a0d2cc06965344b251a55253acb49d6535cb25a4d2c532c946964a4ea98a7590172c424961924ae41258e8fac624b61124ae01258a492b704960124b19a2548532c528962234b0d1b5848d2bb27b60935afca7d7851ec00615db41afd1b5744fabe6a35eb50af11b576d4aba2bd5ca36ae11a54e0f6b706b5013ea91a0d4ed06a207d5b248ad9a6560942b44615a84cac521568d12b324959024ac5a255e492ae04958346ab41255ed46ae6a356b50a952052c4f6ab2695604caa121556496aa04b55134aa49a5524d2a626954344a909254e092a02b953b52a882f52c4d2a626952b44a9092546092a12d95015ca91a954057aa36a54f85ea80ae544052a12d95015ca7c0a53c1329d09d4e04ca6ca25229429a26949a42a41285364e29a2694b24ea49215328ca9827d4b932a589a528912956a14ac50a5126526d129228948b46a40a351a9768c48347a3fa391bd1b1828c8a145034a2d20516d428a0994484ea24985104f68524943b41a189ad0a5128428b41156a0da8507182822494084ea049842517a534bcd81456c122cfcd521247b3aa378a91ad000de1269d0a3428f12743890a7f6bb3f35c939af49ad727c4911c2449d51acd05167d26b3e34c9d5234549126c29b339456ac9acf64963f4bd0da528e11e4e28c27a29ad69459ac9eccc4d5b925ad51259e4274f0132770853b04052016a64096758a718b52911a1c8e97a434a51da4e869214708fa1247af414f9d09eb584d5b825ad49259cc1f4e40c94705a988259c5a242a9b2424b90924c994a2ce04966f249370289b4124d89266b48b3523577ca24b21166949ad6a459a11ecce8e66646b32a3179caf3be4f1a824d2e83d9601aa1a0563e49f0ca439911fcc68f66247730a376b11acc08cde329cef93e69c934be0fe5e06ea202f4c013a180557a6bcbcb5c974a2cb84d56d0b52d84896ca64b45365927b2c135550294ae0c11c0352b944538362e4172560792a834950124251724f6b129a4493a2cc9b162498a90935091d1a4591b2128b928b5894d224a4122518b91d4518e6284a00e24f8bd2745393629474d3e1269d1cb4d8d926c56915dd29eed93d9309ac960ea4a06d0a46c921a0492d0a3a8b31cc589222a48e8d18c8d8d2954694a63b6d2646682d294e62c932e00d23549b142459151fc248f64446f1523590da2484972414a90924c8c522428d261268321452849a93b44f6318a520b527692748090a126991e234849a047e8da3b468d094d7649ec7c4d6128bd1e9458d5ae424d323c4691b35c8ed1a474d3e1469d1cb4d8e11b4548d5d829ecf93d8dc9ac6d162126a11ac60849b0314d72346a516a448cd2345e912184690194d8c8a2c6314a034bd0115e8c62f462d72270b9118508982e4441422c4bb14a558491ec548d60127b181358bdae44a172210a11735d8b5ae448172200a11646084a28456d621f081154608a628450d821e0810e84080629310936002bcc312689e2d44d14a25497122437fc27bdc11e238b51145287526442d2e206870fa4f87923c3a8fa174650e344859364289120f2490382881412436d1a1a6890aa6c849263ae5361928b089258389240c0a2040490c24c8349242e102166b30ab51851a4c24d05fe29b099457589fc24d498827b08c537f92f4209498849cfe95e7a8ab39a53a0f697073438351b41853e0b29705147824a1c104fd8f26703b4b819a1c0ad2e04686fe04f7a423baa0fdd98a2cfb5072ca73064f2034b8c09348089240314200298c01247fc263af145fe4b8e514e7f4923f8091f349ef8a497b521bd8905fb47ef923d7e91dbf28ddf846afba335bc26ab4115f607efa8374f817a5409df4692f93417ce30be4d81f18c0f826c7be303dc131ed8c2f64607ad363d4491e9048d0a4d7611ebd08d5e726cf193479922ba8935d0482e9a3d7951abc84d9e3268eca4f75d21b3e8f5e2476f0a377811abbe4d9de06e9e02f4a013bbb165d88a2ee35976dac3a6d459f6a0ed24c766313b0d89cb2dcebc6275937310931ca2dce6924754123a9189d36c4e935c724b73a31498849ae415e7423139e9b9ce4b8c424c71cb739a491cc048e593f72899b924bd8325ae412571c91a7407d2702ee345c719ae376571be4bade23d7151bb888d5bb29cbf9265d02eb860ddba2b8e123f7051bb745397e24ce003f6fc1bb7d181bd8b0de4506f1a9377149ba8a0dcb466e1a236a9b1b3498dba466d92236ad45b4692d9b416cda9365149b16b0d8354655a0348d81a16bcce358651a9326d419f698d7b4a6b9a435ad19ac688c8b406ad25354919a9488d414669ca2346d818b2a8be94668e2eb4cd259f682d294668e363085b1a48a2c635d68d2eb4493991484cf358641a834314da06bccfb52675a7320d35832bccf45c675263391499b4bccd560621ae32cd01994b8c315c6622932f141908b8cb454615aa2f8551958bcca45364e29314d358768ac925e645293109399049ac115e63c9331c0a98d04cc636062caa314d418947cc095e621ae30ed01862b8c2a31600af3089458347cc12326049d3004d97f8a4bf4505f52faf88c57b6b0bd4595e62c2ef15169094bdc5e5ea29af31497527abc1355a0252d00e977684bab595d9a8aead61748c0b9c585c82e2e215170068b94525c5a92e09796f8c0b7452588222d25b96d29cb6046590222cc1716b0a8b506c5a5a9ad0d2550068b324d59d22accd795727ab2935591ae2c29715f4a0b1b5d589ae2c09715e4a0b0b4b581a1aba53d5928eafb4b579a1ab853d5828eaa84254419230069578a0aea4c571202ac5315b8c0ad360565262b0901576a4ab15e5552029e1b15428ca706c52c2e2a6151520d8a50345452029817950098a7b59539a8a969354d48aa60364cc17296d794a4aca4a44521a328ed1141498a3246515222785354428a9c92550da4a82d053829aa11454ec9fa82d493f2be9b13d50229279145384b89fa4e4e8a72684913e8c29ea6c4f2312769b9364989d16e4e629a70d79376a49b34e4d5a1268579330bc928244c9232629112829a981454bc92a5c9792d4bc9595f4a4aba58495288a295b4249ca7255185296849446249cb724c97925078920444802e23a1511f0989184648822242d251f6829045247da923d1491d6a48e14645c362241710f0a88884c46c232341110e0b88c85446120228179130bc8bb51459a4a22d050e49a8aa454501b2260b9128a488b524422921ed490e6bc86946430a220317d088bc7fc5d425aca02d4cff6a27925f32526a169149b29a8514522c938ec17d098ba8434e3652799e92cc548e5da4341d1a8ca13c5f0962b04713821a0c0e1050682382f0f01587209c2f0468035d409a0a08975032b880c5f3fe2ea05155016be8035e3fdae9e297cde4a66c24f3392598891cba4867f23f3511e9fa8ecfc46e7da353e91994e53c9428e7c93f2909e9f04dcf726a4812f228938ea17c6a0a63204f178258aa11c4d0867b03f3d41d9e80dcf30662302f0ec1587009c2e0461481b0840b9e4d7cf16a67834f325a69ded2cee69276b473b1a29d6d0cd468269a3f30d1b9d453c8829a749473a0a29464fc9326e3e9271a4299ce12ce60862e83b1301985006ce549c7224638c921c4d74e16a26ea5d3491f9848dce00b86f8501701d8960ccde8a66ea5e371271b6918a229e6d1253662d9b114cd76bc6b35b355a99a8d48d34be6925733525182918c146c65a352c8af95655ca129e6893f2109e9a04d47c24e1d0290b41099f16cce8a666b4e3312f196918b12be551571ec9a994494c98bc6445b31e2998d148c56b66235330d2f98495cc149c5ba4d3051f1728c8b02be54957300a69005148f25a3d1271e49297e138be0985e8422f02017716cba8a65cb462e12f16e938af2be54157280a796c494b52485a0282cc12136d34a46824424d2c91f9628ecb046e57a332709f0f04986207e290371081786809cae6ba56b512b12e9568fcaa47654a372a1198c20fc5106e2082f0cc1394f14ca66bc52b53291a914697ca24a650a4f2812193e8fc8447a4f235275199385789128c489361c42f8800bc3204e4dc5e26a2c933160988a64bc5225a2892b140946a649a5f249269009149129c4893e1dc930e017c908a647b462392f11a9388c48c45c5f22a29912d7c886bc43b53219a910ad3c8469c41b4b209a5102d1c8068c3fb431f9a10fa97c7c49e3da4a1e9238f2918782bc3b9461d9af8ead4c7469239b451c8a28e24fc7026e2d83a1bc270dc1186d06c3635d1ada88d514c696be279460f89f0d01386708c330361962d8c914c636bc3115f184ab8c04d45a0942fc5b17a298bad7c5c6ae2d95e168a70604d8590bc2c03615e290acd6c556a62a24c14d200a457c512ae2814d13c290940c8270342745b13629898d7c4b6ae251460f49f0921784806c23c5b11a2988a9784449c21a46108af88255c4029e1f9250f82907a108260341e45b0ee29874d38398b61c4530dda906cd28356841a15f0ccab86453c3127a1804a0be2d85d14c2d69c1605e0ac27054118298a61435f09ca304c4f8250bc1204e08c230440d8218a61034f07da583cd1c1d6860e24f06d2583491c194860c23f05d1d82c8dc154660a14f04ca38244fc1126e0812f03c9381c13c0d0960604702c218140fc090760403701c1980c0bc050560202700c1180406c0102e0001f
def p6:Nat:=0x40aa05063b31990ec86600f
def p7:Nat:=0x60aa85123b719a0ec86600f
def p8:Nat:=0x346d630897c49d68081431914fca6600f
def p9:Nat:=0x254098da01488c153174bd9275d0101438c893f14cc00f
def p10:Nat:=0x1088e600102d8345a068b00d1409aa78314f04a9b179189da313340ac080570e5aa9c3453848c6f164dab71b562368dc6d188d6b11ad60358c46a570d22f18946302a853178a5a913358256c04917c912591c5e234bc401707c1a0dc521a46a328d4641b0c834186922ed445a290b35e166a42a91451a70a235134ba248d4489d8913712074240d845af88b491129620d443e2f07c520f6bc1ed483a29073520d6be1ad4c35a48634f0c68e18538309b05b5c0b6a216d402d2e0545f0a8a614d7c29a7853470a29c144d825af04452086be10578209b03c52068bc0d14818af03136058be0ad78122f82457046a408d080da781b4b0368e06d0c0d2781a470347e068dc09a5813430249e0491c091f80b4f0169602d1c05a180a4f0148e028fc051b8094f012960251c04a18093f01276024dc04998092b0124e0207804090001f
def p11:Nat:=0xd106883441a01d0068033c39c1ce067033819c0ce067033819c0ce067033819c0ce067033819c0ce067033819c0ce067033819c0ce067033819c0ce067033819c0ce067033439a0cc0e5872c1941c90e483203900c6163030c7841c015f86f07780bb0dd06e056c2b41571ab435a0ad05682b41562ab05582ac1560ab05582a07465a114e926493019804c025c32c19604b025812a19504a824c5260930480e3c31a28b145822c1141890c482241120880c38608b0027f0be0dc94dc46b1aeb9512a2349422150467a4392191cc425a42c094109844441a40a94068001
def p12:Nat:=0x43239852690a0820c9ec203483069040d1e4a9af812782a6bc049dcb1408387f069024d60018bf8257e6b0fd179d8a9ad8125a024ea54dd0a9ac812732a6b0049c8a9ab8127b2b2e254dc0a8be93b7c266c0079bca9bdd607a2b8f2d55d5a6b694c746baded55c9a6bc3457748ced165ca28bad6e74ac4e71b9ca3138d6270ac0df189b8ae36c5e6c28cd6551a89b3545e696a4ccd89a1ac32340676c0cd17d9525b245e634bcc4171841a304525f46ab29355d1eaf2355d06cb80d16da4abb415a6a2b314961af2bb52558bc9a97d5922a4a3d432be7054cac989392b2524e4207955a72a2352003c320494d2e921271f03c909351122a323d5246a8457cdca9981492a282a24ed409ba783a4e06c3c078600926b5f4c6928cd04d8a9a594b2f2764c4a4740f0b8124a6a238078580924c5e488a48ed7919a92015b352a636078540922c52446a47e56cd0a98d01e436be84d4d05a4a034f3f68e7c538f49b1e35c3b6a274d40e52e1c45f378a66cd7cd5a79a3473329c644d8c5af184522f6be5c578b49b164522b8bc55148a4af14136278be4cd78962f92457236a444d0885a79034b1f68e3cd0c75278e2471b47e348dc65a58c3431749e2c91c551f8a34f1369624d1c45a18824f0f48e1c8fc351b8614f0b2961451c24a18413f072760c4dc14998212b0324e0407804090001f
def p13:Nat:=0xbf89a5fa092f826173b50b9da05ca4bae52457282eb94115c84f2e36a171a3cb889e5c2d02e147970930b791e5b84f2da4796b13cb4d1a592492c08a16024cb00a056a902ab4b955950a9812543142a14994f940a652e532142972a14b850a502051e1028d4793fa409f51b4b2db25646d2b235952b04a11824f4732704c9362849a5024c4732524c925264925024908124351921a0c908fa4847b2423c9209f4904ca4807d2403291da248c9b2426892126c901a24805b23f6891fa6c8fd2e47e4a23d6891e96c8f4ae47a052394911aa408c52445a9022646d11050884a143e0d2144b90a150850284271461349d09a4d84ca742650a132810984e84c21422d521026907944834224068e9fe498fbb467dd233e60a1f2288f83467c0a73dd141ed258f54517a4123c28d9dd2a0ecc5e7652b3ab159c147ae02486f92e37c541be0a0dec516f52737a935bd29cde9426f42737a109bd080ddb546e4a23700d1b7088dac566d5ab363159ae49ed63436a9a3354919a7474d3a366951a330d19974b8c9344645a8b124a188028c0c605e9a32f4919796a2bbb415d8942eb14974028b98345c0942ded196f29cb73505b4962bcdb15c8a0a945a5423028e519448a4a22524f230276d45398a49cb5e4d0a32560d1298a08fd604762d235581068a28104640630201140fb6a27a04639e289ce908e08c06ed60365a41b2920d88a26bc5235d2f1ae948cd6da66b5d331a7198d34cc6986546132a289948f8ca4726514e328a1194500ca09c650423282019314cc868c64345321a21909b4c84ba6424d3211f1908f4c825464128320931900a8c80506402631da498ed04c727c63936319a498cd04c627c63136315a498ad04c507c62836311a4988d04c407c6203630d241848e8c2470612363022f18114cc08a46003a3001b17cd3cbe68e5f2462f82597c10cbd8b25e0332d5aa16a560b48bc5a2452cda5166d18b36885934a2c9a3964d18b249e592472c8a596450cb2096590432c628963140b14ba58a5c2c23095d164adac05645e2b229959148ab6b855a4c2ac94155180a96a854a4c2a4941520a0a8ac253c5929e2994f144a749c53a4a29d2314e908a669e533432962894a574a529c5294229096147584a347051238288161428e0a0474502382811b13cd649e6a64f351278a513c5189969e4cb472652313252c992864bd6025d2e12d180962c04ad602552e12a4a0948bc49a5924d2892650c8eac04725c236b011a9708c48645a4b22d21914914898b844b4422424110d288868c443442212710ed288768e43b4621d2790e91c872964394321c2590e10c864a842d6021136108580840c041d6020c9c105148828a04124d20926103184818c040359201a9900d4480692403432012c90094480286400431fdb60fe9707f4983fa3c1fc140fd1847e8c03f4511fa280fad907d4b83ea4c1f4940fa0a07c8a63e25e1f12e8f89387c49a3e23e1f11e8f84a87c24c3e02a1f0130f75887b4dc3d35e1e62f0f15b878ac43c36e1dc0c0ed588766dc3b3661d62f0eb14c758a43aa5e1d52d0ea958754a43a9291d4908e8d2c746863a24b1d1218e7148732bc399521cca68e407071268381341bd248de90c6f48237a3b1bd1c8de8cc6e48436b421ac1d0d4d2c6a68634d601a49a0d09446748632c52195290c8d486269230b4b185a18c158460ac02fd6217db70bed885d8a42e35216caa0b45385a28c2d144162b08af14456ac42b36e1589a0ab5b855ac42ab6e151a88a7178538a629c5214daf8a6d78536a42983a148aa0a25385128c2894413a28896d444b4a225453129af094d484a49225241125a5892d0c48ac02403411d2088c8cc448a22224210da1082d2440696203430feb087ed783eac41f5600f9b707cd883e06c1e4510eda10740d0390681c2590e129870944384961c2490e12186e948366a41a23a0cc220641383208c190440c6b0862d7831068185610bab105cdb82d8a416b5f0b5ab858d642c6a6163510b1a48585282b8a415b520a8220521382908c1484409229046d4c2369211a5908d28845148226a411241085a48421382108c10844082b08400d01fac40fb6e07db103e0d81f0680f3510791983b1481d6a40ea53072298389481c4840dc5306da9036d081a4920d245068a4032d38194720ca350641c030974184a20ba3f05d1d82e8e41746e0ba3505d1982e4ec172660b83b05c1982cd7c166a60b34b059a482cd1c158a20ab5d0552702a8f8146b80a351051a8028540140a009c5f04e2c82714c138a209b5504d2f826978134ba09a4f04d2702692c1348e09a4304c958264a8132500992604c918260ac130460945b04a29824d7c126bc09357049a902496c124a608c52045af822d6c116ae08b53045a68229781147c0845804229021140104b608253040a00201000f8bc07c5b03e2981f1480f6be07b5b03dab81ed4c0f68a07a5f03d2f01e96c0f4ae07a5303d2901e93c0f49c07a4d03c9581e48c0f0560782a03c1401e0980f0460734b039a181c5380e27c07136035a581ad0c0c8a406353030af0185700c2a80613e0309b0171780b8a605c5202da9816d0c0b2bc0593e02c9b01517c0a8a60535e029a9814d480a69605343028af014538098be04c53025af012d4c096a404b4b025a18125780929c04451021a181013808098040440201f0100d8078b203c5301e2880ed4c076860384e01c1f00e0d8066b6033530182f00c0f80606c02b5b015a980916c048a60235b011a9808d3804686023420102f008138038b601c5300dad806d4c0369c01b4300da10061780309c01453009a9804d0c020bc0104e0081f0040d80169e00b4b005a3802d0c0149e00a4b0052380290c0147e00a3b0051b8028cc01296009430049d8024cc01256009230042580210c01076008330041580208c010260001f
def p14:Nat:=0x19540caa0655032a819540caa0655032a819540caa0655032a819540caa0655032a819540caa0655032a819540ca80e54032a019500ca80654032a0194c1ca6065303298194c0ca606520728839401ca006500327839381c9c064e0327019380c98164c0326019282c8e1e4703238191c0c8e064703228590c2c7a3639131a898d01c621e300716878b40c5a062c0716018a82c5406290714818a40c5206270b138189c0c4c0e260313018980c4c06260312838940c4a06240710878801c3e0e1d0b0e818740c36161a070d0185c3c2e0617030b8185c0c2e0617030b8185c0c2e0617030b038580c2c0616030b018580c2c061507098584c0c22161103080383c1c1c0e0b0f05038202c1006080302878140c0616000f00018000c00060002ff057f80bf815fc02fe017e82bf405fa02fd017e80bf20df902fc037e00bf005f802fc017e00bf005f802fc017e00bf005f802fc017e00bec15f602fa837d40bea05f502fa817d40bea05f502fa817d40bea05f502fa817d40bea05f502fa817d40bea05f502fa817d40bea05f502fa817d40bea05f502fa817d40bea05f502fa817d40bea05f30af8857c01bde0dec0ef38b7885bbc25da12eb0973c7b9235c512df0f6e06b6a1db30ad807684fb343d9612ca0564c1b1e258c0ec6016243b0a258502c0896001b00058002bf835fc0afc0d7e02bd875e81af4057a02bc835e40af00d7802ba875d40ae80d7306b8075c00ae0056f06b7815bc0ada156a0eb38759c0acc0d6602b3015980acc056506b28158c2ac40d600aaf055645a9c5d4c0aa5055241a900d4802a38351c0a8e054702a38151c0a8e054606a3015180a88154306a18150c0a86054206a1015080a820d4102a0815040a7c1d3e029e834f40a780d3b069d814e03a700537069b034d80a6a0d340699834cc0a6605320698834b83a5c052e0296834b40a5a052b0a94074a00a5005280293054980a4c05260292834940a4a05250292814940a4a05250292814940a4a05250292814940a4a05240692014900a4415200a8e0946c1a32151416839b4142a041d0202808340019fe0cff027e853f409fa04fd027e033ec19f604fa067d013e419f00cf31679813c819de1cef0277033b809dc04ee0277013b419da04ed0276813b409da04ed0275853a429d00ce802740139c19ce04e50a720339009c804e402720139009c60ce206708338019c004e002700138009c004de0a6e8337409ba04dd026e8137409b614d80e6b8335819aa0cd406698334819a20cd1026881340199a1ccc06658332c099604cb02658132c099604cb02658132c099604cb02658132c099604ca066483320199004c8026401320099004c8026383318198c04c506620330c198604c302618130c09840cc106608130409800cbf065f812f4297a04bd025e812f4097a04bc065d052e0296e0cb7025a852d4096a04b4065a012cc196604b30259812cc096604b30259812cc09640cb10658032c0096004b00258012c0096004af0657032b419580cac0255052a8095404a90654812a4095204a90254812a4095204a90254812a4095204a90254812a4095204a806540129c194e04a6065301298094c04a30e5103284194204a1025003280093e0c9f024f8127c093e049e064f01274193a049d024e81274093a049d024e812701938049c024e0126829301497064b8125c092e0497024b0325419280c9402498324c0926049302470b23029121c8512418520818f44476123a051cc18e60473022fa911d887a541f7a0e06ff9e7ee3bf01df48ef8877be1bd331e902f2497900bbf25de84edc676623b301d70aeac375213a805d010e74371c7b736db788db816da0b6b09b30ad7496ae335215a510d24167e533a159a0ccc82660132d0d9506c78c63a0b14258982c40361e0b0e058292c10160022fd0d7c0abd825e032ec117600ba435cc1ae30d6f88b7815b812d7156790af52544daa1054e0aa5c5522328d1141949c914d83263252d90934e496124a05240491044821a3e0d1a148bc5452322709128488444343a19050c02860042e0a1311078883424180a0c010504824141202051100887f833f619fb00fd027e413ec19eb2cf5807a813d209e60cf18678423b439d904e90e74803a209d004e782738139619c614e1086f8437811bb04dd806e4237009b800da086c0435a19a814d40069c134c09a408d0086647330099704cb80658132811892cc306614130a018308c0065e862f0117704b80e5bc12dc096e00b6825b012ce29640cac1854c5298394810a208504327c19342895144a02212f8f9407698390917b38ad40509826090e3386c14350418c70b64052242492108707440351419840a89042481a1c00b20001
def p15:Nat:=0x18fa40c792063e4d31e0498e824c74a663a4c3024a18aa30c25286248c3074a180240c4118638933152818da4cc4820638d431b6818b13cc50986260f31106187928c389261a0a30c0498d12ec64916300bb170458b13cc55a86288f3100618993cc49a06228f31026187a3cc389e6160530d4798613cc2c0a6168d2fe6a182a58c11ac5fad430a2497e350c242860b1630808182458c1c2060c49b098a18424cc1ca060c903046a17fb44c152260a973042a17ca34bfd2c5fad42fe6b17e350c0c12604542ff8b180940c0a28602933000817f458c00a05f6936fa48b7c026bfd2e5fc142fd2a17e050bec205ee092fa0817ca3cbe1205ee572f746d7b35cab91a5ecdb2cd46976234bad225ea8daf446b72234bceb0548982be48174230bc8a85e7582c64c14e240b9d185de142a86995726cb352e5188f2a86994623cbc4a05da102c32c150950b8c905e0132f28c156c58bc5a6584982a04a171230bb820590946c14a156a49a9920de28e6ea46360160a7ca85c2482f009966468bbe285dad32bf4c14f250b81185dc502cc4b363a51a9520d3a902ed47374a31af9305389428c4614826cbb1265d6932ea28174840ba1a8dced068f4bd6fa5db991f5ca8f6e44797193eb88995ba4aadb24d7083eb80195b20aad504d6fb44b792e5228f2dc2516d124b60145a8092de4d95d23cb5c145a60928c6895423caa1a6518d12914d95d25caa1265bad12dc4d96b028b6da25b45b2d20296cb44b61365ae972d62516ab44b50b65a6572d202968944b45245a0512bc4c14da50b412059e112cf49167044aed30532942ce48154350aa1a0d7d5b2cd8b146258b351b558da2c94894c360af91e598142ab4b34ba51b2ca15940d2be68d5d25caa1265188c2be8a346242af9a34f0546aa6d14b360b252e590542c70a155459b1a28d8a93ac449b6194eb08a1582502b82555a126b002757e10abe68959924af9aa56e4a2bd2695e144aec22564492ba47536051ae522572932b62515c346add235600a6b12495b028ad4a2568d1ab22b95994eaca285624b2b047158451abc12550d02a86a55746ca722e518922ae46d56368a9d22554d829c47956950ab22f55695aaa8ad4e346a4536550932904d946230a722951e97a8c4a554a3daa124538d1a6b0a34c368a59b054e972a62a152850a622cd49146934bb47255a8d27544936a129d50142a7c2753c10a9d0814382a9f813538d127d0494e354a493650c0a29b2894d034a642253115a976ad4b4569fc1452a93e9468742828a4da352491a88253338399f01251e8d291475482369dca0d1e8d28d4a945a6ca101451cd1a6607346a5ca0c14518d128b4d945b51a28145120528a25144814a21b65040e2888c142a6ca113250ed1a8648d41129a15a8cf60928468341928a0a29502052800693f9289f9a34f85727d29d3e3509ec964f4db2792693cc509e2304eedb2788b53bb6c9de304e4db2764c13b1469d49a4eb14a744a53946c9ce2ece212a738c1380389c9a8ce314a706bd37a609bca34dc0d26d06936c509ae304d8db26c6d9365609ae2d4d40da6aac1342509a41a4d3146676bb333559a0234cf182668a13295a995a8cc89426408d2f044980364c60d2638a331242984364c2906618c130251982b04bad825c6a12fb48969a04bc9225d8a32d242972294b697a5a4a515b5e801a93209799c4a4c245286d2943490e194a2e2a416fd1fc868ed8c4732523764519b388c5e669cceb4263927338909a5684e224270d19bc2dba596daf036c899af4b0d76256b8c8b4e911a6b38d32224d308a617752cb76946574952b249955244a491a44483292369291ac54dba176c50a360795af384d49be6a12bb4e959a6caad325168b2134262da049491a5148ac8a3e9091eabc565542a31d9498dca0a561a5210c3198498bc20c8714e296bcfe352791a7328d099c47cc5a3d554a1a4414ceb02710c6995230bb9166538a328b4e90da6b18d32284dd10a6985931426986124c0f1a5e7712cb82949bd4a2de2509492737e9365247d28a39925194908c6474612814e93ca149c5024d09d2604292c2049514e154a4e0242911a6c84d298b69124b46921a2c8ed11a74dd2326d6993640697a454bb0125c6fd274889364347d2123d574acaa65463a2931b141904954804a23f24c9506948030c641262e0831f02a8f41447809a0f6c2ed3596e5a8c76d263a6831c93e8e09b41cd85d96b2dc3518dda4c6cd063527d1a13687db4c1ad85b76a319b498c9a0c620fa3006d0f369831b0b6cd462f693173418b41f4580d9908a913b588ad2440f5b619ad9134598962c37f145916b2ce3586fda8c0e9862a47514a388a11b40d5b2278bd1345389629320d799c6a50ea5981928c480ea2306cd2c6c761acb68d462269f10b47881234328fa1f0970f04341c1dc3b166084a8eba4967920b188e59c4630e03341815c331458e49cce2427ac95416945d6492cd24366520b348ce0a482eb23b66519baa8edb2466d8a33866b6400d621b6a8ce2586112a4089321a2b0f89288662f430915f825503b6d85da53f8d221668d0ab4481d36c0697a024b8c8a526fd273229099c480fb92a7c09423e185d46b2d8351845a7c28d2a1368f093468152ebfc9561149f0824772d22ab8565522a6a895183ca5c1c50d47276a31394cc98bf24adf6254f792683425c1810d04076f502b39c09c171460a8a104a5d8212e40f185a5693034597b89340b582014b0c6a507d4943da492048bd01c5380a29308d799c69cc6b4d74d24b2a9051e0a700b5c73d364009319c478fa1387fc94397581fe8c0c725c7f5203e64a18d6b8feb54689363f8931f2270f61347ec943f40a1f9ac2fc4597de29bed145f549cfa24a7cd233e49090c086f48297a010be2d3df0686f5a437491db5e8cdef8a2f735d7b8aebda539ec284f592d4c4b63d64b1eaac2f4a387a11c1de1b1e7058f146c639a23cc8e1e18dcf046c6fe3130d175c58b8c8b49671a437ed05864a2f2a3a7911c3c68d983698f1359785a9bc0d458e692ce3417451cb068c5df294ef146611b637f14d846bcd2b4e72922398911d86b2ea351775a7bb8d1ddb48ce2a3e768a5bb250d45276d9a54762b03a0db1d74b8c623475a3036a9b1d52c0ea56073db63a69719c470e91287462f356911d04b2e7a5163124b38905ce286a212b716293209799c4a4b502a7352cb96945ae482d6a417351db968cdcdac0e625c72028397581ca4b8e495071c2839290dc8496e3a437162f38c91542276c112b5ec1538b1719d690e23446a136338921a5488e18485c81430cd75c2694ca348705a3380d11a74dcd526d69936330995914c4c325d6fd2733491591484ce240540a8af40a971050da3596c1a8b76d3dbe694deb476f1a3352975974aadda4f6e923b32915b9296dc1435049db024ad290b28e85347028b6e12db60868183b4041c9e60c57e056bc82a5b8131ca04db54a8da560679ae3469b19c470b802866a30b33181b34d8d91606c430361581956b8d126c6711835e4e16f050d74526b628358935ab498d54616a63033e9a18f4c0c2a4e60094a000e57d052bc0285b4123391798f8bad435969da9b4cd45a5692d234368d2cb449458547ed094353c99a804ad1b0a6d0043408159c804d9f6d8cf25c675263388f177070cd82866a30b33181988a2cbc506413632c940ff072be0295d81431edb1966c8caa5c651263264a175070b60346481432314d904bcc7a5d6392731a9358c47cc5a3d538a1b144a98924c8d0536201530e098e3026c356261537308d79838bcb582660ab7303589806dcba0384b0ae2e60e17f030bf5625f5b72f8d997b8bcbd4535e6292f0979774b4bb2565d5292be54d74252b99215c9a5ae2d0d70496b7a435a919add1496b69ab695e5b0a92d65356a25a7605c5a80e2ce57169268b315e594ae2c24f168268b3a4959921aca90564476b1a3958919ac28c561484b034257c1d2b8d455e696aeb435609f2b95815a2d8ab93c56c9a2b494557482aca43562292ae949566a4a9361541a8aaad254e682a8b51551a5aa6d0d4d27ca9561546b029cd4950ac4a7b6e539b129b1494c6a4a134152caa27c531476c2a3360515aca82d453f2d89e95e4f0ae29453939298a4946520a228f585468a2a2d62511b72864d142adca0d62501b727ed45396829f45e4f629a791493b6be9d35e4e5a92700e9372a899b604c8b62605793629c9714c4d4a3268511312d899c514b4ae258571326a2973414c528a6114d2f6bc973524b524a58905296a295b4b4a9a1a4a0f929ac09385c4901e2500d1274829223149919a4b1452448491b4247db0a3ad45226928d341471a8a42d2d206868c03e47eb0a3cd791a6a48ed62472b0236db91a6c48c83646228a2ed09140d88b03444c372241b10e0788a8344512ca2694d124a288a4b44124a1e90d0e48287252435a92188e8fe0d88584441db4a08d85036a280b503f4371f81b0f90b88504e3e0262121190808883d61419af20a0d104ac281d62409b7203149006be7fb573f9ac9fad4cfc6a27db493e1a09f4528f98a47c3523dc221e6d40f20dc7705c3d8271da130f508c7a0443c0361de1b0ec0b879c523c9a99e2d24ed682782593bd289dd148ed6a47624139db09cad44eb69271b41380361bc170ea09c6e84c3a4231d0110db07c6c03639eb09c6d48dc0bc6d03c3981a1cb588e46dc71b6237c371b20f0e206c70834381a89bad04da4826fa3337a291bad48dc4a66ca3136e299b4948d94846c45335da91acd08d28bc6125f2d1299aa924d448a44a3134ca40c44c45a25628923349a7166944a049e442433451c9a08d4410a2678380c81585208cce4ba66a513052f97a964b24a658a5127d2793092487486432413311f9368f4cb476652393251b9908d4c74663da311a4a48c250c602826313b314998b24ac50246240591002987e144c4076618330c41585008c2002657c5f2ea2f15b174c26be60b53301a597ed24be68e4db412f12c95e94cad4a24ba3b215198b04a44f2425ec512f1ae934d3c9669646b47211a1976938ba47c1c84b0d0218600ec270665cb5c2e1a896ed40ae4ba582412551d9068ccb62a05a8502d22f967164b28a658c512bdaf95ad74b06aa4cb4f251a5918d1c8268657a5f2b92f15a974ac49e55a4e2a92595291ca84863da421a0a58be50c572762b1391389989a4c4a72565312a29494148498a32461f0530e02586610c2f076130332881594208c1f0265045b27e2993cd7c9d6bc4e35726da90f4d3c9169c3c34d2692d93294c934923d2431e12085c0a4250424c45225daf92cd6c956ae4a35324da69249789147c3815b1aca98aa4ec4c2664845823e2911d1408d4b6462531e5269028c48b280450402262f11116c878a643452215af908d6c836ae413531e9a78f0d348168a4025f1fd2f0fc96c7d4ae3e2531ed290f493c7949c3c24d1bcad8d454c5e2862a13b12c998ee4ac762462385b0f42985a0ec2c0721203308c188ea0ac74054398281c8130e208c1e0263834b1bda18dc5386d27c361361ada58d4d0c698a43435319caf0cc570652a83213e18c9b0c5178618a63045217da98bcd0c5d2bc2e13e16c9b0b517c598a62c35e15da98acd48556962a34314caf0a4538518be2845313daf09cd4c4d6a42634b12da18945784929c2445111da188c138450982204410c1f0840d8418b2204530fe2887cd4c3d6861e04e0ec1f0740d8396b61c3530dc2f06c0f83506c1a35b0cda986516c318a61835b0bda985cd382d686163420ac2f054138298b61445309dad84cd4c2569c1234308da10441782109c1045307da983cd0c1d0bc0e04e06c1f0340d81969e0c34b05da382cd0c1549e0a24b04d2382490c1147e0823b03d1b81c8cc0d2960614302c9d8144cc092560412301c2580c10c050760203300c1580408c010260001f
def p16:Nat:=0x3b5ce14245e614145640e0b4f2d2cb472d0c01f
def p17:Nat:=0xf1e38e9b5628c974a8601
def p18:Nat:=0x14d125a1535c90a10d6a22f334270a0d15941c234f36964d1c5a1801f
def p19:Nat:=0x92d322455855b9c0486cd11545c521413c544e8e139344e0e1257e475b91d6246128ec563b150dd62271509858251508c692318c8c612316c8c592314c7c5b1f14c745b1d14c6b55191786345181205b6d165b0534f14d2c534714d145343131bc4c631316c4c591315c435e104d03c610e18035630cdb8335e0b5ac2d630b1b82c6208db81d6206140156b0558c136e04d781134040e00c5f0316c0c570314c0b5f02d6c0b5702d4c0b4f02d2c0b4702d0c003f
def p20:Nat:=0x7e0fc1f83f07e0fa3f43d97b0f61ec3d8792f21dcbb8770ee1dc3b8761ec1d47a8741e81cc798730e61cc398730e25c0780700dc5b4751e82c2f7caf0dd1b29606c0580b01602a9d41a634c298530a434829052098d1d60b4107e4f49d1b55664a691b2123c66ccba1612663580e001
def p21:Nat:=0x9ed125b6e9ed3274559a12a6d6e991ba5b6e96d12604896d11b4527ad49e343851b2535895172037290d0248507ed89db5291151cb7e70df1f36c8e8e231348a0e2246a871a21568895fa1d6e85589bc6f82129b57c81159fc547cdb1b4597d589b45e7b151d37c6cd51a13478161903877151cb7e70df19934620e1d4697318dc4616f16db4596b14da45b6714d945b6314d7d6e4adbd83555f178cb5f24d4d73455a121636d565b1236f38d8cc35f22d4d534f2cd354b4b50d1d3b454cd0d2c6f4918d1c5b451650c572d145035e3e4d0f46136db4e8603958cdb6e34d78cd6b3158cbc6e2d188ab6e295887b5d26140956b2358c836e1ed7871341a0e0645f1716c54571314c435f0ed6c33570ad4c234f06d2c134702d0c003f
def p22:Nat:=0x29f8aca716d29bd18a6e4d29b4aca6b2469a01da6305695928a454828f11aa3705e8dc13a236b287e349ff0767e42c9f90527e1a09f74627dc259f64667d4919f507e7d41d9f32967cc159f30527b82d9e327678c2d9e305678c149df05e77c139d805275c1f9d706e74c1f9d306e729229ca09a70c1f9bc6e26e9219ba05e6e8139876a26041f97a8d25ddac9716b25362d94cac252e2d94aac25222c9336be4ca3092e6a24a9ac9286a2499ac9256a2459389124824392290446a40da88ff6a23eda28fa6a23e01f8f806e3de308f56a23d1208f06b23be308ee8d23b2308dc6e2365b88d4ce234f388c78e22d6348b16b22ba2d8aa6a22a4a88a08d227a2d89d8d22562d8948d22513c8884722112e882ad62092e880ad61fe2d87f49e1f80d87e0321f22d87b8b61cc0d8702521b92886e2a21a40d86503218ca4863032184a48610321641c8574f6150948524a6139bc8496b21042582509609230824086088288144a2034a580d0560341480c0c602a3780a29e028a580a0de0281a80a05e0281680a0560281480707e01c1b8010c6001b07ff2d5ffc157ff051ff6367f8075fddae7f7075fd8147f4055fcc0d7f2059fc8147ec05dfb0137e96c1f9c1f7e706df91207de6c1f70247db29df56b87cf6f1f30277cc08df05a87bf699ef9267bd8b5edda87b56b1eb6b57ac8b5eae2d7aa4a1e8d3579f501e7c407998c1e622e7978c1e5ab57966b9e562d79549de45a878c6b1e22b5788471e1dac7816c1dfdb177f07ddfc1b77a481db40d76a075da6387698c1d6dae75b075d64b4752255d452c74f8e5d39b874c24dd2c9474a501d28c0748031d140c743301d09a97394a1cb1a772c699cb0a772c09dcaec072bae1ca9387256c1c79a971e4f1c6db871b6a1c5da8714681c354070b481c28b97076a1c1c996fd6c1bc1a06e6499b91b06de4a1b75a86c76d1b1dac6c0ad5af4a76bb8c1ae62d6b5251ac62d6af8c1ab5ac6a76b1a91a86a38b5a89a66a06b1a7e2d6938d1a4634691035a363468c6b1a309568b8d1a29ac6876a1a1a346858d1a14bc6814a19ea2d6798b59e1286728b59c6b866a8b59a634666501998c06626a1986b56594c1942bd64fad593d2e64d6b1929ac6444dd9109664405d8e8a86352a18a01c6264b1898946214a58852861e4c18752b61d4a9862346178b585b38616ac1856b06158b5852b06148b584e34611ae1810c06036b180d1c60327180c1c6024a17ea375f98b57e2b85f7ae17d2385f44c97c9305f14ad7c52a5f06b9792305e38c1789b85e16a5785a85e0ad577dae5de8c177a285db8b57622d5d66c17562d5d5299749225d08d173e345cf471736345ccaf1726b55c8af170dac5c08b56fe345bd8b56f2345bbad56d62d5b16b16c49c5b08b9669225998dd6652659948d6652259909d664235988b565eb8596ae164a385924c96413058f8d963d2b58f4a9639ae58d6b9630a458a6a16262d5828c1606b55808b95fe2d57d8c15f1b057b8d15ea305798b55e1a95786a15deb55766b95d62d5746955d1295744855ce345734f15cab55724b95beb856dad55b5bc5638d1586b55608b55812755f8b5579285578e154e345518e15423054f8b952cc054a4a1519c0543af550d2d543059506bd53f4a54fd28536f014db385365014d8c052f6914b93a52e2e94b54452c3114a540522b0148ab852150147d4451e6e5479a951e4f14694051a301464b95190e1451305114c141a305056a140a384fa8b53ceb54f2af13be344ee9013aeb54eaaf13a9444e98d139e2d4e68d13993c4e56b1392b54e44f137a384da8c13662e4d88b534d2c4d3051338c44cd2f531d284c28d12f8a74b3ad52cabc4b27112c6b54b14f12c52e4ab6a12ad284aaad52a62d4a949d2a2b54a78b529d354a749d2782149d06d2652b49946d2489549205523dac48eae523a2d48e49d236b148d6c522dac48a8d522a2d48a4ad2292748a46d21eb548725521c944852e52122d4844e1210b84818b52009c4800351fc1c47e0351f00d47b0511e4b947803d1e00d4774a51dc3c4770591dc144760a51d0394710a51c0b846f6e11b8a546d2a51b42846a6811a4b94672a5198b94658e5196314656f9195ae46449517ab245d075171ab45c4ad1711b45a255168944594a515db1457111159284554751549c44d0a5131ac44a8b511eb04468b5119264460551082543e0710ec1443a0510dc144350c50d2384334910cc954324f10c8154310550c02142c6990ac284290e10a1384276b909c9d4264a1098284234b90893c41f0550741541b0950682541909d06425418ce10623041705104da84100a50363240d4950314440b4b501d3c40627d0189b405055012384004f0ffd3c3fe6e4ff2b03fb6f0fec9d3fa6a4fdda83f70b4fd51d3f5070fd1b93f3250fc81d3f107cfc41b3f06bcfc01f3f006cfbda53ee8c0fb6303ec0c4fac2b3e50ccf94313e46c0f90af3e40bcf902b3e36d8f8c213e26d8f889d3e18d8f84a53e10d8f84143df0a4f79ae3de48cf78a33de08cf75ae3dd084f71ae3dc29cf709d3d9480f60313d70acf522d3d40b4f4da83d2698f46293d1694f42303d00b8f352f3cc6e0f2c2d3c54f0f14153c48c0f0e303c2ad4f022e3c049cf00263bf900ef33d3bcae0ef0363b9070ee22d3b7050ed9a93b4050ecab53ac8c0eae2e3aa6b8ea6b53a3498e8c153a2498e88953a2054e84213a0084e7e2d39f6c0e7da839f4a8e7c1939e098e6c1b3966b0e553c3936b0e46343908d0e403c38d49ce322d38c49ce2e3438b0a0e29393888b4e21393884e0e20383876b8e1d1d387470e1c9d387074e1c1c3864a4e19283860a0e162d3844b8e0dbf3834f8e09273814a4e05283810a0e02b53808c0e012f380484e002037b6b0de2343776b0dd62d3756a4dd41d372ac0dc62d371498dc495370ac4dc22d3706c4dc0a636c294d9dae367270d7b3835e8e0d762d35c6e0d6da835a8d4d6a2d359698d6229358694d5dc03556b0d522d353254d4c14352254d4814351254d441434f8d8d3ca534d0b8d1cb9346254d0db93436c4d0da93434f8d08bc342034cf11e33c278ce8b83394e0ce4b83384a0ccda43334f0cb91832d6c4cb5a932d4d8cb49132c2f0cb00d32a254ca095326294c90a53234e0c8ac1322034c880c321af4c840d321030c8141320058c741f31a304c64a9317494c5cb33166fcc593f3164b4c4d3c312074c381530dce0c30953074f0c193c3036a4c04ad300270bfdc02fe6e0be5b42f9074be1b52f827cbe01f2f6900bda382f58e0bd6322f58c0bd49f2f38d4bc9342f24b0bc8152f1510bc13c2ef6a0bbd3c2ee2d0bb80d2ed6c4bb5a92ed4c0ba2302e48ccb90972e40ccb8cbe2e32f0b88972e12f8b84bc2e025cb7cc62df310b7cac2de0f8b783c2de090b75bf2dd2fcb749f2dc4dcb70b72dc0dcb70172db254b68b92d84f0b5c0c2d447cb509f2d4278b4c9d2c808cb1e2d2c70b4b0da82c129cb01c02bf6e0af82d2bd8e0af1b42ba8c8ae41f2b88c0ae1342b84b0add3c2b56c0ad5a82b54c0ace2e2b06b8ac09c2ad6b8ab22d2ac4a8aae342aa8b4aa8ad2a58c0a85242a126ca84992a06b8a812e2a048ca81222a0480a81192a0460a80ae29f700a79b829d2b4a6c9d29a4d0a692c29a254a653c299254a61c02972d0a5c0c2966c0a59302958e8a51b32946a4a4cc42932b0a4495291050a3eb528f254a2c952860f0a16302848b8a0ab52818b4a051d2808d09feb527e8b49ed412778c09dab5275ad49d53c26f4a49b6b526a8b49a92626a2549a5262692549a4152678b499ca62662989980d2648b4991b02646a098e2d26329898c0d26225c9862d26129c97c9725e25c9749725b25c962bc2576b0959ac256274958972546b0950b92536b0946342508d09411d2502f09400d25003093dac24e8d0938a524e2649389124c6c09262d2488b4921a7248498920a62478d091ca42464e49122d2444e0910b82436b890d1c24327090c1d2424a490928241ae09062d2404b88f62d23c8b48ecae23b0348e2b52382f08e0ae2378b48dca62366fc8d93f2362fc8d6b52354b88d5212352b88d22d2342988c82d2304708c01d22e05c8ae2d22b0b48ac2c2288b489ebd227ad489d2e2268d489a2d22649c898172258b4894a62248d48922d224298885302208f88812b2204a8881292204a0880ab21f4b88763721d6c48712e21a8dc869b121a06c8649c2184b88601421749885a372166dc859a721626c8581b2154e4855382132b084c2d2124708489c212070842b220f4fc83c1720e6ac8393720e4ac8389720e05c835b120d6c08344420c8b482e2d20a8bc82a2d20a0bc826ba209ae0822b52086b881eb02078b481d382072e081b40206b0081928205694812302038b480a38201700800c01ff8d87fda41ff2907fc251ff0907f9b01fb6fc7edb11fb6947e2b81f86e07d9bc1f48e07cd3c1f19007c2311f08c07beb81ef8b47bb3d1ed8b87b2b81ec8d87aeb71eb8bc7ae2e1eb4987ac271eaac07a6b81e9ac07a2b81e84e079d2e1e64a0795a81e469878dc01dfad477ab51dd8dc7762d1dd6c4775a91dd6847722d1dbad476da41da8b4769a71da4c8769261da478768b21d94f07652e1d94b0762bc1d8690761441d78d075d1e1d72ac75b3d1d68b0759441d64d874e2d1d26947491f1d18d07453c1d06b073eb51cf4f073d2e1cead47393c1ce4b8738951cd4f07322d1cc0b4729ae1c98b4725381c84a071a361c6490711b11c38c07042d1c06f06f53c1b72e06dc381b58e06d12c1b44906d0141b3ac06cca81b30a06c93c1b20546c6b81af6c06b8bc1ad0f86b41e1ac0b46ae401aa8c46aa301a9ae06a62d1a8cf469e2e1a709469ab81a68d8696b71a58bc6962e1a5498694a61a509c692b01a38b468d381a2ae0689b81a24e06852e1a06a06812819fad467e3819f8c067d1819e8b4676b519d4f06752e19cad46713c19b8b466db119b6a466d3519b4d066d2719b05c669b019a2606673d199ae0665a01990d86522d194498650a61938d064a2d1914e46453818fad463dae18e8b46393918e4e0638b818d6b86351c18d2706341c18c4a46312818b4b8625351888c061eb518769061d2e1858e461535184ad461230183700609401816c05f5bf17d6945f51e17b7045ed40178af45e1421785045e1401783085e0c01776d05ddac1774705dc9d1772705dc1c1764c05d5bc174d005d1c11746f45c9261718e05c53a16f6985bda416f5185bd4516f5105bd3516f0585b93c16d7045b5bd16c2d05b0a616b9185ae4116b8e45ae3816b8c45adc616b4885ad1916b4605a8c616a3105a8ac1696f45a13516824c5a0171679005962d1648d858e2e163490585b61614705849c1604a45812815fd0057e4015f70057ab815e6e05793815d4d85712e15b8c056db015a6f8569aa15a6a4569a815a4a856928158ad45612e15846055eb51576b855d2e1568b455927155cf4555441554d8552b51544f05512e153afc54eb51536b854d3d1534bc54d2e1528b45493515249c5492615225c5481715203c546b51508c05411814f6f853daa14f26453c9114ead453a3014e4605312014c46052dbe14b6cc52d3314b2cc52c9a14b26452c9814b24c52c9114b0fc521b0145ad45122d1438b450da714349850ca61428d0508a4142078506b513f0704d09d1338c04c62e1310984c4241296904a5241292904a4241256a44933d123ad448dbd1236bc48c1e11a498468a610c46c415a8103ad440d2e10348440d2010346440d181032b8405a51006b03fda50fd2943f4250fc2543f0150fb25c3ec950fb05c3ec150fa0343e40d0f80583dc160f56943d4a50f50943d2310f44c43cab90f28b43c8a60f20343c6350f18b43c4a60f10343c2b90f08b43c1390f009c3c0260f00583be2d0ef0983bc160ee2e43b8390ed2e43b4390eb2a43ac290ea6d83a9370ea28c3a8230e94b83a4210e88dc3a1b70e86c43a1a70e84dc3a01f0e806c39d2e0e729c39ca10e725439a370e66dc399a70e64dc3989f0e626c38ca50e3094388950e2054386b20e1034381ab0e003437eb20df4a437c3d0df0f037c170df058379ab0de0d0378160dc694370250da498368150d98b4365270d9498364170d9054362b00d88a4361a50d84a435d260d725435c150d68e0358210d50983522d0d46ac351a70d409834c390d20e4345ae0d1474340290cd0a4331b60cc4dc331290cc48c331210cc474330b70cc08c32cae0ca6a0324ae0c9298322370c86dc321a90c869c321370c849c3211f0c846c3211a0c82dc31d390c70e4319310c409430e3a0c38e430e380c38d430c390c24b0309240c2254308150c1ac0304290c06b43013e0c04f43013c0c005c300150bf6a82fd350bf4d02fc170bf0542f9390be4d42f8390bd2782f40d0bc4a42f1210bbaf82eeb20bb6b42eda90bb2b42ec3e0bb0d42ec1e0ba6dc2e9ab0ba4dc2e92b0b96e02e1a90b86a02de300b76942dab50b56bc2d5ae0b507c2d41d0b46982d01d0b38c02cdaf0b36b82cc9f0b307c2cc1b0b28bc2c9a70b26982c89f0b207c2c6280b06b42c1a50af4bc2bd2e0af05c2bc150aeae42ba2d0ae6a02b9340ae0e42b4be0ad2b82b40d0acaf82b2b20ac6f82b1b90ac6c42b1b00ac4f82b1290ac0a42aeb50ab8e02ae320ab8c02ad2f0ab0bc2ac2e0ab05c2aa370aa8b42a9ab0aa4dc2a92b0aa49c2a8260a90e429e2d0a70e4299ae0a64742981d0a50a428c290a2ad428a300a26c8288210a06942809f09f8b427a2b09e6942792b09e48c2791f09e27c2789709e0ac274b409d298274a409d0342740c09c8d0270be09c2f02702909b6b026d3709b2dc26c9709b08c26ab509a6bc268be09a2f0268ae0998dc2662d0996dc265ab09969c265370994ac265270992dc264a709927c25da5097294258b10948b42512609425424e2d09349c24d2609325c24c95092ac024a29092694249290922c424526091254244150908e023e2d08f29823a3508e8b4239ab08e298234a608d0342340c08c8e42323808c4ec2313908c4d422eb908b8d422e2d08b6e022da808b4d022ca708a8b4228a608a034225390884e421d290848e4212310846f8210220834f020c950830502049708047c1fd3707f4841fd1d07f2dc1fc9707f24c1fc3707e0b81f4a707c6981f12607c0b81f02607b8dc1edb707b69c1ed3707b49c1ed2607b47c1ed1b07b4681ecb707b29c1eca607b27c1ec9e07b26c1ec3707a4e41e8b90794c41dca50768ec1da3a0768e01da350762ec1d8b90760ec1d52c0754901d4950750541d0a90736fc1cdad0734f81cd3c0732541c9350724d01c8970722541c63b0718e01c53b0714e41c53507148c1c43b0702b01c09e0700341bd2906f4841b9bf06e4fc1b92d06e2f81b89e06d6ac1b2bf06caf81b2b306cac81b1be06c6e41b1b306c6c41b1b006c6ac1b1a906c6a01b13e06c4cc1b12b06c4a41b0bf06c2cc1b0af06c2ac1b01b06b6fc1ad3f06b47c1acbf06b2f81acbd06b2f01acad06b2b01aca506b2901ac0f06b0381ac0d06b0301a93906a4d41a8b906a25c1a89306947c1a41e0690581a1b8066694195af0656b81949f065274191a60642741892f0624b818897062254182b90608b4181b805f2f817cae05f03417c0c05eafc17abe05eac8179be05e6cc179aa05e6a4179a805e4cc1792905e2fc1782f05dad41763205d2b81722d05c6ac170a605bad416db205b2f016cae05aae416a3505a8b4168a70596b81652f05948c165210590f81642e059058162bf058af8162b20586f8161b30584cc161290582fc160b30582bc1609b058264160930580fc15d390558b4155390546b81511d05427414d290528b41452e051254144140500a813eb504f8c013ab504e6941393c04e4b81389504e2501362d04d49c131bf04c4fc1311f04bad412d2f04b48412d1904a8b4125a504927c1241f0488b4121a704849c1211f0478ac11da50474ac11d2304747c11cab04728c11c9f04725c11c9304707c11c1704647c1183404609811824046058118140458d01152504547c1143e0450f0111ac0444dc110b70442741109704424c1103704405c10eb50438bc10dae0434b810c3e0430f010c2e0428dc10a2d0426dc109ab04269c109370424ac109270424981091a0422dc108ab04229c108a604226c1083704209c1081f042054106bb041ae4105bb0416e41053b0414e4105380410ec0feb903f8d40fe2d03f4e80fd3903f4e00fcba03f2e00fabf03e6f80f9af03e6b80f91e03e4740f91c03e2780f89d03e2700f81f03e0780f81d03e0700f6be03dacc0f6b203d6cc0f52b03d4a80f52903d4a00f42b03cae80f2b903cae00f22d03c6e40f1b503c69c0ee3003b6940ed3103b47c0eabf03a8fc0ea3103a8bc0e93e03a4bc0e92e03a4980e526038af80e2b20386a40e13e0374dc0dd230374840dabf036ad40da3e0368e40da320368c40da300368b80da290364f80d9320364b80d62d0356a00d2bf034ad40d22f0346b80d1a60346940d1a40344f80d13d0344f00d1320344bc0d12e03405c0ce2d03369c0cd350334d00cd270334980cc9703305c0cc0f032ae40ca2d0326e40c9b503269c0c9260318c40c4be0312b80c4a6030af80c2b20306a40c13e0304780c11a0302f80c0b20300ac0c02a0300a00be3702f8ac0bd3702f4ac0bd2702f48c0bcb702f2ac0bc9702f24c0bc2302f0880babf02ead40ba3e02e8e40ba3202e8c40ba3002e8b80b9be02e4f80b93202e4b80b92202e4800b91a02e4640b91802e2b80b82302dad40b5ae02d4b80b4be02d2f00b4ae02cae40b23502c8b40b1b902c6d40b1ab02c69c0b12b02c49c0b12602c47c0b11b02c29c0b0a602c27c0aebf02b8fc0ae2f02b6980ad2e02b0f80ac2e02b0980aabf02aaf80aab202a6fc0a9b302a6bc0a9a902a4fc0a93e02a4cc0a91f02a4780a91b02a4680a8bf02a2cc0a89f02a26c0a83f02a0f80a6bf029ad40a63e0298cc0a6320298b80a5b30296b80a53f0294f80a5330294c80a52f0294b80a5230294880a5210294800a51b0294680a5190294600a4bf0292bc0a4ae0292940a43f0290bc0a42e028afc0a2b50288bc0a1ae0284b80a0a60280f80a03c0280b80a016027ae409db9025ae40962d0246b80911d0242740901e0240740901c023ac8086b20216a4082b50208c80823001f8b4079bf01e4fc0791f01dad40763201cad40723301c6cc071b201c6bc071ae01c68c071a201c4b8069a501a4c40691f01a27c0689701a07c0681701a03c0643601809805c3e0170d005a2d0166d8059370164840591d0162dc058970160dc0581701603c056b50158c80543e0150d00542e0148b4050a701409c0500f0138b404c3401309804c240128cc04a310124cc049310122cc048b10120cc048310108cc042310106b4041a50102cc040b10100cc0403100f8dc03db700f4d803d2700f49803c9700f25403c1700f05403a3600e8ac03a2a00e4ac038a300e2840382300e0840363300d8c4035a500d4cc0353100d4b40352300d47c0343300d0c40323700c6dc031a900c69c0313700c2d8030a700c2980309f00c2780300f00c03402e3700b8d802e2b00b8a802d3700b4ac02d2700b48c02d2100b2dc02cab00b09c02c2300b08402a3700a8b4029b600a6c4029ab00a6a8029a900a6a0029a600a4d80292b00a2dc028ab00a29c0281b00a064026370098b4025b70096ac025a70094dc0252700947c024b70092d8024b50092d0024aa00929c024a600903c0240d0088cc022310086b4021a50084cc021310084b40212300847c020b30082c4020a300827c0209700824c01e370076dc01da70074dc01d2700747c01d1b0072dc01c3600709c01c2600707c01c1e00705c01c160068dc01a360068ac01a2a0064dc0192b00649c01923006484018b70062ac018a700628c018a100625c018930060dc0182b0058dc0162d0056d8015ab0056a8015a60054ac015260052dc014ab00529c0149b005264014930050dc0142b00509c012370048b4011b70046ac011a70044dc0112b00449c0111f00446c010b700429c0109f0040dc010360040d4010340040a8010270040980101700405800e370038b400db70036ac00da70034dc00d360034ac00d2a00349c00d2600347c00d1e00346c00d1a0032dc00cab00329c00ca600327c00c9b0030dc00c2b00309c00c1f00306c00a370028b4009b70026ac009a70024dc0092700247c008b700229c0089f00225c008370020d80082d0020a8008270020980081f0020780081a0016bc005a50014bc0052300147c004af00128c0049f00125c004930010bc0042300107c0041700104c0040f00102c0003f
def p23:Nat:=0xb3402cd00b3402cd00b3386ccc1b3302ccc0b3302ccc0b3302ccc0b3302ccc0b3302cca1b3282cca0b3206cc61b3106cc21b2f8acbe0b2e8acb81b2e02cb61b2d82cb41b2d02cb40b2c86cb20b2c82cb20b2c82cb20b2c82cb20b2c82cb20b2c82cb01b2b86cac1b2b02cac0b2b02cac0b2b02cac0b2b02cac0b2b02cac0b2b02cac0b2b02caa1b2a82ca81b2986ca60b2982ca60b2982ca60b2982ca60b2906ca21b2806c9e1b2782c9e0b268ac9a0b2682c9a0b2682c9a0b2682c9a0b2682c9a0b2682c9a0b2682c9a0b2682c981b2602c980b2586c941b2486c920b2482c901b2386c8e0b2382c8e0b2382c8e0b2382c8e0b2382c8e0b2382c8e0b2382c8e0b2382c8e0b2382c8e0b2382c8e0b2382c8e0b2382c8e0b2382c8e0b2382c8e0b2382c8e0b228ac881b210ac840b2102c821b1f0ec7a1b1d8ac741b1c0ac6c2b1912c621b170ec5c0b1702c5a1b1682c581b1602c580b1602c580b1602c580b1602c580b1602c523b119ac460b1106c421b0f8ac3e0b0f82c3e0b0f06c3c0b0d8ec303b0a8ec2a0b0a82c2a0b098ac260b0982c260b0982c260b0982c260b0982c1e4b0782c1e0b0782c1e0b0782c1e0b0706c1c0b0702c1c0b0702c1c0b060ac142b0486c0c3b0302c0c0b0302c0c0b0302c0c0b0302c0c0b0302c0c0b0286c0a0b0282c0a0b0282c0a0b0282c0a0b0282c0a0b0282c0a0b0282c0a0b0282c0a0b0282c0a0b0282c0a0b0282c0a0b0282c0a0b0282c0a0b0282c0a0b0282c0a0b0282c0a0b0282c0a0b0282c0a0b0282c081b0186c022aff8abfe0aff06bfc0aff02bfc0afe86bfa0afe82bfa0afe82bfa0afe06bf61afd06bf02afb86bee0afb82bee0afb82bec1afa86bea0afa82bea0afa82bea0afa82bea0afa82bea0afa82bea0afa82bea0afa82bea0afa82bea0afa82bea0afa82bea0afa82bea0afa82bea0afa82bea0afa82bea0afa82bea0afa82be62af982be22af78abdc1af60abd61af506bd21af482bd20af482bd20af482bd20af406bd00af402bce1af382bce0af382bce0af382bce0af306bcc0af302bca1af10ebc21af082bc20af082bbe2aef82bbe0aef06bba1aee82bb62aec8abb01aeb86bae0aeb82bae0aea0eba61ae982ba60ae906ba40ae902ba40ae902ba40ae886ba01ae802b9e1ae68ab962ae506b940ae502b902ae402b900ae402b900ae402b900ae402b900ae402b8c2ae286b881ae202b880ae186b860ae182b860ae08ab801adf0ab725adc06b700adb0ab6a1ada82b6a0ad98ab641ad80ab5e1ad706b5a1ad682b5a0ad682b5a0ad682b5a0ad682b5a0ad682b5a0ad682b5a0ad682b5a0ad58ab541ad502b540ad486b520ad406b500ad30ab4a1ad206b480ad202b480ad202b480ad202b461ad182b460ad182b441ad086b420ad082b420ad082b420ad082b401ad002b400ad002b400ad002b400ad002b400acf86b3c1ace86b3a0acd8ab341acc86b320acc06b2e1acb82b2c1acb02b2a1aca06b280aca02b280aca02b280aca02b223ac70eb182ac50ab121ac406b100ac402b100ac402b100ac402b0c2ac20ab042ac102b040ac102b040ac00ab000abf86afe0abd92af22abc82aee2aba8aaea0ab98aae41ab902ade3ab592ad03ab28eac62ab08aabe2aae8aaba0aae06ab42aad02aac4aaa86aa81aa986aa60aa80ea9a3aa682a962aa506a940aa502a940aa486a920aa482a901aa386a8e0aa28aa881aa10aa840aa102a840aa102a840aa102a821aa006a800a9f86a7e0a9f06a782a9d86a722a9c82a720a9c82a701a9b86a6e0a9b82a6c1a9a86a6a0a9a82a6a0a9a82a6a0a9a82a6a0a9a06a661a9906a640a9902a640a9902a621a9882a620a9882a620a9882a620a9882a620a9882a620a9882a620a9882a601a9802a600a9802a600a9802a5a3a9606a542a9502a502a9402a500a9402a500a9402a500a9402a500a9402a500a9402a4c2a9302a482a9202a480a9202a480a9202a423a8e92a343a88a6a06ea8106a021a7f0e9fc0a7f029fc0a7f029fa1a7e069f42a7b8e9ec1a7a869ea0a7a829e81a790a9e21a778a9dc1a76869d81a75869d22a738a9ce0a73069cc0a72869c05a70029c00a6f869be0a6e0e9b80a6e029b61a6d829b60a6d829b60a6d829b22a6c069ae1a69929a41a68869a20a68829a20a678a99e0a678299e0a678299e0a668a99a0a658a98a6a618a9841a5f8e97e0a5f8297a2a5e8297a0a5e8297a0a5d0e9721a5c0696e1a5b0696c0a5b0296c0a5b0296c0a5a869681a59869660a59829660a59829660a59829603a568e9562a548a9501a54029500a54029500a54029500a538694e0a538294e0a528a94a0a528294a0a528294a0a4f9a93c1a4d8e9303a4b0a92c0a4a869262a49069240a49029240a480a91e1a468a91a0a450e90e3a430690c0a430290c0a430290a1a42069080a3f968fe0a3f828fc1a3f028fa1a3e828fa0a3e828fa0a3e828f81a3e028f80a3e028f61a3c8a8f20a3b8a8ee0a3b068e82a390a8e40a39028e40a39028e40a39028e40a39028e21a38828e01a38028e00a370a8dc0a36868da0a36828d81a36028d61a35828d03a330a8c82a310a8c02a2f868ba2a2d0e8b02a2c028ac2a2a868aa0a2a068a80a29868a22a28828a20a28828a20a28828a01a280289c2a260a8980a25868960a25828960a25068921a24068900a240288c2a23028806a1e8e8781a1e028780a1e028780a1d868760a1d828760a1d828760a1d068702a1a128680a190a8640a19028640a18868620a18828601a18028600a18028600a18028600a178685e0a170685a1a168285a0a158a8560a148a8520a14828520a14828520a14828520a14068500a14028500a14028500a140284c2a130284c0a130284a1a12828481a12028480a12028480a12028442a11028421a100683e1a0f8283c1a0f0283a1a0e8283a0a0e828381a0d868360a0d828360a0d828360a0d828360a0d828360a0d828341a0c0a82e1a0b8282c1a0b0282c0a0b0282c0a0b0282a1a098a8241a09028240a09028240a07128163a05828160a03168082a00127f849fd0a7f029fa8e7e819f88e7de29f68a7d439f40a7ce19f28a7c819f1867c609f1827c609f1827c419f0867c209f0827be29ef067ba19ed8a7b419ec867b209ec827b209ec827b209ec827b209ec067b009eb867ae09eb067aa19e98a7a609e90679a59e58a79039e38678c19e30278639e10678219df8a77c19df0277c09de8677a09de8277a09de8277a09dd8a77229db8a76c19db0276c09db0276c09db0276a19da0676809d90a76409d90276409d78e75c19d68675a09d68275629d58275609d39274c19d28674a09d28274a09d28274a09d28274a09d20674809d20274809d20274239d08274209ce1673049ca1272619c90672409c78e71c19c68671a09c68271a09c60670a79c28270a09c28270a09c28270a09c28270a09c28270819c20270809c20270809c18670609c18270609c18270609c18270609c18270419c10270409c10270219c0826fe29bf826fe09bf066fa19bd8a6f609bd826f419bb126ec09bb026ea19b98a6e419b7126d449b38e6c839b10a6c409b0866c209b0826c209b0826c209b0066bc29ae866b819ae026b619ad066b219aa166a619a9826a609a9826a229a8826a019a70a69449a48669019a30a68c09a28668439a102680299f0a67a199e8267a099e06676199d82676099d82676099d82676099d82672299c0666e19991666029970a65829960265049928e64249908263e298f8263c198d8e636098d82634198b1262829881261659850661219838a60e09820e606197e9a5f8197e025ec6979125de3975165d02973865c45970865be296f065bc096f025bc096f025ba196d8a5b6096c8a5b0196a8e5a8196a025a8096a025a8096a025a61969825a60969825a60969825a60969825a60969825a60969825a60969825a609698259c5961ae58419608657c395f0257c095e86572495c0656a39589256019570a55a19568255629548a55209548255209548255209548254c39528654819518654609508a540194f86538394d0a52299470e51829450a50a59410e500294002500093f0a4fc093e0a4f8093e024f8093e024f8093e024f8093e024f6193d064ee393a8a4e439378e4dc1937024dc0937024dc0937024dc0936864da0936064d80935864d60935064d21934064d00933864cc1932864c81932024c61931824c03930024ba392b1e4ac0929124a409278e49e09278249c19270249c09270249a19260649049240249009240249009238648e09219247e491f0647a191e06478091d86476091d82476091c8a470191c0246a391a0646809198646039180246009180245c29160a45809160245619158245419150245409140a45009138644e09138244e09138244e09138244e09138244c19128644a091282448191202448091202448091202446191182444191102444091102444091102440290f0a43a190e06438090d86434190b1242c09098e42229080641659040e40c29028640629018240609018240609018240419010240409010240028ff863fc18ff023fc08ff023fc08fe0a3f808fe023f808fe023f618fd063f408fc863f018fc023f008fb863ee08fb823ec18fb023ea18fa823ea08fa823e818fa023e808fa023e808fa023e808fa023e428f80a3d658f3923c648f00e3c008f0023c008f0023b848ed0a3b218eb8a3ac18e98e3a608e9823a608e9823a608e9063a408e9023a218e70e39c08e58e39608e31638c08e30238a18e28238628e10637e38df0637448dc0a35e98d59234a68d10e330a8cc0232c28c79e31e08c70631448c38e30e08c28a30438c00a2f848be022f428bb122ea18ba062e048b5962d038b3862c838b2022c428b0862c018ae122b048aa122a808a98629a68a50e29028a28e288189f9627a289e06276189c0e26848998625c58960a24e58938224458900a23e188e0e234288c0a230088c0222a38890e22408890221c48860a21238840620468800a1fe187d921f0387c021f0087c021ee187b821ee087b821ec187b021ea18790e1e21876921d438738e1cc1872861c81870121bc286e861b8186e021b8086e021b4286c861b2086c061ae186a8a1a62869821a038678619a28668219a08650e19028630a18638610617e385c9a16e285a8a16628588a16018570a15828548e14c38530214a18501613e184c1e130084b8612838498611688448a11018440211008438610648408a1001840020fe183e0e0f4283c860f0183a8e0ea08398a0e41838860da4834160bca82e0a0b4282b8e0ac18298e0a608280e09e18270609828231a080681d9606a68189205e281592042a80e1602e580b0602c08091202218069201a08050e00e38020e00427ff8dffa27fe81ff817fc11fee17fb05fec07fa85fea07f989fe607f80dfde17f515fce37f381fc267f005fbe17ef05fb447ed01fae37eb05faa17ea05fa427e901fa217e70df9637e391f8a27e10df7e37de0df6c67d98df6227d691f5a07d681f5627d581f4e47d289f4057cf85f3837ca9df2627c981f2607c905f2407c901f2027c709f1447c409f0277c005f0007be8def627bc89eee27b991edc57b511ed217ae35eaa77a799e9837a48de8e27a01de7a379aa1e54b7938de4c179301e4a179205e48078e9de36278c0de2e178915e20278709e12578291dfe677e89df6277c89df0177c01df0077c01df0077b09dec077b01dec077b01dea177a81dea077a05de0477709dd8277411dc8477109dbe376f05db8276d85db2276b0dda2576789d9a276491d8e276289d86276089d82076081d7e275e0dd76175c89d72075a15d64275901d62175881d60175785d5a275681d5817548dd4e275381d4e075305d48274f95d3a274e81d3a074e05d34274a19d24274901d1c474685d16274505d10274401d0e174191cfc573b21ce827388dcdc373495ccc373209cc4272f8dcbe072d91caa672a05ca2372805c9c272701c9c072701c9637240dc8e172381c88372185c82271e15c76171d81c76071c89c72071c05c6e171a89c68171a01c68071985c6037168dc4e671305c44470e95c34370b11c26370889c20170709c1827048dc12070405c0c270209bfc66fd11bf216fa91bde66f689bd436f311bc636f00dbba36eb1dba066e785b9456e501b9026e385b8a26e281b8436df8db7c16df01b7636dd81b7226dc05b7006dc01b6276d881b5666d489b5016d309b4c06d209b4426d085b4016cf85b3c16cd8db3226cb0db2826c719b1636c489b1206c30db0a16c189b0416c009afa36be81af246bb89ae646b80dadc26b701adc06b701ad826b48dace26b289aca06b015ab086ab85aac16aa85aa626a791a9456a38da8a26a189a82269f0da74469b11a6c069a09a62369599a52269389a4a269091a3e268e89a36268d81a3416899da20368329a04467e959f4367b119e82679099e21677899dc1676099cc6670959bc366d119b0266b859ae066b819a836690999e36668999a06639998836608d980165f09978265c8d96a46590d96026570995446548595016538594c165285942464f8993a264e0593046489d91e2647059182645099086641858fa663d0d8f0263b858ea263a058e04637098da1630358b8462c118ac26298d8a22628818a016268d89626248989206230d884462009876561a1d86426190186216188185e26178185646148985206130d846360bb182a26071d80a96010d7f485fb117ec05f9117c8e5f1097c025ec217aa35e81578ca5e20978425dd9d76685d88976015d70975445d48574e25d01d72ab5c90d72215c80570e95c1156f675ba996e435b78d6da25b4156ce15b3056c825ae9d6b625ad816b605aa996a625a88969e25a78169645a58169035a28d680559e8d66c759a096604597856564591a1644158f8d63a258d89634158c8562e258a0d609058185600357e115f61578a95de2574995bea56e0d5ac65679d590755db557415599d55685521d540454d1952485478d51a25450d50e35420d5061541814fe453f814fa253d894f6053d054f0253c014f0053a8d4ea053a814ea053a814ea0539894e605380d4da35350d4d02533854ce0533054c63530894c0152f0949ef5260d48e55220d47c651aa546815188d45c35168545625131544825108d43a4509a942225069141435040940c25028540244ff0d3fa14fd893ec54fa093d884f4113cc24f2853ca04f1893c224ee913ba04ed0d3ae34eb053a824e9093a214e8813a204e70d39c04e58d39604e58137cd4db9d36c14da8536434d90135c44d51135404ceb533054ca1132424c42930654c1052fc44be092e0c4b6112d234b3892ce04b1912c224af0d2b634ac892b014aa1129c64a60928e54a11527c449d1126e3496a9246a4908923e248d91230348c0122c24862921804839520a2482052042480091fe147d911f0347b851ee047b051ec047b011ec047a091e42479011e40478851e20478811de2477051dc04758d1d60475811d60475811d60475811d03472111c80472011c804708d1ba446b991aa246a811aa046a811a62469811a41469011a02468011a00468011a00468011a00468011a00468011a00468011a004680119e14678119e04678119e04678119c14658d19414619d18224600517e145f0517a145c1516a34571d15a14541514c245111140244d9512c5444b5104743bad0e07434210c4642e950b8142a9d089141f1904f740fa1019340585010340210ffe53fe0cff043f89cfd663f580fca63ee24fb233e72cf8c83e110f7a53dd88f6a63d90cf5e33d498f4c33d208f4233cf0cf20e3c708f1443c408eeb33b798ed643b488ec853abb4e9e83a514e80a39ba4e5c939510e4c438cb4e24738520df8e37b94de0737420dc8436d28d9ad36588d86835da0d64935694d3cf34930d12934388cf2e33a14cda73350ccce333098cb0932a8cca2432690c80d31d94c687314acc42830464c10030118bfa52f834bd842f0acbb092e994ba032e708b9252e30cb72d2d72cb5442d38cb4452ce94b3622ca98b0ee2c114b0022be8caf432b828ada32b50cacc42aa48a9c62a510a9212a290a65329520a4e328fa0a307283c4a02627e149ec627a849b1d262cc974b25b8c964525428948424e20930424b8491c924608908823f948d93233188be722c1c8a082242086d22198c847020f1483252099881e4205147f6f1f8a87ccb1f1107b671e9a07a031e61078c61dcb476661d61c744a1cd9c70781b6d86bee1a554667718ed861ee183a05f0f17a105d4a1702859d216418563714fc8528b147184fb1136c04ab8126a04734118a043570fdfc3e2a0f70c3ca90f0903b470eb8c3aa20e79839260e38838260de90362c0d70c34c80d18c34410cf8c32aa0c81431840c4102e560b4a42a5709ddc2513088dc1f95071e41978059e01378043d00df802d540858013ec0255000c40001
def p24:Nat:=0xa82056a08aca7c6c2a05b4a80076a0118a7f4d29f8aca7d0769ed2ea7d2469f014a7c0769ec14a7b0569e934a7a0769e928a794929e52ca794829e134a7846a9dd34a766d29dc17a7604e9d41ca754929d534a756b29d12ca748d29a638a730529a2b8a678c29cc1da6b052995b6a6e05a9a814a646d29c82ca710529c1a0a6f4629b825a636da9b519a624ba9b091a6b07e9a81da690669a4a5a6805699c14a660529982da612b69542da650469812da542b69949da640b698c15a6205298534a606d298417a6004e8c9a0a5e2f2970b4a590329753ca5b4d297c14a5e07e9741ba530469701fa5b06e96922a344668f518a5909a9601fa564d295c25a576e295534a546d295921a5505e95013a300569442ca520f294d34a3d05294da8a5009293c24a5207e9440da518d2940b4a5025693c15a506b293cb4a4f6b293930a4c2c293530a4b2c293a2da2f09e936b0a4c8b68b827a4bac292920a4a8b292518a4846290d2ca488c2925afa474b691525a488c291da8a44492918a4a466b2915a8a444d29111ca2c076911aca436a28d495a2b05689c0ba2a0768cc9da40ae290938a3c6828fdb6a4109690520a3a4628e5a0a4048a8e118a3e4c28fd1aa3e6a28f518a3d6a28f1a2a3b4d28eda8a388c28c821a374b68d92ca3a07e8e41ba3405e8e230a376a28d524a364828d534a330568d5aca348c28cd2ca338d28c9a0a328c28c538a302e28c5b8a306e28a01ea2f4e28b8b8a2fce28bb38a2d4628b630a2d8e28a02ca2c4b28b13ca2c8d28ad24a2a2568ad34a2b6b28a93ca2a8b68a518a296a28a0a8a276b289024a2607289dbca230928941ca278d28881ca264f28952ca268b689634a244d688d25a248b688926a238d28893c9dd6c2884b095f03658539a184e287439a1c0e236940a1b1028851c9dd2726f82d95e03687d1b98906e8812ea1fad68792e9ad0ba87495a1c25285c1ca18052876b59ac2ba8682ea1c8b686d27a1909a8680da1903286138a172e28622d9ab09e85e2d9aa09e8401da1047283c1ca166ba8391ca122728341c95907284414a1603656d29a144a285428a1525284c1ca1405285128a132a2570a1a120365640ca11032840a4a0f0325640ca0e2928340ca0c0328301ca0b4f682835a0a25255014a09112825299544a2821bca074b681d24a076b28182591903e4600d91703e8163ca036f28089c96507281425a048c280c219656a280828a010925941c9656a2805289f38e276c21a000667cab8a002967fc159fe0527f4319fc06e4540f9e34da780b79d824e6ec379fb06e7e81998804e4440f8a202e7f2379e26da77d379d746e6e8b79fb29e7e8a591025e7e4379f806a7dc179f605a7d4159f405243c0f90e03e7cc1f9f206e4340f90c03e7c4319f06c27bc299ef2d67b8159ed0527b0199ec8da7a8149eb0da7a4149eb0767a9ae9e90767a01490903e79c159e6036794169e40524181d9050364189d904036778a59b909678c179e204e40c0f9e16c27792c9e007e77c1b9de482775b09d906626da09dc09276ca78ec25e7681790105a400168ff05a76ab88eb682765bc89b072738949cf052758b49d22b2760279d708e61c199c9036754b49c8036750bc9d34f2710948980527509598f056759a89d30666181199a09e755a69d449a74e2d9d26a2744349d16b2741399cf4e2738389d0ad672dae9940ba73e2d99609e73a2d9ca49e735289cc4d672d409ca102726309c6486261208ee4663f9189c40827222e9c78c2715209c308271ab59c56ba6482e9c48b670d279824d27052d8e903e709a89c1492700b19c16b23f1b09bf2c2701b19be292394159c0ad66fd1c8fc2726f9ac8e10366f5b09bc6c66e52c9bb07e6e81b8e003e37c0f9b94826e02e9b40526dc369b3052378159b80366da309b58c26dc1d9b68e26d63098d0766c89c9b46ba6cc1d9b22d26c53c9b03026b8b19b12563700f9b04b26bc0c9ab5026b0409af8e6364b99ae6e23601598506a6a5239ad24e6b0949aa0726ac149ab5026a8c09a74726a40c9982726a00c9a7302699a99986a266c959a52926609c9986a26952899e4f268e309a2ae2686389a027e32c0f9a469e68da69a229e67c9f9a109e3280f9a0b0267eb899c4826793899d6c26713099c6a666d3c9992f265cac99829264c0c99a6e2665a89986a265da0996502655209942e664da899226630c158c1052645b08bc0962b00d9904b2641a098b0b66282598f2f26101198f49a639b098c0926352898c6a262c9998a2662a00e8a703226da098b8d262db498a6b226c9c9892565e82c96d0725b814989ad6614ae9790ba61d1998829e60c359800d24041697e0d23fc169878c26193c9780b23f8149864766109d9770925a4169868b65d82697d0d25a01697c0f25d42c91b05a5d0249852525981c9670525cc2c9650925c82c8980526113c9710b22ec149848b65c02696f05260e3097b0b2609249826b2604a49816b25fdb09806a25fe2d97e69a5f4a497c0365f5ac97c8b65ec3c97b25e5ee3497a2c65ea349790365e0919784765dcb49710765d40d9740325e2349762f25ddac9762565c0159758d25d1ac9722665c4918a303a5cda89728d25c6349702f25bc3c96f4a25b93896d2e25ba2d96709e5b62d96609e5b12896b8b65aab88fe2762ec1d9692f25a0ac91b0365a62d9688d259d40966302591218984822b9198bb462595a8964ad658d3094b6f25393c8e80f64b13591a2d64089d8e70d658417962af63983d8da0b658015961ad6369ae9604ba3642e95f29257dac9494d6578a48e50d6579ac95a07235c2d95d4de4a12595c25a390378d60962fc1f95b05e568a89592a2560a895807255d2c956252554449540f2555299544a254d3094f6d6521a59524ae5452a94d6d6539bc9506b25423494f8b65313094a2c23502794ece2536b094b4e2524b894cac252e2d8d309e52ab09498b6348279488d251d28947ae25192e8aa4d25152c9444ba50cae9422ba505ac9463022a9b49456b25111c9432725081c9414a238c358bc0964d11893dae24cd189408de4d91a9354664c91893f8b64fab893dae24c51893c8da4f23893b4ca4c11893a4c24dd249394ae4e12a9376ba4bd1892e4624da309244b24d6309346e24c5b19336a64c9a892d4d649d25931ad64be2892e8a24c1ae92f8c24ba2892d6924992c8b60964881592d8b6495268d109e4b13292a2ca3e49d8ba07e4b22d8d009e4adb092a8b64a4a68cf09e4a1229276924993c8b5096484159278d24953c9268d24951c8ce0b62d01d92447a48ca38e20de2e41f8b307649234923af2489449214d248ab58ce4ba3342e921af2481248f427647c958b2076474158a102e3cc959204d23c09d91e2562c41d91c0562800b9206b23bc958b005627c0b8fb25e2e0178af0563f9a491f4f24792c8ae09646c1591f8b62b41d91e8d22eda491d4f24712c8ee29646c9591d8b6472348ed27646eb591a4e246a2d8cc09e45cb49192b2460ae9176d2465ac91827245e2e8e10d6436b89014a2459228f84623b0299158de40db691449a44d2391248a3f51a8fa4663dd188e00de4442791008e43e2d90eae2436b89004a23d91890c8da4323890b4ca3fd208f54624262c90a4c241924905292426369084ae41d2a8df0de419ae9056ba4101d90429240da89024e240a2d8c909e402389018c23f918900ad63fe2e8fe8b63f6308fb4b23f1b08fb8d23ea308a96923e53c8f98b6320278f66c63e1a98f76a23d1358f34d23c1258a90763ac1b8ee05e3dab58f247231c2f8f56ba3c5348f48b63bd268f36963c9298f14863141f8ea04e3c2348ef4f23b4158eead63b52e8ecae23ada08ebad63a9bc8e96b23a6348e84e639d388e52e23a2b58c20ba39e2d8e649e310278e58b630c278c109a391288e38e23892c8e28d2386388e08c237e2e8de0ba3742c8de302375288dc912371c08db4e2360b88d3712355448c211236ebd8d04f63692d8cc2f63249d8c40f6364168d8af63493d8c30f63043c8d74a6359288a807a29c168d46f6355c48d5f02353388d3502348c08d14f6345a48ce4d2294248cd0523413a8cf2ea3209d8a607a339448cd312314958cc50232eb88c746232ab88cbb0232ab88c6462325408c851231db98c66a63153c8c450230cc08c22e6304388b7466301308bf4c22a02c8a70ba2fa308bd6a22f2388bb4622ee2d8ba5122e5348baad62982e8b9af22e12c8b88d22de408a96922d93d8b54b62cd2c8b6ad62d12e8a50ba2d6bc8b45122ce348b24d62c5258af4922a49d8ae25e2ca2d8b049a2b4958b18d22c13c8af6b22bab58ad4f22b2388ab8c22a5188aa8ba2a62d8a84b229c148a6312294bd8a40f228c2c8a44a228c1e8a38d2288a789a09226c1c8960b22641c8a16f6281ad8950922781e898072286b589f6ba2502489d072282bc89f71224c2489c07227ab589d4f22712e899486261208964662551889b6a226928899ad62622d89749e25ab58958b62513589349d9700f8920862393565b0762441b88d4d596c9d65a03e1ddab8904ae23d1b7750adb081b65803d95c0f65603a220b18872c62389588d05622c0d88c2922003964d0562280d88c6b19300d88bae622a2d64e4e61ed3888949e1fc3987e0e1d3c2774e09a222b18876c592c15885036128b4886291e20356c006d92815884036219ac7860d59240d8858d62122d8756ae20d2b88249e2051b7730add302774b099afc1b8804e61f016880ad5d28af87f2561f89487d0ba1e81c87b0521f4b987c8b61ed3887a2e1d24277cc46de343487905a1e62d82729a1e09c8620761dc0d86a4761d81c8726ba1a11c8600761d40d8650761d00d7ea49e1ad1d8642721cc1464703e1c8b986f0a59081787103e1c00d86f4a5fa51f86e0f21b41686c0521ac296410758f80d8630721a8396400758f40d8670958f00d8690a61a0b88676e1635b07480be198197ef8c2198a56fd27d8ec958652a59049d8640a18e40e8632718dda551169218da06370958e80d638032188b96402758d80e85d2758d40e8612a61709d63403a180b985f8e617a3185d6fa171ae85b26616d256320598bc0d62e03e13c2962d0758b00d8592a58b49d84e0a18ac0e85a03616ab26234a6141288550a6150288590761600d8586ae15d2b85646ddc42b6be06e1549585425214c3d621056140148534a61441662003e149b16216c2144446244a61412884f4761389c7e825dbf0175b803df9c976fb05d6dc0f8496d61293484c49212c157c74f21342984c6b2121355b603df193c84b8b611d3581d29de389d73e09d4280f84a695cf41f7e425612ab08494a5f8c955b503e1262d84849a11c158460961141c7e125e1052c837252110148430520e4ac83f2916c8178350360f8ae5b10560d00d83a4b20c8948420520e0948410c6102388394b20fd2483e2556c00f83d4f20f01583b0560e8218396996bc0f8380a20dc388364e20d5ae8342760cd288320a20c51e7e027dbe41e8314ba0c13c66b2560a53c8190a60bc155aa2516ac147df2560b8157de25dbd8175ae03e0b425828af20a63c82c0960923581c2d5e043582b09e0a8255a90360a7388288c1e083c827051bc0175a8035bbc175a7036048298266a16980c8180856940d8256a568c945a405208d3c8250a60841582205609232823496068258170856880d822511401ad6f26a6051a88214b54002d8160a56840d820055f74976ee05d6b40f8204f13fd1f81f27dcfc9d81e26df70974ff05d40c0f4be02e0402981d0560723880f0a206d3c8150a5bac1d6ed0560693c500056065b9818ac205dbc8162760501c8156a604c1e59d03566c948146a204c2d59c0360491d811072041b980f251f7c9d77f0d60381d59a03e01a307da0860341f80c06d6640f80b6bdfad2e7e62bdf2c9377e0be0281f80906daf01359803d2f40b80869565c0f8078c16580f8068c1f642159503e0143176f0c5cd02d8040adcd22e76e0c5ccc2f59403d64c0f8016b96480f7fd275cc8358030ce008317fb075fe4198016c2000af7ff0bdff82b7d80656440f7fd6d9cc4377d70a5ff0217fa075ccab67d68a1fedb67fa275cc0377f8065fe6367f8295fdc367f6051fd1a459003dfc09d7f50a5fb81d58f03dfd1ae7f348df94af7f228df289377b0bdfc4236bb04d6380f4bc02dfc1ae58d095fbc217ec0756300d7ee6b9fb4a758d295fb09d58b03d6280f7eb481f8cad7790b56240f7ea0c5f24917280b5fa42b727095ca1ae7d1681c982f7e88b5f913c7e70b5f99a87e34d1f40197e5699f88317e48a5f8da572207df8a307e10b9c842d7e04bdc852e7cf481c802f7df6e1f782d7d5085f6c29570035f753c7ce085f70157db8c1f66387da8c15b8977d405d604167d9ad5f552f580059f622e7d749d5b4977d6099f4c1757f059f56407d20595ac0f7d4cf5f4eb856c681f48367d04ddf211b57d059f441c7d08b5f3c147ce6a55bc147cd051edca47cc0e5eb40d7ccad5ea8947ab051f251d7c52f1b9c1d7a9035f10bc7a6035f0cbc7a5035e900c7c24f1e84947a2051f053c799251e68147cb8c1f00bc7b62b1f20216ba065e600d7ca8b9ef8b4797035f25ae7bd2f1f22b57bc4f1e50944a8051ee4a47b2035f00976e605dae41356a03df1d267c6055f15267bd275f10956e5075f0c157c20855a4257c10855a00d7c08b5efdb07be6a1ef52a71a09def0196b8045c64a77bb099ee81b7b92d1ec00d718095c541d7b96b1c5c257b8085c501d7b84f1ebc947b74bded8977770bded41b6e405dadc1356703deddac7b68d1c582d713095ed6347b40f1ec8bc7b02b1eccc67b1311ecd27718499c482770f099eca2d7b149dc5d2671109dc38267b08d1ebc28710095c34247ae4e5eb5b77a04dd3ed1f5bd46d9b91a79827d3e09765e255dd8374fb07dad81b6b50693e00f7ad8b5eb1397ab4e1e79277aa0e1c3027709099ea5ae7a8475e9d1c7a6275e941d7a4071e8d297a24a1e84287a08b5e7526708099e7d2e756255e79bf79d4f93e91e79c2fd3dcad79627d3d89579c49dc2c277070993dd2d79b4a5e69284db259974944f70b5e64284db035e62b57978c1e592f7164b9e55214a84815c51957e461c282f7060b9e502078025db8c1756603db8817793491e4dac78c6d5ab53578d4d1e4925791491e409556303de4a346ac4f1e45ac78b4d55880f6ab4f1e422d78f6a5e293570509de381d78d695e089f7892c5de89578dac1e31297882c5de49556103de322d78b499e1cb178a255e26b17888b5e1db1786299c102755e055e10b955d03d5701d55b0355709d55a039e14a57846b9e0c9c551035e093c782ce1e06385560955400d7808b5de93c77f6e1df5b077c6e1df9a87794d153c0f77d8d5df22d77829d6189d77b6995380f77a8a5de5a570307dde1c0777291dd80d7776b1dda2d702099dd495762071dd01454c275dcc9576c0b9d801c772051dc495770051da83675b051dbe3676e295da43675a051d9c26759051db42e697051d9826757059d942e756059d9024763051db0b97672555280f76b255b801554903dda9b97696c5da1a97674f95201d7662f1d940d764275d902e7630b9d911e763279d88b87614e1d80b8759271d7d286dd075b701775e461c042f75e691d753c758291b6025756055d709d6d7075b581775c461c002f75b6c5d69a97594d9a5c9a758245bfc277572f1d580d7516f1d54956d505551c0f546035d50956d4055b4c17750305d4ca5752295d453874d2c5ca49554503dd42c174a1055041574f035d380c74daf5d1dab73d2f1c103d6b406d5001574c035d2c0c74a505d241672825db441753f03dc9c976d005d4f80f74807d4f41d6cf05d4f00f53b0354f49d72625d4e80e7466a54e40d747305d08957454f1d18a9741255d15257442cdce8a572525dd0dbf7424fdd052d71f47dcf0bf71f25dd009572425db381753803dd013c73f075b341773d4f1cf81552903dcf7387222554a00f73c255c84976cb05d49c0f52603dc809f6ca079ced3c7392a5c749d6c8075b241573a4f1ce5a9738279ce0ad737271cd9c07294f1cd5b852503dcbe3272d8c14900f72c8c1cd1b4733075cba3272b8c1cc9b573127dcc01f52303d4880f72f901cba3871e2d5c7c9d72d8e1cb23272b8c1ca89f52103dc8cb7583275c70937298d5c88b57030d54800f7284d1c9d2c726055c954471f255c913c7236a1c893c7212d1c800d71f6c5c79a971d4c147c1670c035c240c70b035c1c0c71c8c1c68c47162d1c4cac70a035c180c7182b1c54a4712035c3c0c51c03dc5cac714291c440d70e031c6e33569295c68977190cdb101751b03dc60be7172f1c58974fa05d3d80f7152f9c50bc710035c340c71325db0c1751a03dc48c6711311c40ac70f0f9c383c70d091c31bf70b2fd3dcad70a27dc083e4d007933c0e7094ddc20b74d025dc1c3770605d33c0f705255c10b9556295c0c9551903d4600e7034f14580e702031c00166ff051c051f70027dbfc9e6fe275b501d51503d4500f6f42b5ba89951303dbd22e6d20bd4480f6f02b5bbca56e9265b9c916d10b5b402551003dbc22e6e8681b3c2f50f095bf42350e035bf22d6fb0b53800f6cc09d41c1d6fa6a1b2c2d6cb4b9b282e6f929dbe1c06f76e1bd82d6f58e1404254dd035bce306f46d1bb02d6ed0753700d6f38c93fc1d6f14adb842b6f207d3f81d6b304d37c0f6f18c1bc1346ef4b1bb93c4ff055bb5b06ec6a1bad304fb035baa2e6c70bd3e82d6b206d3d40d6e96b9ba09c6c60bdb98bc6e42b1ac4194fb035b9dae6e52f1b9a2d6e54a9b10276b0045b92344fa0b5b0c256e38b5b88ad6e0091b74166e18c1b70346d6051b7c366da051b782e6d9051b81246dc2b55209d6df26db78996dd6b9b712e6db48db69226d9481b61196d7461b58ae6d5701b51b86d32b5404a54d4039b45b46c7285b489d4d3039b45346d04b1b18a16cf2553480e6ce4f1b14a16cd255b31c04cb039b2cb46ca031b25b06c84c1b1e3a4fa2d13400c6c66cdb15a94d60353380c6c43113e8b46c32b13400c6c2255b04146c04e5a442467a059b02b56b42bdafc956900b99e01c679051aa83c677059aa43c675051aa03c674059af8956af0f5a0c15672051a3c2466d059a943c66c059a903c66b059af43c6bc8c1ae9196ae0f5a8c3c6960b5a382c581059aee2e6a10d15fc166ba695ae53c6b74b1ac4a56b6255ad4946a00f1a342c66a0799b8146baad5ae13c68c0b95f8146b98b5ae11d6b0275a2c26669059ade3469f0f19a0166b6ad5a783c68a0b96e8166b58b5a242668809199c16666051ad14166505998c1669d11147c166b2485ac5194c9259a703c6870b1988166b38c1a6c446610d1a182c65f051acab56850b92a0146b1ad5ac13c6840b93e414695091a08164c803dab91f694091a04166af4a5a001667f0b1a4c2467e051abab56920b9ab52b6a72ada8c976a024da70174c703dab62d6ac499aac956aa499aa4956a80553180f6a78b5a98a66a5299a900d4c5095a6c174c4035a8e2d6a26c1a85a869d09da822d69f299a780d4c5295a749769c8b5a6ca769a0f1a642e6980b1a5c1469a25da649769825da5c9e69725da591f6950d9a503467d059a4c3c67c051a5abc692111a55ac6946b19fca5693275a48976914bda3caf68e25da34936880bda1c174c303da45ac6902e5a3dac68605d3080d68e8d1a309168d8d1a311d68b2f1a101d68a035a240c6886b1a1e346612b5a18a5685265a10914c1039a083e6810f19f42c6836c1a004467f0f19f83c67c091a0a2d6818b5a01a767f4999f8a667d8d19f0a467b4e59e9b76704dd6051f5c046d9b91a66d2dd6049f66a26d99c3766207d3001765e0553000f67a8b59e5386782e1994276776b99d91c6752719d01d6734a59c928671ae19c22d66409d9bd2e66b0559841766e8b55f89d4f90759b62d66309d9b0ae66b0359983765f05d9740d66aad59a4bc6682b96e80d6678b5998a66656fd9913f51f47d98cbf51f27d98ab56614b9981214a848138d194f946197cae65e8b5974a665c0b596d1c65a07582db25e46895943d65905d5903554d0ad9622d6570b59582c6544c59453064b2c17dd3d6554e994d396504e1855355962f5934ba64a2e16d4b55892754503d5610d59562d54409d952bd653ad5851bc5b94f19492e5600f550c2f6518d59422d5d74d593d275b42d56209d55f0d55082764e05d9362d64c2995042764b8d592a2d6134d58292b6492995783554c0ad500276476b19011c63d2718d81c6484c19051c63e2718e41c6478f9825316464ad9152a6444a590d285b22c56a0ac6422ad69ca455d0fd4fc2d53e0954401f6414b98dc154d88c1821306408dd8fdb15ef6a58b52755c0dd4f42750f05d2e40b63e4b98e8156380516be305114916c4b053c0bd2e00963d8dd8f1b158c6a56a1a662c49d81ca955b0dd4ec2763b06d438176374718e89c6394b98e01453f8b9819316374994452455a0f94e82e4b70298da376356dd8d1a762b49d814a963326d6982663206d8c5396304e18a93062f2b18b82d6274c18b51c62c2718ac1c6220c58aab26210a5841be6046c98a53f5590fd4342562805d888136276ad899376254ad6ccb762425d5603754b0ad4301d4ca06d88c1762104d889b16216c18804461f8b587a2d61d8bd8722d6166d5849a75ea479680a661b0bd4dc2750b07d86aba619ae17ddbd6186e5855b5618ad56e5bc6176b97a5245360bd4242550a0756e738616ac18562d6144e184cb853509d84b40611b018412860f69561c9750805d83a3060d4c58362d5852756189550607541c1560c8e182dc06034b9828c06098d9821a46024d93612460729181825605091811b06014b180dbf6026c5805a55e847955c3f50507d362305340bd6109750405d802b85ff6e17f9bc5e7491408255030757f6385010f5558355fc4f13f41d5000556089d5832553f01d4fe0552d40b5fb9017ca305e14617de3e5f68e57ea315f98c178d1a5e2465781185f8ae17de2d5f6cf57d2b85ecac177d185f58b97d2b85ebac17ce365de4617cab75f18bd7c22e5ef49967cae5550dd4cc2f5ee09d7b6b05ecae17aeb05dd4617aab85e94e17a12e5320bd79d285e66a1795a64d803d791c05e16913b4255e3699789a55e06917713e5db4f57653c5d04b57352c579295300955540fd3cc274ec095728174f80552d00b5d85117593c4eb0753dc155e3ad57553c5cc4b94c42f5e2ad5786375e08b577db15de6a5775a15da4d573d275530dd4c0275c905d7722d52f09d76eb55da6917392e52e0bd3a8255c80557662d5d869d75d325d64997551e5d42c9678a65782754b4274f207d74d3c5d24b97452c5d0af173da45ce5114b0354e909571c155cd8d17311e5cb2ad5483f4f60b53c41f4e807572b3d5c98b14b1b64e16b1721445c74d94ac365c64d5715345c34957052457c27d5dc9d5c025d5f4954f007d39c1d5bd05d3d4154b302d7113c5c68b5709265742756fc954e60756f0154b202d715a55c447d6b09f57b25d5cc9552a07d3bc175b903d70e345c24f15c89d5be2553941d5bb0552c40b5c16b15e8974ee05d390155c0ad55f9a45bf4f16f92e4e30956e8155bdad5389a54f96916f13c5bb4b95c4a55ba255388254d76916e53c4e10956e22d5b70b5659bd5b56d53801f5b66b94a42f50a0756d62d5b44e14a0275b34a16ca365b14916c0b65af2916c1b15270b56be305260bd6b82d5ad6f140c1d5ac4f15bc944de0756acb85aa0e16a6384dd0f5540355a84b169d245a6051696b05a42a168c285a24f1684155a0ae167db059e2f13681d4db0356743e59c07966c2d59a901642305968f9656395998c5662305896f9365255814893012157d4815f11a5794655dd1854f0fd3642556e08d65eb85968b549427595cf564ab85804a15d9185240dd6522e51149164c25592ae16463657f4a15d5185230dd5b429590add63e2f58e8b9635265702b9630a654e0dd4882f58b09d62ab05898b56213852009d61eb85866e1615385844b960da85824a1606b55808e15fe3057e46147c2f57d8b55bca657cad55ed3c57a4b95e6b54d76915e13c51e0bd5de2d5766c55d5a95744d55cd3457249d474274d70755b01b57105d5c1b056f2615bb3d56dae15b1a056b0d95a8bc5672b13e00d5692f13dc0d5682f136c0d51c09d5aa2d5694995a0a651b09d59e344f60b5468255668b5595395644e1451bd5636e5585b555446d53c9f563ad5589ae5618b55813955f4e15592655e2e1540a651909d4602655d6b95711c55b2715681c5594a5561285574b94053d5564d555630553461552b55536915492e5170b9546394dd4f55413554fad553a305160b9535c054c5015282e54b6c15242c5480b9529bf5496955211e547705515bd546501516bd54450950d415425014d53d525315504c25403014a0bd520275350445190f54603c53f6d14f9ac53d4714f09d53b2713482653a0714e5305386f14df405367054d5bd53269949d34534499344265338e14c93a5314694c1185316994c1a452f5194b94552d5114b1354f64d1478a5517119334264cc0914ac164cf0514a93c51d2753541d4d6055338145257154a5c15286f532c1e5272d1498a6525919492415238e548a385218c5481c651f4894791951d4614584651c31946cc44f62d1468ac4cf031465bd4d44f54613551724d458175159013b5195148f9365254fb4893e1214f54813cd1b4f04693b1194e7461380bf4d92953241a5148b5405264dd299350265138d943d244d30d944a2e511491441b650f4714389c4d20d94352950c4a142f4050a901425c0508ae141db85064e1415364d10d94112e5038c1409b04f74813ad185016f9401aa4ff6a53f9a84fd4a93f1284e2681385204fbad53e92e4e24653e5184d00b93e2b54f76b93d92e4db2b933c2e4f58b53d1274d609d338264f3cf53c9444f14d9334364f0ad53bd3c4ee4b93b6bf4ecad53adae4d7691389a24ea4f53a52f4e84b9368ae4cc0b939e2d4e64d5395274e4499378a74d727538c974d509d388174e103d382b54cb0b937e304de461375be4dc6a936c994da245366b54d88c135d184d6481355184d46f934db34d24cd344b34d026933c994ce261334934cc24532c3f4c92993203e4c70f130c2c4c0059329b04c61113143c4c40f1308244c9ad53042e4c88b531e2d4c669d315264c429930e344c22913041e4c0ad52fc1c4b92952e0954b94952dc964b603d2f89d4ac0712f6304bc8b92ec264ba0912d1a34b36892ac264b96912e1244b72912d8244b56a52bc3e4aa0792d33d4ad0d929c2c4a90712ceb54b26f52c5af4a60912c01e4a80712b83e4a50792bc254ae0352bca54af4992b8a64ad46d2ac0f4ac6a12a82d4a50352a8ad4abad52a92e4a94852a1204a7465299184a52b9290344a3091291a54a36b1289a523203d249354a12952802523103c4fc0b49f2552781523003d245b549d25d2709549b05d2681522f03c4f80b4990351fdab37c0d4d482b29006d2600d22b25d25c1647e6ad0e92b3b346d258164902e522039495695250a54930948a80f13d02d24a314914c5230a93d92548a40f3ed2d523cb348b2c5118ad3d8254ec8932d10d521c334820c4dc42d28f04c8a00f13c02d242b948f8b5238a64860e4c84272240552340d48c8d522e2d47d6ad120b448a298dbc353510acc802728e06c88c15489035222b94878b52193931f29d2142748409920c164828b51f1ab4394ad059273b146cdcc34481099200164794911fcb94732551f8394680548880f4784991f4b946f2551f0394650548840f47b2a4f5c9f4752551e8292ca07d1b01522003d1e5b64784dd110b74382a5054a547728d0509d3d625cec09336e0dcc782547608cc741d2c905ca341321f03c4ec0b4754b887825474084b201f46905486c0d4738dd1c9b74716c4f71a942b6a11c1a74156991bd3746049d10cb74372a504ca73af24cdb43731c09d1b81f21c0751b41b2c705ca301321a03c8640d13a02d1b12e46b29c878a546a284f549f4692548600f2170391a2374676dd199a731e6991953745f49d108b741229d1909f21c27518c9b3d425ceb89336c0dcc6c2728b04c8580f2150384e40b21403d178a945a0a484c0f4622951842521203c4d40b45c2a5180954540a517c1521103d17ab24590a51740d45c6acd402b28a06d16c0d45aac91652920c25d1603d4570f115817455059151ab4404dd0d92b3ad46d14c34452059145a54474d4f4c97450094b18171cb03cfb53544d4c51192d3d225c80c3543e0c4b141728904c7280f44f498c382744e0551362d4456d4e89354484d11312744b499010a730d09d128174490547240f448ac111e294466951152940327cf409530c07c7200f44449910c9543d0e5108154418e08043d43c0e5100211c703cc28a743f0990fa2d43d6ad0f1a740249cf3d1f43b0990d0a443a0e50a00d4332990e4394270350e1ae4374750c8ae42b270714174260350bca44360a50940d42e29907c0d3ce25cb0c171c403d0b09e4350a50a80d4346d90cd374324a50c5234304850bd1d42e2dcf34973640dcc242542d08cb081728804c70c0f42c2b90a40d42b6a1004a730809c7080f42a2b90a4a64288dd09db74266a5095a74244dd08d273094990891f42146d0811a41f2dd000a73cc27cd8c373620d8c1c272c107cb001e28706d079394174d5074393fd084afc171b6035071313cb25caf8171c103cff0291b5034f289741b094af4171c003c4d00b41a8e9066394188e105e353c92f500cb53c5254af03d4160e4d74351f3094fd4211b4035025a84154b105124413254fd0292b707d048151b3035046b040f485040293fb0846c80d40f6b50393e40d4f50313c3fe0b4fe82940b05d028152850446c40d4096a9021354074d0f109f2b607d018174050546fc0f13302cf253d4044e500d351be0f5008391c6094fcc212b505c6ec0d401278fc8291ba0550000d3ff4a4ff9213f9084ad0173fdaf8ff2b23fb6b4fe9a93f92b46e4971b82586b0951ab250fe03e3f70d4fd81e285068fd5b73f46acfcd373f24acf0d1f3ac46c6dc963f16e0f7da83d94d0f2cbd2fd0f4d6c353ba0646a80f3ed6d8fb1b13f06a4fbda83d84d8f48b73ab24cd68371e4074f081b3b9064a10131a903c4c80b3ee8c0fb5a53c927cbe81f1a803cfb2b53e58c0f20af34f0ccbe42f3c108469c0f3eb6bcfa9ae34e0c4be02f3c0084fa41f3e8074d30193e7698f981d1a603c4c40b3e58c0f91af3e36b8f1caf3e227cbdc2f3bf084f841f3e006c6940f3df8bcf79a73dd698f44af3c629cf709f3aa24cd602f2f609cf6c1f28304c6900f13002cf6a281a303cf65ad3d8694f40ad3c527cd5c2d34d08cbc81f1a203cf5d2f3d64b8ea4992f10bcee0213d505cf501525f044f4eb93cb8f4f4a2d3d16a0f41341a10f4f3c392ee09cedc193ce2f8f34ae2ed0bced8213cc034f2ebe3caac8f25be3c86e4f1db13c66c0f153e3c44a4d583f19f0b4f0c291bd074ef81b3b50646640d3c2ad4f06383c08c8efe303be4bcba8af19825cd30323bd0bcef02e3bb05c678163ba8dcee62d3b86acedd373b64aced5273a846ced02619d058ecc39389034ec9b73ab47ce9cb63a52d4e8cb4397294e4ca43550dcab41f28206c65c1738e03ce200d101024eca2d392298ec4392e909ce1c0d3b06b8ea5253af474e84bc2ac094eb81d386034e80bc3ad0a4e140d391298ba027381034e98be39f2f06582d3ac0a465415380034eaeb53aa8c0ea5b239e2f0e40ae2e70bcea021281064dfc0d396298b982738c034e9da53a627cb941f19403ce962d395298b902738b034e922b3a3694e892b3a148ce811f39f27ce789739d0acd2c232e307caac1728004c64c0f39c2d0e6ca639a290e640d398030e5e343962f8e54bc2e20b4e50292e0094e280d3936b0e49373912dce40973540dcb842538f08cb7c1d2aa05c9fc1319203ce3ab538d6bcb89ae38c2f8e2cbc38a2b8b782f2dd0b8e26373888b4e1db73866ace15a73844dce0d2b38249cb852615747c7351b23c468e04b738029cdfc9f15625c8cc953530dcd282b2dc09cb6c2615707c9f81b27d0685580f37e694dc93537d294d70972a905c6440f37c2c4da0a935b25caa01719003cb453537b4ccde1313714b480cb536a2ccd9cb135a25cd54932a705c9f01318f03c4bc0b37b8b4de92635f29cde4953788b4dc1b52694d4dcd3437749cdd92635e29cdd497374254b682718e03cdceb03728a4dc5a53704a4dbcb135d27cd5c952d907c6340f36e498d98b936d254db01518c03cdae382012f462c0f36a8b4da4a63688d4d9e2d3666acd94a62d809cd90a6363034d880c3618e4d82382bc4f4d7d3b35e4e4d75351be2f4d5897188094a981727b04c6140f184034d72b92fd8f4d6e3535a8b4d65b83586a0d5d341a12f4d58a72d709c60c0f3558b4d50a62d609cd4c0d3524e460897339058d453934d47460497346098ce0163504a4a949d18025cd1024337058d0c26330058a909f17e254cd02c33e078cbc1632e050d3e3934e8c4d35be2d52bc5fca53480f8d1c2f3420b8cf42534c08897c1a32d058cf01532c050d2d3c34a254d042e32b078d2414340098ca81634825ca841717d03cd1d1f33f078cec163464dcd1521344474d0cb7334294d089734124cd00372a005c5f00f33d494cfc2e33a058cf8a72d409c5ec0f33d698cf12633b0b8ce8263398dcce1b733769ccd93733549ccd12633347ccc91b331468cc0b732f29ccb8a632d27ccb09e32b26cca8372d309ca7c1f3294e4c89353282e4bf89729e05c5e80f3274c4bf49729d05c5e40f2fc25cc98a52fb25ca701717803cc963b3248e8c8e383228d4c65232fa2f4c84bb3202e4c30b51f3294c10a32f2254ba49329b0f4c7c3b2d90d49e81317703c4b80b31e4b0c75242ff2a4bc49f31c254a641f31b0545d80f318484c68a917503cc65bf3186b4c5d3e3164f0c2cbf3052b4bc09f315254c51353134d0bbc9f31225cc449529807c5d00f3108ecc3e382fa4f4c393b30d4e4c313530b48c718a530328cbb8972e824c5c83d30a0eca5c1727904c5b00f12d02cbb51f3092b0c209e29607c5ac17307034c1929305484c08a12ec25ca54173046fcc0d3f3024b4bad1f3012f8c009e2ff6acbfabf2fdaf8bf2b32fbac8be9be2f96e4be1b32f76c4bd9b02f56acbd1a92f36a0bc93e2f14ccbc12b2ef4a4bb8bf2ed2ccbb0af19f2b4bacab2e724cb5c3f2d50cc5bc1d2ea06c9e01316a03c4b00b2e96fcba13f1964b4b9d1f2e62fcb94be2e42f4b8cbc2e22b4b84ac2e0294b7ca42d60fca481f16905cb780f2dd038b700d2db030a6d3d2da4e4b65351722f4b60b9188294b5c972d624ca441716803c59c0e2d547cb501e2d3058b49b82be2f4a743d2a80d45980f2d16d8b14b71e4274acc9b2b0264ab4932a70dc9dc1316503c4ac0b2d1694af09f29b07c5900f2d06bcb3dae2bb2bcac8a12ce27cb349d29a0bc58c0f2cc698b2c9d16203c4a80b16103cb292f2c94b8adcaf2af284ab0992c825cb1c952990bc5800f2a50ac57c0f2c6ae4afa3d2c58b4b11b82b529c5743d29709c5400f2c32f8b08ae2960bcb040d2c0030afebf2beaf8af6b22bc6f8aedb32ba6a8ae5a92b86a0add332b64a4ad4bf1bd274a983f2a40ccad02f1590b49d81314f03c5380d2b3ad4aca322b12b8a8c332940bc55c0d2b08b4abdab2ae298a882b29309c9d41b155034ab6b52ac6c8aacbc2aa2b8a482f27406455c0d2a9ae4a763d2a88d4a9e2d15d2f4a98a729109c5300f2a56b8a912f17f494a8d232a2484a843e2a00b8a7c1629eafca76be29cac8a6dbe29a6cca65332984a4a5cbf2962cca54af1592b45bc9d29426ca4c9929224ca443f14b03c5280e2904e452497245058a3db72894dca111f28246c9f0b727727c520972730dc9c83626f0d49a8342590949502424c05c91016101048a3e2d28e4e49e8a725309890c1628d6b8a311d28b2749a03c242058a292914725c9b83d2670f092c17241058a262d27929c9482623b058a212e2872549943c23a078a181427b2fc518ad27627c514952710f89b43d2640f09282d23d0b0a142a2580949442423905892415238050a12b52838c0a05192782bc9b03d2630f097c322570bc9402e19e058a0ab5281694a013c27f4b89d0a527e2549f4942620f093c2e2370788f01427c8b49ed2724e0988d81627a6fc9e53f1464b49e11f2700f89843c2350589deb52764bc9d521274464510962600f09342e2340589ce2d256098920162726949c49f27007c50c0f26f8b49b9a726d49c9b11f25509891c1626b8ac9a9a52694ac9a12326747c998ab26528c9909f26325c9889326107c9801714203c97d1f25e0d09742625c09096c1625a0509663424a4b49612525747c9583e2550f0918162546b094d372522dc8f4a52512749409724f24c9383724d05c5040f24cad492e2f24a6b89252e2480f891c3c2460b8916372448b490db72426ac905a72404dc8fd2b23e49c8f52619e47c7391b23c4688ecb723a2ac8e4a72382986789f23726c8d83723509c8d01f14005c8cc1514003c8cabb231ae4851bd2306ec8bdb92296d4889ab1f74f48b93b22d4e48b1382004ac7c11f1e246c704bd1aa27c5e43d22b0ec640351820ac5981f14906c8a1b72084dc80d361ef47c7911e1e146c7511a1ca2dc6a49f19726c63c3716507c5201b12902c8aab92148f48a6352288b47b93d2274e8899392254e0819351ff4ac7cd261a82f4890ba2232e0720b51b42986889d1640f4634351810ac5dc27222afc8462f2216f8881af21f6b87f93121e4788751d21c470761191c52c46ccae21b2788689d2192706303f1760bc5802721807c85c1e2160748541c12802c852be213acc84ab22116cc8153f2014f87f5331e94b48412b20f4a88392920d4a07811b1d346871cbf1a32b462c3f1800cc5842d20c0ac57c1d14706c82eba20aae4826b81f78f48222d1ee6f481db92066d4815a71f449879d1e1b02985cc2715e07c812302036948093120147c6f89f1a125c5c81f15d05c802bf1ff8fc7fa311fd8bc799a61fc4f87ed2f1fa4b87e5261d84886bcae18a0fc5c42f15c09c49c0b1f84986809f15b07c4980b1f7af87dab21e96b47d5a91f44f87951e1df4686243f15a07c4940b1f34dc7c9231f1484718b719f25c658931880dc5641714604c4900b1f0afc7beb51ee8f87b6391ec8c87ae311ea8c07a62e1e88a479d3e1e64c87952e1de468775191dc4606b8ae1870fc5c02f1e48b478da81bd29c5fc2b16f09c5340f1e2afc786b51e08bc77dae1de698775a51dc69076d3e1da4f47653c1d84c875d2f1d64b86b4ae19b294500951860fc5b82f15409c548251d505c5581512302c7522d1d369c749351d14d0741271cf4986f0a719c27c6689d1ce25c6749516d09c54c1f151074734171550547300f12202c72eb91c18f472a2d1a86f4725b91c86d471da71c64986eca616c09c5401f1c58c46e92e1c42f870cae1c22985ac2f1c1af8702b21a36b46fda91be4f86f51e1bc4686ecbe1ba2c86649e1952686143f1b90ac6e02a1b70a053c1f1210246da371b58ac6d1371b34ac6c9271b148c6c0b71af2ac6b8971ad24c6103717e0ac6b0231ab0885381714504c6aabf1a9ad46a23e1a78e469a321a58c4692301a38b8689be1a14f86813219f4b85352519e4885012119d4806711a19b464669181992b860c3f16a0bc5342519808c65eb51966b86552e1942f864cbc1922b85a42f156034646b91798f46423518f8b4591bd18e6e4635b518c6ac62da718a4ac6252718849861d1f18646c614a718429860c9f16809c59c2614c07c60abf1818fc6022f17f6985f92e17d0f85f02e17b0985eabf179af85e2b21776fc5d9b31756bc585ad1746a45cd3f1724f85c53317047c5bd1e16e46c5b51a16c2fc5acb316a27c5a49b1680fc59c3e14b07c5281e166afc596b51648f858e331628c85862e1606cc57dae15e4fc5753e15c4cc56d3215a4bc5652e14d49456123157488559211554805511b15346854919151460540bf14f2bc538ae14d2945303f14b0bc5282e144068526bf148ad451e2f1466b85152e14429850c3e1420f05042e1400584feb913e6e444c2413c6dc4c91f12f2dc4ac9f12925c4803610a07c4141e1010684f6b913c8b44b8a71120984edae13a4744e49d12825c4e01e1370744d81c135ac84783e1100904b4a710f0984d2b21336a4490ad1212544743e1040784cab51318c84c23012c2bc4703e10e0b84be2d10d0984b9bf12d4fc4912d12c47c46c3e1030784aeb512a8c84683e10c0b84a6b51288cc49db31266c8495af1246b848da31226884852e1190f842c2e1020984602c1160984201e12069447d3111e47c4749f11c25c46c1f11a05c4640f1180d84542610707845c261160f8454341060784522d1136d8449371114844411d10f2dc4389710d0dc4301710b03c42ab51098c84203e1070d04182e1058b4410a710309c4080f1018b4400340ff0983f8240fd8cc3f2310e44d43ed330fa4c43cd2d0ed48c314b50f92cc3e0b10d228c2e0970a824c1e0350f70cc3d8310950b42202306705c1581304003c0980b0f24bc368af0b725c29c930940bc1981705504c0fc0f02502c3d6330f48c4391b50f36b43c9a50ec48c2d8b50f12cc3c0b10d72b4344a30c227c2bc950a624c194350ef0cc3b8310910b421c2307507c1501303e03c0900b0ed8dc3b1b70e169c3ad360ea49c3a5260d62dc340a90c129c2b89f0a526c3a0970e7254270910900dc1d02706107c14c1b0e605c394150450440f40f02302c392360e38ac38a2a0e14ac354b70cf2ac2c0a50e028c37ca10a424c23c370860ac188250de08c374210600541481303c03c0880b0dc8cc36e310c56d4369a50b64d4365330d84c435d2d0d648c3551f0ce28c2f49f0ad25c28c9303a0d4350330d30c42142307007c17c1705104c0c40f02102c34a370d16dc341a90cf69c339370bc49c2b11f0cd2d8330a70cb2983289f0c92782709a08c0dc1bc2705e07c1401b03005c3200f0c703405c090c68dc316360c48ac30e2a0c24dc3052b0c049c2c1250bf48c2f9210bd2dc2f0ab0ab25c2889308b0dc2102b0bb09c0d8250ba08c2e42105d05c13c1302f03c0b80d02002c2e2370b78b42d9b60b56c42d1ab0b36a82c9a90b16a02c1a60af4d82b92b0ad2dc2b0ab0ab29c2849308a0dc20c2b06b09c0d01d0aa06c2a41904e04c0b40f01f02c2a2370a78b4299b70a56ac291a70a34dc289270a147c280b709f2d8278b509d2d0270aa09b29c268a60890dc2082b06a09c1681f04d06c0b01709903c2600d01202425e330968c41e1b50956b4251a50654d424d330924c42452d09048c23d1f03a2d4238b308d2c4230a308b27c2289708924c2042306907c1641704c04c0ac0f01e02c222370876dc219a70854dc2112708347c2091b0812dc1a0a705827c0a8970800d81fc2707e0981f41f07c0781141a07b05c1e8160170481e6370788d81de2b0768a81d5370744ac1cd270624941c9230714841c0b706f2ac1b8a70362941b4a306c2841ac9706a24c1a4370680ac15c1704b04c0a40f01d02c19e370668b4195b60646ac18daa0626981852b06049817cb705e2ac174a70342741709b05b264168930590dc1602b05709c1281302803c0700b0568dc1562d0546dc14dab05269c145370504ac13d2704e47c1351b04c2dc12ca704a27c09c970490dc120360470d4118340450a81102704309810817041058048120408dc0fe2d03e6dc0f5ab03c69c0ed3703a4d80e52b0384a80dd270364980d51f0344780cd1b0324680c4b70302ac0bca702e2980b49f02c26c0ac3702a0ac0a42702807c09c1b01b02c09a370258b4091b70236ac089a70214dc0812701f47c078b701d29c0709f01b25c068370190d80602d0170a8058270150980501f0130780481a0116bc041a500f4bc0392300d47c030af00b28c0289f00925c020930070bc0182300507c0101700304c0080f00102c0003f

def e923S:=[0x11000000000000,0x3000000000000]
def e923B:Bound2:=(0x33000000000000,e923S,2,0x13000000000000,0x1000000000000)
def e923D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e923L:LowerBin2 0x33000000000000 e923S 0x13000000000000 0x1000000000000 2:=
  mkE (d:=e923D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e879S:=[0x11000000000000,0x5000000000000]
def e879B:Bound2:=(0x55000000000000,e879S,1,0x11000000000000,0x1000000000000)
def e879D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e879L:LowerBin2 0x55000000000000 e879S 0x11000000000000 0x1000000000000 1:=
  mkE (d:=e879D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e983S:=[0x5000000000000,0x3000000000000]
def e983B:Bound2:=(0xf000000000000,e983S,1,0x3000000000000,0x1000000000000)
def e983D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e983L:LowerBin2 0xf000000000000 e983S 0x3000000000000 0x1000000000000 1:=
  mkE (d:=e983D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1583S:=[0x55000000000000,0x33000000000000,0xf000000000000]
def e1583B:Bound2:=(0xff000000000000,e1583S,4,0x13000000000000,0x1000000000000)
def e1583D:List Bound2:=[e923B,e879B,e983B]
set_option maxHeartbeats 0 in
theorem e1583L:LowerBin2 0xff000000000000 e1583S 0x13000000000000 0x1000000000000 4:=
  mkE (d:=e1583D) (fr:=(unpackForestF 0x3187 1 6)) (lk:=(unpackLinksF 0x119 0x3187 3 1 6 1 2)) (c:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e923L (knownBin2_cons e879L (knownBin2_cons e983L knownBin2_nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e447S:=[0x10000000100000,0x500000]
def e447B:Bound2:=(0x50000000500000,e447S,1,0x10000000100000,0x100000)
def e447D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e447L:LowerBin2 0x50000000500000 e447S 0x10000000100000 0x100000 1:=
  mkE (d:=e447D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e455S:=[0x1000000010000,0x50000]
def e455B:Bound2:=(0x5000000050000,e455S,1,0x1000000050000,0x1000000010000)
def e455D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e455L:LowerBin2 0x5000000050000 e455S 0x1000000050000 0x1000000010000 1:=
  mkE (d:=e455D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e903S:=[0x110000,0x50000]
def e903B:Bound2:=(0x550000,e903S,1,0x150000,0x110000)
def e903D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e903L:LowerBin2 0x550000 e903S 0x150000 0x110000 1:=
  mkE (d:=e903D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1231S:=[0x11000000110000,0x5000000050000,0x550000]
def e1231B:Bound2:=(0x55000000550000,e1231S,4,0x11000000150000,0x1000000110000)
def e1231D:List Bound2:=[e447B,e455B,e879B,e903B]
set_option maxHeartbeats 0 in
theorem e1231L:LowerBin2 0x55000000550000 e1231S 0x11000000150000 0x1000000110000 4:=
  mkE (d:=e1231D) (fr:=(unpackForestF 0x7 1 3)) (lk:=(unpackLinksF 0x9 0x7 2 1 3 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e447L (knownBin2_cons e455L (knownBin2_cons e879L (knownBin2_cons e903L knownBin2_nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1259S:=[0x11000000110000,0x3000000030000,0x330000]
def e1259B:Bound2:=(0x33000000330000,e1259S,3,0x13000000130000,0x1000000110000)
def e1259D:List Bound2:=[e923B]
set_option maxHeartbeats 0 in
theorem e1259L:LowerBin2 0x33000000330000 e1259S 0x13000000130000 0x1000000110000 3:=
  mkE (d:=e1259D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e923L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1287S:=[0x50000000500000,0x30000000300000,0xf00000]
def e1287B:Bound2:=(0xf0000000f00000,e1287S,2,0x10000000100000,0x100000)
def e1287D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1287L:LowerBin2 0xf0000000f00000 e1287S 0x10000000100000 0x100000 2:=
  mkE (d:=e1287D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e495S:=[0x10000000100000,0x300000]
def e495B:Bound2:=(0x30000000300000,e495S,1,0x10000000100000,0x100000)
def e495D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e495L:LowerBin2 0x30000000300000 e495S 0x10000000100000 0x100000 1:=
  mkE (d:=e495D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e951S:=[0x110000,0x30000]
def e951B:Bound2:=(0x330000,e951S,1,0x130000,0x110000)
def e951D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e951L:LowerBin2 0x330000 e951S 0x130000 0x110000 1:=
  mkE (d:=e951D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1755S:=[0x55000000550000,0x33000000330000,0xf0000000f0000,0xff0000]
def e1755B:Bound2:=(0xff000000ff0000,e1755S,6,0x130000001f0000,0x1000000110000)
def e1755D:List Bound2:=[e1583B,e1231B,e1259B,e1287B,e495B,e447B,e951B]
set_option maxHeartbeats 0 in
theorem e1755L:LowerBin2 0xff000000ff0000 e1755S 0x130000001f0000 0x1000000110000 6:=
  mkE (d:=e1755D) (fr:=(unpackForestF p0 3 10)) (lk:=(unpackLinksF p1 p2 6 2 10 4 3)) (c:=10) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1583L (knownBin2_cons e1231L (knownBin2_cons e1259L (knownBin2_cons e1287L (knownBin2_cons e495L (knownBin2_cons e447L (knownBin2_cons e951L knownBin2_nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e651S:=[0x100010,0x50]
def e651B:Bound2:=(0x500050,e651S,1,0x100010,0x100050)
def e651D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e651L:LowerBin2 0x500050 e651S 0x100010 0x100050 1:=
  mkE (d:=e651D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e699S:=[0x100010,0x30]
def e699B:Bound2:=(0x300030,e699S,1,0x100030,0x100010)
def e699D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e699L:LowerBin2 0x300030 e699S 0x100030 0x100010 1:=
  mkE (d:=e699D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1010S:=[0x500000,0x300000]
def e1010B:Bound2:=(0xf00000,e1010S,1,0,0x100000)
def e1010D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1010L:LowerBin2 0xf00000 e1010S 0 0x100000 1:=
  mkE (d:=e1010D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1479S:=[0x500050,0x300030,0xf0]
def e1479B:Bound2:=(0xf000f0,e1479S,4,0x100030,0x100050)
def e1479D:List Bound2:=[e651B,e699B,e1010B]
set_option maxHeartbeats 0 in
theorem e1479L:LowerBin2 0xf000f0 e1479S 0x100030 0x100050 4:=
  mkE (d:=e1479D) (fr:=(unpackForestF 0xc8e2f87c07 1 9)) (lk:=(unpackLinksF 0x10840e1 0xe470bd0f807 5 2 9 2 3)) (c:=4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e651L (knownBin2_cons e699L (knownBin2_cons e1010L knownBin2_nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1827S:=[0x550055,0x330033,0xf000f,0xff]
def e1827B:Bound2:=(0xff00ff,e1827S,5,0x1f003f,0x110055)
def e1827D:List Bound2:=[e1479B]
set_option maxHeartbeats 0 in
theorem e1827L:LowerBin2 0xff00ff e1827S 0x1f003f 0x110055 5:=
  mkE (d:=e1827D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1479L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1667S:=[0x11001100110011,0x5000500050005,0x5500000055,0x550055]
def e1667B:Bound2:=(0x55005500550055,e1667S,5,0x11001100150015,0x1005500110055)
def e1667D:List Bound2:=[e1231B]
set_option maxHeartbeats 0 in
theorem e1667L:LowerBin2 0x55005500550055 e1667S 0x11001100150015 0x1005500110055 5:=
  mkE (d:=e1667D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1231L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1695S:=[0x50005000500050,0x30003000300030,0xf0000000f0,0xf000f0]
def e1695B:Bound2:=(0xf000f000f000f0,e1695S,5,0x10003000100030,0x5000100050)
def e1695D:List Bound2:=[e1479B]
set_option maxHeartbeats 0 in
theorem e1695L:LowerBin2 0xf000f000f000f0 e1695S 0x10003000100030 0x5000100050 5:=
  mkE (d:=e1695D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1479L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1819S:=[0x55005500000000,0x33003300000000,0xf000f00000000,0xff00000000]
def e1819B:Bound2:=(0xff00ff00000000,e1819S,5,0x13003300000000,0x1005500000000)
def e1819D:List Bound2:=[e1583B]
set_option maxHeartbeats 0 in
theorem e1819L:LowerBin2 0xff00ff00000000 e1819S 0x13003300000000 0x1005500000000 5:=
  mkE (d:=e1819D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1583L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1683S:=[0x11001100110011,0x3000300030003,0x3300000033,0x330033]
def e1683B:Bound2:=(0x33003300330033,e1683S,4,0x13003300130033,0x1001100110011)
def e1683D:List Bound2:=[e1259B]
set_option maxHeartbeats 0 in
theorem e1683L:LowerBin2 0x33003300330033 e1683S 0x13003300130033 0x1001100110011 4:=
  mkE (d:=e1683D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1259L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e671S:=[0x10001000000000,0x3000000000]
def e671B:Bound2:=(0x30003000000000,e671S,2,0x10003000000000,0x1000000000)
def e671D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e671L:LowerBin2 0x30003000000000 e671S 0x10003000000000 0x1000000000 2:=
  mkE (d:=e671D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1123S:=[0x10001000100010,0x3000000030,0x300030]
def e1123B:Bound2:=(0x30003000300030,e1123S,3,0x10003000100030,0x1000100010)
def e1123D:List Bound2:=[e671B]
set_option maxHeartbeats 0 in
theorem e1123L:LowerBin2 0x30003000300030 e1123S 0x10003000100030 0x1000100010 3:=
  mkE (d:=e1123D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e671L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1661S:=[0x22002200220022,0xa000a000a000a,0xaa000000aa,0xaa00aa]
def e1661B:Bound2:=(0xaa00aa00aa00aa,e1661S,4,0x20022000a002a,0)
def e1661D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1661L:LowerBin2 0xaa00aa00aa00aa e1661S 0x20022000a002a 0 4:=
  mkE (d:=e1661D) (fr:=(unpackForestF 0xf 1 4)) (lk:=(unpackLinksF 0x9 0xf 2 1 4 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1435S:=[0x11001100000000,0x3000300000000,0x3300000000]
def e1435B:Bound2:=(0x33003300000000,e1435S,3,0x13003300000000,0x1001100000000)
def e1435D:List Bound2:=[e671B]
set_option maxHeartbeats 0 in
theorem e1435L:LowerBin2 0x33003300000000 e1435S 0x13003300000000 0x1001100000000 3:=
  mkE (d:=e1435D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e671L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1291S:=[0x5000000050000,0x3000000030000,0xf0000]
def e1291B:Bound2:=(0xf0000000f0000,e1291S,2,0x30000000f0000,0x1000000010000)
def e1291D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1291L:LowerBin2 0xf0000000f0000 e1291S 0x30000000f0000 0x1000000010000 2:=
  mkE (d:=e1291D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1699S:=[0x5000500050005,0x3000300030003,0xf0000000f,0xf000f]
def e1699B:Bound2:=(0xf000f000f000f,e1699S,3,0x30003000f000f,0x1000500010005)
def e1699D:List Bound2:=[e1291B]
set_option maxHeartbeats 0 in
theorem e1699L:LowerBin2 0xf000f000f000f e1699S 0x30003000f000f 0x1000500010005 3:=
  mkE (d:=e1699D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1291L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1094S:=[0x10001000100010,0x5000000050,0x500050]
def e1094B:Bound2:=(0x50005000500050,e1094S,2,0,0x5000100050)
def e1094D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1094L:LowerBin2 0x50005000500050 e1094S 0 0x5000100050 2:=
  mkE (d:=e1094D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1095S:=[0x10001000100010,0x5000000050,0x500050]
def e1095B:Bound2:=(0x50005000500050,e1095S,2,0x10001000100010,0x5000100050)
def e1095D:List Bound2:=[e1094B]
set_option maxHeartbeats 0 in
theorem e1095L:LowerBin2 0x50005000500050 e1095S 0x10001000100010 0x5000100050 2:=
  mkE (d:=e1095D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1094L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1463S:=[0x50005000000000,0x30003000000000,0xf000000000]
def e1463B:Bound2:=(0xf000f000000000,e1463S,3,0x10003000000000,0x5000000000)
def e1463D:List Bound2:=[e671B]
set_option maxHeartbeats 0 in
theorem e1463L:LowerBin2 0xf000f000000000 e1463S 0x10003000000000 0x5000000000 3:=
  mkE (d:=e1463D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e671L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1103S:=[0x1000100010001,0x500000005,0x50005]
def e1103B:Bound2:=(0x5000500050005,e1103S,2,0x1000100050005,0x1000500010005)
def e1103D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1103L:LowerBin2 0x5000500050005 e1103S 0x1000100050005 0x1000500010005 2:=
  mkE (d:=e1103D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1466S:=[0x5000500000000,0x3000300000000,0xf00000000]
def e1466B:Bound2:=(0xf000f00000000,e1466S,2,0,0x1000500000000)
def e1466D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1466L:LowerBin2 0xf000f00000000 e1466S 0 0x1000500000000 2:=
  mkE (d:=e1466D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1467S:=[0x5000500000000,0x3000300000000,0xf00000000]
def e1467B:Bound2:=(0xf000f00000000,e1467S,2,0x3000300000000,0x1000500000000)
def e1467D:List Bound2:=[e1466B]
set_option maxHeartbeats 0 in
theorem e1467L:LowerBin2 0xf000f00000000 e1467S 0x3000300000000 0x1000500000000 2:=
  mkE (d:=e1467D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1466L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1410S:=[0x11001100000000,0x5000500000000,0x5500000000]
def e1410B:Bound2:=(0x55005500000000,e1410S,2,0,0x1005500000000)
def e1410D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1410L:LowerBin2 0x55005500000000 e1410S 0 0x1005500000000 2:=
  mkE (d:=e1410D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1411S:=[0x11001100000000,0x5000500000000,0x5500000000]
def e1411B:Bound2:=(0x55005500000000,e1411S,2,0x11001100000000,0x1005500000000)
def e1411D:List Bound2:=[e1410B]
set_option maxHeartbeats 0 in
theorem e1411L:LowerBin2 0x55005500000000 e1411S 0x11001100000000 0x1005500000000 2:=
  mkE (d:=e1411D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1410L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1599S:=[0x550000,0x330000,0xf0000]
def e1599B:Bound2:=(0xff0000,e1599S,2,0x1f0000,0x110000)
def e1599D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1599L:LowerBin2 0xff0000 e1599S 0x1f0000 0x110000 2:=
  mkE (d:=e1599D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1449S:=[0x110011,0x30003,0x33]
def e1449B:Bound2:=(0x330033,e1449S,2,0x130033,0)
def e1449D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1449L:LowerBin2 0x330033 e1449S 0x130033 0 2:=
  mkE (d:=e1449D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1451S:=[0x110011,0x30003,0x33]
def e1451B:Bound2:=(0x330033,e1451S,2,0x130033,0x110011)
def e1451D:List Bound2:=[e1449B]
set_option maxHeartbeats 0 in
theorem e1451L:LowerBin2 0x330033 e1451S 0x130033 0x110011 2:=
  mkE (d:=e1451D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1449L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e635S:=[0x1000100000000,0x500000000]
def e635B:Bound2:=(0x5000500000000,e635S,1,0x1000100000000,0x1000500000000)
def e635D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e635L:LowerBin2 0x5000500000000 e635S 0x1000100000000 0x1000500000000 1:=
  mkE (d:=e635D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1423S:=[0x110011,0x50005,0x55]
def e1423B:Bound2:=(0x550055,e1423S,2,0x150015,0x110055)
def e1423D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1423L:LowerBin2 0x550055 e1423S 0x150015 0x110055 2:=
  mkE (d:=e1423D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1875S:=[0x55005500550055,0x33003300330033,0xf000f000f000f,0xff000000ff,0xff00ff]
def e1875B:Bound2:=(0xff00ff00ff00ff,e1875S,9,0x130033001f003f,0x1005500110055)
def e1875D:List Bound2:=[e1755B,e1827B,e1667B,e1695B,e1819B,e1683B,e1479B,e1231B,e1123B,e1583B,e1661B,e1259B,e1435B,e1699B,e671B,e447B,e1095B,e1463B,e1103B,e1287B,e923B,e495B,e1291B,e1467B,e1411B,e1599B,e1451B,e635B,e455B,e1423B,e903B]
def e1875T:=dagTrace2F 0xff00ff00ff00ff e1875S 8 (unpackForestF p3 10 11)
def e1875K:=(unpackLinksF p4 p5 17 6 11 10 7)
def e1875C:=dagCheckNode2F 0xff00ff00ff00ff 0x130033001f003f 0x1005500110055 e1875D 755 e1875T e1875K
set_option maxHeartbeats 0 in
theorem e1875R:dagCheckRoots2F 0xff00ff00ff00ff 0x130033001f003f 0x1005500110055 e1875D (dagRefF 755 e1875T e1875K 0) e1875S 8=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1875_0:treeBlockF 0 128 e1875C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1875_1:treeBlockF 128 256 e1875C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1875_2:treeBlockF 256 384 e1875C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1875_3:treeBlockF 384 512 e1875C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1875_4:treeBlockF 512 640 e1875C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1875_5:treeBlockF 640 755 e1875C=true:=by decide +kernel
theorem n_e1875:∀ i,0 ≤ i → i < 755 → e1875C i=true:=(block_join (block_join (block_join (fun i h1 h2 => treeBlockF_at b_e1875_0 h1 h2) (fun i h1 h2 => treeBlockF_at b_e1875_1 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_e1875_2 h1 h2) (fun i h1 h2 => treeBlockF_at b_e1875_3 h1 h2))) (block_join (fun i h1 h2 => treeBlockF_at b_e1875_4 h1 h2) (fun i h1 h2 => treeBlockF_at b_e1875_5 h1 h2)))
theorem e1875L:LowerBin2 0xff00ff00ff00ff e1875S 0x130033001f003f 0x1005500110055 9:=
  lowerDag2F (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1755L (knownBin2_cons e1827L (knownBin2_cons e1667L (knownBin2_cons e1695L (knownBin2_cons e1819L (knownBin2_cons e1683L (knownBin2_cons e1479L (knownBin2_cons e1231L (knownBin2_cons e1123L (knownBin2_cons e1583L (knownBin2_cons e1661L (knownBin2_cons e1259L (knownBin2_cons e1435L (knownBin2_cons e1699L (knownBin2_cons e671L (knownBin2_cons e447L (knownBin2_cons e1095L (knownBin2_cons e1463L (knownBin2_cons e1103L (knownBin2_cons e1287L (knownBin2_cons e923L (knownBin2_cons e495L (knownBin2_cons e1291L (knownBin2_cons e1467L (knownBin2_cons e1411L (knownBin2_cons e1599L (knownBin2_cons e1451L (knownBin2_cons e635L (knownBin2_cons e455L (knownBin2_cons e1423L (knownBin2_cons e903L knownBin2_nil))))))))))))))))))))))))))))))) (submask_all (by decide +kernel)) e1875R n_e1875
def e859S:=[0x1010,0x30]
def e859B:Bound2:=(0x3030,e859S,2,0x1030,0x10)
def e859D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e859L:LowerBin2 0x3030 e859S 0x1030 0x10 2:=
  mkE (d:=e859D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1571S:=[0x5050,0x3030,0xf0]
def e1571B:Bound2:=(0xf0f0,e1571S,3,0x1030,0x50)
def e1571D:List Bound2:=[e859B]
set_option maxHeartbeats 0 in
theorem e1571L:LowerBin2 0xf0f0 e1571S 0x1030 0x50 3:=
  mkE (d:=e1571D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e859L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1391S:=[0x10101010,0x300030,0x3030]
def e1391B:Bound2:=(0x30303030,e1391S,3,0x10101030,0x100010)
def e1391D:List Bound2:=[e859B]
set_option maxHeartbeats 0 in
theorem e1391L:LowerBin2 0x30303030 e1391S 0x10101030 0x100010 3:=
  mkE (d:=e1391D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e859L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1358S:=[0x10101010,0x500050,0x5050]
def e1358B:Bound2:=(0x50505050,e1358S,2,0,0x100050)
def e1358D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1358L:LowerBin2 0x50505050 e1358S 0 0x100050 2:=
  mkE (d:=e1358D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1359S:=[0x10101010,0x500050,0x5050]
def e1359B:Bound2:=(0x50505050,e1359S,2,0x10101010,0x100050)
def e1359D:List Bound2:=[e1358B]
set_option maxHeartbeats 0 in
theorem e1359L:LowerBin2 0x50505050 e1359S 0x10101010 0x100050 2:=
  mkE (d:=e1359D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1358L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1807S:=[0x50505050,0x30303030,0xf000f0,0xf0f0]
def e1807B:Bound2:=(0xf0f0f0f0,e1807S,6,0x10101030,0x100050)
def e1807D:List Bound2:=[e1479B,e1571B,e1391B,e859B,e1359B]
set_option maxHeartbeats 0 in
theorem e1807L:LowerBin2 0xf0f0f0f0 e1807S 0x10101030 0x100050 6:=
  mkE (d:=e1807D) (fr:=(unpackForestF p6 3 10)) (lk:=(unpackLinksF 0xe38e2aa28301 p7 6 3 10 3 4)) (c:=7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1479L (knownBin2_cons e1571L (knownBin2_cons e1391L (knownBin2_cons e859L (knownBin2_cons e1359L knownBin2_nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e907S:=[0x1100,0x500]
def e907B:Bound2:=(0x5500,e907S,2,0x1500,0x100)
def e907D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e907L:LowerBin2 0x5500 e907S 0x1500 0x100 2:=
  mkE (d:=e907D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e959S:=[0x1100,0x300]
def e959B:Bound2:=(0x3300,e959S,1,0x1100,0x100)
def e959D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e959L:LowerBin2 0x3300 e959S 0x1100 0x100 1:=
  mkE (d:=e959D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1023S:=[0x500,0x300]
def e1023B:Bound2:=(0xf00,e1023S,1,0x500,0x100)
def e1023D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1023L:LowerBin2 0xf00 e1023S 0x500 0x100 1:=
  mkE (d:=e1023D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1603S:=[0x5500,0x3300,0xf00]
def e1603B:Bound2:=(0xff00,e1603S,4,0x1500,0x100)
def e1603D:List Bound2:=[e907B,e959B,e1023B]
set_option maxHeartbeats 0 in
theorem e1603L:LowerBin2 0xff00 e1603S 0x1500 0x100 4:=
  mkE (d:=e1603D) (fr:=(unpackForestF 0xcc7 1 5)) (lk:=(unpackLinksF 0x119 0xcc7 3 1 5 1 2)) (c:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e907L (knownBin2_cons e959L (knownBin2_cons e1023L knownBin2_nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1515S:=[0x1111,0x505,0x55]
def e1515B:Bound2:=(0x5555,e1515S,3,0x1515,0x155)
def e1515D:List Bound2:=[e907B]
set_option maxHeartbeats 0 in
theorem e1515L:LowerBin2 0x5555 e1515S 0x1515 0x155 3:=
  mkE (d:=e1515D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e907L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e863S:=[0x404,0xc]
def e863B:Bound2:=(0xc0c,e863S,2,0x40c,0x4)
def e863D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e863L:LowerBin2 0xc0c e863S 0x40c 0x4 2:=
  mkE (d:=e863D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1539S:=[0x4444,0xc0c,0xcc]
def e1539B:Bound2:=(0xcccc,e1539S,3,0x40c,0x44)
def e1539D:List Bound2:=[e863B]
set_option maxHeartbeats 0 in
theorem e1539L:LowerBin2 0xcccc e1539S 0x40c 0x44 3:=
  mkE (d:=e1539D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e863L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1543S:=[0x1111,0x303,0x33]
def e1543B:Bound2:=(0x3333,e1543S,3,0x1133,0x111)
def e1543D:List Bound2:=[e859B]
set_option maxHeartbeats 0 in
theorem e1543L:LowerBin2 0x3333 e1543S 0x1133 0x111 3:=
  mkE (d:=e1543D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e859L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1575S:=[0x505,0x303,0xf]
def e1575B:Bound2:=(0xf0f,e1575S,3,0x50f,0x105)
def e1575D:List Bound2:=[e863B]
set_option maxHeartbeats 0 in
theorem e1575L:LowerBin2 0xf0f e1575S 0x50f 0x105 3:=
  mkE (d:=e1575D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e863L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1843S:=[0x5555,0x3333,0xf0f,0xff]
def e1843B:Bound2:=(0xffff,e1843S,6,0x153f,0x155)
def e1843D:List Bound2:=[e1603B,e1515B,e1539B,e1543B,e1575B,e1571B]
set_option maxHeartbeats 0 in
theorem e1843L:LowerBin2 0xffff e1843S 0x153f 0x155 6:=
  mkE (d:=e1843D) (fr:=(unpackForestF 0xf 1 4)) (lk:=(unpackLinksF 0x9 0xf 2 1 4 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1603L (knownBin2_cons e1515L (knownBin2_cons e1539L (knownBin2_cons e1543L (knownBin2_cons e1575L (knownBin2_cons e1571L knownBin2_nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e895S:=[0x11000000,0x5000000]
def e895B:Bound2:=(0x55000000,e895S,2,0x15000000,0x1000000)
def e895D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e895L:LowerBin2 0x55000000 e895S 0x15000000 0x1000000 2:=
  mkE (d:=e895D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e943S:=[0x11000000,0x3000000]
def e943B:Bound2:=(0x33000000,e943S,1,0x11000000,0x1000000)
def e943D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e943L:LowerBin2 0x33000000 e943S 0x11000000 0x1000000 1:=
  mkE (d:=e943D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1007S:=[0x5000000,0x3000000]
def e1007B:Bound2:=(0xf000000,e1007S,1,0x5000000,0x1000000)
def e1007D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1007L:LowerBin2 0xf000000 e1007S 0x5000000 0x1000000 1:=
  mkE (d:=e1007D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1595S:=[0x55000000,0x33000000,0xf000000]
def e1595B:Bound2:=(0xff000000,e1595S,4,0x15000000,0x1000000)
def e1595D:List Bound2:=[e895B,e943B,e1007B]
set_option maxHeartbeats 0 in
theorem e1595L:LowerBin2 0xff000000 e1595S 0x15000000 0x1000000 4:=
  mkE (d:=e1595D) (fr:=(unpackForestF 0xcc7 1 5)) (lk:=(unpackLinksF 0x119 0xcc7 3 1 5 1 2)) (c:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e895L (knownBin2_cons e943L (knownBin2_cons e1007L knownBin2_nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e843S:=[0x10100000,0x300000]
def e843B:Bound2:=(0x30300000,e843S,1,0x10100000,0x100000)
def e843D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e843L:LowerBin2 0x30300000 e843S 0x10100000 0x100000 1:=
  mkE (d:=e843D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e851S:=[0x1010000,0x30000]
def e851B:Bound2:=(0x3030000,e851S,1,0x1030000,0x1010000)
def e851D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e851L:LowerBin2 0x3030000 e851S 0x1030000 0x1010000 1:=
  mkE (d:=e851D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1535S:=[0x11110000,0x3030000,0x330000]
def e1535B:Bound2:=(0x33330000,e1535S,4,0x11130000,0x1110000)
def e1535D:List Bound2:=[e843B,e851B,e943B,e951B]
set_option maxHeartbeats 0 in
theorem e1535L:LowerBin2 0x33330000 e1535S 0x11130000 0x1110000 4:=
  mkE (d:=e1535D) (fr:=(unpackForestF 0x7 1 3)) (lk:=(unpackLinksF 0x9 0x7 2 1 3 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e843L (knownBin2_cons e851L (knownBin2_cons e943L (knownBin2_cons e951L knownBin2_nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1507S:=[0x11110000,0x5050000,0x550000]
def e1507B:Bound2:=(0x55550000,e1507S,3,0x15150000,0x1110000)
def e1507D:List Bound2:=[e895B]
set_option maxHeartbeats 0 in
theorem e1507L:LowerBin2 0x55550000 e1507S 0x15150000 0x1110000 3:=
  mkE (d:=e1507D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e895L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1563S:=[0x50500000,0x30300000,0xf00000]
def e1563B:Bound2:=(0xf0f00000,e1563S,2,0x10100000,0x100000)
def e1563D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1563L:LowerBin2 0xf0f00000 e1563S 0x10100000 0x100000 2:=
  mkE (d:=e1563D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e791S:=[0x10100000,0x500000]
def e791B:Bound2:=(0x50500000,e791S,1,0x10100000,0x100000)
def e791D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e791L:LowerBin2 0x50500000 e791S 0x10100000 0x100000 1:=
  mkE (d:=e791D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1839S:=[0x55550000,0x33330000,0xf0f0000,0xff0000]
def e1839B:Bound2:=(0xffff0000,e1839S,6,0x151f0000,0x1110000)
def e1839D:List Bound2:=[e1595B,e1535B,e1507B,e1563B,e791B,e843B,e903B]
set_option maxHeartbeats 0 in
theorem e1839L:LowerBin2 0xffff0000 e1839S 0x151f0000 0x1110000 6:=
  mkE (d:=e1839D) (fr:=(unpackForestF p8 3 10)) (lk:=(unpackLinksF p1 p9 6 2 10 4 3)) (c:=10) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1595L (knownBin2_cons e1535L (knownBin2_cons e1507L (knownBin2_cons e1563L (knownBin2_cons e791L (knownBin2_cons e843L (knownBin2_cons e903L knownBin2_nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1795S:=[0x11111111,0x3030303,0x330033,0x3333]
def e1795B:Bound2:=(0x33333333,e1795S,5,0x11131133,0x1110111)
def e1795D:List Bound2:=[e1535B]
set_option maxHeartbeats 0 in
theorem e1795L:LowerBin2 0x33333333 e1795S 0x11131133 0x1110111 5:=
  mkE (d:=e1795D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1535L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1779S:=[0x11111111,0x5050505,0x550055,0x5555]
def e1779B:Bound2:=(0x55555555,e1779S,5,0x15151515,0x1110155)
def e1779D:List Bound2:=[e1507B,e907B,e1515B,e1359B]
set_option maxHeartbeats 0 in
theorem e1779L:LowerBin2 0x55555555 e1779S 0x15151515 0x1110155 5:=
  mkE (d:=e1779D) (fr:=(unpackForestF 0x18ff1b80f 1 10)) (lk:=(unpackLinksF 0xcc61 0xa3f63700f 4 2 10 2 3)) (c:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1507L (knownBin2_cons e907L (knownBin2_cons e1515L (knownBin2_cons e1359L knownBin2_nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1823S:=[0x55005500,0x33003300,0xf000f00,0xff00]
def e1823B:Bound2:=(0xff00ff00,e1823S,4,0x15001500,0x1000100)
def e1823D:List Bound2:=[e1595B]
set_option maxHeartbeats 0 in
theorem e1823L:LowerBin2 0xff00ff00 e1823S 0x15001500 0x1000100 4:=
  mkE (d:=e1823D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1595L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1395S:=[0x4040404,0xc000c,0xc0c]
def e1395B:Bound2:=(0xc0c0c0c,e1395S,3,0x40c040c,0x4)
def e1395D:List Bound2:=[e863B]
set_option maxHeartbeats 0 in
theorem e1395L:LowerBin2 0xc0c0c0c e1395S 0x40c040c 0x4 3:=
  mkE (d:=e1395D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e863L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1791S:=[0x44444444,0xc0c0c0c,0xcc00cc,0xcccc]
def e1791B:Bound2:=(0xcccccccc,e1791S,4,0x40c040c,0x44)
def e1791D:List Bound2:=[e1395B]
set_option maxHeartbeats 0 in
theorem e1791L:LowerBin2 0xcccccccc e1791S 0x40c040c 0x44 4:=
  mkE (d:=e1791D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1395L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1811S:=[0x5050505,0x3030303,0xf000f,0xf0f]
def e1811B:Bound2:=(0xf0f0f0f,e1811S,4,0x50f050f,0x1010105)
def e1811D:List Bound2:=[e1395B]
set_option maxHeartbeats 0 in
theorem e1811L:LowerBin2 0xf0f0f0f e1811S 0x50f050f 0x1010105 4:=
  mkE (d:=e1811D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1395L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1891S:=[0x55555555,0x33333333,0xf0f0f0f,0xff00ff,0xffff]
def e1891B:Bound2:=(0xffffffff,e1891S,9,0x151f153f,0x1110155)
def e1891D:List Bound2:=[e1807B,e1843B,e1827B,e1839B,e1795B,e1779B,e1823B,e1791B,e1811B,e1395B,e1603B,e1479B,e1535B,e1391B,e895B,e1539B,e1575B,e859B,e1595B,e1423B,e863B,e907B,e1451B,e1543B]
def e1891T:=dagTrace2F 0xffffffff e1891S 8 (unpackForestF p10 8 11)
def e1891K:=(unpackLinksF p11 p12 13 5 11 8 6)
def e1891C:=dagCheckNode2F 0xffffffff 0x151f153f 0x1110155 e1891D 135 e1891T e1891K
set_option maxHeartbeats 0 in
theorem e1891R:dagCheckRoots2F 0xffffffff 0x151f153f 0x1110155 e1891D (dagRefF 135 e1891T e1891K 0) e1891S 8=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1891_0:treeBlockF 0 128 e1891C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1891_1:treeBlockF 128 135 e1891C=true:=by decide +kernel
theorem n_e1891:∀ i,0 ≤ i → i < 135 → e1891C i=true:=(block_join (fun i h1 h2 => treeBlockF_at b_e1891_0 h1 h2) (fun i h1 h2 => treeBlockF_at b_e1891_1 h1 h2))
theorem e1891L:LowerBin2 0xffffffff e1891S 0x151f153f 0x1110155 9:=
  lowerDag2F (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1807L (knownBin2_cons e1843L (knownBin2_cons e1827L (knownBin2_cons e1839L (knownBin2_cons e1795L (knownBin2_cons e1779L (knownBin2_cons e1823L (knownBin2_cons e1791L (knownBin2_cons e1811L (knownBin2_cons e1395L (knownBin2_cons e1603L (knownBin2_cons e1479L (knownBin2_cons e1535L (knownBin2_cons e1391L (knownBin2_cons e895L (knownBin2_cons e1539L (knownBin2_cons e1575L (knownBin2_cons e859L (knownBin2_cons e1595L (knownBin2_cons e1423L (knownBin2_cons e863L (knownBin2_cons e907L (knownBin2_cons e1451L (knownBin2_cons e1543L knownBin2_nil)))))))))))))))))))))))) (submask_all (by decide +kernel)) e1891R n_e1891
def e1707S:=[0x1111000011110000,0x505000005050000,0x55000000550000,0x55550000]
def e1707B:Bound2:=(0x5555000055550000,e1707S,5,0x1111000015150000,0x101000001110000)
def e1707D:List Bound2:=[e1231B]
set_option maxHeartbeats 0 in
theorem e1707L:LowerBin2 0x5555000055550000 e1707S 0x1111000015150000 0x101000001110000 5:=
  mkE (d:=e1707D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1231L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1723S:=[0x1111000011110000,0x303000003030000,0x33000000330000,0x33330000]
def e1723B:Bound2:=(0x3333000033330000,e1723S,5,0x1113000011130000,0x101000001110000)
def e1723D:List Bound2:=[e1535B]
set_option maxHeartbeats 0 in
theorem e1723L:LowerBin2 0x3333000033330000 e1723S 0x1113000011130000 0x101000001110000 5:=
  mkE (d:=e1723D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1535L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1831S:=[0x5555000000000000,0x3333000000000000,0xf0f000000000000,0xff000000000000]
def e1831B:Bound2:=(0xffff000000000000,e1831S,5,0x1113000000000000,0x101000000000000)
def e1831D:List Bound2:=[e1583B]
set_option maxHeartbeats 0 in
theorem e1831L:LowerBin2 0xffff000000000000 e1831S 0x1113000000000000 0x101000000000000 5:=
  mkE (d:=e1831D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1583L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e443S:=[0x100000001000000,0x5000000]
def e443B:Bound2:=(0x500000005000000,e443S,1,0x100000005000000,0x100000001000000)
def e443D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e443L:LowerBin2 0x500000005000000 e443S 0x100000005000000 0x100000001000000 1:=
  mkE (d:=e443D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1283S:=[0x500000005000000,0x300000003000000,0xf000000]
def e1283B:Bound2:=(0xf0000000f000000,e1283S,3,0x100000005000000,0x100000001000000)
def e1283D:List Bound2:=[e443B]
set_option maxHeartbeats 0 in
theorem e1283L:LowerBin2 0xf0000000f000000 e1283S 0x100000005000000 0x100000001000000 3:=
  mkE (d:=e1283D) (fr:=(unpackForestF 0x7 1 3)) (lk:=(unpackLinksF 0x9 0x7 2 1 3 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e443L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1739S:=[0x505000005050000,0x303000003030000,0xf0000000f0000,0xf0f0000]
def e1739B:Bound2:=(0xf0f00000f0f0000,e1739S,4,0x1030000050f0000,0x101000001010000)
def e1739D:List Bound2:=[e1283B]
set_option maxHeartbeats 0 in
theorem e1739L:LowerBin2 0xf0f00000f0f0000 e1739S 0x1030000050f0000 0x101000001010000 4:=
  mkE (d:=e1739D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1283L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1751S:=[0x5500000055000000,0x3300000033000000,0xf0000000f000000,0xff000000]
def e1751B:Bound2:=(0xff000000ff000000,e1751S,5,0x1100000015000000,0x100000001000000)
def e1751D:List Bound2:=[e1595B]
set_option maxHeartbeats 0 in
theorem e1751L:LowerBin2 0xff000000ff000000 e1751S 0x1100000015000000 0x100000001000000 5:=
  mkE (d:=e1751D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1595L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1734S:=[0x5050000050500000,0x3030000030300000,0xf0000000f00000,0xf0f00000]
def e1734B:Bound2:=(0xf0f00000f0f00000,e1734S,3,0,0x100000)
def e1734D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1734L:LowerBin2 0xf0f00000f0f00000 e1734S 0 0x100000 3:=
  mkE (d:=e1734D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1735S:=[0x5050000050500000,0x3030000030300000,0xf0000000f00000,0xf0f00000]
def e1735B:Bound2:=(0xf0f00000f0f00000,e1735S,3,0x1010000010100000,0x100000)
def e1735D:List Bound2:=[e1734B]
set_option maxHeartbeats 0 in
theorem e1735L:LowerBin2 0xf0f00000f0f00000 e1735S 0x1010000010100000 0x100000 3:=
  mkE (d:=e1735D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1734L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1194S:=[0x1010000010100000,0x30000000300000,0x30300000]
def e1194B:Bound2:=(0x3030000030300000,e1194S,2,0,0x100000)
def e1194D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1194L:LowerBin2 0x3030000030300000 e1194S 0 0x100000 2:=
  mkE (d:=e1194D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1195S:=[0x1010000010100000,0x30000000300000,0x30300000]
def e1195B:Bound2:=(0x3030000030300000,e1195S,2,0x1010000010100000,0x100000)
def e1195D:List Bound2:=[e1194B]
set_option maxHeartbeats 0 in
theorem e1195L:LowerBin2 0x3030000030300000 e1195S 0x1010000010100000 0x100000 2:=
  mkE (d:=e1195D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1194L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1166S:=[0x1010000010100000,0x50000000500000,0x50500000]
def e1166B:Bound2:=(0x5050000050500000,e1166S,2,0,0x100000)
def e1166D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1166L:LowerBin2 0x5050000050500000 e1166S 0 0x100000 2:=
  mkE (d:=e1166D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1167S:=[0x1010000010100000,0x50000000500000,0x50500000]
def e1167B:Bound2:=(0x5050000050500000,e1167S,2,0x1010000010100000,0x100000)
def e1167D:List Bound2:=[e1166B]
set_option maxHeartbeats 0 in
theorem e1167L:LowerBin2 0x5050000050500000 e1167S 0x1010000010100000 0x100000 2:=
  mkE (d:=e1167D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1166L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e823S:=[0x101000000000000,0x3000000000000]
def e823B:Bound2:=(0x303000000000000,e823S,1,0x103000000000000,0x101000000000000)
def e823D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e823L:LowerBin2 0x303000000000000 e823S 0x103000000000000 0x101000000000000 1:=
  mkE (d:=e823D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1551S:=[0x505000000000000,0x303000000000000,0xf000000000000]
def e1551B:Bound2:=(0xf0f000000000000,e1551S,3,0x103000000000000,0x101000000000000)
def e1551D:List Bound2:=[e823B]
set_option maxHeartbeats 0 in
theorem e1551L:LowerBin2 0xf0f000000000000 e1551S 0x103000000000000 0x101000000000000 3:=
  mkE (d:=e1551D) (fr:=(unpackForestF 0x7 1 3)) (lk:=(unpackLinksF 0x9 0x7 2 1 3 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e823L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1223S:=[0x1100000011000000,0x500000005000000,0x55000000]
def e1223B:Bound2:=(0x5500000055000000,e1223S,3,0x1100000015000000,0x100000001000000)
def e1223D:List Bound2:=[e895B]
set_option maxHeartbeats 0 in
theorem e1223L:LowerBin2 0x5500000055000000 e1223S 0x1100000015000000 0x100000001000000 3:=
  mkE (d:=e1223D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e895L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1519S:=[0x1111000000000000,0x303000000000000,0x33000000000000]
def e1519B:Bound2:=(0x3333000000000000,e1519S,3,0x1113000000000000,0x101000000000000)
def e1519D:List Bound2:=[e923B]
set_option maxHeartbeats 0 in
theorem e1519L:LowerBin2 0x3333000000000000 e1519S 0x1113000000000000 0x101000000000000 3:=
  mkE (d:=e1519D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e923L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1567S:=[0x5050000,0x3030000,0xf0000]
def e1567B:Bound2:=(0xf0f0000,e1567S,2,0x50f0000,0x1010000)
def e1567D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1567L:LowerBin2 0xf0f0000 e1567S 0x50f0000 0x1010000 2:=
  mkE (d:=e1567D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1579S:=[0x5500000000000000,0x3300000000000000,0xf00000000000000]
def e1579B:Bound2:=(0xff00000000000000,e1579S,2,0x1100000000000000,0x100000000000000)
def e1579D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1579L:LowerBin2 0xff00000000000000 e1579S 0x1100000000000000 0x100000000000000 2:=
  mkE (d:=e1579D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1879S:=[0x5555000055550000,0x3333000033330000,0xf0f00000f0f0000,0xff000000ff0000,0xffff0000]
def e1879B:Bound2:=(0xffff0000ffff0000,e1879S,9,0x11130000151f0000,0x101000001110000)
def e1879D:List Bound2:=[e1755B,e1839B,e1707B,e1723B,e1831B,e1739B,e1751B,e1735B,e1231B,e1535B,e1195B,e1167B,e1583B,e1283B,e1551B,e455B,e1223B,e1519B,e1595B,e1287B,e1563B,e1259B,e1507B,e923B,e1567B,e1599B,e443B,e895B,e1291B,e903B,e1579B]
def e1879T:=dagTrace2F 0xffff0000ffff0000 e1879S 8 (unpackForestF p13 10 11)
def e1879K:=(unpackLinksF p14 p15 17 6 11 10 7)
def e1879C:=dagCheckNode2F 0xffff0000ffff0000 0x11130000151f0000 0x101000001110000 e1879D 800 e1879T e1879K
set_option maxHeartbeats 0 in
theorem e1879R:dagCheckRoots2F 0xffff0000ffff0000 0x11130000151f0000 0x101000001110000 e1879D (dagRefF 800 e1879T e1879K 0) e1879S 8=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1879_0:treeBlockF 0 128 e1879C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1879_1:treeBlockF 128 256 e1879C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1879_2:treeBlockF 256 384 e1879C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1879_3:treeBlockF 384 512 e1879C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1879_4:treeBlockF 512 640 e1879C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1879_5:treeBlockF 640 768 e1879C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1879_6:treeBlockF 768 800 e1879C=true:=by decide +kernel
theorem n_e1879:∀ i,0 ≤ i → i < 800 → e1879C i=true:=(block_join (block_join (block_join (fun i h1 h2 => treeBlockF_at b_e1879_0 h1 h2) (fun i h1 h2 => treeBlockF_at b_e1879_1 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_e1879_2 h1 h2) (fun i h1 h2 => treeBlockF_at b_e1879_3 h1 h2))) (block_join (block_join (fun i h1 h2 => treeBlockF_at b_e1879_4 h1 h2) (fun i h1 h2 => treeBlockF_at b_e1879_5 h1 h2)) (fun i h1 h2 => treeBlockF_at b_e1879_6 h1 h2)))
theorem e1879L:LowerBin2 0xffff0000ffff0000 e1879S 0x11130000151f0000 0x101000001110000 9:=
  lowerDag2F (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1755L (knownBin2_cons e1839L (knownBin2_cons e1707L (knownBin2_cons e1723L (knownBin2_cons e1831L (knownBin2_cons e1739L (knownBin2_cons e1751L (knownBin2_cons e1735L (knownBin2_cons e1231L (knownBin2_cons e1535L (knownBin2_cons e1195L (knownBin2_cons e1167L (knownBin2_cons e1583L (knownBin2_cons e1283L (knownBin2_cons e1551L (knownBin2_cons e455L (knownBin2_cons e1223L (knownBin2_cons e1519L (knownBin2_cons e1595L (knownBin2_cons e1287L (knownBin2_cons e1563L (knownBin2_cons e1259L (knownBin2_cons e1507L (knownBin2_cons e923L (knownBin2_cons e1567L (knownBin2_cons e1599L (knownBin2_cons e443L (knownBin2_cons e895L (knownBin2_cons e1291L (knownBin2_cons e903L (knownBin2_cons e1579L knownBin2_nil))))))))))))))))))))))))))))))) (submask_all (by decide +kernel)) e1879R n_e1879
def e1863S:=[0x5050505050505050,0x3030303030303030,0xf000f000f000f0,0xf0f00000f0f0,0xf0f0f0f0]
def e1863B:Bound2:=(0xf0f0f0f0f0f0f0f0,e1863S,7,0x1010103010101030,0x5000100050)
def e1863D:List Bound2:=[e1807B]
set_option maxHeartbeats 0 in
theorem e1863L:LowerBin2 0xf0f0f0f0f0f0f0f0 e1863S 0x1010103010101030 0x5000100050 7:=
  mkE (d:=e1863D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1807L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1375S:=[0x1010101000000000,0x30003000000000,0x303000000000]
def e1375B:Bound2:=(0x3030303000000000,e1375S,3,0x1010103000000000,0x1000000000)
def e1375D:List Bound2:=[e671B]
set_option maxHeartbeats 0 in
theorem e1375L:LowerBin2 0x3030303000000000 e1375S 0x1010103000000000 0x1000000000 3:=
  mkE (d:=e1375D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e671L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1647S:=[0x1010101010101010,0x30003000300030,0x303000003030,0x30303030]
def e1647B:Bound2:=(0x3030303030303030,e1647S,5,0x1010103010101030,0x1000100010)
def e1647D:List Bound2:=[e1123B,e1375B,e859B,e1195B,e1391B]
set_option maxHeartbeats 0 in
theorem e1647L:LowerBin2 0x3030303030303030 e1647S 0x1010103010101030 0x1000100010 5:=
  mkE (d:=e1647D) (fr:=(unpackForestF 0xf 1 4)) (lk:=(unpackLinksF 0x9 0xf 2 1 4 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1123L (knownBin2_cons e1375L (knownBin2_cons e859L (knownBin2_cons e1195L (knownBin2_cons e1391L knownBin2_nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1787S:=[0x1111111100000000,0x303030300000000,0x33003300000000,0x333300000000]
def e1787B:Bound2:=(0x3333333300000000,e1787S,5,0x1113113300000000,0x101011100000000)
def e1787D:List Bound2:=[e1519B,e1435B,e1375B]
set_option maxHeartbeats 0 in
theorem e1787L:LowerBin2 0x3333333300000000 e1787S 0x1113113300000000 0x101011100000000 5:=
  mkE (d:=e1787D) (fr:=(unpackForestF 0xf 1 4)) (lk:=(unpackLinksF 0x9 0xf 2 1 4 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1519L (knownBin2_cons e1435L (knownBin2_cons e1375L knownBin2_nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e927S:=[0x110000000000,0x30000000000]
def e927B:Bound2:=(0x330000000000,e927S,1,0x110000000000,0x10000000000)
def e927D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e927L:LowerBin2 0x330000000000 e927S 0x110000000000 0x10000000000 1:=
  mkE (d:=e927D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e831S:=[0x101000000000,0x3000000000]
def e831B:Bound2:=(0x303000000000,e831S,2,0x103000000000,0x1000000000)
def e831D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e831L:LowerBin2 0x303000000000 e831S 0x103000000000 0x1000000000 2:=
  mkE (d:=e831D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1527S:=[0x111100000000,0x30300000000,0x3300000000]
def e1527B:Bound2:=(0x333300000000,e1527S,3,0x113300000000,0x11100000000)
def e1527D:List Bound2:=[e831B]
set_option maxHeartbeats 0 in
theorem e1527L:LowerBin2 0x333300000000 e1527S 0x113300000000 0x11100000000 3:=
  mkE (d:=e1527D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e831L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1731S:=[0x111100001111,0x30300000303,0x3300000033,0x3333]
def e1731B:Bound2:=(0x333300003333,e1731S,3,0x113300001133,0x11100000111)
def e1731D:List Bound2:=[e1527B]
set_option maxHeartbeats 0 in
theorem e1731L:LowerBin2 0x333300003333 e1731S 0x113300001133 0x11100000111 3:=
  mkE (d:=e1731D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1527L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1859S:=[0x1111111111111111,0x303030303030303,0x33003300330033,0x333300003333,0x33333333]
def e1859B:Bound2:=(0x3333333333333333,e1859S,7,0x1113113311131133,0x101011101110111)
def e1859D:List Bound2:=[e1795B,e1723B,e1647B,e1683B,e1787B,e927B,e1543B,e1731B]
set_option maxHeartbeats 0 in
theorem e1859L:LowerBin2 0x3333333333333333 e1859S 0x1113113311131133 0x101011101110111 7:=
  mkE (d:=e1859D) (fr:=(unpackForestF 0xc9790e9701f 1 10)) (lk:=(unpackLinksF 0x10840e1 0xe4ba4352e01f 5 2 10 2 3)) (c:=4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1795L (knownBin2_cons e1723L (knownBin2_cons e1647L (knownBin2_cons e1683L (knownBin2_cons e1787L (knownBin2_cons e927L (knownBin2_cons e1543L (knownBin2_cons e1731L knownBin2_nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1191S:=[0x10100000101,0x500000005,0x505]
def e1191B:Bound2:=(0x50500000505,e1191S,2,0x10100000505,0x10500000105)
def e1191D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1191L:LowerBin2 0x50500000505 e1191S 0x10100000505 0x10500000105 2:=
  mkE (d:=e1191D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1639S:=[0x101010101010101,0x5000500050005,0x50500000505,0x5050505]
def e1639B:Bound2:=(0x505050505050505,e1639S,3,0x101010105050505,0x101010501010105)
def e1639D:List Bound2:=[e1191B]
set_option maxHeartbeats 0 in
theorem e1639L:LowerBin2 0x505050505050505 e1639S 0x101010105050505 0x101010501010105 3:=
  mkE (d:=e1639D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1191L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1630S:=[0x1010101010101010,0x50005000500050,0x505000005050,0x50505050]
def e1630B:Bound2:=(0x5050505050505050,e1630S,3,0,0x5000100050)
def e1630D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1630L:LowerBin2 0x5050505050505050 e1630S 0 0x5000100050 3:=
  mkE (d:=e1630D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1631S:=[0x1010101010101010,0x50005000500050,0x505000005050,0x50505050]
def e1631B:Bound2:=(0x5050505050505050,e1631S,3,0x1010101010101010,0x5000100050)
def e1631D:List Bound2:=[e1630B]
set_option maxHeartbeats 0 in
theorem e1631L:LowerBin2 0x5050505050505050 e1631S 0x1010101010101010 0x5000100050 3:=
  mkE (d:=e1631D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1630L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1235S:=[0x110000001100,0x50000000500,0x5500]
def e1235B:Bound2:=(0x550000005500,e1235S,3,0x110000001500,0x10000000100)
def e1235D:List Bound2:=[e907B]
set_option maxHeartbeats 0 in
theorem e1235L:LowerBin2 0x550000005500 e1235S 0x110000001500 0x10000000100 3:=
  mkE (d:=e1235D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e907L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1715S:=[0x111100001111,0x50500000505,0x5500000055,0x5555]
def e1715B:Bound2:=(0x555500005555,e1715S,4,0x111100001515,0x15500000155)
def e1715D:List Bound2:=[e1235B]
set_option maxHeartbeats 0 in
theorem e1715L:LowerBin2 0x555500005555 e1715S 0x111100001515 0x15500000155 4:=
  mkE (d:=e1715D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1235L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1851S:=[0x1111111111111111,0x505050505050505,0x55005500550055,0x555500005555,0x55555555]
def e1851B:Bound2:=(0x5555555555555555,e1851S,7,0x1111111115151515,0x101015501110155)
def e1851D:List Bound2:=[e1707B,e1667B,e1779B,e1639B,e1631B,e1223B,e1715B]
set_option maxHeartbeats 0 in
theorem e1851L:LowerBin2 0x5555555555555555 e1851S 0x1111111115151515 0x101015501110155 7:=
  mkE (d:=e1851D) (fr:=(unpackForestF p16 3 11)) (lk:=(unpackLinksF p17 p18 7 3 11 4 4)) (c:=11) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1707L (knownBin2_cons e1667L (knownBin2_cons e1779L (knownBin2_cons e1639L (knownBin2_cons e1631L (knownBin2_cons e1223L (knownBin2_cons e1715L knownBin2_nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e787S:=[0x10100000000,0x500000000]
def e787B:Bound2:=(0x50500000000,e787S,1,0x10100000000,0x10500000000)
def e787D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e787L:LowerBin2 0x50500000000 e787S 0x10100000000 0x10500000000 1:=
  mkE (d:=e787D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e839S:=[0x10100000000,0x300000000]
def e839B:Bound2:=(0x30300000000,e839S,1,0x10300000000,0x10100000000)
def e839D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e839L:LowerBin2 0x30300000000 e839S 0x10300000000 0x10100000000 1:=
  mkE (d:=e839D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e990S:=[0x50000000000,0x30000000000]
def e990B:Bound2:=(0xf0000000000,e990S,1,0,0x10000000000)
def e990D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e990L:LowerBin2 0xf0000000000 e990S 0 0x10000000000 1:=
  mkE (d:=e990D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1559S:=[0x50500000000,0x30300000000,0xf00000000]
def e1559B:Bound2:=(0xf0f00000000,e1559S,4,0x10300000000,0x10500000000)
def e1559D:List Bound2:=[e787B,e839B,e990B]
set_option maxHeartbeats 0 in
theorem e1559L:LowerBin2 0xf0f00000000 e1559S 0x10300000000 0x10500000000 4:=
  mkE (d:=e1559D) (fr:=(unpackForestF 0xc8e2f87c07 1 9)) (lk:=(unpackLinksF 0x10840e1 0xe470bd0f807 5 2 9 2 3)) (c:=4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e787L (knownBin2_cons e839L (knownBin2_cons e990L knownBin2_nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1747S:=[0x50500000505,0x30300000303,0xf0000000f,0xf0f]
def e1747B:Bound2:=(0xf0f00000f0f,e1747S,5,0x1030000050f,0x10500000105)
def e1747D:List Bound2:=[e1559B]
set_option maxHeartbeats 0 in
theorem e1747L:LowerBin2 0xf0f00000f0f e1747S 0x1030000050f 0x10500000105 5:=
  mkE (d:=e1747D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1559L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1867S:=[0x505050505050505,0x303030303030303,0xf000f000f000f,0xf0f00000f0f,0xf0f0f0f]
def e1867B:Bound2:=(0xf0f0f0f0f0f0f0f,e1867S,6,0x1030103050f050f,0x101010501010105)
def e1867D:List Bound2:=[e1747B]
set_option maxHeartbeats 0 in
theorem e1867L:LowerBin2 0xf0f0f0f0f0f0f0f e1867S 0x1030103050f050f 0x101010501010105 6:=
  mkE (d:=e1867D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1747L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1803S:=[0x505050500000000,0x303030300000000,0xf000f00000000,0xf0f00000000]
def e1803B:Bound2:=(0xf0f0f0f00000000,e1803S,5,0x103010300000000,0x101010500000000)
def e1803D:List Bound2:=[e1559B]
set_option maxHeartbeats 0 in
theorem e1803L:LowerBin2 0xf0f0f0f00000000 e1803S 0x103010300000000 0x101010500000000 5:=
  mkE (d:=e1803D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1559L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1887S:=[0x5555555500000000,0x3333333300000000,0xf0f0f0f00000000,0xff00ff00000000,0xffff00000000]
def e1887B:Bound2:=(0xffffffff00000000,e1887S,7,0x1113113300000000,0x101015500000000)
def e1887D:List Bound2:=[e1831B,e1803B,e1819B,e1787B]
set_option maxHeartbeats 0 in
theorem e1887L:LowerBin2 0xffffffff00000000 e1887S 0x1113113300000000 0x101015500000000 7:=
  mkE (d:=e1887D) (fr:=(unpackForestF 0x1f 1 5)) (lk:=(unpackLinksF 0x9 0x1f 2 1 5 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1831L (knownBin2_cons e1803L (knownBin2_cons e1819L (knownBin2_cons e1787L knownBin2_nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1215S:=[0x40400000404,0xc0000000c,0xc0c]
def e1215B:Bound2:=(0xc0c00000c0c,e1215S,3,0x40c,0x400000004)
def e1215D:List Bound2:=[e863B]
set_option maxHeartbeats 0 in
theorem e1215L:LowerBin2 0xc0c00000c0c e1215S 0x40c 0x400000004 3:=
  mkE (d:=e1215D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e863L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1651S:=[0x404040404040404,0xc000c000c000c,0xc0c00000c0c,0xc0c0c0c]
def e1651B:Bound2:=(0xc0c0c0c0c0c0c0c,e1651S,4,0x40c040c,0x400000004)
def e1651D:List Bound2:=[e1215B]
set_option maxHeartbeats 0 in
theorem e1651L:LowerBin2 0xc0c0c0c0c0c0c0c e1651S 0x40c040c 0x400000004 4:=
  mkE (d:=e1651D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1215L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1855S:=[0x4444444444444444,0xc0c0c0c0c0c0c0c,0xcc00cc00cc00cc,0xcccc0000cccc,0xcccccccc]
def e1855B:Bound2:=(0xcccccccccccccccc,e1855S,5,0x40c040c,0x4400000044)
def e1855D:List Bound2:=[e1651B]
set_option maxHeartbeats 0 in
theorem e1855L:LowerBin2 0xcccccccccccccccc e1855S 0x40c040c 0x4400000044 5:=
  mkE (d:=e1855D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1651L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1883S:=[0x555500005555,0x333300003333,0xf0f00000f0f,0xff000000ff,0xffff]
def e1883B:Bound2:=(0xffff0000ffff,e1883S,7,0x11330000153f,0x15500000155)
def e1883D:List Bound2:=[e1843B]
set_option maxHeartbeats 0 in
theorem e1883L:LowerBin2 0xffff0000ffff e1883S 0x11330000153f 0x15500000155 7:=
  mkE (d:=e1883D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1843L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1835S:=[0x555500000000,0x333300000000,0xf0f00000000,0xff00000000]
def e1835B:Bound2:=(0xffff00000000,e1835S,5,0x113300000000,0x15500000000)
def e1835D:List Bound2:=[e1559B]
set_option maxHeartbeats 0 in
theorem e1835L:LowerBin2 0xffff00000000 e1835S 0x113300000000 0x15500000000 5:=
  mkE (d:=e1835D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1559L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1727S:=[0x444400004444,0xc0c00000c0c,0xcc000000cc,0xcccc]
def e1727B:Bound2:=(0xcccc0000cccc,e1727S,4,0x40c,0x4400000044)
def e1727D:List Bound2:=[e1215B]
set_option maxHeartbeats 0 in
theorem e1727L:LowerBin2 0xcccc0000cccc e1727S 0x40c 0x4400000044 4:=
  mkE (d:=e1727D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1215L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1845S:=[0x2222222222222222,0xa0a0a0a0a0a0a0a,0xaa00aa00aa00aa,0xaaaa0000aaaa,0xaaaaaaaa]
def e1845B:Bound2:=(0xaaaaaaaaaaaaaaaa,e1845S,5,0x20022000a002a,0)
def e1845D:List Bound2:=[e1661B]
set_option maxHeartbeats 0 in
theorem e1845L:LowerBin2 0xaaaaaaaaaaaaaaaa e1845S 0x20022000a002a 0 5:=
  mkE (d:=e1845D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1661L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1759S:=[0x550000005500,0x330000003300,0xf0000000f00,0xff00]
def e1759B:Bound2:=(0xff000000ff00,e1759S,5,0x110000001500,0x10000000100)
def e1759D:List Bound2:=[e1603B]
set_option maxHeartbeats 0 in
theorem e1759L:LowerBin2 0xff000000ff00 e1759S 0x110000001500 0x10000000100 5:=
  mkE (d:=e1759D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1603L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1799S:=[0x5050505000000000,0x3030303000000000,0xf000f000000000,0xf0f000000000]
def e1799B:Bound2:=(0xf0f0f0f000000000,e1799S,4,0x1010103000000000,0x5000000000)
def e1799D:List Bound2:=[e1375B]
set_option maxHeartbeats 0 in
theorem e1799L:LowerBin2 0xf0f0f0f000000000 e1799S 0x1010103000000000 0x5000000000 4:=
  mkE (d:=e1799D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1375L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e463S:=[0x10000000100,0x500]
def e463B:Bound2:=(0x50000000500,e463S,1,0x10000000500,0x10000000100)
def e463D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e463L:LowerBin2 0x50000000500 e463S 0x10000000500 0x10000000100 1:=
  mkE (d:=e463D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1299S:=[0x50000000500,0x30000000300,0xf00]
def e1299B:Bound2:=(0xf0000000f00,e1299S,3,0x10000000500,0x10000000100)
def e1299D:List Bound2:=[e463B]
set_option maxHeartbeats 0 in
theorem e1299L:LowerBin2 0xf0000000f00 e1299S 0x10000000500 0x10000000100 3:=
  mkE (d:=e1299D) (fr:=(unpackForestF 0x7 1 3)) (lk:=(unpackLinksF 0x9 0x7 2 1 3 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e463L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1691S:=[0x500050005000500,0x300030003000300,0xf0000000f00,0xf000f00]
def e1691B:Bound2:=(0xf000f000f000f00,e1691S,3,0x100010005000500,0x100010001000100)
def e1691D:List Bound2:=[e1283B]
set_option maxHeartbeats 0 in
theorem e1691L:LowerBin2 0xf000f000f000f00 e1691S 0x100010005000500 0x100010001000100 3:=
  mkE (d:=e1691D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1283L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rbD:List Bound2:=[e1875B,e1891B,e1879B,e1863B,e1859B,e1851B,e1867B,e1887B,e1855B,e1883B,e1647B,e1651B,e1751B,e1803B,e1747B,e1807B,e1835B,e1727B,e1779B,e1845B]
def rbT:=dagTrace2F fullMask crootStock 10 (unpackForestF p19 7 11)
def rbK:=(unpackLinksF p20 p21 11 4 11 7 5)
def rbC:=dagCheckNode2F fullMask 0x11131133151f153f 0x101015501110155 rbD 80 rbT rbK
set_option maxHeartbeats 0 in
theorem rbR:dagCheckRoots2F fullMask 0x11131133151f153f 0x101015501110155 rbD (dagRefF 80 rbT rbK 0) crootStock 10=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_rb:treeBlockF 0 80 rbC=true:=by decide +kernel
theorem root_bin_low:LowerBin2 fullMask crootStock (canon fullMask 0x11131133151f153f) (canon fullMask 0xfefefeaafeeefeaa) (12-1):=
  lowerDag2F (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1875L (knownBin2_cons e1891L (knownBin2_cons e1879L (knownBin2_cons e1863L (knownBin2_cons e1859L (knownBin2_cons e1851L (knownBin2_cons e1867L (knownBin2_cons e1887L (knownBin2_cons e1855L (knownBin2_cons e1883L (knownBin2_cons e1647L (knownBin2_cons e1651L (knownBin2_cons e1751L (knownBin2_cons e1803L (knownBin2_cons e1747L (knownBin2_cons e1807L (knownBin2_cons e1835L (knownBin2_cons e1727L (knownBin2_cons e1779L (knownBin2_cons e1845L knownBin2_nil)))))))))))))))))))) (submask_all (by decide +kernel)) rbR (fun i h1 h2 => treeBlockF_at b_rb h1 h2)
def r1D:List Bound2:=[e1875B,e1891B,e1879B,e1863B,e1859B,e1851B,e1887B,e1883B,e1751B,e1867B,e1759B,e1807B,e1855B,e1651B,e1803B,e1843B,e1747B,e1787B,e1835B,e1647B,e1667B,e1603B,e1795B,e1845B,e1779B,e1727B,e1395B,e1283B,e1715B,e1683B,e1231B,e1827B,e1463B,e1215B,e1791B,e1223B,e1559B,e1811B,e1535B,e1831B,e1123B,e1235B,e1661B,e1799B,e1479B,e1299B,e1543B,e1735B,e1823B,e1435B,e1375B,e1699B,e1691B,e1755B,e1707B,e1819B,e1639B,e1391B,e1695B,e1723B,e1839B,e1575B,e1515B,e1731B,e1527B,e1539B,e1571B,e1583B,e1595B,e1259B,e1739B]
def r1T:=dagTrace1NF fullMask rawStock 11 (unpackForestF p22 12 10)
def r1K:=(unpackLinksF p23 p24 18 5 10 12 6)
def r1C:=dagCheckNode1NF fullMask 0x11131133151f153f 0xfefefeaafeeefeaa 0x11131133151f153f 0x101015501110155 r1D 2691 r1T r1K
set_option maxHeartbeats 0 in
theorem r1R:dagCheckRoots1NF fullMask 0x11131133151f153f 0xfefefeaafeeefeaa 0x11131133151f153f 0x101015501110155 r1D (dagRefF 2691 r1T r1K 0) rawStock 11=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_0:treeBlockF 0 128 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_1:treeBlockF 128 256 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_2:treeBlockF 256 384 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_3:treeBlockF 384 512 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_4:treeBlockF 512 640 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_5:treeBlockF 640 768 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_6:treeBlockF 768 896 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_7:treeBlockF 896 1024 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_8:treeBlockF 1024 1152 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_9:treeBlockF 1152 1280 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_10:treeBlockF 1280 1408 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_11:treeBlockF 1408 1536 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_12:treeBlockF 1536 1664 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_13:treeBlockF 1664 1792 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_14:treeBlockF 1792 1920 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_15:treeBlockF 1920 2048 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_16:treeBlockF 2048 2176 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_17:treeBlockF 2176 2304 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_18:treeBlockF 2304 2432 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_19:treeBlockF 2432 2560 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_20:treeBlockF 2560 2688 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_21:treeBlockF 2688 2691 r1C=true:=by decide +kernel
theorem n_r1:∀ i,0 ≤ i → i < 2691 → r1C i=true:=(block_join (block_join (block_join (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_0 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_1 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_2 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_3 h1 h2))) (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_4 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_5 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_6 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_7 h1 h2)))) (block_join (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_8 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_9 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_10 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_11 h1 h2))) (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_12 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_13 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_14 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_15 h1 h2))))) (block_join (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_16 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_17 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_18 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_19 h1 h2))) (block_join (fun i h1 h2 => treeBlockF_at b_r1_20 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_21 h1 h2))))
theorem root_1not_low:∀ k L,k ≤ 12-1 → L ⊆ rawStock.toFinset → ¬Live1Not fullMask 0x11131133151f153f 0xfefefeaafeeefeaa false k L:=
  lowerDag1NF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (knownBin2_cons e1875L (knownBin2_cons e1891L (knownBin2_cons e1879L (knownBin2_cons e1863L (knownBin2_cons e1859L (knownBin2_cons e1851L (knownBin2_cons e1887L (knownBin2_cons e1883L (knownBin2_cons e1751L (knownBin2_cons e1867L (knownBin2_cons e1759L (knownBin2_cons e1807L (knownBin2_cons e1855L (knownBin2_cons e1651L (knownBin2_cons e1803L (knownBin2_cons e1843L (knownBin2_cons e1747L (knownBin2_cons e1787L (knownBin2_cons e1835L (knownBin2_cons e1647L (knownBin2_cons e1667L (knownBin2_cons e1603L (knownBin2_cons e1795L (knownBin2_cons e1845L (knownBin2_cons e1779L (knownBin2_cons e1727L (knownBin2_cons e1395L (knownBin2_cons e1283L (knownBin2_cons e1715L (knownBin2_cons e1683L (knownBin2_cons e1231L (knownBin2_cons e1827L (knownBin2_cons e1463L (knownBin2_cons e1215L (knownBin2_cons e1791L (knownBin2_cons e1223L (knownBin2_cons e1559L (knownBin2_cons e1811L (knownBin2_cons e1535L (knownBin2_cons e1831L (knownBin2_cons e1123L (knownBin2_cons e1235L (knownBin2_cons e1661L (knownBin2_cons e1799L (knownBin2_cons e1479L (knownBin2_cons e1299L (knownBin2_cons e1543L (knownBin2_cons e1735L (knownBin2_cons e1823L (knownBin2_cons e1435L (knownBin2_cons e1375L (knownBin2_cons e1699L (knownBin2_cons e1691L (knownBin2_cons e1755L (knownBin2_cons e1707L (knownBin2_cons e1819L (knownBin2_cons e1639L (knownBin2_cons e1391L (knownBin2_cons e1695L (knownBin2_cons e1723L (knownBin2_cons e1839L (knownBin2_cons e1575L (knownBin2_cons e1515L (knownBin2_cons e1731L (knownBin2_cons e1527L (knownBin2_cons e1539L (knownBin2_cons e1571L (knownBin2_cons e1583L (knownBin2_cons e1595L (knownBin2_cons e1259L (knownBin2_cons e1739L knownBin2_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (submask_all (by decide +kernel)) r1R n_r1

end PEqualNP.Outside.L_meta_98956

theorem PEqualNP.Outside.L_meta_98956 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (1230346034297640255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18374403540093173418 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)))) := by
  exact PEqualNP.Outside.L_meta_98956.wires_refute (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    PEqualNP.Outside.L_meta_98956.root_bin_low PEqualNP.Outside.L_meta_98956.root_1not_low
