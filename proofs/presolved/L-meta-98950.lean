import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98950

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

def p0:Nat:=0xe40e3084c41f41b41741300f
def p1:Nat:=0xf2068c289901f60da05c82600f
def p2:Nat:=0x2002b9001447d9a73ea571eb2b8f49547982e3c8551cd2b8e6814730aa356571a82b8cf93e65c263089b1838d8c1b5060ca82fc0517c6d0be2685c49bad4d815f2acabb5d550b62a6575532b8a7264534aea9a5554d2a8a5954528aea90571482a8a414c51caea8c991462b8a3154518a628c4f1454c8a285c5142a28a13145078a226450caea86555432a8a183150c10a764f13b0289ac604d5b026a58132298961684a92424a5411a6d08d268465ac232961174d889a6444caa2265311327886154429b0214981086c084260420b0210180ff6b07fa583fcac1fe550fe2907f1443ee2f1f3178f62987b13c3d6b01e85b0f38bc793403c9201e4500f16a078a503c4281d09a0e74d87346c399281ca990e34ba7135c3852a9b68e4c96b86414431a2c18d140bd2525e13e2ed2c976564b72425a1412c41e15e484ad252559392a89d9544dca84a252132275209304c8964924a93e24e2f1231789126448239235361184a08b250452592209b10e5308629842959210ad90855c7f6c03fa611fcb68fe5b07f2c23f9601fc368fc5147d6983db461ed1d0f68d87b26e3d8371ea2f0f4d48798a43cc501e4a68ee95876adc3b26e1d9310eb1b4758ca3ac551d5b48ead84756c03aa691d5308ea154744b23a1591cd368e69b07329c3994c1cc9f0e64f07302a3946c1c9a88e4d40724a23906d1c5328e2990712dc3896d1c4ae8e2558712aa389541c4a70e2534712983893e1c49e8e24f071034388161c40a8e205070466381441c09f0e04b87002837d6e1bcb70de5886f29a3794c1bc0a8db5b86dac436c661b5a40da9246d2923685d1ae310d71686b4d435a661acb70d65586a8c43545a1a9310d49686a2d4351661a80f0d0944682a2331291909f0c7154636b431b5818d2d0c6960632da3196518cae8c6564632b03195518caa0c6544612523013e17db00be9805f2da2f96c17cb08be5805f2ba2f95c17c0b0b69245b2922d2391689c8af178572522ac5e1549f0a95b854ac42a46e151a90a8d40544a42a250150ae8a8570542b22a155150a88a85405428a2a016148b08a24a45025225929128a6092530474b423a5211caf88e56c472ae23953118a788c52c4628e23143110360764f83a27c1c3450e12486f148376bc1ba410d0360609802f470172380b09f0564f8296b414b520a5a505256c292a61434f0a1a385053c28296141470a0a18504ec2826e1316c0983604ad142508c1245e09229048d782409c10251080a88401741f2920f23e0789483c0941d6b80e951071230384ac1c2520e127070138380941b8bc0da5206a2c0351481a8a00d141065a28329241827c0c12e0600a82ed70174b80ba5105d2802e170170a00b1460589f82c4f81626e0b0170580a82b178152bc0a9520549f82a4f81502e0a81505229028904138be09c5704dad826d4c134bc09a46049a902496c124a60915e04897022d4811078088300422f82115c106bc0835b041a9820d4810694083460412d82094c104960815f040af02056c102ae08153040a902052c1029408147040a302007c1002e0801503da281e92c0f4920794b03ca481e48c0e08806a51034a881a48c0c0bc0604602c2f0151780a8a40535e029218149040a286051410289181317c098ae04a520252501256c092a60494b0202f00ed48072b60395301c9e00e4c4072600345f01a2b80c1780608c030440162f80b15c056b602b53015a580a54805294029320142f00a1180507c0245f0122b8081780408c01c5f00e2b806d6c036a601b4b00d290069280347001a3200d1800517c028ae0115e008a30041780208c00b4f005a380293c0149600a47005218028ec0146e0094f004a580251c012860093b0049b8024bc01256009270049180213c0109600847004218020ec0106e0082f0041580209c010460081f0040d80205c010260001f
def p3:Nat:=0xdf40df40df40df40df40df40df40df40df40df40df40df40df40df40df40df01df00df00de43de40de40de40de40de40de40de40de40dd83dd41dc83dc80dc80dc80dc80dc80dc80dc80dc80dc80dbc3dbc0db81db80db80db02db00dac1dac0dac0dac0dac0dac0dac0dac0dac0dac0dac0dac0dac0dac0dac0da81da80da80da80da80da80da80da41d983d941d940d940d940d940d940d940d940d940d940d940d940d940d940d940d940d940d940d940d940d940d940d940d940d940d940d940d940d940d940d901d900d900d8c1d881d880d841d840d840d840d840d840d840d840d801d782d780d780d780d780d780d780d780d741d740d740d740d740d740d740d740d740d740d740d740d740d740d740d740d740d740d740d701d643d5c2d5c0d5c0d5c0d503d500d482d480d480d480d480d480d480d480d480d480d480d441d440d440d440d440d440d440d401d400d400d3c1d3c0d3c0d381d380d380d380d341d2c2d2c0d2c0d2c0d2c0d2c0d2c0d2c0d281d280d280d1c3cf89cf80ce84cd84cd80cc06cb43cb40ca05c9c1c9c0c846c801c686c506c4c1c385c302c2c1c2c0c2c0c281c280c280c1c3c181c141c140c140c101c043c040c001bfc1bfc0bfc0bfc0bf81bf41bf01bf00bec1bec0be42be40be40be01be00be00be00be00be00be00be00bd82bd80bd02bc43bb83bb80bb41bb40bb40bb40ba05ba00ba00b982b902b900b900b843b840b7c2b7c0b6c4b642b5c2b542b501b482b480b402b400b304b282b1c3b1c0b103b100b043b040b040afc2af81aec3ae81adc3ad03ad00ad00ad00ad00ad00ad00acc1ac81ac02abc1ab03aac1aa81aa41a9c2a981a980a980a980a980a980a941a940a940a940a940a940a940a940a940a940a940a940a940a940a940a940a940a940a901a8c1a8c0a842a840a840a840a840a840a840a840a840a783a684a584a580a502a404a3c1a3c0a3c0a342a301a243a183a141a101a0c1a042a0409fc29f039f009ec19ec09dc49d819d419d409d409d409d409d409d409cc29cc09c039bc19bc09b819ac39a4299c299c09942994098c2988198809880984197839702968296809602954395019482934593409340934090ca8e898e028c868b06888a874586838545834882057d927c847a0a774b721570c56e896e806c0a6c00698a668c668065456501640463c163035f8e5f805ec35e035bc95bc05bc05bc05ac459855845580156c55681558451cf51c0518151415101510051005100510050c150424fc24fc04e464d444d404d014d004d004d004cc14cc04cc04cc04cc04c814c414c404bc24b034b004b004ac14ac04ac04a814a024982490248c1488148414840470545084482440243434244424042403ece3c0b3b4339873902354f3387324531832fc72e462b0d284b27c2260724c524031d1c1a4b1a01190418821841154c130912c1114610050d4b0c4409ca084600600001
def p4:Nat:=0x108954844ae42051208029071448340c4160520f69d0715c8300c4140520d2b9061448200a4185520b0b905044828aa412552092a90495c81ca2410052072a903154818ae40a552052b8fe9317f1194084fa030990126c80636400d41ff2a0fd15d75ca2bac951d82a8ff0147f5b43f89a1fb26efd3607ad1c3de931f72c8fc9567d4aa3f0d75f72d8f91547780a3ec575f52b8fa1457c4a2398075ea034f28167800abba051f32a8f794c7ac9e3be051d82a8f713c7a40c3c8051f44c8f996c7c0a63da4f1e8030f18147ccaebe4555f12a8f796c7c0aa3d84f1e7030f10147bcaebd65b1ee2b8f69547b0a63cc061e1028f595d7a9323d2571e82a8f394c7989e386051e54c8ef86c7902e3c6151e2098f083c781323be575de2aaee95477018bb6085d82a8e181476091b8648dd82a8ed13c7640a3aa551d528aec454762303aed81d62c0eaa4c754a63a89b1cc2a0ea16874d243a4991c3028e9150744aeb9e555d02bae7155745b43a09a1cd2d0e7b587392c398541cd4d8e626472caa394531c9278e181471caeb8a059c62bae2016720aa384091c3028e3b607193038ad81c44c0e1960708303824c5bf242e02326fc9937a485a603cde9326ec98b6a485ba464da932705ac380961bf2b0df1546f4a4378511bb680dd2406d4a0377179b428ad88166ea2f366515b002cdc94c6e09e36f581b24a8db16c6bc1236b179b4680d9a406c8a0362d41b04a0d78506b8aeb56555ae4d0d69686b5363591b1ab4a0d51506a932352565a94bad435c69ca0b4e955a6472d2b5c690a2347161a28a0c093168494af848580466d013e5f0991de0fd9f4b2cf1595ec91988049792629f1296291f2b68cd5a4649f93e67490b3850578242bba406251f2908cd464649f23c5d8a03360f174282cd1215cc98ae44c599252cc1395c490b2e4ed9626eb812165528b0c4e55d266ae1314f894a7e4f994264c9a415b891b0a4e54b266a49314fca63244c96d466c793e6380ab229256c246b5a336409f31f17938262c745e634993188e58b4d8c436c4fd1a3144a179698c49286212ca7e9258726cbc92e6113630c5313e248c294c610aca7c525796a4a895f60cadb0455d412a6b93505cda42d69456d492b516d4d8aea745453c2927f05d3f022b02d81804c2bf96d5f8b62fa5857c2c0b495d4d0a2af61b5798bcbd1455e5a62b68e55a470b396d584b62824e548472a323850518acc5b5572caa09315c9a52f0d1977474bb236594aeaac5557526eba0374bc0fa5205d738bcb93524cca2a5c07d2802eb8c525c2282de5355d49cae24c590b6ac05b141252b5a5a5b92b29693949498a0a4258cb6aaa59541242b6d6e5b1372d69893849899155506b72a15b56a8dab4c654da2ead1155676d2b3361595b02c89a5634c2af969578b42a0585190da8486545c2eac4155614b2b015954491a101555f4daaf26c574a72b85315b27cad13c5049725a0b52504aac815562362aed45566a0aaa51544b6aa6545522a0aa06d4602ea580752402aa826d54d32aa4991512dca816d53caea745694e2aca6955530aa2965394a29aa494c5209f28e4f5462788901d5140d2880594302aa101450519a805113f27c9f12e4f40a2795b9314aa9d96e4e8b12625553929a9c14c3d40ea6e05536adc9ad624d23326317933690992494c4a4a60174f40aa788454be3125d1692d4d4962664acb7224588f52b49515648c13246059298c49445a45d3724e989264b47a256494b5248599070cc7805648c17246079224a290951478919b8078c20248e93147098a404a5152426d81e46d192348c91f27c8a9323fa2ea3d1551d6b48e35846d2d234961192da8c16545caea2c565152b08a15544caa2245450f2628892942890a1c8c91027c8513243db021c9810d2da8616c42cb0a14581092ba8415c41c0b20c925052927f123300092088e5032727e9233680f17e04902462801313f0919b2078be0247d93140a2f1f44c501252791213600f1f28c9008bc7c2323fc9f1e44c8feadc7ed623f2371f6d48fa6a07ca523e1281ee574f62b87a9593d0aa9e6544f22a0789453c00b1de584ee252769293b0949d2900eb298742403a8a61d2968e84a47395f398ad9ca55ce42a67194f388a59c251ce02866f86c364221bc4f8dd27c6e34536d249b5148d96bc6c24135c361988c0d64c065a30345201aa8e0d04806a23833d201a64f8d227c68b5a341a919ed28ce2b666953331a7996d1cca29e6494b320a398e50cc627662937300ae17c510c42d86186c301a6984d14c108c6045e2fe2917cd78bd09c562412b51c928504962724692f1fc918b41345806a2902f1101187e07c340361801709809978944bb2a24612f1f8919741745105e218230f80f86606c2f02e128132e22f1725247d2425c23e22c9f8f84ccb72525b0250f40f85c05cb56b85a1512b1251669188a27e439391ec998f44c4b2256589292c0938de4845005a578272b81287807c2d02e56c5e2b1290f24c46d2422782d0ec0f85805cab8b0554522a628150504782425245e29da294c924864763ba332949f1484b84e07e2483728c0a944d70a14b85025127d2813c1709d0a042a3b1d9199285289c28c4d93f2689f1324dc6f2642683f1201b8740749802e4b81525a2f0ea8cc952bc4a15224c9f9244f86d2642603f0e40e92205c9002a47c522392091b17c8c8ae45b5b229a99129788848c41a3e21da910c96c854a64215e20c97104d4881078400301fe2f8fd15c7d6bc3e35b1eda98f4d48796943c3461dd2d8ec94c754963a15f1ccaf0e456c712ae381531bca90dc52c6d294361471aca30c417c5e0ae298471a80f8700746902e34015169a68ced146649632a49141208c852c632921d1411889186e0782402430844181288be5445e2462e85d1742f0b81185b0bc2d45e166290b0d784f4922ba4315920872524552862a14114c9186c078230242945f1462b8a09484f4942715b134a989852c382421a81e12c2f094d48492b62415311c9e08c4c4452602245f10e2b8841784108c200440fe2f87d15c3d6b61e3530eda5874548392941c1320dc2f06c1183507c1a45f0ce2b8641783108c1845f0be2b85cd6c2d6a61634b0ad29054928294701423209d1804d17c258ae1215e08ca30441782108c1034f07da383c93c1d4960e24706d218348ec1946e0c14f05ca582c51c152860a13b04c9b8244bc112560812703c9181c13c0d0960604702c218140ec0906e0402f01c1580c09c050460201f00c0d80405c010260001f
def p5:Nat:=0x81a81832b32322b22300f
def p6:Nat:=0xc1aa1892b72342b22300f
def p7:Nat:=0x83d83c63b63343b43300f
def p8:Nat:=0x60f687923b719a0ec86600f
def p9:Nat:=0xf40c3081852f52b52752300f
def p10:Nat:=0xfa060c283112f695a49ca4600f
def p11:Nat:=0x392894c252068e9a3854f8e402928a4228c094618ec63314fc53710fc437105c00f
def p12:Nat:=0xd8d8d8d1c9c1c0c0b9b1a2a0a0846b6861440f01
def p13:Nat:=0x124d249b49288c8908da29841207c74e8e1aa335366a9cd4f900ab2405c94a90931821463c7668cca9f9137187e20dc20b800f
def p14:Nat:=0x9911d5044d095e24d074f1d2c7471d0c54b150c53b14cc01f
def p15:Nat:=0xe0e0e0e0e0d1d0c1c0c0b1b0921801
def p16:Nat:=0xd913150b4d295e94d234f7d2db475d0d14b350c93b14cc01f
def p17:Nat:=0x25458495e4564d965e45791363d78f523d24f41257864f190c54f150c52f14ac527148c01f
def p18:Nat:=0x30180c06030180c06030180c0602c5519948604e2522443001
def p19:Nat:=0x6a9b4516692b64d948b14da12f39257abce4d9baf33525e92ad052af224f3c86653caa1912f1a56249c291801f
def p20:Nat:=0x993c7f4f7f4355304f4f394b39493849313b313630192f5e2d522b5e295e2944281828142036202e1e5e19521852175215301452105e10440d5e0c5209520852064f06430543052b0523044f0443042f042b04270423041f0413001f
def p21:Nat:=0x3b0ec3b0ec3b0ec3b0ec3a1e83a0e83a0e83a0e0b80e0380e0380e0380e0371d8760d4750d4350d42e7b82959ca25881a86457250d22408e207401
def p22:Nat:=0xb53cb34faf43a842a930a74fa14b9d4985418929812198495c41953b853a91368c1938118b5e8552835e7d5e794474187014613a5136412e3d225c3a6c36682e3822665e61525c525b52553050524c5e4844455e40523d523852364f32432d43292b2523204f1c43182f142b10270c23081f0413001f
def p23:Nat:=0x40a1898643319910c86601f
def p24:Nat:=0x60a2899243719a10c86601f
def p25:Nat:=0x128552509e448438368d04d19f5a22fb465a69eb48dd64902a14354282a810d48232815f502a698905311aa5a464a08c904e1209a23b59432a88490908271d346388a070534dda31b456362ac6c550d89e1b01835298684f4ceb199b62336906614cc9a719043314ac6117cc02317a562f0ac5a090b01215a412b28254d28a9251514b29294524c8a11c93a4e268c43f5b8722f8e2471a282344e468908bb56158be2ad4855a50aa471428c2517c491809146108be2011838a4870490d48c1a4a4341485c500b2821610429a5853470a28c144f8280c84c5e096a61257c24a98493f0927c124cc240d848190902610d48200c83c5f076bc0ed4c1da903b4a0768c0e57c1ca98394b072940e51c1ca30381b070320e04c19a58324b064660c118181f0302e056a60a94c15198225304462080b80e2f81b53034a60692c0d1c81a3303462061280c230182e028be04d4c09a581232022a40452808990104a0206402d3c052780a4301476028dc04a18093b012560248c04218083b010560208c04098003f
def p26:Nat:=0x8982260898226089822608982260898226089822608906240890220288022008802200880220088022008802200868e1a086821a0858a14184861018402100840210083860e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820e083820c182860a082820818186041808602080060007f85f837d85f607d81f607d81ea6790de217805dc27701dc07685d627489d017385ca27205c807185c416f8dba26e81ba06e81ba06c91b206c05a8469099c4668590563098825da57225c056c25a09642578d5a2541548451094024f853c14f013c04f013444d013404c093004c012844a0120448011a34589141429508142010234080fe23d90f033728d063194b6826b89431a585a713984830c301e900b8001
def p27:Nat:=0x1408c688aa5093c9d26b4010e7010cf9449e2793ed127da34f3469d689364c268984c8209c461364c271a34d1309b46136d3e691bcc936992411c52660a1cb941882432c10d8009c0a328e294d212e542343921942bf2654e44a2492419146b20919a025c7846660671c4e2349a463597e280fc8f5f926459548a0531490a2427328315f042ec0655c08c0a388868cf851d9c25af0217b28aba0861e284295f842a70c53615a342456832ad04552049e40018794a8fe531e4a2bf13d7dac6f8d89eda43c9487a0a6c80c57010bb81974022f2d39e021bba56768beea119d12b398566e098da0f1b0273582c72048d40b1c41236a4970482d6525bca0ad8126e694da929b0a5b51216b294d44c99d20b4a396849ccf1899924b2a315a244ae0899ab731054658bec891d64983084663282c44e58490ac0125f464b44c95c19303565e480ba9017e2faf3525d694b891d64982d9465a8beb28c160a32bc5f5608c904e4f0919082317026aa524ec90aa0495348c8e52cf89c9d13339262a44a49c2590033510522c04d34a99c131332425a14c68108a813508a09854d3ca09b9214e0829ad2d31a3a59464a27c4c12c901d8f83349032911791da9a315f452a6884fd0c9f21133332645814c7819a081b400327e04c40089f3521d0627a064f22f9db5e3a6a672d48e1a51bb46362be6a54cd0a59994a3228e62518ac299284b23072380cc6c188a021300365e064b809878112d6965892cad19899222a08c520f8a01713b53264a64a8cc48910d032100444894c8d189102e218be40d4c7d298f24b1d472388cc6d18889221a09432118601707822178be2cd4c55a58a232132a42452844990804a0f0641cd3c3527862430b476148dc24a18413b072560c48c14218203b030560408c04098003f
def p28:Nat:=0xdf2451be28a37aed66f59acdcdc69b972a372a546d7894dad261b562a76ac52ecf8a8d9e029b3b4a3676546cc234d94251b244a36471a6c8d28d8c351b0e033619146c26b0d84829b06ac360c0a6c1630d82a51b028a75fa146bee29d73469ae58d35c6066b6dacd6c469ad82735b0066b3524d65359ac68d3588516ae8a1d5d13bab74a3552066a69acd41249a8209349094e9112cd21a53a428d348292e8eabcd1ac69a308d345d1a688abcd0f859a1baf341f1a682e34d03c69a040d34051a67ee34cfd5799f2ce33ded967b52ecf35799dace33b358675d2fceba4f9d725f3ad5c675928ceaa619d28d339c98671c2dce303b9c1af337d5e66eebccd603b9a86c3344d86671accada53954acb28818650834ca057994027327c91e4dc9cc992619312d325a9864b0aec81a558d42c31a658632017c6282d8be8d31791a62ee34c5c9298a28d31411b6279a8c4a45989269311516621634c4083b8806c30f692e1ed24c3d84b8774db0ed1b61c236c3703b86d8db0dad5619e34c324538618d30b6da614a36c2903b84c8d308d9c60ea29c189398298d304b1a608815c0f46d8158d2fcd58df9424bea8197bfaf2f6d5e5ed414bd82697ac4b6f535e5ea52cbd2b717a04d6f4098de812dbcf85979c8c2f360a5e6a32bcd46179a286f34505e6494bcc829798252f300a5e589cbcb019790ae2f21585e1c14bbfd7977aaf2ef35e5dd2bcbba3617722c2ee35e5dc4b4bb657976baf2ed28e5da1b0bb4261767af2ece5a5d9abcbb33617660d2ec55a5d7c94bac961756ac6eac4add5530baa0197506b2e975e5d2abcba51297488e2e8b58dd152ab9fa6d73b8d2e6b5e5cd5b0b99b4b730af2e5ed65cbab5b9745d72e6bae5b9c5cb530b9667172bce2e539c5ca338b93d717276e2e43185c8238b9036971d8c2e2b5c5c54b0b8a019713ac6e18165c200cb835637066aae0c555c0eb0b81829702032e0358dc05aab7eb496fc8a6df891dbf0a7b7d9296fb052df4d25bd6b8b7a9516f2692de314dbc4a7b788476f0692dcad85b69acb6cb5d6d88d2d9cda5b0630b5c1296b5052d645c5abcb0b551616a9032d50585a94b0b5216169d476d38945a5e34b4ab5968eaf2d1c4a5a380cb4556368a2aacf51859e634b3945966a4b2cd114d99c1cb32c69665032cc358d98634b3095565d696c871a58e5b0b1c355632af2c635ad8c41eb17a6162e4aac5ad2d8b49eb154536298d2c520a589da8b13a496258d2c4a955891a8b1224961d2d2c2758581abcb02b5960069abd296d7a529af4a4b5e52a6bca54579130aedb615da0d2baf1c573834ae305d5c1032b720a569a2ead296159448aad45655a80caae81954b032a6e0654ccaaa90671517692a20db543238a85c7150b8c29f29c53d938a6e3494cb6ba98cda52e9a6a54a434a68d294c4a529634a51c694a28d28e31a51c234a33c694638d28991b50f2bca1ac694342c2864d650bd28a15a5f42b25e854945096b89fda593f98d27db5e4f34249df2593be0b277b14cef2369dde713ba8da7711a4eb8249d6469394ac2728944e24249ba1513682826c4d84d65ad9aac573556be6aad5cd552f9aaa3f35526a6a6d84d042e99f95133e69267c524ce8b099ca5933949a672924ce2b099bb6d3372a266a534ccca699937132d6d2656d34cacae99594d32b2926500bcc989b99282f3250566480bcc849798d46b3196e262606cc48a998413d30705660a4acc1097981b5b3034c660694cc09b19811492f34c65e51e4bc52d978a4b2ee6ba5dc95cbb92997715f2e88d25c91e4b8e3c97157b2e2af25c5194b892e970d792e14da5c11a4b81aa96d3592d70b65a55e4b46bc9689292d08d25a00acb36bc9666892cbaf258f1e4b0ebc9604512bb8d25724e4adc3c95ad792b3d125664a4ab0349558692a9ac654f1a4a9940952e892a56b25444e4a852095015929c8d25244a4a1e3c942f81283f025029a4a043593fc6927f6e24f79f49ef3a93dd7d27b8fa4f296c9e42d93bb592774c64ecdd49d33e93a675274afa4e91f49d12e939561270f024da0ec9a2bc93413d2682724d00ec9893e93023925d05e4b80ac96b3892d02b259ac24b20bc9613792c02f2574be4ae93c95c1792b1292556e64a85a4950349295712518d24a2dcc9409c92793d24f27249da0493630925d7d24b8fa49498c92930925253249ac649295c9252a924a532494a24925bc924a79234792428d2484dc48f6b091e25122f4c245c56c8ab399152652292b644c1ac8942d91203b223ae2446dc48774490d82b21a05642d5e48581590903b210d124204e483ebc906e8920d0524115e48092e9006892008e23f75ac7e89c8fc9391ef6a23dcda47a9b48f347d1e46c23c89f47841d8f03511e00563a2564729b08e49791c52963799c46ea368dd36f1b76c236c5b46b6bc8d3b431a68d234ada4695298d2a511a48d23451a4668948c914b18caf22f95bc5f2b68be46d17c4de2ef5f45de3e8bb46f1764aa2ea5b45d4b48b7a7916f4d22de9645bc148b5a711694e22d09845a0aa8b3a691630362c2534581aa8b015515c0362b6d8456cb08ac83b1586c62ad174554a68aa03d15348e2a40a45442f8a802b14f2c229cd34539318a725314c6c229206c51c2d8a34531458da28adbc5141f8a257d1438da28606c502bc89fc591398fa2720ac4e01789c02b1374c626e94c4d93189b163135096266d0c4cab78995651328da2649bc4c81789902b131ade2631b44c4b789881b1308ca26095c4c1298982471302ae26054c4c0a389734912d8ba254d3c4a5af894a5f12947e25209c49e34893b571272ba24cd244962e89235f12407e24456447ca488f46511e2ca23ad5c4701c88d1571184e222e9e445ca488b059114ce222898444d368899491104da21f1644362e884c651014c61fc95c3e83587b5790f5d021df5ac3a930871a510e18d21a958c34e3c85e02b0bb0561705a42dcae85a96d0b405616217c2c1a4857c590ae0561580ac2a82f854c5d0a84721500e429d1c8538390a44da1481b428e2e85145d0a18ba13ed84271b284db5f09b6961211e4239c084482b0888fa11098c1dab8839c690736920e61241cabe837d710668fa0cc06c1923183146d058ade0af9f415e3e82b81b0564a20ac5841522e8299510512ca08e4f40e23e81b9290306da0585b40ac9481412d02725a0471bc08cb781196d0226be0424a40749680e92901a2520300a403cb680781b00e6be01893c02db880592900b0520100a3fe6b87fc56eff48c1fe75bbfca307f882aff005dfda8ebfb4177f6250feb8c9fd7183fa9307f3578fe1055fc098bf70257ed468fd96b1fb291bf52347ea370fd44e1f9edf3f3d3e7e757cfce2f9f9c503f36be7e582afca8d9f9495bf28b77e514efc5ac5f8a953f042d7df05afbd075f780fbef01d7dbd78fb66b9f635abebeb77d702afac8d9f58dbbeb01f7d603afab6a1f560abea80d7d485afa46b9f45163e88257d0460f9e035f395b3e6abc7cd470f998b9f30d83e5a347cb04af94b01f275b3e4abc7c9058f8faf9f1f1d3e3e327c7964f88ad5f0b1a3e15b87c213cf84075f020abe01b07c001af7f6e1efc96bdf92c7bf05af7c8a5ef6df3dea367bd36ef7a279ef40ebde7387bcb50f784f9eef1b3ddd377bb82af768d9eecd53dd80d7bab60f73af1ee5163dc2347b756af6e8b9ecf5cbd9e357b3c68f676a9ece953d9caa7b345cf638b1ebd5f3d7a3e7adc6af5b699eb016bd59387aae70f50ad9ea00abd3eba7a556ef4a8d9e94d53d292a7a515ef4a2a9e9417bd26b57a4c5cf488b9e8c593d12b47a2068f41af9e829b3d04b27a045cf3f8b9e7d173cf22c79e358f3c0b1e751f3ce6b779cd66f398dde731b3ce5aa799c60f2f8e1e5d1c3cb6b879501af27095e49183c8cb2783848f01ad5e028d3c001d77f03aefb8d5df71a3bec1d77bc68ef4cf9de95f3bd23e778b7cef0adddd49c3ba23677426eee805ddd00abb9d3077304eedbad5db6973b60b676c158ed4af1da71a3b4d1e767342ecc271d909b3b1d3676282eec4055d7ad83aeeb575cc68eb1af9d631f3ac530758168eae8d9d5c953ab8ae75696cea8259d435b3a793774f25ae978f9d2c4e3a4a3e74846ce908b9d1b9c3a3530742a60e7fce1cfd5839e89673d128e7a055cd91b39aa36735354e688b9cc558b989aa730c78e61095cc15bb9823673005ee5f8bdcbf17397e2b72aa5ee554b9caa17393a34726a38e4d271c769b38ea2e71cc5ce37d01c651a38a094714028e25259c4a4a389416712828e244a5c4894388c0c70ca68e184b9c2c9a3856b070aa52e0a4c5c1097b820af703b4ce0749dc0e53b806b0700574e00ae1c011a37db406fb578df6701beb9c37d6bc6fa978df4ae9be958b7d2b06fa46adf48d1be89cb7d1196f8168def8b5bd35837a3406f4670de8af1bcf5d379eb86f3d60de78d1bce9eb79d396f3a6ade64d1bc55c37851c6f0838de0ae9bc15c3781296f0250ddfae9bbf58377e356efc68ddf4a5bbe163771b26edb54ddb2bdbb655b769366ec25cdd82bdbaba03757386ea828dd4051ba64a3745b46e8b58dd06d1ba0d6373eb96e7d62dcf4a9b94d73712366e2468dc36c1b8097b700af6de688dbc051b779cb6ef386ddd7adbbaf1b764ab6ec166dd56adb9d01b736236e5b06dc970db8d11b70de36e0946dbd78db6ad5b6ba036d6c46dab70db54e1b69a236d2386da278db4271b680636b63c6d6c68dacb11b579cb6aebd6d5b64dab4c9b545836a1326d4260da7ac5b4f15b69da76d3b44da74adb4e95369caf6d3956da6695b4b16b695346d294cd9cce5b395eb672bc6ce472d9c6c9b3899366eb86cdc6cd9a6b9b34d6b669ac6cba50d958d1b24973644ae6c7d7cd8faf1b1da2363a386c6678d8c8e5b1916b62e366c4e88d888b5b0f5ab61e2f6c345ad86251b0b9eb616b66c2c6cd854d9b0a4a360caf6c095ed7fd01aff9c35fec06bfb80d7f4c1aeb1735d5ae6ba562d748c1ae76035ce3c6b9828d72ae1ae40b35c8146b6828d5f071abda03579b06ae818d5b8b1ab558b569af6ad156d598b1aa6963548146a8680d50b01aa098353d346a7818d4eae5a9d58b539aa6a7154d4d6b9a9917352e316a5c52d4b48da9651b52a2e6a525cd49051a91173520ae6a3b4cd4748da8e53b518a46a3018d458a5a8a51b514276a2846d448b9a8857350da66a194ed42291a844e35049c69fa3cd3f279a7c5b34ecae69d038d378b5a6d5ab4da2f69a358d334d1a664a34ca39697a50d2e6b9a5ad734b5ac695d6cd2b8d9a569b34ac94695470d2a701a531734a52e694250d274a1a4918348ab6690d62d208f1a4006347a3468eb80d1b8d1a35623465a568bc80d15491a291a345124689e80d13af1a216034413c684d7ad098b9a0e9a34162e682680d044a1a06d333f8a467ea70cfc4e19f80f33ed3867aa4acf47019e80a33cc14679370cf20519e093b3bdb8677a70cef2599de4a33bc16677828ced49d9d8dc33b094676028ce6ac59cc95b386b066fc5acdf4d59be96b3753066dc5ccd38c59a714b341ac667d78ccf05199d1a33380c666c68ccb8c1996d633233966457acc8af199059331e30663b5ccc76b598ed633162e662570cc4ac198894330eb9661b72cc36e19819c32f62e65dd6acbb8d5975a032eac065d260cb9b019731e32e5a865c258cb5b019675b32cab6658578cb09019611c32bf40657c80caf8e195d1632b92c656680cabae595758b2ae35655c68cab6a99569532acaa65545cca9ad595317b2a62e654038ca78b994d17b2992e652c5cca44f19475ab28e35651a54ca28b994457327e3864db56c974d992e9a325d2e64ba5ac974b192c0a32552f64aa5cc94251922d83241aa645c6cc8b2d99159c3226b1644578c8807190f5ab21dbd64383cc870718ff5eb1febc63eb4ec7c8d98f89431e62d63cc58c776e18ecd831d5a5639d7ac73af18e6d931cdb063945ac7169d8e2d2b1c4aa63846cc6eae58dd1a31b92a636b5cc6d2b98d95ab1b1ae63615cc682d18cb5cb188ae630168c5f2d98be5a317b3862ae88c548b589717312a2e623368c466b188ada3115ac622680c44af188898310f40621c78c434c18844a30fc9461f828c3b8b98711a30dc9461b67ac36ad986d1b30d93661a45cc344b98671730cd2e619828c2c4718584e30ac14614156c2225584098b07db160f268c1e4b183c0a306b39609e70c137018152030223060325ac047017f6d42fed2d5fda52bfb4957ec98afd9305fad7cbf58f97ea98afd4345f915ebed2c17d29a2f90145f1138bdcf017b8dc2f5ca75eab70bd44f17a8062f3c0c5e2470bc38f97849c2efa385de370bbb0317500a2e99305d1270ba14f1742062e7c0c5cd26cb9a4b9734962e68145cba60b964d972c062e4a2e5c9164b908d9720d92e40b25c6d6cb8c69971894ae2da65c5a56b8a4a5712d72e252b5c4a46b880d9710162e11315c0a6cb814d17020a2e02355bf16cb7e2d16fc062df22e5bcb5cb790ad6f1172de1b05bbb4cb774ad6ee94adcc2f5b9856b712d16df172d9ca65b2c68b642716c05b2d6d315acc6ab584b16b04a2d5d315aba60b558d56a6d92d4d345a9a58b532516a60a2d49305a8268b504b16a00a2d3d315a7268b4e4b169c4a2d38145a2358b338f16671a2ccd24598b64b2db01654d8ac99a7591560b21ac1640d8ac81ad59034ab1f9016399f2c663558cc5cb184a162e982c592858a960b104d961e9e2c3d34586a68b0c6d56184f2c301e585a68b0b251616122c2c14585038b094d16120a2c2014583a78b074d160e4a2c1c1457ec80afa2c95f2942be4b2577d6caecae15d55b2ba92f57525aae66e15c6062b823456fc70ade8c95bd182b724056d67cad94c15af9c2b5d3856b360ad22c95a1202b3f3e566c7cacd4c9599182b2abc563c60ac68e958b1d2b1632562c54ac48e9589192b1230560a68abcaf95791f2af1b255e264abc2c95760e2aea3555cc5eab98b956d5d2ad62e55a566ab48dd568dbaad1a755a254ab38b15655f2aca3e55934aab24a15629f2ac2b7558566ab08dd56119aac1b755835eab069d560952ac12255796caaf2d155e562aba2e55717caae2b955c562ab80c556d66aad8dd55adbaab5a7556b4caaaae15531c2aa630554a5aaa905954b192a95ae551c64aa36d9545182a89ae546a68a8d05150c9a2a1894541b56a836a54f89c29edb453d838a7a7014f4a029e33e53bb80a775014e99f29b9a6536c80a6c8e14b31aa948b652845ca4c6b148b1aa90d2c521928a3fae547cda28f9ac51ee70a3d4c14771f28edaa51c45ca384b94704a28d63e51aa60a338b14669a28cd2c519828a2f4e145cda28b9ae517358a2dce145b5f28b53051647ca2c4c14549728a894515028a288d94509b28a12e514128a2805144f20289a3850fd78a1f8f143e4a287ab650f46ca1d4d143a0a28713450e258a1b8b94369b286d3450da5ca1b4b14360a2859b450b358a138f94231aa8422f507c5ca0f4b941e96283c945078289faad53f49727e11c4fba3c9eb2e13a694a745a44e6c689cc6b139891a730974e34689c66e138c9c270c944dea329bc46537657a6e4af4db95e9b52bd35d1a26a2344c795e98cce1318d8262c9e4c59389898b13111725f4144bd2609792912f11925de2e4b946096a4ad2d295a5a0144b19389612d92c117257a2c4af26895e4b12b89425662e4aca5c9402512784b24f09449b82892b8c122f5aa45dae48b370915ad522a972451b8488d6e9116dd21d1a2439b84872708fe8b91fc9723e234479c688eb8f11d5e023a73e474d7c8e98f91cfe0239b3e47357c8e68f91ccd92395304722608d3add1a55ba332be4655788ca0b11935f231ab746346e8c68d918b17230e37461a548c2b011835e23042c46057c8bdadd17b1ba2f63645eb548bc8b91751ba2dd31459a528b24a5162d7a2c52b4560588aaaf11481e228abc44cd788986e512e1a22523444a37288e8d111c122234b8445b6888acf91155f222a3e444d6c8898d9112db2225374442508882c110c98a21930442a528854a110a5ba2093644116c880d011016022013043c5788706e10df5f21bdb2437b608678dd0ccd82191b043026085e4c10bc5421612f42ab648528d909f17211634422a48844af9088d9210ab841e56e83a8b90729420d62e41a37082f8d905ed520bd2a416c5c8288c10469b208c3640f57881a8d10341220512f40856a80e4bd01c97202dc0404a68807ac500b1a2015b8401d7c8038f90064f2007c0400b60800af90011f1feb443fcc5a7f8cf4ff15b1fe2363f64687e86b4fcc9c1f95b43f2b587e4ce0fc51f1f89323f12607e1498fbb1a1f66c43eb57c7d66c8faad71f51ae3e647c7ca6b4f8f1a1f1d243e38487c6af8f895c1f0e313de45c7bb4a0f72171ed81c3d91707b10b0f61189ec2293d7e707af2c0f5d5f1eb6363d696e7ac8b8f575c9eadb83d4d787a86b0f491f1e91b23d21647a3adcf47599e8e363d1b547a34bcf46551e8ab53d145c7a18b8f3f599e7db73cfb5a79d8e0f39181e5cae3c9d6a7912b8f22171e2e343c5b70789478f124f1e22b73c3b607864a4f0c541decb63bc96c7764e0eeada1dd5ac3ba838774ce0ee71f1dcd303b8c5c7714b8edf161dbdac3b785876cce0ed7589dad2a3b595476a8f0ed4121d9e363b3a567672a8eca961d95243b28287648d8ec7171d8e2b3b1a5c75d4aceb49c9d65ac3ab2627528f8ea0d61d2f383a5b6074a2c8e8f9c1d1d383a35607464c8e8ad79d124039d46c7396bce72d39ce4aa39c85c7382b0e6e5b1cdcac39716872c8f0e591a1cb0a4395148726278e488f9c89303911487216e0e3c9b1c793438f25871b6e0e345b1c65b038c36a718270e2f5b9c5eb338bb6e7176bce2e991c5d2a38b96e7172bce2e529c5ca438b470716260e2a5b1c54ac388a707106d8e20da1c41ac38803870faf8e1e981c381c386c7c70d4c0e189b1c2e3538545c70a4d8e14971c292c384b6c709474e12499c222f38435e7086ace10979c212b38424e70847ce108d9c20ab38413670824ce0f5b9c1dab383b4c7074b8e0e931c1cab383936707244e06d39c001537fa606fd250dfa0a9bf12937e2506fb034df4959be92937ca4c6f9054df0999be13137ba4c6f66b4dec989bc2bd37856a6ef26cdd95e9badaf37595e6eb2acdd6179bab3d37526c6e9cf4dd29b1ba2b537435e6e869cdbe4b9b789536eb706dc4a4db6d79b6d2b36da526db2bcdb6559b692e36d02a6d92ccdb0971b5e3636aa5e6d525cdaa0b9b541536a12a6d34bcda6939b4c153693726d06d8da0999b413136816e6cf294d9e129b2abd3655786ca054d8cd19b163436292a6c48d8d891a9b123436225e6c449cd884b9b101736202a6c38d0d83181af1b435dd6c6bb8d8d76db1ae03535b86a6b5ac4d695e1ace36359c6a6b38d0d66dc9acd39359a706b2908d61a21ac09435802a6b0050d5fe31abf46357d8c6af918d5be31ab7c2356e8c6adb18d5b1c9ab629356b446ad518d5a9b1ab33e35657c6ac8f8d568e1aac0d35578c6aaf08d55a31aaac635528c6aa508d549b1aa92e35512a6aa244d539f9aa73e354e766a9ce8d535f9aa6be354c7e6a98f8d52df9aa5bb354b5e6a969cd52d09aa49f3549366a7ad4d4d9f1a9abe35347c6a58bcd464a1a8c1435167e6a2afcd455b9a893e350b7c6a1470d425f1a833f35057e6a04f8d3f5b9a7e3734fb6e69f6bcd3ed39a6c2d34cb686994e4d31e01a601534be7069705cd2d9f1a5b3a34b57c6968f8d2c9f9a592f34b02e696054d2b5b1a56b234ac6c6956d8d2a9b9a552734a82e694ce0d28941a4fc034982a692ce0d249f1a45b93482686900d4d1d5c1a3634346b7268c470d180e9a2f3f345b7e68b6f8d168f1a2d1c34583e68b074d14989a2930345252689ac4d12959a252a344a526894a0d10949a1f3e343e74687afcd0f5f1a1e3e343b666876c4d0e9f9a1d2f343a4a687468d0e5b1a1cb43432726836d0d069c9a073e340e74681af8d031f1a053f340a5e68125cd019c1a012834016067e4fccfc9799f89733f12a67dce0cfa9899f53033e36267a4c4cf29899dc1533b2686742bcce81799c0af33805e6700b4cde5799bc2f33785a66e074cdba019b6c0336b8066d4c0cd9a019b2c033638066ad10cd48e99a8153342626684a4cce9599912b331d786628d0cc49599852833025065eaf0cbcd81972bc32e36665c6c8cb8d819713332dc6665b2cccb59e996ab632d46c65a6d8cb49519692832cc6c6596d8cb24e19633d32c56e6586d8cb0d7195f3d32bc6c657490cae5b195cae32b05a655ac0ca91a995015328d80651500ca09c193c2f326c7064d6d0c9a9c19301d325e7c64b8f8c96df192d3f32592e64b05cc960a99293732512e64a05cc940a9925a8324a706494c0c90d41921383242606464c4c8a9c990931320d7c6418f8c829f9904153202526404a0c7e9618fc0d31f25263b6b8c6d1a18c9b0318a6c62f6e0c5c9e18b80d31637262b2b4c561698a62931467e628af8c50df98a09d31403a627ce4c4f9c189e3e313b646276c4c4ed8189abf31357c6264d8c4c069896ba312b666256c4c4ad5988ebc311b6c6228b0c439e9886b631056c61f8dcc3e139870ab30cc626196b0c32919864a730c946618ad4c3117185c2f30b16e6160dcc2ad318522e30a370613718c269e184c0d30945c6122c4c229c98413130795a60f0b4c1b14982dbe30557860a4d8c149a18292c30512a60a054c139f98273e304d7c6094fcc124a98241530426e607afcc0f5f181e3f303c7c60769cc0e99181d31303a60606cfcc0d9f181abf30357c6064d8c0c9a18180d302e76605aecc0b5d1815b7302b4e6054ecc0a99981531302a566052dcc0a599814af30295a6052acc0a549812333024646042c8c081b980c2430145c6018b8c02d99805b23009646010dcc00d79801ab30005e5ff8b8bfe9817f81d2ff0385fd698bfa9197f1a62fe2565fc49cbf81797eeb62fd96c5f88f8bf0d917e0b22fbd6e5f7accbef1b17ddaa2fba565f72a8bee1797db3d2fb56c5f64d8bea9897d4b12fa3485f4094be4db17c92b2f92525f20bcbe31797c62b2f8b5e5f16b8be29197c4a32f884e5f08b8be09717c0152f7c6e5ef4d0bde0a97bc142f756a5ee8b8bdc5717b80d2f69485ed034bd85997ae342f5c5c5eb2ccbd55b17a62e2f4b565e88b0bd0d617a02c2f396e5e72ccbcd5997992b2f315e5e62acbcb171794b32f256c5e44d8bc8921790142f1a585e3490bc60a178ab62f136c5e048cbbf16177ab82ee85e5da4e4bb49c17602d2ebb5c5d70bcbae16975ab12eb5605d58a4ba9a01752bd2ea5785d4514ba84b1750152e9d6a5d18b0b92dc1722bd2e45785c86c0b9098171e3c2e3a485c56bcb8ad397142f2e22585c4050b879e970d362e156a5c28c4b85171709ae2e067a5c04d8b809716feb52dfc5e5bf6bcb7ed396f1ad2de05e5bc0b4b775816eb412dd4785ba4c8b749816e1292dbc705b4ad4b691716d0272da04a5b3ae4b675c16cab62d936c5b18b8b62d796c2b92d85705b04e4b5e4f16bc9c2d783a5ae278b5c4e16b81d2d6a625ad4a4b585b16acb62d586e5aa8b8b531716a2b62d3a565a68b0b4c9a16992c2d31285a6054b48959691292d12565a18b8b42971684152cfb6659f6c4b3e99167ab62cf36c59e470b3c4e16781c2cec6659cad8b391b1671362cdc5e59b4b8b36931669272cd24c59a054b2e169656bd2caa5c5938d4b1a9c962db42c5a7258a074b13a31626c62c4a6a589054b0f1f161d312c381a5866b4b0c169615ae2c283a584d04b09a01611c02beb7057c8d0af89215f0252bdd7c57b6c0aef5c15dd3e2bb4625754f8aea9715d2b72ba46e5748ccae91795d1b72ba35e57469cae69c15c9402b883a5706a4ae00a95be382b604a5698f8ad259159eb62b3b58566adcacd171599b72b334a5654a4ac917158db02b167e562ad8ac51f1589292b12505622c8ac41b95862e2b0a605612b8ac11795822e2af93c55f270ab89f156e372ad27c55a09cab31b9565b72ac93c55907cab08e15609c2ab94c5564c4aaa989550942a9a625524e4aa2989541392a7a6254eaf8a9d1f15393f2a712c54e05ca9c0a9536372a6a6e54d258a9a0a95323e2a612854c054a971b952d372a592c54b05ca960a9529292a524254a464a92989522372a426e548258a904a1520172a402a54748ca8e90951d1b2a2a3c545470a8a4f15149c2a283c545070a869a150d262a12625418dca829b9504972a092a541058a820a1501b12a026254046ca7e9194fd2129fa3653d2d0a7a5314f02529b56a5364bca6c9714d92729b02a5358b4a6a9394d51f29a82e531adca629b94c52729882a5308bca609794c12b29823e53005ca5a9794a929295250529cf4a529b14a13029345c5260bca4b5b1489392912705208d0a409c947c1d28f12c51e054a3b1b14713128e01a51b4e4a341694623128c4525176b0a2e98945d3028b358516074a299c144ebe289c7c5138c4a269f944d3e289a5e513484a264b144c1528946c5124aca2406944531286c6c50d094a191794322e28645650c09ca1812942eb8285a5050ab00a135c9425b9284b705076c0a0d5e1415ac281e7a5038d8a06d41406b8280a705000949ff5b93fe3727f84e4ff0949fc9813f63e27eb504fd4c89f45113e2c027bd6c4f70b49ed5f13dabc27b05a4f3af89e71d13ce32279b644f34c89e65913c73d278d704f1ac89e31b13c23027835c4efb089dd1d13ba3227667e4ecae89d95913b23f27646e4ec8d89d6dc13aa2c27525a4ea4b09d41693a6b5274b704e8cf89d15f13a23e2743644e86c09d09993a1322741644e7adc9cf59939e37273c6c4e76ac9ced5139d2f273a564e74a89ce55139c2f27367a4e6ad89ccdb1396b5272c5c4e56989ca0e9391be2723584e36989c60e938ab527145e4e28b89c4dd1389aa27056c4e04d89bf9f137ebf26fc7e4df8bc9bf17137dba26fb644df4f89be9d137ab726f5664de8dc9bcdb9379af26f35a4de69c9bc9993792b26f2544de0bc9ba9f13753c26e8284dcadc9b91713713226e16e4dc2bc9b857136f3f26de764dbafc9b75b936eb626da7c4db4d89b64a136ab726d5664da8dc9b517936a2e26d36e4da6bc9b4d393613826bc704d74c09ad1c1356b826a4604d44dc9a897935017269b604d18b89a2591341ae267c664cf8c899f17133dae26786e4ce8d899a4e1328b626356a4c58dc98a53130ca626104a4bfad497e9712fc1525ea624b8af09709a12e12c25c02a4b705496c9992d93125ac584b54b096a1612cdb6259a384b30709648e12c81c25825c4af8ac95ce012b5c0256a804abad4956d712ac1d2553804a96e8952dc129a352534684a66e094b9f1296bf252d7c4a58f894adf92941f25283a4a4adc948db92901f25203a4a36e0946d812882f25005e49f8b893b5b92763624ea5449d0bc938d3126dc024c3604976a892e571254b6248e7a4916d89215b9242b524835e4904789204f1238ae24705e48d09c916dc1222342443724886e090e8f121d1c24393c48707490c8f12189e24303e4856f89095b9211b724223c48427890698920d30241a524810dc8f75a91eb3d23a57e474af88e91911d0b6239e7a4734908e35a91c62e238b70470cfc8e19f11c2bf23857c4706c88e0d811c0b623806e46fadc8df1711bab623657046c4a48d55a9199392332704656d08cad611941d232670464af88c898919130231c7c4634c48c6981189342311284620548c19f9182bf23046c4608b88c0dd1181b023027c4604d88c09711809423002a45faf88bed9917dad22fa6245f46c8bb161175ac22e85a45c4e48b89c116abc22d04a459ce08b29891653022c5624584ac8b095115e3c22b84a4548d88a895915129229a584532508a60a91492c2292484522508a40a9146be228d6c4518d88a29f11453622882a450adc8a1171141b222826e4504bc8a097113eb7227c6e44f8bc89f17113e2b227a5c44f05489c9491391922645a44c8b08989691312c22605844bad48951b112a3422524a44a4908941211273e224d7e449af88931f1125b3224a644488f88911e11212522424844809088f9e911db6223b5c44747088cdf1119ae22323844627088c0e1116b6222b7c4456d888a8e11149c22256a4448bc8879f110f3b221d7e4438fc8871d910e33221c5e4434f88859f910abe22156c4428d88849f1109362202564404a487e9390fd2321f94e43f28c87c9490ec9721d92643a8b08715c10e2b121c2564384a48705790e0ab21ba424362bc86c5590c8a7218a724314e08605690b9ae21725e42e2bc85b1790b5af216b5c42d4bc85a5790aeb1215d6042a8a4852d610a342214680428b088516010a23c214160427d1084fa1109f40213e72427ce084f5e909ebc213a8a4274f484e4a909c16213828426ad484c9e90993521302c42605084ba1109740212d84425b0084b5c10963c212a624254c0849a1109340212670424af48495e1091b12122684240308469890852120fc5a41f8b08391b106e3620dc6841ad048359c9069b220d36041a4c883116905db920bb6241769482e55905a3620ac624158b882adc1055ae20a388413af48275a904e3d209c624138bc820dc103e36207c6840ece481d5e903abc20736640e6c881cd810393720726640e4c881c981038b720716640d8f081a9290352420667a40ccf08195e90323920645e40c8b4816d7902dab205b4e40b69481657902cab20525c40a4b08144a10273d204d72409ad881359902637204c6c4096a88129b1024ab20456a4088c4811171021ae203b6c4074d880e9a101c9420367a406ae480d5b901ab320326c4064b880b9e9016b7202b6c40547080a5b1014ae20212e4036b88055c900ab82013704022bc8024b9001ad1ffc5e3ff6bc7fed68ffcaf1ff5603fdd047fba00ff6c01fec783fd4c87fa980fe9291fcc723f98e07f29c8fe5231fb9623f66b07ec568fd22e1f9d6a3f38bc7e7170fcda71f994e3f2d007e5200fc6b91f8d623f16ac7e2578fc4ab1f856c3f06d87df170fbdaf1f7a3c3ee6b07dc0e0faeb91f5d703eb4e47d6958fad291f595e3eb2ac7d5170fa9b81f52703e96987d2988fa5231f49623e92c07d2518fa1a61f41623e82c07d0518f95b91f1b723e36e07c51b0f89241f0c6c3e18d07c0d88f7f3d1efd6e3df6d87be8e0f75b91eeb623dd4e47ba948f72381ee4623dc8b87b8dc0f71b01ee35c3dc4e47b8918f71211ec35a3d76b47a8d70f4f381e9b583d1d047a3a00f463c1e89643d09047a11c8f41261e7d7a3cf8e479f178f3d2e1e73723cd4987995a8f323b1e64623cc8bc7989e8f31351e624e3cc498797a00f2d281e56843caaf4795210f2a401e54603c9d00793170f25b01e4a5c3c9050790520f1daf1e393c3c727078d200f191c1e31383c607078a988f11291e1c723c38e0786dc0f0d391e1a463c34847868c8f09b11e12623c246c780d88f01311e02363bf6b077d1c8ef22e1ddc6c3ba8bc775170ee9a71dd24e3b98d87715c0ee2351dc2523b84a076f600edab61db36c3b66d076ba00ed6401dab703b4aec7695c8ed2b11da46a3b48d0768dd8ed1b91da3623b44ac768550ecf411d9c6c3b34d87659e8eca371d946c3b24d87631c8ec6381d8c5c3b16b8761a10ec3401d857a3b0908761208ec2401d84623b08c0761170ec1ae1d7d803af49075e0a0ebb3d1d75843aeb0075d5c0ebab21d746c3ae4d875b5d8eb6b51d6c5e3ad8b875add0eb5b81d6b543ad4f475a9c0eb5351d6a5e3ad4b875a4b0eb2c01d64803ac480756db8eadb61d593c3ab2707544e0ea81c1d4a623a84e4750948e9d311d3a463a670074ca00e962d1d2c583a3700746a00e8b421d16823a2d007455e8e8abc1d13643a26c07435e8e86b51d0c7a3a18bc742d70e85a61d056a3a08bc740d78e81ae1d034e3a069873f5e8e7eb91cfd6a39f8f473f178e7d2e1cf56a39e8bc73c978e792e1cf24e39dad473ad70e74ba1ce97039b8b0736560e61c01cbe82397b1072f1b0e5ca41cb3803958d872b1a0e54a41ca684394d007295e8e52bc1ca3603939107271e0e4ca41c936c3924707239e8e46b71c8b6c390710720de0e411c1c803838fad871ee20e3dbc1c7b6c38f47071e0e0e32bd1c656a38c8d4718dd8e31b11c635e38c69c7189d8e31391c625238c46c7175a8e2e3b1c5c7238b8e0717188e2e2e1c5b5c38b4ec7169c8e2d231c5a4238b464712938e25261c412a3874bc70e938e1d261c33723854c4708988e09351c12683820587040a0e05331c0a623812cc700958e01291c015e3802ac6fc908df4b51be56237c6e06f89c8de9b41bd35837a2746f3e00de4b81bc784378d186f09a8de0951bbe7c377ce86ee978ddbc01bb2723764e06eba30dd5b91b9b6a3734846e29c8db8b81b6e8c36db186da9a8db52d1b667c36c4dc6d89a8dada81b5a7236b4e06d5a30daac61b546036a6e46d49e0da80c1b4b5a3686d06d0d60d9db81b33663666b46cc598d95af1b2b563654ac6ca578d94ab1b246c3638dc6c4d78d891f1b123636205c6c4098d85381aee7435dce06bad80d71b31ae16e35c2cc6b6918d6a351acc683594906b0d98d60b71ac1663576b86ae0e0d59311ab2523552ac6a6970d4ab81a92703516d86a2da0d433a1a86703504e86a09c0d3eb01a7c7c34f4c869e5b8d36401a647034790068e9c0d15341a116e3422cc682df0d05bc1a083833fad867d170cf73b19ed7433d69c67a9d8cf53319ea6233d4a467a598cf22e19e16633bacc676d78ceda719da6633b4ac676578cecab19cb5e3394a46725b8ce4b319c46c3382cc66f598cde3319bb5e33769c66e998cdd2b19ba463372bc66e558cdab619b4703364f866c9e0cd93619b2683358b866ad98cd5b119a96c3352d066a570cd4ac19a83c334cec6691b8cceb3199b5e33369c666d30ccd33199a563334a4666598cccab1999523328b8664570cc8ac19901a332030663598cc5af198b4e331698662938cc4b31989563312a46620b8cc1ad197b6832e4d465c9a0cb92719724c32e05865c0a0cb64019637232b270654df0ca9bc19536832a4706544e0ca81c194b663296b4652998ca531194a363286bc650d58ca12b19425232846c64f1b0c9d31193a423266bc64c8d8c989f192b6a324ae4644da0c89ac190b6a31ecec63d5d8c7ab118f37631e6ac63c998c733a18e67031c6c06371a8c6d3418da4c31b050635e10c6b4618d47231a8d4634930c673e18ce743198ec6331b8c663518cc623198bc632978c652718ca4c3186e4630980c5eb118bb4e3174a862e940c592618ae703156e462ad68c55a518aa60314d18629200c523a18a4703138d4627170c4db8189a683134b8626960c4c141893623116f4622de0c45b5188b683114786228e0c449e1889383110786220e0c412318824231046c61cdb0c39b4185e7c30b4d86169a0c2d2618537230a6b4610d38c1f461833703064d860c9a0c192c18302830590460b200c12391824703018f86031e0c02be1802623004c05fd5d0bf92717e57c2fc4c45f8980be9be17d3782fa6d05ed5f0bda3e17b2662f62c85eba00bd64117ac802f44f85e89e0bd014179e8c2f38e45e71c0bce34179c622f38b85e6d70bca3d1792482f18dc5e31b0bc52417868c2f08e05e1160bc1ac1782602eff185df610bbeba177d702ef4f85de9e0bbd341778282eecfc5dd9f0bbb3b17757e2ee8fc5dd1b8bba2f17745c2ee6e85dcd90bb9b017727e2ee4dc5dc9b0bb9351772682ee4bc5dc970bb92d1772582ee2585dc0b0bb814176d802edae05db1c0bb5201765702ec8d85d89f0bb13c17626c2ec4d05d80a0bacb417437c2e86f05d04e0ba01c1739382e62785cc4e0b9633172c622e4cec5c95d0b91a71722762e44cc5c8988b9129171d662e36bc5c6d38b8d33171a562e34a45c4948b86b3170b5e2e169c5c2998b852b170a522e10785c0e00b814016fb742df6e05be9d0b7d3816f9742dd7005b9a30b71ba16e3702dbd185b7630b6dba16db702da6985b3170b65b616cb682d96b85b20e0b633f16c67c2d84805aa5a0b4dc016947c2d28f05a51a0b48a4168e8c2d16e05a0520b3f46167d8c2cf6e059cdf0b39bc1672382ce07059b5e8b351c16656e2cc6f85975b0b2dbe165b782cb6d8596da0b2d1c1658382cacec5955f0b2aba1653762ca6cc594d68b29a916534e2ca4ec594998b29311652522ca46c5935b8b26b3164c6e2c96dc592d98b25af164b562c969c592998b252b164a362c8af85911f0b21a51642522c846c58f5b8b1e37163c662c76dc58ed98b1daf163b4e2c768c58e998b1d23163a362c6cfc58d9f0b1a361634662c68c458d170b19b616335c2c64cc58c988b19231632422c646458b5b8b16b3162c6e2c56dc58ad98b15af162b562c569c58a998b152b162a522c546c58a5b8b149f1622582c4050586988b092b1612522be4dc57c9b0af52f15e92e2bb2545744b8ae6b515ca5e2b94b8572938ae22d15c24e2b847c5704b8ae09315bb722b76e05695c0ad13915a2702b1af85609c8ac1381581702af4c455e980ab3381561602abcf85579d0aad3f155a5e2ab25c5564a8aaab715526e2aa49c5539c0aa531154a602a86c454a948a92b615226c2a18b8542578a7d3914fa7029e4e45375f0a6d2d14d2722996b052f188a5e2914b2722964e052ad60a553114aa602946b05279c0a4cb0149674292af85251f0a493f14925e292484524900a489714912a291ce0522988a453014814828d8b85195c8a32b8145c5c28b6b85155c8a2ab81453702886c050f5e0a19ac14256a2848b8508d70a1123142244282cf45035a8a062e140b5c2814bc5020b89feb813fa7027dac04fa9909f53013e47c27c6a04f89909e92313c24627605c4e91c09d138139c702738c04e51c09be2e137b5c26f2dc4dd5b09ba36136c5826d4b04d75989adab13595e26b2ac4d55b09a9b61350382698b84d0d609a01c133a622674c04cd170996b3132b5e2656b44cad3899533132a562654a44ca578994ab13256c2644d84c51c098938130c702618c04c29809823812fc6025c8b84b8d70970b712dd6c25b8d84b5170969ae12d2562598b84b15c09593612b2582546c44a55b0949b61291382516b04a290894129127c5c24f6b849e91893d21126c5c24d6b849a57892d38123b682468f848b200915c01220282434b048692090a3812045c2406c04809708f89c11e93c23d2704788e08f09c11d25223a4844729188e52111ca362384a44709088e11911ba4623746c46e8c88d52311aa4223546c4689888d130119c702334e04631808babe11756c22e8d845c9b88b936116d7022d4804591b08b1361142622284c044e9c0895b411157c222ad84451b08893711126c2224b444496088636110a6c220ae043b1a086eb510db7421b6e04369d086d3810d67c21aafc434d90869b010cd7e219af84331f0865b210c45c2186b842cdc0855b0109d6c2136f8426db08492110845c2106b842091883a2e10735c20e48c41c8c8832b510635c20b700414dc081e34103b70206cfc40d9f081abf10357c2068f840cdf88189f102d6e2056dc409e088134610258c204918408dd0811b81023642044e84089c080caf10095e2006983fda087f9b20fe56a1fc6b83f8d307edb80fc58c1f86e83eed307da2e0fb35c1f5b043e8dc07d1380f9d7e1f36c03e69807cac40f90581f1cfc3e35f87c6be0f8b641f0cfc3e15907c2360f836c1efadc3df1707bdb70f7b5e1ef6b83dd9f87bab20f746c1ee4d83db5b87b62e0f6a6e1ed4bc3da9707b0240f5b5c1e86bc3cd9e8799b60f2a5c1e34b83c657078c2e0f145e1e17043c2a0077c340eed621db8d03b6dc876a340ed0481d9f003b29c0763c60ec7841d8d183b16307611e0ec13c1d7cfc3af5f8759310eb2601d5f183aba30756c60ea67c1d4ce83a95f8752be0ea47c1d46c43a89f8751250e9d6e1d38dc3a719874abe0e947c1d26f83a4988749300e925a1d24ac3a4550748a80e746c1cdd0439ba00736400e696c1cc8bc398970731260e56881c98b43919e8722b60e446c1c67003899c0712c60e24601c46e8388dc070eb70e1c6e1c38bc3869307052a0e034e1bcb003775b86ee370ddc5e1bb4b83729b06e5320dc96c1b7af036f5b06da2f0db26c1b64c836c5b06d6b60daa6c1b4ad83689b06cab90d95701b24ac3635a86c62f0d8a5e1b14b83629386c5260d85701af8e035b1686b2b60d646c1a96b03511f06a1330d3d701a5adc34b1b8696330d2c5e1a54dc34a938695260d25601a44a03475f868e380d1c601a28b8344d806892e0cd3681988d833095865e380cbb5c1958c03295b8652370ca45e1948b8328d90651370ca25e1944b83275c064e280c9a401928d83249b062f3d0c557c18aaf03149606282c0c4f8c189d183136306263a0c3e761878fc30f1d861e330c367e186ad830d1b06122d0c24581844b430896060eb50c1b701828d83051a0609250c1248181cfc3039f06073b0c0d7e181af83031f86063e0c0b661816c8302d80605370c0a641808f83011e0601250c024817fcf42ff5b85fdb60bfb5c17e6f82fcd705f81c0bed6c17d6f82fadb05f2b50be45e17acf82f55f85ea3f0bd47617a8bc2f49f05e6b70bcd661798dc2f2db85e5b30bcb5e1796ac2f2d385e5330bca5617946c2f19f85e33b0bc57c178aec2f15b05e2b30bc47e1788dc2f11b05e13e0bc26c1778b82eed705dd230ba3581740702e71f05cd330b99641732c02e55c05c2b70b846e1708cc2e11785c1370b824e1704982de9405bcb00b757e16e8e02dd1805b62e0b6b6016d4b82d4db05a9b40b50381696f82d2dd05a5330b49641692c02d15b85a2b30b446c1684bc2d09585a0aa0b3c701676b82cd9e859a360b326c1658c02c95b8592370b245e1648b82c8d90591370b225e1644b82c75c058db60b1a401632a02c51b0589360b045a1608b02c05605802c0afd6a15f6e02bd1b057a340af14815e0902bb9f0576bf0aed7c15d8f82bad98575b20aeb6015d4c82ba5b05723e0ae47815c2902b812056f3d0adb6c15b6b82b4df0569ae0ad038159ad82b2df0565b60ac56e1588dc2b0db8561b30ac35e15869c2b09985611b0abd6e157acc2af1b855e330abc5e1578b82af15855db70abb5e1576b82ae99855d2b0aba461574642acdc8559390aab5a1534e42a4db0549b40a9358151cec2a35f0545bb0a8a661514c42a259053e3e0a7a6614f4c429e59053cb00a737214d8dc29a9b0535260a636214c69c2971a852d260a536214a6bc294d28528b00a4e7e149afc2931c0522370a445e1488b82909b8521360a425e1484b82909685212c0a412c14805828f1b851cb60a394c1468d428c530516370a296c144cfc2899d85123f0a24761448dc289198510b60a214c14349c28654850ca70a193a14325c28649850ab70a15661424dc2849985092f0a12561422dc284598508af0a11561422642844b8508930a0d6e141acc2831b8505b70a0b661416bc282d58505a70a0a661414ac2828d8504260a08481410782809c84fc1d09ea4c13d0542789c84ed3909d25213a2bc2741784e52309c94e13928c2721384e12909bb5e1374a426e5784d93909a94a131af42635a84c52e09892a1310542615b84c2b509825e1304b82604b84c01709802a12f4e425e9c04bd3109757a12ead425c5704b80d096a7212d4e025a9884b4b109594e12b09c2549084a62f094a4212929c2509d84a139093a661274c424e598498ad09305a1248a42475e048e3d091c6a1238d02469c848a3309135c1226b4244d60489330912621222cc242d604849d09083a120ce02415f04823e09037c1202c023f9f847f3e08fe7611fce823f5f847ebe08fc7e11f8f823e9f847d3e08fa7611f4bc23e93847c9708f92a11f24c23e0b847c1508f56e11e8dc23d1784793708f26c11e4cc23c4b84789308f02e11e05423b9c84773808ed7c11dae823b1f0475be08ea6611d4c823a9884753008ea5a11d4ac23a9484733e08e67411cafc2395f04723e08e36611c6c42389b04713408e17c11c0342375f046eba08dc7c11b6f823699846d3108da5a11b4ac23694846cad08d9521186bc2305784602f08bb6e11748422c908458a708a35c1140742279c044db0089572112ae0224dc0448af08905e110af0220d98441b108826c10f69421d5a843a2f08745c10e6bc21cd70438a708704e10dad421b178432b508645e10c6bc218d38431a308613e10c26c2155c042a350852701096d82120e84233f08467c108ac02111f0421be0843501084c8210980420b708406e1076e420cd6841637082c6c1056dc20adb04152308294e10528c20a13841237081b4e10327c2015a83ff3e07fd7c0ff8e01fedf03f9b907ec580fd4b01fa5683f42d07dc7c0fb2dc1f65983ec3707d56e0faacc1f51b83ea3607d3560fa2bc1f45583e82f07ce7a0f9ad81f2db03e49d07c83a0f86b01f04e83e01d07bc5c0f68b41ecd383d9a607b2620f58d01eb1703d53e07a96e0f52cc1ea1b83d2b707a56c0f4acc1e91b83d23607a36e0f469c1e89983d12b07a2520f42bc1e85583d02f079d6c0f38cc1e69f03cd3607945c0f26bc1e4d583c8b607915c0f207c1e35b83c637078c5e0f18b81e29983c22f0784560f06bc1e0d383c1a60782560f048c1e05583c0a3077d6c0ef4d81de4a83bc940775660ee8bc1dd1703b9af0772660ee4ac1dc4f83b5a5076b480eaae41d4d703a5ae07483a0e84e41cf5e839eba073d720e7ae01cf1a839e34073a560e74a41ccda0396b9072d6a0e58e41ca9703952607282a0e4adc1c95a83923707245e0e48ac1c89783912e0722560e449c1c89303912307202e0e40541c698038aba0715700e28d41c4d38385b9070a680e14981c15a83823a0704700df8b81bedc837db806fa5c0de6cc1bcd88378b606ed6c0dd6d81ba8e03749c06e83a0dc6941b88d836e2f06dc5c0db6bc1b6d7036d2106d84e0da8bc1b4d183692f06d24e0da4681b2988361ad06c05a0d6ae01ad1a83593906ab580d50741a8df03501d069b6c0d30741a59f034abe06947c0d26f81a4d40349330692620d22c81a35c0345b9068b4e0d04981a00a833d3e067a4c0cf05419d5b833a370674660ce8bc19cd983393706726c0ce49c19c9303381706702a0cdaf819adf8335b1066a500cccf81995f8332380664600cbafc19717832e2e065b640cb6c4196d8032d3e065a6a0cb4bc19697032c9606582a0ca6e41935f8325bf064a3c0c94701924f03249c06483e0c9074190d6831daf063a360c70bc18d1b831a3606336e0c66d818c918319210632360c646418c138315af062a360c507c188d7830da3061a4e0c3468184d783091b06115e0c227c1844d830893060c720c14e4180d68301ac06005a0bf8b417e9882fd3005f46c0be09417b1b82f52905ea500bc8f81791e02f02505dd6a0bb8c41771702ed3905d56c0ba6d8174da02e81d05ce7c0b9af81731f02e62e05cb7c0b96e81729982e53105c9640b8adc1715982e23705c46c0b86d8170d982e1ab05c25e0b84ac1705502e02f05bb7c0b76f016e0e82da3905b4700b68b816d1582d9ae05ae7a0b5ad816b1b02d53605aa4c0b50541695f82d23e05a4620b48c01691702d1ae059a7c0b34981669202cc1505967e0b2ae81655902ca3f05946e0b28d8164dd02c93f05927c0b24dc1649b02c92705902a0b1adc1635982c637058c5e0b18b8162d982c5b2058b560b16a81629b82c536058a660b14bc1629702c52b05892c0b105c1620a82c2b805847c0b08d8160db02c1220582400afad815f5982be36057a7c0af4d815e0a82b9b9056c580ad2b015a1682ae3e05567a0aa6d81544e02a81d0549380a907415115829e2d053b4e0a74c414d5b829ab605346e0a68d814cdb8299a70532660a64a414c178296b3052c5e0a56cc14ad582952f052a340a52981491f82903f051d6a0a36e01459f828b3e05157e0a2af81451f0289b20513600a20dc143170285b6050b5c0a10741415b8281ae05024009f8fc13edc827c3f04f45a09e8b013c5602782d04ed6e09dad413add0275b904eb7009c8d81391a0270a404e04a09bcf81375f826ebe04dc7c09b6cc136d9026db104db6009b2d81351f026a3c04d14809a0941339e8265b604cb5c0994701320e8261be04c35c0984701300e825f3f04bd6c0978e812f19025dbe04bb6c09747012e0e825a2d04b34e0964cc12c988256b704ad6c0958dc12adb8255b304ab5e09569c12a9982552904aa360950bc1295b8252b304a46e0948d81291982522f04a45c0948ac128db8251af04a35c0944cc1289582512304a24209446412813824eb7049d660938dc12719824e2f049c560936cc126d5824da3049a6e0934bc12693824939048b4a09169012252823db104727208e4e011b5c82363c046b5c08d274118d7022db0045a7208a6b8114d60226bd044d76089ae81135c8226b8044d620898d41131a0225b1044a5e0894ac112948224af0449560886f0110da02209d04357a086ae410d5a821a3d0434720868c410d178219bc04325e0864b810c9382192604312e08625410b5b8216b5042c6e0858c410b1782162b042a5e0854b810a95821527042a4c08548c10a4b8214930422600836c4106d3820d2a041574082ae01051a8209a7040b720814f01029a02052604092a0810501015d8202b50404740808e0100d781fe2e03fb7207f6e00fed581fd3c03fa6807f4b80fe4a81fc9403f82807e4e40fc9881f6bd03ed6a07d8f40fb1c81f63103ec5e07d6e40fa9e01f4ae03e94c07c4e40f89881eebb03dd7407bae00f71a81edbb03db7207b6c40f6d581eda703da7607b4e40f69a81ed2b03da5207b49c0f68f81ed1b03d47207a6e40f4d181e8bc03d16807a2980f45201e89c03d018079aec0f35a81e63b03cc740798e40f31c01e63103cc5c0798ac0f2d881e5af03cb5c0794ec0f29c81e53503ca5e0794ac0f29181e52103ca3e0786e40f0d581e0bc03c15c0780300ef5f81debb03bd6a0778fc0ef1781ddba03bb700774e80ee9c01dca603b57e076aec0ed5b81dab503b47e0768ec0ed1b81da3103b45e0768ac0ecdd81d9b903b35607668c0ec5e01d8b403b15c0762980eadc81d53903a2660744c40e85981cdad03995a071ae00e29c81c1b60383680706b00e04e81bf3b037d7c06fae80dedd81bd37037a6606f4c40de5b81bcb303746a06e2740dadb01b2be03647c06c6a00d89b81b13303626206c2dc0d85981aeb8035b7206a8dc0d49b01a93403524c06a2540d40a01a6be034b620696bc0d2d681a5a703446a0684980d04a819e33033c5e0676cc0ce9b019d27033a4c06725c0cd5f0199b103335e0666940cc9401973f032e7c065afc0cb1c019630032b7e0656dc0cad781933b03246e0648bc0c9170191bb0323660646c40c89b81913603226a0644d00c89781912e03225a0644b00c84b81909603212a0642500c80b019014031d700636e40c69c818d1f03146e0626c40c4d18188b60311680622980c40601873b030d7c061ae80c2dd8185b3030b620616bc0c2d68185a9030b4e0614ec0c299818531030a5e0614b40c294818527030a3e06146c0c11a8181a303014c05faf80bed8817daf02fb5205f4c40be97817d2902fa4a05f47c0be8d817b3f02f67c05ecec0bd5f817a3b02f46c05e8cc0bd18817a3002f45c05e6fc0bcdd8179b702f36605e6bc0bcd701793f02f27605e4dc0bc9981793102f25e05e48c0bc9081791f02f23605dcec0bb1b81762f02eb7605d6cc0bad881752602e96c05d2d00ba5701740c02e67e05ccf80b95f81723f02e46e05c8bc0b8d80171a202e14c05bcfc0b79f016f3b02dd7e05b8fc0b71d816e3702dc6605b8bc0b6dd816db302db6205b68c0b65b016cb402d95c05b2b00b653016c0c02d2720598b40b3160165ad02cb580592b40b09c81613802bc5a0574cc0ae99015d3102ba600572cc0ad1b0158a502ac7c0558e80aa9981553102a56e054ad80a95981523702a25e0544ac0a8948150af02a1560538f00a652814a2e029272051ad80a2db0145b402893a0508f80a0df0141ba0282660504c409f5b813eb3027c6e04f8d809edb813db6027b6604f4bc09e95813caf02795604e6f009c4e813638026c5c04d6e009ad701333d02656c04c8d80989b01312e02625804c4980984a813014025d7e04b8f809718012e2e025b5c04a4b80949601292602524804a2540940a0126b8024c7c0498d8092db0122b602446c0484d80904a811eb3023c5e0478b808ed9811db2023b560474d808e97811d2e02392e046ae008d1f011a3602336c04648008b5b011636022a6c04525408a4a01123802245c0446b80889c81112f021d6c0438d8086d4810cb602195c0432b008653010c0c02157e0428f80851d810a3002145c0426ec084d701093f0212760424c40849781092302124204246c082d58105a9020b460412f0082570104ac02094c0412900824e01040c02056c0408f80811d01023602036c0404ac0809481012502024203fad807f1b00fcb601f56c03e8f807d1b00f9ba01f36c03e4ac07c9480f92101f23a03dad807b1b00f4b601e67e03caf80795b00f23601e35003bcfc0775f00eeb601dc6c03b6a40765b00ecae01d95803b2980765200e6b501cb70038cfc0719f00e2bf01c57c0388f8070d900e1b001c16e0378b806edb00ddae01b938036ad406d1780d9ba01b370035cf806b5f80d63f01ac5e0356c006ad100d33f01a57c034ad80695980d23601a3540346a00689500d128019c720336e40651680ca2c019058031ad4062dc80c53801846c0308d00601200bf3f017e7c02fcec05f5f80bebe017c7e02f8f805f1d80bdb7017b6602f6c405e9b00bd33017a6402f4c005e5b00ba3e01747802e09005b1c80b62f016a7002ccf40595b80b1b601635c02bafc0571f80ae31015c5e02b4c0054df00a9ae015038029cfc0535c00a63f014c6e0294a00515b80a2b601437c0286dc050db00a11e01413c0278b404ed3809d31013a4e02747c04d5b80993601325c0258dc04adb8095b3012b4e0254dc04a99809529012a4e02547c04a8d80913e0122780244b804896009124011d6e0236dc046d9808daf011b5c0234dc04699808d2f011a4202347c0468d808ab701127c0224d80429b00852e01067e020afc0415d8082b701027c0204d804097007eb700fd6601f8dc03f19807e2f00fc5601f6cc03ed5807da300fa6e01f4d803e97807d2e00fa4e01f49803d1b8079b700f36601e69c03c9b80793300f25201e49c03c8f80791b00ed6e01d6dc03ad98075af00eb5c01d4dc03a9980752f00ea4201d47c03a8d8072b700e56601c8dc0391980722f00e45601c6cc038d58071a300e15c01c2980375b806eb300dc6e01b6dc036d9806daf00db5601b69c0369b806d3300da5e01b4ac03693806d1f00da3601b2cc03655806c9b00d92601b0980360f006c1200d36e01a6c40349b80693100d16e01a0dc032d28065a400c94a0190940311b80623300c45e0188b40309b80613300c2620182dc0305980603700bb5c0176b002e4e805c1d00b56e016ad802d59805a3700b46c0166dc02cdb0059b300b25e0164ac02c948058af00b1560160bc02b1b8055b600ab6801527402a0e80522f00a3620146bc028d3804eb5009c5e0134b802693004c9500982a0128dc024db8049a900934e0118dc0229b00452600892a0110540215b80423000836e0106bc01f5b803eb3007c6e00f8bc01f17003db3007b5600f4dc01e9b003d2f007a5c00f25c01e4b003c9500792800f05c01e0a803a3300745e00e8b401cd98039b100735e00e69c01cd180393300726200e4bc01c9380392300723e00e46c01b178035a300695c00d29801a068032b600656600c8dc018db8031b300635600c6a4018d380313700626600c4ac0189480312700623e00c46c0171b802da300596c00b2d001653002ca400593800b03401606002ab700556600a8d801519802a2e00545600a6dc014d98029af00535c00a6ac0149b80293300525e00a4ac0149180292100523e00a46c0135b8026b3004c6e0098bc012d98025ab004a4c0092d80125700240d00456e0088dc011178021a200414c007adc00f59801e37003c660078bc00f15801db3003b5600768c00e5b001cae00394c00703400d1b801a3300345e0068b400cdb8019b30033620066bc00cd48019a70033460064dc00c9980193100325e0064b400c9380192300323e00646c00c5b8018b300315e00629c00c5180189f00313600625c00c498016b7002d6c005acc00b1b8015b7002b660056bc00ad58015a9002b4e0054dc00a9980152f002a560054a400a9380151f002a360052dc00a598014af00295600529c00a4f80149b00292e00524c0095b8012b300246e0048d80091980122f00245c0048ac008db8011b300235e0046b8008d58011370022660044bc008958011270022460044840088f80111b00216e0042cc008578010ab00214e00428c0084f80109b00212e00424c0075b800e37001c5e0036880065b800caf00194e002adc00559800a370014660028bc005158009b70013660026bc004d58009a70013460024d80049980092e00125600249800491800922001236002468004570008a60011340020b80031780062b000b5e0016ac002d38005a3000a5e0014ac00293800523000a3e00146c002578004ab00094e00128c0024f80049b00092e00124c0021780042700083e00105c0020780003f
def p29:Nat:=0xff9c0ff9c0ff9c0ff9c0ff9c0ff9c0ff9c0ff9c0ff9c0ff9c0ff9c0ff9c0ff9c0ff9c0ff9c0ff9c0ff9c0ff9c0ff9c0ff9c0ff9c0ff9c0ff942ff901ff8c1ff881ff841ff840ff840ff840ff840ff840ff801ff7c1ff7c0ff781ff702ff6c1ff681ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff680ff641ff601ff600ff600ff600ff600ff600ff600ff600ff600ff600ff600ff600ff600ff5c1ff581ff580ff580ff541ff540ff540ff501ff4c1ff4c0ff4c0ff481ff441ff401ff3c1ff3c0ff3c0ff3c0ff3c0ff3c0ff3c0ff3c0ff3c0ff3c0ff3c0ff3c0ff3c0ff3c0ff3c0ff3c0ff3c0ff3c0ff3c0ff3c0ff381ff341ff340ff340ff340ff340ff301ff300ff300ff300ff300ff300ff300ff300ff300ff300ff300ff300ff300ff300ff300ff2c1ff2c0ff2c0ff2c0ff2c0ff2c0ff2c0ff2c0ff2c0ff2c0ff2c0ff2c0ff281ff280ff202ff1c1ff1c0ff1c0ff142ff140ff101ff082ff002ff000ff000ff000ff000ff000ff000ff000ff000ff000ff000ff000ff000ff000ff000fefc1fef81fef41fef40fef40fef01fee82fee02fedc1fed42fed01fecc1fec42fec40fec40fec40fec40fec40fec40fec01febc1febc0feb81feb41feb40feb40feb40feb40feb40feb01fea43fea01fe9c1fe9c0fe981fe941fe8c2fe8c0fe8c0fe8c0fe8c0fe8c0fe8c0fe8c0fe8c0fe881fe841fe801fe800fe7c1fe742fe701fe682fe680fe641fe640fe640fe601fe543fe483fe480fe441fe3c2fe3c0fe303fe282fe202fe200fe200fe1c1fe1c0fe1c0fe1c0fe181fe141fe140fe101fe100fe100fe100fe100fe100fe100fe100fe100fe100fe100fe100fe100fe100fe100fe100fe100fe100fe100fe082fdfc3fdf42fde83fde80fde41fde40fde40fde40fde40fde40fde40fddc2fdd42fdd40fdd01fdc43fdc40fdc01fdc00fdc00fdbc1fdbc0fdbc0fdbc0fdb81fdb41fdb01fdb00fda82fda41fda40fda40fda01fd982fd980fd941fd940fd940fd940fd940fd940fd940fd901fd8c1fd881fd802fd800fd7c1fd781fd780fd780fd780fd780fd780fd780fd780fd780fd780fd780fd780fd741fd701fd6c1fd6c0fd6c0fd6c0fd6c0fd6c0fd6c0fd6c0fd6c0fd6c0fd6c0fd6c0fd6c0fd6c0fd681fd641fd640fd640fd640fd640fd640fd640fd640fd640fd640fd640fd640fd640fd640fd640fd640fd640fd640fd640fd640fd640fd601fd5c1fd581fd502fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd500fd4c1fd481fd441fd401fd3c1fd342fd2c2fd281fd241fd240fd240fd240fd240fd240fd1c2fd181fd180fd180fd180fd102fd0c1fd0c0fd081fd080fd041fd001fcfc1fcf81fcf41fcf01fcec1fcec0fcec0fcec0fcec0fcec0fcec0fcec0fce42fce01fcdc1fcdc0fcd81fcd80fcd80fcd02fccc1fcc81fcc80fcc80fcc80fcc80fcc41fcc40fcc01fcbc1fcbc0fcac4fca81fca80fca80fca41fca01fc9c1fc981fc8c3fc881fc841fc840fc7c2fc742fc701fc6c1fc6c0fc6c0fc6c0fc603fc600fc5c1fc581fc580fc580fc580fc580fc541fc540fc4c2fc481fc480fc480fc384fc284fc1c3fc1c0fc1c0fc1c0fc1c0fc181fc141fc101fc100fc100fc0c1fc0c0fc0c0fc0c0fc0c0fc081fc041fc040fbfc2fbf81fbf41fbe83fbc88fbc02fbbc1fbb81fbb41fbb01fbb00fbb00fba43fba01fba00fba00fb9c1fb9c0fb981fb941fb883fb802fb782fb780fb780fb741fb701fb700fb6c1fb681fb680fb641fb601fb600fb600fb600fb600fb600fb600fb600fb600fb600fb600fb5c1fb5c0fb5c0fb581fb541fb540fb540fb4c2fb442fb440fb440fb401fb400fb382fb302fb300fb300fb300fb2c1fb2c0fb281fb280fb280fb280fb280fb280fb280fb280fb280fb280fb280fb280fb280fb280fb241fb1c2fb1c0fb1c0fb1c0fb1c0fb1c0fb1c0fb1c0fb1c0fb1c0fb181fb180fb180fb180fb141fb140fb140fb140fb140fb140fb140fb140fb140fb140fb140fb101fb100fb100fb100fb100fb100fb100fb100fb100fb100fb100fb100fb100fb100fb0c1fb0c0fb0c0fb0c0fb0c0fb0c0fb0c0fb0c0fb0c0fb0c0fb0c0fb081fb080fb080fb002faf82faf80faf80faec3faec0faec0faec0fae81fae80fae80fae80fae80fae80fae80fae80fae80fae80fae80fae80fae41fae40fae01fad82facc3facc0fac81fac80fac80fac80fac41fac01fac00fabc1fabc0fabc0fabc0fab81fab02faa82faa80faa80fa9c3fa942fa901fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa900fa8c1fa8c0fa881fa880fa880fa880fa841fa840fa840fa840fa840fa840fa840fa840fa840fa840fa840fa840fa840fa840fa840fa801fa800fa800fa800fa800fa800fa800fa800fa800fa800fa800fa800fa800fa800fa800fa800fa800fa800fa7c1fa7c0fa7c0fa7c0fa7c0fa7c0fa7c0fa7c0fa7c0fa742fa701fa6c1fa6c0fa6c0fa6c0fa6c0fa6c0fa6c0fa6c0fa6c0fa681fa602fa582fa580fa580fa541fa501fa4c1fa481fa402fa382fa341fa301fa282fa241fa201fa200fa1c1fa1c0fa181fa180fa102fa0c1fa042fa001fa000fa000fa000fa000fa000fa000fa000fa000fa000f9fc1f9fc0f9f81f9f41f9f40f9e83f9e41f9e40f9e01f9dc1f9d81f9d80f9d80f9d80f9c84f9c80f9c80f9c80f9c41f9c40f9c01f9bc1f9b81f9b80f9b80f9b80f9b41f9b40f9b40f9b40f9b01f9b00f9b00f9ac1f9a81f9a41f9a40f9a01f9a00f9982f9941f9940f9901f9843f97c2f9685f9680f9602f95c1f9581f94c3f9442f9440f9440f9401f9400f93c1f9303f9282f9184f9180f9180f9180f90c3f9081f9041f9001f8fc1f8f42f8f40f8f40f8f01f8f00f8f00f8f00f8ec1f8e81f8e41f8e40f8e40f8e01f8e00f8e00f8e00f8e00f8d82f8d02f8d00f8d00f8d00f8d00f8cc1f8c81f8c80f8c80f8c80f8c80f8c80f8c41f8c40f8c40f8c01f8c00f8c00f8c00f8c00f8c00f8c00f8bc1f8b81f8b41f8b40f8b40f8b40f8b01f8ac1f8a81f8a80f8a80f8a41f8a40f8a01f8a00f89c1f89c0f89c0f8981f8941f8901f8900f8843f8801f8800f8800f87c1f8742f8740f8740f86c2f86c0f86c0f8681f8680f8680f8641f8640f85c2f8581f8580f8580f8580f8580f8580f8580f8580f8580f8580f8580f8580f8580f8580f8580f8580f8580f8580f8580f8580f8580f8580f8580f8580f8580f8541f8501f8500f8500f8500f8500f8500f8500f8500f8500f8500f8500f8500f8500f84c1f84c0f84c0f8442f8440f8440f8440f8440f8383f8341f8340f8340f8340f8340f8340f8340f8340f8340f8340f8340f8340f8301f82c1f8281f8241f8201f81c1f81c0f81c0f8181f8180f8180f8180f8180f8180f8180f8180f8180f8180f8180f8180f8180f8180f8180f8180f8180f8102f8082f8080f8041f8040f8001f8000f7fc1f7f81f7ec3f7e81f7e41f7e40f7e40f7e01f7e00f7dc1f7d42f7d40f7d40f7cc2f7c42f7c01f7b43f7a83f7a41f7a01f7943f7940f7901f7882f77c3f76c4f7681f7641f7601f7543f74c2f7385f7302f7282f7280f7202f7200f7200f7200f71c1f7181f70c3f70c0f70c0f70c0f70c0f70c0f70c0f70c0f70c0f7081f7080f7080f7080f7041f7001f7000f6fc1f6f81f6f41f6f40f6f40f6e83f6dc3f6d81f6d80f6d41f6d01f6cc1f6b85f6b02f6a82f6984f6980f6980f6980f6902f6843f6783f66c3f6642f6544f6483f6306f6300f62c1f62c0f6203f6200f61c1f6181f6141f6140f6140f60c2f60c0f6081f6080f6080f6002f5f82f5f02f5f00f5e82f5e80f5e02f5dc1f5dc0f5d42f5d01f5c82f5c02f5bc1f5b81f5b80f5b80f5b02f5b00f5b00f5b00f5b00f5ac1f5a81f5a41f5a01f5a00f59c1f59c0f59c0f5942f5901f5882f5745f5701f5682f5602f55c1f5503f54c1f5403f5382f5302f52c1f5242f51c2f5142f50c2f50c0f50c0f50c0f5042f4f83f4f02f4e82f4e41f4e40f4e01f4e00f4dc1f4d81f4d41f4cc2f4c42f4b05f4a04f4904f4843f4840f4840f4840f4840f4840f4801f47c1f47c0f4781f4741f46c2f46c0f4603f4600f4543f4444f4401f4382f4380f4341f4301f42c1f41c4f4103f40c1f40c0f40c0f4081f4080f4002f3fc1f3f81f3f41f3e44f3e01f3e00f3e00f3e00f3e00f3e00f3e00f3e00f3e00f3dc1f3dc0f3d42f3d40f3d40f3d40f3d40f3d40f3d40f3d40f3d01f3d00f3c82f3c41f3c01f3bc1f3bc0f3bc0f3bc0f3bc0f3bc0f3bc0f3bc0f3bc0f3b81f3b41f3b40f3b40f3b40f3b40f3b40f3b40f3b40f3b40f3b40f3b40f3b40f3b01f3ac1f3ac0f3ac0f3ac0f3ac0f3ac0f3ac0f3ac0f3a42f3983f3941f3940f3883f3880f3841f3801f3800f3782f3741f3740f36c2f36c0f3681f3641f3601f35c1f35c0f3542f3501f34c1f34c0f34c0f34c0f34c0f34c0f34c0f3442f3401f3400f3382f3341f3301f3282f31c3f3103f3100f30c1f3081f3002f3000f2f43f2e05f2dc1f2dc0f2dc0f2d03f2d00f2d00f2d00f2d00f2d00f2d00f2d00f2cc1f2cc0f2c81f2c80f2c80f2c80f2c80f2c41f2bc2f2b81f2b80f2b80f2b80f2b41f2b40f2b40f2b01f2b00f2b00f2b00f2b00f2b00f2b00f2ac1f2a42f2a40f2983f2941f2940f2883f2880f2841f2840f2783f2780f2780f2741f2701f2700f2700f2700f2700f2700f2700f2700f2700f2700f2700f2700f2700f2700f2700f2700f2700f2700f2700f26c1f2681f2680f2680f2680f2641f2583f2502f24c1f24c0f2481f2480f2480f2480f2480f2480f2480f2441f2401f2400f2400f23c1f2381f2302f2243f2183f2180f2141f2083f2002f2000f1fc1f1f03f1e43f1e01f1d82f1d41f1c83f1c02f1c00f1c00f1c00f1c00f1c00f1bc1f1b81f1b41f1b01f1b00f1ac1f1ac0f1ac0f1ac0f1ac0f1a81f1a41f1a40f1a40f1a40f1a40f1a40f1a40f1a01f1a00f19c1f19c0f1981f1980f1902f18c1f18c0f18c0f1881f1880f1841f1840f1840f1840f1840f1840f1840f1840f1840f1840f1840f1840f1840f1840f1840f1840f1840f1801f1800f17c1f1781f1741f16c2f15c4f15c0f15c0f15c0f1503f14c1f14c0f14c0f14c0f14c0f14c0f14c0f14c0f1481f1402f1382f1380f1341f1301f1300f1300f12c1f12c0f12c0f12c0f12c0f1281f1202f1182f1180f1180f1180f1180f1141f1101f10c1f10c0f10c0f10c0f1081f1041f1001f1000f1000f1000f1000f1000f1000f0fc1f0fc0f0f81f0f80f0f80f0f80f0f80f0f80f0f80f0f80f0f80f0f80f0f80f0f80f0f41f0f40f0f40f0f01f0ec1f0e81f0e41f0e40f0e40f0e40f0e40f0e40f0e40f0e40f0e40f0e40f0e40f0e40f0e40f0e40f0e40f0e01f0e00f0dc1f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0dc0f0d81f0d80f0d41f0d01f0cc1f0c81f0c02f0c00f0c00f0c00f0c00f0c00f0c00f0c00f0c00f0c00f0c00f0c00f0bc1f0b81f0b80f0b80f0b80f0b80f0b80f0b80f0b02f0b00f0ac1f0ac0f0ac0f0ac0f0ac0f0ac0f0ac0f0ac0f0ac0f0a42f0a40f0a40f0a40f0a40f0a40f0a40f0a40f0a40f0a40f0a40f0a40f0a40f0a40f0a40f0a40f0a40f0a01f0a00f0a00f0982f0980f0941f0940f0901f0900f0900f0900f0900f0900f0900f0900f08c1f08c0f08c0f08c0f08c0f08c0f08c0f0881f0841f0801f07c1f0781f0741f0740f0701f0700f0700f0700f06c1f06c0f0681f0680f0680f0680f0641f0640f0640f0601f0600f0543f0501f04c1f0442f0440f0440f0440f0440f0440f0440f0440f0440f0440f0440f0440f0440f0440f0440f0440f0440f0401f03c1f03c0f0381f0341f0340f0340f0340f0301f02c1f0242f0240f0240f0240f0240f0240f0240f0240f0240f0240f0240f0240f0240f0240f0240f0240f0201f0182f0180f0141f00c2f0081f0041f0001effc1eff81eff80eff80eff41eff01efec1efec0efec0efe81efe80efe41efe40efe01efdc1efdc0efdc0efd42efd01efd00efd00efd00efd00efd00efd00efc82efc41efc40efc01efbc1efb81efb80efb80efb80efb80efb80efb80efb80efb80efb80efb80efb41efb40efb40efb40efb40efb01efac1efa03ef982ef902ef8c1ef842ef801ef7c1ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef7c0ef781ef780ef780ef741ef740ef740ef740ef740ef6c2ef681ef641ef640ef640ef640ef640ef5c2ef5c0ef5c0ef581ef541ef540ef540ef501ef4c1ef4c0ef4c0ef4c0ef4c0ef4c0ef481ef480ef480ef480ef480ef480ef480ef480ef480ef480ef480ef480ef480ef480ef480ef480ef441ef401ef400ef400ef400ef400ef400ef400ef400ef3c1ef303ef300ef300ef300ef300ef300ef2c1ef281ef280ef280ef241ef1c2ef1c0ef181ef141ef101ef0c1ef081ef002eefc1eef81eef80eef80eef80eeec3eee81eee80eee41eee40eee01eedc1eed81eed80eed80eed80eed80eed80eed80eed80eed80eed41eed40eed40eed40eed40eed40eed40eed40eed40eed40eed40eed40eed40eed40eed40eed40eed40eed40eed40eed40eed40eed40eed40eed40eed40eed40eed40eed01eed00eed00eed00eecc1eec81eec41eec01eec00eec00eec00eec00eec00eec00eec00eebc1eebc0eeb81eeb80eeb41eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb40eeb01eeb00eeb00eeb00eea82eea80eea02eea00eea00ee9c1ee981ee980ee980ee980ee980ee941ee940ee940ee940ee940ee940ee883ee784ee741ee701ee6c1ee681ee641ee640ee601ee5c1ee5c0ee5c0ee581ee580ee541ee501ee4c1ee481ee441ee440ee440ee440ee440ee440ee440ee440ee401ee3c1ee381ee341ee301ee2c1ee2c0ee281ee241ee201ee200ee200ee200ee200ee1c1ee181ee102ee100ee0c1ee0c0ee0c0ee0c0ee0c0ee0c0ee0c0ee0c0ee081ee041edfc2edfc0edfc0edfc0edfc0edfc0edfc0edfc0edfc0edfc0edfc0edfc0edfc0edfc0edfc0edfc0edfc0edfc0edfc0edfc0edf81edf80edf80edf80edf80edf80edf80edf80edf80edf80edf80edf41edf01edf00edf00edf00edf00edf00edec1edec0ede81ede80ede41ede01eddc1edd42edd40edcc2edcc0edcc0edcc0edb46edb01edac1edac0edac0eda81eda41eda01ed9c1ed981ed941ed901ed900ed900ed8c1ed881ed841ed7c2ed742ed6c2ed642ed640ed5c2ed503ed500ed4c1ed4c0ed481ed3c3ed381ed302ed300ed2c1ed2c0ed281ed241ed240ed201ed1c1ed1c0ed181ed180ed084ed080ed080ed041ed040ed001ecf82ecf41ecf40ecf40ecf01ecf00ecf00ecf00ecec1ecec0ece81ece41ece01ecdc1ecdc0ecd81ecd80ecd80ecd02eccc1ecc03ecb82ecb41ecb40ecb01ecb00ecb00ecb00ecb00ecac1eca03ec982ec884ec841ec783ec702ec682ec602ec600ec600ec600ec600ec600ec600ec5c1ec5c0ec5c0ec5c0ec5c0ec5c0ec503ec482ec3c3ec381ec341ec148ec140ec101ec100ec100ec0c1ec081ec080ebf84ebc8cebc02ebb82eba45eb9c2eb903eb900eb900eb8c1eb8c0eb842eb801eb782eb6c3eb642eb640eb640eb5c2eb34aeb301eb282eb202eb200eb104eb082eb002eaf82eaf80eaf80eaf41eaf01eaf00eaf00eae43eae01eae00ead82ead41eacc2eacc0eacc0eac42eac01eabc1eab81eab80eab02eaa43eaa01ea9c1ea903ea900ea900ea882ea880ea880ea880ea7c3ea742ea6c2ea546ea540ea501ea4c1ea403ea400ea400ea382ea341ea301ea2c1ea2c0ea281ea241ea240ea240ea240ea240ea240ea240ea183ea180ea141ea101ea100ea100ea0c1ea081ea080ea080ea080ea080ea002e9ec5e9e42e9d44e9cc2e9c03e9b82e9ac3e99c4e9846e9705e9682e9680e9641e94c6e9442e9305e9186e9084e8e88e8cc7e8a0be89c1e8942e8901e8843e8840e8801e8782e8741e8701e8682e8602e84c5e8481e8402e8400e83c1e83c0e8303e8243e8201e8143e80c2e8003e7f82e7ec3e7e03e7d43e7bc6e7a07e79c1e7981e7884e7784e7645e7583e74c3e7346e7283e71c3e71c0e7142e7044e6dcae6dc0e6d42e6cc2e6cc0e6cc0e6c81e6c02e6c00e6c00e6c00e6bc1e6b42e6b01e6b00e6b00e6b00e6b00e6b00e6b00e6b00e6b00e6b00e6b00e6b00e6b00e69c5e6981e6980e6980e6902e6708e6682e6680e6641e6583e6484e63c3e62c4e62c0e62c0e62c0e6203e6200e60c5e60c0e6081e6041e6040e6040e5f44e5ec2e5ec0e5ec0e5e81e5e41e5c48e5bc2e5b81e5b80e5b02e5b00e5b00e5ac1e5ac0e5a81e5a80e5a80e5a80e5a41e5a40e59c2e5942e58c2e58c0e58c0e5881e5880e5784e5741e5701e5700e56c1e5681e5680e5680e5680e5680e5680e5641e5583e5541e5501e5500e53c5e5381e5380e5380e5380e52c3e5281e5202e51c1e5181e5102e5004e4fc1e4fc0e4fc0e4fc0e4fc0e4fc0e4fc0e4fc0e4fc0e4fc0e4f81e4f80e4f80e4f41e4ec2e4ec0e4ec0e4ec0e4ec0e4ec0e4e42e4d83e4c84e4c41e4c01e4b43e4a44e4a01e4943e4901e48c1e4842e4801e47c1e4742e4701e46c1e444ae4401e4343e4283e4088e4041e4001e3fc1e3f81e3e84e3e02e3d43e3c83e3c41e3bc2e3b81e3b41e3ac2e3a81e3906e38c1e3803e37c1e3781e3741e3701e3700e36c1e36c0e36c0e3642e3640e3601e3543e3501e3482e3480e3480e3441e3440e3401e3400e33c1e3303e3300e3282e3241e3105e3100e3100e3100e3100e30c1e3081e3080e3002e2fc1e2f81e2f02e2f00e2ec1e2ec0e2c4ae2c01e2bc1e2b42e2b01e29c5e2885e2706e2700e2700e2700e2700e2700e2604e2600e2600e2600e25c1e2581e2502e2482e2441e2401e2400e2343e2283e2280e2241e21c2e2142e2140e2083e1fc3e1f03e1ec1e1e03e1d82e1d41e1cc2e1c03e1b82e1b41e1ac2e19c4e1903e18c1e1785e1780e1702e1700e16c1e1681e1680e15c3e1407e12c5e1203e1143e1140e1101e1082e1041e1040e1040e1040e1040e1001e0f04e0e82e0e02e0cc5e0b85e0b80e0a45e078be05c7e03c8e0303e0282e01c3e0142e0140e0044dff44dfec2dfd46dfcc2dfc03dfb43dfb01dfa43dfa40dfa01df982df884df7c3df703df700df6c1df6c0df642df583df502df4c1df385df245df240df240df183df102df100df043df001defc1defc0def81def80def80def80def80def80def80def80def02def00def00deec1dee81dee80dee80dee02dedc1ded42ded40ded01decc1dec81dec80dec80dec41dec01deb82deb80deb80deb80deb80deb41deb40deb40deb40deb40deb40deb01deac1deac0dea81dea80dea80dea41dea40dea40dea40dea40dea40dea40dea40dea40dea01de982de941de940de940de940de940de901de900de8c1de8c0de8c0de8c0de8c0de8c0de8c0de8c0de8c0de8c0de8c0de881de745de740de701de682de641de601de582de4c3de3c4de303de2c1de1c4de181de102de0c1de042ddfc2ddf03ddec1ddec0dde81dde41ddd83ddcc3ddc03ddb82ddb80ddac3dd946dd883dd7c3dd703dd700dd6c1dd6c0dd6c0dd642dd5c2dd5c0dd5c0dd5c0dd5c0dd5c0dd581dd580dd580dd541dd501dd4c1dd4c0dd481dd480dd480dd441dd383dd302dd204dd1c1dd1c0dd1c0dd1c0dd1c0dd1c0dd1c0dd1c0dd103dd043dcf83dce84dce80dce02dcdc1dccc4dccc0dcc81dcc41dcc40dcb83dcb41dcb40dcb40dcb01dcb00dcb00dcb00dcb00dcb00dcb00dcb00dca82dc9c3dc9c0dc981dc941dc805dc800dc800dc800dc7c1dc742dc6c2dc681dc641dc640dc505dc3c5dc342dc301dc282dc241dc240dc1c2dc1c0dc1c0dc142dc0c2dc0c0dc081dc080dc080dc002dbf43dbe83dbe80dbe80dbe80dbe80dbe80dbe80dbe80dbe80dbe80dbe80dbe80dbe02dbe00dbd04dbcc1dbc81dbc80dbc80dbc80dbc41dbc01dbb43dbb40dbb01dbac1dba03db9c1db981db980db902db882db880db802db782db606db543db4c2db481db480db480db402db3c1db381db302db243db201db200db200db200db200db1c1db181db141db101db082dafc3dafc0daf42dae83dae80dae80dae41dae40dae40dae01dadc1dadc0dadc0dadc0dadc0dad81dad80dad80dad80dad02dad00dacc1dab85daa84da9c3da9c0da981da7c7da742da701da6c1da642da640da505da482da3c3da381da380da380da302da282da241da201da182da141da083d9fc3d9f81d9ec3d9e42d9d83d9cc3d9c03d9b82d9b02d9ac1d9a81d98c7d9803d97c1d9703d96c1d96c0d9603d9504d9386d92c3d9203d9008d8fc1d8fc0d8f81d8f80d8e45d8e40d8e01d8d82d8d02d8cc1d8cc0d8c03d8b82d8a84d8a80d8984d8902d8882d8802d87c1d87c0d87c0d87c0d8685d85c3d8581d84c3d8442d8383d8206d8143d8101d8004d7e47d7d83d7d80d7d02d7c43d7b44d79c6d7942d7901d7900d7882d7841d77c2d77c0d7742d76c2d7642d7640d7505d74c1d7442d7344d72c2d72c0d72c0d71c4d71c0d7142d7140d7101d7043d6fc2d6f03d6f00d6ec1d6dc4d6cc4d6c42d6c40d6c01d6b82d6a45d6887d6688d634dd6301d604bd5ec6d5e03d5c86d5ac7d5a03d59c1d5942d5901d5804d5704d5700d5643d5640d5640d5640d5601d5543d5540d518fd5141d5140d5101d50c1d5081d5002d5000d5000d4e86d4e41d4e40d4d44d4d40d4c83d4b84d4a45d4944d48c2d4881d47c3d47c0d47c0d4685d4602d4600d4600d4600d4582d428cd41c3d4181d4180d4084d4041d3fc2d3fc0d3f81d3d49d3cc2d3c03d3b43d3a44d3983d38c3d3803d3686d3680d3680d3680d3680d3641d3601d35c1d35c0d34c4d3481d3402d3382d3302d32c1d3242d3240d3240d3183d3141d30c2d3042d2f83d2f80d2f80d2f80d2f80d2f80d2f80d2f41d2f40d2f40d2f40d2f40d2f40d2f01d2f00d2e82d2e41d2e40d2e40d2e40d2e40d2e40d2dc2d2d42d2cc2d2c81d2c80d2c80d2c41d2c40d2c40d2c40d2b83d2b41d2a05d2982d2980d2941d2901d2843d2783d2741d2740d2644d25c2d2581d2541d2405d2343d22c2d2203d2182d2141d2140d2101d2100d20c1d2081d2002d1ec5d1e42d1e01d1e00d1e00d1e00d1dc1d1dc0d1d81d1d80d1d80d1cc3d1c81d1b84d1b80d1a84d1945d1940d1940d1844d1801d1743d1701d1682d1680d15c3d1542d1483d1402d1400d13c1d1303d12c1d1203d1182d1102d1082d1080d1041d1040d1001d0f43d0e83d0d84d0d41d0cc2d0c81d0c41d0c40d0bc2d0bc0d0b81d0b02d0a82d0a80d0888d07c3d0781d0645d04c6d04c0d04c0d04c0d04c0d0403d0304d0204d0143d0083cffc3cffc0cfec4cfd85cfd80cfc45cfc40cfbc2cfb81cfb80cfb02cfa82cf945cf901cf900cf900cf8c1cf785cf6c3cf4c8cf4c0cf4c0cf442cf440cf440cf401cf3c1cf381cf380cf341cf301cf300cf2c1cf2c0cf2c0cf1c4cf142cf083cf002cef82ceec3ced85ced80ced80ced80ced80ced41ced01ced00cecc1cecc0cecc0cec42cec40cec01ceb82ceb41cea05cea00ce9c1ce9c0ce903ce8c1ce8c0ce881ce706ce604ce408ce286ce280ce280ce280ce280ce280ce280ce280ce241ce105ce043ce040ce001cdfc1cdfc0cdf42cdf01cdec1cde42cde40cde40cde40cde40cde40cde40cde40cde40cde40cde40cde40cde40cde40cde40cde40cdd44cdd40cdc05cdb43cda83cda80cda41cda40cda40cda40cda40cda01cda00cda00cda00cda00cda00cda00cda00cda00cda00cd943cd940cd940cd805cd743cd6c2cd6c0cd642cd640cd640cd640cd640cd640cd640cd5c2cd581cd541cd501cd4c1cd385cd380cd380cd341cd301cd2c1cd281cd241cd240cd201cd1c1cd0c4cd042ccf05ccd86ccd02ccd00cccc1ccc81ccc41ccbc2ccb03ccb00cca82cca41cc9c2cc8c4cc803cc608cc600cc5c1cc485cc345cc00dcbf43cbf40cbf01cbe04cbd04cbcc1cbb85cbb41cbac2cb9c4cb885cb688cb449cb3c2cb3c0cb342cb2c2cb1c4cb0c4caf46cac8bcac80cac80cabc3caac4ca9c4ca8c4ca803ca782ca702ca604ca5c1ca581ca580ca502ca482ca2c7ca2c0ca2c0ca2c0ca2c0ca242ca240ca240ca240ca201ca200ca182ca102ca100ca004c9f43c9d09c9b08c978ec96c3c93ccc9342c9187c9045c9001c8fc1c8e46c8c48c8c40c8c40c8c40c8c01c8bc1c8b81c8ac3c8a42c878bc8702c8682c8545c80d2c8042c7f44c7f40c7f40c7f40c7ec2c7e42c7e40c7e40c7e01c7b4bc7ac2c7a03c7a00c79c1c7981c7980c7941c78c2c7881c7841c7801c7782c76c3c7585c7580c74c3c7481c73c3c7246c71c2c70c4c7003c6ec5c6ec0c6e81c6e02c6dc1c6d81c6c45c6c40c6c40c6c01c6bc1c6bc0c6bc0c6b42c6b01c6b00c6908c6804c6704c6643c6640c6640c6640c6640c6601c6600c6600c6600c6600c65c1c65c0c6581c6580c6580c6580c6580c6502c6404c6343c6283c6145c6083c5f84c5dc7c5d03c5d00c5c82c5c02c5bc1c5b81c5b41c5b01c5ac1c59c4c5942c5787c5741c56c2c54c8c5442c5383c5302c5243c51c2c4fc8c4f42c4e83c4e02c4dc1c4dc0c4d42c4c83c4c80c4c02c4b82c4b41c4b01c4a04c4943c4844c47c2c4781c46c3c4681c4641c4640c45c2c4581c44c3c4442c4305c4282c4202c41c1c4181c4180c4141c4005c3fc1c3f42c3e44c3dc2c3d81c3d41c3d01c3cc1c3c81c3c02c3bc1c3bc0c3b81c3b41c3b01c3a82c39c3c39c0c3981c3902c3900c38c1c38c0c38c0c3881c3880c3802c3800c37c1c3742c36c2c3642c3601c3600c3582c3580c3541c33c6c3303c3243c3183c3180c3180c3180c3180c3180c30c3c3042c3001c2f43c2f01c2e43c2cc6c2cc0c2c42c2b83c2b02c2ac1c2ac0c2a81c2a80c29c3c29c0c29c0c2942c2844c27c2c2703c2586c2580c2502c2482c2402c23c1c2381c2341c2340c2283c21c3c2103c1f08c1f00c1ec1c1e42c1d44c1c44c1c01c1b43c1a83c1984c18c3c16c8c1585c1541c14c2c1403c1343c1340c1283c11c3c11c0c11c0c1181c1180c1045c0f44c0e44c0e01c0e00c0dc1c0d42c0d40c0c83c0bc3c0bc0c0b03c0a43c09c2c08c4c0803c04cdc0481c03c3c0381c0341c02c2c0242c01c2c00c4c0042c0001c0000bffc1bff42bfe44bfe40bfdc2bfd81bfd41bfd40bfc05bfbc1bfb42bfb01bfb00bfb00bfa82bf9c3bf981bf941bf940bf8c2bf803bf704bf586bf484bf2c7bf2c0bf2c0bf281bf280bf280bf280bf202bf104bf100bf0c1bf042bf040bf040befc2befc0bef81beec3bee42bed83beb49beb01bea04be9c1be942be805be782be6c3be6c0be681be680be602be600be582be502be500be482be441be401be3c1be2c4be242be1c2be181be180be180be180be180be102be082bdf84bdf02bdf00bdf00bdf00bdf00bde04bde00bde00bdd82bdd02bdc43bdc40bdc01bdbc1bdb42bdac2bda03bd904bd8c1bd881bd880bd784bd702bd700bd700bd6c1bd6c0bd642bd583bd541bd444bd440bd3c2bd303bd300bd300bd282bd241bd240bd240bd183bd141bd140bd140bd101bd100bd100bd100bd100bd100bd043bd040bd001bcfc1bcf03bcf00bce82bce41bcd44bcd40bccc2bccc0bccc0bccc0bcc81bcc02bcc00bcc00bcc00bcc00bcc00bcbc1bcb81bcb41bcb01bcac1bca81bca80bc984bc980bc902bc900bc900bc900bc900bc900bc900bc8c1bc746bc5c6bc581bc541bc540bc501bc404bc247bc240bc240bc1c2bc1c0bc1c0bc1c0bc1c0bc181bc180bc180bc141bc101bc100bc100bc100bc100bc0c1bc081bc041bc040bc040bc001bbfc1bbfc0bbf42bbf01bbf00bbe82bbe80bbe41bbe40bbdc2bbd03bbd00bbd00bbd00bbd00bbcc1bbcc0bbc81bbc80bbc80bbc80bbc80bbc41bbc40bbc01bbbc1bbb03bba43bb9c2bb942bb901bb8c1bb881bb880bb802bb782bb702bb643bb583bb502bb4c1bb4c0bb4c0bb4c0bb4c0bb4c0bb4c0bb4c0bb4c0bb442bb3c2bb3c0bb3c0bb381bb341bb340bb301bb282bb280bb280bb202bb143bb044baf44baf40baf40baec2bae81bad84bad80bad80bac84bac02bab43bab01baa82ba9c3ba981ba806ba6c5ba5c4ba503ba404ba382ba302ba204ba182ba180ba180ba180ba102ba100ba0c1ba003b9f82b9f80b9ec3b9ec0b9e81b9dc3b9d81b9c84b9bc3b9b03b9b00b9b00b9ac1b99c4b99c0b9981b9980b9941b9940b9940b9940b9940b9940b9901b9900b98c1b98c0b9881b97c3b97c0b97c0b9742b9644b9583b9502b9482b9480b9402b9400b93c1b9342b9283b9280b9202b9200b90c5b9081b9080b8fc3b8f81b8e84b8e80b8e80b8e80b8e41b8dc2b8dc0b8dc0b8dc0b8dc0b8d81b8d80b8d41b8d40b8d40b8d40b8d40b8d40b8d40b8d40b8d40b8d40b8d40b8d40b8d40b8d40b8d40b8c83b8c80b8b84b8b80b8a84b8a80b8a41b8a40b8a01b89c1b89c0b8981b8980b8941b8940b88c2b8881b8802b8782b86c3b8642b8640b8640b8601b85c1b8581b8406b83c1b8381b8341b8301b8300b8282b8241b8183b8102b8004b7fc1b7e85b7d84b7c84b7c02b7b04b7ac1b79c4b79c0b79c0b79c0b79c0b79c0b7981b7980b7980b7941b7901b7882b7880b7841b7783b7780b7780b76c3b76c0b75c4b75c0b7581b7541b74c2b7442b7440b7440b73c2b7303b7204b71c1b7181b7141b7083b7041b6f44b6e83b6e80b6e80b6e02b6d82b6d02b6cc1b6c42b6c40b6b05b6a82b6a80b6a02b69c1b6942b6901b68c1b6842b6840b6783b6645b6601b6543b6501b6500b6404b6343b6301b62c1b6281b61c3b6103b6082b6002b5ec5b5dc4b5cc4b5c03b5b04b588ab5802b5743b5683b55c3b5542b5501b5482b5345b52c2b51c4b5046b4dcab4cc4b4b07b49c5b4903b48c1b4881b4745b4701b4643b4601b4582b4541b4483b4402b4400b4400b4382b4302b4282b4280b4280b4280b4241b4201b4200b4200b4200b4200b4200b4200b4200b4200b4200b4200b4182b4180b4180b4180b4180b4180b4180b4102b4100b4100b4082b4041b4001b4000b3fc1b3f81b3f41b3f01b3e82b3dc3b3dc0b3d81b3cc3b3cc0b3cc0b3c81b3c80b3c41b3c40b3c40b3c40b3c01b3bc1b3b81b3b80b3b80b3b02b3a82b3984b3845b3783b3702b3682b3641b3601b3543b34c2b3442b3440b3401b33c1b3246b31c2b3103b3100b2f86b2ec3b2e03b2cc5b2b46b2a44b2905b2900b2900b2900b28c1b28c0b2881b2880b2880b2880b2880b2841b2801b2782b2780b2780b2741b2701b2682b2602b25c1b2503b2500b2500b2404b23c1b2381b2284b2241b20c6b2042b1fc2b1f81b1f02b1e04b1cc5b1c03b1bc1b1ac4b1a81b18c7b1842b1801b17c1b1781b1780b16c3b1642b15c2b14c4b1442b1383b12c3b1107b1100b1100b10c1b10c0b1042b1001b1000b0f43b0f40b0f01b0ec1b0d85b0d80b0d80b0d80b0d80b0d80b0d80b0d80b0d80b0d80b0d80b0d80b0d41b0cc2b0c42b0c40b0c01b0c00b0b82b0b41b0b40b0a83b0a80b0a41b09c2b09c0b09c0b09c0b09c0b09c0b09c0b0981b0980b0980b0980b0980b0941b0940b0940b0940b0940b0940b0940b0940b0940b0940b0940b0940b0940b0940b0940b0940b0940b0940b0940b0940b0940b0940b0940b0940b08c2b08c0b0881b0880b0880b0784b0684b05c3b05c0b05c0b05c0b05c0b0581b04c3b04c0b04c0b0481b0480b0480b0480b0441b0401b03c1b0381b0341b0340b0301b0300b02c1b02c0b0281b0280b0280b0202b01c1b0181b0180b0141b0140b0140b0140b0101b0100b0082b0080b0080b0080b0080b0080b0080b0080b0080b0080b0080b0080b0080b0080b0080b0080b0080b0080b0080b0080b0080b0080b0080b0080b0080b0041b0040b0040affc2aff42afec2afe81afe02afe00afe00afe00afe00afe00afdc1afdc0afdc0afdc0afdc0afd81afd80afd80afd41afd01afc82afc41afc40afc40afc01afc00afbc1afbc0afbc0afbc0afbc0afbc0afbc0afbc0afb81afb41afa83afa80afa80afa80afa80afa41af9c2af903af882af841af783af780af741af701af700af682af680af680af680af680af680af680af680af680af680af680af680af680af680af680af680af680af680af680af5c3af5c0af5c0af5c0af5c0af5c0af581af580af580af541af4c2af4c0af4c0af4c0af4c0af481af480af480af480af480af480af480af480af480af480af480af441af401af400af400af400af400af400af400af400af400af400af400af400af400af400af400af400af400af400af343af301af204af1c1af103af0c1af081af080af002af000aefc1aef03aef00aef00aef00aef00aef00aeec1aeec0aee81aee41aee40aee40aee40aee01aee00aee00aed82aed41aed40aed40aed40aec83aec41aec40aec40aec40aebc2aeb81aeb80aeb41aeb40aeb40aeac2aea42ae983ae8c3ae881ae7c3ae781ae741ae605ae5c1ae581ae580ae580ae580ae580ae580ae580ae580ae580ae580ae580ae580ae580ae541ae540ae540ae4c2ae481ae441ae3c2ae342ae2c2ae242ae105ae082ae041adfc2adf81adf80adec3addc4add81add80add02adc82adc02adbc1adbc0adb03ad9c5ad981ad980ad941ad940ad940ad901ad843ad840ad840ad801ad7c1ad685ad680ad602ad582ad484ad3c3ad1c8ad0c4ad042acfc2acf81acf02acf00acec1acdc4acd03accc1acc42acc01acc00acbc1acb81acb80acb41acb01acac1aca42ac9c2ac8c4ac803ac7c1ac742ac740ac740ac740ac6c2ac603ac543ac483ac20aabfc9abf03abec1abe42abd83abd41abcc2abc42abc40abb83abb80abb80abb80abac3aba42ab9c2ab981ab902ab8c1ab881ab841ab840ab7c2ab781ab741ab701ab643ab640ab640ab640ab601ab5c1ab5c0ab5c0ab581ab541ab540ab501ab500ab4c1ab481ab441ab3c2ab303ab300ab2c1ab2c0ab281ab280ab241ab201ab200ab182ab180ab180ab141ab140ab140ab101ab100ab100ab100ab0c1ab081ab041ab040ab001ab000aaf82aaec3aaec0aae81aae80aae80aae80aae41aae40aae01aadc1aad42aad01aad00aacc1aac42aabc2aab81aab80aab41aab40aab40aaa44aaa40aaa01aaa00aaa00aa9c1aa9c0aa981aa980aa980aa941aa883aa802aa7c1aa742aa740aa701aa6c1aa6c0aa6c0aa6c0aa642aa640aa640aa640aa640aa601aa5c1aa5c0aa5c0aa542aa483aa3c3aa342aa340aa301aa2c1aa2c0aa242aa201aa086aa080a9f84a9f80a9e06a9dc1a9d42a9cc2a9cc0a9cc0a9cc0a9cc0a9c42a9b44a9ac2a99c4a99c0a99c0a99c0a99c0a99c0a99c0a99c0a9981a9980a9980a9980a9941a9901a9900a9900a98c1a9881a9841a97c2a9781a9780a96c3a9681a9680a9680a9641a9601a9600a9600a9600a95c1a95c0a95c0a94c4a9481a9441a9440a9440a9440a9401a93c1a9342a9340a9301a9300a92c1a9281a9280a91c3a9103a9100a90c1a9003a9000a9000a9000a9000a9000a8fc1a8f03a8e82a8dc3a8d42a8cc2a8c81a8c02a8bc1a8b81a8b80a8b02a8a04a8886a8802a8782a86c3a8603a8582a8502a8443a8401a8400a8382a82c3a8185a7f88a7ec3a7e42a7e01a7d04a7c43a7c01a7b82a7b80a7b80a7b41a7ac2a7a81a7a41a7a01a7982a7884a7784a7702a7682a7602a7600a7543a74c2a7442a73c2a7303a7243a7183a70c3a70c0a70c0a70c0a70c0a70c0a70c0a70c0a70c0a7042a7001a6f04a6f00a6dc5a6d81a6d02a6c82a6b84a6b02a6a04a69c1a6885a6841a6783a6780a6780a6741a6605a6543a6540a6540a6405a6400a6343a62c2a61c4a61c0a6181a6180a6141a60c2a5fc4a5ec4a5ec0a5e42a5e01a5dc1a5d03a5c82a5c02a5b82a5b02a5ac1a5ac0a5a81a5a80a5a02a5a00a5982a5902a5843a5801a57c1a56c4a5603a55c1a5581a5580a5541a5501a54c1a5442a5401a5382a5341a5283a51c3a5046a5001a4f82a4f80a4f80a4f80a4f80a4f80a4f80a4f80a4f80a4f41a4f40a4e83a4e80a4e41a4e40a4e40a4e01a4d82a4d80a4d41a4d40a4cc2a4c42a4c01a4bc1a4b03a4a82a4a80a4a41a49c2a4981a48c3a45cca4542a44c2a4403a43c1a4342a42c2a4185a4045a3fc2a3e46a3dc2a3d03a3b47a3a44a378ba3588a3541a3501a3404a3343a3340a3301a3282a3241a3240a3183a3102a30c1a3042a2f83a2e84a2e41a2dc2a2dc0a2dc0a2d81a2d02a2d00a2c04a2bc1a2b42a27cea2646a230da21c5a2085a1e49a1e01a1dc1a1d81a1d80a1d41a1d40a1d40a1d40a1cc2a1c81a1c41a1ac6a184aa1783a1684a1641a15c2a1581a1190a1102a0f47a0f01a0e04a0acda0907a08c1a0842a07c2a06c4a0507a04c1a0442a03059ff4f9fec29fa529fa019f8869f8419f7839f6459f6019f5439f4c29f3079f2049f0089ef049ed479ea0d9e5d19e5039e1109dd109db869da459d74c9d7019d05b9cd0d9cc439c7d29c09d9bd4d9baca9b9469b64c9b5c29b5429b3099b2439afca9ad4a9ac059aac59a9c49a8859a6889a5069a3869a28499b1e99653995449938799245991c29904698e8798d0698c4398b05987cd9868598449983c297e5697dc297d0397c4397b8397ac39774e97683975c397407973439730197300972c19724297240971c2971819718096f8896ec396ec096ec096c4a96a87968c79674696683964499624896201961439600595ec595ec095dc495d8195c4595c0195bc195a85959c3957c89544e952099500894f0494d4794bc694ac494a03948c5948c09480394743946c29458594388942459414493d8f93bc793a4693905938439380193743937019370093682934c793403933439328393280932029318293141931409310192fc592f8192f0292e8292e4192e0192d0492c4392b8392a06929c1928c49268992584923499204c91c8f918cf9164a91487912499108790f8490dc790c8590c4190b4490a4490983909419078790645905059020c901438ffc68fdc88fc468fa098f9828f8068f7048f5868f5028f28a8f0498ed8b8ec848e7948e44d8de588dace8da818da028d64f8d4098d3438d1c68d1428ce4c8cd838cc848cc028cac58c7cc8c6c48c5468c4c28c4428c2878bf8c8be848bc888bb068ba438b8878b6c78b5c48b4c48b4038b2868af8c8ae848ad068ac048ab438aac28aa038a9828a9418a8c28a8818a8418a7c28a7c08a6078a4868a3068a20489f8a89e8489e4189e0189e0089e0089e0089e0089e0089e0089c8689c41899ca89942898448968789602895048930889300891c589007890008900088ec588e4288d4488d0188cc188c8188c4188c4088ac6889c48890388882887c3886078850488443882c6881078800487f0487d8687cc387b4687b4087a8387a80879c3878c4878c08760b8744787344872448718387006870008700086fc186f4286e0586c8686b8486b8086b8086b8086b0286b0086a828680a8678286741865878654186405863438620586143861408610186100860c1860c085f4685e8385d0685b0885b008598685980858068558a854c38524a851c285181851028500484fc184ec484e0384d0484c4384bc28490b84900848048454b8450184443843838404d83f8383e4583cc683bc483ac48394683748836058344783305831868314183101830c18308182fc382f8182ec382e4282bca82a46829058270882643825c2823c88230382300820c9820c08204281fc281dc881d0381c4381c4081bc281ac481a8181a8081a4181a01819438168b8150681404813438120580d9280a4d80a018098280884807c3807c0807428064480544803c68020780104800c1800427ffc27ff037fe047fd047fb867fb027fa047f8c57f7467f5c67f28d7f1847f0847efc37ef427ea157e8477e7837e7807e7807e7807e6067e3c97e3037e2c17e1467e0057dfc17de467dd447dd017db867da847da027d9827d70a7d6047d4867d4417d4017d3437d2c27d1077ce8a7ccc77cc817cc417c98b7c9807c8847c7c37c7817c5c77c5c07c3c87bed47bd467ba4c7b5157af187ae047ac087ab827aa847a6517a6407a5837a01679b9279ac3798897950e7924b7904878fc278f0378e8278e4178c8778bc378bc078989789417864c785837854178501784c1784037840078382782847818477fc777f4277e4477dc277d8177d8077cc377cc077c8177c8077c4177c4077c0177ac577a4277983778c377842777057764377640776017758277541774c2773c477285771c37710376f0876dc576c857698c768067670476604766007654376483763c376246761c27618176180761807604575f4475e8375d4575d0175bc575bc075ac47584a7568775545753c675285751c374fc874e4674d0574a8a7490674804745c97448574384742c3742037410473f8673e8473d8473c4573ac6739c473885737c3736467338b7300e72ec572e4272c09727d1726467244872401723827238072284720c7720c071f0771dc571c07719c9717c871607715047105370ec670d4670c4470ac670ac0709c4708467060970504704c1704817020a700c56ff856fccb6fa896f7cb6f7036f44b6f3056f1476ef486eb8f6ea456e8c66e7856e5c76e4076e18a6dfc76df426dd096db086da826da806d9846d8846d7c36d7816d50a6d4436d3836d3806d3026d1476cf876cec36ccc86cc426c88f6c54d6c3096c00c6bd4b6bc836bb066b4d96b10f6ae0c6aacd6aa426a9c26a9816a9026a8046a7436a6836a5846a4456a0ce6a0816a04169dca69d8169c0669b82699c7699c06970b696c16958568e1e68d046898e685cf68503681cd67fc867ec467cc867b4667b0167a43678c66788167802675c967503672c9671c467142670c266f0766e8266d4566cc266c4266bc266989669026660c664866628866145660836604165e0965c8665ac7659076590065900658c16588165802656c5655c4654c465346653406520564f8a64f8064f8064f8064f0264e4364d0564c8264c4164ac664ac0649076484364744646c264681643cb64303641866404563f8363d8863c0663bc163b81639c76390363900638436378363549634c26344263305630c96300362e0862d8262c8462b45626d262585623c7622c46200b61f0461d08618d16180361686615c361581615026148261384612c3610c860fc460c0f60a866090660747605c66048560480603c3603c06028560202600c5600815ff845fccb5fc035fb045f9c55f8855f6495f6405f6405f30d5efcd5ef425ed875ecc35eb075ea825e9c35e9815e9805e7c75e5c85e3895e1885e1025df865dccb5dc815db455dac25d7cc5d3d05d2c45d1855d1415d0c25d0c05ce895ccc75cc425cc015c8cd5c6895c4c75c20b5c1825c0845bec75bc4a5b98b5b8455b7c25b4cc5b4425b2875b2415b1445af875adc75ac465ab835ab025a9475a8445a7835a7025a6045a5c15a4c45a3855a1c759f8959f4159e8359e0259d8259c0659b8259b8059b0259b005998659788595c75920f5900858ec558d8558c065881058704583cd5828557f8c57dc757a0f5778a57549573875708c56e8856a9056a4156a01568865684156744566c25648956306561865608455f8455e8455d4555d0155c0455b0455a04559825564d5560155447553445518754cd354c0354a8654a41549055480454647546015434b542445418354102540435404053ec653dc453dc053d0353c8253b065394753748536c2536425354453444533835328453202530c55304252f4452e8352e4152d8352b8852a8452945527485264452505523c5521c851adc5198551788516c35164251583513c751303512045114350f4850d8750d4150b8750a84508885080250782506c35058550541503c65030350186500c34ff854fe454fd054fac94f8894f7454f44c4f2094f0084eec54eb0f4e78e4e48c4e2c74dfcc4dbd04d84e4d7c24d7814d7024d7004d6c14d6c04d5074d3864d2844d1c34d1424ce8b4cc494cbc24cb424cb404ca444ca404ca404c9834c8844c7c34c7814c7024c6824c4494c14c4c0834c0414c0404c0404bfc24bec44be814bd844bc454bc404bb834bb414bb014bb004ba044b9c14b8854b7c34b6074b5824b4454b4014b3824b04d4af444aec24aec04aec04ae034ad434ac834ab844aa844a9c34a8464a7834a7804a5c74a5c04a5814a3c74a3814a3024a2434a1444a0444a04049fc249fc049f4249f4049ec249e0349d8249d0249cc149c4249b8349a06499824990249882495cb494854940249343492834920248ecd48e4248d0548c8248bc348b8148b4148a8348984487c7487034864348601485c1485c04854248540484834838448284481c348181480844808047fc347f8147f4147f4047f4047f4047f0147e8247e0247dc147d0347cc147cc047c0347c0047b04479c54788547880478024774347683475c3475c04750347482473c3473c047342472c2472c0470c84700346f8246f8046f8046f4146ec246e4246e0146dc146d4246d4046b4846ac246a8146a8046a8046a414690546747466444650546482464804644146383462c346185460c3460c0460034600045f0445e8245dc345c8545c4145b0545a04459044564b455c24534a452834528045202451c1451814510245100450434500144f8244f8044ec344e8144e0244c0844b8244ac3449c4447c8446c444585444844434544301442c144242441c2441424400543e4743e0143bc943989437c7435c843503433474310942dcd42cc442a89429844288442298420c74200341f4341b1141986416cb41642415c241581414c341307412434110540f8640e4540cc640c4240bc240b034090840747406c2406034054340444402c640281401c3400463ff443fc8b3fc023fa473f70d3f6433f5833f5413f4443f2c63f2813f2413f1833f1023f0433ef833ef413eec23edc43ed813ed803eacb3ea423e9833e8c33e8c03e8c03e8c03e8c03e8c03e8423e8013e7c13e7423e6443e5c23e5813e5413e28b3e1c33e1423e1403e1403e1403e1403e1403e0443df053dd863dc063dc003dac53d9c43d74a3d6053d3c93d2463ccd63cbc43ca853c9c33c8c43c7463c7403c5483c24c3bf8b3bec33be033bdc13bd033bb863bb413bb403b8ca3b8033b7043b6043b5433b4833b3453b1483af093ae433ad053acc13aa0b3a8c53a8033a6083a4c53a3073a18639dcf39cc439b4639a44398c63960b3924f3908738f8438ec338dc438c07387d1387033848a38402382c5381c4380c437f8537e4537ace37a03379823790237708375863724d36ece36e0336d4336d4036b4836b0136a433674c365c636503362c936203361823608435c1235c00359c93545635383352063510434ec934cc834bc434989345513420d33e8e338983331632e9232994327493244c319ea3139930cdb30795302d330242300872fec72fdc42fc462fc402f9ca2f9422f64c2f3ca2efd02ed892e9cf2e8072e4102e18a2df492dd872d8d32d7462d5482d0932cf062cc4b2c9ca2c8462c6872c3cb2c0cc2bf462be052ba102b3d92b0cc2aec82ad852aacb2a6d02a09929dcb29bc8298cc2958d2938828f9028e8428e4128c0928b4328a8328a0228592285022838627e5527e0127c0827b432798727884275cb273c8272852704926e0926cc526c422690d2660c26408263432624425d1525b082594725805253922510a24ec924a52248482448f243842428423f4d23e4423d8323bc723a462355423444232482308722ccf22a892278c2250a2201421a96219c3217892148c2120a2104720bd22055a2028b200491fec61fdc41fd421fb871f9c71f8c41f8031f6c51f34e1f08b1edcb1ec461e8ce1e7461e6051e0d51df071db4f1d9091d3d51d2071cf0c1cc8a1c8cf1c6c81c2521bc971b8901b7451b5091b4821b10e1af471ad481ac441ab441a9091a12019fc519f8119a5519419193c1192851904918dca18b4a1880d18743184ca1844217f5417d0917757176051730c16e1416b8a168cb16689164881620a15f0c1581c15686155c31501714e8614acf1484a146091428e13fcb13c0f1349e133451314812c5412b831284d120de11dcc11b4a116151130c111861100610c4f10ac610889102d710242101440ff480fc4c0f6190f5820f4060f0cd0eec80ed070ebc50ea070e6100e4470e2480e1050df080db100d88a0d6490d5830d3490d2830d1450ceca0ccc80cb460c80d0c6c50c5460c3870c1490bcd20bb850b7900b48c0abe30aa850a8880a5cb0a30b0a1c509f0b09b8e09a4509944096ca09585092cb091c40914208f4808b8f088cb085cc082cc07d560759f0730a06ae1067cc05ee405c0b0590c0558e052cb04f8d04ccb0461b0409603ec7039560368b02fdb02c8d02a880265101e60016de00ea100cc7006990005900001
def p30:Nat:=0x1bfb2a37f4146fec14dfdc51bfa0537f5146fe498dfc231bf84837f24e6fe00cdfcb59bf86b37e2166f3c24dfb129bf52537ca1a6fdc9cdfbc69bf62737ec546fd49cdfa951bcb037794066f602cde9859bf30337e84a6fc80cdf8819bf34c37de586fb4a1df7261bed2c37e454efc4a5df5129bec2937d4946fbc0cdf8139bee0337d44a6fb40cded949bea4a37e0546f6824df7829bee4a37da546f641cdea129bec2537d91a6fa4a4df5959be82937d44e6fad28df4929be96b37d4946fa634df4251be70537ceda6f9da8df0129bdf2537ba0a6f9814def129bdc0537cc586f980cdf2361be22c37ca0a6f9628df1961be10c37c8d86f92b0df1829be24a77c056ef789ddf1561be10537c1186f7d28def453bdc2777ba146f7229ded143bd82477aed06f6c94ded019bdb8d37ac4c6f6a34deaa31bd92937b2066f5da8dec019bd86b37aa986f5ca2debc69bd62737aa066f4c1cde9149bd12737a84e6f5124de9151bd30537a6d66f4922de9469bd12937a2516f400cde7819bce4a37a050ef3c9dde7019bce4a379a8c6f3520de6819bcc253798d66f2891de5b69bca6d3796926f2824de4959bc94a778f1e6f1a3cde4249bc5af3790966f1d29de3243bc68d378a92ef122adb5131bc4af3786d16edca3de1c69bbf0537844a6f0a34de082bbc18d378006ed9414db293dbc02536ca0a6f02bcddfc79bbf0b377cd66d941cddf579b640db77ad46ed8b0db186bbbd6a35240eeef015d4781bbbd8d37791a6ef234db106bbba05b77690eee417d4681bbbb8d376a546e42b4ddd069b90ae37731a6ee634dda161bb827376e0eeecc0dddc469bb7af376406eed817dd881bbb6ce376ad96d7835dae05bbb003757a16eaec25dda02bbaf0376bcdb6af5aedda25db5a0d3766d4eecebcdac86dba16837428ceec931dd8a61bb2ce3763586e89a2dab06daba0bb76097eebd27dd1237bac2bf75653eeb897daa85dab909b75b5c6eb128dd5a61baa6a3754d46eaa34d9006bba90b757012eea530dd4261ba84c374e986c6c35dd405ba880376341aee9c1ddd3259ba405374c0aee9abcdd2939ba5af37480a6e92bcd8b869ba34c37460eee5c15dd101bba26c372c4a6e812cdca82bba1037742d86e5094dd0241ba06b3566126c4436d5a04db98253564166ac42cd8806db9f4a76181aee7815dcd953b7426773d596dcc91d8586db0a0db73a186e7034dcdb47b7246b7375e6e64acdcd139b9948f7304a6ab42cdcc139b972c372e986e589cdcb169b6f29372a556bfc36d5784db954c37284e6e50aedc9a59b934ab5ea1a6aac24d7706db922537220a6e48b0dc8961aea0d77211a6e3c24d7485bb9005f71e0b6e11a0dc1a51b826a36fe8cea100cdc6b45b8c48b71c8dee3a34dc6b51b8c4a371b1a6e3234dc5929b7e2636fa906ba034dbda41b7a4675ce166de5a0dbc241b8a6b3712d66e29add7005bb890777151a6e2636dc402bb886a370e9aee1934d6f86bb8505770f166e1e2cdc3349b8669370b166e162cdc2459b846a37091a6e0cb0dc183bb82037704d86e063cdc0369ade0d750606edfe3cd41019b81497700926dfc25db802ba810376fa0eea000ddbf139b7e4db6fb1b6decaad6e06db710574fe06edf015dbe46db764b75b616ede80ddbd83bb790376f51b6de5aad6d06daa909b6e44b6de01dd3e81bb788b36f11a6dde3cdbaa49b778a76ec516dda34dbaa69b756936eada6a9c25dba345b724a36e91b6dcc1ddb9459b728d36e39c6a9824db8479aa50936e114ea902dd5186db6f2536de4e6dba2cdb6149b6e0776dd1a6db41ddb6c69b6b2935aa1a6db634db602baca0b76d60aedae36d6486db6a8b34f8066da91ed3d82bb6a8d353c126a7c24db482bb680534f0066da6b1d5f06da9c09b6d0126d50b8da9971b670336a4586d9c0cda8961b4f4c76ccd86d2930db3579b5f2c3692986d38b8da6965b172936ca94ed2ca9d7403bb65af36c80a6d0929db1a69b436c3684986ba62cdb125bae98c36c294ed78a8db0d79b604b36ba586c6eb8d8d371b5c2a36b6066d680cdafb71b414e36b2066d600cd9fa53b57033680dc6cfd38dab019b5e4d76ba98ed712ddaa819b5b0b36b5166bd424dad461b3c4a75ce0e6cedb8dac829b588cb6af186ce8b1dab143b552836a84a6d4c14da9129b510536a04e6d3c0cda7029b4d05369d5c6d36b0da6149b4c0535f25c6cac95da5829b4baf366cd66cc5a5da512bb4905b6955e6cd52cda0961b49af362ad06d20b0da3961b48af368ed86c51a0da3261b374b3660d66d1494da3161b4425368b5e6d10b4d9c159b2f293686d86d0930da1d79b346b3680586d0abcd6b259b3f2c35cc966cf89cd9e019b41473676066d01b0d9fa61b3d253674066cfabcd9e969ae52936795e6cedb0d89b41b334b36741a6b9024d9512bb39ad3624d06cb524d96349b3825366ed2ecd932d7193bb372c366d58ecd495d6b461b344c35c4926ccc0cd66a39b32293664d66b3094d96a59b316ab660956cb9a8d98d79b2c6b36615e6cbc94d9746db2e8e365b58ecb12ad95269b2b4db652486ca090d95469b2947364c566c94a4d94c5bb2429b6535e6ca1b0d91969b272b3644526c9c94d91b5bb2769764d1a6c9094d91929b26af364a966c8894d92b59b24ad7647176c89aed90e71b204c363f9c6c6d30d8f671b1dae3638dc6c7738d8da61b1cce3634986c6eb8d8d371b194ab5c24eec663cd5ac59b18053633186c5c14d8c471b176d362c0a6c5a30d85019b000535fe0a6c4db8d88029b072535fc0a6c55b5d8934bb0f25760c4a6bf414d8ad71b142c36084a6bf014d86a39b0e2735f60e6c4c0cd89563b012535f40a6c440cd88859b0f4e361c9c6c3538d88019b0fac761cd56c34aad84a63b0c4a760c586c32b0d84371b052e36160a6c280cd84d63b086ab604186c1ca4d83b49b068a760a91ec10a7d8093baef4936064a6c0814d80b49afd2c36015c6bfca8d7da71afe2935fcd26bf629d7e14fafa2775f611ebe9a4d7c149af96c35ee526bd91bd7c259af72535f0d66bddaed7b469af50335eada6bd13cd7a461af32535e40a6bbca4d79929aeb0335d80e6bc024d76039af20535e20a6bc4b8d77929af00535e0586bbc94d76829aee0335de586bb80cd76961aec2535d60a6bb0b0d75961ae96b35d48eeba528d6ea33acb25b5be8ceba014d74469adc2635cc94eb6d19d73819ae76b35c858eb6891d64129ac72535b2d06b8d2cd6c341ae62ab58c4e6b9abcd6bb41ae24b35ca4a6b900cd62129ae3ac75c4556b0c94d70b59ae06b35c31e6b8630d70341ae08d35bf166b7e2cd6ec79ad96e35bc966b7629d6c351adb28b5b80e6b6e34d6bb71ada0335b1166b66b1d6c469ad72ab5ac966b59a5d6a271ad34e3596526b4930d65149ad50735ab1a6b241cd68a61ad02e35a8d86b4daad63939ad16c35a4d56b18a4d69579ace4b358a526b46b5d67a5dad007b59e986b392ad66945ac327359ad2eb309ed65c79acb8a7594916b18a8d65469ac52e35920a6b1ca4d64351ac749358cd66b1a34d62a55ac3293588d46b0d24d6146bac22d3580566afca4d5f059ac1af3583586af9acd60253ac08d35815e6afd2cd5fb59abe05357cd36ad5acd5e961abc2c3576586addb0d5d019abd4b757894eaed25d5c819aba2a7572546ad8a1d5c261ab72c356ed86ad80cd5b069aaa09356a956ad638d57829ab40335681a6aac24d56929ab20534ee066acc0cd5985daad073564066ac00cd58829aac4c355a0e6ac121d56129ab08bb55e586ab92cd57245aad0735580a6ab014d56839aac05355a566ab00cd3b019aab03355450eaa491d3a819aa8683554066a9414d54351aa90334e8066aa0aad53029a730334e40669c40cd38019aa7ce34de0669b80cd53149aa669354ad26a95b6d5225baa305b4da066a8816d52471aa38e3545186a85b0d50a71aa06c35409c6a74a4d36019a9c0d353e1269ac0cd4f829a6a0334d2066a71b4d4fb49a680334ce0669980cd32819a640334c60669880cd30819a9e0534c0066a79aed2f819a9d2534bc066a75b4d4e029a5d0334b806696c0cd2d019a9c69b531166a6e34d4da43a9768b52c916a509dd4d237a9825f5351a6a6494d4c469a976a352c946a5e34d4b469a958b3529166a55a8d4a251a958d35291a6a4da8d49251a938d35271a6a4a34d49469a91483522d16a4636d42039a904ab50c9069eca0d48353a90af351c946a3d21d46a41a8f8d351f1a6a38b0d46b59a8d6b35115c6a2ca8d46151a8c4a351697ea24afd4512fa894a3510986a2130d44571a8546b4ee126a1a2cd43c79a874b350cd46a1a34d42b59a858d350b5e69d824d42369a822475028cea1024d40341a7e4674fad06a063cd41a59a820b350314e9f5a8d40345a7e28b5011b69ff38d3f46da7d8b34fb1a69cc24d38049a6d0bb4f71669f024d3e049a7b6a34f71a69b024d34049a670934ca166995a4d32049a6b0934d41269a424d3d161a792a34f55869e528d3c123a5d09b4f012696c26d2d049a772a34ec5269d8a0d3ab61a744834e45269c4a4d38149a744a34de5269d1add37149a738af4e4d7e9c5abd3825fa6f47f4dc4d69b498d36b61a680934cc12699424d33859a676934c612698824d35849a610934bc12697434d35049a600934b80e69a424d2d839a6c0bb4b40e69aca8d35123a5d6d34d4d269a4a4d31a3ba682c34ce96699926d32a49a64ac34c6db6988a8d3094da6029b4bedc697491d2f143a5e6d34bad36970aed2d94da5a2934b20be9609bd2b82fa560574aa0be95097a2401da534a74a71ae949b8d1f459a3c8b34a01ae9440dd28153a3badb4755a606898d1c45d81924346f5a68d62cd2793d7cb0d749c0ad1180dd2595b44503b4925ae920b1d2692b44403b4984be92dadd25263a494a7490d8e91ca4afb85b5f6096beed757d42ecfe963a426f348c98e91529d20d89a458f34815e69112dd21a4ba3f91334c8ce909aea54359a414af48094e8c923d1f95f8c027688607630ca5d1f12ba3e8d3362d268f125c8094ba3b25f462d1e8f527d17245a1429f3f851e0589bc0a933a3a25f3a613e8dc17d1a82b44203f47b1e68d815d1e479a382574775ee8eabcd1cc65a384bb0284c68debcd1b26da358d3468d567e4abd19941a336b2f8216e8cdacd19589a200534480b687c14a2081da320b743c0ae6c1a4d14a4ba316a746094e8b928c5e15ba2825f44c4ad28c2dd1182fa1d05688007e8c6bcd18579a2f25345d1a68b415d16129a220774560ae8a814d16579a21037457a25ed414d155797b527b4531e68a63cd145799232f316e5668a2bcd13b5181326344f1467e0b0c5b149a268d2f7e1ae89a34d1281ba25272f7a2268903cd11d79a224e2f781e688ebcbdd879a22d134424a5ed414c092419f72e343d625ee444d100697b80f343e1a66bd2cbdb879a1eac743b1a686db1ce22638b4296f6c1a687634d0e281a1bd13434d65ed41cd0c9397b40fb43090685cacd0b459a168d342d1a66b52ec0823181124342a5b685494bd98697b20d342098e82130d0a253a0f48740e9051a817a1b81ba148f341cd86695a0cfa1614650774260ae84fc0cf99619a54673e454684817d097819f12c28c80ee83415a1b01ba114d2f5e1ee84035d0602ba0f8d3348d05eb835a3183ba0b05686a06e83e34d073714620774140ad0d00dcd1b419f02c33de5c68373ed06675a0bafb4151f54b1aecd525da0405e86606e31e2cd04a5b7ab0d741016e80c17c63c61a076b33488cdea82dd0102f43203740ed6681931d0082f43103738d5c6815bace2b719a34673dc545ea43dbd386b4300370115866ada8bffa619ed2c2bd816d7a825d0002ba04cfb4079d680abed00c7d7a96fa8c2d957b1aea30341a004bb3ec5967b0b0cffa519ffac285e06e7f815cff7818124e33ea58604128cfe83b9ea0373d206e7a00cbd286b9e70373f8d4e7980dcfe5799fb27b3f44e67e41dcf281b9e40373ea9e62cd2ccfc2399f84fb3ee0ae78c0dcf596d7a40df3c406e7dd1cc7fa6d8c24baf461f6689a0cee81b9a24673ec0be7700dcfa82b9db0373e898e7c930ced01b9f4ce33e60ae7640dcf95619f105f3b006e6a1a2cf826f7a00debd217e7bc17ceb81b9ee4bf3da93e6a11bbcf85f5e809f3d80be7580dcf59299ea6e73cf5a67a4b4bce8799e80d31fc56579c44bce0795e60b33cf5c679a34cefa358b2292f361a679a34cf2b739de46b3b65e62c4accf21398fd2db18257678c9ecf113979a0fabca1b678740cea9698b02933c1186750bcc579499dfafb3bd1f677531cee2619db4a73428ce76ab1ceca579d84ab3ae94e75928cd3a379d52df3a853de6436af204d9d34a73a490e74e3cce8b619d28d33a51a6745b8ce82519d0ac339e54673d28ce726172c0f739a16d78c25a4d83b9cd2b739056e2ac9dce66739cb4cb38c985cac3da1406b9ca0b69340ed09c0da1416b9ca2b738e57dca83dce486b42603738c985ca03dce405b42503738a985c9c3dce383b9c6ae338adc5c9835a1201b9c16b33760ee71015ce26899c34f33849a67012ccdd0299c30573840ae70523ccca3349907684607e706bcce002b9a048737e0ee6f9abcde3559b9696932d266ed2bc5394b9b727e9301266fb44cde9399bcaf3377a266e814cdcc699b9af33704e66e12eaf005d9b7ad736a4c66df44cdb4719b549336b5ae6d0aecd994d5df0bb3684e66cc9ccd93499b1693364da66c9a8cd8a519b048b362da66b0afcd836991c2d6bac1edc8035cd782b9b06d335f1f62749db8f87d9ad25735cd866b53eb8e87d71c0db3569866b01dc045619ab6a2baa12e6a815bffd6171b0fb35206e6a4acc4e1499a82c32640ae6a1b0c9882b9a70372608e669cbcc1995996d2732b64a669a3ccb612b95a25325e0a667d24cd314b96b2572b24a654894ccf2699672572a24a654094c06b4194f252e341f6695b8c9702b9a46a333a9a669738cce27d9a48db346dbdfb1adccda6d9a22ab2f24b5c6037ae984f92d05683806e3d92cccd3699664732d44e6689b0c9602b9a10372728f64ad1ccd096d8f52bb3044f65949cb8b87d5d20bb29c4a652894ca49299482533328e66809dcb212b94025327c4a64a815cb192b93d2532520ae682b4ccb26980c2633415e64f094c9402993b2532744a65fd1ccc013999f6d333ed0e66521ccf23799d27f3344de02c93ccf46999d6d333894e66d28ccd4699998b33331a606c94cba12980d8d32e44a666094c9c23997e272b981a65c494cbe23997d27332f1e665ca5ccb12b98b0d731416d72c25ae485b98909f32d5e662db6ae4b599880daba21a57202cc042317100fb32a986644a8cca25198f2a3326946640a2cc7151995adf3295b664e36cc926f70d0df30c17e6142dae784f5c709683406e64534c78a5d98f4d31e09666412ecc8d7d9908fb30616d71825cc681b98f8df31c955c3037ae704f98c03731a5b6630b4c7795d70b0fab9a1757142ccc5a7998a4d331296662014cc3a719844d330c9c660ca8cc2a619842ab3069a63b52ecc027d93909726e0ae5fd3ec9b02b982037302536601aacbf9555c40b6b8412e5f435ae085b9380772f81ad7002dcbf01b5c48d32fad865f0b0cbca619762fb2f60ee4d40dcbd36397429b2f29465e62ecb915d97829b1b45264d00ccba86d97707b2ec91e39524cba8299740bf2e213d6f025adc83b96f0d6b7016e5cc15cb91619716bab78d665c5a6cb826396f4a72dcd856d42cc9803b96d0372d71e5c243dcb605b96b8a72d4d1659129cb3a477f04672cc51601892cb546d9696dee101be5a01fc9583b967afafded0601498cb346d7070df2ca06e592b4cb25799634b32c716658923cb147d95d0d691212e58415cb002f95f0572bc98e57529cae26395848f2b658e548a3c299279596d32ae94dc0c35ca705b95a0972b2d0e5591bca014395126f0a449e562b7cabd659568db2aa9be4fcb3c2893384e246e041be52c2fcaa02f9530572a55be54636c282359502dee021be5202fca781b94e8cb29a95e53129ca5a4794a2af29254e520a3c269279184bb28e92651815ca3b495b20b728d1756c9aead885d8e64932880a6515a7a3f34d6fe0da910136511afca1a5f94247f28209e5022cc262359408d327ed5e12d1ac9f15d93d29327806e4f5a4ad705b93c8bab5c9756b42ec9db5f6f80bf2740fdbdc36c9b2399392b326e4e56ac24c9c1495aa0d326f195711aec9b1655a90bb26ad5d6f126ad384d8e46b31b48e64d01cc999579324e32625864c53cc18259930292dec1e64bc2cb7a87d92ece325a9864b0aab7a07d5a409b2589b63a92ec959496f30fab461764a936c94a5992805325316568834c9445d5a26baba2975bb836b7686d9278cb24c98e49129c92a5791d4972481ae48815c8e3598bc8d32464b648ebcc916819216c3242d8647924c90d6b9206bb240986479acc8fa5191e8d2b401b647644c8ed6391c4ab2391e567c2dacfc5d90e0772345e6458b4c8895990e29321a0664301dc8614990b0332360ae46815c8c1299170572141ae4642dace84b90a2f32325a6454acc848199182bb22852641c0dc8403b9172db226566420a4c830199160572284a644c15aca05b9150beb2612e451a4ac905b9138b2b28da564434c8902b91105721e0ae4402fac785b58e09721f17563daeac685d90448321c8e64341cc8623990b0732108e641c9cc8303990a4dab289a564d2cc8486d58b0d2b141664222eaca35d5890bb20f175648aeac405d9068bab16d75644aec82b619046cb20496640dafc8134b9018b3200d9640529c80c799007031fe5c63d919b6706b8fe0371fe0ae3f40dc7f47d8fd4c71ea8cdb343e9ed01b6c50d71f60acf640db6206b8fa0967b006e3e92cc7c8293d70331e6d05b0835c7c02b3d60371f80acf540db6006b8d04a719c9463d1199ea01b8fcae31f116e3ee34c7d3498f90931f15f63deb8c79b418f62ab1ed1f63a815c7a81b8f48c71e71663ce36c06a3b8ec25ad781bcf4c0dc06b518084731d64a63c928c789618084c31e05563cab7b5d06f8ee0beaba12cf480dc78e7d8f08fb1da1ad57025c7781b8ee4a31da5863b128c7645d8eb2bb1d65463a8b2b5c87d8e52931b0066398a4c6b0198e92531d20be36815c7493d8da272d6a1f6390acc6d1398d90331d04b639894c7447d8e30b68fa12e39c0dc739296b10fad601b639894c7336d47e0968f80ee37894c729298e52db1c413e3900dc721296ae0db1c64b51f894c7112d8db2531c24b637894c7012d8df2531c31be380b7c6f96d6aa0df1b813e3740dc6f35f6a90bf1b60fe37494b5407d6a70db1b84b636c94c6d1296a40db1b44a636414a3f14d6a30da8f613636414c6b0298d80531ae0a634cb6c6c16d8d70371acd7e3482fc6883f8d468b1aa93e351b8c699298d20531a20a626d21c5fc598be6928ba0ee33c15c685718cfadf1971bdf7e2fa6035d8a34bb0ac9ad56435b4f85b8cd05f0ad1ada7835b4e85b8ce8c319b5be32a37c6446780f8bed3cdb555daec2aa5d8cc8c313490632c15c6502f8c38d310cd4631dacc64a3b69c0d71880ee32017c63a5169b0d718d196316309e88198c44c318694e21519c61d798846827a006620d28c412518c22e2fded06201a8c6102b8c103718298e1fd21c19a3387e6831811e61ed199e701969a0d679a06e1e919c6004b3cc03717e90e2f920c5e2378bf8d3176d562e92ac5f3598bd48f1328cda6035c4c2333cb0371791a61e1a0c38a418b725ad2e1ae2d0159e481b8bc8d3176dc62e938c4bb518776831729062d894c3ca338b96fb1709f62d49cc5bd7d87648316c5f62d4a0c5a57d5086bb13a9761d520c599656960fb0dc8cda542dc5901b86d6831660ae2c40dc5946d8b14af12c8de1b119c5816f8af29ed281b555426c35b418aa6db15d58e2b52ab4406b5540b678c06e2a5b6aaa45d8a86bad0e1ae2b02db4285b6840f715616cf140db4187b8aa076d041ae2a41fc5403b3c40370d4d0e1a1a0c5382b3c30370d28ccf080dc53c698674a314f5e619920c5335d8a58d7144d655203db3f86b8a409714b5ae285aeb3f06b8a06db1495bd3022ec4fb5d67b0df1460ae289a0aa387b6790d71451b6285b7c4f2556780df1400fe27c1dc4f35154609713a0ae2700db3b07b89b0b68a40ee23815c4cc598954f71249e624134b3a07b5440d711a0ad512b6c4c46d88f4da8a20ee23015c4d35d4500731160a625135b3986b44f0771140ae2662cc49a7b8914f2ce21ee26025c4482b8976c31100ae25e30c4382b8960371291a6256b6c49c6d894af31271c624a2ec48b5d8916c2fdc8ce24234b3707b5420d6a8216e23c25aa005b88eb031151a6236b6c44c6d5426daa7c1b6232bcc4585988aafb1131d622232c4396584805f0800ae0fc2dc1fa6984705b07c0a62162cc43361886ad71091761612ec42c698858d3108dc60f4159e081b8802c31064f62081d9e001b7ef8baffe97620415c4036187f0370fcdc614c96a2703b83c05677c06e1ea3cc3ea5b87c4b2cd21ee1ec2dc1d82b3bd0370ba9ee19135c2e24b53a0f6cd01ad4e425a2683b83a0570f514e1a9a9c3435187868b0c696e1c522c3714585225acce16d1301dc2302f83905677806e1e5bec3c46d8776df0c49be1cd2dc3695587627b0a04b599837a9c04f87507677606e1d338c39b5184f25b0084a6114159dd01b8616fb0e49f61389cc38c6d8704df09c4b599437a9b84f86f0570dd1b61b5aac3026f6640dea6c13e11017c3601b86b6c309a4b606c94c3556986aaf30d2d661a62cc3445984c25b0ce0ecee00dc3446984b25b0cc0ecedc0dc33d6b8668baa6a17597c36c3245d8638b30b6976196b9c2ec7b8648d70c71a617dbac313558614ab0b4936180aac2512d65e0f6cb61ad1281dc2182b3b60370bf1761792cc2f45985d8bb0b916616d3cc2ed7d85c8fb0b49f54c02da9504b8420570924a616e35c2d34d65a0d6a4a12e15928b2c86b5240970a81ae1642da9184b3b5036a521ed96035a9705b5280968920ae16138a9685b52009676806e15f38a8f84b3b3036ffe9854b02da9384b856adacae1bd55c2da8e84b8550570a95d555d28c2945984c4c30a75be14a36c28b5584b4cb0a0956128b7c2795f8042bb09c55595837c2685f8410370995ae12e2ec2495d84a8bb09259595437a8d05b51909708d5a6122b4c238697f14b308d5f597a3ea9845d8434fb08a9b61092ec22165841252a3017610e2ea8b85d8428baa2c1754542cc20c5d51a4baa281760ea2ec1cc5952e6baa241761022cc1fb5983e0b307b1754b5aea8885d83d8faa58d754402ec1e56f83bacf0751be0e636c1c35550f09b06e9860de309d901b8354bea1a17e0d0179d881b8368e306b1c542c2dc1a57150a0db01b1760212ec06b6183005706606e0c435a8385b8320970109854202da8304b8318c2a10da5421aec181655040bb05e06540c2da81b695020d2c9a1b540d34a808695036baa00175405aea8115d64a0db05e1260aa2ec14c5982e0769f816e0bab5c1445d4fc6bb05a8d53ec2ec1094982c0770560ee0a9b0c14b5182768a8e216e0aa35c14c6982807704c0ee09e34c101496430d704a0ee09e34c1203b81f29303c56609b3ec12d7d8248fb03a5259083ea7a87b6410d70440ed9003dc1183b6408fb046df58fc3ec1156f63e0db03852606c9ca7a04d8214e30409158a42dc1046d81f4dec501be07817c0e82b81c4c30368c606c279d801b816ad302b1660691e9d782b8194730355ae0522ec0ca5d8022bac401adf882dc0b84b3ae0370305b5f88b4c0b9593ad052fc2066059a9c0ab513ac056fc006e05abcc0ac6981447a7560adfd0acbf99497de03701c5e5fc8acbef9498136867540ee03520c0902b3a90367549260489c9d402b8114730005760409cc08a6d7ff6bb0209b60212ec06b417df05701a8ce03c17c0702b3a6037018915ff8acc05b69806472fe04e60151cc069497ef27301ad8601094c0182b3a4037018926032b5bfe95d80b8b30171a6028b4bf49497fc2b3012575fa0a4bff9698082730155f60263ec042617ff4a2fba1ae01c2da7804b3a3036fba5e601cb4bf39498068b300d1b60152ac0215d6190defb606e00cb6bf29697fa2bafb85258603ea7785d80225a9b412ce880db0a86b4e90b69b212ce840db0a06b4d70b69d012ce800da74c694d78b273e065fe42da6b04b39e03700294584835a6a84b801adac221bdfe02da6a04b7fe4669c01ed83c35a7284b39d0370009bdffd2db0706f4df09673806dff49aa6804b4cf0b2ffd165ff12ca6704b7fb056ffd1f538c2da6f04b7fa05673606dff49ca6684b7fc8fa9ba1ad3882da6e04b39a036c181bd3842da6584b7fb8dafcb1a5fea2ea603694dd6bac161f536c2ea650597f9ce2ff0984e640d9cc01b397032fef185fdd309cb01b7f64c6fea985fb5199ca81b7f6ce2fd8d05fd6b0bf6233394036fd68cce480dbf5233391032fe08cd8242d9c801b7ef682fe84b5fcc94bf902b38f03671a06ce300d9c58197f105671406d3082dbf8c6d4c10dafe1165fc236bf7b557ee4dec061bdf7015bf745d6020de98016d2fc25bf42597e6056fdb58dfb1aab0086f4be09efca0ace240dbf5c797ea096fc80ace200dbf4d6f7e88dac001bdf9c2fa5e05b4bb09e97412ce1c0dbf345f7e58bafc915d2f1aeaff86d4b90bafc11653a534beca5b4e84b29701a52dc2cbf1a5f7e24bafc21753a62ea5c45d4e54b296c165f8234bf04697df472fbc4e538d2ebee2397db272966175f7536a602694e24ba9641752c42cbee45d4c06ba960175f6e2ea7095d4af0bafb5a05f6634bcc3817d8252fae0a5e5db8beb12d7d5252fa80b5f4c14bcb2737d24a6fa2945e55b9be80196396e2dd65c5b42c0be79517cf4d2f9c975f34a8be6a697ccac2d36d6de4933bc02637cb4a6f4c545f1dbcbe34897c5912da05ad91c97be4c7b7c88f6da11adf2931b2312d723496d9e52df252fbb72537c82bec8a4bd87093be3b4d7c649eede90df14a7b4c93b64425ed3656da689dbe24797c32c2f84585f12b0be09517c3aeaf855c5f0634bc8b817ba052f804addf5c0bdc8297906eaef8dc5ef416bdc02977b6e2e40d65edc14a51c6977f6c6ef4d85dbd30b4b94b7bf256f780b5ed814bdd8297c0d02f7f5e5ef9c0bbca817a42c2f7b9c5ef2bcbbc2817bb2f2e34505eeababdcd637b8ac2f6f1adeda34bdaa737b4466f1e5d5df8b9b8f94d71a266f4614da581dbbbb6176e4c2f640a5ecc14b8ea5d7b32d2e20575c6ca6bd945b78e2cae38535b9c33bd11517b18f2e529edda931b8ca337a12a2f5a985ec131bd626169b8b2eda9cdebd31bd5a617b1ac2d371c5db131bd72537aa4a2f61a05ebf38bd757976b702e4cde5c61a0bb52817a02c2f5b5d5eb2b8bd5d617aa8d2f529edea139bd3a6b718466f3e545e9934bcf0197a5ad2f3a065b392cbce0197a5ae2ed2d8da5524bcd819768902f488e5e8c1cbcd0197a2aeaf435c5d9d39bd025379f4a2f32065e7ababced615e78f6f391ade6e34bb2a7379a4a6e2e8cde642cb6684d694072f30d95a4ca5b1c13b7976aaf2c57de54abb1b93b7944daf189a5e2d2cbc2a4978a4d2f12965b30adbc212b7934baf2457de0c95bc8b717884b2f20dc5e1d2cbc8e81790ce2f0cd65e3c14bc702978d252f18da5e2dacbc53697896b2f115cde1eb1b92c737864aadcc5cda449db1a12b7856bad9657db94b0bc246d7838d2f04d85b90c0bb226b7634b6d9456dcfc97bc0a5f7802bee7c4bddf5babbe371715682eec9edd852dbad25974e496eda5eda40a5bbdb657776c2edc985d892dba6a4b6c92b6d1e52d8cc9dbbfb5777a6aaeea97ddc92bbb7a5574c496e84925db0afbb495768e296c644ed86c9bb9e92f73724eeffa25d59b4bbf02977dce6ef99c5deebdbbd5797746d6eb8d75d7dadbaab5974a696ed058dde495bbc02d777ad6eb6d75ddb40bbad897746c2e28d05dc530bac2597732e2ee5a25dc5bcbaf3697496b2ee04a5dbebcbb756b76dd02ed9625dadb8bb52717544b2ece585da744bb44717138a2ea6da5d9d3cb46a59766272eca065d822db9d92b7628b6ec91e5d8e34b9d12b762b12e8c925d8739bb057b75f6cae24d05d6136baf26574549ae889258bc9db9c92b736246eb0d2dd74b0babc597416b2eb8995d6d30b6414b68b276c5c4add6ab1bac45f7598aee8314dd61a7babb457564aeeaa9557bd23b8b2337542beea655dd48a7ba894768a27ed124ed8b495b0d127752696ea0545d462dba826962c472e9e535d3636ba646974b8fae90d85d1534ba767374daf6e995e5d2e39ba536574768ae92995d192eba225962b276e704add22b8ba3c6d7466bae8ad6dd11acba13597434a2e851a5d052cba01297414b2e82975d00aeb9ed6b735242e7f5f5cfabcb9d27d73dd12e791c5ce534b9c259734242e779e5cea39b9cc5b7388dae6f5adcd51cb9895d737d12e6cda5cd11cb981797332d2e5e565cda2db9714d735ad6e6917dcc8aeb9694d7308d6e6716dcc894b98e7b730adae5f1b5cb936b9692972c2bee505ada109db9595f7272bee55a05ca738b94581727702e4c985c95a5b9234d722696d024fdc8e44b914797258babaf165c91aeb90a6571e4c2cf85ad9e89db91d637228c2e409559e49db90d815d6912e411e5c7c14b8f57171d05ae380a5c6c14b5f95f6be29ee144adc1094b8ab71709256e064a5bd814b8092971a072dea0a5c6740b8c3616f4052e27205c1d1cb841396f3072e2e065c59acb7e9296f2052e2d165c452cb7e1296f1052e2b58dc51afb8934b7132aee0a4adbec94b780297128b2df24a5bbc14b7c1296ee052dda4e5bdc0cb8716b6bb29ee22965c4014b7682970fd02e1d605c3530b8615170c4d2e16065c2ab9b84d637086aae0a9c580d19b8395561924ae0cd75c162eb5b9557048c6e0714dc0131b812476fd2c6df6585c04a3b2b1277008badfe975aa524b7d1716fe052dfb175bf0aeb7db4d6fa48edf253dbe0a4b7b8196f68a6de458dbc0b0b7a9476f409ede611dae41fb0c0176f28bade2575bc1a6b7794f6b408eddc525bb49cb761396eb47add44f5ba4b6aad1696de292dc6565b74a4b7415d6dc292dce0e5b951cb733696e4472db65e5b68acb7345b6e22d2db2535b96b5b7245f6e12badb0535569b4b702636e36b2db71adb8934b709296e08e6ab5175b6d39b6fa516de6badbad75b71acb6ba476da4e6daa8cdb6eb6b6d46d6d66aadb29b5b6094b6bc716d6702dab175b512eb69a516d24a2da2d65b4630b4db4b6cc4ced9498db1521b67c896d0adad8694db3eb1b64a636c2486d9c555b3a3cb668196cb4b2d991a5b2dc0b64c5b6ca8d2d93625b212cb6434b6c7902d8516db1924b62c696c4492d87a05b0abcb5e3416c049ad83605b013cb3e35b6bf8e2d7f5edafa2eb5ea696bc6a2d720a5af22eb5d25d6bbd02d74945ae5a6b599596a6032d70915add1cb579596b8292d6c4e5ad01cb528196b74e2d52525a8c0cb5b2716b507ad480e5ad138b570496a4072d64d55abda0b59a4b6b2702d620a5ac014b57b716a9252d5c0a5aad19b563456ad49ed56915ab1b8b55a716aa25ad524a5aa016b538296a568ad4c93da95b8b521296a3052d269cd9b519b3b253675486d4558da852bb4024f6986b2ce890da8235aad45b6864d6cfa93da82b0b4fa516856d2cf6d758092eaacc6b69f8b6d38d4da7935b4ea5b65749ed36d65a7130b4dc5969a6b2d37175a69aeb35a4365d486d34d65a663cb3523362a25ad35165a4139b34a3368f4c6cf292d9a119b4d4636998a6d1c94da5d23b39a37667466d2a5158a496b392436986b2ce290da5ebcb33341665482d2c0a5a5634b46a73664466d28065a4e34b31b416914b2c4e4e5a4a30b48b59626252d1f1b5a3a34b31351625272cc2d45a2934b2ea51690ce6d1f5eda3abcb3034168b4bad12965a34b2b1213968c8c2d16d75a29adb44b59623252d06db5a222eb4135d687ae2d0d585a1528b425736836e6d04dc5a06bdb3e45d67a6bad039c59fe30b3cb596808baa915ed9feb5b3f46b6028bacf0d759f740b3e581602ac2cf69859eac0aa3c896798f2cf0d459dd2cb2f941676b02ce71a59d6b6b3946d66f4dace95b59c636b3726d673af2ce52059c638b3868166f902cdd1c59b62cb362596688baccf165989b0b2c25d66bd02cc2e0597540b35573669ac6a751ed9a235b33c696636eacc0dc5999aab2f27b65b4d6cca955990aab2b12d6638bacc55ad9862fb3045d65f072cbd1759762fb2e25d65b8bacb49759693cb2a929659ad6a531ed96235b2ba556568bacaa57595120b2a47164f2d2c98065944b4b2815d64e2b2c96065945aeb29b5764a072c940e594936b28a696504bac9e96d9392cb2682964c4bec9697592894b24b61638502c8f5cd921aab1ba716364e2c72dc5912c4b15149645af6c8f1b5918b6b22e7163d6e2c82d858cd38b225634718d2c78d8590daab19261629292c875e58c540b141496420729eb5ed906b5b2037b6354eac609c58fc1eb1f0396394e2c7b17d8f22db1ed7b63caf2c76d758e9a5b1db4f63a8dac729458e22db1bc596366e2c6ad858d12cb13949634696c4c4f58ce2fb1945b62529ac675ed8cabcb18b656306c2c5c9758bd2db16a5962b496c485258be2db1734f62d696c5855588c9eb15c6d6296b2c4a5858aab9b14c696284aac4e5d5890b8b13b5d6262bac4b5ad891aeb1195d6226e6c445a5884a4b0b9696162b2c435cd85e2eb0a9696142b2c405758562eb0f96961caf6c3c5b5874b4b0815d61cce2c1e56586db1b0494960e2bac1a575820a6b0dd6b6072bac37a25869b4b031796052b2c3516d810a6b0ca396012d2c064e58601cb01169600292c33175830aeb0c45d60b0babfe125849adb07b4b6176d2c2cd65855b4b0a359613d02c255e584530b086814e0912c1f1e583930b069296068d6c031a580934b0612960b052c12d6581d31b0545d6064e6c028cd82634b02a73603466c104a581f3db0356d6058dac089b580e2eb0125d6018bac009757fc14afeb715fe2e2bdf16d3f524aff2395fd272bf80a57ecabafc1635fa25670c0757e531afc3635f74d2bec9657d414afa2735f34c6be255d7d339af93654f927670a07561ca59c201d5f3d12be79c57c9c0aef2535dd6c2bba94d7c6409c18195f08c2bdcd957bd2daeba594f6276bdce05759acaf6a615db6c2baad6574da0a962695274b2bd25c57b5a8af625b5eb4a6bd492d74d19af41615e7032bcc0657940caf4a635e84c2bb494d7900caf3d7d5e68fabca98d76529ae92335e40d2aaa0e578caf9c081d5e22c2bc254578534af00295df042bbe4e4e000e9bf81d5def02bbadc4df80ca76a334f124abb853d76db8aed1615da4f2a949657640caec0195d76966fa074df00e9bd81d5d78e2bac95551c9daeb47d5462766f407549eb8aeaa7157a2d66f007557cafaea2715d48e2ba6dc569014ad18395d2032b949656bc94ae4a595ae252b440a5744b4ae41595ad032b584a568414adf1295c4256b784a570d1cab7139508276ba20a574130aaf25d56329ab9e9c5738b0ae727955c4b2b9a06570895adc9295ab0526ee0757011cae09395aa072b980654189d9bb01d37503ab969b57292eae4a595c8052b8e985718aaab9145373032b8c9b57140cae22695c24b2b520a56a014ab8961371032b891755b9b2ae19655c28b2b851b5705b2ae01655702aa6e40e4dc00cadfb535be2bab785656e4a4ad38195bd2f2b6e5a55b49cad30195bfadab745b56940cadf34d56d4c6b7a94d6d816ade34d5bb4aeb72d256e929adcb5d5b84aeb6e91d6d416adb06d5b50b2b6898d6c129ad61435b34dab649a56c414ad846b56149ab5e5b56b8b4ad68195ac8bab565256a40dad38195ab692b56d756a82bab5847372056b531756a1b0ab50655a769ab4c95d69529a8203b5a1286b4817d68c2ba778175a22d2b4317568014ad014d59f8d2b385e56789cac60195942d2b16065674b6acd15d5932b2b14065664b6ac9169588032b28da56241cac8869589072b3898d66d29acdc6b59a4b2b324a566131acba615964a6b2d1ad655a2acab655944d2b2696564894ac88295904c2b1e9a56392cac682958c4c6b169a56292cac4929588052b0c94d61da5ac2a535876b2b06d8561a3cac2c69584492b06d955f1aeabc34557f4bab00da55edacabbb4157e4b2b0560560538ac0b635804a2b00d3d5fdadabf34b57d4e2aff5855f128abf56157b4a2afad8d5f1adabdb4b57a902af31855e73eabc3615776c2af11ad5de2eabb2695754baae89655cc14abb2515754c2ae89455ccb0ab8a3956e272ac65355c11cab793956b072ae49b5588a6ab8a795704d2ada4a55a814ab094d56e4f2ade9a55b494ab4849568052adcdad5b49eab603d567072ad69a55a894ab4849568052ac013559c1cab1a795664d2ac24a559414ab20295634f2ac49a558494ab002936a0326d206557e40aaea59368032abc59557528aae165367032aa09ad3cc969b301955a8baaacd755252fa7912d544486ab6945539b4a6026955badaa5696d56ab8aaca5154c6da9809a52fd2caacd6d5584beaae96d475259b28193640326c6065559b8aa3a4b53a466a728cd519aca9c3415084d2a0c96552929a9b233555032aa91a4d880caa9c71361032aa519554630a9a941550902a9f18553f3ea6046954d8baa96d74d800ca6056154e4c2a9b9c553138aa5b615346a26be064d780ca99b51532682a9459552640aa44615476b2a919f530234aa045b4bf8b2a8a9852feb0a835655478faa8c99551630aa25795424f2a829a54f814aa1a7953f4d2a7a0a54f014aa1c615428eaa831d550232a9fc5553e8eaa7b1954f230a9125935d032a751754a52ea98a7953b4d2a4296544c149ae0195398b2a5c9a54a12ca8902952d4d2a40965444149ad8195346c2a3c964d680ca99b6152c4d2a4e96544014a9d57d5398faa70d954c9a8a9ba655304b6a5492d4d8b2a8c02d50f052a6a0e4d640ca9a46b51c4b26b00654ce2fa9945d5264baa4a96545c149ab81951b2526ac0654c6baa9845d51a252a5f59d4ba37a96b6f52c69ea569554aa2ca8b029529afaa511f549da5a9325150b69aa4a9f530926a8c9295150526aa065492b7a91d675228dea4319d481b7a8fb5f51e69ea3a955471229aa01951b2daa345a5464aca8a0195188baa1493545cbea8b15d5152b29825354500ca89d675128dea22dbd441a7a87b4d50e8e2a1a904d4c0ca8624150eae2a1b1c543230a85a5b50a05a6a406541414a842695064b2a080a4d440ca84c655086baa0cd6541e32a8336d350032a0b185411aea81969501032a06da54001ca810695000729fe0653f80ca81a69502052a029a540094a7fb574fe6a69f51ad3e635a7bc5f4fd2e29ed17d3f538a7e3694fb0729f4e053e1b0a7ca814f8cfa9eee053d5b0a7b2814f5cfa9e80e53d1a6a79c814f28e29b4564d3c14a6c15934e0529d25a535cac9a68294b80329b25a53b8aea7415934c05296e0653a634a6cc5934b0329a6564d2814a69159349052690065380aca7295934705296c06537cac9a30294d12b268a0a5340aca678594f147298e5e5318aca7693934405296a0653c635a6294d4c42f29865652d00ca5f1794e32d29bc5653bc1c9a18294b30329985652f4a49a10294c02d29ba5752f0a4a711694dc2b2976524d0414a590194f02da97e5a53b0aea5d1493400529620653acb6a709694cb2b295e0653be2ea6d85d4ca0b29721252c01ca773594ed4a69db1ad31e35a762594eb2529cad2d3aab9a74b694e86b29cf9c539930a7245d4e58fa9c8d5538d19a71c5d4c04d29c497538494a7034b33f0329c11f537d30a6f23333e0329891ad2fa3ca6f4594dd4d29b896536c1499e8194d56b667806534da599d81933a0329b49c4ce40ca6cb694d86ba9aed64ce00ca6b6714d5afa9a89853391999b8194d38fa9a4984cd80c99a8194d14ba9a04a533c1499a01933303299d1b533536a5fa694cc4ba9964a5328149990194c990266206532238a63a5333003298894d2f9199978194c64a665c06530d299968194c7af298d1e5314949960194c4ada9871b530934a6082932b0329809a52fd2ca580294be8ba97a9b52f134a5da5d4ba4b29720a4ca80ca5b34b4b86d296ed652d529a5b47d4b44a69668cd2d635a5a45f4b38ba9649752c52ca581294af0529585c51ddb8a559714a78b28ec4ed1d495a533494ae25e95a4ad2bab5a5245d4ad4ba9588e52ad1ea3b93d4aa4a69545c52a1b4a54a534a869294e90d29920a51a3747125e94f1a5289aaa50a5546f27694cd6529523a5212f4a38d29471a5289b8a50a714a025292c8cd255a0a4fa3349e46693a57d270afa4d95f49a2be93292526014a492334996b29331a5261aca4c46949126692e57d25b38a4ab6149427a9264e5249aca488394928b2923175240aea4612b49005291e985238a4a46c6548c4ba91917522d30a45c6148a4ae91295d1f92ca3e24948805290e4e5210aca429394862da9065a5208aca42c5d4836ba9088cd2122ca41a694824b290294520119a4045d47f4ba8fc5651f0a4a3d81947e2528f84a51f496a3e12947b0528f49051ea30a38c594796c28ec9851dd38a3cd6b4708ba8f0d751dd1aa3bb71476ad68df1751d52ea3a3714736c28e75bd1c9b7a38c694718d28e0dc51bd38a3716946d2928dd1a51b919a3745d46d4ba8d91651b1a8a35b4546a29e8d91a51ae34a2e14b46b8d28c29051a5c0a32a814686c28c89851aa3ca33b614634c28d51e5199b0a31261469f028d19f519ebea3347d4614e28cbe051933ea31d7d4628fa8c2d95181a0a3026145f4c28a4985179b0a2ea6145eade8bb5bd16da8a28a5145a4828a0505161a0a2724145768289a905171aaa2cb4545668289e91513120a2e57d44b4828b31a516ebca2d059459afa8af17515a2ca2a35d458ade8af1bd15a36a2ab6f4558ba8a91bd14d2aa2958144f8d28a35e51402ca27d7d44d8ba8991651252ea2756f44d8de8991b512daaa2526f44a8ba8931bd12131a215693ff48275e50511d29a232534456be88895d010939e883d3ad04a87c9c4ff120a1c1693cf2928871e510529a1e9513ce0727f48d4f30a4a218594426a6880d1d0fd23a1e24540346e7f28d50dca69d6135442af2876994fe1209d594143a4c279a5250e4b09e80393cb29285c5a4f28a4a20879440af27ee904fc9189e4959440af27ec904fc5189d51313a96827ea4c4ea0a0a0eb4141d46687f5e50febca1f37343aad287a1a4f6cac9c105943aae28791a4fc91a9e414943c8d2876dccfc51a9d39414292d278e5250ea34a1c8494364a68669450e0b8a1bb694354a68649450ddb4a1a2534314a286d9f50d6bea1a47d4246fa85eda4ea5b2a0e3413b34d285a5950acb0a19d6d4328da862db50c1379ca25b3a94ae8388cd0b0aaa151513b3ac285e9450b8b09d4b7142d4c68589850ad29a152514292de702165094bc9e29494284da84e5b509b40a12d814244c2846d64fc1229e19593ef46a78452508e349f72353ed46a8475e4fb11aa1126137b0b2842945081309bd05941f4c284316d089b8a10d7d4206ca83ed84ec8a4a0f25d41e8de83ad85071b09bb8593760b2836985064b49ba05941a4c2832544dcc249b90593700b283097d05dc0a0bb6541649682d1b50562ea0a243412486822d8504a2da0a4694134928255f5045b2a07341410ae281f18503eb7a0735140e8ba81a97503528a052334096828109050322ea05b5d40b6e281516502a36a04b554074de81095501e2ea032414068c28075a5009349b707936d0d280a9b5010369b606d36eada8025b500ebca01d794028d2802124f8525a0025f3f98b27fed84ffeb59fc45d3e94ba7d09a4fad2d9f3a593fe4be7fa974fa22e9fe3813fab127f69a4f952c9fd5633f98d27e0d8cfddaa9f92553df4967f31a4fe1b89fb3553f14aa7ef5f4fda3e9f9a6b3e44ba7bc92cfd49e9f1a5d3f4f027e6d84fcabe9f8c7d3f0ad67dcd74fc3449f6b793ef6d27d8d64fb6359f7c5b3eecf67db5b4fb2369f126d3dd4927d71a4f71249f535b3e56967d29c4fa1b49f3b593e6ce27cb1f4f91329f1a613e249a7bf1a4f86349f05893dfafa7bcd94f753e9ee25d3dd6ba7b8d74f65219eb9533d64867b6554f6e3e9ed35b3d68b67b31a4f61249eb8493d6afa7a6d04ecd349ead713d48c6767174da82e9e9b513d38ba7a4974da02e9e925136709279ad64d90349b18593cd6ba7a2174d91ae9e825d3c146679ad64f401c9e03513bf48677c8ccf3cb89e64793cd8b277a8ccf382c9e6c633cc8a678694cf25239de2333c828a7979c4f28b09e4d7d3bb6827911b4ee5199e396f3c68ba788d74d882e9e2d733c46e27871a4ee1a89e1d793b7682784964f09ac9de4593b86c2783174ed12e9ad85d3c18fa780d94ecd349c524b3bf2ca77d5bcef6b39de46d3b76ca776d54ed9379dd25f3b92aa7715acede2e9ac85d3b68ba6ae174d542c9dad673b46de766d6cd50249d936d3b14826a61b4eca389d8c613520ba6a0164e64b49cc1493b02ba732d6ce5c1e9d64593af6c275f5aceae2e9d115d34f0ba7425a4e80ac9a686934c0b275c574eb42e9d0c5d34b0ba69b174e7c2e9d436139d2b268e164eb2349c81493ac8d2756dc4e98bc9c79593a74c27548f4ea49e9d456f39c2ba68c174e9db09d296938e29274c94ce91199d295138d2b2718524e2c269d216d3892d2736574d0c2e9d196d39a2ba70e524d042e9a005933c09273ad2ccfc249d1271339092742da4e81ac99c05939f07273d9c4cdc249cec7d39c4c27368cccf82499a0593898d2737174e692e99e85d3320b2720d64e662c9cc3593970b272d9c4e56b19ca255389466726554cbc269c9479388466722124e42369c7a5738a46e71c554cb4269c6a5938c4927160a4e2a3699586d3898ba71115ce1d2e99505d3858d669e0c4d941e9a70253864ae6dc49cd901e9a682538469e6da49cd8c1e9a60253854e6694094e11ac9c197137c6ba6fa974d24189c1a6337e4a6704554d1c129bd3593764b26f6964d18189c147d3816b26c20f4d14129bfc5d3806ba7019c4dfdb09bf16535f09a6880d4d781c9bdb5937dce26f89c4de4b09b4849376aca6f7584de9329bcb5f3789026a60f4dd52c9bb2593774966860d4dc4149a883d34204a6ef164dd9a59b384934104a6ef1b4dc8949b80293766be6ead3cdd0aa9b985d35007a680094dc8ac9b896d3702b26de5a4dba3c9b6c6936c2926d6524da49d9b423536a27a6d28fcda1309b39493666e26ba4ccd70999ad9333654da6c89a4d8d2c9af95335a2666c4dc4d65209b096d3606c26bedacd61209af13935dade6b959cd6db79ad35f3594ca6b0954d491e9ab96f3562be6aa52cd50a499593f3538e26a44c4d44b69a815934a6b6676124cc41e99d04934769667e124d3d3899c84934e6da69ada4d31ac99c05934b0726955f4d25309a225333609265c0e4cd42c9a40393478fa68c984d0d1999786933e09265a0e4d153699a0593448d6666164cb0269a1c5d3424da682974d012c99e85d3320b2654124cfdb6997a5b33e47667a49ccf22f99db5f33a6ae67297cce12b99ba4f33647e66a8dccd0ab99993733224e6635bccc1ab997b4d32e4ba65a934cb0ab99593732a245dc84ca2e00e97aa4719448541612a2dc0f994b4ea0b699414133c0c9d77193332805664e983b889999312932505664894cc8d2899101b3214ae64094c731a298fa4d31e05663a99cc713198d15a8b603a636934c69ad98ca633182565d1164c5c9598c57b317ad65cf174c203d98b1372e68b1dba4ccbb22f972c5d2eb8b65c91647d5ae98aa5f0942bdfdc53bb7c9b76e13331025e61c0bcc301545a81f315af65c5173b6c9998792ac280d661a0acc51af8f9b4f2f64ae32894cc4caf98915709329dfda4fbb789398885ec270b53b60fa2d00f98867b2e1ad9db2d04c3d3676d13130ecf65c15b30a236986a6cc260da6195acbaa2f96fc5d30b6bd84ed74c29a74ccb4d1f44b984a173b65b876ca62ed96e25bd164c1cb198492f30825660edc3fadad983252e140d516416a7641f45881b3056bd3b4d6cc112b981a533022bd16456cc04ab7f513eed724d160074c012e60e85f2ff0561245acbf8b397e14a8af03a5fa97424ab697e46d29d4c243ad9c7c9ae8e3b432184d643a99cbed2f8f9a5d1c74864d858bf78a597d12f2470d53a612cbe41797c02a8ae03e5e65ccbdc9590dc5f1f16ba5ec97c6352e97aa4eed52665e80acbcdb98825612ee8f238c8cc9aca8976c792f26d93a4da4bc5339782632d84ae5ae94c7151997796f2882b64d454bf749d45601d2d64ae3888ccbb8a57ed93b2ed0953a00ea2ac0f8ca26321b4e653a94cbb13194f2532eb4a65aa91c7351d7f313b2ecaf65d75e47cd2e7f294a9dc0d53ac12cba815974b692e64a65a88dcb9529969a471ee4761204ebbf097974b472e848e5c890cb711f969236fda2965bc51ca1c9f934136efb25dda849a7342592303e8f805d15407cba23497392b2e68da5cb1acb9234968b571ed69a5c697cb3d2a97124f2862be4ce55c23ca7769936ed22665c24bc9142f97002f2df05515207cb7a347f595afdc275c0a1aa7682d4e883a8a803e5bb183fa4b57f213a8a703a4e456bf549d91e85a9c907514c07cb6ca896e3692da2a1c001acb71b496c9512dbada5b51b4b65b66ff86f23b0b580813a7201d90eb831c368638690cab4158f5b5d2c94be58a4bcaf0956ff07b2b705e5580aa2900f96b588dfb1165b01acaac1596212edfa0f65ae1aa71c2595b02f2aa05514607ca7744969c791ea6b2590a2cb1d2d84698b0f82f64c858c230ad60188adf90f580416caa41596b5632d48da5ab1acb4a3490f3631c268659a98c7092187b96afd42965864bcaec956fc06a9c609656a0bcaa01545101f29dd125ab5e4a9c1596a46d2d38d65a51a4b45b98f4b4d2d04e659e9c4b19278c824cfd32f65844bcae8954e287b2b405e54c0aa2840f94ee892c8b1659d214875c18f435d1c168638290c3d8c5931962fd129657c4ab7dc456fb07b23a0d538812cacc1590da7329a4ae30694c9b4ad931152fd027659ba24b309495903b2cb0565940a4b27c696468d2c7b1a58d23422cb57e794b2bd2564721eb0043560005a9c30965620acac015962f8d2c4f0a587a34b0ac687b48d2c18e61171b4b02298f3b6d2bf689d9ed0bb31a095f28d2bd4da3809443d4c6930970fe32b9f9a563b449a7669312b92424701ea7002d45004b2af05513e06caf33e95dd7d2ba8fa52a99c70121762a32ec44624cc594980b0768124df50fe46e1aa6fc2595ca392ae07657006cadfc695b7852b5d1a5696337de46600c6d1e66da566a34ac942958a6d2b04ba37e94497cb945014aecb26655e4acab8916fa08d2adcfe5599f4aaf3b9556752a9afe5515f4a9e3f95347d2a56fe548ddca8daf5d435d2a269e542d0c8713b8f2a5d1bf4861e85fc2fcbb93796f2652ce4bc58c228af7f114efcc2965404fca7c9b767126df30fa53b1eca7a3594e45b1884f630e96c3ccb576493329725d7fe1eb7c83594802f28d05513c07ca76bd94f56b29b8ba3ae9ec7592594b12e9d50f651e0bca301544e81f29dcfa5395f4a6e3e94d27efe129652a4bc622bd8ebc7b29a8be3c8d746192f8eaa4eec82665284aca4c916f887adf00d651c0ac651317651272992525300a4a5f3f94b57f295ade3c6db3b19a094a27d1854d9d8e4c4a4890949b7d2924725225f4a433f947d7edf18f97fb1b27522e8f136d28e4fa3089b47512e6f787d28dade5191bca2db794535ebc96ba512d3a659a68f0a5d0bc2cdbdc1b4a1539941a711be4664b45423b41793825726e4a637a8cc8d82d4df03b2814a64f29423b01744601afeb8b250098c9e1306f487b2880b5fd71c4a1db493fa532774a23788cb7a03547582e88b03650eda4a193993f2532764a11d40ba2280d942f811bb681e54904964b047303b2840565079c46ed1992c15128205e5039f4a033a93fd7d27e8fa444df49c5b4767b66ecc6c9d8cd8477dae8e53451ba686372d049f53f73f26af534d1d9e99c9f12f7a925d1ba4864ba59495cb06f387f2350d57f617a6f42547283b27b05e4f40aa2240d93cd6d278aca4ef1b49d9b693aa6ee7d4b5d9895bb192993a24f1ca46e3728cc970aa92b150de60de46816afe8274de03b27305d11006c9cb387a9d612714a110e06c9c3c0767b72ecc6e1e5490496cb093782a8860364dd9c3b19b08ef35d26d4f9e4a9749b1b992a01b269ad24d69a4410b46f187b26a0d64a606c991b18dc3430894b17f222b7883d5fc05b2520364d35c49a2348dbb42fcb491bc21ac9440d9344692676e64a006c96d3c7e52592664724ca0ec93c0d93267f2636fe4c4df4221367f025d26147a4c08e4954be6f007ebf60de4be0fc9781d92701b25d4c64b898496d298db2332490364b558c9652b92c2552574a64ac9447251b6ef86ebf509e49006c412b892aa53254cfa4a79d494abf928d7d2508fa49ed9c939b18e43471b568649a9fc9312f546a5d24b4953769249291a92496d2482d210e573f7ca67e4948dde0f97e817491d399222529da8b248698c6d1194ed4712466d248494c919b4922a732414a6366d0c6cd218d0241244cfa4879d490abe920c7d23c6d23b8d746c9a192027f23f4bd2fa9746c921919962fc829647c4bc8f73891e25123b2c2362d0c6c5218d0240dfecfa3b6d748e93f91ca5e96e4ba4704bc8dc9591b6712354c64689848cdb19192632314c5d8449b7703791802b22f4d245c57c210a76c106b22d0bd7e416afc4254db03a88303d7e5174899ae84195f2242d645857c208a77de93ad810f64401ac8ac2f91505a9b507510407c8a4af84094ed800d645017c89c2d4da03a88103e44657c200a76bf86b21f0bd36e16c8981d44001f225d0244960488dc0911260d7e0f50fe06c8874091058121f70243cd5c6c1a190ba4d216491f7252c848954d884b2100550f607c87b4490d3792196d242ad648751d90da3920c0764380ac6511c90da6321a4a635e8cc8652b8d7232fb82753600ea1e80f90bb5b2166b234490a6bc2543c81f2184ae32894a6b82d43c01f217af242d1a48552b8d0a329ad0750ee07c85128909a512128b635a91baa5197609249aa09e4255e4845b08d62432108b6412d3a6bda67db94f20027e3f84dbb00934d484d210af2410daa6b9b4907b6720e6ca41ad8481da54d6b4920c4ce35690bed8a58ff93e9a80d134e12482235905c6720669a406d14828b378f1471fe2763f64ca69826904e7b208ada40f1b4819b6902a552044a23fa4eaf9036901c6d2026da4024e2f8c3690067b1ffade3fcdb47f5ae8fd130be20d934a1747f33d8fdc6d1fa4923f25b47e0ae5f086d1f68d631b16c7bda68fb85b1f6ac23dcd247d5308fac6b1ed69a0d853c7d01543b01ebc98ba3d8d741acaf8f9d811f25023d6984636b88f8a7105a2be3e017af242d5e204a87503e3dcda47a92a86996afac2757861eb5cc354cf83a87403e3df1c46422a8f73691ed4e23d2954780af8ee85f1ec0750e607c7af3e8f547d1e96fa3d09fc348bf8ef16afaa2763ce4bb5c83f8ed86abc209533a0ec798178f282a87203e3c89bc344b78f192ed710de3c40bc7841543881ef52ae1e4b584781a88efa711de4c178212a5f6b84b75611dd6a23b89c476d308ed2791d84b23288e4769318eca731d74863548cc651318ec2631d646e3af5f475a3e8eaa7ed6c0fd3a816a66c258ea02b1d34a63a4944744a08e8a58fa94923a006c73d294ea2431a946639c4ea1ac0e8e735c99a0ba39ad64735b479996af312752e61aa5c01d43501f1cd8d23288e44f09489d92911a05623216c731b08e5a6d1194d22744a4460148c824d14a2562724a4729b88e49611170563929e3ca52c8a423914927222c0ec7200d89b1291c76e6386d5c51c9589a9291c48f234e964718ad8a312b134251abe1ec6d0358e285b11505637055c198a575f93713325238914c6c1a98e13471a64b237853c6dca375f1371452562644a470f3f8e157d1c16fe34a9f3af4a18e013b1432562604a35783f8d886f1bf0762280ac6fb398dee711bc8fa376d946e9b18dcb611a44fa33e93c6d8aa8ac92cd5d0fd0ca1aaeec2788982a8630363715fc6debe8d437f1a36fa36c9b41952e8b123d1424722c64f45109c6ae07ebba0be2420fc4481d8da81b1b4aea366d9c6c9b18d8b5719e49d0ca5ac584978ab92d14125625e4a46c2b48c7a691a2471d7650c6b49d8a012b1272523615e46bdb68d73591a14723584ec4fc958931291ab07621e0ac6ba2c8c6a6918c4b227c4ac494945dc06b10e05635b9ec6b2b68c5a6ceba2623575b2ee2368c526d10d4922484a2edc368860291aa8de2464a3558378d484f10b055d28d0442924891128d550fa2120a4675268d415715f2562a44a4699a48d1252eb924de504ec69e318d33591a14c634a91c690a78d1946eb824e3455ac6862e8c6a5ceb726621a0abca8af7729291a00be2400aa1880f8cea7d19f2de33857c174ad8af12b15025233c1bc65c2f5d605ab9f09623e0aa1840f8ceb5d19d69a33455c6723682ec6919c8ba336dc4664b08a712919a71a3329e456d1c8ae1391960f573c1ac4781d8cc01b1978d97591a465e2e8cb16315a25629a4a4655398c4a571884a630457c604ad8bd1571792a60b653bad8938ca262eb524e3231e464cad8b906f1710d632416ae74258c015f1782ae0b252bad0938c8c5318f4a630e91c5fca78bb946eb324e320d74641a68c837cf252d62fc57bc909d4b706b16f0bd75016ae6c254b683a86003e31f5e4639368c6a6918c4b23164ac5b8375d386ab990b63140ac6273f8c467d187afa30c9fbac8998c292ad510fe2d61baff4355cc05b1840563069bbac4996a806f10a0563055fc606be8c047f17f8f9e4adac5f9af8bf34f17d4ca2f898c5ed308bb1551752a1a9e1fa17c358b405f1670b574213ae58254b603e85d0362f59fc5e73e8bc57f177afa2ec9b45d53482b25cd4e0fe2cc1bc594355d005eb950b62e806c5cf3b8b9577171aea2e0dba5b9b58b7b5eba86b62ded3c5b93b8b6a6716c4c62d695aff52985b97716a2dd0be5ac5a4b38b415f1672b62cc55c594a982a94ef2327dd5e49bcaa368b24671638ca0bb17457d3e8af25d1592da2c4594150ae8b086eb940bd0b812c4741542d01b1600922bf174134aa8af46d15e8ba0b4db4575b38ae36505a6ba29c5b456cb282915d15a0dd7221aae402f5c785a85b0750b206c565af8ac35715669e2a45b4540a68ab85eb8e09e2980fc4700d8ab45d1554c229c5740adac8a897d0472722a80ec54c1c88d81b15269a2a291c541ae772b5915069a29c97c53d2b823a5314e49e29a17ae282d5c484eb880962960bc532b68a596cb870da28b16450131735232eae24a295174130aa8a547d1496ca2905925ac354b504b147ade28d59c516368a235513f4ce28695b9a51985b1651422a9d5a493534378a085f140cf627f5b39a1a089f26d13369a264d244f53189e1631272a5e9449c4eda489d04b13969a25691c4e5b689c2571374a626c17a5a42d5c104e96807626b17c4d22b899b5f1326ba25c95c4c52389315713028de9249b5282f89784eb8107e25d1744b52e5c005f12c0562571bc4a934817a4d021491a901ba59c2789482b12805224f5ac49a2e7a42351252b96fa17c4900d891948d450de24406aeb22e88fa5d1212cd0b852c4749588e128b7a0ba23f1b44823488fc5d11e2cd0b64eade42e5bc05911dad9722db4114b25bb86d11c8ba236d5ae292e5bb05d11a8b2232d644602c5d435d1172de22c59c144af79114ab730ba22b59c445a7887a671144ae16859c44caf88915705029e2104fbab0936a206cb7209a223174440b388393ab710ba21f5b2e9e3688726d10d4916e01b443014885a5910a491a821f44241488456d1076d96da1b4412b8882b710ff8c61e498c41923882c591046b22095c440c2f5b585ab6b8ba1e2dc440939880a710fc8f61f51e43e53186a24f0ca46620016a3841787dc6b0ff6ba1da94c3251987f05f0fd0b61f958c3eeb08782630f84ae1e694c34d2587d452fda6b21de94c3dd2387ce8108db161f15ec3debc7e9c890d26ba1eca2c3d49642b08b0f40561e75ac3b9b8868b5d0ed4e21d894c3ca2c87845f0ef8b61ca93c38d2686f82f0dc0561e2dc43c2bd877d790ee6c2190d0c319a0870a690ed4c21d29743812486d82b0ec8f21d6924315a287224cb6a0d61bc0ac3a9af870b5b0e969e18e8dc3a02f5b485a96407e1ce96439814872e7b0e44d96d01bc37415871d6b0e28c61c3174381ae800246ffc4896ce17a58c2586fe7ab6a8da1bc9b43752e5b306d0dcad61b717c369af5b4b5d0d969d2c6d32d942e86ac6ae9c8b61b0d6c35c2f86b05b0d5ac21a6d2c35341869c790d24ca1a29843413c8682530cf8e219d18433ab5866c5ce776956c817c3302786584b0caae61935c4321b98633710c8ada18edb43093686345d0c56be1895cc30eb88612730ba2f21665a42acac86093d0c027217e0ec29c0d85f13d0bd2721780ec2980d85da630ba4a61728cc2d91c85c96d0b22b216a4e42d01d85201b0b82da1625a42c0ac85b86eb600d56be16c28c0d85b45d0af2b96bc17c2840d85ac5d0b16b96ba17c2881d85a56cb608da15c5b4288a45ae06d0a003216695c2c9194af03b0b28b21629a42c12c857928b520d615c0ac2b52b85625295b0b615695c2a9194ad03b0aa8ba152972d3c2f85402b0a76ce14cd8c291a184f26a95b4d214a994275254ad24909b4692ae1a25582485256d0a36d96a49b42891c850938b4d0da1400e427a3584fc6709c4992aa13427ab684ec6d09c4d96981b426e2f84d25d09949a12317c1b5ae74e25d09849e12e9342581584a85b09069212898c252bd847c5d07f6c20d8d7424d2e7f5b4b07e485a461aa128254a983e7cf0361251abfa5b583e2627ce031609174239ae848a7308d4ae120da42312b83da430664661125534803542484a9520751b60b9f340d84836908f4e611c0ec2374684658d08b4d61105c21203584502a7cc0360f4d842263e844263065465a3e1fc21c0d84335b0850b4f9206c2022e84235cd170f52a012c20c1d841683081d02100e0253c2668b07f07b8b60c4d12c0c3d68a86b074054f9006c1fdb883982a7c70360fd1a41f52468987b07c0960e40a9f180d83dd7d07a6c20c8d0c185a07a9a68d120fe0e20a9f140d830345078499a221eb4403583b02a7c40360f35c417da083c27cd0f0fe0ea0a9f0c0d83bc62f538b9ff091bfcd22831a32d0e0dd60017a538254a683a7c2035a231f41d93e83aa5d074ade0e71bc1ca33838c5f0706de0ded7ac05ae83734e94e69a0d2973a72b8836a7106c5020d49841ac1d835352d0c0de0d20a9f040d834470afc115a141ea0f4353df81af336d50781a9ef80d73a34ad070de0ce129ef40d8334590626c20b2963caa3482882af2aada0cd1f4191a9830b5105d4b60ca5941509668287e83a0b60a00a9ef00d83256d0636b20bc9f41613683156f0618ba0c0dbc17da582e25f0574b9e568ec14c9668206eafb0bcf7606c1792982ec5cf2b6c20b4974171b082d2690522520b79fc16ab682cc7cf256b60b094c15d2882b164d030fe0aa1babe43541c05aaf8094f7406c1522e829a610522ba0a317c1422e57cb5cd020f95ee174108bc81e15d03b2b209e4f41389c80981904c4720605641249c80901904d47205856412c9c80881904d4fa05656411c9482282b01903601c0641323782016902f29a0425233f0374a284f01803601a06412d3e82392904a09e03612c11015824c6f0486de08e4f33ec374a204f04607e0340ec1151c81516901b2b20884e405c0c81715d0292b2086534068a467d07d01603208498c1053182012903f4c607c9cc0e921816a3303d4c60789cc0d12181823303b4c60728dc0eabe81cc7d0384fe06e4b40bc9467987f0270b527612c0d81781a82b0348de0669bc0c89667906e93e09e0620ac0c23e81792893f0b527812c0b815816c6f02c4de0564b40849467886f02609e0540bc0a41581425302748604c8cc095318122370248de0469bc08896810928cee0de03813c0801780f82b01e48e03a90c0711b49fa5d01b47a0348e40649e80c138ceb0f926c17405c1e80b0390154d202893404d318092370128de0229bc028b780394f01025e01e4ac0381680682900c6c601698c0291b804a4700848600e8dc018b480294cfa84a59d21ec0102546b02ef8d6a1f188cbe25217ed3490034a5ffc94400eb57f445efd98b9f66d73cd1a680125f0014ba00093b9dd2646a03afff055ffd16bf9da77ec34cffd49dff88fbfec177ebb58fa74859c41eabc435578d6cfd66d9f4c90bfe9297fb250aeb0f59c01aa34c177fd56eff08ddd8b17befdb67dd364fad6b9e64d33cada27fca6ef504bdcca973fe12773a24ccdf0dd5d417a49c2746883aff7055fed17bfbdaf7f6356ec469dfea97bfd12b7a7a4eff347de568db3782f57484e92607dfe40bbe95217d22428d005dfe297be8d2178d9348cf059fccd63fb9317c4242ff04a5fde943fbb3d7f2c6cf876a1fda9b3fadac7f6260cdc0f5fd20ebfae2c7ee358cdb0f55ce1aab982d3dc81afeb8b9fb8d73368357f505e8370952480e9ee00d7f4d6cae78d9fc8db1edc0c7c3242fe66d1f0a90bfa1397f3a70ec54c5d88983ca9197f3468fe54e5f088c9ed80d7ee358cd70f5fc80e9ed40d7c1b50f804a1fc05c3f8c967f102a7b4035fc31b3e09a87f0262f7f485e528cbf7c0d7ef272f7e465dd24b2338173d881afdb8f1fb9163df51966a07afdd0b4f6006beb1257be232ae50f59a61aab902546682efdc8c5fb714bf69ac7dca52fd448df448dbded197e5944ee82599a416a0d81d46602e7af035fb4d63f65317ec260fd348dfaed63e852166787afd6075fa498be81217cf232fd5ce0f5c06bf52be7e9c7cfd28c5f54d73e7da27bd342f79681fa29fbf413e7e7a5ef244b9f3c913f39217bb240fca2c9f9a4b33383f57185e835095f980a9eb40d7e5c6cfca4adf3a8dbdd51966686eae209df9206bf21317ba232ee6259f7d593f1e367de36ccc50f55c01bbf18257e2c5efc48b9f8715beedae66206aadf0bdf8413bf04253d581afc0ae1f7e94330c357df580fbdae5f78dcbeedb866106a833074f5406bee6347b9b52f706a1f6e0a9ea40d7dd360fb9af1ee4d0bdbda07dc258fb6054f5006bee1ac7b8a42add0d4f4e06bdb9207dbe7afb68d95badb3ed5a87b6a50adc0d9f63183eb1ac56788acbf0f5f695c3ecd3865d87efb2095f635bbec2377ca45ee658b9f56d732e83756705efaf09df5c129e980d732d60fad4c19721fab3425792564fac8f9f56d43ea93265c07eacc095ed890bda9207b5a32fa928996c1bbda52865a87cfa8b01f451a3e713d56508acb40f51820ebe4c157d3d6cfa18d9f369ebe613c7cb26ef954d99621eab24377d305af92055f4b5f3e92bc7cd27ecb00fdf4616a3001d7c882af90055f1e0abe8abe7d0c74fa08c9f3ed93e653f7cba7cf9e4c9f3a5932bc3f45f83af8e055f399ebe6eb87cd564f998d9f31183e5dae733a42f96b09f2b1d3e5232733242cae0fd58a1aab102d45f02af93cfdf255d3e46b27c847ef8f8ddf1d1b2b15b656186cf868f5f111abdf22e7c2c5af7b8b1f1adc3dcdb17b8360f614f5ed09abd812f7ab25cf4a2595821eb2b03555f85e8bd075e880bbcf0153d281af8c8b1f1696be292c7c485af4305de760abe1abd7c456af848b9f0edc39c13d7afa5ef554b92461eaaf82f7a102ef3a054f4806be1b3e7c2d7cf848f9f06d93e09b07b3a7ee6f4d5ea69a3e05337c0264f5e4bdea49739b9257bf964cab0fd2441aaaf02f49084af4105de720a9e8c0d7bf56ef7dacdef91bbdee367b9366f6f6c9ef4d5bde5aa7b326ef634cdef097bddd2b7bb254f5d49deea553d2496772928caa0ddee817aaec2745e03af4005de700a9e880d7b9e7af72ad9ee2db3d45367b856af6f8b9edcd33d712f7a412caba0bdeda0e9e840d7b637cf6b6b1ed4d33d913765386ef69075ec35ebda2b573847af678bdecd173d95ba7b2354f2e699eb49739b5267a392cca60f59481aaadc2f45d83af3f054f4006bd8eb67acb6cf624d9ec39f3d82bf7afc7ee6f8d5ebd17bd762e7ae374f5b6c9e5ad33d693e7aca74e6c499e8c4b3d149465187eab40d556417aac02d49004e8ba075e7c0a9e7c0d7ac56ef57acdead1bbd55b77aa35ef536b5ea4d3bd45337a8256f4f4a99441bbd382f55985aab109d55e12a47c1f45c82a79e035e9a9f3d313c7a5828f4aadde93173d21327a396ef462bde8a5732843755705ef3d035e899fbd0f3b7a157ef41adde815b329a3e55a46c91e8b9e58d73cfd3e79f26ce6b4b9e7a4a2ab43679e56ef3bacde751bbce62f79c45cf376dde6cd7aacdae79ab4e91d699558173cce36798b6cf30489e5e902aac3741484a91a074f3a06b9de3879a270f338e1ce9183cc930798c7079c035e615c3cbe3079726ef2d4bd93c1baaa02f79602e79b035e55173cadb0792a5cf2a8d9e55173ca13e79225cf292c954c17a0982579102a799035e50d73c9636793c66f268c9e4b173c91b679235cf230dd5481aaa8c2f55105a825094f3006bc8a3655236caa10d9e424e3c3c0d78705af202d9e1c5a3c340c78b168f1f271e2a5a3c50ac54f06af0c035e3f5abc55ae54e85ef0b075e3d1baa7a3678996cf1d299e16522a7036785018c990dde120ebc70a6784948c980f9e10063c6c2578301af1a4a5e355abc652e78c02af174c5e2c94aa342d78b578f154d1e28962a303578982ac950dde240aaa35ad788a66f104c5e1f163c392c786858a8d4b950c173c31b654626cf0b47150a1b3c281c784a38c930f9e100e3c1d2e783456a820b9e0ae03c11c0781a80efc8b9df7163c09b048c06af02ad5df5173c05ae53d05ef00075dfee03be5b0774948efe6e9dfadc244c3d77e478ef86c9de4d829d84564487a9120d54ea16a43c2577dc68ef76a9dd05232203548704aefc8d5df71a3be9b877b35490d0f5df39f3be2bf77bd7cef68f9deadfbb9ca464387eeed0d54e817a4302577a03eef3075de55bbbc5b764306ea730bdde00fbbbc1d777370eed6c1dd8d03b98a4772938eec0bd4e213bba81d77585ea6f0b54dc13bbaa2e537b5ca6d0b9dd0d629ac3d63706aee9adddd11b3b9d2a772a30c6d0dddcc17bb95a653504eee4701dc6d83a24b4744148797055cb606bb89aa77095c796055cb406ba25ad72c05a795035dc05b3960b474394c794051cae063b75b876a458edf6c5db8d81e4c1572b01aedfcf5da75b3b79b675416ceddadddb95abb4a2e76db5eeda479d4e573b649e63186ea680bcf240aba98b4752958c620f54cc1aa9942d3c882ae55035db05731843576b85e790055ca806ba9a2e63006aa640bddac13b948253c781aa66ad9d485b3948ac3c7028e51031daadc1e341572801aec96c1d7ed0ba7cac53008ac5d0f54be169e301572781aed48d1d7cd0b9e8a462e06a78b055c9c06bb5234769b72ed26e0f140ab9340d75ec50ed1479da08e3b0cbc73c958ecf279d8a4e3b381d3c482ae4c035d7ad0bb351e76613cec4271d960f9e201576537ceaa2f9d3c5b39e0ac764d6eec86ddd64d7bb1d1e74e95cec62798b61ba9782f3c382aec54c5d88983b0d2975e2327850358b41eb164353c202ae4a035d841b9e0c1572481ac580ddc8e129e080d62d57ce472b0f020a39180c75dc54ec1471d524e3b001d3c002ae45035d385a2970353bf82ae44035d6ed439dcac3bf02ae43035d835abae92274d95ce762994b617bb033d52e46ce9a2d9cea573908a452d06cc520f58a21a9df41572081aeb16a1ce85639cca43be02ae40035ce45331403771f01ac528f9ce25738fca462787c77b051c7a063afeb675f568ebb8e1d6ae23ae5bc75a36ceb36d1d5c8e3a60b6732158e6a271d7f5fbafabe75ec64eb86f9d5a8e3af0b6730968e962b9cd24e31383f52a85eeac074ef40ab8f00d75de7aeb7691d74923a54b6734138eb1691d28523ad6bd75cd6aeb88b9d6edc3a4cae62687ac4c0d4ef20ab8ec0d75b67eeb5cf9d695fbacebe759364eb16c1d605b3994b474895ce5f2918961fbabc3752986aa520bd4a2169de01571d01aeaeaddd5b173a40ae62506ea500bdc7006bab2b6626c7ca538d9d1e5b3978ac71c948c490f949e1b3aa529755d70eaa4a5d535aba712e73ba4ce42055d44d6ba651b62407ac470d5d1c16a8c4253bb81ae9f695d308da8d83d62306aa3f0b546a129dd80d754272ea74e147c16a8b8253ba81aea66d1d4ad631103d51e86aa2d0b5d480e9dd00d751e70ea2af9d4298ba813074ba32c430fdd1816a8b0253b981ae9f8f9d3c98ba753074b232c420fd47416a8d0253b901ae95689d389a3a6c9451c86aa290b5d340a9dc40d74a344e7449987e1bb8fc1574ce7ee98afdd2f1b39863474b45ce956e9d28d83a4d3e74926ce654d1d22973a409461f07ee8a0dd46e1aa8c82f51385ae8f054ee006b1233e74757ce8d6cdd18d6ba2d31745236e7a6b1cd490b9911951287ac3d0d4ede06ba262c744358e870b4edc06ba1230743272e854e1ce090b98d193b681ae84af18721eba0c253b601ae82ce1d0298ba0130737a42e62464ed606b9feb173f256e7d4a9cc28cb0e03748185aa2109d2000e9da80d73e478e60465cf6129da40d3b401a767035cf51b39e52b73c252e6e46dcd28cb0dc3747f85aa1f09d2040e9d980d734350e774b1cec4a39d4153b281ae744b1ce69239c89473882a764035ce15f39beb673746ce6d4f9cd89b30d03f50e06e91e0b51fc12b9ac153b181ae6aaddcd31739a1b2733a6ee664bdcca9730cc3750d85ee39055cc95bb98e3773145ee618b9cc115b97d2e61906ea1a0bdcb813b978153b101ae5d4a523c90b9711972847ae568d5c9f17b93a2d722b62e354f5c6e9ab8cd2f51fa5ce2d49d42e17396e2d72d458e594b5cb096395c2c72857ae56ad5c9b1738b13d71925ea3e4b942c1739563672a468e314dd47a9b394d25729248a150d9ca21239433e727d7ee4eaf9c9b1f3931b371e342e364fdc569aa40d34725a64e2f4bd4749738a925481248a120b9c951f39263c72424ae47491c8c1239173d72236ce436b94729b39091c50886ce416f9c80d738fd1c71f138e3d071c795b38edbe71d36ca374d9c728e38e09c50706ce35af5c6f5ab8b23d71b45ee2e4b9c529328342e71ae7ce34cedc675fb8ca3f718c76e2b8d5c6119b8be2f71727ce28499c5b9fb8b2be715d6ce2a8d9c529f38a13650606cd402e59224eb832b970ed70e1e6e1bb69cb89d2b713252d6a4759d44eb24097705c62dda4c5c4a93b8912371194ee2228d91e4bb1a893710a52d6947daaedc34fcb964693ac68265aae98b4f8b171012ee1f24dc3d163875ac633926c6624dc1b5cb876b870e562dd94e5c3695b8692969e972e192bdc3055b19493698470e17485a785c3858af70a956d2529db82dc318c99702b4add84cdb8098b4ecb369194acdb27d8c449b815a76eba56dbf4a5a7455b850a766d13ec6124dc269cb849386ff252dd6505c049ab7f5316e9252deb2d5bca58b844ad66b13ac8c25d8be49b8223d703478e106b9c029ab7f131707a5edb64a5aec93b581196f516ade42c5c1c57b488a766a93ac8b25dc0f1ab8362f70635ee0b6b9c1497b6d5296baa4ed6247dc1257b484a766c93ec8a25d8bc49b8162c6eaa76dbe4e5bf699b7e9316afa32de92d5bc658b3509d704562e07ac1b7a98b7e52b6f9252d734959c056b788ab69014acd32759124bb17493702c62e068a539ad636f12970024edf848dbd053b784a366913ac8825d8b849b815ac66e16acd7295c09a1380f40701584e01b01c011e37fcb06ff688dfdd09bf9a037ef396fd670c03b15bf35eb7e2bc4e2c88dd4709b76e0b6e9c06b935cd5e685beea2b749426db280df64f5abc90a158c56f0162cce295bea4ab7d0166f9828bffaf5be55aa7563d6e9b74db96e1ae2d737c53d6daa70df04d5aa297b5b12769c976c5b265bde0b37b8146f6e84decd01bd76137aac06f4d70de88f1b68a0b5f93d6f3a62de64c1aba8cb77ca86f2e84de4d01bc79c2fe6c56f157ade1af1b66e0b781b16ae342ddf4d1a3e973335246ef018ddd4c58b449b6c92962c926ddc4858f24eb718956edc5adda8b199853b1e09d69c162c77275b8a4ab55db863b13adc4255bb31b3741366e4a58d1e2ddbb11b375e346e7a6cd1d2ddb864ab75b416eae72dd46c9ba6d83729346e9264dd14b5b9c963731256e4248d3730599652b1d49d6e112adc725dba316b5eeb96e8372dcf6c5b94d6b739a569b172dcd2ad9944fb1d09562b926dcc8d9ac91cb72e316e545cdc96e1b90d73470af6e3b88d7d6f1b8d5eb716b56e247adc38c5b8517b4d4b862b124dbd8bdb7916b6b52f6d024ed97499a3657b324a763993ac5526db1e4bb624936e0b70dc08d9b7f1a36b13768d16ed8e25db7d9cb6f6bd6de578dbb6cdb74d936e5b06adb42d59681b709bb679356caa68db74cdb6c9936d5306d5a5eda74b9b5496b6992c6ce24ed9b495b289236d0b76d9966d192bd99053b31ca563913ac5426db1a4bb620936d9478db1495b60923630976d7e7adaecf1b5b5eb6b2396cf46adab8bdb5516b561a26cca4cd9348993a51b1c49d6c592ad87245b52d7b655ad6d4356da769db4cd2b0b92b5e8252d5a46db4a57b690ab68c14ecc627d9384db1c095629926da34b9b44963684946d067ad9fae5b3d5b3676b36ce46ed9b8d9b34d5355da86cca6cd002cdb3055b1bc9d6c512ad97ad5b2d18b6562e6ca35c9fd48d3f491260d214c1240d936d9b249b3645346c8128d8fcf5b1d5cb636b76c6566d836f9b169b36292e6c3120d89cf5b115bb61db66c3238d852d9b0857360c976bfc5cd826b9a2e57b606b96c0570d7f6e1afc57b30cad66113ad7d25daf8d6b3049f6bbc6ad7b8bd79916b5e9af6bcb5ad7469daf057b434a766013ed77ac1ae6d2b2fc9f6bb682d75d01ae9602f0e446b9c78d724c9ae29832e4b565c13ad704f1ada972f411c6b5828bd04c58a449b5c129628926d6f8e5add1c35b5396b6246d50485aac8cb2d89d61fa32c50249ad658b5549b65a83ec9806d89e05b5a9ac6b495ad678c1a1457b5a22e68495ed67ad5acd17b5962e6b0b5ed6469d2ead2b420af6b194eca027dac5a03586406b0572d5fac5ab6dcb565b86af356d5d2bdab855b414a7627136d4d255a944a3510146add6cd5a6d9aa49b260d1c6a3928d43051ab3173561af6aba3c9824719fa55b52c956a3128d42051aacd635411c6a2928d55071a820a260d314c1260c4d24d89849b552b96a9d70d524e5aa295b541296a795ed4e2ada0653b12c936a6c5cd4c6e1a969c30cd1967e154c4a249a94d33525316a4246d472c5a8c583514a3650926d44699a8658b508b06a0946d0209d9f411b1240b6a0372d386c5a7edcb4f9b869ec6cd3c491a685b34b4ac698148d3b8d9a751a34ccb6696158d37705a72d8b4b8b4695948d38cf5a6f5bb4d9b669aa38d322d9a545734d1b9699b62d2e6b5a649cb4c529672472d308e1a5f18b4ba2e696b70d2c6c1a56d734a939694a46d28485a4ed6b42d1f692362d266b5a0c8db381ad69034ad1b4c5a2a94b4291f68f282d144c5a4ad734933866e46ad236b1a3a9db46939689a62d22d05a43a034823c68ca82d124a5a0a8cb47cb268f482d1d8e5a3893346ebd68d472d198bda3097345db9661b5ad164996075eb456b568a476d138c5a2517b431ae682344d114f5a209ab43d2768724cd0dd01972d6b43128685e84afcb15a155eb42642684480d078c1a0da034162e682360d034b9a040a33d4ac680948ced0319fb153401af67c178cf42b99de5633fc9e67f138cec0319fb2033f11c678958cfb2719f40e33ac0c67ca62cf84a59ef1cb3da3867ab70cf44e59e691b3c921678a32cf06c59de98b3b91b676b62cec4c59d68db3a9ac666282cad4859d31cb3822e669b5ccd26b199298b2fd2f65a246cac4858dc4b3345b6659a52ce88b997c97b376b2673c6ccd06d997a9bb2c92967345ece58b99b0d7b391a765e25ecb74ad9c693b2952164fa3ece28d999edb32c529670d70aeb8f59c11ab371b1661a6acdf4a59bc9432e52766ed80cb04a59b95b335e3666db6ccda6d19b3a033624066bb70cc850595690b35abb66ad72cd4ac55cb1eb34e35669468cd16ed9a0dcb33db1665a76cc74e59849ab3392b65c24ecaf46d9548cb334aa63692ccccd059971b32a5a866526cc6c2719939eb32237663c6cca86a198c9b329528635938cc58e59891c330e2e66135ccc1d09981a02b3ec565fd7acbe90997b20b2f24065dc62cba8c19731732e1ae65bd80ca76a196c9232d41456568acb4cf59676132cac0658d70cb0ac995f1b32b936560d7acadaed9595aa48e3d655c5ecaa8b9952dd32a1b8653b54c9e69994c9eb2953865226aca34bd9449730d12765092cca0b0193f2032792064eb6ec9c6d992c5b326c9e64d138c940319324e32601c649818c974c592c9cb2552964a262c9348d924e03215b8648a80c794e192116b23e2c63c2809188d591317b2222d642364c7f6c18ee9931cd3063714cc8e701906dc32354063b270913d11919a1322f41645680a76b159135eb222bc486c88c827098fce0321db2643360c755098e4a031b4a4642d7ac84ad59071eb20a2f640b5cc806998ff5ab1fa2f63eb5ec7c6b98f6d3b1e9a663cd7ac78ae58ef5ab1da3d63ac5ec744b98d85331ceb563945ec714bd8e09731bd2763594ca6baf58dd5ab1b5ae636174c6b2e18cf20b1aa2c634958c5d8bd8b916b155b162315cc3d2998cd1c31a1c0633e82c66b118cb1b3114b6632148c637018c51b31863462216cc602918bfa1317b4053058ac5daf58b95e3151c162db60c4e6858705a3108ae61b948c5a9118b31e3160a462bb6cc564718825b30d8ae62ae7ac54add8a6db3100b661a95cc527118a2de31411c61f938c4f07189d5b3135c4626378c4b6d98948e30f8b6619158c332718920e3122bd623d6aa368f588d1ab115bb622362c436bd870d6b109a7620a76c404e587e94b0f91b512d7ac3dad58791db0ee3961d470c398c58711730ddae61b276c354e586891b0cd21619232c1a8d0ec2073066355f0368bea4d586293b0c12654013a7600398565ca9f49d61792ac058bd796d730b92f5e625cc2d49d8589329f09d615b72a7b4792335a30a9313af81cc294c53b91ab0a135613a68a6826584c0b3094143af01cc186b584899b08d31611166b492b55d04fa99c933ae81cc186bd232d6b0852b610252c1f2bd83c55ab9c9f53312675c03982ed3a769a55eba42b4829d09452ab989f53292675b03982cdbb0752160dd88c18ad18269cb070b55a315a75a0398315cb06eb160d370c194e582495b03d2957815ac092ad4f24ba98c933ac81cc0e4c5830da305dac5a196ac16274eb0073057c060a170c13f09825a32f71b15e335cc114d57529a2f71315e425cc082e56825ab040953ab81cc0fcf981d9d2fc1ba5e2b5cbbd6997609baf29365d326abc94d181a97af1d2e5eca4eb632ed62658a988993ab01cc0cf018169cb029385eda52c09d19810dcaf69b154716875503180e4eb01db5603242c054e580695affd295e1a4aaeb2b57f255ab949d53b12ea6024d80495afe0ab42494aae42754ea4ba97c933aa01cbfc2bd7ee55b010b8601e8cc02b197aad8af09ac5d926cc014d57509a30012d5cda58bf62e50905aab8ca53a981cbffcf97fc9baf29365fea6abc94d173096af112c52f1327520397f8d42fed395fd270bd44a578292aeed195fa960bf9d197f1632fde305fb372bd36c5774d0afd53c571248a942d951a5a2fd00c5f9b5aae127d36f1a2fc9b45f8b5874f0397e0dc2f9d3c5f7268b3d2d57cc4aaf94143a701cbe76d57ded9afb9ad5dca36bed2cd67856ab789f54f936a5d24ce9a072fb1af4d735abeb6ad7d495af41295dc236be92bd7d055ab749f54f136a5c24d7cf1b26ba345e9262b3b2dce98072f9a3752d924be56bd350d6af911f5f1a36bd12a576e4dace82f56e03ea9c06d7c40baf841352d016be04e15b64faf762e5e536cbc96d17bcd72ca8b757f95e74b0397959c2ea6b25e4d60ad82d55fc53af7f3a5ef670bdd6c15ac5eac9cad56a93a74a0397b8d9af6cb75ed166ad429d4b24daf60953a481c9198d17b291aebd2159216aad3274e90072f6235522232a582497af1a2f59245eab66bb66857a85baf4cb356914ead12954ae4daf49ae5e7a78bd04717a20e2f41315e7a52a5624d79c55af34954bf45c9e248d2f490ab409d5e6a5cbccae1786d2af2d3856793ebca6d9792da2f11ac59116e7470397919d2f1f385e3274bc54e164256abf4a53a301cb9bac9789582f0e3e5e1264bc12dd59a5aac80a756613a7450395964faf024058f16a74303977f1c2bf0af41e96a74203977cdba5cdb558e96e83c2d55564f9d040e4b934aaaa27d77d202ef5385d9a78bbc4d1738962e18955c2128b750517529a2e8d2e5cd258b1a2d570a4aae0c945ba0287400397649b2ea1345cda58aa62957044a2dcc1439f81cbb66a576a97aeb12d5cfa4abbb2dd77459ac64af41d15aa5526d7284bae38965c0928b7a0596e40a1cf80e5dcb7cbb86f17629f2e9d3c5cca68b7d25176e0e2dc0145d7278b974d175e8e2df0945b7828bb6ad97449b25e91c5bd928b6e05176b172c48b15c912ab8b2516e20a1cf40e5da676bb3ae9752d6aec9a75d8a76bb04cd75e98aeb9295b0976bad2cd62e56ac44a957d14eaa527d4a8499cf00e5d645cbab2cd7224aae28945d5566ba96bd232d6aea1a75d3a66ba64ad2f494ad80b35d295eba42ad5f253aa909f529926b9f8b17204aae24945bc82873b039746d7a5b9ad5cdb4aba24a57425bae80b358b15e8382b55f052aa8c9f52912673a03973f1b2e78b3588156b8f2557104a2de01439c81cb9dacd73919ae6daf5cd34eb994cd73095ae5d235af966b962bd72a55ac54a7587946aa227d4a2499ce00e5ca56cb938e17249f2e453c5c826cb8f4d161c5d1cdc245bb82873603171d172e35b35c6362b8b2d97145a2e24ae5c4158b870796ec062e1b3b5c2c6e96b8d54368cad78ba586964a5024970959ae0daf4b4b5ab8269d702d32e01335bfa56b7e4a56fa59adf0ab5bd952aae24d6f5172dc4b65bc95cb782b1614199cdc1d5bb81ab760316eb59add1af5b9b4eb726996e297adc5275b8166b6f2ad6dc54ad703358a05eb090ad5ee13aa841f5b682ea4f02d6d8d6adadb45b526ab694d16d093ad9d265b302cb650516c9202d8db95a8978b5a2d169c062d40ae5b1138b616f96c0de2d7db45af238b572f96a45e2d749c5ae038b4d0316a2daad6db35ad35ab594cd6b098ad5d1b5ab35e95b6b56aad5ad512b5a9a52b5246d6a31b256e345a8262b4f48569cd7a55dad5a6a36b4c27d6955a2d2db55a2b5ab394e56955cabc1ad59c256b344a563c8faccd315a1c6ab496d1690d62cc9395a146ab476d5688da2cdd3959f45cb056d9608da2cfdae582e70b314c568d9dad16bb547564b44ac5609582d0dbb5a1356b3d4ed68299acd92b598252b2149d6348dacbd315a0674b3fce167cd82cb931593a5ab204956328cacf63559e268b3b4996740a2ce7c259c68cb378e566d1aac99b4594268b354996699f2ccf3a599476b318dd6611aacbe3159745eb296d964ada2c7dae58c344a454dd6049b28e135580a68b2d4bd646972cb127595a4cb02ce1654dcaca530594562b01ac15b0d6ac9da7593254b254a1648932c8f38591372b216b5640d2ac7d3058f68cb1d9016391d2c6e3858d46ab198b9630dc2c5d3458b25cb154b16280a2c4db158937ab116f1620daac3db458723cb0d47160c572c309e585938b0a0796120e246634584246b0748560c8dabadad581a52afc47d60adb2c11b457f25aafd494e4c062c0f3e57db44b024d96029a2c0126392818aff6e55acdaabf9ad392018acd6b55fad39c8c0c57e68c7220315f6dc2be93657ca68af84b15ee0a1c840c57b482af59015e11a2b6d35561242a6c258e40062bd239579c70aeb8b95cad72b3d2f565246ac14854d64b2b012138f818ae46b157e90abb6b857947caf18f159294abc2be577a62aee4c15b096ab5d3d564252a982695db5d2b1d2957624ea972695528faa9d1b575d7caea4c55d2982b592f566a4aabe484e3c062ba1be573b78ae66d0e3a062b513155ea4271c030e36062b493155e242aa64655cb5f2b923e571a66ad54bd5a294ab312555da32ae22c95c3a02b824156fc8071a031574d42b793e56ea78adc050e32062b6f4656d472ad98e15b11a2b5e3156b45cad56b8e30062b523d55cb50ad3490e2e062b4a37568c6cacb6d9570d42b4124567e8cace8e159b162b31ac565a60acaf19593612b22ba563d70ac64f958a9e2b1134561828ac2cfd5839f2b033b55fd7eabe8fd57b1ba48a3555e45eabb8b9574dd2ae5b255c360aa869956e9faad93755aa6cab44d55669a2ac92f558a5cab04b555e9628712755712ca6a25155a0b2ab01438b018aabb015555c2aa63855424071503154f5c2a9a36552a7caa44f15469b2a893455082871403152a5e2a80b4544018a8e2d150e062a50b6546968a8603153edf2a79bc54997ca8c2f153a4e2a701c542818a902f15364e2a100c54496ca9a2795324e2a0c0c54c466a978c5504062a5b3b54ad74a8e6b5528d3aa4d3b549266a914c552094aa3eb354735e9196b551ad3aa3133545a56a8a4a551294aa22b3543b5ea8669d50a99aa112b541a52a820794f31aaa05c0540280a6c2992271ea9da2f53fb74a7e6e14fa9d29f13853d974a6b2992251aa9d62d489e88a7a7014f3a329e1ba53bb70a76d194eb6329d1ba539b70a716814e4d329c62e53836ca6f6d14dcd729a89c536838a6ccfd4d79f29a920531c6aa4d2d1460562898a6389828a190314c117a8d8ae51294ca4c2f14d25a28bcac389028a180314bf16a8fcb451a95871105142e0629a1c051f168a2e2b0e200a28580c533c7ca668f14cb1a292cbe51e978a2d2d14c8521c3c1450a818a63d194c4dc2965b1512178a492d1456562880a4387028a140314905e28a8b453094870d0514260629834652fd8ca5e6e14aed8a955a1510978a472d94745a28d0ac50f94870c051424062975be52e378a5b47148c5f28e4bc514968a5a070e160a28440c52cd7aa584714865e28a0b450f15ca44270e140a28400c52bd6ea566f94665b2874ae507818a55ad94a8df294dbc52936ca516d14a08e2908be51b978a322d944e5a2868ac50d938a4f070e120a28380c527676a4daf94995d292dbb51236aa4a6cd492d6a921a9523b4ea464ed48a99a91131521a52a4246d4835ba902b351fc6ea3e6dd47ad9a8f1af481b5aa3b6ad474d3a8e53351c256a3746d46d5f28d63e510b6aa3469546694a8c91b384018a31add4611ba8be3351736ea2d6cd458d7a8ada7515346a294cd45091a89d1b383818a26cfd44b9f289236481c68a238cd44518a8862e51036c8ff6d143ed728793350ea62a1c48d43690a86919383018a19add43159a85e3750b36ea156cd428d7a84dab50934ea114cd42095a83d29507236a0d2dd4184fa82d2c505028a094c541095a81d294c7a329f4ad939f1b2661ac50326ea054d935896a6652c4f9c5c9ce6b940897a6ad2549914aa0325d39ad22801294fe25091825d3ee5ca4549d50112a9f62c54024ba802b54ec45e9cc8b9346d725d1a64ffa5e9fe4b93fa93a5d52648a13a9092653f916a75da74e5b4c9fb49d3f48fa550a749293e9f925d3f049a7ddb94fb3709198d1394d627d6b84fa2729f34e13e494a7cabe4ce25a9964b13e29ca7c1384f52529ef2e13dc98a7b53048992e9e94c53c894a448974f66709eb2c13d59f27a73a4d0b5c9e84fd3ce97a6512e4ef1629e625d3ca4aa792b74eec6e9b26c9340d725c5a64f1a6e97b4bd344972789274b924c9622cd2104ca787384f02629df4c13bcd8a771394eea529dcad93ad1b276d364cca589da6b12331a276a2c4e8b589532b53b5172745ae4ec95e8372952484ea761394eba709d54a53ac9ca745ac4ead7c9d44b532c96266d254e9a729d08f13a3162749ac4e3a6298d46533e92a548a548792e9d18c53a114a735ac4d8a529c648d06c4ea438974e7a729ce4e139ad62731314e5a609c548d21a4ba729ac4e4e709c82c138f9d271abe4e2c7c99d6b9318d0a7113f4e1a5e96d4b938490a7052041a94a9c025d37e4aa6fb384dea629bc4c13168ca629a14dd9489ba8b9366d72544af4dcd729b8ae136edc26de2e4db35c9502bd36b5ca6d2b84d9b708332753631a26bd2c4d512a9a9051364d826b9344d40289b1af1312d0a619a04d82589ad49134e0a26ba344d835898848535f5aa6ba2e4d6b5c9ac48d35691260d214c12409aacf53535aa6a22e4d3b5c9a64bd30e50a53c2f4d282e99f6b13495c268d384d145c99e6b929857a652b24d15609a14c93409825b6b24cfc7c99e6a133a992671234bd24299b48d30a8ca610a14cd02e9978d932adb24aca54ccc709984e132f1c265a304cac709944b93224aa64d2e49494a9902553291b2466344ca45c9936b93245ba4a0a54c8d6c9908d931f1626392c4bea5c91c29531b59a625b34c336498c6ad30293a584b34c595e98a2ad29653a41c9b4bb92e989ad9310db25f1364c1a3898707130d1726091c4c2b5897a4713080e260d314c126090624d3031725d8954c056697f6bd2fcd6a5f5a74be26697b4ad2f494a580b34bc95e9782ad29253a46c9f482926977ad92ec9b25ce364b836c96f48105252a4689d4bac709744e12e71c25ca304b8a609708e12df1825b92e4b592a9692512da972098a54b512a9682512dd1b2466344b745c96d6d92dad725b0b741294a96bad92d51b2514b24b4c5c9686b92ce95a59a2e4b2d709644d92c6962589b14ad9689570312c2d0a578ac4ad1489560312c35b2581b64ae96c95f2712b71a2579ac4aea4295c4a52b7172569ae4aca469584852af172559ae4aa95e9526b12a89c254db44a947c94b4652a3202541c04a782894a6a129c962535244a647094b8b9294d825252e4a116893a2b12904e24e00c49e95c9392b128e4f25189c49b81894547127e5a24f0ac4a213893603128694a509214a0a4694048527e8da4f92949ea4293c46527691a4e91b49ca3293848d26e90a4d91b49aa629344c12671c24c9384982429318c125e90a4b921494a32930af925f5b24ba3649535892d4dd2589b24052d48ea5892bae123b1424a920494c6c9284d92331a249d314932609254e124690a489214923689214852388ca48ebe49156c9218d92409ba47d3648f25a91d4b11fc92a4723648da6c91aae12331a244ec448c578912ad921f1b243a34489d7a918ad521b17245dba48b3709154e92289c244f3e48957e9116c9220d8243ebf48757c90d8f9218d9242da0485c5c90a6b9212dc2421b04819688ff29120ed0a400b4481148907ad920cdf2415b648216c8fd2b12071a2401b44822429038b9204d724052348045c8ff6b91fc91a3f51947c4588fc6c11f95aa3de2e47db5c8fa7011ecd923d5b047616a8ce2951f2dc23d1b2477b608d32d51b656a334a547c4688f36a91d657a330a547c4688f76e11e4d523a8af47b67e8f5cf91e95fa3cebe47947c8f16fd1c05fa39cb746d15e8cb2951e04fa3beb747736e8edf051d9a323aec647548c8e96e91d0dc239db24723408e64e91ca9c2390af46c14e8e22711c657a35ca747134c8df6c11c3a0a381b246fd6a8de6b91bad32371b8469c6a8db8b51b7632369ba46c3408d96991b117235dae46b5828d3ad919b1b2332344653548c66a11829522f52846ab708d44e11a75fa349b0468a608d0b11192d82301304678588cecfd19b5fa332be465b648c868918ad022fd2245e2408cacfd19359232236463b6c8c6add18b172311b7461b5e8c26b91839fa302b245fc6c8be4d917b5ba2f22e45da6e8ba4bd1729722e02445bb5c814468f2e4d204d1a3cb1348b66bcf280922aa2c45ab6282446d0208d1e4c9a45ae7a8a9ad90ed1b22d1b6407a40792280ebc1b22cd2e45445a84a4b10468da0391a3e79587b9298f224d1d70343ad8588a88bd1649720dd2641123680d469162571ee0a63c81348b00b915f179d722e453b5e82024cf9c171edc1e3c70248ae705148d8a2b54044d2628974c10148d2230b43d894881f46d0128d1e349a455d888a8ad1146dca259384042347b02911581a2279b143a35a8954c911e9821252c403a347cd2b0f184d1d502c4545728abac51551a21edb14513568994ad1289520d92440f236806469116571ebca43c593489d6c511c9820151a3db1488aa8d1152dca285ab44c2568934a903a8da0111a44515c78a2691511a2235383da9588a709114de02295384439687ae291149e3228fc245168c8a1b190e51b2181b64313508565191249c21213641aa5880348903890a0092045023c7ff46110c5f1f30b63da15c7ad2b0f12511e20a044f93c7530d913d9fa276bf438c6c8756d9002901e1ca03a906c89c4c51369821951944d78c899d1913163225f3e44b674895afd1295f224e3e4493628646851229fa241253ffa348852d91085a1f2cae3d994c7ac290f0c4d1d442e447d6e88e8dd11b199f28ae3d914c7500b91195f222e3e44537c87f4fd11298a22130443a5a8864ad0c68ca214aa4421507fe468f084d1ff51a3c19347810491015b220e363a786c882d05103a022024043f2808334910fe5b1ea8a443f45e87d4b90f89321eeb543cb5c7fa488f52571e00a243de888786f10f4da21ddac3fca447a82b10f11aa1ea2d3fc2347a7298efe4d21e73d43c56c8778d8fee8d1df89a3a606c8748b50e09821d9c0437a60873ad90eb1b1d1c36430674875ce10e96321ce304393748716e10dc981d142c43856e86f8dd0dd17a0fd2e436a4c7c02b8e88171fd91a3be93486c4a8fea8d1df09a435b4e7f4248ef60920f536434a507bf2d8e841b21aa3741e26c829498f7c5b1e74a63a086c8684a10d560219d283ce148869add0d11ba19e2f43325c828498f34532181b64132587992b0e7e1b2185af432a6c8644c9074971fcd2242e23c8632d8f78571de8a242d13c73e0b8fe48d1de49a430d7c862af10c35b216d1c42c93873b0d8e721a21823743045e85f4d90bc9920e12e412a4c7f14690ba5b1ee8ae3cc14c778268e74171ce02c42e56c85b4d8e6e1b216ab642ca6c7360d90aa94a162b942bd708544e50ac95a156b542a45e8534bd0a49721452742824c84fae109d1c21313c426a6884b4b10991aa1362d42656c84b8d8e661b2125a542325283d47d08a94a129ac4222628498f909099a10d2941d232847ae108d5ba116374224668438bd07cd720e5a242126e7df4bd07e9721052742024c83fac107c9420f6bf41e47083b8c10751720e5b041c25c8366b106290a0c12141bb6882f48504c8ca0da36419a6e8354ad05c8ca0d238419b5c82d6a10651820c6b741846e82f8bd05d1720b5b2413b4c82c4dd05697a0a92e3e824e8284990535c20a228413a408268d904a9b207ec541257a81ead502e97207f4541267a81dad90349b1cb036411d7c822af10329f20852c39587c8200b103fe3207b4640ed8c81c8e902c9e20552c40de7681a8fd0331da05a3540c466817cfd02d5b20563639386c8098f50211aa01e2f40345a7fa6c4fdc9e9fc1353f6a5e7e64b8fba93a0522d409c588124b5022961f7127404d7a810ad500b17a0122e407b707db4f4fd8979f952e3eba4e80e8d901b1a1fad373f226c80c49501692202b3f404e7c808ced00f5fa01abe402c7e8048f8ff2dda00db34013648016c0fe6d09fbd3f40026e7d94d4fa49a1ffd323f525e7e14b8fac939f55253e8a487fe8f8ffb1e1ff1253fda487facf4ff35b9fe1b63fbb5c7e04d8fecdf1fd5ae3fa0387f3ad8fe4df1fc5b63ef26c7eeaf4fe15a9f6e3d3f7c5e7e94b8fa8931fbb3e3f6d7e7ec8fcfd71d9f66353f545e7e94f8fa6931fa2b73f3d667e68dcfcadb9f91b33f1b5e7d26b4fc4d59f85a73f02667df4acfbc8d9f773f3ee6767dbaf8fb55d9f66b63ec5667d78fcfad1b9f56363ea27c7d34d8fa5171f45ae3e82467cd694f90949efd1f3e3a527cf6b0f8c989f381c3e6c7c7cc4ccf8a949ef1193e59647ca2c0f935c1f22b73e3c6e7c68ccf8b179f05ae3ddb447c44dcf86939f092639285c7c14a0f80581c8c243dfd7e7be8e0f7b181c882e3de45c7bb6c0f74971c842e3d7b587a94c4f4a909ed9ae3d224271e0b8f6b1b1ee5b63dc36871d0d8f6e0e1ed9be3dab747b44ccf46909e711d3cca327b32c8f64581ec6b73d85667af8d8f549b9ea1333d725e7ad4acf448c9eb0aa3d5c707aa6b8e34171ea73d3d446c7a16a0f4e9b1c64363d34607a5adcf491b9e8e2f3d145c7a16c8f36d31e81373cfa5e79e4b8ec6939c582e3ced7079c6d8f36901e68a838a86c7998d8f309b1c50363c6c7a7938d4f19179e2e2d3c03627762b8ede531c442e3cbc5a7968b0f2a561db8a63ca05878daf4f275a9e2a2e3c93707752b8ed0531c402e3c8c6c7908d0ee85b1e3ca438786c78e090f1b9f1e32bf3c5d7c78a8f8f12d99e21b23c3b6077a684f0c991e14b63b51687722b8ece531d98a438605c7848f8f071e1e08a43c0848780cf4efedb1df9ae3b896c7652b8e161b1df5be3be35c7642b8ef60e1deab63bcb7c7786d8ee05b1d88ac38486c777adceed1b9dd5b73ba3667736bced4d69dc9a73b8a6677046ce10131c1c243b7d6e76eaccedb1b9db2333b5c5e76a8b8ed3159da1b73b3b5e7666b8eca999d912b3b1a46762464e0c171d85b93acb5a7604e4e868f9cb89339003c713048ebed69cb49338f83c712048ea8d29d091f38882475e4e4e58499c781e3880247588dcebadb1d71b43adb5872b24ce3a131c3c123ad676759af8eb0dd9d393b3aba667564c4e92949d19273a02367352eceaa591cc8a939813672a24ce4c131c701e38702472924ce36131c34123aa47c7534ccea4989d292f3a2a4a73f46ce7c8c9d44b23a816070c048e9edc9c681e3a746e74d4d8e98931c642638583474b6c4e94d39c902638c03c7498d4e90931c5c263850347476c4e8cd79d15a53a2160723090e879f9d0abf3a0c707220b8e2a0f1d023739fc5e73e8b8e7a9b9cf13639da5e73a4b8e72969ce12c39b92c7210b8e28131c241a39b02c7358dce685b1ccca639946a731298e611b9cbcb639767e72dcece591f9cae3b39546e7298cce505b1c9ca639324e7252a4e48539c8c9d39112e72124ce415b9c7eb338f26e71d4cce38979c6d2b38d16e7192cce30579c5cab38b13271525ce28499c4eb73895667118dce20db9c3db338735e70d6ace18d39c2d3338525670946ce10131c1c2438303c7054e495a4b92689321e06a7040743d60798d1a3381a4c53a29c9985192649b16184e7020543d4079c05393802724ac25c930499bfd29319a326fe2bca724f94e09d26593249724cdfa178b042d16003e2bf0743d2079bf12337d94e6fa28c92c499be4270f401e6f84a4c628d8af81f37bb5e2c16b4dec9498c11b37a95e53727c9924d9250930f381c6f44e4de4989b8cb133d4686f3294d9b9e1b1da4376a6249324ccf5589b2da736334c6ca694d8ad21bc52b37625265449cc728f94d8ad37115659529ca564f92ac972491262bb0b44180b87980f37957a6f1ad4d89171bc12e37217a491264dde4a9b743d37702a6edadcdd95a9b262f361c5c6536b8c8cd599c536375a5e6ea4b8bb45b9650af2af15652829c9204d923c9937492e4330dc702178a8c2737402e6e70543ca079b9939372a706e44c4dc75e9b8ab536145c6e12b8db81e9b800d36fa726de4e0dba989b70b1360b4a593294a4c4f92389321906a37f0b46fc128a841f0f181e6c169cdb65394949f2469264310b4db4138a801f0f101e6c06bcdb2908df42f14f83e6d88bc6ff171afdaf36ba425922bcdac5394909f2459261e1038daa9d9b513935ea5a6b94acd7094994127315a325d92f4d36569a40a928d13a4a925c8601e9a142d14c83a20a05c3c0079b31a7369a666d24c4c9e9398e11f36896658d29ca464f92a0972451262ae0d44120b877c0f3674786c18b0d6e999ad93131523269a2d4d1e589b40ad28c93a42b0f4d081a9b3c2d14c03a1de03cd995e9b36bc36637a6cb6d4d8cda1ad52b353a5264d494c528c9630bd2ea96a5312b4d1c55962ca528c13a4a725c912498dc03d21506a2ac0b46de128a5c1d10402e1dd03cd83189b3a29363b5c6ca6b4d8ad619a92935e24e6b448cc6e8f98a1192ea15a69929cd1a5194889f28b93a4a625c9104990a42d34184e29607440e0b87700f36657a6cdaf0d991e9b2e353654686c94e4d66959a992931aa3a62f464a425e94a4ad28f93a4c826453c1e8a902d14e83a1db03cd91199b1dae36335a6c56b0d88999b0d3135da4e6b248cc988f9458b536116669829cd185196289f25292e48724c5281a9a082710302e1da03cd82d6149cb528f14a6c02748501e8a883514e04a6bf0743b2079afb3835ed7c6bc8f8d76df1ae8b034995a51327484e1f99fc2d1b684e2920743b0079ae73f35c67c6b7cecd6d9d1ad6bf35a57c6b38fcd651f19a5bb32535c627684d629f9ac13e357a766ae4bcc14971ab527313a42616480ba65f96b8bb34916e6912d4d16599a28b12c415e51d29ca245292189b2429326ac25cd564a9aa89321307e67e0dccfa1a8db02f14d84e291094d520b9aa0150eb81e6a7adcd4d1b9a962f3343666496b8d489b9a8d363512666084bcc9c971901272e916e5ad2ccb0e579470a7242136483264d424b9a809321286e36b0bc534139a7c1734f02a1d603cbb39f1a773934e67069baf8d355d1a663e34c37c66c4fcd2e999a593234aa626944c0d26969a492b348a5264849cc5c8d9899193449546882a08481f87543533e05a36a09c5200e880c170e881a690cf8d1f9d1a3abf346d7c68c8f8d16d99a29b1316b46625684d129b1a21342c325c51b498a22921a1cbe25c15c4230fccf61a8da42f14784a6860348619f1a16be3425746838f8d04df19ad3f340a666804c4cfe9699f92b33ea5264749cc588d9891190ea96a67c2b4cf65494409d25112e67a6d0cee4e99e9ad2e895a50f27c9024990883521085a1d003ccf4d799e4af28713e48024ccf0178a381f0e781e6776dccec9090803714683e4228d8cea9099d0a728693e47e24c39c0719c236336c5c6716d8ce6d71610af20106a3670bc5141299c81d0e681e671ce0ce0d819beb933757066d6e0cd8579428ad2c194e5082748021a99ac2f14585a2890743980799aa2d311b46665498a0e53931ca323e93665e254510139970150e501e66aaf0cd2d999a1b13113426674d8cc69a19992c33124c661490a0c5a9414a532e92a2870d450c12996c150e481e6636b4cccd298851b28213e4c626c8f8498d902d14283e1c803cccb5a99922f331c5c6626bccc2d7185d212c115e66029ca064f91ec931b185e65f09c506128a081f0e381e65ead4cbb17988123234a3247a2486c4178a042732e56a65b8bccb4d78d91ae32cb4e283698cb0d1987d232c095e50229c98851995c9f32b13647924c6c2170a0026327b7a6546d4c9ad295c8bd2dd16a50127c6a21e8ff43513f83e1c603ccab5c193e3d32a46a64c698ca69c1400bd2b894e27e0f438a07992e2e32936c64e6b8ae0578d402f32883a1c403cca19f993f3e30556464eac0c9b1f1931be325b5064a4c8c929816e4bf32416e4fd2d49f84e8ff03f32386e27c0d469c1289ec1d0e181e6466e4c869e19153432124c641490c784a990db5322b5a5b72b49f64f91e0931fd06a3f90b438207991237321c6c6426dcc82db190123303a4261e464b6c5b98fca731f1464fa27c9f24e91dc931fc06e63d09c4f21289e01f13b83a1c003cc791b9875232302324762487ee1b89d8271fd36c63b69c4f2d318712327c14e4c228cc744f91d4931fb06c27509837e0718e1bd31cb6a6376b4adc5e96d4b52b695e34b0f47e81a8d282f0df01e6366bcad85793609f1a485e26207c37a0798e2bd31cd6a6356b89ae5e89843d1a385e1bc03cc719f18debe31b4706356f89ac5a93549d1f887e2600d468a17897c1d0dd81e6298b8c511618d1b9311b6260f4f0c349a18352e30625856a2bc8e84d97e4952fa1286338b0c649618c4ad2f99286300b4bce0a98be2e305a5c55d2acbf04a97c894317c7c6194f8c149718b8b726916a62d2ccad2579340a52fb92a5f1250c581b8974351a105e25c094bcc0a86e40f315d6e62aaccc531b98a2363113666276acc369b98613630aa4e5b22dcb56599898af31295656829c8e64d980c972ff92c5f6254be04a0fc03731205e34109cbd60b9794150dc01e623cf4c455b1885b6304a6c6174708e45098809d2fa92a5ed2506801b987c1d2f182a61e6b0c0e8e11c4a130e93a5ec2507da1f98701d2f102a61b8b8c28971570ab30092a5fc250c1f1a986a2d30cb4e618698c2e989590a726793e47024c7d81a8fac2d0db81e6158d8c2d1a18562e30a27c6132dcac65a9848b32b115e600254bf64a18443719d86a3390bc66e1697a8150db01e610adcc1f5b183ab3306c6e60c8d8c16db9829af30534e6094ccc1095981d292d796e5aa2ccc0c579814ab2b094e4ce27c8de498fa83730205e33a0b4670138cd82512d83e1b503cc075b158e363014666014f8c009b1580b62ad9643350dc3681297a4150d981a5ff8b8bfcd797f5ab2fe16c5fb2b86681797e81f2f401a5f9adcbf11b97de2f2fb45c5f54cc89e8c96a4b22ad15446e2487d21b8ccc2f12d04e5f48bcbe71597c9af2f8b4e5f0698bde9597b9232f69565ec28c9b6498fa02f19904e25907cbd75b0cee362f526c5572cc3685297a4952f41283310d8bcf59979a2f2f2c5c3ec6d8bc8d78ce9ae2f1a665e24acb4e59957caf2ab1564cd29cbc24f91b4931f386c3300b8bbcdc9781a52efb485d04e4b949894d9ad2eab4e5d4694b9e959725292dd24e5b547c3641687f8172ef5725dd6b8b9c9c9771ae19705e5db074bb49c9721312ecd7a5d8ae8baf5c975ab82c647a5d58d4ba91a1485bd28b3785c74e4ba6959749292dca4e5b24643621e895c2d12b03a1fd05cba2da1719392e85725cfad4b9d1c97352e2e624c5cb054b955b9726b52e446e5c78bcb8d1596f5b62dc3565b168cb60d111a9372e2a5e5c44b8b86959709272e0a4c5c048c7b41b8cb42f12a84e5bf05cb7c0a96f5302de5745bbae0ae51e96ea3528037a5b969c35e1e89501f2dc3725b74d0b6c9315babd2dad6a5b48e8b671c135dbd0d707a32c0bcb651716c5b92d83705af4b8b5cd996b5b12d5b425ac2d8b465a1698ac2d114c5a12904a61a8948252cf01a5abad8b54db16a51c2d296c5a82706521b969c1d2ce81a5a36b4b4cd296951b19385a25007cb4917968e2e2d135e5a16b8b40908c982f2cf84e24e09449a0f967a2f2ceb4659c4bc64e97166d2712724c59a46864a170930262c634e5994c4ae49395b91f0fd02e5986b4b2e169635bd2cab6a5316b4b16d295f5292b6a3e56a46c61c1e8f54350d505a24b07c3f20b85d40d2cb57058d8f4b2b1a94a5ad2c534c5944e4af89495c52712507a1a90b43f00b85d00d293c6a5936b0af6988f483d0d406a24609cb240e85cc0d2c8b7c3d10fcb200e96262e2c7b6c30d0bcb1c0e96373e2c657c520ad897159162e3e2c537c5206b4b12d4160d3f2c42665874c4af49495a51b2b42325862c87a01f891c350d385a2450743ee0b85c80d2c2d705846e4a14d6960da71e686a1a60b44880f85c40d28346a5796c4b049306943512184e5810542e006959da22c027c57f4987981f95f8152bed6e57c8dcaf71995ea2f2bcb6656f6b8accd19595a22bc26e5774d8aec9395d5261e586e30a0bc4841395d0172b982a16f034ae55f15c5bf2b83624fd6b4ade940f283f0d185a3070944820f85b80d2b767c56dafcad91c15ae3026b36a3c90fc3441a8c182f0b681a56aafc9a51a95a62f2b445c5676c8accd89595b02b227c5634d4ac49795852e2b012c3c80fc3421a8c142f11f04e55f0542d8069579b92aeb465502f0aaa5a153ca62a7148545270a82061576bf2ae37e55b478ab48e154cbc2a595c54a2b0ab24f15609c1e287e23b0bcaae0f95581d2a201a540030aa0da9555ad1e206a3c30b4aa8d7954d1b2a905e23a07caa31b9542362a7b6e54e6d8a9a919531212a5a3654a4647841b95242711c04a23707c46c0e9521af2a3a363c10bca8c0f9515af1e005e23507ca88d18f11362a1a4e238498a848d0efc3611a04c5416bca808d94fcaf29f13e53d26ca784994ee3929b4685318b8a46de94adb528c35c5226b4a2ed614e939283a625014bc9ee9193a92124e92c3030f477a1a8c042f0cd84a1f405c2d60694e5ad29c3584e9484a6e1694da2d290b4e516698a6a9894d13028024e4d747c3e60b94ce3629537a5156d89ec948ee03d18006e532094a631b94a5b7293b6652069ca149b94193329825252f4a09fa9393591f2692363b70dc5f613889c1f0f902e52e8f8a5b1e14253f27aa524d146c9824d0ed83f29604a1f105ca475e94aeb52954625298b8a3ed714a13927a2464e848444c1e8be82f0cd04a16a034a4f5b147a3629336c5256d076a1e8be4370cc85a224094a480e85a40d291e7c522af8a431f14823629045c51f6f8a3cdd14753328e2624f348c9ce9093551d26823251b2c87681f88943517b05e1980944460e85a00d28d56e519acca311b945e3628b36c5156cca28d5942137282a665134bca249593f1272792364e6464a22551270961d986e5100bc5ea13865c1d0f802e167034a1edf1439bc28683a50c8e4a171c142a2e284c565086b87601a8bd02f0cb04a166034a0f9e941ab6282c6c4f16a89cad49391a828226c5034985e61b86542d28102a165034a035f94023e27fc624fe8c09fb1713f1ae1d787e2ef0bc3281285900d271b524e26a09f69f13e92627ca483ae0fc9f00a93df3f27b5744f5ac89e91f93ce3727946c4f16e89a8d313c13f277a7c4ee4dc9da9b13b1271d687e2ee0dc4441387b41d27582a4eaadc9d35993a237273c5e4e68b89cad99391b2271b564e26a89a6d313853727026c4df4cc9bc9793752e26e25645049c9b64b126c941d606e2ed0bc4421387b01d26d02e4d90542c6069362b826bc7c4d68d89aadb135122269a403ab0fc5d81b86482510f83a1620349a55b1346b326846c4cf4f899c9b0bac370c885a4cd0542c2069331b9263b624bc2f09805a12ecae25d1584cb8b09945613242d25a01a4c88b89725713223e25f97c4b82b843c1a8ba02f10e84a4b303498f9e9319b625b96c4c52705ce1b93101d25901a4c32707521f93081d25881a4c18ac5c81792b80d25e46a4c08b497ed392f9311d406a4bdadc9795b12ee3725d46c4b96dc970d792e1a725ba664b64a474e1b92d42f17105a2e109c4380f92d2b3259c5e4b26cc962d58ea13625825e2e24b895e8d12b8a61d306c2e00b895b1f92a23d255c6a4a78bc94d169274a625607e2de0f47461a8b742f10d84e4a8af49575a92962e25537021a0f45b81792a73f25467c4a7afc94d5f12963e2523644a36c0942d01270a41d087e4a20dc4321a8b682f10c04a4a18b8940db127dae24d9382d80bc93c0e9276b724e35c49b4807381b8b5c2f24d47e48a8f49271b924a35244c5e4888b4932dc91f5b123a3464672f08d85a1198ae22e94c4980fc5aa1e8e64371cc06a2d30bc42c1385801522601a4978b492d161254ac22e14c4940b42be0a912c0d24557a493adc9255a921e2e248b744906e491edc1168bc23295c45529842a1e8e543716905e15e05489406923a36246c684642d8918520e503d16886e48b0942ba0a91240d24567c489afc9115f121e3e2433664856c8908d8920db0239b4246b2f89045b115cb423115c4542988a6520e4c3f10a06a2ce0bc4261285701522401a4818f89011e11fca41c907e47e0942b60a911c0d23ee7a4728a88f8db11edae23d2384612d88a45711a49c16686e4790742b40a91180d238c544786f88eed711d91c22895c46027071e1f91d41d0ac82a4450348e99f91ceb62394744718c88e0df11bdb623723845f2d889c56113c9c1c707e2ca0dc8da0e85601522201a4678d48d9169169b5235b4e46a4cc8d2988e34351c605a468adc8cf5b119a37232b6e4646cc8c6d7915dad23134e4614cc8c094917d1b1c586e45e0bc590168b1c2716304a21107c2ae069176b722e56645b8dc8b51b11663322c45e4578b88ad159155b722a35e4536b88a49991452b22824644f48489c8c8e283716285e44d09c41e1288381f10683a1560348995b912eb322546e4498cc89117911e2b2233664456ac888d1910d371c6a6c4424bc59097110527107a4c2c40b88809c907d311f21623a525c7364990e5b921fb4a43e69083c9c8fd51f21e94a3be27c7484b8e6893208a6239924c878d88aedad21534e42969483a959041291fea4e3f447c364568f8cab1ea94e3bd27c7464b8e609321c36043b4e48749c1071311f11623a225c72e4990e6b921c4784376b88369c8f84b91ea15e43627472c4990d23621ab5c3d32bc78e5590d1b0219a7240f4c472a4990a22f21935c4316b0834999039311f01663d22bc76a538e509321857a2aeaf085f5d90baba216d7242cae0857588dc23d21546a4298d053cde8a51bc2143624194ec81a9c900535213a5e4264ac84a948ff1271f8a3e3f04643625e8f7cbb21215e3b72b4846558f40a71da13e3b32747424b8e4c932113784216d08189c90809d1c91264184c083f5e907ab920ed6a41c8f48371c906a3120cc5e4186f0800da105d2f20b25c41549c828930f94bd1ef1723cf2bc764538e789d1c893641325c8244a9046b720856a40f8dc81d1890362f2064564036d87f6d58fbda31f734440b4bc8149710252b20424e40749880c918f64b71e715e3c62ac762538ea8a31ce93a39026c80a4b901093201a604026c4802d390012a1e694e3b027c7ff5d0ffab81a8c7a3fd8d44fcde8ff1a70d797a3ca29c75e4f8fedb91f6b463fa4f07f29a0fe1261d714e3a928c71e4d8fdc951fb02834baf47eb5d8fd2b51f9c743f28e04c2de8fc5af0d717a3c92bc7564f8fc22e1f7b723ee6e07dad58fb13c1f5a683ea4b8790578f14ab1c71363e92547d04a0f9c141f32723e54c47ba580f92bd1f1d6a3e28f47c31c8f82311efc5e3de6e47ba9e0f70ae1ed94c3da4e47b2988f62bb1ebd743d6ae061d1e8f563512537a3d46ec7a6dc8f49b11dbb5a3d16ac7a0d38f3d3b1e72723cd4d4798958f2d291e524e3c947c7908d8f1e391e33723c568c7885e0f0cb41e114c3c12907804e0efc0c181d7a3beaec77b5a8ef23b1ddc743ba8e47731c0ee2311dbc5c3b68ac44cde8ed5b11da35e3b36b87649d8ec5391d826a3af4bc75c958eb5231d62423ab47c7384b0ea9b91d4b563a82f074e570e980c1d2d7e2deaf47495d8e8eb51d147e21a8f4743178e81ba1cfb7039e4e873a9c0e70a61cdd7e2d5af47355d8e66b71cc56a3978fc42b1e8e5a3b1cac6e3948c4727178e4a2b1c8b763906e471ed58e39a31c697838c2d0716570e28a61c4b7237b6b47109c8d812d1a623e3232b46084f8b7c9716b12615503855cda8dc1a71c3a663864c46a2938d2d1f1c296630e29c6064f8b789716a92637a6d4708d68d111b19116a3832b46044f8ba89b16a126154038558d68dbda51a523e1aa2b46024f8b749716992615303855d5e0e0ab815235a3814e468e8f86a4ad17d13e2dc25c5a44985480e1bcc6e2a28d4700db0dfdb41bf3583584c46425b86a0b517c94e37d2745a24985440e1be67637baf86f55d0de5bb1b9b523664ec6f09b8ddd331bb26235e4bc6ba968d6d291a7a4e34647c6868d8cacbb1ba96e2ff2d46e8598c78af18e95a3112a4618538be09f1749362db25c5a04985400e1b9c6a31c2d45ee538dc89d16792614f0386dd170dc5b618595e370af86df1f0db9a81b6a6e36c4cc6d6988d712f1aba5234e49468a8f8d091b1a0a3236a2dc5f65a8da4b318d95e1a72b45ec4f8bd49d1741362da25c59c4985380e1b45703676e4516d68698ad17a13e14d0386cd1b8a1e351ab36234068c6ca9b0d91341b1a4c31a2dc34a5a8bcca71739462cd26c6c44a8d84140a601c360af86bed88d79af1aeb5a35c69c62e578c58ad18494e2f227c296070d6e3519fb4635a49862a5a8bc4a71731462cc26c6b24a85280e1ac4663578bc6acd98d35ae19f3463554d86a8938d4d261951663082bc5e0538b94a316593635225c6a35f0d41b11a7b5e27c6b469cd28d352818a15e1a32b460e528bbc9f0a481c34ccfc6979f0d2abf1a4c703488c068edf8d19b713036a3456bc6585f8c4cb70d116a3062bc5d84f85200e1a26763438dc4bb1a8d0a2f1a0c5c3406ec67ed98cf9b119ea6e33c4d86769a8ce93419ca5e3384b866e968cd92c1949763122dc3425a8c40b318295e2eb29c5944d8cd49719a12c3332546644a0cc41619802814703865f5c0cb9b912bb5a32d4e46588f8cae37129c6a32a6c4652d18ca0b619396832629864a060c933b191d7c322ae8642dd8bfdb519036631f6c463cd78c75ad18e35231b69c6349d8c653318c2623174bc62c968c552918a24e31347c6248d8c463518834630f29861d5f0bedb5186b6230c6bc48ed68c2da91852623094bc610948c1d2518323e30546c284060c133f181e7c302cec6035f8c023b17fc6c2fe8cc5fb188bf23017dc5c2fa6fc5f2dd8be1b7112b6a2f76cc5ecd78bd5ae17a27e2f34ec5e49b8bc5331782622ef4bc5dc918bb52117623e2eb46c5c84d0b5c960a08182eacec5d31b887a3517445e2e76ec5ccd98b95b117224c2e32d85c45a0b84ae1700182dfcfc5bd9f0b76bf16e47e2db8dc4331a8b6a2f16cb602d86885ae530b5b3f16ae7c2d4cec5a75f8b4a3f168c762d08dc4291a8b3e3316745e2cd6ec598d98b2db11653462c92d85905a0b1cae1631582c52982800a0b100c1574782bb8d0559170a5dae14b3582c34e45109889fd2f12595e19b2944364b88589316145a2c18b0580d68afdac1362422be2b4567170a55ae15ea722bc4e04e69288c8a515746a2bb8b453cd38a51a615d2662b94c8570988add3013f24e26147c56c598928a711313e21a25c42a498acab615ac6c2936d84925b88c4ad15a14a2b38f85651d0ac5331582622724944e09088ccb511814a22a28455f5b8abab6156d662ac8dc548db8a89b3145a6e2874cc556978aa92b154a5227c49c4c08f89751b12b96e2532cc550578a9cab12394e22527c43c4d88649710a1262a68f054a528a922e14eb5c2a34e4334528a8ab614e46c2a16d8540da0918b70cc95a22429453e4e8a7a3e14eb7c29c6e8536998a6931135a4225f4744b88c889cb50cc14a22327443a4c8a66b714c5662978dc52d1b0a55b714a36c2936cc5129b8a193314925e2914ac4f69389c51f137a3626a4644ac5b8948b314815e28f2ac48a5388bc9f0cb93a22926c4304b884c9314737828d2745191c0a2e2e1453702896b8488578658a514467a287ad850d1b09a5a91343502854d8508970a0d2c14124c2432dc32a568a049514002827fafc4fd1f09f63013e45c27b6b84a85f8904af0ca14a2676a44f49709e52c13c24c2774904ec4a89d41413a5702738f84e51b09c5b611614a270ad84df1b09b93612016e23d2cc4565689b49513656626b8bc4d51709a5b31343642676ac4bcd3099936132a5e2644b84a25988fcaf11e15622029c4244d898c971315702618f84c11b097db612f24019229443e4e8976b612e46c25b4d847c5b88ecb30c895a25a2544b24a09623812bc5c2566b84aa9c89512f129d6c2528d84a2d48940b612795c24e2b049a5309300c125d7e24a8f84931d88ce351244602478b848cdd889db5122b5c2444fc4869d890931120a5e24048c47e9088f91b11eb5623c6a4476d188e8bc11c95c2382b046e5308d8a411a9382340304675b08ca3e118c742308d845edb08b92b116a5222c4944569088aab6114c6c2282d844f5b089a3e112c6c2246e8446db08892b110a5222048443e8e887ab610ec6c21c2d84379f886abe10cd6c2188d842ed4085b3f10ad7c214ad84271b0849a910896c2102b841e560838a61069482098f44191a88222f103c5a1fa2f43fc5a87e4af0fa14e209af44195a881a2e105b701f32f43f057882b3f104e7c208afc40f5f081a3e102b642046c0404d007f4bf10196e1f22d43ee5787c0a510145c2016d8400d707d4af0ff9381faaf43fd5a87ce3d0fec5e1fc6e83f6dc07eb3e0fcd7e1f88fc3e51a87de2f0fb3601f56883e99f87cebe0f956c1f1acc3e11b07bdaa0f73501ed4a83d894077e3d0f5c721e68d43bb1787722d0f53721ca6c438cd786f9a70d92681aa4b833693062d1b0c22341752b82d65305809a0a985c1e98b43d116060d1a0af9341e70b03bf5e879ab50edc5e1da8b83cadc8715af0de34e1e44e0352970669260c52361824682e85705a8a60af1341520b83b35b878e360f14681a84d83329706251b0c0a341732d82d25705749a0a886c1e10903c19f877f3e0ef6761ddafc3b95f076e3f0ed47c1d98ec398df8725bb0ec36e1d76cc3acd8870daf0ddb4e1b968c370d086c53e0d6a761d54d83a899874d320e92601a74b833093065d240c824618846c3008d0744b60b915c1682982ce5205709a0a705c1d08f839f1e05fd1a0ad9341ce09039b1c87322f0e5a701a64b832c9305c4ae0b314c14d0b83959e8726b70e436c1c76b834a9b06552e0bf2441702d82ca570568a20a606c1c6afc38b1f8712310e1c5e1af4f838498068d2e0ca24c16e2b82c85305242e0e0b7c1c06b82fa910564a20df8381becfc37b5c06f23f0ddc6e1ae4f83449b06e9280c924c16d2d82c4530520360dcd6e1b8ad836edf06d9b70dab6c1a14d83229705f1220da23c16c2d82c2570560a20d993c1470d83651686c5a70d82621af49c35c8f86b6b70d626c1ab4b828c1b06aa370d4b6e1a86cc34ed38699370d2a661a44a43469386891f0d0a361a04f833e9e06792e0cea5819c4903375b8669b70ccb661986bc32ed70659370caa661944bc3269086491f0c8a36190adc31e9f0639360a206c18d4d831897062f3f0c557e189aec3115b861d3e0c326c1854b82861b0612b70c1d661828dc3031986022f0bfc5617e6cc2fad585f1a30bda6e17a4d82f29785e12e0bba4e1764982eb1b85d1b70b9b6617269c2e29b85c1330b7a5216e49c2da8f85b11b0a104c16badc2d4db85a5b30b435e1676b82cc9b8595330b225e1634842c48f85851b0a085c160adc2bf59857a370aec6615c8bc2b7158569b30acb5615868c2ae570558a60a005c155adc2a959854e370a936e1516cc2a0d7853dab0a734e14d4dc29899852d2f0a525614949c2908f851d1b0a31661452ac2884d850c930a104c1410782800904fdb709336a13e6c4266d784c9ad09234e12369427a9b84f13108a25e1104a42149384051f07ea3613b2dc1b05a83acaf07515a0d629c1804f82b49b05192e09e24c2741b81cc3504785e08e0b40e21381641f01c82e03203c272d284e1a407e23613729417e4f82b09b04e9261360940b00f80c40f09ac6e1268d42691984ce2f09945a12269c242d30465a3098a6e1304cc25e9884492f084a4e10648c1fe8f83ed1b09716e0be2d425a59839caf06a94e0c928c1744f82ac9b05112e09c24c2581b81583504505e07009c0a20f80e01701801e1208bc256d704a9ac06a15e0b929c2524e826c9304486a06f0bc0a01384a01d01781e127adc24d5b0496b309246e1238d8244db8485b60903661114dc21e99847d2f08f25611d4a420e9383f91f07d2360f94641cc5b8374b308e15e0bc2b4236558344a705c13e0b72741544d82849704d1260880dc23417814c2d03584e04f07c09c0e80dc1701701e1198dc230db045db407296e0b629c22c4e82649304386e04d09c22a0e80b40f08a45e1136c4224d78445a707115e0d029c16a4f820c2f04105a06a09c0980f80b00f08856a10f8bc1f0d184392e086a4c0cf2bc1685382a4a304c13610c2540d217812c2708582a02b03c2151b8425b708435210769c1c25b8330a705993e0810dc0ca1381281f01501e1068dc1eed184153608224c0e02dc1645382a0a304b9361032541001b81242708102a02903c2035b84023007fb6e0fe6bc1be5b832caf05793e07f0dc0c81781141f01401e0fdadc1f95983ee3707d45e0f98b81f0d983ddab07b26e0f54d81e89783cd2e06f16e0dc2cc194578320ab05714e09626c1e44b83c49607812a0ef2500fc1b818c2f02204e0ee05c1da0a809c0f06c46a0ec8cc1d71783aa2d05f36a0e96cc1d0d8839daf07334e0e568c1c899838d3107125e0e149c1c091837d1f06f2360260d40f61781882702183e03505c1bb178371a306d95c0da2980c21781082706c81a0d8ad81af59835a3706ab6e0d46cc178d6834dab0693520d169c1a09b833d330672560cd4a419893832d1f06523607a0dc0481681782702083e03405c03a068326370643460c72d818c5a0314a60621480c32700f21b81002706101a0c10301815b82feb305f46c0bd8cc1791702ee2b05d36e0b96cc170d782ddae05b3560b54dc1689982cd2f0592560b148c1609082bd1f0572360a726813e4b01e03702e85e02209407a0f80cc1700e01a0adadc1595982ae3705545e0a96cc150d5829d2605316c0a52b80ee1b81702f01e04e0a40341475b828a37050c5e0a068813e5301d83702d85e03b09c13d5b8276b304e46e09b8cc1351782662b04c3660976ac12cd18254b604a15c0932980ea1b81682f01d04e01b05412406824637039c6a0908cc11f17823a2d046b6e0566d4118d9822db104535e0896a4110d3821da304326e0854cc10898820d2f04125a08149c1009181fd1f03f23607d2dc04c5a81f0b303d95e07a29c0f25181e09f03b93607625c0ea4981d2b7039d6c072acc0e31b81c1b7037b6606e6bc0a6d681b5ab03635206b69c0d49b81a53303425e0674ac0cc9481952703223e06346c0c45b8184b303015e0242b40be558178a702e93e05c26c0b64b81689300d01c059adc0b159815e3702b46c0558cc0a917814e2e0294560516dc0a0d9813daf02735c04d6ac0989b812d3302525e0494ac09093811d2302324204547c0888d810cb70211660412bc0805580fca701114a03e28c07a4f80f09b01d92e03a24c0735b80e23701bc5e03668806a5b80d0af01994e032adc0635980c237017c6602e8bc05b1580b1b7015b6602a6bc052d580a1a7013b460264d804a9980912e011a560224980429180812200fa3601e46803a570070a600d93401a0b80331780622b00bb5e0166ac02ad38051a3009a5e0124ac02293804123007a3e00e46c01a578030ab00594e00a28c0124f80209b00392e00624c00a1780102700183e00205c0020780003f

def e335S:=[0x4000000040,0x400040]
def e335B:Bound2:=(0x40004000400040,e335S,1,0x40,0x4000000040)
def e335D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e335L:LowerBin2 0x40004000400040 e335S 0x40 0x4000000040 1:=
  mkE (d:=e335D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e343S:=[0x1000000010,0x100010]
def e343B:Bound2:=(0x10001000100010,e343S,1,0x1000000010,0x1000100010)
def e343D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e343L:LowerBin2 0x10001000100010 e343S 0x1000000010 0x1000100010 1:=
  mkE (d:=e343D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e619S:=[0x10001000000000,0x5000000000]
def e619B:Bound2:=(0x50005000000000,e619S,1,0x1000000000,0x5000000000)
def e619D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e619L:LowerBin2 0x50005000000000 e619S 0x1000000000 0x5000000000 1:=
  mkE (d:=e619D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e647S:=[0x100010,0x50]
def e647B:Bound2:=(0x500050,e647S,1,0x50,0x100050)
def e647D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e647L:LowerBin2 0x500050 e647S 0x50 0x100050 1:=
  mkE (d:=e647D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1043S:=[0x10001000100010,0x5000000050,0x500050]
def e1043B:Bound2:=(0x50005000500050,e1043S,4,0x1000000050,0x5000100050)
def e1043D:List Bound2:=[e335B,e343B,e619B,e647B]
set_option maxHeartbeats 0 in
theorem e1043L:LowerBin2 0x50005000500050 e1043S 0x1000000050 0x5000100050 4:=
  mkE (d:=e1043D) (fr:=(unpackForestF 0x7 1 3)) (lk:=(unpackLinksF 0x9 0x7 2 1 3 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e335L (knownBin2_cons e343L (knownBin2_cons e619L (knownBin2_cons e647L knownBin2_nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e375S:=[0x1000000010,0x1010]
def e375B:Bound2:=(0x101000001010,e375S,1,0x1000001010,0x1000000010)
def e375D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e375L:LowerBin2 0x101000001010 e375S 0x1000001010 0x1000000010 1:=
  mkE (d:=e375D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e510S:=[0x10001000000000,0x101000000000]
def e510B:Bound2:=(0x1010101000000000,e510S,1,0,0x1000000000)
def e510D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e510L:LowerBin2 0x1010101000000000 e510S 0 0x1000000000 1:=
  mkE (d:=e510D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e975S:=[0x10001000100010,0x101000001010,0x10101010]
def e975B:Bound2:=(0x1010101010101010,e975S,4,0x1000001010,0x1000100010)
def e975D:List Bound2:=[e343B,e375B,e510B]
set_option maxHeartbeats 0 in
theorem e975L:LowerBin2 0x1010101010101010 e975S 0x1000001010 0x1000100010 4:=
  mkE (d:=e975D) (fr:=(unpackForestF 0xc8e2f87c07 1 9)) (lk:=(unpackLinksF 0x10840e1 0xe470bd0f807 5 2 9 2 3)) (c:=4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e343L (knownBin2_cons e375L (knownBin2_cons e510L knownBin2_nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1117S:=[0x101000001010,0x5000000050,0x5050]
def e1117B:Bound2:=(0x505000005050,e1117S,2,0x1000005050,0)
def e1117D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1117L:LowerBin2 0x505000005050 e1117S 0x1000005050 0 2:=
  mkE (d:=e1117D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1119S:=[0x101000001010,0x5000000050,0x5050]
def e1119B:Bound2:=(0x505000005050,e1119S,2,0x1000005050,0x5000000050)
def e1119D:List Bound2:=[e1117B]
set_option maxHeartbeats 0 in
theorem e1119L:LowerBin2 0x505000005050 e1119S 0x1000005050 0x5000000050 2:=
  mkE (d:=e1119D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1117L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1282S:=[0x10101010,0x500050,0x5050]
def e1282B:Bound2:=(0x50505050,e1282S,2,0,0x100050)
def e1282D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1282L:LowerBin2 0x50505050 e1282S 0 0x100050 2:=
  mkE (d:=e1282D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1283S:=[0x10101010,0x500050,0x5050]
def e1283B:Bound2:=(0x50505050,e1283S,2,0x5050,0x100050)
def e1283D:List Bound2:=[e1282B]
set_option maxHeartbeats 0 in
theorem e1283L:LowerBin2 0x50505050 e1283S 0x5050 0x100050 2:=
  mkE (d:=e1283D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1282L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1267S:=[0x1010101000000000,0x50005000000000,0x505000000000]
def e1267B:Bound2:=(0x5050505000000000,e1267S,2,0x1000000000,0x5000000000)
def e1267D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1267L:LowerBin2 0x5050505000000000 e1267S 0x1000000000 0x5000000000 2:=
  mkE (d:=e1267D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1539S:=[0x1010101010101010,0x50005000500050,0x505000005050,0x50505050]
def e1539B:Bound2:=(0x5050505050505050,e1539S,6,0x1000005050,0x5000100050)
def e1539D:List Bound2:=[e1043B,e975B,e1119B,e1283B,e1267B,e647B]
set_option maxHeartbeats 0 in
theorem e1539L:LowerBin2 0x5050505050505050 e1539S 0x1000005050 0x5000100050 6:=
  mkE (d:=e1539D) (fr:=(unpackForestF p0 2 10)) (lk:=(unpackLinksF 0x40810204064a4601 p1 7 3 10 3 4)) (c:=8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1043L (knownBin2_cons e975L (knownBin2_cons e1119L (knownBin2_cons e1283L (knownBin2_cons e1267L (knownBin2_cons e647L knownBin2_nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e719S:=[0x40400000000,0x4400000000]
def e719B:Bound2:=(0x444400000000,e719S,1,0x400000000,0x4400000000)
def e719D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e719L:LowerBin2 0x444400000000 e719S 0x400000000 0x4400000000 1:=
  mkE (d:=e719D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e727S:=[0x10100000000,0x1100000000]
def e727B:Bound2:=(0x111100000000,e727S,1,0x1100000000,0x11100000000)
def e727D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e727L:LowerBin2 0x111100000000 e727S 0x1100000000 0x11100000000 1:=
  mkE (d:=e727D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e759S:=[0x101000000000,0x5000000000]
def e759B:Bound2:=(0x505000000000,e759S,1,0x1000000000,0x5000000000)
def e759D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e759L:LowerBin2 0x505000000000 e759S 0x1000000000 0x5000000000 1:=
  mkE (d:=e759D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e767S:=[0x10100000000,0x500000000]
def e767B:Bound2:=(0x50500000000,e767S,1,0x500000000,0x10500000000)
def e767D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e767L:LowerBin2 0x50500000000 e767S 0x500000000 0x10500000000 1:=
  mkE (d:=e767D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1419S:=[0x111100000000,0x50500000000,0x5500000000]
def e1419B:Bound2:=(0x555500000000,e1419S,4,0x1500000000,0x15500000000)
def e1419D:List Bound2:=[e719B,e727B,e759B,e767B]
set_option maxHeartbeats 0 in
theorem e1419L:LowerBin2 0x555500000000 e1419S 0x1500000000 0x15500000000 4:=
  mkE (d:=e1419D) (fr:=(unpackForestF 0x7 1 3)) (lk:=(unpackLinksF 0x9 0x7 2 1 3 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e719L (knownBin2_cons e727L (knownBin2_cons e759L (knownBin2_cons e767L knownBin2_nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1623S:=[0x111100001111,0x50500000505,0x5500000055,0x5555]
def e1623B:Bound2:=(0x555500005555,e1623S,5,0x1500005555,0x15500000155)
def e1623D:List Bound2:=[e1419B]
set_option maxHeartbeats 0 in
theorem e1623L:LowerBin2 0x555500005555 e1623S 0x1500005555 0x15500000155 5:=
  mkE (d:=e1623D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1419L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e567S:=[0x4000400000000,0x4400000000]
def e567B:Bound2:=(0x44004400000000,e567S,1,0x400000000,0x4400000000)
def e567D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e567L:LowerBin2 0x44004400000000 e567S 0x400000000 0x4400000000 1:=
  mkE (d:=e567D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e575S:=[0x1000100000000,0x1100000000]
def e575B:Bound2:=(0x11001100000000,e575S,1,0x1100000000,0x1001100000000)
def e575D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e575L:LowerBin2 0x11001100000000 e575S 0x1100000000 0x1001100000000 1:=
  mkE (d:=e575D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e627S:=[0x1000100000000,0x500000000]
def e627B:Bound2:=(0x5000500000000,e627S,1,0x500000000,0x1000500000000)
def e627D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e627L:LowerBin2 0x5000500000000 e627S 0x500000000 0x1000500000000 1:=
  mkE (d:=e627D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1335S:=[0x11001100000000,0x5000500000000,0x5500000000]
def e1335B:Bound2:=(0x55005500000000,e1335S,4,0x1500000000,0x1005500000000)
def e1335D:List Bound2:=[e567B,e575B,e619B,e627B]
set_option maxHeartbeats 0 in
theorem e1335L:LowerBin2 0x55005500000000 e1335S 0x1500000000 0x1005500000000 4:=
  mkE (d:=e1335D) (fr:=(unpackForestF 0x7 1 3)) (lk:=(unpackLinksF 0x9 0x7 2 1 3 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e567L (knownBin2_cons e575L (knownBin2_cons e619L (knownBin2_cons e627L knownBin2_nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1675S:=[0x1111111100000000,0x505050500000000,0x55005500000000,0x555500000000]
def e1675B:Bound2:=(0x5555555500000000,e1675S,5,0x1500000000,0x101015500000000)
def e1675D:List Bound2:=[e1335B]
set_option maxHeartbeats 0 in
theorem e1675L:LowerBin2 0x5555555500000000 e1675S 0x1500000000 0x101015500000000 5:=
  mkE (d:=e1675D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1335L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1579S:=[0x11001100110011,0x5000500050005,0x5500000055,0x550055]
def e1579B:Bound2:=(0x55005500550055,e1579S,5,0x1500000055,0x1005500110055)
def e1579D:List Bound2:=[e1043B]
set_option maxHeartbeats 0 in
theorem e1579L:LowerBin2 0x55005500550055 e1579S 0x1500000055 0x1005500110055 5:=
  mkE (d:=e1579D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1043L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1531S:=[0x101010101010101,0x11001100110011,0x111100001111,0x11111111]
def e1531B:Bound2:=(0x1111111111111111,e1531S,5,0x1100001111,0x101011101110111)
def e1531D:List Bound2:=[e975B]
set_option maxHeartbeats 0 in
theorem e1531L:LowerBin2 0x1111111111111111 e1531S 0x1100001111 0x101011101110111 5:=
  mkE (d:=e1531D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e975L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e383S:=[0x400000004,0x404]
def e383B:Bound2:=(0x40400000404,e383S,1,0x400000404,0x400000004)
def e383D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e383L:LowerBin2 0x40400000404 e383S 0x400000404 0x400000004 1:=
  mkE (d:=e383D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e983S:=[0x4000400040004,0x40400000404,0x4040404]
def e983B:Bound2:=(0x404040404040404,e983S,3,0x400000404,0x400000004)
def e983D:List Bound2:=[e383B]
set_option maxHeartbeats 0 in
theorem e983L:LowerBin2 0x404040404040404 e983S 0x400000404 0x400000004 3:=
  mkE (d:=e983D) (fr:=(unpackForestF 0x7 1 3)) (lk:=(unpackLinksF 0x9 0x7 2 1 3 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e383L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1523S:=[0x404040404040404,0x44004400440044,0x444400004444,0x44444444]
def e1523B:Bound2:=(0x4444444444444444,e1523S,4,0x400004444,0x4400000044)
def e1523D:List Bound2:=[e983B]
set_option maxHeartbeats 0 in
theorem e1523L:LowerBin2 0x4444444444444444 e1523S 0x400004444 0x4400000044 4:=
  mkE (d:=e1523D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e983L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1682S:=[0x11111111,0x5050505,0x550055,0x5555]
def e1682B:Bound2:=(0x55555555,e1682S,4,0,0x1110155)
def e1682D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1682L:LowerBin2 0x55555555 e1682S 0 0x1110155 4:=
  mkE (d:=e1682D) (fr:=(unpackForestF 0xf 1 4)) (lk:=(unpackLinksF 0x9 0xf 2 1 4 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1683S:=[0x11111111,0x5050505,0x550055,0x5555]
def e1683B:Bound2:=(0x55555555,e1683S,4,0x5555,0x1110155)
def e1683D:List Bound2:=[e1682B]
set_option maxHeartbeats 0 in
theorem e1683L:LowerBin2 0x55555555 e1683S 0x5555 0x1110155 4:=
  mkE (d:=e1683D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1682L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1547S:=[0x101010101010101,0x5000500050005,0x50500000505,0x5050505]
def e1547B:Bound2:=(0x505050505050505,e1547S,4,0x500000505,0x101010501010105)
def e1547D:List Bound2:=[e983B]
set_option maxHeartbeats 0 in
theorem e1547L:LowerBin2 0x505050505050505 e1547S 0x500000505 0x101010501010105 4:=
  mkE (d:=e1547D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e983L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1290S:=[0x1010101,0x50005,0x505]
def e1290B:Bound2:=(0x5050505,e1290S,2,0,0x1010105)
def e1290D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1290L:LowerBin2 0x5050505 e1290S 0 0x1010105 2:=
  mkE (d:=e1290D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1291S:=[0x1010101,0x50005,0x505]
def e1291B:Bound2:=(0x5050505,e1291S,2,0x505,0x1010105)
def e1291D:List Bound2:=[e1290B]
set_option maxHeartbeats 0 in
theorem e1291L:LowerBin2 0x5050505 e1291S 0x505 0x1010105 2:=
  mkE (d:=e1291D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1290L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1022S:=[0x1000100010001,0x1100000011,0x110011]
def e1022B:Bound2:=(0x11001100110011,e1022S,2,0,0x1001100110011)
def e1022D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1022L:LowerBin2 0x11001100110011 e1022S 0 0x1001100110011 2:=
  mkE (d:=e1022D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1023S:=[0x1000100010001,0x1100000011,0x110011]
def e1023B:Bound2:=(0x11001100110011,e1023S,2,0x1100000011,0x1001100110011)
def e1023D:List Bound2:=[e1022B]
set_option maxHeartbeats 0 in
theorem e1023L:LowerBin2 0x11001100110011 e1023S 0x1100000011 0x1001100110011 2:=
  mkE (d:=e1023D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1022L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1013S:=[0x4000400040004,0x4400000044,0x440044]
def e1013B:Bound2:=(0x44004400440044,e1013S,2,0x400000044,0)
def e1013D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1013L:LowerBin2 0x44004400440044 e1013S 0x400000044 0 2:=
  mkE (d:=e1013D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1015S:=[0x4000400040004,0x4400000044,0x440044]
def e1015B:Bound2:=(0x44004400440044,e1015S,2,0x400000044,0x4400000044)
def e1015D:List Bound2:=[e1013B]
set_option maxHeartbeats 0 in
theorem e1015L:LowerBin2 0x44004400440044 e1015S 0x400000044 0x4400000044 2:=
  mkE (d:=e1015D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1013L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1093S:=[0x40400000404,0x4400000044,0x4444]
def e1093B:Bound2:=(0x444400004444,e1093S,2,0x400004444,0)
def e1093D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1093L:LowerBin2 0x444400004444 e1093S 0x400004444 0 2:=
  mkE (d:=e1093D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1095S:=[0x40400000404,0x4400000044,0x4444]
def e1095B:Bound2:=(0x444400004444,e1095S,2,0x400004444,0x4400000044)
def e1095D:List Bound2:=[e1093B]
set_option maxHeartbeats 0 in
theorem e1095L:LowerBin2 0x444400004444 e1095S 0x400004444 0x4400000044 2:=
  mkE (d:=e1095D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1093L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e655S:=[0x10001,0x5]
def e655B:Bound2:=(0x50005,e655S,1,0x5,0x10005)
def e655D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e655L:LowerBin2 0x50005 e655S 0x5 0x10005 1:=
  mkE (d:=e655D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1103S:=[0x10100000101,0x1100000011,0x1111]
def e1103B:Bound2:=(0x111100001111,e1103S,2,0x1100001111,0x11100000111)
def e1103D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1103L:LowerBin2 0x111100001111 e1103S 0x1100001111 0x11100000111 2:=
  mkE (d:=e1103D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e967S:=[0x40004000400040,0x404000004040,0x40404040]
def e967B:Bound2:=(0x4040404040404040,e967S,2,0x4040,0x4000000040)
def e967D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e967L:LowerBin2 0x4040404040404040 e967S 0x4040 0x4000000040 2:=
  mkE (d:=e967D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1243S:=[0x101010100000000,0x11001100000000,0x111100000000]
def e1243B:Bound2:=(0x1111111100000000,e1243S,2,0x1100000000,0x101011100000000)
def e1243D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1243L:LowerBin2 0x1111111100000000 e1243S 0x1100000000 0x101011100000000 2:=
  mkE (d:=e1243D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1235S:=[0x404040400000000,0x44004400000000,0x444400000000]
def e1235B:Bound2:=(0x4444444400000000,e1235S,2,0x400000000,0x4400000000)
def e1235D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1235L:LowerBin2 0x4444444400000000 e1235S 0x400000000 0x4400000000 2:=
  mkE (d:=e1235D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e547S:=[0x40004,0x404]
def e547B:Bound2:=(0x4040404,e547S,1,0x404,0x4)
def e547D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e547L:LowerBin2 0x4040404 e547S 0x404 0x4 1:=
  mkE (d:=e547D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1275S:=[0x101010100000000,0x5000500000000,0x50500000000]
def e1275B:Bound2:=(0x505050500000000,e1275S,2,0x500000000,0x101010500000000)
def e1275D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1275L:LowerBin2 0x505050500000000 e1275S 0x500000000 0x101010500000000 2:=
  mkE (d:=e1275D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1127S:=[0x10100000101,0x500000005,0x505]
def e1127B:Bound2:=(0x50500000505,e1127S,2,0x500000505,0x10500000105)
def e1127D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1127L:LowerBin2 0x50500000505 e1127S 0x500000505 0x10500000105 2:=
  mkE (d:=e1127D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1755S:=[0x1111111111111111,0x505050505050505,0x55005500550055,0x555500005555,0x55555555]
def e1755B:Bound2:=(0x5555555555555555,e1755S,9,0x1500005555,0x101015501110155)
def e1755D:List Bound2:=[e1539B,e1623B,e1675B,e1579B,e1531B,e1523B,e1419B,e1683B,e1335B,e1547B,e1043B,e975B,e983B,e1291B,e1023B,e1015B,e1095B,e655B,e1103B,e967B,e1243B,e1235B,e1267B,e547B,e1275B,e375B,e1127B,e1283B,e1119B]
def e1755T:=dagTrace2F 0x5555555555555555 e1755S 8 (unpackForestF p2 10 11)
def e1755K:=(unpackLinksF p3 p4 16 6 11 10 7)
def e1755C:=dagCheckNode2F 0x5555555555555555 0x1500005555 0x101015501110155 e1755D 530 e1755T e1755K
set_option maxHeartbeats 0 in
theorem e1755R:dagCheckRoots2F 0x5555555555555555 0x1500005555 0x101015501110155 e1755D (dagRefF 530 e1755T e1755K 0) e1755S 8=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1755_0:treeBlockF 0 128 e1755C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1755_1:treeBlockF 128 256 e1755C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1755_2:treeBlockF 256 384 e1755C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1755_3:treeBlockF 384 512 e1755C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_e1755_4:treeBlockF 512 530 e1755C=true:=by decide +kernel
theorem n_e1755:∀ i,0 ≤ i → i < 530 → e1755C i=true:=(block_join (block_join (block_join (fun i h1 h2 => treeBlockF_at b_e1755_0 h1 h2) (fun i h1 h2 => treeBlockF_at b_e1755_1 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_e1755_2 h1 h2) (fun i h1 h2 => treeBlockF_at b_e1755_3 h1 h2))) (fun i h1 h2 => treeBlockF_at b_e1755_4 h1 h2))
theorem e1755L:LowerBin2 0x5555555555555555 e1755S 0x1500005555 0x101015501110155 9:=
  lowerDag2F (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1539L (knownBin2_cons e1623L (knownBin2_cons e1675L (knownBin2_cons e1579L (knownBin2_cons e1531L (knownBin2_cons e1523L (knownBin2_cons e1419L (knownBin2_cons e1683L (knownBin2_cons e1335L (knownBin2_cons e1547L (knownBin2_cons e1043L (knownBin2_cons e975L (knownBin2_cons e983L (knownBin2_cons e1291L (knownBin2_cons e1023L (knownBin2_cons e1015L (knownBin2_cons e1095L (knownBin2_cons e655L (knownBin2_cons e1103L (knownBin2_cons e967L (knownBin2_cons e1243L (knownBin2_cons e1235L (knownBin2_cons e1267L (knownBin2_cons e547L (knownBin2_cons e1275L (knownBin2_cons e375L (knownBin2_cons e1127L (knownBin2_cons e1283L (knownBin2_cons e1119L knownBin2_nil))))))))))))))))))))))))))))) (submask_all (by decide +kernel)) e1755R n_e1755
def e823S:=[0x1010,0x30]
def e823B:Bound2:=(0x3030,e823S,2,0x1030,0x10)
def e823D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e823L:LowerBin2 0x3030 e823S 0x1030 0x10 2:=
  mkE (d:=e823D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1315S:=[0x10101010,0x300030,0x3030]
def e1315B:Bound2:=(0x30303030,e1315S,3,0x1030,0x100010)
def e1315D:List Bound2:=[e823B]
set_option maxHeartbeats 0 in
theorem e1315L:LowerBin2 0x30303030 e1315S 0x1030 0x100010 3:=
  mkE (d:=e1315D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e823L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1143S:=[0x101000001010,0x3000000030,0x3030]
def e1143B:Bound2:=(0x303000003030,e1143S,3,0x3000001030,0x1000000010)
def e1143D:List Bound2:=[e823B]
set_option maxHeartbeats 0 in
theorem e1143L:LowerBin2 0x303000003030 e1143S 0x3000001030 0x1000000010 3:=
  mkE (d:=e1143D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e823L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1299S:=[0x1010101000000000,0x30003000000000,0x303000000000]
def e1299B:Bound2:=(0x3030303000000000,e1299S,2,0x3000000000,0x1000000000)
def e1299D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1299L:LowerBin2 0x3030303000000000 e1299S 0x3000000000 0x1000000000 2:=
  mkE (d:=e1299D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1074S:=[0x10001000100010,0x3000000030,0x300030]
def e1074B:Bound2:=(0x30003000300030,e1074S,2,0,0x1000100010)
def e1074D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1074L:LowerBin2 0x30003000300030 e1074S 0 0x1000100010 2:=
  mkE (d:=e1074D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1075S:=[0x10001000100010,0x3000000030,0x300030]
def e1075B:Bound2:=(0x30003000300030,e1075S,2,0x3000000030,0x1000100010)
def e1075D:List Bound2:=[e1074B]
set_option maxHeartbeats 0 in
theorem e1075L:LowerBin2 0x30003000300030 e1075S 0x3000000030 0x1000100010 2:=
  mkE (d:=e1075D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1074L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1555S:=[0x1010101010101010,0x30003000300030,0x303000003030,0x30303030]
def e1555B:Bound2:=(0x3030303030303030,e1555S,6,0x3000001030,0x1000100010)
def e1555D:List Bound2:=[e975B,e1315B,e1143B,e823B,e1299B,e1075B]
set_option maxHeartbeats 0 in
theorem e1555L:LowerBin2 0x3030303030303030 e1555S 0x3000001030 0x1000100010 6:=
  mkE (d:=e1555D) (fr:=(unpackForestF p5 3 9)) (lk:=(unpackLinksF 0xe38e2aa28301 p6 6 3 9 3 4)) (c:=7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e975L (knownBin2_cons e1315L (knownBin2_cons e1143L (knownBin2_cons e823L (knownBin2_cons e1299L (knownBin2_cons e1075L knownBin2_nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e959S:=[0x50,0x30]
def e959B:Bound2:=(0xf0,e959S,1,0x70,0x50)
def e959D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e959L:LowerBin2 0xf0 e959S 0x70 0x50 1:=
  mkE (d:=e959D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e694S:=[0x400040,0xc0]
def e694B:Bound2:=(0xc000c0,e694S,1,0,0x40)
def e694D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e694L:LowerBin2 0xc000c0 e694S 0 0x40 1:=
  mkE (d:=e694D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1403S:=[0x500050,0x300030,0xf0]
def e1403B:Bound2:=(0xf000f0,e1403S,4,0x70,0x100050)
def e1403D:List Bound2:=[e647B,e959B,e694B]
set_option maxHeartbeats 0 in
theorem e1403L:LowerBin2 0xf000f0 e1403S 0x70 0x100050 4:=
  mkE (d:=e1403D) (fr:=(unpackForestF 0xcbe2386c07 1 9)) (lk:=(unpackLinksF 0x10840e1 0xe5f08d0d807 5 2 9 2 3)) (c:=4) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e647L (knownBin2_cons e959L (knownBin2_cons e694L knownBin2_nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1479S:=[0x5050,0x3030,0xf0]
def e1479B:Bound2:=(0xf0f0,e1479S,3,0x5070,0x50)
def e1479D:List Bound2:=[e823B]
set_option maxHeartbeats 0 in
theorem e1479L:LowerBin2 0xf0f0 e1479S 0x5070 0x50 3:=
  mkE (d:=e1479D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e823L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1311S:=[0x40404040,0xc000c0,0xc0c0]
def e1311B:Bound2:=(0xc0c0c0c0,e1311S,2,0x4040,0x40)
def e1311D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1311L:LowerBin2 0xc0c0c0c0 e1311S 0x4040 0x40 2:=
  mkE (d:=e1311D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1711S:=[0x50505050,0x30303030,0xf000f0,0xf0f0]
def e1711B:Bound2:=(0xf0f0f0f0,e1711S,6,0x5070,0x100050)
def e1711D:List Bound2:=[e1403B,e1479B,e1315B,e823B,e1283B,e1311B]
set_option maxHeartbeats 0 in
theorem e1711L:LowerBin2 0xf0f0f0f0 e1711S 0x5070 0x100050 6:=
  mkE (d:=e1711D) (fr:=(unpackForestF p7 2 10)) (lk:=(unpackLinksF 0xe38e38e2a301 p8 6 3 10 3 4)) (c:=7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1403L (knownBin2_cons e1479L (knownBin2_cons e1315L (knownBin2_cons e823L (knownBin2_cons e1283L (knownBin2_cons e1311L knownBin2_nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1221S:=[0x5000000050,0x3000000030,0xf0]
def e1221B:Bound2:=(0xf0000000f0,e1221S,2,0x3000000070,0)
def e1221D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1221L:LowerBin2 0xf0000000f0 e1221S 0x3000000070 0 2:=
  mkE (d:=e1221D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1223S:=[0x5000000050,0x3000000030,0xf0]
def e1223B:Bound2:=(0xf0000000f0,e1223S,2,0x3000000070,0x5000000050)
def e1223D:List Bound2:=[e1221B]
set_option maxHeartbeats 0 in
theorem e1223L:LowerBin2 0xf0000000f0 e1223S 0x3000000070 0x5000000050 2:=
  mkE (d:=e1223D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1221L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1071S:=[0x40004000400040,0xc0000000c0,0xc000c0]
def e1071B:Bound2:=(0xc000c000c000c0,e1071S,2,0x40,0x4000000040)
def e1071D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1071L:LowerBin2 0xc000c000c000c0 e1071S 0x40 0x4000000040 2:=
  mkE (d:=e1071D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e667S:=[0x10001000000000,0x3000000000]
def e667B:Bound2:=(0x30003000000000,e667S,1,0x3000000000,0x1000000000)
def e667D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e667L:LowerBin2 0x30003000000000 e667S 0x3000000000 0x1000000000 1:=
  mkE (d:=e667D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1607S:=[0x50005000500050,0x30003000300030,0xf0000000f0,0xf000f0]
def e1607B:Bound2:=(0xf000f000f000f0,e1607S,6,0x3000000070,0x5000100050)
def e1607D:List Bound2:=[e1043B,e1403B,e1223B,e1075B,e1071B,e667B]
set_option maxHeartbeats 0 in
theorem e1607L:LowerBin2 0xf000f000f000f0 e1607S 0x3000000070 0x5000100050 6:=
  mkE (d:=e1607D) (fr:=(unpackForestF p9 2 10)) (lk:=(unpackLinksF 0x40810204064a4601 p10 7 3 10 3 4)) (c:=8) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1043L (knownBin2_cons e1403L (knownBin2_cons e1223L (knownBin2_cons e1075L (knownBin2_cons e1071L (knownBin2_cons e667L knownBin2_nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1767S:=[0x5050505050505050,0x3030303030303030,0xf000f000f000f0,0xf0f00000f0f0,0xf0f0f0f0]
def e1767B:Bound2:=(0xf0f0f0f0f0f0f0f0,e1767S,8,0x3000005070,0x5000100050)
def e1767D:List Bound2:=[e1555B,e1711B,e1607B,e1539B]
set_option maxHeartbeats 0 in
theorem e1767L:LowerBin2 0xf0f0f0f0f0f0f0f0 e1767S 0x3000005070 0x5000100050 8:=
  mkE (d:=e1767D) (fr:=(unpackForestF 0x1f 1 5)) (lk:=(unpackLinksF 0x9 0x1f 2 1 5 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1555L (knownBin2_cons e1711L (knownBin2_cons e1607L (knownBin2_cons e1539L knownBin2_nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1455S:=[0x1111,0x303,0x33]
def e1455B:Bound2:=(0x3333,e1455S,3,0x1333,0x111)
def e1455D:List Bound2:=[e823B]
set_option maxHeartbeats 0 in
theorem e1455L:LowerBin2 0x3333 e1455S 0x1333 0x111 3:=
  mkE (d:=e1455D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e823L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e907S:=[0x1100,0x300]
def e907B:Bound2:=(0x3300,e907S,2,0x1300,0x100)
def e907D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e907L:LowerBin2 0x3300 e907S 0x1300 0x100 2:=
  mkE (d:=e907D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1511S:=[0x5500,0x3300,0xf00]
def e1511B:Bound2:=(0xff00,e1511S,3,0x5f00,0x100)
def e1511D:List Bound2:=[e907B]
set_option maxHeartbeats 0 in
theorem e1511L:LowerBin2 0xff00 e1511S 0x5f00 0x100 3:=
  mkE (d:=e1511D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e907L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1513S:=[0x55,0x33,0xf]
def e1513B:Bound2:=(0xff,e1513S,2,0x7f,0)
def e1513D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1513L:LowerBin2 0xff e1513S 0x7f 0 2:=
  mkE (d:=e1513D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1515S:=[0x55,0x33,0xf]
def e1515B:Bound2:=(0xff,e1515S,2,0x7f,0x55)
def e1515D:List Bound2:=[e1513B]
set_option maxHeartbeats 0 in
theorem e1515L:LowerBin2 0xff e1515S 0x7f 0x55 2:=
  mkE (d:=e1515D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1513L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1451S:=[0x4444,0xc0c,0xcc]
def e1451B:Bound2:=(0xcccc,e1451S,2,0x4c4c,0x44)
def e1451D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1451L:LowerBin2 0xcccc e1451S 0x4c4c 0x44 2:=
  mkE (d:=e1451D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1747S:=[0x5555,0x3333,0xf0f,0xff]
def e1747B:Bound2:=(0xffff,e1747S,6,0x5f7f,0x155)
def e1747D:List Bound2:=[e1479B,e1455B,e1511B,e1515B,e907B,e823B,e1451B,e959B]
set_option maxHeartbeats 0 in
theorem e1747L:LowerBin2 0xffff e1747S 0x5f7f 0x155 6:=
  mkE (d:=e1747D) (fr:=(unpackForestF p11 4 10)) (lk:=(unpackLinksF p12 p13 8 3 10 5 4)) (c:=19) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1479L (knownBin2_cons e1455L (knownBin2_cons e1511L (knownBin2_cons e1515L (knownBin2_cons e907L (knownBin2_cons e823L (knownBin2_cons e1451L (knownBin2_cons e959L knownBin2_nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1731S:=[0x550055,0x330033,0xf000f,0xff]
def e1731B:Bound2:=(0xff00ff,e1731S,5,0x7f,0x110055)
def e1731D:List Bound2:=[e1403B]
set_option maxHeartbeats 0 in
theorem e1731L:LowerBin2 0xff00ff e1731S 0x7f 0x110055 5:=
  mkE (d:=e1731D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1403L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1371S:=[0x11001100,0x3000300,0x3300]
def e1371B:Bound2:=(0x33003300,e1371S,3,0x1300,0x1000100)
def e1371D:List Bound2:=[e907B]
set_option maxHeartbeats 0 in
theorem e1371L:LowerBin2 0x33003300 e1371S 0x1300 0x1000100 3:=
  mkE (d:=e1371D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e907L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1699S:=[0x11111111,0x3030303,0x330033,0x3333]
def e1699B:Bound2:=(0x33333333,e1699S,4,0x1333,0x1110111)
def e1699D:List Bound2:=[e1371B]
set_option maxHeartbeats 0 in
theorem e1699L:LowerBin2 0x33333333 e1699S 0x1333 0x1110111 4:=
  mkE (d:=e1699D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1371L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e911S:=[0x44,0xc]
def e911B:Bound2:=(0xcc,e911S,1,0x4c,0x44)
def e911D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e911L:LowerBin2 0xcc e911S 0x4c 0x44 1:=
  mkE (d:=e911D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1375S:=[0x440044,0xc000c,0xcc]
def e1375B:Bound2:=(0xcc00cc,e1375S,3,0x4c,0x44)
def e1375D:List Bound2:=[e911B]
set_option maxHeartbeats 0 in
theorem e1375L:LowerBin2 0xcc00cc e1375S 0x4c 0x44 3:=
  mkE (d:=e1375D) (fr:=(unpackForestF 0x7 1 3)) (lk:=(unpackLinksF 0x9 0x7 2 1 3 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e911L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1695S:=[0x44444444,0xc0c0c0c,0xcc00cc,0xcccc]
def e1695B:Bound2:=(0xcccccccc,e1695S,4,0x4c4c,0x44)
def e1695D:List Bound2:=[e1375B]
set_option maxHeartbeats 0 in
theorem e1695L:LowerBin2 0xcccccccc e1695S 0x4c4c 0x44 4:=
  mkE (d:=e1695D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1375L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1727S:=[0x55005500,0x33003300,0xf000f00,0xff00]
def e1727B:Bound2:=(0xff00ff00,e1727S,4,0x5f00,0x1000100)
def e1727D:List Bound2:=[e1371B]
set_option maxHeartbeats 0 in
theorem e1727L:LowerBin2 0xff00ff00 e1727S 0x5f00 0x1000100 4:=
  mkE (d:=e1727D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1371L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1714S:=[0x5050505,0x3030303,0xf000f,0xf0f]
def e1714B:Bound2:=(0xf0f0f0f,e1714S,3,0,0x1010105)
def e1714D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1714L:LowerBin2 0xf0f0f0f e1714S 0 0x1010105 3:=
  mkE (d:=e1714D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1715S:=[0x5050505,0x3030303,0xf000f,0xf0f]
def e1715B:Bound2:=(0xf0f0f0f,e1715S,3,0xf0f,0x1010105)
def e1715D:List Bound2:=[e1714B]
set_option maxHeartbeats 0 in
theorem e1715L:LowerBin2 0xf0f0f0f e1715S 0xf0f 0x1010105 3:=
  mkE (d:=e1715D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1714L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1795S:=[0x55555555,0x33333333,0xf0f0f0f,0xff00ff,0xffff]
def e1795B:Bound2:=(0xffffffff,e1795S,8,0x5f7f,0x1110155)
def e1795D:List Bound2:=[e1711B,e1747B,e1731B,e1699B,e1695B,e1727B,e1683B,e1371B,e1715B,e1375B,e1311B]
set_option maxHeartbeats 0 in
theorem e1795L:LowerBin2 0xffffffff e1795S 0x5f7f 0x1110155 8:=
  mkE (d:=e1795D) (fr:=(unpackForestF p14 4 10)) (lk:=(unpackLinksF p15 p16 8 4 10 4 5)) (c:=14) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1711L (knownBin2_cons e1747L (knownBin2_cons e1731L (knownBin2_cons e1699L (knownBin2_cons e1695L (knownBin2_cons e1727L (knownBin2_cons e1683L (knownBin2_cons e1371L (knownBin2_cons e1715L (knownBin2_cons e1375L (knownBin2_cons e1311L knownBin2_nil))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1191S:=[0x110000001100,0x30000000300,0x3300]
def e1191B:Bound2:=(0x330000003300,e1191S,3,0x1300,0x10000000100)
def e1191D:List Bound2:=[e907B]
set_option maxHeartbeats 0 in
theorem e1191L:LowerBin2 0x330000003300 e1191S 0x1300 0x10000000100 3:=
  mkE (d:=e1191D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e907L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1635S:=[0x111100001111,0x30300000303,0x3300000033,0x3333]
def e1635B:Bound2:=(0x333300003333,e1635S,5,0x3300001333,0x11100000111)
def e1635D:List Bound2:=[e1191B,e1143B,e1455B]
set_option maxHeartbeats 0 in
theorem e1635L:LowerBin2 0x333300003333 e1635S 0x3300001333 0x11100000111 5:=
  mkE (d:=e1635D) (fr:=(unpackForestF 0xf 1 4)) (lk:=(unpackLinksF 0x9 0xf 2 1 4 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1191L (knownBin2_cons e1143L (knownBin2_cons e1455L knownBin2_nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1439S:=[0x444400000000,0xc0c00000000,0xcc00000000]
def e1439B:Bound2:=(0xcccc00000000,e1439S,2,0xc00000000,0x4400000000)
def e1439D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1439L:LowerBin2 0xcccc00000000 e1439S 0xc00000000 0x4400000000 2:=
  mkE (d:=e1439D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1193S:=[0x4400000044,0xc0000000c,0xcc]
def e1193B:Bound2:=(0xcc000000cc,e1193S,2,0xc0000004c,0)
def e1193D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1193L:LowerBin2 0xcc000000cc e1193S 0xc0000004c 0 2:=
  mkE (d:=e1193D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1195S:=[0x4400000044,0xc0000000c,0xcc]
def e1195B:Bound2:=(0xcc000000cc,e1195S,2,0xc0000004c,0x4400000044)
def e1195D:List Bound2:=[e1193B]
set_option maxHeartbeats 0 in
theorem e1195L:LowerBin2 0xcc000000cc e1195S 0xc0000004c 0x4400000044 2:=
  mkE (d:=e1195D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1193L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1139S:=[0x404000004040,0xc0000000c0,0xc0c0]
def e1139B:Bound2:=(0xc0c00000c0c0,e1139S,2,0x4040,0x4000000040)
def e1139D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1139L:LowerBin2 0xc0c00000c0c0 e1139S 0x4040 0x4000000040 2:=
  mkE (d:=e1139D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1147S:=[0x40400000404,0xc0000000c,0xc0c]
def e1147B:Bound2:=(0xc0c00000c0c,e1147S,2,0xc00000c0c,0x400000004)
def e1147D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1147L:LowerBin2 0xc0c00000c0c e1147S 0xc00000c0c 0x400000004 2:=
  mkE (d:=e1147D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1631S:=[0x444400004444,0xc0c00000c0c,0xcc000000cc,0xcccc]
def e1631B:Bound2:=(0xcccc0000cccc,e1631S,5,0xc00004c4c,0x4400000044)
def e1631D:List Bound2:=[e1439B,e1195B,e1139B,e1147B,e1095B,e1451B]
set_option maxHeartbeats 0 in
theorem e1631L:LowerBin2 0xcccc0000cccc e1631S 0xc00004c4c 0x4400000044 5:=
  mkE (d:=e1631D) (fr:=(unpackForestF 0xccc0f 1 9)) (lk:=(unpackLinksF 0x119 0xccc0f 3 1 9 1 2)) (c:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1439L (knownBin2_cons e1195L (knownBin2_cons e1139L (knownBin2_cons e1147L (knownBin2_cons e1095L (knownBin2_cons e1451L knownBin2_nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1647S:=[0x505000005050,0x303000003030,0xf0000000f0,0xf0f0]
def e1647B:Bound2:=(0xf0f00000f0f0,e1647S,4,0x3000005070,0x5000000050)
def e1647D:List Bound2:=[e1143B]
set_option maxHeartbeats 0 in
theorem e1647L:LowerBin2 0xf0f00000f0f0 e1647S 0x3000005070 0x5000000050 4:=
  mkE (d:=e1647D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1143L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1663S:=[0x550000005500,0x330000003300,0xf0000000f00,0xff00]
def e1663B:Bound2:=(0xff000000ff00,e1663S,4,0x5f00,0x10000000100)
def e1663D:List Bound2:=[e1191B]
set_option maxHeartbeats 0 in
theorem e1663L:LowerBin2 0xff000000ff00 e1663S 0x5f00 0x10000000100 4:=
  mkE (d:=e1663D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1191L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1617S:=[0x222200002222,0xa0a00000a0a,0xaa000000aa,0xaaaa]
def e1617B:Bound2:=(0xaaaa0000aaaa,e1617S,4,0x2a00000a2a,0)
def e1617D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1617L:LowerBin2 0xaaaa0000aaaa e1617S 0x2a00000a2a 0 4:=
  mkE (d:=e1617D) (fr:=(unpackForestF 0xf 1 4)) (lk:=(unpackLinksF 0x9 0xf 2 1 4 1 2)) (c:=1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1651S:=[0x50500000505,0x30300000303,0xf0000000f,0xf0f]
def e1651B:Bound2:=(0xf0f00000f0f,e1651S,3,0xf00000f0f,0x10500000105)
def e1651D:List Bound2:=[e1127B]
set_option maxHeartbeats 0 in
theorem e1651L:LowerBin2 0xf0f00000f0f e1651S 0xf00000f0f 0x10500000105 3:=
  mkE (d:=e1651D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1127L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1665S:=[0x5500000055,0x3300000033,0xf0000000f,0xff]
def e1665B:Bound2:=(0xff000000ff,e1665S,3,0x3f0000007f,0)
def e1665D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1665L:LowerBin2 0xff000000ff e1665S 0x3f0000007f 0 3:=
  mkE (d:=e1665D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1667S:=[0x5500000055,0x3300000033,0xf0000000f,0xff]
def e1667B:Bound2:=(0xff000000ff,e1667S,3,0x3f0000007f,0x5500000055)
def e1667D:List Bound2:=[e1665B]
set_option maxHeartbeats 0 in
theorem e1667L:LowerBin2 0xff000000ff e1667S 0x3f0000007f 0x5500000055 3:=
  mkE (d:=e1667D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1665L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1739S:=[0x555500000000,0x333300000000,0xf0f00000000,0xff00000000]
def e1739B:Bound2:=(0xffff00000000,e1739S,5,0x3f00000000,0x15500000000)
def e1739D:List Bound2:=[e1419B]
set_option maxHeartbeats 0 in
theorem e1739L:LowerBin2 0xffff00000000 e1739S 0x3f00000000 0x15500000000 5:=
  mkE (d:=e1739D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1419L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1787S:=[0x555500005555,0x333300003333,0xf0f00000f0f,0xff000000ff,0xffff]
def e1787B:Bound2:=(0xffff0000ffff,e1787S,8,0x3f00005f7f,0x15500000155)
def e1787D:List Bound2:=[e1747B,e1623B,e1635B,e1631B,e1647B,e1663B,e1617B,e1651B,e1667B,e1127B,e1119B,e1143B,e1223B,e1739B]
set_option maxHeartbeats 0 in
theorem e1787L:LowerBin2 0xffff0000ffff e1787S 0x3f00005f7f 0x15500000155 8:=
  mkE (d:=e1787D) (fr:=(unpackForestF p17 4 10)) (lk:=(unpackLinksF p18 p19 9 4 10 5 5)) (c:=21) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1747L (knownBin2_cons e1623L (knownBin2_cons e1635L (knownBin2_cons e1631L (knownBin2_cons e1647L (knownBin2_cons e1663L (knownBin2_cons e1617L (knownBin2_cons e1651L (knownBin2_cons e1667L (knownBin2_cons e1127L (knownBin2_cons e1119L (knownBin2_cons e1143L (knownBin2_cons e1223L (knownBin2_cons e1739L knownBin2_nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1587S:=[0x1100110011001100,0x300030003000300,0x330000003300,0x33003300]
def e1587B:Bound2:=(0x3300330033003300,e1587S,4,0x1300,0x100010001000100)
def e1587D:List Bound2:=[e1191B]
set_option maxHeartbeats 0 in
theorem e1587L:LowerBin2 0x3300330033003300 e1587S 0x1300 0x100010001000100 4:=
  mkE (d:=e1587D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1191L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1594S:=[0x11001100110011,0x3000300030003,0x3300000033,0x330033]
def e1594B:Bound2:=(0x33003300330033,e1594S,3,0,0x1001100110011)
def e1594D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1594L:LowerBin2 0x33003300330033 e1594S 0 0x1001100110011 3:=
  mkE (d:=e1594D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1595S:=[0x11001100110011,0x3000300030003,0x3300000033,0x330033]
def e1595B:Bound2:=(0x33003300330033,e1595S,3,0x3300000033,0x1001100110011)
def e1595D:List Bound2:=[e1594B]
set_option maxHeartbeats 0 in
theorem e1595L:LowerBin2 0x33003300330033 e1595S 0x3300000033 0x1001100110011 3:=
  mkE (d:=e1595D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1594L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1690S:=[0x1111111100000000,0x303030300000000,0x33003300000000,0x333300000000]
def e1690B:Bound2:=(0x3333333300000000,e1690S,3,0,0x101011100000000)
def e1690D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1690L:LowerBin2 0x3333333300000000 e1690S 0 0x101011100000000 3:=
  mkE (d:=e1690D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1691S:=[0x1111111100000000,0x303030300000000,0x33003300000000,0x333300000000]
def e1691B:Bound2:=(0x3333333300000000,e1691S,3,0x3300000000,0x101011100000000)
def e1691D:List Bound2:=[e1690B]
set_option maxHeartbeats 0 in
theorem e1691L:LowerBin2 0x3333333300000000 e1691S 0x3300000000 0x101011100000000 3:=
  mkE (d:=e1691D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1690L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1442S:=[0x111100000000,0x30300000000,0x3300000000]
def e1442B:Bound2:=(0x333300000000,e1442S,2,0,0x11100000000)
def e1442D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1442L:LowerBin2 0x333300000000 e1442S 0 0x11100000000 2:=
  mkE (d:=e1442D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1443S:=[0x111100000000,0x30300000000,0x3300000000]
def e1443B:Bound2:=(0x333300000000,e1443S,2,0x3300000000,0x11100000000)
def e1443D:List Bound2:=[e1442B]
set_option maxHeartbeats 0 in
theorem e1443L:LowerBin2 0x333300000000 e1443S 0x3300000000 0x11100000000 2:=
  mkE (d:=e1443D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1442L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1362S:=[0x11001100000000,0x3000300000000,0x3300000000]
def e1362B:Bound2:=(0x33003300000000,e1362S,2,0,0x1001100000000)
def e1362D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1362L:LowerBin2 0x33003300000000 e1362S 0 0x1001100000000 2:=
  mkE (d:=e1362D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1363S:=[0x11001100000000,0x3000300000000,0x3300000000]
def e1363B:Bound2:=(0x33003300000000,e1363S,2,0x3300000000,0x1001100000000)
def e1363D:List Bound2:=[e1362B]
set_option maxHeartbeats 0 in
theorem e1363L:LowerBin2 0x33003300000000 e1363S 0x3300000000 0x1001100000000 2:=
  mkE (d:=e1363D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1362L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1763S:=[0x1111111111111111,0x303030303030303,0x33003300330033,0x333300003333,0x33333333]
def e1763B:Bound2:=(0x3333333333333333,e1763S,8,0x3300001333,0x101011101110111)
def e1763D:List Bound2:=[e1555B,e1531B,e1635B,e1699B,e1587B,e1595B,e1455B,e1371B,e1191B,e1691B,e907B,e1443B,e1103B,e1363B,e727B,e1299B]
set_option maxHeartbeats 0 in
theorem e1763L:LowerBin2 0x3333333333333333 e1763S 0x3300001333 0x101011101110111 8:=
  mkE (d:=e1763D) (fr:=(unpackForestF p20 6 10)) (lk:=(unpackLinksF p21 p22 10 4 10 6 5)) (c:=46) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1555L (knownBin2_cons e1531L (knownBin2_cons e1635L (knownBin2_cons e1699L (knownBin2_cons e1587L (knownBin2_cons e1595L (knownBin2_cons e1455L (knownBin2_cons e1371L (knownBin2_cons e1191L (knownBin2_cons e1691L (knownBin2_cons e907L (knownBin2_cons e1443L (knownBin2_cons e1103L (knownBin2_cons e1363L (knownBin2_cons e727L (knownBin2_cons e1299L knownBin2_nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1559S:=[0x404040404040404,0xc000c000c000c,0xc0c00000c0c,0xc0c0c0c]
def e1559B:Bound2:=(0xc0c0c0c0c0c0c0c,e1559S,4,0xc00000c0c,0x400000004)
def e1559D:List Bound2:=[e983B]
set_option maxHeartbeats 0 in
theorem e1559L:LowerBin2 0xc0c0c0c0c0c0c0c e1559S 0xc00000c0c 0x400000004 4:=
  mkE (d:=e1559D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e983L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1591S:=[0x44004400440044,0xc000c000c000c,0xcc000000cc,0xcc00cc]
def e1591B:Bound2:=(0xcc00cc00cc00cc,e1591S,4,0xc0000004c,0x4400000044)
def e1591D:List Bound2:=[e1375B]
set_option maxHeartbeats 0 in
theorem e1591L:LowerBin2 0xcc00cc00cc00cc e1591S 0xc0000004c 0x4400000044 4:=
  mkE (d:=e1591D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1375L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1551S:=[0x4040404040404040,0xc000c000c000c0,0xc0c00000c0c0,0xc0c0c0c0]
def e1551B:Bound2:=(0xc0c0c0c0c0c0c0c0,e1551S,3,0x4040,0x4000000040)
def e1551D:List Bound2:=[e1139B]
set_option maxHeartbeats 0 in
theorem e1551L:LowerBin2 0xc0c0c0c0c0c0c0c0 e1551S 0x4040 0x4000000040 3:=
  mkE (d:=e1551D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1139L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1359S:=[0x44004400000000,0xc000c00000000,0xcc00000000]
def e1359B:Bound2:=(0xcc00cc00000000,e1359S,2,0xc00000000,0x4400000000)
def e1359D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1359L:LowerBin2 0xcc00cc00000000 e1359S 0xc00000000 0x4400000000 2:=
  mkE (d:=e1359D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1687S:=[0x4444444400000000,0xc0c0c0c00000000,0xcc00cc00000000,0xcccc00000000]
def e1687B:Bound2:=(0xcccccccc00000000,e1687S,3,0xc00000000,0x4400000000)
def e1687D:List Bound2:=[e1359B]
set_option maxHeartbeats 0 in
theorem e1687L:LowerBin2 0xcccccccc00000000 e1687S 0xc00000000 0x4400000000 3:=
  mkE (d:=e1687D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1359L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1759S:=[0x4444444444444444,0xc0c0c0c0c0c0c0c,0xcc00cc00cc00cc,0xcccc0000cccc,0xcccccccc]
def e1759B:Bound2:=(0xcccccccccccccccc,e1759S,7,0xc00004c4c,0x4400000044)
def e1759D:List Bound2:=[e1631B,e1695B,e1523B,e1559B,e1591B,e1551B,e1687B,e983B,e1375B]
set_option maxHeartbeats 0 in
theorem e1759L:LowerBin2 0xcccccccccccccccc e1759S 0xc00004c4c 0x4400000044 7:=
  mkE (d:=e1759D) (fr:=(unpackForestF p23 3 10)) (lk:=(unpackLinksF 0xe38e31a68301 p24 6 3 10 3 4)) (c:=7) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1631L (knownBin2_cons e1695L (knownBin2_cons e1523L (knownBin2_cons e1559L (knownBin2_cons e1591L (knownBin2_cons e1551L (knownBin2_cons e1687L (knownBin2_cons e983L (knownBin2_cons e1375L knownBin2_nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1779S:=[0x55005500550055,0x33003300330033,0xf000f000f000f,0xff000000ff,0xff00ff]
def e1779B:Bound2:=(0xff00ff00ff00ff,e1779S,7,0x3f0000007f,0x1005500110055)
def e1779D:List Bound2:=[e1607B]
set_option maxHeartbeats 0 in
theorem e1779L:LowerBin2 0xff00ff00ff00ff e1779S 0x3f0000007f 0x1005500110055 7:=
  mkE (d:=e1779D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1607L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1791S:=[0x5555555500000000,0x3333333300000000,0xf0f0f0f00000000,0xff00ff00000000,0xffff00000000]
def e1791B:Bound2:=(0xffffffff00000000,e1791S,6,0x3f00000000,0x101015500000000)
def e1791D:List Bound2:=[e1675B]
set_option maxHeartbeats 0 in
theorem e1791L:LowerBin2 0xffffffff00000000 e1791S 0x3f00000000 0x101015500000000 6:=
  mkE (d:=e1791D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1675L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1723S:=[0x55005500000000,0x33003300000000,0xf000f00000000,0xff00000000]
def e1723B:Bound2:=(0xff00ff00000000,e1723S,5,0x3f00000000,0x1005500000000)
def e1723D:List Bound2:=[e1335B]
set_option maxHeartbeats 0 in
theorem e1723L:LowerBin2 0xff00ff00000000 e1723S 0x3f00000000 0x1005500000000 5:=
  mkE (d:=e1723D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1335L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1775S:=[0x5500550055005500,0x3300330033003300,0xf000f000f000f00,0xff000000ff00,0xff00ff00]
def e1775B:Bound2:=(0xff00ff00ff00ff00,e1775S,5,0x5f00,0x100010001000100)
def e1775D:List Bound2:=[e1587B]
set_option maxHeartbeats 0 in
theorem e1775L:LowerBin2 0xff00ff00ff00ff00 e1775S 0x5f00 0x100010001000100 5:=
  mkE (d:=e1775D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1587L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1771S:=[0x505050505050505,0x303030303030303,0xf000f000f000f,0xf0f00000f0f,0xf0f0f0f]
def e1771B:Bound2:=(0xf0f0f0f0f0f0f0f,e1771S,5,0xf00000f0f,0x101010501010105)
def e1771D:List Bound2:=[e1547B]
set_option maxHeartbeats 0 in
theorem e1771L:LowerBin2 0xf0f0f0f0f0f0f0f e1771S 0xf00000f0f 0x101010501010105 5:=
  mkE (d:=e1771D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1547L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1706S:=[0x505050500000000,0x303030300000000,0xf000f00000000,0xf0f00000000]
def e1706B:Bound2:=(0xf0f0f0f00000000,e1706S,3,0,0x101010500000000)
def e1706D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1706L:LowerBin2 0xf0f0f0f00000000 e1706S 0 0x101010500000000 3:=
  mkE (d:=e1706D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1707S:=[0x505050500000000,0x303030300000000,0xf000f00000000,0xf0f00000000]
def e1707B:Bound2:=(0xf0f0f0f00000000,e1707S,3,0xf00000000,0x101010500000000)
def e1707D:List Bound2:=[e1706B]
set_option maxHeartbeats 0 in
theorem e1707L:LowerBin2 0xf0f0f0f00000000 e1707S 0xf00000000 0x101010500000000 3:=
  mkE (d:=e1707D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1706L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1749S:=[0x2222222222222222,0xa0a0a0a0a0a0a0a,0xaa00aa00aa00aa,0xaaaa0000aaaa,0xaaaaaaaa]
def e1749B:Bound2:=(0xaaaaaaaaaaaaaaaa,e1749S,5,0x2a00000a2a,0)
def e1749D:List Bound2:=[e1617B]
set_option maxHeartbeats 0 in
theorem e1749L:LowerBin2 0xaaaaaaaaaaaaaaaa e1749S 0x2a00000a2a 0 5:=
  mkE (d:=e1749D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1617L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1387S:=[0x50005000000000,0x30003000000000,0xf000000000]
def e1387B:Bound2:=(0xf000f000000000,e1387S,2,0x3000000000,0x5000000000)
def e1387D:List Bound2:=[]
set_option maxHeartbeats 0 in
theorem e1387L:LowerBin2 0xf000f000000000 e1387S 0x3000000000 0x5000000000 2:=
  mkE (d:=e1387D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) knownBin2_nil (by decide +kernel) (by decide +kernel) (by decide +kernel)
def e1703S:=[0x5050505000000000,0x3030303000000000,0xf000f000000000,0xf0f000000000]
def e1703B:Bound2:=(0xf0f0f0f000000000,e1703S,3,0x3000000000,0x5000000000)
def e1703D:List Bound2:=[e1387B]
set_option maxHeartbeats 0 in
theorem e1703L:LowerBin2 0xf0f0f0f000000000 e1703S 0x3000000000 0x5000000000 3:=
  mkE (d:=e1703D) (fr:=(fun _ => (0,0))) (lk:=(fun _ _ => none)) (c:=0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1387L knownBin2_nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def rbD:List Bound2:=[e1755B,e1767B,e1795B,e1787B,e1763B,e1759B,e1779B,e1607B,e1791B,e1723B,e1775B,e1771B,e1739B,e1711B,e1727B,e1747B,e1559B,e1731B,e1555B,e1371B,e1647B,e1587B,e1143B,e1635B,e1631B,e1479B,e1551B,e1663B,e1699B,e1191B,e1403B,e1455B,e1667B,e1707B,e1315B,e1591B,e1651B,e1715B]
def rbT:=dagTrace2F fullMask crootStock 10 (unpackForestF p25 8 11)
def rbK:=(unpackLinksF p26 p27 14 5 11 8 6)
def rbC:=dagCheckNode2F fullMask 0x3f00005f7f 0x101015501110155 rbD 163 rbT rbK
set_option maxHeartbeats 0 in
theorem rbR:dagCheckRoots2F fullMask 0x3f00005f7f 0x101015501110155 rbD (dagRefF 163 rbT rbK 0) crootStock 10=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_rb_0:treeBlockF 0 128 rbC=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_rb_1:treeBlockF 128 163 rbC=true:=by decide +kernel
theorem n_rb:∀ i,0 ≤ i → i < 163 → rbC i=true:=(block_join (fun i h1 h2 => treeBlockF_at b_rb_0 h1 h2) (fun i h1 h2 => treeBlockF_at b_rb_1 h1 h2))
theorem root_bin_low:LowerBin2 fullMask crootStock (canon fullMask 0x3f00005f7f) (canon fullMask 0xfefefeaafeeefeaa) (12-1):=
  lowerDag2F (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (knownBin2_cons e1755L (knownBin2_cons e1767L (knownBin2_cons e1795L (knownBin2_cons e1787L (knownBin2_cons e1763L (knownBin2_cons e1759L (knownBin2_cons e1779L (knownBin2_cons e1607L (knownBin2_cons e1791L (knownBin2_cons e1723L (knownBin2_cons e1775L (knownBin2_cons e1771L (knownBin2_cons e1739L (knownBin2_cons e1711L (knownBin2_cons e1727L (knownBin2_cons e1747L (knownBin2_cons e1559L (knownBin2_cons e1731L (knownBin2_cons e1555L (knownBin2_cons e1371L (knownBin2_cons e1647L (knownBin2_cons e1587L (knownBin2_cons e1143L (knownBin2_cons e1635L (knownBin2_cons e1631L (knownBin2_cons e1479L (knownBin2_cons e1551L (knownBin2_cons e1663L (knownBin2_cons e1699L (knownBin2_cons e1191L (knownBin2_cons e1403L (knownBin2_cons e1455L (knownBin2_cons e1667L (knownBin2_cons e1707L (knownBin2_cons e1315L (knownBin2_cons e1591L (knownBin2_cons e1651L (knownBin2_cons e1715L knownBin2_nil)))))))))))))))))))))))))))))))))))))) (submask_all (by decide +kernel)) rbR n_rb
def r1D:List Bound2:=[e1755B,e1767B,e1795B,e1787B,e1763B,e1759B,e1779B,e1723B,e1607B,e1791B,e1747B,e1775B,e1555B,e1711B,e1739B,e1727B,e1771B,e1547B,e1335B,e1419B,e1731B,e1559B,e1631B,e1587B,e1623B,e1663B,e1749B,e1531B,e1579B,e1635B,e1371B,e1191B,e1551B,e983B,e1511B,e1675B,e1683B,e1703B,e1651B,e1539B,e1043B,e1667B,e975B,e1591B,e1375B,e1707B,e1455B,e1617B,e1403B,e1595B,e1699B,e1315B,e1687B,e1695B,e1715B,e1143B,e1647B,e1479B,e1523B]
def r1T:=dagTrace1NF fullMask rawStock 11 (unpackForestF p28 13 10)
def r1K:=(unpackLinksF p29 p30 20 6 10 13 7)
def r1C:=dagCheckNode1NF fullMask 0x3f00005f7f 0xfefefeaafeeefeaa 0x3f00005f7f 0x101015501110155 r1D 7164 r1T r1K
set_option maxHeartbeats 0 in
theorem r1R:dagCheckRoots1NF fullMask 0x3f00005f7f 0xfefefeaafeeefeaa 0x3f00005f7f 0x101015501110155 r1D (dagRefF 7164 r1T r1K 0) rawStock 11=true:=by decide +kernel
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
theorem b_r1_21:treeBlockF 2688 2816 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_22:treeBlockF 2816 2944 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_23:treeBlockF 2944 3072 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_24:treeBlockF 3072 3200 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_25:treeBlockF 3200 3328 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_26:treeBlockF 3328 3456 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_27:treeBlockF 3456 3584 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_28:treeBlockF 3584 3712 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_29:treeBlockF 3712 3840 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_30:treeBlockF 3840 3968 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_31:treeBlockF 3968 4096 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_32:treeBlockF 4096 4224 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_33:treeBlockF 4224 4352 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_34:treeBlockF 4352 4480 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_35:treeBlockF 4480 4608 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_36:treeBlockF 4608 4736 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_37:treeBlockF 4736 4864 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_38:treeBlockF 4864 4992 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_39:treeBlockF 4992 5120 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_40:treeBlockF 5120 5248 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_41:treeBlockF 5248 5376 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_42:treeBlockF 5376 5504 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_43:treeBlockF 5504 5632 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_44:treeBlockF 5632 5760 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_45:treeBlockF 5760 5888 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_46:treeBlockF 5888 6016 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_47:treeBlockF 6016 6144 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_48:treeBlockF 6144 6272 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_49:treeBlockF 6272 6400 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_50:treeBlockF 6400 6528 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_51:treeBlockF 6528 6656 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_52:treeBlockF 6656 6784 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_53:treeBlockF 6784 6912 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_54:treeBlockF 6912 7040 r1C=true:=by decide +kernel
set_option maxHeartbeats 0 in
theorem b_r1_55:treeBlockF 7040 7164 r1C=true:=by decide +kernel
theorem n_r1:∀ i,0 ≤ i → i < 7164 → r1C i=true:=(block_join (block_join (block_join (block_join (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_0 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_1 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_2 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_3 h1 h2))) (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_4 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_5 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_6 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_7 h1 h2)))) (block_join (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_8 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_9 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_10 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_11 h1 h2))) (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_12 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_13 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_14 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_15 h1 h2))))) (block_join (block_join (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_16 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_17 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_18 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_19 h1 h2))) (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_20 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_21 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_22 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_23 h1 h2)))) (block_join (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_24 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_25 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_26 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_27 h1 h2))) (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_28 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_29 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_30 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_31 h1 h2)))))) (block_join (block_join (block_join (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_32 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_33 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_34 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_35 h1 h2))) (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_36 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_37 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_38 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_39 h1 h2)))) (block_join (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_40 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_41 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_42 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_43 h1 h2))) (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_44 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_45 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_46 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_47 h1 h2))))) (block_join (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_48 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_49 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_50 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_51 h1 h2))) (block_join (block_join (fun i h1 h2 => treeBlockF_at b_r1_52 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_53 h1 h2)) (block_join (fun i h1 h2 => treeBlockF_at b_r1_54 h1 h2) (fun i h1 h2 => treeBlockF_at b_r1_55 h1 h2))))))
theorem root_1not_low:∀ k L,k ≤ 12-1 → L ⊆ rawStock.toFinset → ¬Live1Not fullMask 0x3f00005f7f 0xfefefeaafeeefeaa false k L:=
  lowerDag1NF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (knownBin2_cons e1755L (knownBin2_cons e1767L (knownBin2_cons e1795L (knownBin2_cons e1787L (knownBin2_cons e1763L (knownBin2_cons e1759L (knownBin2_cons e1779L (knownBin2_cons e1723L (knownBin2_cons e1607L (knownBin2_cons e1791L (knownBin2_cons e1747L (knownBin2_cons e1775L (knownBin2_cons e1555L (knownBin2_cons e1711L (knownBin2_cons e1739L (knownBin2_cons e1727L (knownBin2_cons e1771L (knownBin2_cons e1547L (knownBin2_cons e1335L (knownBin2_cons e1419L (knownBin2_cons e1731L (knownBin2_cons e1559L (knownBin2_cons e1631L (knownBin2_cons e1587L (knownBin2_cons e1623L (knownBin2_cons e1663L (knownBin2_cons e1749L (knownBin2_cons e1531L (knownBin2_cons e1579L (knownBin2_cons e1635L (knownBin2_cons e1371L (knownBin2_cons e1191L (knownBin2_cons e1551L (knownBin2_cons e983L (knownBin2_cons e1511L (knownBin2_cons e1675L (knownBin2_cons e1683L (knownBin2_cons e1703L (knownBin2_cons e1651L (knownBin2_cons e1539L (knownBin2_cons e1043L (knownBin2_cons e1667L (knownBin2_cons e975L (knownBin2_cons e1591L (knownBin2_cons e1375L (knownBin2_cons e1707L (knownBin2_cons e1455L (knownBin2_cons e1617L (knownBin2_cons e1403L (knownBin2_cons e1595L (knownBin2_cons e1699L (knownBin2_cons e1315L (knownBin2_cons e1687L (knownBin2_cons e1695L (knownBin2_cons e1715L (knownBin2_cons e1143L (knownBin2_cons e1647L (knownBin2_cons e1479L (knownBin2_cons e1523L knownBin2_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (submask_all (by decide +kernel)) r1R n_r1

end PEqualNP.Outside.L_meta_98950

theorem PEqualNP.Outside.L_meta_98950 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (270582964095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18374403540093173418 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)))) := by
  exact PEqualNP.Outside.L_meta_98950.wires_refute (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    PEqualNP.Outside.L_meta_98950.root_bin_low PEqualNP.Outside.L_meta_98950.root_1not_low
