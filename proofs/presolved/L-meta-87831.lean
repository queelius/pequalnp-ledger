import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87831

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 2 ^ 64 - 1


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


theorem fullMask_eq : fullMask = 2 ^ 64 - 1 := by decide

theorem fullMask_bit {k : Nat} (hk : k < 64) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {k : Nat} (hk : k < 64) :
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
def packedNum_0 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0xaaaaaaaa])
set_option maxRecDepth 10000 in
def packedNum_1 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccccccc, 0xcccccccc])
set_option maxRecDepth 10000 in
def packedNum_2 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_3 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff00, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_4 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff0000, 0xffff0000])
set_option maxRecDepth 10000 in
def packedNum_5 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_6 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_7 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_8 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_9 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_10 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xeac8e000, 0xeae8eac0])
set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020202, 0x2020202])
set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220022, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2222, 0x2222])
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220222, 0x20022])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc209800f, 0xf0836105, 0x9c211841, 0x2f085610, 0xdc21984, 0x43f08761, 0x149c2918, 0x852f0a56, 0x614dc299, 0x9853f0a7, 0x7618dc31, 0x92063f0c, 0x9841104, 0xaa615442, 0x30586090, 0xc261844, 0x3a7874c, 0x10fa41f4, 0x2c6048a5, 0x4e1a9a30, 0x8187028d, 0xe531ca23, 0x3c3c7860, 0x8fd21fa0, 0xc5014948, 0x7150d280, 0x145824a8, 0x2516492c, 0xe265c40b, 0xba997502])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21038001, 0x23623413, 0x4643e43a, 0xe14e04e0, 0x25225014, 0x6245a456, 0xa16a06a0, 0x26e26c16, 0x7e476472, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x860])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0xc1b0817, 0x1423101f, 0x1c2b1827, 0x2433202f, 0x2c3b2837, 0x3523303f, 0x3d2b3927, 0x4533412f, 0x4d3b4937, 0x5633513f, 0x5e3b5a37, 0x6524623f, 0x68446410, 0x71446c4c, 0x7824754c, 0x80447c2c, 0x8930844c, 0x93408d3c, 0x99449748, 0x9c249830, 0xa534a02c, 0xac14a938, 0xb544b018, 0xbc30b94c, 0xc740c03c, 0xce44cb48, 0xd014cd30, 0xd834d418, 0xe024dc38, 0xe924e428, 0xf040ed28, 0xf940f44c, 0xfd4c])
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8888, 0x8888])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x808, 0x808])
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88, 0x88])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x888, 0x8])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88888888, 0x88888888])
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8080808, 0x8080808])
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x880088, 0x880088])
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x2002a])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaaaaaaaa])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaa, 0x2a])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2200aa, 0x2002a])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a0, 0xa000a0])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x200020, 0x200020])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0, 0xa0])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2000a0, 0x20])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a0, 0xa0a0a0a0])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20202020, 0x20202020])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0, 0xa0a0])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20a0a, 0x2000a])
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220aaa, 0x2002a])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8130001f, 0xb0081700, 0x81f0081, 0x27008230, 0x82b008, 0x8330082f, 0xb0083700, 0x83f0083, 0x4f008430, 0x923008, 0x92b00927, 0x30092f00, 0x9370093, 0x3f0093b0, 0x943009, 0xa330094f, 0xb00a3700, 0xa3f00a3, 0x4300a410, 0xa4900a, 0xb4300a4f, 0xe00b4f00, 0x10460102, 0x460105c0, 0x1243011, 0xa320124b, 0x301a4a01, 0x1b4b01b4, 0x4401b590, 0x2046020, 0x8320204c, 0x60283e02, 0x284a0284, 0x3e029320, 0x293f029, 0x94702946, 0xf0294a02, 0x2a330294, 0x4b02a430, 0x2b4302a, 0xb5102b4b, 0xe02b5902, 0x30440302, 0x4c030460, 0x3247030, 0x2530324b, 0xf0325f03, 0x39300345, 0x3c039310, 0x3953039, 0xb400395f, 0x3b4803, 0x402e03b5, 0x530405c0, 0x425f042, 0x94b04947, 0xf0495304, 0x4a4a0495, 0x2e04c5f0, 0x5144050, 0x25f05253, 0xf0592305, 0x59310592, 0x41059390])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5943059, 0x9530594f, 0x10595f05, 0x5a4305a4, 0x5305a510, 0x5a5905a, 0x2e05c53, 0x30604606, 0x625f0625, 0x49069390, 0x6953069, 0x460695f, 0xb07a3307, 0x7a4907a3, 0x1507b450, 0x8017080, 0x1460801f, 0xa0814708, 0x814b0814, 0x500824b0, 0x8351083, 0x83008359, 0x883c08, 0x8b4808b4, 0x2e08b500, 0x915c091, 0x82509350, 0x909a4609, 0xa01509b5, 0x5c0a12e0, 0xa84d0a1, 0xa590aa41, 0x70b0150a, 0xb01b0b01, 0x3f0b13e0, 0xb3410b1, 0x3510b349, 0x40b3590b, 0xb8350b83, 0x150b8380, 0xc13e0c0, 0x3430c146, 0xb0c3470c, 0xc34f0c34, 0x330c8450, 0xca370ca, 0xa3f0ca3b, 0x50ca490c, 0xd0240cb4, 0x280d0250, 0xd1290d0, 0x84c0d840, 0x10d9400d, 0xd94c0d94, 0x390dc500, 0xeb5c0e9, 0x2470f027, 0x60f8250f, 0x23e0fa4, 0x45110351, 0x11a49118, 0x94112931, 0x11384e12, 0x39391393])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x24141241, 0x15342149, 0xb411593e, 0x815b5915, 0x90161623, 0x46190441, 0x1a131190, 0x2411a139, 0x91a2511a, 0xa8161a25, 0x311b9311, 0x1ca311c9, 0xa511ca41, 0xe1ca591c, 0xdb511d93, 0x341db591, 0x22933201, 0x9432293f, 0x32294f22, 0x314122b4, 0x4f239432, 0x2405c239, 0x3502415c, 0x42482424, 0x50242492, 0x54258542, 0x26054259, 0x94326154, 0x22694f26, 0x725e2725, 0x502814c2, 0x28458284, 0xb4828b40, 0x428b5828, 0xb9242b82, 0x292c0542, 0x2f8442e9, 0x1333003e, 0x33013f30, 0x14f3014, 0x24303433, 0x30924308, 0x5430a54, 0xc3195031, 0x1a503195, 0x6031b503, 0x3215031b, 0x94e3225c, 0x13334132, 0x33593335, 0x553393e3, 0x3395d339, 0xa5e33a52, 0x933b5133, 0x416c33b5, 0x583515c3, 0x3612935c, 0x35236350, 0x636b6036, 0x72453702, 0x5d372553, 0x37a5c372, 0x8543a024, 0x53a9543a])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc1443b94, 0x543cb543, 0x3da543cc, 0x2513dc54, 0x404603f, 0x1b6040c6, 0x604294c4, 0x4c24942c, 0x9324c259, 0x94db514d, 0x344db5, 0x35500355, 0x53932501, 0xa4154a3d, 0x85503454, 0x51345503, 0x5c558505, 0x5595c558, 0x94455a50, 0x45724156, 0x78285782, 0x5457a545, 0x5804057c, 0x1405804c, 0x45845858, 0xa2515935, 0x1f5a8135, 0x5a9435a8, 0x9435b121, 0xa5d94f5d, 0x105d60b5, 0x3263a416, 0x6b13e6b1, 0x3506d350, 0x47415c72, 0x40327584, 0x328403e8, 0x8413e841, 0x15c84829, 0x48614c85, 0x9b508684, 0x508a2508, 0x8dc508ab, 0x9348fb50, 0x9213491, 0x48369435, 0x5094b459, 0xa2922971, 0x344a292e, 0xaf05caa])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_53, packedNum_54, packedNum_55, packedNum_56])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x620001, 0xa4608c6, 0xc920bc3, 0x1388110a, 0x16881584, 0x19941884, 0x1fc51e85, 0x21442101, 0x25c5224e, 0x27c52703, 0x2a862906, 0x30832c12, 0x350f314f, 0x3b4838ca, 0x3f443d48, 0x42434048, 0x45014308, 0x45844541, 0x46824680, 0x47034700, 0x48c247c4, 0x49834941, 0x4b004a43, 0x4b404b01, 0x4b404b40, 0x4c004b43, 0x4d414c05, 0x4d814d80, 0x4dc54dc0, 0x4f044f00, 0x50015000, 0x50c15042, 0x51805102, 0x52435183, 0x53065300, 0x55025482, 0x56425583, 0x578456c3, 0x59025882, 0x5a005982, 0x5b045a04, 0x5c825c02, 0x5d005d00, 0x5d025d00, 0x5dc05d81, 0x5dc05dc0, 0x5dc15dc0, 0x5e015e00, 0x60045e47, 0x61856102, 0x634362c2, 0x654a6405, 0x684267c2, 0x698368c3, 0x6c016a47, 0x6f026c4b, 0x70816f84, 0x70c170c0, 0x71427101, 0x71c171c0, 0x72427201, 0x72c272c0, 0x73407340, 0x73c07342])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x740273c1, 0x74817480, 0x74c274c0, 0x75857541, 0x76c076c0, 0x76c076c0, 0x76c076c0, 0x76c076c0, 0x76c076c0, 0x76c076c0, 0x76c276c0, 0x77407740, 0x78017743, 0x78857841, 0x79c079c0, 0x7a0079c1, 0x7ac07a03, 0x7b837ac3, 0x7c407c40, 0x7c437c40, 0x7d037d00, 0x7e847dc3, 0x7f827f80, 0x80c48003, 0x82c081c4, 0x830082c1, 0x83c68303, 0x85c28542, 0x86428640, 0x874286c2, 0x884087c2, 0x88408840, 0x88438840, 0x89c08903, 0x89c089c0, 0x89c289c0, 0x8a408a40, 0x8a408a40, 0x8a408a40, 0x8a408a40, 0x8a408a40, 0x8a408a40, 0x8a408a40, 0x8ac08a42, 0x8ac08ac0, 0x8b018ac1, 0x8b408b40, 0x8b408b40, 0x8b408b40, 0x8b408b40, 0x8b818b41, 0x8bc08bc0, 0x8c418bc2, 0x8c818c80, 0x8cc08cc0, 0x8cc08cc0, 0x8cc08cc0, 0x8cc08cc0, 0x8cc08cc0, 0x8cc18cc0, 0x8d008d00, 0x8d008d00, 0x8d008d00, 0x8d008d00])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8d008d00, 0x8d008d00, 0x8d008d00, 0x8d008d00, 0x8e028d04, 0x8f428e83, 0x90018fc1, 0x90409040, 0x90409040, 0x90819041, 0x910190c1, 0x91439140, 0x92009200, 0x92019200, 0x92809241, 0x92819280, 0x92c092c0, 0x92c392c0, 0x93c19381, 0x94409401, 0x94869441, 0x96009600, 0x96419601, 0x96c09681, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c296c0, 0x97409740, 0x97409740, 0x97409740, 0x97409740, 0x97409740, 0x97409740, 0x97409740, 0x97809741, 0x97819780, 0x97c097c0, 0x97c097c0, 0x97c097c0, 0x984197c2, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880])
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x98809880, 0x98809880])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_58, packedNum_59, packedNum_60, packedNum_61])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8130001f, 0xb0101700, 0x201f0181, 0x27028230, 0x382b030, 0x8330402f, 0xb0503704, 0x603f0583, 0x4f068430, 0x7923070, 0x92b08127, 0x30912f08, 0xa1370993, 0x3f0a93b0, 0xb9430b1, 0xa330c14f, 0xb0d2370c, 0xe23f0da3, 0x430ea410, 0xfa490f2, 0xb431024f, 0xe1134f10, 0x20461182, 0x461285c1, 0x13a43131, 0x82d1424b, 0xa14a3211, 0x5b431524, 0x591634b1, 0x1704416b, 0x4c17846, 0xe1883218, 0x98461903, 0x321a04a1, 0x1b13e1a9, 0x1461b93f, 0xa1c9471c, 0xd94f1d14, 0x431e2331, 0x1f24b1ea, 0x34b1fb43, 0x920b5120, 0x182e2135, 0x46220442, 0x2304c228, 0xa471892e, 0x32424b23, 0x525f24a5, 0x3025c5f2, 0x26931261, 0x9532713c, 0x2815f27, 0x934828b4, 0x2e29b502, 0x2a85c2a0, 0xa5f2b253, 0x11901e2b, 0xc1471a92, 0x532c94b2, 0x2d95f2d1, 0xc5f2e24a, 0x42f02e2e, 0x2532f94, 0x1230a5f3])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1981e130, 0x1232f830, 0x13192f31, 0x29393213, 0x43331413, 0x1d149339, 0x9533414f, 0x13515f34, 0x624335a4, 0x512e2493, 0x3725336a, 0x45337a59, 0x63882e38, 0xa12e3904, 0x5f39a531, 0x390353a2, 0x1493a939, 0xf3b9533b, 0xc8463c15, 0x3b3d2333, 0x3e2493da, 0x153eb45, 0xd3f8173f, 0x1f1a81, 0x471e02f4, 0x40946310, 0x94a41147, 0xb4214b41, 0x335042a4, 0x5943b514, 0x44830443, 0xb404503c, 0x4634845, 0x712e46b5, 0x504795c4, 0x48825483, 0x23e31847, 0x94924647, 0xa01549b5, 0x2f138234, 0x320451e8, 0x15c4a92e, 0xf238234b, 0xb84d2c02, 0x594c2414, 0x4ab4d4ca, 0x8174d015, 0xd4e01b4d, 0x40231d01, 0x331f02f1, 0x2c83f240, 0x4d32845, 0xe419323b, 0xf13f4e93, 0x4142a334, 0x503494fb, 0x35950b51, 0x55183451, 0x28385203, 0x33530155, 0x27837248, 0x3f2b03b, 0x7300432d, 0x984b3484])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3e3b84f3, 0x54146539, 0x34754b43, 0xf55b4b55, 0x50235634, 0x2b280272, 0x2d82f2b8, 0x3730833, 0xf3a03b35, 0x68453c03, 0x37572335, 0x5823b57a, 0x24958a3f, 0x759b4559, 0xf81f1581, 0x255a0241, 0x5b0285a8, 0x9293d05f, 0x34f9495b, 0x715f5495, 0x4c5c0405, 0x5d1405c8, 0x14c5d941, 0xf551535e, 0xec505795, 0x1f160175, 0x2e02d200, 0x9213d85f, 0x35014941, 0x815f5595, 0x535f1395, 0x5895f561, 0x81f5fb5c, 0x76002720, 0x31313684, 0x39439334, 0x5094b481, 0x2560a47, 0x63704761, 0x681761a4, 0x472101f1, 0x44133378, 0x9474993f, 0xe5114b4c, 0x245c6223, 0x23628356, 0x2e82f258, 0xa4963045, 0x16413163, 0x504e6494, 0x39659316, 0x64824661, 0x92464054, 0x46595466, 0x61546712, 0x3e67b426, 0x68b41681, 0xa3869359, 0x867a4069, 0x925a68a5, 0x446a0166, 0x6b0466a8, 0x1396b931, 0x16ca416c])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xda596d25, 0x316e0166, 0x6f1316e9, 0x2416fa31, 0x970a5170, 0x492e7125, 0x517193e6, 0x72b59723, 0x8546ea4c, 0x46f2546b, 0x31346c05, 0x566f9547, 0x709566d0, 0x8567215a, 0xa711566d, 0xa81e7295, 0x3f739336, 0x74943741, 0xb437514f, 0x16b01e75, 0x69437614, 0x5c7714f7, 0x7815c778, 0x2478b50, 0x47992479, 0x48547a02, 0x447685c7, 0x7704c750, 0x1547a854, 0x47b8547b, 0xc9437c15, 0x527d14f7, 0x7e25e7da, 0xa407e94c, 0x87f4507d, 0xe1307fc5, 0x48803407, 0x8135880b, 0x14f7f143, 0xf7f94380, 0x18248094, 0x54821248, 0x83129828, 0x81e83844, 0x38403e83, 0x513f8493, 0x4f859438, 0x86b43861, 0x92487024, 0x48595487, 0x88548825, 0x50861448, 0x8995c891, 0xb508a250, 0x8b3608a, 0xc25c8b95, 0x2e658228, 0x8c94e6b8, 0x2e66022, 0x18d3416c, 0xe3598db5, 0x3e891328, 0x8f1558e9, 0x2328f95d])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x28ba3e8a, 0xa5e9025, 0x59913519, 0x8484091b, 0x409216c, 0x64b5c85, 0x295c8584, 0x30902509, 0x90940860, 0x81e93458, 0x9891216c, 0xa9319392, 0x508d1498, 0x94b52943, 0x1e95360, 0x1958266d, 0xd9498b13, 0x59911518, 0x96245721, 0x25d96a55, 0x29435097, 0x7a5c9535, 0x1e94b509, 0x8e1496d8, 0x95991951, 0x18684072, 0x80246494, 0x54988549, 0x99945991, 0xb549a144, 0x49b4549a, 0xc4549ba5, 0x519c2319, 0x9d4609ca, 0xc606e94c, 0xc9e3609d, 0xf4609e94, 0x179ea4c9, 0x9d81f9d0, 0x1478b047, 0x29f14b9e, 0x49226682, 0x49780226, 0xa02599fa, 0x5d78831, 0x267022a0, 0x9327983, 0x59a1351a, 0x9e931a1b, 0x835a2034, 0x5a3135a2, 0x201da101, 0x158d8557, 0x7281da18, 0x3a8e055, 0x28784282, 0x8031a393, 0x41a423d8, 0xa5034a4a, 0x134a5838, 0xca6850a6, 0x795ca705, 0x44a8250a, 0xa4154a89])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3a7b022, 0x4a924199, 0xa028a982, 0x54aaa54a, 0xab840ab4, 0x940ac04c, 0x4ad458ac, 0xb03dadb5, 0x51ab2319, 0xae813ae2, 0x39af01f, 0xfa5043a2, 0xf943a984, 0x49b0121a, 0xa5943a29, 0x943aa14f, 0x3ab94fa6, 0xc04fa704, 0x4fb0943a, 0xa8252b11, 0x856aca5e, 0xa96b5695, 0x6045b1b5, 0x5d968559, 0x7c022b20, 0x132b2a41, 0xb393eb3, 0x4350b435, 0x4cb4b50b, 0xb302cb49, 0x81cb515c, 0x4b5844b3, 0x6032b583, 0x32b683eb, 0xb793eb71, 0x29b6021, 0xcb601cb8, 0x895cb702, 0x34b781cb, 0xb914cb68, 0x834b9844, 0xba350b9, 0xb350baa5, 0x5cba150b, 0xbb250ba9, 0xc50bbc50, 0x4bc350bb, 0xa140bc93, 0x34bb240b, 0xb8830bd1, 0xb50b9040, 0x6b401ebd, 0xa121be03, 0x49bd929b, 0xbeb45bb9, 0xb40be350, 0x2bf150be, 0x12ebf92, 0x24c0b44c, 0xc105cc08, 0x48bf948, 0xc0])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_63, packedNum_64, packedNum_65, packedNum_66, packedNum_67, packedNum_68])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11331333, 0x11131133])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0000])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x170000])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x17003f])
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550000, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330000, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0000, 0xf0000])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x370000, 0x170000])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500050, 0x500050])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300030, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000f0, 0x100030])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3700ff, 0x17003f])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4444, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c, 0xc0c])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc, 0xcc])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xccc, 0x40c])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440044, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c, 0xc000c])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x400cc, 0x4000c])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040ccc, 0x404040c])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc84601f, 0x63321d90, 0xe1d24c76, 0x85105461, 0x6952])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x172e0701, 0x58b1464c, 0xb162c])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3108c01f, 0x3330ec83, 0xb4958ed2, 0x205470f1, 0x2a5490a])
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10f0, 0x1030])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x103010f0, 0x10101030])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc82601f, 0x53321d90, 0x61d24a76, 0x83105461, 0x6552])
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3104c01f, 0x3330ec83, 0xb4954ed1, 0x205470b1, 0x2954906])
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc40b801f, 0x7106e209, 0xdc493884, 0x37128e24, 0xd1c5238a, 0xa5c42982, 0xd7181e2, 0x98b1])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x82c03401, 0x34582b15, 0x1e2e170, 0x20100804, 0x1008040])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc40b801f, 0x7306e409, 0xdd493a04, 0x37728ec4, 0xd1e523c2, 0x25cb2994, 0xcd7341e6, 0xf8b1])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff0000])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x15170000])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15370000, 0x15170000])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1fff, 0x153f])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1517153f])
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15001f00, 0x15001500])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5070f0f, 0x507050f])
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3300, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f00, 0x1500])
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15371fff, 0x1517153f])
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4c0003f, 0x817002, 0x1f00206c, 0x208c008, 0xac008270, 0x82f0020, 0x70020cc0, 0x20ec0083, 0xc0083f00, 0x84700210, 0x212c00, 0x48c0084f, 0x927002, 0x2f0024ac, 0x24cc009, 0xec009370, 0x93f0024, 0x700250c0, 0x252c0094, 0xc0094f00, 0xa370028c, 0x28ec00, 0x90c00a3f, 0xa47002, 0x4f00292c, 0x2d0c00a, 0x2c00b470, 0xb4f002d, 0xe0040740, 0x40c80101, 0x80103e00, 0x4700411, 0x412801, 0x15c0104f, 0x105f004, 0x32004498, 0x44f8011, 0x28011460, 0x11520045, 0x20045780, 0x48f80123, 0xc0124700, 0x25700493, 0x497c01, 0xd2c01343, 0x1353004, 0x53004d6c, 0x515c014, 0x7c0145b0, 0x1a320051, 0x30069280, 0x6d1c01b4, 0xc01b4b00, 0xb57006d3, 0x6d6c01, 0x16c01c57, 0x201e007, 0x3e0080c8, 0x8118020, 0x28020470, 0x204f0081, 0x20084b80, 0x88f80223, 0xc0234300])
set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x35b008d2, 0x915c02, 0xc80245b, 0x284a00a, 0x3e00a148, 0xa518029, 0x3c02a470, 0x2a5700a9, 0x300a97c0, 0xad2c02b4, 0xc02b5300, 0xc5300ad6, 0xb15c02, 0x17c02c5b, 0x302600b, 0x4600c0b8, 0xc11c030, 0x3c0304a0, 0x305700c1, 0x200c17c0, 0xc5380314, 0xc0323f00, 0x24f00c91, 0xc95c03, 0xd0c0325f, 0x334b00c, 0x5b00cd4c, 0xd14c033, 0x6c034570, 0x345f00d1, 0xe1280, 0xe4c40393, 0x40393c00, 0x94700e4f, 0xe55c03, 0xd280395f, 0x3c5700e, 0x1e00f17c, 0x10098040, 0x180402e0, 0x41460101, 0x70105280, 0x95c0424, 0xc0425f01, 0x45f01115, 0x1210804, 0x4a404925, 0x4933012, 0x430124fc, 0x1251c049, 0x3c0494b0, 0x49530125, 0xb01255c0, 0x257c0495, 0xc04a4601, 0xb4b012d0, 0x12d4c04, 0x14c04b5b, 0x4c57013, 0x5f01316c, 0x1407804c, 0xb8050260, 0x503e0140, 0x70148fc0])
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x497c0525, 0xc0535301, 0x923014d6, 0x1649c05, 0x4bc0592b, 0x5937016, 0x410164ec, 0x16534059, 0x5c059530, 0x595b0165, 0x701657c0, 0x68ec05a3, 0xc05a4101, 0xa5701694, 0x1696c05, 0xd5c05a5f, 0x5b5f016, 0x2e018098, 0x180f8060, 0x7c060570, 0x623f0181, 0x701891c0, 0x897c0625, 0xc0634b01, 0x35b018d4, 0x1915c06, 0x48c0645f, 0x692f01a, 0x3901a4d4, 0x1a54c069, 0x6c069570, 0x695f01a5, 0x301a8e40, 0xa96c06a5, 0x80702601, 0x3e01c0b, 0x1c11807, 0xd2c07343, 0x792301c, 0x2b01e49c, 0x1e4bc079, 0xdc079330, 0x793b01e4, 0x101e4fc0, 0xe5740795, 0xc07a3301, 0xa3b01e8d, 0x1e8fc07, 0xd7407a51, 0x802601e, 0x3e0200b8, 0x20118080, 0x1c0823f0, 0x824f0209, 0xb020d0c0, 0x248c0834, 0xc0892b02, 0x93b0224c, 0x2251408, 0x8cc08949, 0x8a37022, 0x3f0228ec, 0x2292408a, 0x6408b450])
set_option maxRecDepth 10000 in
def packedNum_160 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x913d0240, 0x60244f80, 0x451c0914, 0xc0914a02, 0x15702453, 0x2457c09, 0x59409164, 0x9235024, 0x47024908, 0x24938092, 0x5c0924f0, 0x925f0249, 0xb024d0c0, 0x4d480934, 0xc0935302, 0x35e024d6, 0x2514c09, 0x16c09457, 0x945f025, 0x310260c0, 0x260f0098, 0x5c09b4a0, 0xa0190271, 0x60284b80, 0x88f40a14, 0xc0a24702, 0x25f02895, 0x28d480a, 0x17c0a457, 0xa829029, 0x4e02a508, 0x2a9180a9, 0xc0aa4a0, 0xab4b02ad, 0x702ad6c0, 0xb16c0ac5, 0x80b01902, 0x13e02c4b, 0x2c5500b, 0x9140b15c, 0xb25702c, 0x5302c97c, 0x2cd6c0b3, 0xc0b8410, 0xb84f02e1, 0xb02e4e40, 0xe8dc0b93, 0x40ba3b02, 0xa4302e90, 0x2e93c0b, 0x96c0ba57, 0xbb5702e, 0x3e030064, 0x305180c1, 0x7c0c1570, 0xc24d0305, 0xf03095c0, 0xd2c0c25, 0xc0c35303, 0x457030d6, 0x3117c0c, 0xe00c834, 0xc839032, 0x5b0328e4])
set_option maxRecDepth 10000 in
def packedNum_161 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x340640ca, 0x180d13e0, 0xd2550345, 0xb034d0c0, 0x61400d34, 0xd85103, 0xa3303617, 0x368dc0d, 0x8fc0da3b, 0xda50036, 0x5c036944, 0x36d340da, 0x640db5d0, 0xe13e0380, 0xd0385180, 0x8d0c0e25, 0x40e34b03, 0xa3303a12, 0x3a8dc0e, 0x8fc0ea3b, 0xea4903a, 0x5503ad14, 0x3c0900eb, 0xa40f0280, 0xf12503c0, 0xe03c4a40, 0xcd4c0f23, 0xf35b03, 0x84103e10, 0x3e1300f, 0x5040f940, 0xf94c03e, 0x5703e534, 0x3ed7c0fb, 0xa4100230, 0x2f0400, 0x504048c1, 0x4a41012, 0xc1012f04, 0x25b04094, 0x40d4c10, 0x15c1035b, 0x1045f041, 0x350420e4, 0x424e4109, 0x7010b540, 0x1029042d, 0x90444941, 0x49181112, 0x41145504, 0x95104614, 0x4657411, 0xa411b5d, 0x12125048, 0x460484a4, 0x49174122, 0x14128490, 0x294904a5, 0x904ad141, 0xc4d41303, 0x41313904, 0x85104c8e, 0x4e54413, 0x9441395d])
set_option maxRecDepth 10000 in
def packedNum_162 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x13d6804e, 0x350500e4, 0x504e4141, 0x24142390, 0x49450521, 0x90525241, 0x451814a4, 0x1584605, 0x4605811, 0x5819016, 0x15c16453, 0x1645b059, 0x4a05917c, 0x5ad2816a, 0x5c16c530, 0x6c5b05b1, 0x705b17c1, 0xc57c1715, 0xc1724105, 0x25305c90, 0x5c96c17, 0x16c17453, 0x1786605d, 0x4605e1b8, 0x5e5b8179, 0x98180460, 0x886e0621, 0x60625b81, 0x51741914, 0x81946d06, 0xc5506651, 0x6719419, 0x5181a02c, 0x1ac5306a, 0x5b06b15c, 0x6b17c1ac, 0x5c1b4530, 0xb45b06d1, 0xd06d17c1, 0xe4881b84, 0xc1b92e06, 0x95706e4d, 0x6e57c1b, 0x9041ba3b, 0x1ba5306e, 0x5706e96c, 0x6ed7c1bb, 0x5c1c1240, 0xc45f0711, 0x60724901, 0x41141c94, 0xc1d12207, 0x23b0748c, 0x749241d, 0x9901d345, 0x1db52076, 0x5707714c, 0x7716c1dc, 0x5c1dc5f0, 0xe45b0791, 0x407a1701, 0xe1b01f04, 0x41fb6007, 0x5407f1b])
set_option maxRecDepth 10000 in
def packedNum_163 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8115420, 0xd020465, 0x21834082, 0x65086d58, 0x880d021d, 0xb4223560, 0x28440895, 0x408a1142, 0xad2422a4, 0x42306c08, 0x26c08c1b, 0x8cd8423, 0x11023678, 0x2384508e, 0x5408ed24, 0x90154240, 0x18243590, 0x4b420925, 0x7092d382, 0x316c24c5, 0xc2513e09, 0x35b094d5, 0x9d19025, 0xd5827c6d, 0x28e780a0, 0x5b0a715c, 0xa811829c, 0x5c2aa4a0, 0xac5b0ab1, 0x10ac0782, 0xc96c2b24, 0x82b3560a, 0xa640acd6, 0xb715c2d, 0xd02dc5b, 0x2f8340ba, 0x6c0bed58, 0xc19e0300, 0x18308440, 0x14530c41, 0xb0c515c3, 0x517c3145, 0xc3183e0c, 0xb530c6d2, 0xc6d6c31, 0x17c31c57, 0x3203e0c7, 0x430c8118, 0xc8d2c323, 0x4c32a4a0, 0x2c570cb1, 0xf0cb16c3, 0xc55c32c5, 0x43315f0c, 0x2530cc90, 0xcc96c33, 0xd6833356, 0x34b600cc, 0x550d31b4, 0xd5194354, 0xd0359340, 0x6a340da4, 0x50dad583, 0xc4d036d6])
set_option maxRecDepth 10000 in
def packedNum_164 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4373560d, 0x9440dd5b, 0xe05b037, 0x51038678, 0x391540e2, 0x460e4950, 0xe89583a1, 0x5c3a4530, 0xa45b0e91, 0x20e917c3, 0xa4bc3a84, 0x43a9350e, 0x94f0ea4f, 0xea55c3a, 0x8c43a95f, 0x3aa390ea, 0x530ea90c, 0xea96c3aa, 0x683ab560, 0xac530ead, 0x60eb16c3, 0xc1b83b06, 0x83b4660e, 0x8460ed1a, 0xee1903b, 0x1b83c066, 0x3c5660f0, 0x6d0f2538, 0xf45383cc, 0xd03d4550, 0xe0350f80, 0xf0f855c3, 0xc1703e15, 0x3f3500f, 0x6c0fe11, 0x100d8040, 0x1b44045d, 0x40854101, 0x65103154, 0x8d5840c, 0x58425651, 0x2d6d10ad, 0x510c1104, 0xe1b04304, 0x4386d10, 0xe7810ed8, 0x11011043, 0x15044045, 0x44855112, 0x301140f0, 0x1455c451, 0xdc4515f1, 0x59471164, 0x711653c4, 0x6d3c45b4, 0x84614611, 0x25611891, 0x11897846, 0x17c46457, 0x46b47119, 0x5211ed40, 0x2098047b, 0x804834a1, 0x845d120d])
set_option maxRecDepth 10000 in
def packedNum_165 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa1211b44, 0x2d6048b4, 0x448c5512, 0x45612319, 0x1265b449, 0x9e049b60, 0x4a155127, 0x57128d60, 0x2b17c4ac, 0x184b8461, 0xbc5712e5, 0x712f17c4, 0x57c4c15, 0xc4c95713, 0x85c13257, 0x1361784d, 0xd484db50, 0x4e06c136, 0x5d138d80, 0x391b44e4, 0x544e8541, 0xec6513b1, 0xd13c1b04, 0xcd804f26, 0x4f67813, 0xa5513e15, 0x14055c4f, 0xd285015f, 0x51146142, 0x5714514c, 0x4516c514, 0x585145f1, 0x19741465, 0x414a5305, 0xa5b05296, 0x85495614, 0x246152d5, 0x154d8055, 0x1b45545d, 0x55956155, 0x46156d58, 0x59154562, 0x58564651, 0x85651609, 0xd1629585, 0x79e058d6, 0x45a34816, 0xb521724f, 0x1761b05c, 0xd845db60, 0x5e054176, 0x34178d64, 0x7c0d05e8, 0x105f8181, 0xf95c17e5, 0xc17e5d05, 0xed405fa5, 0x5fb6e17, 0x3501800c, 0x18257060, 0xd8860b50, 0x61028182, 0x40186140, 0x88060619])
set_option maxRecDepth 10000 in
def packedNum_166 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x446225c1, 0x2a5e188d, 0xf18b15c6, 0xc8e462c5, 0x6324718, 0xb5118e57, 0x19018063, 0x9b064260, 0x6435d190, 0x51191180, 0x9416064b, 0x94653541, 0x5458194d, 0x1961406, 0x65706595, 0x6595d19, 0x35019690, 0x19a95c66, 0xd4866a5f, 0x66b5e19a, 0x5f19b15c, 0x9c0a066c, 0x10671251, 0x725c19c9, 0xd19d1946, 0xf1806796, 0x46802819, 0x25c1a049, 0x1a11b468, 0x16068955, 0x690601a3, 0x781a45b4, 0xa6160696, 0x18699551, 0xaa561aa9, 0xf1ab15c6, 0xcd286ac5, 0xc6b4571a, 0x3511ad17, 0x1b61b06d, 0xd846db60, 0x6dc5d1b6, 0x591b8150, 0xb91946e3, 0xd46f0341, 0xf5651bc8, 0x51be0d06, 0xf5b46fa3, 0x47026d1b, 0x6781c0d8, 0x1c295470, 0x51070b59, 0x711541c4, 0x441c45d0, 0xc8904712, 0x6072a561, 0x31441cc0, 0x1ccd247, 0xe9807386, 0x473b6c1c, 0xb541d0d2, 0x1d315074, 0x95075a44, 0x762441d6])
set_option maxRecDepth 10000 in
def packedNum_167 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x411de928, 0xe090c782, 0x60788341, 0x99461e60, 0x41e65b07, 0x69387997, 0x79a6c1e, 0xc6d1e6d8, 0x1e80c079, 0xd807a34a, 0x7a46d1e8, 0x6c1ea518, 0xead807a9, 0x87ac6d1, 0xb2461ec5, 0xc1ed1b47, 0xe9b07b96, 0x7bb611e, 0x8181f118, 0x1f25b07c, 0xe07cb61, 0x7d1601f4, 0x461f4db0, 0xf88dc7d9, 0x147e2491, 0xe8281f8d, 0x1fa9b07, 0xc1007eb6, 0x7f1401f, 0x4601fc53, 0x1fe9807f, 0xdb080260, 0x80a46200, 0x4f20291c, 0x492480a, 0x28821462, 0x2b4a20a9, 0xf20c4bc8, 0xc9048314, 0x88324320, 0x5c20ed5, 0x210d4484, 0xd2484844, 0x85034212, 0x54218518, 0x185d0861, 0x54862542, 0x69462191, 0x521a5508, 0xc55086c5, 0x8735921, 0xa5421e55, 0x21ed6487, 0x94488237, 0x8835d220, 0x542240a0, 0x25150892, 0x898402, 0x9c582265, 0x42289608, 0xad508a45, 0x48b24622, 0x4622e94, 0x23114c8c])
set_option maxRecDepth 10000 in
def packedNum_168 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x16c8c457, 0x8c45f231, 0x4223613c, 0x3655c8d9, 0xc48d95f2, 0xda392368, 0x32369048, 0x694c8da4, 0x88da5b23, 0xb5a236d5, 0x23714c8d, 0x5988dc5b, 0x8e16e238, 0x622385d0, 0x391988e3, 0x188e46a2, 0xe96423a5, 0xe23c5988, 0xc5d08f16, 0x88f36223, 0x97423d59, 0x23e9388f, 0xd808fb50, 0x8fc5d23e, 0x7423f1b4, 0x41154901, 0x5c904652, 0x85f2421, 0xf2424dc9, 0x251c9093, 0xc9094f24, 0xa3b2428c, 0x24290c90, 0x96c90a4b, 0x90b43242, 0x4b242d1c, 0x42d3c90b, 0x5c90b532, 0xb5b242d, 0x3242d7c9, 0x315c90c5, 0xc90c5b24, 0x24e24317, 0x244d4891, 0x14c9136a, 0x91457245, 0x5f24516c, 0x4518c914, 0xac914672, 0x146f2451, 0x724558c9, 0x55ac9156, 0x9156f24, 0x3522464f, 0x24c0e092, 0x11093135, 0x9394424e, 0x6c2501b0, 0x511b4941, 0x54949542, 0x4c652531, 0x42540d09, 0x91549523, 0x896a3425])
set_option maxRecDepth 10000 in
def packedNum_169 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd6525ad5, 0x25c8d096, 0x5b497356, 0x9814425d, 0x6c260514, 0x625b4989, 0x8098a6c2, 0x8e78262d, 0x52645109, 0x4d209914, 0x49995426, 0xa5426655, 0x2680dc99, 0xd1c9a047, 0x9a846268, 0x4726b15c, 0x6f1589b3, 0xe09c3602, 0xc8462719, 0xf27315c9, 0x45909cc5, 0x9d45727, 0x36027c1b, 0x27d1b49f, 0x1949fc55, 0xa045527f, 0x602825b0, 0x839e0a0b, 0x18a11542, 0x1c572861, 0x828716ca, 0x90a283, 0x8a402829, 0xe7829495, 0x2a4530a5, 0x5b0a986c, 0xa9b602a6, 0x342a8550, 0xac4d0aa9, 0x44abc572, 0xca5d2b0d, 0xc2b8140a, 0x8540ae05, 0xae2402b, 0x2572bad4, 0x2bd15caf, 0x970b0c60, 0xb19602c4, 0x572c79e0, 0xc917cb24, 0x5cb2b4a2, 0x2c5f2cb1, 0x2d41b0b, 0xa4d0b536, 0x4b6a342d, 0x1342db59, 0x2dd5b4b7, 0xd84b7a6c, 0xb7e782de, 0x592e0950, 0xe252cb83, 0x2cb90472, 0xaa442e49, 0xa2ec118b])
set_option maxRecDepth 10000 in
def packedNum_170 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x13cbba4, 0x4bc1552f, 0x2432f090, 0x2f2570bc, 0x4d0bd034, 0xbe0372f4, 0x332f80fc, 0xf88ecbe2, 0x8cbe8462, 0xf1272fc4, 0xf2fc4acb, 0xe090bf12, 0xbf8282f, 0xa6c2fe4a, 0x2fed80bf, 0x130c0040, 0xc0140300, 0x5d300980, 0x1180c03, 0x80c0a603, 0xc5d302d, 0xc304980c, 0x608cc136, 0xcc182730, 0x82f3060a, 0x3068ccc1, 0x8ecc1a37, 0xc1a3f306, 0x46306d34, 0x891cc22, 0x74c224f3, 0x3a493091, 0x1310118c, 0x80d0c524, 0xc704631, 0x82831e09, 0x31e950c7, 0x100c7c54, 0xc804c320, 0x65320500, 0x21160c83, 0x50c8a583, 0x8c653231, 0x6324d50c, 0x7154c9a4, 0xcca25132, 0x24b32c90, 0x32e11ccb, 0x90ccb84f, 0xcba4b32e, 0x54338d50, 0x3c11cceb, 0x1ccf04f3, 0xf34f33cd, 0xf33f15cc, 0x91ccfc5, 0xcd024f34, 0x94f34251, 0x342d1cd0, 0x15cd0b4f, 0xd145f345, 0x6d34691c, 0x4a980d29, 0x54d2e783])
set_option maxRecDepth 10000 in
def packedNum_171 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x325834c5, 0x434e1d0d, 0x6080d517, 0xd724c35, 0xa4c35c95, 0x35e950d7, 0x9e0d7a74, 0xdc846365, 0x4a374080, 0x75154dd2, 0x3cde0433, 0xe1433781, 0x637890cd, 0xe518df04, 0x8e104637, 0x14638692, 0x38a10ce2, 0x50ce284f, 0xe294f38a, 0x3138e118, 0xa2964e62, 0xeaa313, 0xca413b21, 0xb3bcd0ce, 0xed48ef34, 0xcefb5a3b, 0x3473c0d0, 0x3c0d2cf0, 0x110f034f, 0xf106c3c2, 0x443c59e0, 0xc8150f18, 0x80f46783, 0x5c603d69, 0xc3d9160f, 0x9160f7a5, 0xfb3543e, 0x46c3ed15, 0x3f2d50fc, 0x150fcc54, 0xfd3543f4, 0x4c3f5150, 0xfcd50fd8, 0x590104e3, 0x135a404d, 0xc4065110, 0x85b10206, 0x10267840, 0x5440a51, 0x4101b103, 0x15104678, 0x6164414, 0x60418901, 0x1f18107a, 0x51080544, 0x9824420d, 0x44269110, 0x89710a02, 0x10a86c42, 0xe7842a5b, 0x42c1510a, 0x9b10c06c, 0xc678430, 0x64432151])
set_option maxRecDepth 10000 in
def packedNum_172 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3ad150e9, 0x510f0244, 0xf45443c9, 0x643f1510, 0x45591024, 0xd1134344, 0x34b444d1, 0x444d3d11, 0xd5d11353, 0x1135b444, 0x53444d7d, 0x4515d114, 0x7d1145b4, 0x1c554451, 0xc4489111, 0xa9b11286, 0x112e7844, 0x6c44e15, 0x4519e114, 0xd5516836, 0x19c5545e, 0x5c468171, 0x7e1551b8, 0x69200344, 0x596c490d, 0x44979e12, 0x99e12614, 0xd2c6784a, 0xb4b4bed1, 0x4bed4d2f, 0xd6d2fb57, 0x2fb5f4be, 0x5f4bf15d, 0xc09b12fc, 0x39306784, 0x43564d05, 0x44d0d693, 0x41b13484, 0x13516c4d, 0x8444d59e, 0x4d855135, 0x8d137934, 0x381344de, 0x784e25b1, 0xe455138e, 0xd1392544, 0xa9344ea0, 0x4f39e13, 0xad913e26, 0x13f9244f, 0x1544ff19, 0x51115543, 0x57144c55, 0x4695c514, 0x4d52c941, 0x319e14b3, 0x814dc5a5, 0x4605409, 0x8542d915, 0xa97150c5, 0x952c6454, 0xb6c550d3, 0x5631b158, 0x15159354])
set_option maxRecDepth 10000 in
def packedNum_173 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5a034565, 0x7856c0d1, 0x7009d5be, 0x3d5c0475, 0xc2475701, 0xc57093d5, 0x4db15d06, 0x15db5457, 0x45d57715, 0x58215160, 0x1b16286c, 0x6486458e, 0x4f5a811d, 0xac9816a0, 0x616b3605, 0xca505aed, 0xd5b2d356, 0x4d156cb5, 0x56d3555b, 0xd685b657, 0x5b85156d, 0xd756fb4d, 0x703455be, 0x6c5c0d55, 0xc29b1709, 0x5170e785, 0x12545c45, 0xa5c75a17, 0xd1757334, 0x17445d5c, 0x4555d719, 0x5e0da176, 0x9e179b50, 0x7c96c5eb, 0x785f29b1, 0xf45517ce, 0x817d2545, 0xf3545fb1, 0xd606d357, 0xed558245, 0x18806c60, 0x854620d8, 0x62b9e188, 0x1758fa60, 0x98836641, 0x346624f9, 0x72979990, 0x19d14c6, 0xd4626749, 0x86751a99, 0x4d719ec5, 0x1a4b5568, 0x6786949b, 0x696551a5, 0xd75a7934, 0xa9c606a2, 0x406b1161, 0xc5155ada, 0xe1b1a456, 0x2a546c99, 0x56ce941b, 0xc941b4c5, 0x5bca506d, 0x6786f2d3])
set_option maxRecDepth 10000 in
def packedNum_174 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6f6551bd, 0x9e1bda54, 0xc08366fb, 0x5d7024d9, 0x284d1c0c, 0xb9ca3667, 0xba50728d, 0xd744d39c, 0x3181d435, 0x1d513e75, 0xa5075657, 0x756d75d5, 0x5a9d5d62, 0xd636c757, 0x6c760d75, 0x7a4d1dc1, 0x41e8a357, 0x21547a85, 0x47c9161f, 0xcd15f314, 0x9f34667c, 0x2647cd1b, 0x8029b1fd, 0x16a00e78, 0x306c80b, 0x6480c982, 0x1009203b, 0x72061248, 0x64648189, 0x481ed3a0, 0x894a09b6, 0xa0a26a82, 0x35a828d5, 0x828d8a0a, 0x1920a36e, 0xcc5782b, 0x6c83316e, 0x36d520d4, 0x920dc548, 0xe3668371, 0xe83915a0, 0xb5920e46, 0x20f93e83, 0xb4d83e94, 0x83ed760f, 0x4d20fc62, 0x10c5d840, 0x5584ad16, 0x4b5ba12b, 0xb2136788, 0x436d8505, 0x58529621, 0x60d214b5, 0x215b6685, 0x35d85817, 0x8595aa16, 0xd5616b45, 0x16c6685a, 0x2485b5ba, 0x5c492170, 0xba172668, 0x812485c9, 0x686091a1, 0x11561826])
set_option maxRecDepth 10000 in
def packedNum_175 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa1856e86, 0xa6686291, 0x8629ba18, 0x58a18c5d, 0x19246863, 0x6e866d9a, 0x68d9a19b, 0xaa1a36a8, 0xa5608691, 0x886958a1, 0x95aa1a56, 0xa1aa3886, 0xb6e86ad9, 0x86b19a1a, 0x19a1b144, 0x1b46e86d, 0x3486d59a, 0x6e8e21b8, 0x721bb548, 0xbb6e86ed, 0x186f19a1, 0xf5a61bd6, 0x21c16286, 0x16e8705b, 0x870d7a1c, 0x5861cc6e, 0x1cd69873, 0x48876112, 0x76d121da, 0x221db458, 0xdd66876d, 0xd8789821, 0xad161e36, 0x61ed6e87, 0x93487cd5, 0x87ed9a1f, 0x15620366, 0x2056e881, 0x6c884512, 0x879c2219, 0x1221e788, 0x29548885, 0xc88d1922, 0xe5f22346, 0x22414488, 0x45889515, 0x8965f225, 0x5762bb55, 0x2ec558b8, 0x648be5b2, 0xcb5a6311, 0x7638b5d8, 0x95688e41, 0x88e81b23, 0xb5a23a67, 0xe3d6788e, 0x4578f8d1, 0x8f917e3e, 0x5523ee78, 0x44e78904, 0x789264da, 0x349024be, 0xe2506789, 0x467894b9])
set_option maxRecDepth 10000 in
def packedNum_176 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x497e0925, 0x5526282, 0x26483099, 0x150992d6, 0x99894266, 0x9426685c, 0x6725099a, 0x509a2172, 0xa2d3668a, 0x36691509, 0x9a509a49, 0xd9a6d366, 0xb1826a35, 0xa6b0329a, 0x45d9ac0f, 0x9b48d66c, 0x11a6e044, 0x6e04c9b8, 0x5d9b8192, 0xbad2a6e4, 0x766ec5d9, 0xfa469bd1, 0x49bf1766, 0xa27002, 0x2702649c, 0x8429c210, 0x9c213270, 0x50a7084e, 0x7094e9c2, 0x469c2d76, 0xc5176712, 0x12730509, 0x93559dcd, 0x59e69567, 0xb1627a35, 0x27ba649e, 0x5d9fc91, 0xa1057684, 0x5a284250, 0x84845a11, 0x60a12516, 0x159e2853, 0x7685854a, 0x6568a181, 0xca1a1168, 0xcd368705, 0x687b55a1, 0x250a2057, 0xa215a288, 0x9b288945, 0x89360a24, 0x54a259e2, 0x26952899, 0xa28a568a, 0xb24da2b1, 0x4a311428, 0x61229984, 0x29aa64a6, 0xd68a6c99, 0xab01729f, 0xd6ab1930, 0xbaa35ac6, 0x44aead5a, 0xf6132bbb])
set_option maxRecDepth 10000 in
def packedNum_177 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x82be25da, 0xf568afd5, 0x4b00112b, 0x2d52c083, 0x2c0b5cb0, 0x844b041b, 0xb0ad12c2, 0x582c2b48, 0xcf568b3d, 0x5cb40d52, 0x7ad52d48, 0x72e234db, 0xc344bae9, 0xdbc8542e, 0x8092f4b4, 0x316b4dc2, 0x354caed5, 0xcbd5832e, 0x5a330354, 0x35560ccd, 0x60ce2d13, 0x55833ad, 0x7b44b45d, 0x6560d131, 0x8d251534, 0xf5834bc6, 0xb4c560d2, 0x84ad3211, 0xd3252b4c, 0xd1b4ca4a, 0x53b56d32, 0x54d54db3, 0x5e16355b, 0x5b59454d, 0xcc6cd6d1, 0xdd855835, 0xe9377ab4, 0x77cb4dde, 0x35ce02d3, 0xe08d3781, 0x56b82854, 0x8734de1a, 0x4de1e533, 0x22103882, 0x338884ce, 0x6a50e481, 0xebf1439, 0x3b3c5])
set_option maxRecDepth 10000 in
def packedNum_178 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_157, packedNum_158, packedNum_159, packedNum_160, packedNum_161, packedNum_162, packedNum_163, packedNum_164, packedNum_165, packedNum_166, packedNum_167, packedNum_168, packedNum_169, packedNum_170, packedNum_171, packedNum_172, packedNum_173, packedNum_174, packedNum_175, packedNum_176, packedNum_177])
set_option maxRecDepth 10000 in
def packedNum_179 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1a00001, 0x9300a600, 0x4c155104, 0xc1e5b066, 0x27cb0942, 0x8b0aa60, 0x550cd603, 0x80fa3039, 0x10e40418, 0x27344789, 0x9244d251, 0x64588d15, 0xc620f16f, 0x6d971977, 0x7491cd40, 0x491e66c7, 0x820a5c80, 0x23944885, 0x6e2892a4, 0xc1c9e142, 0x18a4d728, 0x4ac092aa, 0xb48c2b96, 0xc412de4c, 0xc72f204b, 0x92fa18bc, 0x30914c00, 0xf10c381, 0x814c4c53, 0x14c74131, 0xcc8c431e, 0xcd833273, 0xec833908, 0xc334320c, 0x134e08d2, 0x35114d40, 0x5b08d585, 0x118d7443, 0x24d9c536, 0x4dd5036c, 0xe38c3852, 0x7c339a14, 0xc03a204e, 0x23a300e8, 0x3a508e8c, 0xa908e9c2, 0xc0ceac13, 0xcebc13a, 0x4ecc73b0, 0xeec13ba0, 0xf423bc04, 0x803bf0ce, 0x13c204f0, 0x3c40cf0c, 0xcd14f1c6, 0x718f4853, 0x14f7443d, 0x4f9883e1, 0xfbc13ee0, 0xd043f010, 0x833f808f, 0x53fd18fe, 0x4080d00c, 0x141502c9])
set_option maxRecDepth 10000 in
def packedNum_180 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0106464, 0x4907c641, 0x90dc4425, 0xf4443b0, 0x14444111, 0x46449011, 0x344f0512, 0x45309140, 0x5c151547, 0x20518414, 0xd18c346, 0x51a46466, 0x1f0846f3, 0x30448421, 0x86490192, 0x49c0525, 0x49d0d274, 0xa7192807, 0x212b434, 0xd2e054b, 0x130004bd, 0x31024c01, 0x2804c611, 0x864ca113, 0x74d41533, 0x4e015364, 0xe8053943, 0xe093a454, 0xd3c004e, 0x13cc04f0, 0x3cc04f30, 0xd454f309, 0x44fa093, 0x500113f, 0x50401410, 0x6094102, 0xa1942025, 0x15440350, 0x14600513, 0x46005180, 0x68151809, 0xc351b114, 0x15220947, 0x52521490, 0x2f0d4b42, 0x4114c825, 0x154e0453, 0x9504553c, 0x52075460, 0x40754f05, 0x825571d5, 0x85604157, 0x578095c0, 0x7f115e85, 0xb1d60c85, 0x11648158, 0x165c4593, 0x66c059b0, 0x6c259b01, 0xc459d196, 0x45a70968, 0x5ad116a4, 0xba216c49, 0x60170845])
set_option maxRecDepth 10000 in
def packedNum_181 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x571825c, 0x572435c8, 0x74415cc1, 0x5425d20d, 0x415d7097, 0x5da0576, 0x5db0976c, 0xe2097745, 0x62179025, 0x117b845e, 0x17d835f2, 0x7f415f91, 0x445fe0d, 0xc5605098, 0x560c0d81, 0x6140583c, 0x17298542, 0x70188466, 0x989c162, 0x98a85628, 0x8c4262f0, 0xd4163309, 0x6636098, 0x263e0d8e, 0x6430d904, 0x4b019185, 0xf1192c46, 0x594c364, 0xd95c5656, 0x98c765c1, 0xa8066a01, 0x4666a4d9, 0x6683099f, 0x68b21a14, 0x9879a4c5, 0x905ad936, 0x5b2816c, 0xdb3056cb, 0xb5066d10, 0x7c56da15, 0x886e409b, 0x56ee15b9, 0x6f805bcc, 0x49be47, 0xd29c48b7, 0x11c9c371, 0x9cb8172a, 0xcc4672f0, 0xe837370d, 0xc173d09c, 0x474005cf, 0x7450dd04, 0x4a1dd202, 0x311d4427, 0x5d5c175, 0x5d642758, 0xd70275b0, 0x78175e01, 0xc275f11d, 0x76501d8, 0x76505d94, 0x6705d981, 0x90dda017, 0x9db0176])
set_option maxRecDepth 10000 in
def packedNum_182 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xddbc176d, 0xdcc17700, 0xd4077405, 0x4577501d, 0xa77a05dd, 0x78509dec, 0x8905e1c2, 0xb11e2817, 0xde3c578, 0x1e5c1794, 0xe6007980, 0x64379805, 0x4179c05e, 0x279e0de7, 0x7a319e84, 0xae09ea45, 0x405ec047, 0xded417b, 0x5ee427b6, 0xef067bb0, 0x1027c209, 0xc47c605f, 0x87cb0df1, 0x7d61df38, 0xe415f747, 0xc4dfa437, 0x5ffd17e, 0xa044a810, 0x94181b2, 0x98282602, 0x41828060, 0x282a020a, 0x82c120a8, 0x350e0c05, 0x9160e018, 0x360f8e83, 0xe164884c, 0x1a028611, 0xb0186a0a, 0x4386d021, 0x88700e1b, 0x87b1a1cc, 0x86222045, 0x40e23868, 0x2a25c189, 0xe2888898, 0x2b408aa0, 0xb838ad06, 0x808b1062, 0x28b2062c, 0x8b50e2cc, 0xb9062e01, 0xd0a2e838, 0x22fc08b, 0x62fc08bf, 0x30008bf0, 0x888c00a, 0x8d8ca023, 0x18d72e32, 0x8e306388, 0xe5063901, 0x81239828, 0x3a3b018e, 0x63ec88ed])
set_option maxRecDepth 10000 in
def packedNum_183 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x41019030, 0x14090502, 0x42905024, 0x19070241, 0x9080641c, 0xa264241, 0xd4a44ca9, 0x64bc091, 0xe4c0092f, 0x4cc19300, 0xf809342a, 0xc093e164, 0x29430250, 0x9450a50c, 0x4b0e51c4, 0x10e53839, 0x2550295, 0x25580956, 0x55819560, 0x5c095702, 0x419570a5, 0x95a0256, 0x95a06568, 0x5b0256c0, 0xb0256c09, 0x256c195, 0x2570295c, 0x578195e0, 0x84395f0a, 0x40964065, 0x19650659, 0x9670e598, 0x6a025a80, 0xd065a839, 0xa5b8496, 0x25d01972, 0x5d429750, 0xdc197702, 0x42978065, 0x97b025e, 0x97b0a5ec, 0x7f025f42, 0xa5fc19, 0xe608298, 0x261c1984, 0x62039880, 0x30098b06, 0x298c026, 0x398e0a63, 0x99306640, 0x951e6501, 0xb06670f9, 0x166b029a, 0xa6cc19ae, 0x6d829b40, 0xe009b802, 0x9b8026, 0x9b80e6e, 0x9bb0a6ec, 0xbe066f41, 0xa6fc19, 0xa70829c, 0x671819c4, 0x72009c70])
set_option maxRecDepth 10000 in
def packedNum_184 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2009c802, 0x9c8027, 0x9c81a72, 0x9ce0e738, 0xd2227441, 0xa0276809, 0x1676809d, 0x277c09da, 0x77c19df0, 0x8009e002, 0x829e00a7, 0x9e40278, 0x9e402790, 0xe4027900, 0x40679009, 0x679429e, 0x27a009e7, 0x7a019e80, 0xa409e902, 0x409e9027, 0x9e9027a, 0x9e9227a4, 0xf4067c43, 0x5027d409, 0x27d409f, 0x27d439f5, 0x7e039f80, 0xf049fb06, 0x81a000a7, 0xa030280, 0xa030a80c, 0x60a8141, 0xa028202a, 0xa8280a0, 0x28300a0a, 0x8300a0c0, 0x340a0c06, 0x41a0d028, 0xa0e0683, 0xa0f0a83c, 0x110a8440, 0x30684c0a, 0x28500a1, 0x68502a14, 0x85c2a160, 0x701a190e, 0x1a1d0e8, 0xa210688, 0xa2202888, 0x24128882, 0x80a8a00a, 0x28a81a2, 0x28ac2a2b, 0x8b41a2d0, 0xb81a2e02, 0xa2f068, 0xa30028c, 0xa30068c0, 0x330a8c42, 0x5028d40a, 0xa8d40a3, 0x28dc0a35, 0x8ec3a371, 0xf81a3e02])
set_option maxRecDepth 10000 in
def packedNum_185 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0a3f028, 0xa3f028f, 0xa3f028fc, 0x3f0a8fc0, 0x3029042a, 0xa90c1a4, 0xe9181a44, 0x9285a470, 0x443a4f0a, 0xc0a540e9, 0xa570295, 0xa570695c, 0x5b0e9603, 0xe029780a, 0xa9781a5, 0xa9840a5f, 0x98c0a610, 0x902a6306, 0x84a66029, 0xa6a0299, 0xa6a129a8, 0x70029b82, 0x2029c02a, 0x29c82a7, 0xa9d03a74, 0x9e40a770, 0xf02a790e, 0x42a7e0e9, 0xa8302a0, 0xa830ea0c, 0x8812a182, 0xf06a303a, 0x2a400a8, 0x6a404a90, 0xa542a940, 0x681a970e, 0x2a9b06a, 0x3a9e06a7, 0xaa206a7c, 0xa502a8c2, 0x80aa943a, 0xaaa80aa, 0x2ab01aaa, 0xab40aad0, 0xc02aad0e, 0x80ab202a, 0x2ab20aac, 0xab602ad0, 0xb602ad80, 0x606ad80a, 0xaadc1ab, 0x6ae80ab8, 0xaec1aba0, 0xf40abc06, 0x80abd06a, 0xabe0aaf, 0xac006b00, 0xc40ab043, 0x602b180a, 0x6b180ac, 0x2b1c0ac6, 0xb1c0ac70, 0x1c0ac702, 0xc0ac702b])
set_option maxRecDepth 10000 in
def packedNum_186 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xac702b1, 0xac706b1c, 0xcb06b203, 0xc02b300a, 0x2b300ac, 0x2b300acc, 0xb300acc0, 0x300acc02, 0x3acc02b, 0xacf02b3, 0xacf02b3c, 0xd00ab3c1, 0x406b482a, 0x2b540ad, 0x2b540ad5, 0xb540ad50, 0x585ad506, 0x2adb06b, 0xade0ab7, 0xae002b80, 0xe002b800, 0x102b801a, 0x2b840ae, 0x2b840ae1, 0xb840ae10, 0x883ae106, 0x80ae506b, 0xae602b9, 0xae606b98, 0xe70ab9c0, 0x90aba40a, 0x2bac3ae, 0xabb80aee, 0xbc02aee0, 0xcc0af206, 0xaf306b, 0x1af402bd, 0xaf502bd0, 0xf502bd40, 0x606bd41a, 0x6bdc2af, 0x6be80af9, 0xbec1afa0, 0xf82afc0a, 0xb0002b, 0x1b0002c0, 0xb0106c00, 0x202c080, 0x302c081b, 0xec0c2b0, 0x2c200b05, 0xc200b080, 0x281b080a, 0x80b0b0ec, 0xb0e06c3, 0xb0f02c3c, 0xf12c3c0, 0x40ac4c1b, 0x2c580b1, 0x2c580b16, 0xc581b160, 0x5c0b1702, 0xc0b1702c, 0xb1706c5])
set_option maxRecDepth 10000 in
def packedNum_187 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb1812c60, 0x1e02c702, 0xe02c780b, 0x6c783b1, 0x6c880b21, 0xc8c0b220, 0x8c0b2302, 0xc1b2302c, 0xb2406c8, 0xb2506c94, 0x2702c981, 0x802c9c1b, 0x2ca00b2, 0x6ca00b28, 0xca41b280, 0xac1b2a06, 0x42b2c16c, 0x1b3306cc, 0xb350acd0, 0x3802cdc1, 0x806ce00b, 0x2ce40b3, 0x2ce40b39, 0xce41b390, 0xe80b3a02, 0xc0b3a06c, 0xb3b06ce, 0xb3c02cf0, 0x3c02cf00, 0xc02cf00b, 0x2cf01b3, 0x2cf40b3d, 0xcf40b3d0, 0xf40b3d02, 0x40b3d02c, 0xb3d02cf, 0xb3d02cf4, 0x3d06cf40, 0xe02cf80b, 0x2cf81b3, 0x2cfc0b3f, 0xcfc0b3f0, 0xfc0b3f02, 0xc0b3f02c, 0xb3f02cf, 0xb3f02cfc, 0x3f02cfc0, 0xf02cfc0b, 0x2cfc2b3, 0xad045b41, 0xd202b460, 0x280b4a02, 0x80b4a02d, 0xb4a02d2, 0xb4a02d28, 0x4a02d280, 0xa02d280b, 0x6d280b4, 0x2d2c1b4a, 0xd300b4c0, 0x301b4c02, 0x80b4d06d, 0xb4e06d3, 0xb4f02d3c])
set_option maxRecDepth 10000 in
def packedNum_188 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4f0ad3c0, 0x102d440b, 0x6d440b5, 0x6d482b51, 0xd541b540, 0x580b5602, 0x83b5602d, 0x2b5902d5, 0xb5b06d64, 0x5c06d700, 0xe06d741b, 0xed7c6b5, 0x6da03b65, 0xdb00b6b0, 0xb81b6c0a, 0x83b6f0ed, 0x3b7506dc, 0xb7916dd8, 0x8006df82, 0x306e042b, 0xee103b8, 0xee284b87, 0xe443b8e0, 0x580b940a, 0x4b960ae, 0x4b9c12e6, 0xba402e80, 0xa916e905, 0xf0eeb81b, 0x1aec8bba, 0xaf0c6bbd, 0xf4cbbc92, 0x946bde1e, 0x46beb2af, 0x6bfb1afd, 0xc070f004, 0xf070285, 0x11f0401c, 0xb0602c1, 0x70703c1a, 0x801c1f0, 0x8c3c210b, 0xc0c26070, 0xc270b09, 0xc29030a4, 0x290b0a40, 0xc030ac1c, 0x30b02c2, 0x70b81c2e, 0xc01c2f0, 0xd02c310f, 0xc5c36070, 0x1c3c0f0d, 0xc40130fc, 0x44071100, 0x7071142c, 0x171201c4, 0x71383c49, 0x1480c510, 0x600c521b, 0x41c58071, 0x1c5a0716, 0xc5c0716c, 0x5d071740])
set_option maxRecDepth 10000 in
def packedNum_189 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x31782c, 0x71802c6, 0x318c0c62, 0x18c3c630, 0x981c6603, 0xc5c67031, 0xc6c0f19, 0xc6f031bc, 0x6f031bc0, 0x31bc1c, 0x31c00c7, 0x31c02c70, 0x1c80c720, 0xcc0c7207, 0xc0c73031, 0xc73031c, 0xc730f1cc, 0x76031d80, 0x6071d80c, 0x31dc0c7, 0x71dc0c77, 0x1e00c770, 0xe01c7803, 0x40c79031, 0xc79071e, 0xc7a031e8, 0x7b031e81, 0xb031ec0c, 0x71ec2c7, 0x31f80c7d, 0x1f81c7e0, 0xfc0c7f03, 0xc0c7f031, 0xc7f031f, 0xc7f031fc, 0x7f031fc0, 0xf0b1fc0c, 0x32040c7, 0x32040c81, 0x2040c810, 0x40c8103, 0x40c81032, 0xc810320, 0xc8107204, 0x82032080, 0x2032080c, 0x72080c8, 0x320c0c82, 0x20c1c830, 0x180c840b, 0x82c86032, 0x1c880b21, 0xc8b03228, 0x8e0f22c3, 0x30f2442c, 0x172584c9, 0x327c3c9a, 0x2881ca20, 0x901ca307, 0x46ca5032, 0x1cab1329, 0xcb00f2bc, 0xb7232cc4, 0x1072fc2c])
set_option maxRecDepth 10000 in
def packedNum_190 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33088cc, 0x33281cca, 0x32c6ccb0, 0x440cd103, 0x40cd1033, 0x1cd10334, 0xcd203344, 0xd2073480, 0x40734c1c, 0x133541cd, 0x73681cd6, 0x3700cdb0, 0x700cdc03, 0xcdc033, 0x1cdc0337, 0xcdd03370, 0xdd033740, 0xd033740c, 0x33741cd, 0x33780cde, 0x3785cde0, 0x982ce30f, 0x43ce8073, 0x3cec0b3a, 0xcf1073b8, 0xf60b3c84, 0xc0f3e04c, 0x133fc1cf, 0xb4105d00, 0x43c4d091, 0x4c0d1303, 0xc0d13034, 0xd130344, 0xd130344c, 0x130344c0, 0x30344c0d, 0x344c0d1, 0x344c2d13, 0x4540d150, 0x540d1503, 0x40d15034, 0xd150345, 0xd1503454, 0x15034540, 0x50b4540d, 0x745c0d1, 0x34601d17, 0x4640d190, 0x640d1903, 0x40d19034, 0xd190346, 0xd1907464, 0x1a034680, 0xa074680d, 0x346c1d1, 0x34700d1c, 0x4700d1c0, 0x700d1c03, 0xd1c034, 0xd1c0347, 0xd1c03470, 0x1c034700, 0xc034700d, 0x34700d1])
set_option maxRecDepth 10000 in
def packedNum_191 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x34700d1c, 0x4701d1c0, 0x740d1d03, 0x80d1d074, 0xd1e0347, 0xd1e03478, 0x1e034780, 0xe0b4780d, 0x34801d1, 0x34840d21, 0x4840d210, 0x840d2103, 0x40d21034, 0xd210348, 0xd2103484, 0x21034840, 0x1034840d, 0xb4840d2, 0x748c1d21, 0x4940d240, 0x980d2507, 0xc1d26074, 0x2d280349, 0xd2a034a0, 0x2b0f4a81, 0xf034b81d, 0xf4bc0d2, 0x34c80d2f, 0x4c80d320, 0xc80d3203, 0x81d32034, 0x1d33074c, 0xd35034d0, 0x35034d40, 0x5034d40d, 0x34d40d3, 0x34d40d35, 0x4d40d350, 0xd40d3503, 0x40d35034, 0x2d35034d, 0xd37034d4, 0x38034dc1, 0x8034e00d, 0x34e00d3, 0x74e01d38, 0x4e80d390, 0xec0d3a07, 0xc0d3b034, 0xd3b074e, 0xd3c034f0, 0x3c034f00, 0xc034f00d, 0x34f00d3, 0x34f00d3c, 0x4f00d3c0, 0xf00d3c03, 0xd3c034, 0x1d3c074f, 0xd3e034f4, 0x3e074f80, 0xf034fc0d, 0x74fc1d3, 0x35040d40])
set_option maxRecDepth 10000 in
def packedNum_192 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5040d410, 0x40d4103, 0x40d41035, 0xd410350, 0xd4103504, 0x41035040, 0x1035040d, 0x35040d4, 0x75040d41, 0x5081d410, 0xc0d4303, 0x1d43075, 0x1d450351, 0xd4607514, 0x470351c0, 0x70351c0d, 0x351c1d4, 0x35201d48, 0x5240d490, 0x281d4907, 0xc0d4b035, 0xd4b0352, 0xd4b0352c, 0x4b0752c0, 0xc035300d, 0x35300d4, 0x35300d4c, 0x5300d4c0, 0x300d4c03, 0x1d4c035, 0xd4d0353, 0xd4d03534, 0x4d035340, 0xd035340d, 0x35340d4, 0x35340d4d, 0x5340d4d0, 0x380d4d07, 0x80d4e035, 0x1d4e0353, 0xd4f03538, 0x4f0353c0, 0xf0353c0d, 0x353c1d4, 0x35400d50, 0x5401d500, 0x441d5103, 0x80d52035, 0xd520354, 0xd5203548, 0x52035480, 0x2035480d, 0x35480d5, 0x35480d52, 0x5480d520, 0x480d5203, 0x80d52035, 0x1d520754, 0xd540354c, 0x54035500, 0x4035500d, 0x75501d5, 0x35580d55, 0x5580d560])
set_option maxRecDepth 10000 in
def packedNum_193 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x580d5603, 0x80d56035, 0xd560355, 0xd5603558, 0x56035580, 0x6035580d, 0x35580d5, 0x35580d56, 0x5580d560, 0x580d5603, 0x81d56035, 0xd570755, 0xd5803560, 0x58035600, 0x8035600d, 0x35600d5, 0x75600d58, 0x5640d580, 0x680d5907, 0x81d5a035, 0x2d5b0356, 0xd5d0356c, 0x5e035741, 0xf035781d, 0x357c0d5, 0x357c1d5f, 0x5800d600, 0x801d6003, 0x40d61035, 0xd610358, 0xd6103584, 0x61075840, 0x2035880d, 0x75881d6, 0x75900d63, 0x5940d640, 0x980d6507, 0x80d66035, 0xd660359, 0xd6603598, 0x66035980, 0x7035981d, 0x359c0d6, 0x359c0d67, 0x59c0d670, 0xa40d670b, 0x42d69035, 0xd6b075a, 0xd6c035b0, 0x6c035b00, 0xd035b01d, 0x35b40d6, 0xb5b40d6d, 0x5bc2d6d0, 0xf02d712f, 0xd7e0b5, 0xd800360, 0xd8003600, 0x80036000, 0x36000d, 0x36000d8, 0xf6000d80, 0x60c1d800, 0x102d8403])
set_option maxRecDepth 10000 in
def packedNum_194 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0d86076, 0xd870361, 0xd870761c, 0x88076200, 0xa0b6241d, 0x36300d8, 0xb6305d8c, 0x64c1d910, 0x580d940b, 0x81d96036, 0xd970765, 0xd9803660, 0x98036600, 0xa036602d, 0x36680d9, 0x36684d9a, 0x6780d9e0, 0x781d9e03, 0xc0d9f036, 0x1d9f0367, 0xda00367c, 0xa0036800, 0xb6800d, 0x36880da, 0x36880da2, 0x6880da20, 0x880da203, 0x80da2036, 0x2da20368, 0xda403688, 0xa4076900, 0x5036940d, 0x36940da, 0x36940da5, 0x6940da50, 0x940da503, 0x40da5036, 0xda50369, 0xda503694, 0xa5036940, 0x5036940d, 0x76940da, 0x76981da5, 0x6a01da70, 0xa81da907, 0x80dab0f6, 0xdae036b, 0xdae036b8, 0xae076b80, 0x36bc1d, 0x136c01db, 0x76d40db1, 0x6d80db50, 0xd80db603, 0x80db6036, 0x1db6076d, 0xdb8076dc, 0xba0b6e41, 0xd0b6f01d, 0x36fc3db, 0x37080dc2, 0x7080dc20, 0x80dc203, 0x80dc2037])
set_option maxRecDepth 10000 in
def packedNum_195 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xdc20370, 0xdc203708, 0xc2037080, 0x2037080d, 0x37081dc, 0x370c0dc3, 0x70c0dc30, 0xc0dc303, 0xc1dc3037, 0xdc40770, 0xdc507714, 0xc6037180, 0x6037180d, 0x37180dc, 0x37180dc6, 0x7180dc60, 0x180dc603, 0x80dc6037, 0xdc60371, 0xdc603718, 0xc6037180, 0x6037180d, 0x37180dc, 0x37180dc6, 0x7180dc60, 0x180dc603, 0x80dc6037, 0xdc60371, 0xdc603718, 0xc6037180, 0x6037180d, 0x37180dc, 0x37180dc6, 0x7180dc60, 0x180dc603, 0x80dc6037, 0xdc60371, 0xdc607718, 0xc80371c1, 0x8037200d, 0x37200dc, 0x77200dc8, 0x7240dc80, 0x280dc907, 0x80dca037, 0xdca0372, 0xdca03728, 0xca037280, 0xa037280d, 0x37280dc, 0x37280dca, 0x7280dca0, 0x281dca03, 0xc0dcb037, 0xdcb0372, 0xdcb0372c, 0xcb0372c0, 0xb0372c0d, 0x372c0dc, 0x372c0dcb, 0x72c0dcb0, 0x2c0dcb03, 0xdcb037])
set_option maxRecDepth 10000 in
def packedNum_196 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_179, packedNum_180, packedNum_181, packedNum_182, packedNum_183, packedNum_184, packedNum_185, packedNum_186, packedNum_187, packedNum_188, packedNum_189, packedNum_190, packedNum_191, packedNum_192, packedNum_193, packedNum_194, packedNum_195])
set_option maxRecDepth 10000 in
def packedNum_197 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4c0003f, 0x1017002, 0x1f00606c, 0xa08c020, 0xac030270, 0x402f00e0, 0x70120cc0, 0x60ec0503, 0xc0603f01, 0x4701a10, 0x1e12c07, 0x48c0804f, 0x9127022, 0x2f0264ac, 0x2a4cc0a1, 0xec0b1370, 0xc13f02e4, 0x703250c0, 0x652c0d14, 0xc0e14f03, 0x23703a8c, 0x3e8ec0f, 0x90c1023f, 0x11247042, 0x4f04692c, 0x4ad0c122, 0x2c133470, 0x434f04ed, 0xe0520741, 0x60c81501, 0x81603e05, 0x4705a11, 0x5e12817, 0x15c1804f, 0x1905f062, 0x2a066498, 0x684c8149, 0x181a93e0, 0xb94a06c5, 0xe0705481, 0x48c81c95, 0xc1da3e07, 0xa4f07891, 0x7c95c1e, 0xd0c1fa5f, 0x20b4b080, 0x5b084d4c, 0x8914c21b, 0x6c22c570, 0x3c5f08d1, 0xd0660482, 0x8c81512, 0xc24a4a09, 0xb47094d0, 0x98d2c25, 0xd5c26b4f, 0x27b5b09c, 0x5b0a115c, 0x5207428c, 0xc82901e0, 0xa03e0a60, 0x70aa1182, 0xe1282b04, 0x82c04f0a])
set_option maxRecDepth 10000 in
def packedNum_198 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x92e05248, 0xb48c82c, 0xd0c2da3e, 0x2eb4b0b8, 0x570bcd6c, 0xc116c2fc, 0xc82c82a0, 0x104a0c20, 0xe0c61483, 0x84f82912, 0xc329460c, 0xa4f0cc91, 0xd095c33, 0xd0c34a5f, 0x35b4b0d4, 0x5b0d8d4c, 0xdd14c36b, 0x6c37c570, 0x8c5f0e11, 0x60560883, 0x60a83902, 0x83982e0a, 0x8470e811, 0xec1283a, 0x15c3b84f, 0x3c85f0f0, 0x2e068488, 0xf4508309, 0xfc3d94e0, 0xea470f88, 0x70fc93c3, 0x97c3fa5, 0xc40b4310, 0xb53104d2, 0x108d6c41, 0x15c42c53, 0x43c5b10d, 0x4a11117c, 0x144c0448, 0xf0459311, 0x693d1184, 0x711c51c4, 0x57c4795, 0xc48b4a12, 0xc5f12515, 0x12807849, 0xb84a826, 0x4b84612c, 0x4a130518, 0x3491c4c9, 0x7c4da571, 0xec571389, 0x213d17c4, 0xe1081a81, 0x45012513, 0x1331424a, 0x1464fc51, 0x51c52143, 0x5314b14a, 0x5314e53c, 0x5255c541, 0x7c5515b1, 0xa23e1565, 0x31589184])
set_option maxRecDepth 10000 in
def packedNum_199 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcd2c56b4, 0xc57b5315, 0xc53160d6, 0x16515c58, 0x17c59c5b, 0x5a81e169, 0x2e16c098, 0x700f85b8, 0xf83d1321, 0xca3f13e4, 0xf17495c5, 0x8d4c5da5, 0x85eb5b17, 0x2a06c04, 0x17c48c4c, 0x4ac5f927, 0x6092f180, 0x3b1844dc, 0x88504619, 0x4c6294d1, 0x395718c5, 0xf19056c6, 0x48dc6495, 0x465a3b19, 0xa5319890, 0x19c95c66, 0x97c67a5b, 0x5ab4d1a0, 0x5f1a2d5c, 0x5e088693, 0xa8698260, 0xa02e0ae0, 0xe0ec0c86, 0xc15c6a83, 0x86b85f1a, 0x12e06e48, 0x1124d831, 0x8fc4c93a, 0x6ca471b0, 0x5f1b495c, 0xb8d2c6da, 0x6c6eb531, 0xfc571bcd, 0x21c117c6, 0x248c3d82, 0x47112f1c, 0x1391c64d, 0x1ca54c72, 0x56c73157, 0x7415f1ce, 0x531d28e4, 0xd696c752, 0xb8760261, 0x703e1da0, 0x21de1187, 0x64b81c12, 0xc783430c, 0x1231e2d2, 0x1e649c79, 0x4bc7a12b, 0x7b1331ea, 0x3b1ee4dc, 0xf24fc7c1, 0x747d1511])
set_option maxRecDepth 10000 in
def packedNum_200 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe2331f65, 0xb1fa8dc7, 0xe8fc7f23, 0x4802511f, 0x26202d7, 0x2060b881, 0x1188203e, 0x8323f20a, 0x4f20e91c, 0x12d0c842, 0x488534b2, 0x59230720, 0x32184ac8, 0xc4ec8693, 0x48794521, 0xa3322052, 0x2248dc88, 0x8fc89a3b, 0x8aa49228, 0x1122cd14, 0x2e064158, 0xa41d0212, 0x103f0b40, 0xf17c11c5, 0x415c7084, 0x48585f1e, 0x93e2304f, 0x2345188c, 0x5288d947, 0x8e94f238, 0x5f23c55c, 0x405908f9, 0xd4909652, 0xc23d2448, 0x72469088, 0xa9389224, 0xc9324f24, 0x25f24e95, 0x252d0c94, 0xd489534b, 0x96353256, 0x5e25ad6c, 0x5f14c973, 0x6c984572, 0x945f2631, 0x12660c09, 0xa0f09a03, 0xc5f84726, 0x1211e615, 0x2324f491, 0x15c9b34a, 0x9c01926f, 0x5718011c, 0x1817c7a0, 0x189c92e2, 0xda3d2745, 0x727891c9, 0xc97c9ea5, 0xc9fb5227, 0xc5f28115, 0x76044a0, 0x842d819, 0xa10290a6, 0x3f0f80cc])
set_option maxRecDepth 10000 in
def packedNum_201 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7210c518, 0x2c608471, 0x104f1b01, 0xb1ea15c7, 0x4c48305, 0x89d93923, 0x14e28650, 0x2308f4a2, 0x9189ca3e, 0xa324a28a, 0x4b28ed0c, 0x92d6ca43, 0x6ca54572, 0x60192971, 0x71480fca, 0xa17c7b05, 0x8a692e21, 0x95429c4f, 0x2a0570a7, 0x8f891a32, 0xa8a45286, 0x5f2a495c, 0xa8d4ca9a, 0x4caab5b2, 0x301f0780, 0x70fa08c3, 0x40ac4702, 0xc5282f13, 0x83b1840d, 0x2ac1046c, 0x124ab843, 0xac04f0ae, 0x5b1ee15c, 0x4848c838, 0xc49e12b2, 0xc9392a24, 0x72b44eca, 0x88ecada3, 0xcaea412b, 0x2492bc90, 0x2be93ca3, 0x96cb0257, 0xa6b4d2c2, 0x4f2b2d38, 0xc4d5cad3, 0x64178112, 0x303f2c60, 0x718611c5, 0xc17c7c05, 0x88e13221, 0x9452c84f, 0x2ca518ac, 0x55cad147, 0xb395f2cc, 0x472b2914, 0xd0934ad2, 0x7cb4a572, 0x5b4b2d49, 0xb2d8d4cb, 0xd15cb6b5, 0xcb7c5f2d, 0x81f07a04, 0xfc08c33, 0xd05382f])
set_option maxRecDepth 10000 in
def packedNum_202 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb88382e0, 0x572e40e4, 0x1016c7c8, 0x8c929222, 0x212e24c4, 0x92ca4d4a, 0x68e4b414, 0x4ba25b2e, 0x3f2ea06, 0x18c11c54, 0x4f87284f, 0xbb9462ec, 0x432f0954, 0xf4d2cbcb, 0x7c1f0132, 0xf8230d00, 0xb11e09c3, 0x20bc4d82, 0xc5d03315, 0x3b18e0d, 0x1cc0fc6d, 0x144bd850, 0xbe85c2f8, 0x2b24e48c, 0xa44cc9e9, 0x4b493b2, 0xf2332f05, 0xb2fe8dcb, 0x28fcc023, 0x4c125030, 0x25c30694, 0x30ad34c2, 0x64c335d, 0x5503f30e, 0x4f19011c, 0x104f8738, 0x74c49463, 0x5b433149, 0x3318d2cc, 0x207c1f81, 0xc400230d, 0x2b12009, 0x1560bc4e, 0xdc5d833, 0x6d83b192, 0x491d00fc, 0x5048cc68, 0xcc9f12b2, 0x513b2a64, 0x3314564b, 0xe8dcc723, 0xcc823b31, 0x2493228f, 0x326d14c9, 0x4cca355, 0x25017080, 0x1f0b806c, 0x2a090350, 0xa4cb0283, 0x83332e0, 0x315a0fc4, 0x815c7805, 0xc8485b1f, 0x12522217])
set_option maxRecDepth 10000 in
def packedNum_203 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3324a4cc, 0x4fc94933, 0xbc95328e, 0x5b2fc55c, 0x1c57cc59, 0x4ccd23e3, 0xe35b336d, 0x709605cc, 0xa1006503, 0xcf04133, 0x85733e13, 0x22417c7e, 0x500ad937, 0xd0941340, 0x4d344530, 0xfe55cd19, 0x34c795f2, 0x2357334d, 0x334ad7cd, 0x805c2081, 0xc2e81b09, 0x210d607, 0x34c08c3b, 0xbcd3829, 0x41033350, 0x4715c0fc, 0xb812c658, 0x5c788531, 0x505b1fc1, 0x122617c8, 0x248c8e12, 0x4d512535, 0x12d3564a, 0x3584bca3, 0x4fc95133, 0xae147290, 0x532d652c, 0x55cbd1, 0x7cc615b3, 0x6a533205, 0x335c96cd, 0xd6cd7b5, 0xcd8c5736, 0x81736517, 0x3660e426, 0x17c7f857, 0xda135228, 0x5736a4e4, 0x2257cc09, 0x70db3543, 0x101336ed, 0x90d807c2, 0x60ccdc02, 0xc5783f10, 0x84717810, 0x1ba12c66, 0x4947504f, 0xdd129372, 0x332564c4, 0x7e4e4961, 0x2caa1432, 0xda462d85, 0xb336d0cd, 0x9154d7b4])
set_option maxRecDepth 10000 in
def packedNum_204 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc2701737, 0x85119c0d, 0x2c04dcde, 0x574df151, 0xe035d37e, 0x1708604c, 0xbc06c278, 0xa43681f0, 0x20333820, 0x31600fc4, 0xe11c5e84, 0xc6f04b19, 0x1251d613, 0x3864a4e1, 0x4fc96933, 0xaa943292, 0x4b2c251c, 0xe853cb69, 0xce22462, 0x834b338d, 0x738b174d, 0xc1246803, 0x49712138, 0x14938e51, 0x392d14e4, 0x7c22013, 0x428230dc, 0x391620bc, 0x5e48ce50, 0xe4e59352, 0x6a393984, 0x708a04ce, 0xe06c2801, 0xc3781f0b, 0x2710c08, 0x13a0ac49, 0xdc5902f, 0x6f83b1a2, 0x2339c144, 0x6e49c981, 0xbca012b2, 0x11372944, 0xd2dc4ecb, 0xe544ca14, 0xce815d39, 0xa3b3488d, 0x378904d8, 0x5a0e8a51, 0x230133a5, 0x1b0a205c, 0xe007c300, 0xbc438230, 0x98391660, 0xf26248ce, 0x84d4a592, 0x4ea9393a, 0x8133ac8e, 0xe207c23, 0x9c44023, 0x4f02b126, 0x371680bc, 0xc00ec690, 0x8ceb8491, 0x92b2644])
set_option maxRecDepth 10000 in
def packedNum_205 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x52de4eca, 0x2524ec14, 0xcc29553b, 0x23b34a8d, 0x3b4924d9, 0x518e2a59, 0xee0463b6, 0x463ba110, 0xbe190ef0, 0x5cf04533, 0x145b3c31, 0xa3c717cf, 0xad28f224, 0xcf34533c, 0x45b3cf15, 0x3d317cf4, 0x57cf5157, 0xf62413d6, 0x493da90c, 0xdc94cf22, 0x4cf7a5b3, 0x8c5b3e11, 0xe3e4198f, 0x8518f986, 0x8fa1563e, 0x463ea5b, 0x3ec110fb, 0x1b8fb866, 0xfc96e3f0, 0x4e3e4118, 0xf4518fb8, 0xb4fdc5d3, 0x98463f91, 0x63f0138f, 0xd154fe94, 0xffc653f, 0x9464000b, 0x40514d00, 0x16d01c57, 0x2c5f409, 0x5740d14d, 0x1116d03c, 0xdd04c5f4, 0x504d3e80, 0xf3f415d0, 0x6488fe85, 0xd0612e41, 0x15741a4d, 0x41e57d07, 0x9050823b, 0x9253422, 0x5742696d, 0x2ad7d0a3, 0x5d0b1244, 0xc45f42f1, 0x64324910, 0xa0dd0d14, 0x4fc83f3e, 0x12243611, 0x43a8cd0e, 0x9250f23b, 0x1034543e, 0x5e416519, 0x429910e1])
set_option maxRecDepth 10000 in
def packedNum_206 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4d113524, 0x24574471, 0xf44b16d1, 0x85191345, 0xd13c5741, 0x85c45116, 0x41a51914, 0x11915044, 0x1586c3d4, 0x6041c519, 0x5b1b5163, 0x50f58464, 0x794645c1, 0x545f1550, 0x20d11846, 0x10e96e46, 0x84c3c80f, 0x420558f2, 0xd10f16e, 0xf7056464, 0x40424558, 0x66d59112, 0xd11a5654, 0x785646a0, 0x6426558f, 0xf5b51b35, 0x8f003246, 0x443cc0f, 0x4721151c, 0x4f901132, 0x11a3240c, 0x49474911, 0xc20c91db, 0x74f383e3, 0xe06c3fe1, 0x247a1b51, 0xe4f90193, 0x90a14640, 0x23242e52, 0x44e8f912, 0x9b11825d, 0x1a35147c, 0x7847ed85, 0xc40c9206, 0x10f403e3, 0x10454821, 0xe4084c92, 0xa8c90413, 0x51423e44, 0x832486d2, 0x3d20f8f1, 0x15522054, 0xfd86548a, 0x3e40a4c8, 0x2a519049, 0xc90c14a4, 0x335944c8, 0x646eda52, 0xd092394, 0xd24b4e49, 0xc5b49515, 0x4984f925, 0xd6d26b57, 0x2424049c])
set_option maxRecDepth 10000 in
def packedNum_207 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x644928c1, 0x9a92927c, 0x692846d4, 0x8b5649c9, 0x84948c92, 0x68c92967, 0xcfb04649, 0x45b4a715, 0x4aa1192a, 0x15d2b24a, 0x2c45b4af, 0x1e3b6049, 0xb49052c8, 0x6d2b2494, 0xe3564b69, 0xc4bad692, 0x8118ed81, 0xee0443b, 0x84640005, 0x4bc9912c, 0x16d2fc57, 0x308344c1, 0x344ac0f1, 0xb6159310, 0x7931b564, 0xb83e4a60, 0xc4b81112, 0xe8c93206, 0x932e784b, 0x3e4a807, 0x4cc1112c, 0x8c92e854, 0x338464c0, 0x574d114d, 0xd516d34c, 0xf935c5f4, 0x6b4b4d80, 0xb4dcd4d3, 0x115d37b5, 0x938c5f4e, 0x8464e40f, 0x4e8d0d39, 0x9293ab4b, 0x3bc534ec, 0x5b4f115d, 0xf517d3cc, 0x7d3d9574, 0xea414f85, 0x34ec9253, 0xe96d3f25, 0x9403564f, 0x15c502d6, 0x45251115, 0x5b13d946, 0x4136045c, 0x465071b5, 0x565513e1, 0x95424554, 0xa06250b1, 0xa50c4d13, 0xa1893685, 0x93b13c4e, 0x9344dc16, 0x4fc55943])
set_option maxRecDepth 10000 in
def packedNum_208 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd5944234, 0x45565512, 0x344de169, 0xfe559459, 0xb5463564, 0x403251b5, 0x44ee4f93, 0x20c94714, 0x93804a4d, 0x13e4a64b, 0x5005113c, 0x9754796c, 0x4535150a, 0x325219e1, 0xa84b9350, 0x113c93e4, 0x9545225, 0xa4d60c94, 0x44f93884, 0x1491544f, 0xb6952695, 0x52851946, 0x14d4aa56, 0x4bc5752d, 0x5f53116d, 0x20494cc, 0x93381e4, 0xd92f5341, 0xd5384d54, 0xc53d4e93, 0xd4f95753, 0xa3154057, 0x5448e550, 0x94d51a43, 0x52a5b548, 0x5a54cd59, 0x5114d53b, 0x9954c5b5, 0x586e5541, 0xa5591995, 0xc11956c6, 0x15786455, 0x6655c11, 0x5621b958, 0x11959566, 0x5804e554, 0x6d566539, 0x561195a4, 0x395884e5, 0xb45556a5, 0x556e0d15, 0x615d5c03, 0xd5a85f56, 0x15f57255, 0x5361595d, 0x1714e044, 0x5e350576, 0x5457a111, 0x2a0b14e8, 0xb14f8465, 0xc94e57c1, 0xd57ed815, 0x31b56045, 0x15004658])
set_option maxRecDepth 10000 in
def packedNum_209 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x14e58415, 0x5871555d, 0x15162465, 0x51054542, 0x56548159, 0x8d59562b, 0x59528565, 0x456d58ed, 0xe3c00896, 0x21114b02, 0x96504559, 0x12e40448, 0x3c208934, 0x1114b82e, 0x5604554c, 0x6c564135, 0x981b5658, 0xb9019225, 0x225d4d24, 0x58cd456, 0xd9e166b6, 0x8f102259, 0x8445300b, 0x5a011567, 0x15553854, 0x212255a, 0x224d44b9, 0x320b8f18, 0x55688545, 0x29225a41, 0x54d64b90, 0xda56026, 0x16983c59, 0x9575a84c, 0x5ac57d6a, 0x4dd6a03a, 0x6c1475ae, 0x475b253d, 0xb6d3d6d3, 0x196e1465, 0xf2565ba9, 0x75be9796, 0x317d7045, 0x1713475c, 0xb505ba4c, 0x5c8d4971, 0x4c16a84a, 0x72a605bc, 0x605ccd29, 0xd117573b, 0x2974c6d5, 0xf9305ac1, 0x85d4d296, 0x915575b5, 0xd76c655d, 0x15f5cc55, 0x5dd15975, 0x4c56d130, 0x7113c5c0, 0x6d5da575, 0xdcd21779, 0xe1783605, 0xd9305e39, 0x55c24c56])
set_option maxRecDepth 10000 in
def packedNum_210 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5957915, 0x979b585d, 0x45755c11, 0x5eb17d7a, 0x5197b046, 0x7c4575ee, 0x575f317d, 0xf657d7d1, 0x317b01e5, 0xe15756e1, 0xc5fa57d7, 0xe1797f05, 0x9803505f, 0x46602d4, 0x6041b17d, 0xd817e146, 0x8245d606, 0x4660b1b5, 0xc1517d8, 0x557e9466, 0x446560f1, 0xe5e80798, 0x21b17c02, 0x58425d61, 0xb606149b, 0x6199e185, 0xb97a81e, 0x868545f2, 0x6561c955, 0xa6091822, 0x7d879575, 0x8b4a6205, 0x36245198, 0x915d89c5, 0xd8ac5b62, 0x95662d17, 0x6305d18b, 0x5918c94c, 0x8d96c634, 0x56638559, 0x1e1098eb, 0x818f2466, 0x45d63ed, 0x66431b59, 0x6d599115, 0x98804264, 0xc5564891, 0x64d19592, 0x55d8e953, 0x9195b63c, 0x5664857d, 0x5159593a, 0xb594a566, 0x30126555, 0x26264a50, 0x84a50381, 0x99315d62, 0x3515e88f, 0x6579e194, 0x4a504012, 0x9634862a, 0x29412049, 0x405958b1, 0xa57aa3e6])
set_option maxRecDepth 10000 in
def packedNum_211 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x693d654d, 0xc65cd499, 0xe1b19684, 0x18793e65, 0xb61660d8, 0x66415198, 0xd658813e, 0x9a034666, 0x3465c131, 0x6c0619a8, 0x11058206, 0xc15c66e5, 0xc6725d19, 0x6d419d25, 0x19e36e67, 0x35067a0c, 0x67e5719f, 0xd89a0350, 0x6010682, 0x126840a1, 0x86141068, 0x41a21406, 0x28183ed1, 0xc3b8571a, 0xed45a325, 0x8fb14668, 0x25e68891, 0x69315da4, 0x489a545f, 0xa314a674, 0x476968e5, 0xb8d19a62, 0x45a695c3, 0x701269cd, 0x5f80a90, 0x981a786, 0x5a8a6c6a, 0xc606a4d7, 0x6a8d45a9, 0xa907812, 0xaa8585fa, 0x54690501, 0xaed95ab3, 0x41ac4586, 0x614d6b21, 0xc6b4541a, 0x8575ad95, 0x1aea406b, 0x1255d14, 0x6bcd4108, 0x4c508812, 0xa0139676, 0x5368e52d, 0xa856da71, 0x1d572466, 0xfa575469, 0x66c097da, 0xcd29aeb4, 0x9b0b526b, 0xc576c4d7, 0x6c917db1, 0xa109012, 0xb31256ca, 0x446824e5])
set_option maxRecDepth 10000 in
def packedNum_212 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd0971b3a, 0x95b0b506, 0x516d6d31, 0x26d7181b, 0x80a10981, 0x1b69256d, 0xc6d6dc97, 0x678485b7, 0x901b8155, 0xb8c586c4, 0x60428049, 0x92505b90, 0xb5ab95d6, 0x1a416e65, 0x86d2945b, 0xa049ba67, 0x5ba85842, 0x15569450, 0x6a4595bb, 0x9a5b2241, 0xb0106de, 0x566ee919, 0xf315dbc2, 0x79bd45f6, 0xdb4a4d80, 0xf6f915db, 0xe0b1bec5, 0x1bf3516e, 0x86c6f00b, 0x5aa4d9bf, 0xd85c0360, 0xc145d702, 0x36706151, 0x8d656b1, 0x31c2c657, 0x692e6f61, 0xe70c0d13, 0xe8d53712, 0x1c456570, 0x92e7120d, 0x7148d537, 0xb9c5d6d, 0xbe03e6f2, 0x2e42e489, 0xa975381, 0x45c626d7, 0x6b61710d, 0xe71d9e1c, 0xa0f9bd02, 0x90c1226f, 0xa554e24b, 0x704995c7, 0xda5c8359, 0xc8944716, 0x74724551, 0x28911c99, 0x5ca1227, 0xb25672a9, 0x472e061c, 0x2d25cc14, 0x15c82273, 0x13873418, 0x736981cb, 0xd25ce36c])
set_option maxRecDepth 10000 in
def packedNum_213 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5d02273a, 0x5473cd51, 0x3254dcfc, 0x11ce95b7, 0xa547409, 0x744911d, 0x40790c81, 0x9d1a4a4e, 0x81e43404, 0x74890539, 0x925d2a43, 0xd3034746, 0x3c4e84b9, 0xea4b9d18, 0x19d38184, 0x496c7505, 0xe7545d1d, 0x89b1d5a4, 0x5d6b6075, 0x83075d1b, 0x760d29d7, 0x1b5d8b60, 0xd9946765, 0x607685b1, 0x6d1b5dab, 0x19db9427, 0xcc6d7709, 0xe7745b1d, 0x69b1dba3, 0x1de36177, 0x1877b18, 0x77e5b1df, 0xe1e0361, 0xd5922782, 0x6c784581, 0x88519e1b, 0x89e124e7, 0xd9327584, 0x978a8ddd, 0xed15e324, 0x1e402878, 0x3607929b, 0x796101e5, 0x531e6140, 0xe296d79a, 0x6079d181, 0xa0981e7a, 0xc5e8b6c7, 0xa93975a4, 0xb77850dd, 0x4919e014, 0x9e9a477a, 0x24f79e92, 0x794d09ea, 0x48de834e, 0xd912775c, 0x2f76c4ad, 0x9e905dc9, 0x19eaa497, 0xba4a7ac5, 0xf7b0d29e, 0x453dec92, 0xdeda417b, 0xa497b890])
set_option maxRecDepth 10000 in
def packedNum_214 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7b2159eb, 0x171eeb56, 0xefb517bc, 0x497c0111, 0xc40d1f0b, 0x31eb83c7, 0xe0207b01, 0x47c65190, 0xa5d1f215, 0x5f32547c, 0x1467cf15, 0x7d2551f4, 0x551f5455, 0xf63597d6, 0x547da551, 0xded65f72, 0xe9f31227, 0x82377dc4, 0xd7e2945f, 0xa049f935, 0x1f982843, 0xc547e895, 0x7ec101fa, 0x555fb940, 0xfc4587e0, 0x5843c049, 0xf5151fca, 0x49fdb547, 0x614343e0, 0x67de52df, 0x2929fe24, 0xd100127f, 0x12b7ce48, 0x7ea8c5f5, 0x945fd239, 0xfca597fa, 0x467fc119, 0x4e5599b1, 0x5dffc537, 0xc5b8011, 0xf80517e0, 0xe0d58b82, 0xdc903d66, 0x5780613, 0x7c617dd4, 0x55e02142, 0x315f80a, 0x3980e8c6, 0x12906042, 0x4e052438, 0x625b8169, 0xa81ad5a0, 0xf14e0735, 0xa0845b81, 0x16e82259, 0x8265d209, 0x19a0a362, 0xb46a82b, 0x6482e51a, 0x2e5120c1, 0xba0c9668, 0xd9748345, 0x6838d8a0, 0x251a0ed6])
set_option maxRecDepth 10000 in
def packedNum_215 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20c94e82, 0xa4e83c5d, 0x840d420f, 0x17610b60, 0x11c6d845, 0x4e82451a, 0x485d20d1, 0x9612c558, 0x81184d1, 0xf4bc0651, 0x20dd8c02, 0xdc983f67, 0x84f75411, 0x84e15df2, 0x4de1405f, 0x1513f852, 0x4f85651e, 0x5a8ce161, 0xe1723b8, 0x824b85e9, 0x386296e1, 0x6d1e1934, 0xe1a34b86, 0x35386ad3, 0x86ed5e1b, 0xd7e1c35b, 0x1d453872, 0x5b87715e, 0x7b17e1e4, 0x3a099468, 0xf1568365, 0xe84857a0, 0xed4a1f24, 0xe2036a87, 0x45788314, 0x88716e21, 0x18e2245f, 0x2346788b, 0x6f88f1ae, 0x9358e244, 0xae255678, 0x656f8975, 0x289a4f22, 0x25d22735, 0xe2783885, 0x13575615, 0x83e55e28, 0x1121f165, 0x291448a2, 0x6c8545d2, 0xa51a298, 0xd22a16c8, 0xb608565, 0x68ab1b61, 0xc5520314, 0x6161748a, 0x4658af15, 0x8b20d22c, 0x55204934, 0x1697480e, 0x548b48d2, 0x5c5d2041, 0xd5110218, 0xa1478424])
set_option maxRecDepth 10000 in
def packedNum_216 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x583853e0, 0xe5961015, 0x62724287, 0x9568b715, 0x85e5d205, 0xd5a2e234, 0x2f5658ba, 0x7481855a, 0xbe8d2181, 0xb6303568, 0xe0378c35, 0x93c00459, 0x6085ff81, 0x63114444, 0x1748c651, 0x8825d619, 0x64f0811, 0x12021800, 0x444be0a5, 0x2a516069, 0x760e94d8, 0x216c84c5, 0x48ca5b63, 0x45d61997, 0x22c25d88, 0xb508cc9b, 0x8bcd462d, 0x9e233b60, 0xf10118d1, 0x21802064, 0xc00a5128, 0x16349444, 0x71548d45, 0x482c5560, 0x65d61a17, 0x635b4888, 0x193c604, 0x44c08601, 0x55636154, 0x111658da, 0x7586a5d2, 0xdc952221, 0xde30b698, 0x80478de0, 0x68e2d1e3, 0xa51a3904, 0xdd795667, 0x3478e715, 0x76015e3a, 0xc23ac56, 0x398318e2, 0x488e80f2, 0xecd823ab, 0x1a3be788, 0xcc578f01, 0x68f517e3, 0x65920b94, 0xe3e4578f, 0x5f76615, 0x89a4d1f4, 0x1b22915c, 0x2b16c8fa, 0x6d8fcd82, 0xa85523fc])
set_option maxRecDepth 10000 in
def packedNum_217 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x96404558, 0x8479031, 0x9905155a, 0x84ba3c81, 0x64196c8f, 0x35090297, 0x908d8241, 0x6642e78, 0x431548f4, 0x4690e11a, 0x1115da11, 0x5e44c5b9, 0x503876e1, 0xb77015e4, 0x28f9ee85, 0x24582481, 0xa569180a, 0x44e04646, 0x8fa44029, 0x476788f8, 0x29450046, 0x320f6448, 0xbd8d02f6, 0x794c6360, 0xc9201b24, 0x4d824896, 0x24995492, 0x2409284d, 0x92a4d227, 0x518fb046, 0x4b457686, 0x5d92ed46, 0x321424c2, 0x424d05c9, 0xe2409365, 0x82f1424, 0x80c64eb5, 0xd8003957, 0x85b6fc12, 0x82e919ef, 0x95e05247, 0x4e34693c, 0x5793ad2a, 0x20e64fc, 0x764b8516, 0x4b5c9301, 0xc9411820, 0xc10650a5, 0x65116092, 0xe7893e90, 0x3b811a51, 0x559a2946, 0x5245777c, 0x4a94b17e, 0x4f15e533, 0x65445f9, 0x79448129, 0xc9521b24, 0x4d824996, 0x24895495, 0x93494c53, 0x9588d255, 0x4d256d65, 0x57d6d95c])
set_option maxRecDepth 10000 in
def packedNum_218 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3e948066, 0x609b2539, 0x8656b519, 0x9678962d, 0xe94a0665, 0x69525413, 0x65a35996, 0x81395eda, 0x96a52e28, 0x48a5b047, 0x4512e89e, 0x5696e92e, 0xc216de09, 0x225a8447, 0xc24496e1, 0xe97211a5, 0x4929cb94, 0xd8e02f97, 0x15597613, 0x97a9065e, 0x9265f243, 0x5e146974, 0x3497e572, 0x824d2600, 0xde5d13c9, 0x183f9840, 0xb9888ce6, 0xc11a62a3, 0x9a794698, 0x81373453, 0x8fa06e29, 0xae48023, 0x63923952, 0x2b99049e, 0x944be649, 0xa2658249, 0x20609980, 0x898e1b26, 0xc9b26692, 0x267b6099, 0x84c9a010, 0x9901b268, 0x98269140, 0x6a35d9a6, 0x609ab182, 0x921b2628, 0x826b2609, 0xc45d9aed, 0x9941b26, 0x4db26ca6, 0xd160139b, 0x82350407, 0x9b809e6d, 0xbe6e82b, 0x980339bc, 0x3b6a00dd, 0x360fdc00, 0xae109237, 0x91338fc4, 0x39544ee4, 0x8de6fa3, 0xe70a3b9c, 0xb4d9c48f, 0x57e0c671])
set_option maxRecDepth 10000 in
def packedNum_219 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe572835, 0x8f83d606, 0x4b66210d, 0x424c5c08, 0x1a3f1398, 0x2a479c89, 0xf9ac92a7, 0xed0a7324, 0xa69b4699, 0xb4e9aed2, 0x9cf1766c, 0x8da8827, 0x74027580, 0x2f6080ad, 0xa40dd900, 0xddc103b6, 0xc23b9a88, 0x19c69426, 0xa04e73a5, 0xd4181f45, 0x82758208, 0x60a0ad74, 0x48d9082f, 0x3f92b8aa, 0x499ac906, 0xd211a742, 0x59102f9, 0xf9549d49, 0x69d60d25, 0xa51a7604, 0x2768246a, 0xa549dc0a, 0x9e115277, 0x13278840, 0x799409e4, 0x589e8d96, 0xec9627ac, 0x967bc549, 0xcb549f11, 0xb66610e7, 0x4919c204, 0x67b24a9f, 0x8139f715, 0x50807d17, 0x9d61823, 0x8382b5d8, 0x3564a0bd, 0x3e0f5ab0, 0xae2b9237, 0x82319004, 0x19ee8e67, 0xc9667e25, 0xd180139e, 0x2350a07, 0x5da09d62, 0xbd8402b, 0xab83764c, 0x2370a0ed, 0x24ae2c1, 0xee7a2379, 0xda499f08, 0xf8b208e7, 0x10e4582, 0xe6584798])
set_option maxRecDepth 10000 in
def packedNum_220 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x84f9d612, 0x9fa90e76, 0x11e7f24b, 0x8004f9fe, 0x479184be, 0xdc53e661, 0x2e80a439, 0x4156a049, 0x27e6579e, 0x28ca2d13, 0x266a5681, 0x8289fa09, 0xa06d5280, 0xa27f024, 0x82354a04, 0x475340de, 0xc13e828, 0x1e4c937a, 0x894f9a05, 0xfa0ed1e7, 0xc11a8434, 0x9ac94655, 0x15e79655, 0xa1315dfb, 0x9e8545f, 0x68847934, 0x479e413e, 0x1893e85a, 0x1dad037a, 0xb84f7981, 0x78084ddf, 0xc53e8694, 0xe87b47a1, 0x946a20d3, 0x93691a0b, 0x97a69256, 0x88c579e6, 0x27a2517e, 0x9a11dad8, 0xde89a477, 0x38406b80, 0xca121068, 0xe5028584, 0x288941a1, 0x15da2653, 0xa285b67a, 0x9e28aa60, 0x84040a2d, 0x4ca14106, 0x20502860, 0x5689141a, 0xa165a2e5, 0xca309626, 0x4151bd84, 0x28c87454, 0x14c6bc93, 0x81055253, 0x828d174, 0x4ea4ca36, 0x54a38932, 0x3c9328ea, 0xd28fa54a, 0xea54a409, 0xda3e9528])
set_option maxRecDepth 10000 in
def packedNum_221 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcd827c15, 0x690e78a3, 0x3589b059, 0x49e05e8e, 0x51a91046, 0x4401d6ca, 0x47a46081, 0xe12db30, 0x2a2e1327, 0x224a9585, 0x3a4b1569, 0x207d1981, 0xd6282351, 0x83564e0b, 0x7420f5b3, 0x13e93043, 0x2e923a4e, 0x31a5050e, 0x3a8e681a, 0x4e94a43a, 0x501f4680, 0xf58c0cd4, 0x211d9403, 0x5c404b6d, 0x931a4a49, 0x8bc4ce2d, 0x52e41139, 0x9504695a, 0x37a5651a, 0xa005db50, 0x1a960464, 0x68476d85, 0x271412db, 0xa92a2f93, 0xe97146a5, 0x81746c04, 0x4c606d28, 0x8d4601f, 0x9482f58e, 0x4fa5e10d, 0xc048e980, 0xe4692f8, 0x914fa625, 0x9a088c69, 0xe04e8fa3, 0xd4681f46, 0x3f5900c, 0x6de11d95, 0x4cdc584b, 0x5794b8c2, 0x37a6611a, 0x74045b80, 0x4e9a2314, 0x91464760, 0x1944919b, 0xe09d1f01, 0xd8502b5d, 0x3b6e60d, 0x8cc489c6, 0x8de5813a, 0x9aa59a28, 0x3147e04e, 0x160e5668, 0xc5c684b6])
set_option maxRecDepth 10000 in
def packedNum_222 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21398ce4, 0x796252e4, 0xad1a94a4, 0xe8f34aa2, 0x1748004, 0x4ca06d29, 0x8d4801f, 0x7882759c, 0x2f6180ad, 0xe80dd958, 0x8dc703b6, 0xb9278d04, 0xf90a4ae3, 0x64de4712, 0xe5913b94, 0xa3ba2c8d, 0xa6c8c690, 0xf521813, 0x35931658, 0x1d6ea51a, 0xe409d498, 0xdd8702b5, 0x783b6ec0, 0x2a6e101c, 0x64ea3712, 0x68ba3796, 0x13a7090, 0x72012d23, 0xd1a5a14b, 0x8e34aa30, 0x4ba72d0e, 0x76d4a9d3, 0xe9e35aa, 0xf347a7ad, 0xfa7ed2e9, 0x2112a034, 0x29d854a8, 0x6ca7a1d, 0xa7c1d2a1, 0x112a1e78, 0x9e054a88, 0x54a7e1d2, 0x801d2a28, 0x82a3678a, 0x4460a8e9, 0xca93162a, 0x7162a525, 0x2a6354a9, 0x46ca9b15, 0xa9ed52a7, 0x152a8454, 0xa9354aa2, 0x4caa7152, 0x9c132aa0, 0x32aab54a, 0x786caa01, 0xeaaa512a, 0xed5aab04, 0x2ac35aaa, 0x6cab251, 0xaae512ad, 0x9e2ad96c, 0xae944ab9, 0x54ab0552])
set_option maxRecDepth 10000 in
def packedNum_223 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xbe1b2af0, 0x52b0678a, 0xa056ac21, 0xac4592a, 0x8982b1a4, 0x2b2c60ac, 0xb54acc15, 0xac64c2b3, 0x912b4024, 0xb5024ad2, 0x6cad6972, 0xda5b2b60, 0x52b7678a, 0x806cade1, 0x8ae29b2b, 0x6152b967, 0x6a883eae, 0x164a9ad1, 0xaead16ba, 0x952bb024, 0xbc454aee, 0x46af3152, 0x980d6bd2, 0x56a983da, 0x905da9a1, 0x1aea48aa, 0x28e6bc23, 0xab1136af, 0x956ae853, 0xaf8d0ebd, 0xd2ebeb47, 0xbfb4fafc, 0x57b00d4e, 0x4d6ec0b, 0x4ec1b5fb, 0x2c57b091, 0xfb0d16ec, 0x1156c3c5, 0x2c4a44b1, 0x6caf89d, 0xb169b2c5, 0xd42bea74, 0xc6678b10, 0x54afc9d2, 0xfe9d2c68, 0xe2c706ca, 0x8036b1f9, 0x6a8e11ac, 0xc0dab214, 0x2c8b55ac, 0x854ace51, 0xaec17ac8, 0x156b4046, 0xc985cb25, 0x34ad2512, 0x10902c90, 0x72b5046b, 0xd022b281, 0x6abe0baa, 0xeab603, 0xac5122ae, 0x855b1c4b, 0xada4daca, 0xd2b893a])
set_option maxRecDepth 10000 in
def packedNum_224 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa1832b2c, 0x32a8c0fa, 0xc04faae1, 0x2ab7146a, 0x6232ae45, 0x2b1e8fac, 0x20baaf02, 0xab7836ac, 0x922ae60e, 0xb2ed6ac6, 0x9e2cc16c, 0xcd144b33, 0x32b2e552, 0x9e1b2cca, 0x12cde78a, 0xe678a961, 0xbb3ad1ec, 0xed4ecf34, 0xed0357b3, 0x35fb42d6, 0xb4715ed1, 0x9b2d245f, 0xcea74b4a, 0x74b4d9e2, 0x3607acf2, 0xcace03eb, 0x394eb4c8, 0xab50d5ad, 0x4112d4b5, 0x2d4044b5, 0x16cb561b, 0xb5b9e2d6, 0x152d7044, 0xd7954b52, 0x34b604d2, 0x644d2d8a, 0xe2d996cb, 0xa954b699, 0x4b6c952d, 0x4d2db83, 0x2dce78b7, 0xb64b7498, 0xb78492dd, 0x536dec64, 0xdea41b76, 0x44b7451a, 0x7c552dd9, 0x2adc052b, 0xfc55b601, 0x6b6212ad, 0x1156de14, 0x2e095cb8, 0x954b7e4d, 0xb808d2de, 0x572d904a, 0xd6022b84, 0x32b660ea, 0x6812ad68, 0xfacd92eb, 0x7822b724, 0xab6a0ead, 0x6942db03, 0x2e234db8, 0x264b8b9e])
set_option maxRecDepth 10000 in
def packedNum_225 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb8d16ae2, 0x982d381c, 0xe4460b8e, 0x58b92d92, 0x96972e54, 0x4ae6464b, 0x401eaae0, 0x1b92536d, 0x4ae624, 0xad481eab, 0x50b9ad3, 0xb9cdb2e3, 0xd52e7c6c, 0xe8c54ba0, 0x4cba40d2, 0x9c152e78, 0x32e9834b, 0x806cba21, 0x7ba99e2e, 0xc11eea82, 0xeeb84fba, 0xa4fbb091, 0xba415aec, 0xd2e985e, 0xed06cbac, 0x34bb6db2, 0xb8d52eb8, 0xfaeec54b, 0x182cbb40, 0xdb8e11ae, 0x80b2ef45, 0x2ef854b8, 0x94cbbcd8, 0xb92112ee, 0x152f006c, 0xf086cb98, 0x12bc4192, 0x5407aac8, 0x7aad812b, 0x14db560, 0x2bc2906f, 0xa0baa182, 0xaae122b8, 0x812b5a4b, 0xb5c07aae, 0x966ef955, 0xf1847bc4, 0x3cbc813e, 0xca982f18, 0xf2f3360b, 0x3b58bc80, 0xdbd0942f, 0x4d76f4b4, 0x6f5b45bd, 0x14dbd8d5, 0xbda576f6, 0x516f7568, 0xf4955bde, 0x4dbd0942, 0xe2d76f83, 0x56f9345b, 0xa16cbe6d, 0xcbe6972f, 0xd9e2faa6])
set_option maxRecDepth 10000 in
def packedNum_226 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2fb954be, 0x264bf095, 0xbf35a2f8, 0x4c2f284a, 0xfd34abd0, 0x60bf7176, 0xcc12afd3, 0xc2fe45db, 0xda60be04, 0xbf8d82f, 0xb192f893, 0x6f384abf, 0x130bfd15, 0xbe64c2f9, 0xd62feb48, 0xfe94dbfc, 0x68bea4c2, 0xdc4c2ffb, 0xf2fb131b, 0xc130bf24, 0xcc00d42f, 0x39e2e806, 0x2e7054c0, 0xa6cc045b, 0xc099e301, 0x95302954, 0xeb04cc0c, 0x4cc0f182, 0x10d52eb8, 0x7704b4dc, 0x486cc151, 0x5c14d830, 0x51305b5, 0x305854c1, 0x81ec060b, 0xc080bb00, 0x930302c, 0x606cbc6, 0x24c1ad83, 0x1c152f20, 0x8307e78c, 0x6842c209, 0xdc20d1b0, 0x2d8308c5, 0x6b0012c2, 0xa3ec1e4a, 0xc180bb00, 0x4fb09036, 0xa034c26, 0x2ec1a533, 0x2a97b070, 0x32b1010c, 0xba40c2c5, 0xac3118b0, 0xc5930cc6, 0x2b1820c2, 0x94cc2e59, 0xc351630a, 0xd570db5c, 0xe25cc38, 0x78c3a9b3, 0x3e5530f6, 0x4b10134c, 0xb5dac80])
set_option maxRecDepth 10000 in
def packedNum_227 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc429831, 0xa04b1146, 0x70382aac, 0x812c4517, 0xc100aab3, 0x1630e140, 0x11c55c47, 0x40c48903, 0x4b157121, 0x4313245c, 0x3e78c4ad, 0xc509531, 0x204b14a5, 0x70d929ad, 0x25cc5515, 0xc4ad4315, 0x4b15a50, 0xd121ad6, 0x40ada043, 0xdc04b0e9, 0x70f141a, 0x6250c4e9, 0x8c5ad371, 0xe5531767, 0x318254c5, 0xe78c5a99, 0xc580b318, 0x4db19036, 0x1a45dc66, 0x2cbca513, 0x68d83168, 0x82d892cc, 0x702eae24, 0x2c620fb1, 0x84bab912, 0x31802cb6, 0x934b6c4b, 0xc6cd9b1a, 0x5931bb6e, 0x1c250c6a, 0x22c704e3, 0xb808aed8, 0x3aee822b, 0xb81ec72d, 0xc74d76d, 0x84fb1dc6, 0x31e95cc7, 0xb5dc7c94, 0xc8158b1f, 0x5b320d6a, 0x2136cc78, 0x64c7a593, 0x740631f1, 0x771f974c, 0x1830c86d, 0xec885b32, 0xa4d32212, 0x721122c8, 0x950c8c8d, 0xc9055323, 0x4324c58, 0x25144ae8, 0x66c96d17, 0x9b1bb264])
set_option maxRecDepth 10000 in
def packedNum_228 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9324136c, 0xa820c945, 0x2c965d2b, 0x4abb81, 0xb27264af, 0x12af204, 0xc9e9b2bd, 0x16b28678, 0x2906cca3, 0x64ca6983, 0xaa0932a3, 0x732b124c, 0xc464cae9, 0x1ca85372, 0x2d3b2c24, 0x328950cb, 0x364ca698, 0xcb694b2d, 0xd5b2e26a, 0x2f35acba, 0x6ecbed8b, 0xa64d3303, 0x932d974c, 0xd15ccc31, 0xcba5d32, 0xc5d330b5, 0xf31457cb, 0x46ccc716, 0xccad5332, 0x19333454, 0x34366ccf, 0x6ecd315b, 0xd7593354, 0xd33395cc, 0x5b50cd25, 0xcd84fb3, 0xcd3736a5, 0xb37b5dcd, 0x934ce118, 0xcd85d338, 0x51b3945d, 0x36964ca6, 0x4ccdc5d3, 0xde5d3321, 0x1739360c, 0xa355ce6d, 0xcceb5bb3, 0xa5b33314, 0x339974cc, 0x144ced9e, 0xcce5332d, 0x433a174, 0x3b96caf6, 0x58cf0db7, 0xf4d573ca, 0x9b3d834c, 0xe85ccf8d, 0xdcda9433, 0xf5ab3f35, 0x740345cf, 0x466d02d5, 0xd075bb41, 0x49342024, 0x43266d0a])
set_option maxRecDepth 10000 in
def packedNum_229 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x24d0e9bb, 0x1291b441, 0x5745266d, 0x656ed171, 0x6d1a91b4, 0xe9bb4726, 0xb4845dd1, 0x246d2358, 0xaf804749, 0xdbb49b66, 0xbe811d28, 0x4db3a066, 0x16907409, 0xab4ab66d, 0xbc6ad2cd, 0x2d315834, 0x55a34cd6, 0x74dd6ad3, 0x19afc04, 0xd388e2cf, 0xdbb4eb66, 0x4fc66d3c, 0x44afe047, 0x20967501, 0xbb50c66d, 0x1d66d451, 0x9b000475, 0x80d2cf81, 0x352a38d4, 0xb5cd4cd5, 0xd50dbb53, 0x58754c66, 0x55d69d55, 0x19b02047, 0x5858ad00, 0xbb5696cd, 0xab46d5c5, 0x2d3ed2b4, 0xed7b54b5, 0xb5436dd5, 0x11d5edb, 0xb42066c1, 0x15b34366, 0x5846ed2d, 0x69d63587, 0x6047595, 0x56d1019b, 0x7b56cd0d, 0xad5ed9b5, 0x80475836, 0x359844b0, 0xa59d6892, 0xd6ad1348, 0xd235b345, 0x55361d6e, 0x66d62da7, 0xa0475c5, 0x82d1819b, 0x1b4dd729, 0x2d74db75, 0xc0475c45, 0x75db45b0, 0xb61d2ed5, 0xd64da755])
set_option maxRecDepth 10000 in
def packedNum_230 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x475e56e, 0xd2019b0e, 0x41d06536, 0x7ad57462, 0xd35e46ad, 0x6156d7c4, 0x4d7ed9b3, 0x651b3693, 0x760366cb, 0x56ed8315, 0xcb851b61, 0x51361944, 0x3494ccba, 0x6cce8573, 0x82d43621, 0xe362e70d, 0x3944d8d9, 0x4cbc5536, 0xc5936415, 0x32f954cd, 0x46cd9319, 0xd965f365, 0x51366144, 0x3514ccc0, 0x54ce0593, 0x9d16366c, 0x736797cd, 0x1350cea5, 0x4ce255b6, 0x61935f16, 0x329036cf, 0x174cfa19, 0xda0d573f, 0x51340174, 0x68154ca8, 0x44d025d3, 0x81932a8, 0x8742964d, 0x945b100, 0xdcd65373, 0x25976895, 0x32b146d8, 0x455d1059, 0xd125d369, 0x5b32c154, 0x45974da6, 0x74da48d3, 0xa8593469, 0x4748174d, 0x1974b120, 0x9b160476, 0x6906d281, 0x74d568da, 0x174dab5a, 0xda2d4362, 0x6763678, 0xa1811c9e, 0x21ca0066, 0x4c0a6c60, 0x774d15cb, 0x3974d8c5, 0x9d385936, 0x5d36a25, 0x750164d9])
set_option maxRecDepth 10000 in
def packedNum_231 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x85ddacd7, 0xdb15a36b, 0x9e36c86c, 0x6dd68db5, 0x31db00c3, 0xb60f36d0, 0x1f6e678d, 0x4357dbad, 0x7d50d7f3, 0xf17f6f45, 0x33296cdb, 0x678dba5d, 0xdc255370, 0x4bb6e019, 0x71678dc0, 0x29b1e047, 0xc08fb710, 0xe371936d, 0x2a40dc99, 0x8dca1037, 0x81077367, 0x373241dc, 0x678dcf9e, 0xdce06774, 0x937413e, 0x75024dd2, 0x30dd6553, 0xdad63760, 0x4377150d, 0x805cdde9, 0xde29437, 0xe0937925, 0x378828dd, 0x85cde44a, 0xde894379, 0x5437ab4d, 0x7ba4ddec, 0x50dd8173, 0xf2d377c2, 0x337a040d, 0xc140dec1, 0xdf4d777, 0xe1337a84, 0x37c940de, 0xc60df498, 0xdf80cb7d, 0x1777e83e, 0x7f45ddf7, 0x35dfcd83, 0x860b37fa, 0x1b80044b, 0x104ce021, 0xde061938, 0x612b8245, 0xaf4130c6, 0x45de0ad2, 0xe0f17783, 0x91b09842, 0x84c5de10, 0x28e14093, 0xe44a3858, 0x386264d, 0x7042e1a1, 0xee1e1338])
set_option maxRecDepth 10000 in
def packedNum_232 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5038804, 0xb88942df, 0xb5de2453, 0xe2891b89, 0x8d78ac5d, 0x82023e28, 0x2be0c09f, 0x120bf838, 0xef10837e, 0x9a37c680, 0xe2a8ef8, 0xc0c78b05, 0x6fd835bb, 0x83dc140e, 0xdf4d1b08, 0xd137f34a, 0x8b824e2e, 0x55e30d57, 0x34d578ca, 0x338c040e, 0xd140e321, 0x5e371638, 0x89938dc5, 0x38ea44e3, 0x5de3a09, 0xe305378f, 0x9438f95d, 0x90d68e40, 0x45e44117, 0xea557919, 0xe392360d, 0x3054e4b9, 0xde321379, 0x15a39385, 0x794845e5, 0x5cdee15, 0xdf094395, 0xd5795b4d, 0x9614de58, 0x50e5a577, 0x5f5a3972, 0x5798145e, 0xd25ce565, 0xe629b38, 0x79e39936, 0x39a154e6, 0xa64e6a95, 0xe6d5a37c, 0x1338f840, 0x98940e4e, 0x40e6f1a3, 0x48107900, 0x797140e, 0xc24de645, 0x1e421039, 0x1339284, 0x797940e5, 0x14ce6650, 0xe461039b, 0x5039484c, 0x9cc50e6a, 0x32b80077, 0x74113691, 0x939d848e])
set_option maxRecDepth 10000 in
def packedNum_233 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xea64e789, 0x8e7d5a39, 0xc1739f56, 0x39f85ce7, 0x130e7e0d, 0xe82d6ba0, 0x8d7a0154, 0xa1b56e84, 0x44e84593, 0x88093a23, 0x77a284ce, 0x3d60e8c9, 0x4e915a3a, 0x40d3a484, 0x3a5b54e9, 0x86ce98d7, 0xe9c113a6, 0xd23a7b44, 0xa4568ea0, 0x64e90973, 0xa3583a49, 0x53a9568e, 0x9568ea6d, 0xcea4973a, 0x80d3aa05, 0x3aab54ea, 0x944eaa49, 0xeacd37aa, 0x973ab250, 0xac344eae, 0x4ceae973, 0xb00d3ab8, 0x43ab02ce, 0xc83ceb25, 0xeb4d37a, 0x4943ad25, 0x3ad130eb, 0x834eb00f, 0xeb6093ac, 0x43a0010, 0xae34de82, 0x3ceb8943, 0xb80b3ad8, 0x43a1010e, 0xeb54e860, 0x4eba493a, 0xc903af35, 0x3afd60eb, 0x164ec0d5, 0xec35a3af, 0xd13b1560, 0xb0d68ec6, 0x5cec9583, 0x8c043b09, 0x17b2d60e, 0x3c5eeccd, 0xecc493b, 0xe493b456, 0x3b4c54ec, 0xd60ed51a, 0xed4da3b5, 0x47b6560, 0xa8819e8e, 0x4aeda11b])
set_option maxRecDepth 10000 in
def packedNum_234 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xde52bb70, 0x2bb295de, 0x4251ee09, 0xaee2d1bb, 0x9177b5b4, 0x3b5b68ed, 0x11ed95a, 0xea4067a4, 0x67a5811, 0xb9356ea6, 0x44e98047, 0xe6db3b93, 0x63ba354e, 0x9b54eea1, 0x4eed153b, 0x5193b0b5, 0x7a7811ed, 0xb51ed292, 0xeecd67b8, 0xda3bbc56, 0xba460eec, 0x44ea0047, 0xf11b3bbb, 0x53b0c68e, 0xf144ef11, 0x4ef3583a, 0x4533af94, 0x3b216cec, 0x144ef2d8, 0xec6553b0, 0x593ae944, 0xba560ecc, 0x5cec35a3, 0xf4d37b09, 0x37bd250e, 0xd950ef69, 0xef8d37b, 0x4103be25, 0x3bd84cef, 0xb4def850, 0xefcd73be, 0xb3bfb4d, 0xbf044eac, 0x64f00153, 0xb44c3bf8, 0x37c095ae, 0x194cf04d, 0xf08937c, 0xc133c284, 0x3c284cf0, 0x4cf0610, 0xf04103c3, 0x503c204c, 0xc384cef8, 0x50ef8943, 0x10537c42, 0x43c4c50f, 0x5450f129, 0x4f14493c, 0x3c494])
set_option maxRecDepth 10000 in
def packedNum_235 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_197, packedNum_198, packedNum_199, packedNum_200, packedNum_201, packedNum_202, packedNum_203, packedNum_204, packedNum_205, packedNum_206, packedNum_207, packedNum_208, packedNum_209, packedNum_210, packedNum_211, packedNum_212, packedNum_213, packedNum_214, packedNum_215, packedNum_216, packedNum_217, packedNum_218, packedNum_219, packedNum_220, packedNum_221, packedNum_222, packedNum_223, packedNum_224, packedNum_225, packedNum_226, packedNum_227, packedNum_228, packedNum_229, packedNum_230, packedNum_231, packedNum_232, packedNum_233, packedNum_234])

def rawVars : List Nat :=
  [packedNum_0, packedNum_1, packedNum_2, packedNum_3, packedNum_4, packedNum_5]

def rootStock : List Nat :=
  [packedNum_6, packedNum_7, packedNum_8, packedNum_9, packedNum_10, 0xffffffff]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)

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


theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {k : Nat} (hk : k < 64) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

def flatSum (b0 b1 b2 b3 b4 b5 : Bool) : Nat := ((if b0 then 1 else 0) + ((if b1 then 2 else 0) + ((if b2 then 4 else 0) + ((if b3 then 8 else 0) + ((if b4 then 16 else 0) + ((if b5 then 32 else 0) + 0))))))

theorem sum_eq_flat (x : Fin 6 → Bool) :
    (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = flatSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]
  rfl

theorem flatSum_lt (b0 b1 b2 b3 b4 b5 : Bool) : flatSum b0 b1 b2 b3 b4 b5 < 64 := by
  have h : ∀ (b : Bool) (k : Nat), (if b then k else 0) ≤ k := by intro b k; cases b <;> simp
  unfold flatSum
  have := h b0 1; have := h b1 2; have := h b2 4; have := h b3 8; have := h b4 16; have := h b5 32
  omega

theorem list_ofFn_eq (x : Fin 6 → Bool) : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5] := by
  simp only [List.ofFn_succ, List.ofFn_zero]
  rfl

set_option maxHeartbeats 0 in
theorem rawVars_flat (b0 b1 b2 b3 b4 b5 : Bool) :
    [b0, b1, b2, b3, b4, b5] = rawVars.map (evalBit (flatSum b0 b1 b2 b3 b4 b5)) := by
  revert b0 b1 b2 b3 b4 b5
  decide +kernel

theorem rawVars_ofFn (x : Fin 6 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) := by
  rw [sum_eq_flat, list_ofFn_eq]
  exact rawVars_flat (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

set_option maxHeartbeats 0 in
theorem flatSum_bits (m : Nat) (hm : m < 64) : flatSum (m.testBit 0) (m.testBit 1) (m.testBit 2) (m.testBit 3) (m.testBit 4) (m.testBit 5) = m := by
  revert m
  decide +kernel

theorem sum_bits_n (m : Nat) (hm : m < 64) :
    (∑ i : Fin 6, if m.testBit i.val then 2 ^ (i : Nat) else 0) = m := by
  rw [sum_eq_flat]
  exact flatSum_bits m hm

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


theorem size_from_lowerBin_nonmono (target k : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) k)
    (C : Circuit) (hfan : FanInTwo C) (hnm : ¬ Monotone2 C)
    (hC : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) :
    k + 1 ≤ C.size := by
  have hnot : ∃ g ∈ C.gates, g.op = GateOp.not := by
    by_contra! h
    apply hnm
    intro g hg
    have hop := (hfan g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with ha | ho | hnt
    · exact ⟨Or.inl ha, (hfan g hg).2⟩
    · exact ⟨Or.inr ho, (hfan g hg).2⟩
    · exact (h g hg hnt).elim
  obtain ⟨g, hgm, hgop⟩ := hnot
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
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hk : j < 64
    · have hfm := fullMask_bit hk
      simp only [Nat.testBit_and, hfm, Bool.and_true]
      let x : Fin 6 → Bool := fun i => j.testBit i.val
      have hxidx : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = j := sum_bits_n j hk
      have h1 := hC x
      rw [hxidx, rawVars_ofFn x, hxidx] at h1
      change (C.gates.foldl stepBool (rawVars.map (evalBit j))).getD C.output false = target.testBit j at h1
      rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
      exact h1
    · have hfm0 : fullMask.testBit j = false := by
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

def targetTable : Nat := packedNum_11

def m_330 : Nat := packedNum_12
def s_330 : List Nat := [packedNum_13, packedNum_14, packedNum_15, 0x22222222]
def g_330 : Nat := packedNum_16
def bds_330 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_330 : KnownBin bds_330 := by intro b hb; simp [bds_330] at hb
theorem sub_330 : ∀ b ∈ bds_330, m_330 &&& b.1 = b.1 := by intro b hb; simp [bds_330] at hb
theorem gl_330 : ∀ b ∈ bds_330, canon b.1 g_330 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_330] at hb
set_option maxRecDepth 10000 in
def f_330 : Nat → Nat × Nat := unpackForestF packedNum_17 5 10
set_option maxRecDepth 10000 in
def l_330 : Nat → Nat → Option Nat := unpackLinksF packedNum_18 packedNum_19 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_330 : dagCheckRootsF m_330 g_330 bds_330 (dagRefF 64 (dagTraceF m_330 s_330 5 f_330) l_330 0) s_330 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_330_0 : treeBlockF 0 32 (dagCheckNodeF m_330 g_330 bds_330 64 (dagTraceF m_330 s_330 5 f_330) l_330) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_330_1 : treeBlockF 32 64 (dagCheckNodeF m_330 g_330 bds_330 64 (dagTraceF m_330 s_330 5 f_330) l_330) = true := by decide +kernel
theorem nj_330_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_330 g_330 bds_330 64 (dagTraceF m_330 s_330 5 f_330) l_330) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_330_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_330_1 h1 h2)
theorem nc_330 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_330 g_330 bds_330 64 (dagTraceF m_330 s_330 5 f_330) l_330) k = true := nj_330_1
theorem lb_330 : LowerBin m_330 s_330 g_330 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_330 sub_330 gl_330 rc_330 nc_330
def m_220 : Nat := packedNum_20
def s_220 : List Nat := [packedNum_21, packedNum_22, 0x8888]
def g_220 : Nat := packedNum_23
def bds_220 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_220 : KnownBin bds_220 := by intro b hb; simp [bds_220] at hb
theorem sub_220 : ∀ b ∈ bds_220, m_220 &&& b.1 = b.1 := by intro b hb; simp [bds_220] at hb
theorem gl_220 : ∀ b ∈ bds_220, canon b.1 g_220 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_220] at hb
set_option maxRecDepth 10000 in
def f_220 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_220 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_220 : dagCheckRootsF m_220 g_220 bds_220 (dagRefF 1 (dagTraceF m_220 s_220 3 f_220) l_220 0) s_220 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_220_0 : treeBlockF 0 1 (dagCheckNodeF m_220 g_220 bds_220 1 (dagTraceF m_220 s_220 3 f_220) l_220) = true := by decide +kernel
theorem nc_220 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_220 g_220 bds_220 1 (dagTraceF m_220 s_220 3 f_220) l_220) k = true := (fun _ h1 h2 => treeBlockF_at nb_220_0 h1 h2)
theorem lb_220 : LowerBin m_220 s_220 g_220 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_220 sub_220 gl_220 rc_220 nc_220
def m_328 : Nat := packedNum_24
def s_328 : List Nat := [packedNum_25, packedNum_26, packedNum_20, 0x88888888]
def g_328 : Nat := packedNum_23
def bds_328 : List (Nat × List Nat × Nat × Nat) := [(m_220, s_220, 4, g_220)]
theorem kn_328 : KnownBin bds_328 := by
  intro b hb; simp only [bds_328, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_220
theorem sub_328 : ∀ b ∈ bds_328, m_328 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_328, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_328 : ∀ b ∈ bds_328, canon b.1 g_328 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_328, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_328 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_328 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_328 : dagCheckRootsF m_328 g_328 bds_328 (dagRefF 0 (dagTraceF m_328 s_328 4 f_328) l_328 0) s_328 4 = true := by decide +kernel
theorem nc_328 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_328 g_328 bds_328 0 (dagTraceF m_328 s_328 4 f_328) l_328) k = true := by omega
theorem lb_328 : LowerBin m_328 s_328 g_328 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_328 sub_328 gl_328 rc_328 nc_328
def m_277 : Nat := packedNum_27
def s_277 : List Nat := [packedNum_28, packedNum_29, packedNum_30]
def g_277 : Nat := packedNum_31
def bds_277 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_277 : KnownBin bds_277 := by intro b hb; simp [bds_277] at hb
theorem sub_277 : ∀ b ∈ bds_277, m_277 &&& b.1 = b.1 := by intro b hb; simp [bds_277] at hb
theorem gl_277 : ∀ b ∈ bds_277, canon b.1 g_277 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_277] at hb
set_option maxRecDepth 10000 in
def f_277 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_277 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_277 : dagCheckRootsF m_277 g_277 bds_277 (dagRefF 1 (dagTraceF m_277 s_277 3 f_277) l_277 0) s_277 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_277_0 : treeBlockF 0 1 (dagCheckNodeF m_277 g_277 bds_277 1 (dagTraceF m_277 s_277 3 f_277) l_277) = true := by decide +kernel
theorem nc_277 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_277 g_277 bds_277 1 (dagTraceF m_277 s_277 3 f_277) l_277) k = true := (fun _ h1 h2 => treeBlockF_at nb_277_0 h1 h2)
theorem lb_277 : LowerBin m_277 s_277 g_277 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_277 sub_277 gl_277 rc_277 nc_277
def m_366 : Nat := packedNum_32
def s_366 : List Nat := [packedNum_33, packedNum_34, packedNum_27, packedNum_35]
def g_366 : Nat := packedNum_31
def bds_366 : List (Nat × List Nat × Nat × Nat) := [(m_277, s_277, 4, g_277)]
theorem kn_366 : KnownBin bds_366 := by
  intro b hb; simp only [bds_366, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_277
theorem sub_366 : ∀ b ∈ bds_366, m_366 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_366, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_366 : ∀ b ∈ bds_366, canon b.1 g_366 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_366, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_366 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_366 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_366 : dagCheckRootsF m_366 g_366 bds_366 (dagRefF 0 (dagTraceF m_366 s_366 4 f_366) l_366 0) s_366 4 = true := by decide +kernel
theorem nc_366 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_366 g_366 bds_366 0 (dagTraceF m_366 s_366 4 f_366) l_366) k = true := by omega
theorem lb_366 : LowerBin m_366 s_366 g_366 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_366 sub_366 gl_366 rc_366 nc_366
def m_352 : Nat := packedNum_36
def s_352 : List Nat := [packedNum_15, packedNum_37, packedNum_38, 0xaaaa]
def g_352 : Nat := packedNum_39
def bds_352 : List (Nat × List Nat × Nat × Nat) := [(m_220, s_220, 4, g_220)]
theorem kn_352 : KnownBin bds_352 := by
  intro b hb; simp only [bds_352, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_220
theorem sub_352 : ∀ b ∈ bds_352, m_352 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_352, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_352 : ∀ b ∈ bds_352, canon b.1 g_352 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_352, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_352 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_352 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_352 : dagCheckRootsF m_352 g_352 bds_352 (dagRefF 0 (dagTraceF m_352 s_352 4 f_352) l_352 0) s_352 4 = true := by decide +kernel
theorem nc_352 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_352 g_352 bds_352 0 (dagTraceF m_352 s_352 4 f_352) l_352) k = true := by omega
theorem lb_352 : LowerBin m_352 s_352 g_352 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_352 sub_352 gl_352 rc_352 nc_352
def m_340 : Nat := packedNum_40
def s_340 : List Nat := [packedNum_14, packedNum_41, packedNum_38, 0xaa00aa]
def g_340 : Nat := packedNum_42
def bds_340 : List (Nat × List Nat × Nat × Nat) := [(m_277, s_277, 4, g_277)]
theorem kn_340 : KnownBin bds_340 := by
  intro b hb; simp only [bds_340, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_277
theorem sub_340 : ∀ b ∈ bds_340, m_340 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_340, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_340 : ∀ b ∈ bds_340, canon b.1 g_340 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_340, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_340 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_340 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_340 : dagCheckRootsF m_340 g_340 bds_340 (dagRefF 0 (dagTraceF m_340 s_340 4 f_340) l_340 0) s_340 4 = true := by decide +kernel
theorem nc_340 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_340 g_340 bds_340 0 (dagTraceF m_340 s_340 4 f_340) l_340) k = true := by omega
theorem lb_340 : LowerBin m_340 s_340 g_340 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_340 sub_340 gl_340 rc_340 nc_340
def m_209 : Nat := packedNum_43
def s_209 : List Nat := [packedNum_44, packedNum_45, 0xa000a0]
def g_209 : Nat := packedNum_46
def bds_209 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_209 : KnownBin bds_209 := by intro b hb; simp [bds_209] at hb
theorem sub_209 : ∀ b ∈ bds_209, m_209 &&& b.1 = b.1 := by intro b hb; simp [bds_209] at hb
theorem gl_209 : ∀ b ∈ bds_209, canon b.1 g_209 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_209] at hb
set_option maxRecDepth 10000 in
def f_209 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_209 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_209 : dagCheckRootsF m_209 g_209 bds_209 (dagRefF 1 (dagTraceF m_209 s_209 3 f_209) l_209 0) s_209 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_209_0 : treeBlockF 0 1 (dagCheckNodeF m_209 g_209 bds_209 1 (dagTraceF m_209 s_209 3 f_209) l_209) = true := by decide +kernel
theorem nc_209 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_209 g_209 bds_209 1 (dagTraceF m_209 s_209 3 f_209) l_209) k = true := (fun _ h1 h2 => treeBlockF_at nb_209_0 h1 h2)
theorem lb_209 : LowerBin m_209 s_209 g_209 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_209 sub_209 gl_209 rc_209 nc_209
def m_331 : Nat := packedNum_47
def s_331 : List Nat := [packedNum_48, packedNum_43, packedNum_49, 0xa0a0a0a0]
def g_331 : Nat := packedNum_46
def bds_331 : List (Nat × List Nat × Nat × Nat) := [(m_209, s_209, 4, g_209)]
theorem kn_331 : KnownBin bds_331 := by
  intro b hb; simp only [bds_331, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_209
theorem sub_331 : ∀ b ∈ bds_331, m_331 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_331, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_331 : ∀ b ∈ bds_331, canon b.1 g_331 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_331, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_331 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_331 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_331 : dagCheckRootsF m_331 g_331 bds_331 (dagRefF 0 (dagTraceF m_331 s_331 4 f_331) l_331 0) s_331 4 = true := by decide +kernel
theorem nc_331 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_331 g_331 bds_331 0 (dagTraceF m_331 s_331 4 f_331) l_331) k = true := by omega
theorem lb_331 : LowerBin m_331 s_331 g_331 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_331 sub_331 gl_331 rc_331 nc_331
def m_368 : Nat := 0xaaaaaaaa
def s_368 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_368 : Nat := 0x220aaa
def bds_368 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_368 : KnownBin bds_368 := by intro b hb; simp [bds_368] at hb
theorem sub_368 : ∀ b ∈ bds_368, m_368 &&& b.1 = b.1 := by intro b hb; simp [bds_368] at hb
theorem gl_368 : ∀ b ∈ bds_368, canon b.1 g_368 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_368] at hb
set_option maxRecDepth 10000 in
def f_368 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_368 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_368 : dagCheckRootsF m_368 g_368 bds_368 (dagRefF 1 (dagTraceF m_368 s_368 3 f_368) l_368 0) s_368 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_368_0 : treeBlockF 0 1 (dagCheckNodeF m_368 g_368 bds_368 1 (dagTraceF m_368 s_368 3 f_368) l_368) = true := by decide +kernel
theorem nc_368 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_368 g_368 bds_368 1 (dagTraceF m_368 s_368 3 f_368) l_368) k = true := (fun _ h1 h2 => treeBlockF_at nb_368_0 h1 h2)
theorem lb_368 : LowerBin m_368 s_368 g_368 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_368 sub_368 gl_368 rc_368 nc_368
def m_333 : Nat := packedNum_50
def s_333 : List Nat := [packedNum_13, packedNum_41, packedNum_37, 0xa0a0a0a]
def g_333 : Nat := packedNum_51
def bds_333 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_333 : KnownBin bds_333 := by intro b hb; simp [bds_333] at hb
theorem sub_333 : ∀ b ∈ bds_333, m_333 &&& b.1 = b.1 := by intro b hb; simp [bds_333] at hb
theorem gl_333 : ∀ b ∈ bds_333, canon b.1 g_333 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_333] at hb
set_option maxRecDepth 10000 in
def f_333 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_333 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_333 : dagCheckRootsF m_333 g_333 bds_333 (dagRefF 1 (dagTraceF m_333 s_333 3 f_333) l_333 0) s_333 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_333_0 : treeBlockF 0 1 (dagCheckNodeF m_333 g_333 bds_333 1 (dagTraceF m_333 s_333 3 f_333) l_333) = true := by decide +kernel
theorem nc_333 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_333 g_333 bds_333 1 (dagTraceF m_333 s_333 3 f_333) l_333) k = true := (fun _ h1 h2 => treeBlockF_at nb_333_0 h1 h2)
theorem lb_333 : LowerBin m_333 s_333 g_333 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_333 sub_333 gl_333 rc_333 nc_333
def m_386 : Nat := packedNum_0
def s_386 : List Nat := [packedNum_12, packedNum_50, packedNum_40, packedNum_36, 0xaaaaaaaa]
def g_386 : Nat := packedNum_52
def bds_386 : List (Nat × List Nat × Nat × Nat) := [(m_330, s_330, 6, g_330), (m_328, s_328, 5, g_328), (m_366, s_366, 5, g_366), (m_352, s_352, 5, g_352), (m_340, s_340, 5, g_340), (m_331, s_331, 5, g_331), (m_368, s_368, 4, g_368), (m_333, s_333, 4, g_333), (m_277, s_277, 4, g_277), (m_220, s_220, 4, g_220), (m_209, s_209, 4, g_209)]
theorem kn_386 : KnownBin bds_386 := by
  intro b hb; simp only [bds_386, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_330
  · exact lb_328
  · exact lb_366
  · exact lb_352
  · exact lb_340
  · exact lb_331
  · exact lb_368
  · exact lb_333
  · exact lb_277
  · exact lb_220
  · exact lb_209
theorem sub_386 : ∀ b ∈ bds_386, m_386 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_386, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_386 : ∀ b ∈ bds_386, canon b.1 g_386 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_386, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_386 : Nat → Nat × Nat := unpackForestF packedNum_57 9 11
set_option maxRecDepth 10000 in
def l_386 : Nat → Nat → Option Nat := unpackLinksF packedNum_62 packedNum_69 16 6 11 9 7
set_option maxHeartbeats 0 in
theorem rc_386 : dagCheckRootsF m_386 g_386 bds_386 (dagRefF 387 (dagTraceF m_386 s_386 8 f_386) l_386 0) s_386 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_386_0 : treeBlockF 0 32 (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_386_1 : treeBlockF 32 64 (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_386_2 : treeBlockF 64 96 (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_386_3 : treeBlockF 96 128 (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_386_4 : treeBlockF 128 160 (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_386_5 : treeBlockF 160 192 (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_386_6 : treeBlockF 192 224 (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_386_7 : treeBlockF 224 256 (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_386_8 : treeBlockF 256 288 (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_386_9 : treeBlockF 288 320 (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_386_10 : treeBlockF 320 352 (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_386_11 : treeBlockF 352 384 (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_386_12 : treeBlockF 384 387 (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) = true := by decide +kernel
theorem nj_386_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_386_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_386_1 h1 h2)
theorem nj_386_2 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) k = true := block_join nj_386_1 (fun _ h1 h2 => treeBlockF_at nb_386_2 h1 h2)
theorem nj_386_3 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) k = true := block_join nj_386_2 (fun _ h1 h2 => treeBlockF_at nb_386_3 h1 h2)
theorem nj_386_4 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) k = true := block_join nj_386_3 (fun _ h1 h2 => treeBlockF_at nb_386_4 h1 h2)
theorem nj_386_5 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) k = true := block_join nj_386_4 (fun _ h1 h2 => treeBlockF_at nb_386_5 h1 h2)
theorem nj_386_6 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) k = true := block_join nj_386_5 (fun _ h1 h2 => treeBlockF_at nb_386_6 h1 h2)
theorem nj_386_7 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) k = true := block_join nj_386_6 (fun _ h1 h2 => treeBlockF_at nb_386_7 h1 h2)
theorem nj_386_8 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) k = true := block_join nj_386_7 (fun _ h1 h2 => treeBlockF_at nb_386_8 h1 h2)
theorem nj_386_9 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) k = true := block_join nj_386_8 (fun _ h1 h2 => treeBlockF_at nb_386_9 h1 h2)
theorem nj_386_10 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) k = true := block_join nj_386_9 (fun _ h1 h2 => treeBlockF_at nb_386_10 h1 h2)
theorem nj_386_11 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) k = true := block_join nj_386_10 (fun _ h1 h2 => treeBlockF_at nb_386_11 h1 h2)
theorem nj_386_12 : ∀ k, 0 ≤ k → k < 387 → (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) k = true := block_join nj_386_11 (fun _ h1 h2 => treeBlockF_at nb_386_12 h1 h2)
theorem nc_386 : ∀ k, 0 ≤ k → k < 387 → (dagCheckNodeF m_386 g_386 bds_386 387 (dagTraceF m_386 s_386 8 f_386) l_386) k = true := nj_386_12
theorem lb_386 : LowerBin m_386 s_386 g_386 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_386 sub_386 gl_386 rc_386 nc_386
def m_389 : Nat := packedNum_7
def s_389 : List Nat := [packedNum_70, packedNum_71, packedNum_72, packedNum_73, 0x33333333]
def g_389 : Nat := packedNum_74
def bds_389 : List (Nat × List Nat × Nat × Nat) := [(m_330, s_330, 6, g_330)]
theorem kn_389 : KnownBin bds_389 := by
  intro b hb; simp only [bds_389, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_330
theorem sub_389 : ∀ b ∈ bds_389, m_389 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_389, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_389 : ∀ b ∈ bds_389, canon b.1 g_389 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_389, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_389 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_389 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_389 : dagCheckRootsF m_389 g_389 bds_389 (dagRefF 0 (dagTraceF m_389 s_389 6 f_389) l_389 0) s_389 6 = true := by decide +kernel
theorem nc_389 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_389 g_389 bds_389 0 (dagTraceF m_389 s_389 6 f_389) l_389) k = true := by omega
theorem lb_389 : LowerBin m_389 s_389 g_389 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_389 sub_389 gl_389 rc_389 nc_389
def m_322 : Nat := packedNum_75
def s_322 : List Nat := [packedNum_76, packedNum_77, packedNum_78]
def g_322 : Nat := packedNum_79
def bds_322 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_322 : KnownBin bds_322 := by intro b hb; simp [bds_322] at hb
theorem sub_322 : ∀ b ∈ bds_322, m_322 &&& b.1 = b.1 := by intro b hb; simp [bds_322] at hb
theorem gl_322 : ∀ b ∈ bds_322, canon b.1 g_322 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_322] at hb
set_option maxRecDepth 10000 in
def f_322 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_322 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_322 : dagCheckRootsF m_322 g_322 bds_322 (dagRefF 1 (dagTraceF m_322 s_322 3 f_322) l_322 0) s_322 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_322_0 : treeBlockF 0 1 (dagCheckNodeF m_322 g_322 bds_322 1 (dagTraceF m_322 s_322 3 f_322) l_322) = true := by decide +kernel
theorem nc_322 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_322 g_322 bds_322 1 (dagTraceF m_322 s_322 3 f_322) l_322) k = true := (fun _ h1 h2 => treeBlockF_at nb_322_0 h1 h2)
theorem lb_322 : LowerBin m_322 s_322 g_322 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_322 sub_322 gl_322 rc_322 nc_322
def m_379 : Nat := packedNum_80
def s_379 : List Nat := [packedNum_81, packedNum_82, packedNum_83, packedNum_84]
def g_379 : Nat := packedNum_85
def bds_379 : List (Nat × List Nat × Nat × Nat) := [(m_322, s_322, 4, g_322)]
theorem kn_379 : KnownBin bds_379 := by
  intro b hb; simp only [bds_379, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_322
theorem sub_379 : ∀ b ∈ bds_379, m_379 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_379, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_379 : ∀ b ∈ bds_379, canon b.1 g_379 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_379, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_379 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_379 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_379 : dagCheckRootsF m_379 g_379 bds_379 (dagRefF 0 (dagTraceF m_379 s_379 4 f_379) l_379 0) s_379 4 = true := by decide +kernel
theorem nc_379 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_379 g_379 bds_379 0 (dagTraceF m_379 s_379 4 f_379) l_379) k = true := by omega
theorem lb_379 : LowerBin m_379 s_379 g_379 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_379 sub_379 gl_379 rc_379 nc_379
def m_363 : Nat := packedNum_86
def s_363 : List Nat := [packedNum_87, packedNum_88, packedNum_89, 0xff0000]
def g_363 : Nat := packedNum_90
def bds_363 : List (Nat × List Nat × Nat × Nat) := [(m_322, s_322, 4, g_322)]
theorem kn_363 : KnownBin bds_363 := by
  intro b hb; simp only [bds_363, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_322
theorem sub_363 : ∀ b ∈ bds_363, m_363 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_363, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_363 : ∀ b ∈ bds_363, canon b.1 g_363 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_363, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_363 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_363 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_363 : dagCheckRootsF m_363 g_363 bds_363 (dagRefF 0 (dagTraceF m_363 s_363 4 f_363) l_363 0) s_363 4 = true := by decide +kernel
theorem nc_363 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_363 g_363 bds_363 0 (dagTraceF m_363 s_363 4 f_363) l_363) k = true := by omega
theorem lb_363 : LowerBin m_363 s_363 g_363 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_363 sub_363 gl_363 rc_363 nc_363
def m_348 : Nat := packedNum_91
def s_348 : List Nat := [packedNum_92, packedNum_93, packedNum_94, 0xf000f0]
def g_348 : Nat := packedNum_95
def bds_348 : List (Nat × List Nat × Nat × Nat) := [(m_209, s_209, 4, g_209)]
theorem kn_348 : KnownBin bds_348 := by
  intro b hb; simp only [bds_348, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_209
theorem sub_348 : ∀ b ∈ bds_348, m_348 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_348, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_348 : ∀ b ∈ bds_348, canon b.1 g_348 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_348, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_348 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_348 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_348 : dagCheckRootsF m_348 g_348 bds_348 (dagRefF 0 (dagTraceF m_348 s_348 4 f_348) l_348 0) s_348 4 = true := by decide +kernel
theorem nc_348 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_348 g_348 bds_348 0 (dagTraceF m_348 s_348 4 f_348) l_348) k = true := by omega
theorem lb_348 : LowerBin m_348 s_348 g_348 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_348 sub_348 gl_348 rc_348 nc_348
def m_393 : Nat := packedNum_9
def s_393 : List Nat := [packedNum_96, packedNum_72, packedNum_97, packedNum_98, 0xff00ff]
def g_393 : Nat := packedNum_99
def bds_393 : List (Nat × List Nat × Nat × Nat) := [(m_379, s_379, 5, g_379), (m_363, s_363, 5, g_363), (m_348, s_348, 5, g_348), (m_340, s_340, 5, g_340)]
theorem kn_393 : KnownBin bds_393 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_379
  · exact lb_363
  · exact lb_348
  · exact lb_340
theorem sub_393 : ∀ b ∈ bds_393, m_393 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_393 : ∀ b ∈ bds_393, canon b.1 g_393 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_393 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxRecDepth 10000 in
def l_393 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x1f 2 1 5 1 2
set_option maxHeartbeats 0 in
theorem rc_393 : dagCheckRootsF m_393 g_393 bds_393 (dagRefF 1 (dagTraceF m_393 s_393 6 f_393) l_393 0) s_393 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_393_0 : treeBlockF 0 1 (dagCheckNodeF m_393 g_393 bds_393 1 (dagTraceF m_393 s_393 6 f_393) l_393) = true := by decide +kernel
theorem nc_393 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_393 g_393 bds_393 1 (dagTraceF m_393 s_393 6 f_393) l_393) k = true := (fun _ h1 h2 => treeBlockF_at nb_393_0 h1 h2)
theorem lb_393 : LowerBin m_393 s_393 g_393 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_393 sub_393 gl_393 rc_393 nc_393
def m_356 : Nat := packedNum_100
def s_356 : List Nat := [packedNum_101, packedNum_102, packedNum_103, 0xcccc]
def g_356 : Nat := packedNum_104
def bds_356 : List (Nat × List Nat × Nat × Nat) := [(m_220, s_220, 4, g_220)]
theorem kn_356 : KnownBin bds_356 := by
  intro b hb; simp only [bds_356, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_220
theorem sub_356 : ∀ b ∈ bds_356, m_356 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_356, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_356 : ∀ b ∈ bds_356, canon b.1 g_356 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_356, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_356 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_356 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_356 : dagCheckRootsF m_356 g_356 bds_356 (dagRefF 0 (dagTraceF m_356 s_356 4 f_356) l_356 0) s_356 4 = true := by decide +kernel
theorem nc_356 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_356 g_356 bds_356 0 (dagTraceF m_356 s_356 4 f_356) l_356) k = true := by omega
theorem lb_356 : LowerBin m_356 s_356 g_356 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_356 sub_356 gl_356 rc_356 nc_356
def m_372 : Nat := 0xcccccccc
def s_372 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_372 : Nat := 0x4040ccc
def bds_372 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_372 : KnownBin bds_372 := by intro b hb; simp [bds_372] at hb
theorem sub_372 : ∀ b ∈ bds_372, m_372 &&& b.1 = b.1 := by intro b hb; simp [bds_372] at hb
theorem gl_372 : ∀ b ∈ bds_372, canon b.1 g_372 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_372] at hb
set_option maxRecDepth 10000 in
def f_372 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_372 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_372 : dagCheckRootsF m_372 g_372 bds_372 (dagRefF 1 (dagTraceF m_372 s_372 3 f_372) l_372 0) s_372 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_372_0 : treeBlockF 0 1 (dagCheckNodeF m_372 g_372 bds_372 1 (dagTraceF m_372 s_372 3 f_372) l_372) = true := by decide +kernel
theorem nc_372 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_372 g_372 bds_372 1 (dagTraceF m_372 s_372 3 f_372) l_372) k = true := (fun _ h1 h2 => treeBlockF_at nb_372_0 h1 h2)
theorem lb_372 : LowerBin m_372 s_372 g_372 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_372 sub_372 gl_372 rc_372 nc_372
def m_344 : Nat := packedNum_105
def s_344 : List Nat := [packedNum_106, packedNum_107, packedNum_103, 0xcc00cc]
def g_344 : Nat := packedNum_108
def bds_344 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_344 : KnownBin bds_344 := by intro b hb; simp [bds_344] at hb
theorem sub_344 : ∀ b ∈ bds_344, m_344 &&& b.1 = b.1 := by intro b hb; simp [bds_344] at hb
theorem gl_344 : ∀ b ∈ bds_344, canon b.1 g_344 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_344] at hb
set_option maxRecDepth 10000 in
def f_344 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_344 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_344 : dagCheckRootsF m_344 g_344 bds_344 (dagRefF 1 (dagTraceF m_344 s_344 3 f_344) l_344 0) s_344 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_344_0 : treeBlockF 0 1 (dagCheckNodeF m_344 g_344 bds_344 1 (dagTraceF m_344 s_344 3 f_344) l_344) = true := by decide +kernel
theorem nc_344 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_344 g_344 bds_344 1 (dagTraceF m_344 s_344 3 f_344) l_344) k = true := (fun _ h1 h2 => treeBlockF_at nb_344_0 h1 h2)
theorem lb_344 : LowerBin m_344 s_344 g_344 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_344 sub_344 gl_344 rc_344 nc_344
def m_388 : Nat := packedNum_1
def s_388 : List Nat := [packedNum_109, packedNum_110, packedNum_105, packedNum_100, 0xcccccccc]
def g_388 : Nat := packedNum_111
def bds_388 : List (Nat × List Nat × Nat × Nat) := [(m_328, s_328, 5, g_328), (m_356, s_356, 5, g_356), (m_372, s_372, 4, g_372), (m_344, s_344, 4, g_344)]
theorem kn_388 : KnownBin bds_388 := by
  intro b hb; simp only [bds_388, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_328
  · exact lb_356
  · exact lb_372
  · exact lb_344
theorem sub_388 : ∀ b ∈ bds_388, m_388 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_388, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_388 : ∀ b ∈ bds_388, canon b.1 g_388 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_388, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_388 : Nat → Nat × Nat := unpackForestF packedNum_112 3 10
set_option maxRecDepth 10000 in
def l_388 : Nat → Nat → Option Nat := unpackLinksF packedNum_113 packedNum_114 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_388 : dagCheckRootsF m_388 g_388 bds_388 (dagRefF 11 (dagTraceF m_388 s_388 6 f_388) l_388 0) s_388 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_388_0 : treeBlockF 0 11 (dagCheckNodeF m_388 g_388 bds_388 11 (dagTraceF m_388 s_388 6 f_388) l_388) = true := by decide +kernel
theorem nc_388 : ∀ k, 0 ≤ k → k < 11 → (dagCheckNodeF m_388 g_388 bds_388 11 (dagTraceF m_388 s_388 6 f_388) l_388) k = true := (fun _ h1 h2 => treeBlockF_at nb_388_0 h1 h2)
theorem lb_388 : LowerBin m_388 s_388 g_388 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_388 sub_388 gl_388 rc_388 nc_388
def m_376 : Nat := 0xf0f0f0f0
def s_376 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_376 : Nat := 0x103010f0
def bds_376 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_376 : KnownBin bds_376 := by intro b hb; simp [bds_376] at hb
theorem sub_376 : ∀ b ∈ bds_376, m_376 &&& b.1 = b.1 := by intro b hb; simp [bds_376] at hb
theorem gl_376 : ∀ b ∈ bds_376, canon b.1 g_376 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_376] at hb
set_option maxRecDepth 10000 in
def f_376 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_376 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_376 : dagCheckRootsF m_376 g_376 bds_376 (dagRefF 1 (dagTraceF m_376 s_376 3 f_376) l_376 0) s_376 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_376_0 : treeBlockF 0 1 (dagCheckNodeF m_376 g_376 bds_376 1 (dagTraceF m_376 s_376 3 f_376) l_376) = true := by decide +kernel
theorem nc_376 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_376 g_376 bds_376 1 (dagTraceF m_376 s_376 3 f_376) l_376) k = true := (fun _ h1 h2 => treeBlockF_at nb_376_0 h1 h2)
theorem lb_376 : LowerBin m_376 s_376 g_376 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_376 sub_376 gl_376 rc_376 nc_376
def m_360 : Nat := packedNum_115
def s_360 : List Nat := [packedNum_116, packedNum_117, packedNum_94, 0xf0f0]
def g_360 : Nat := packedNum_118
def bds_360 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_360 : KnownBin bds_360 := by intro b hb; simp [bds_360] at hb
theorem sub_360 : ∀ b ∈ bds_360, m_360 &&& b.1 = b.1 := by intro b hb; simp [bds_360] at hb
theorem gl_360 : ∀ b ∈ bds_360, canon b.1 g_360 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_360] at hb
set_option maxRecDepth 10000 in
def f_360 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_360 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_360 : dagCheckRootsF m_360 g_360 bds_360 (dagRefF 1 (dagTraceF m_360 s_360 3 f_360) l_360 0) s_360 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_360_0 : treeBlockF 0 1 (dagCheckNodeF m_360 g_360 bds_360 1 (dagTraceF m_360 s_360 3 f_360) l_360) = true := by decide +kernel
theorem nc_360 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_360 g_360 bds_360 1 (dagTraceF m_360 s_360 3 f_360) l_360) k = true := (fun _ h1 h2 => treeBlockF_at nb_360_0 h1 h2)
theorem lb_360 : LowerBin m_360 s_360 g_360 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_360 sub_360 gl_360 rc_360 nc_360
def m_390 : Nat := packedNum_2
def s_390 : List Nat := [packedNum_119, packedNum_120, packedNum_91, packedNum_115, 0xf0f0f0f0]
def g_390 : Nat := packedNum_121
def bds_390 : List (Nat × List Nat × Nat × Nat) := [(m_331, s_331, 5, g_331), (m_348, s_348, 5, g_348), (m_376, s_376, 4, g_376), (m_360, s_360, 4, g_360)]
theorem kn_390 : KnownBin bds_390 := by
  intro b hb; simp only [bds_390, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_331
  · exact lb_348
  · exact lb_376
  · exact lb_360
theorem sub_390 : ∀ b ∈ bds_390, m_390 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_390, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_390 : ∀ b ∈ bds_390, canon b.1 g_390 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_390, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_390 : Nat → Nat × Nat := unpackForestF packedNum_122 3 10
set_option maxRecDepth 10000 in
def l_390 : Nat → Nat → Option Nat := unpackLinksF packedNum_113 packedNum_123 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_390 : dagCheckRootsF m_390 g_390 bds_390 (dagRefF 11 (dagTraceF m_390 s_390 6 f_390) l_390 0) s_390 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_390_0 : treeBlockF 0 11 (dagCheckNodeF m_390 g_390 bds_390 11 (dagTraceF m_390 s_390 6 f_390) l_390) = true := by decide +kernel
theorem nc_390 : ∀ k, 0 ≤ k → k < 11 → (dagCheckNodeF m_390 g_390 bds_390 11 (dagTraceF m_390 s_390 6 f_390) l_390) k = true := (fun _ h1 h2 => treeBlockF_at nb_390_0 h1 h2)
theorem lb_390 : LowerBin m_390 s_390 g_390 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_390 sub_390 gl_390 rc_390 nc_390
def m_384 : Nat := 0xffff0000
def s_384 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_384 : Nat := 0x15370000
def bds_384 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_384 : KnownBin bds_384 := by intro b hb; simp [bds_384] at hb
theorem sub_384 : ∀ b ∈ bds_384, m_384 &&& b.1 = b.1 := by intro b hb; simp [bds_384] at hb
theorem gl_384 : ∀ b ∈ bds_384, canon b.1 g_384 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_384] at hb
set_option maxRecDepth 10000 in
def f_384 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_384 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_384 : dagCheckRootsF m_384 g_384 bds_384 (dagRefF 1 (dagTraceF m_384 s_384 3 f_384) l_384 0) s_384 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_384_0 : treeBlockF 0 1 (dagCheckNodeF m_384 g_384 bds_384 1 (dagTraceF m_384 s_384 3 f_384) l_384) = true := by decide +kernel
theorem nc_384 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_384 g_384 bds_384 1 (dagTraceF m_384 s_384 3 f_384) l_384) k = true := (fun _ h1 h2 => treeBlockF_at nb_384_0 h1 h2)
theorem lb_384 : LowerBin m_384 s_384 g_384 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_384 sub_384 gl_384 rc_384 nc_384
def m_380 : Nat := 0xff00ff00
def s_380 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_380 : Nat := 0x15001f00
def bds_380 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_380 : KnownBin bds_380 := by intro b hb; simp [bds_380] at hb
theorem sub_380 : ∀ b ∈ bds_380, m_380 &&& b.1 = b.1 := by intro b hb; simp [bds_380] at hb
theorem gl_380 : ∀ b ∈ bds_380, canon b.1 g_380 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_380] at hb
set_option maxRecDepth 10000 in
def f_380 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_380 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_380 : dagCheckRootsF m_380 g_380 bds_380 (dagRefF 1 (dagTraceF m_380 s_380 3 f_380) l_380 0) s_380 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_380_0 : treeBlockF 0 1 (dagCheckNodeF m_380 g_380 bds_380 1 (dagTraceF m_380 s_380 3 f_380) l_380) = true := by decide +kernel
theorem nc_380 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_380 g_380 bds_380 1 (dagTraceF m_380 s_380 3 f_380) l_380) k = true := (fun _ h1 h2 => treeBlockF_at nb_380_0 h1 h2)
theorem lb_380 : LowerBin m_380 s_380 g_380 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_380 sub_380 gl_380 rc_380 nc_380
def m_397 : Nat := 0xffffffff
def s_397 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_397 : Nat := 0x15371fff
def bds_397 : List (Nat × List Nat × Nat × Nat) := [(m_368, s_368, 4, g_368), (m_384, s_384, 4, g_384), (m_380, s_380, 4, g_380), (m_372, s_372, 4, g_372), (m_376, s_376, 4, g_376)]
theorem kn_397 : KnownBin bds_397 := by
  intro b hb; simp only [bds_397, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_368
  · exact lb_384
  · exact lb_380
  · exact lb_372
  · exact lb_376
theorem sub_397 : ∀ b ∈ bds_397, m_397 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_397, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_397 : ∀ b ∈ bds_397, canon b.1 g_397 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_397, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_397 : Nat → Nat × Nat := unpackForestF packedNum_124 4 11
set_option maxRecDepth 10000 in
def l_397 : Nat → Nat → Option Nat := unpackLinksF packedNum_125 packedNum_126 9 4 11 4 5
set_option maxHeartbeats 0 in
theorem rc_397 : dagCheckRootsF m_397 g_397 bds_397 (dagRefF 16 (dagTraceF m_397 s_397 6 f_397) l_397 0) s_397 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_397_0 : treeBlockF 0 16 (dagCheckNodeF m_397 g_397 bds_397 16 (dagTraceF m_397 s_397 6 f_397) l_397) = true := by decide +kernel
theorem nc_397 : ∀ k, 0 ≤ k → k < 16 → (dagCheckNodeF m_397 g_397 bds_397 16 (dagTraceF m_397 s_397 6 f_397) l_397) k = true := (fun _ h1 h2 => treeBlockF_at nb_397_0 h1 h2)
theorem lb_397 : LowerBin m_397 s_397 g_397 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_397 sub_397 gl_397 rc_397 nc_397
def m_382 : Nat := packedNum_127
def s_382 : List Nat := [packedNum_128, packedNum_129, packedNum_130, packedNum_75]
def g_382 : Nat := packedNum_131
def bds_382 : List (Nat × List Nat × Nat × Nat) := [(m_322, s_322, 4, g_322)]
theorem kn_382 : KnownBin bds_382 := by
  intro b hb; simp only [bds_382, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_322
theorem sub_382 : ∀ b ∈ bds_382, m_382 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_382, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_382 : ∀ b ∈ bds_382, canon b.1 g_382 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_382, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_382 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_382 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_382 : dagCheckRootsF m_382 g_382 bds_382 (dagRefF 0 (dagTraceF m_382 s_382 4 f_382) l_382 0) s_382 4 = true := by decide +kernel
theorem nc_382 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_382 g_382 bds_382 0 (dagTraceF m_382 s_382 4 f_382) l_382) k = true := by omega
theorem lb_382 : LowerBin m_382 s_382 g_382 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_382 sub_382 gl_382 rc_382 nc_382
def m_394 : Nat := packedNum_4
def s_394 : List Nat := [packedNum_132, packedNum_133, packedNum_134, packedNum_86, 0xffff0000]
def g_394 : Nat := packedNum_135
def bds_394 : List (Nat × List Nat × Nat × Nat) := [(m_382, s_382, 5, g_382)]
theorem kn_394 : KnownBin bds_394 := by
  intro b hb; simp only [bds_394, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_382
theorem sub_394 : ∀ b ∈ bds_394, m_394 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_394, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_394 : ∀ b ∈ bds_394, canon b.1 g_394 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_394, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_394 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_394 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_394 : dagCheckRootsF m_394 g_394 bds_394 (dagRefF 0 (dagTraceF m_394 s_394 5 f_394) l_394 0) s_394 5 = true := by decide +kernel
theorem nc_394 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_394 g_394 bds_394 0 (dagTraceF m_394 s_394 5 f_394) l_394) k = true := by omega
theorem lb_394 : LowerBin m_394 s_394 g_394 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_394 sub_394 gl_394 rc_394 nc_394
def m_395 : Nat := packedNum_10
def s_395 : List Nat := [packedNum_136, packedNum_73, packedNum_137, packedNum_98, 0xffff]
def g_395 : Nat := packedNum_138
def bds_395 : List (Nat × List Nat × Nat × Nat) := [(m_352, s_352, 5, g_352)]
theorem kn_395 : KnownBin bds_395 := by
  intro b hb; simp only [bds_395, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_352
theorem sub_395 : ∀ b ∈ bds_395, m_395 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_395, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_395 : ∀ b ∈ bds_395, canon b.1 g_395 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_395, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_395 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_395 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_395 : dagCheckRootsF m_395 g_395 bds_395 (dagRefF 0 (dagTraceF m_395 s_395 5 f_395) l_395 0) s_395 5 = true := by decide +kernel
theorem nc_395 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_395 g_395 bds_395 0 (dagTraceF m_395 s_395 5 f_395) l_395) k = true := by omega
theorem lb_395 : LowerBin m_395 s_395 g_395 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_395 sub_395 gl_395 rc_395 nc_395
def m_396 : Nat := packedNum_5
def s_396 : List Nat := [packedNum_139, packedNum_140, packedNum_141, packedNum_80, packedNum_142]
def g_396 : Nat := packedNum_143
def bds_396 : List (Nat × List Nat × Nat × Nat) := [(m_382, s_382, 5, g_382)]
theorem kn_396 : KnownBin bds_396 := by
  intro b hb; simp only [bds_396, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_382
theorem sub_396 : ∀ b ∈ bds_396, m_396 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_396, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_396 : ∀ b ∈ bds_396, canon b.1 g_396 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_396, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_396 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_396 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_396 : dagCheckRootsF m_396 g_396 bds_396 (dagRefF 0 (dagTraceF m_396 s_396 5 f_396) l_396 0) s_396 5 = true := by decide +kernel
theorem nc_396 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_396 g_396 bds_396 0 (dagTraceF m_396 s_396 5 f_396) l_396) k = true := by omega
theorem lb_396 : LowerBin m_396 s_396 g_396 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_396 sub_396 gl_396 rc_396 nc_396
def m_392 : Nat := packedNum_3
def s_392 : List Nat := [packedNum_144, packedNum_145, packedNum_146, packedNum_147, 0xff00ff00]
def g_392 : Nat := packedNum_148
def bds_392 : List (Nat × List Nat × Nat × Nat) := [(m_380, s_380, 4, g_380)]
theorem kn_392 : KnownBin bds_392 := by
  intro b hb; simp only [bds_392, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_380
theorem sub_392 : ∀ b ∈ bds_392, m_392 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_392, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_392 : ∀ b ∈ bds_392, canon b.1 g_392 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_392, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_392 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_392 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_392 : dagCheckRootsF m_392 g_392 bds_392 (dagRefF 0 (dagTraceF m_392 s_392 4 f_392) l_392 0) s_392 4 = true := by decide +kernel
theorem nc_392 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_392 g_392 bds_392 0 (dagTraceF m_392 s_392 4 f_392) l_392) k = true := by omega
theorem lb_392 : LowerBin m_392 s_392 g_392 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_392 sub_392 gl_392 rc_392 nc_392
def m_391 : Nat := packedNum_8
def s_391 : List Nat := [packedNum_149, packedNum_71, packedNum_97, packedNum_137, 0xf0f0f0f]
def g_391 : Nat := packedNum_150
def bds_391 : List (Nat × List Nat × Nat × Nat) := [(m_333, s_333, 4, g_333)]
theorem kn_391 : KnownBin bds_391 := by
  intro b hb; simp only [bds_391, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_333
theorem sub_391 : ∀ b ∈ bds_391, m_391 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_391, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_391 : ∀ b ∈ bds_391, canon b.1 g_391 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_391, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_391 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_391 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_391 : dagCheckRootsF m_391 g_391 bds_391 (dagRefF 0 (dagTraceF m_391 s_391 4 f_391) l_391 0) s_391 4 = true := by decide +kernel
theorem nc_391 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_391 g_391 bds_391 0 (dagTraceF m_391 s_391 4 f_391) l_391) k = true := by omega
theorem lb_391 : LowerBin m_391 s_391 g_391 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_391 sub_391 gl_391 rc_391 nc_391
def m_364 : Nat := packedNum_147
def s_364 : List Nat := [packedNum_151, packedNum_152, packedNum_153, 0xff00]
def g_364 : Nat := packedNum_154
def bds_364 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_364 : KnownBin bds_364 := by intro b hb; simp [bds_364] at hb
theorem sub_364 : ∀ b ∈ bds_364, m_364 &&& b.1 = b.1 := by intro b hb; simp [bds_364] at hb
theorem gl_364 : ∀ b ∈ bds_364, canon b.1 g_364 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_364] at hb
set_option maxRecDepth 10000 in
def f_364 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_364 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_364 : dagCheckRootsF m_364 g_364 bds_364 (dagRefF 1 (dagTraceF m_364 s_364 3 f_364) l_364 0) s_364 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_364_0 : treeBlockF 0 1 (dagCheckNodeF m_364 g_364 bds_364 1 (dagTraceF m_364 s_364 3 f_364) l_364) = true := by decide +kernel
theorem nc_364 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_364 g_364 bds_364 1 (dagTraceF m_364 s_364 3 f_364) l_364) k = true := (fun _ h1 h2 => treeBlockF_at nb_364_0 h1 h2)
theorem lb_364 : LowerBin m_364 s_364 g_364 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_364 sub_364 gl_364 rc_364 nc_364
def m_398 : Nat := packedNum_155
def s_398 : List Nat := [packedNum_6, packedNum_7, packedNum_8, packedNum_9, packedNum_10, 0xffffffff]
def g_398 : Nat := packedNum_156
def bds_398 : List (Nat × List Nat × Nat × Nat) := [(m_386, s_386, 9, g_386), (m_389, s_389, 7, g_389), (m_393, s_393, 7, g_393), (m_388, s_388, 7, g_388), (m_390, s_390, 7, g_390), (m_397, s_397, 7, g_397), (m_394, s_394, 6, g_394), (m_395, s_395, 6, g_395), (m_396, s_396, 6, g_396), (m_330, s_330, 6, g_330), (m_392, s_392, 5, g_392), (m_391, s_391, 5, g_391), (m_363, s_363, 5, g_363), (m_382, s_382, 5, g_382), (m_379, s_379, 5, g_379), (m_366, s_366, 5, g_366), (m_328, s_328, 5, g_328), (m_356, s_356, 5, g_356), (m_348, s_348, 5, g_348), (m_331, s_331, 5, g_331), (m_340, s_340, 5, g_340), (m_364, s_364, 4, g_364), (m_344, s_344, 4, g_344), (m_380, s_380, 4, g_380), (m_360, s_360, 4, g_360), (m_384, s_384, 4, g_384), (m_376, s_376, 4, g_376), (m_333, s_333, 4, g_333), (m_372, s_372, 4, g_372)]
theorem kn_398 : KnownBin bds_398 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_386
  · exact lb_389
  · exact lb_393
  · exact lb_388
  · exact lb_390
  · exact lb_397
  · exact lb_394
  · exact lb_395
  · exact lb_396
  · exact lb_330
  · exact lb_392
  · exact lb_391
  · exact lb_363
  · exact lb_382
  · exact lb_379
  · exact lb_366
  · exact lb_328
  · exact lb_356
  · exact lb_348
  · exact lb_331
  · exact lb_340
  · exact lb_364
  · exact lb_344
  · exact lb_380
  · exact lb_360
  · exact lb_384
  · exact lb_376
  · exact lb_333
  · exact lb_372
theorem sub_398 : ∀ b ∈ bds_398, m_398 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_398 : ∀ b ∈ bds_398, canon b.1 g_398 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_398 : Nat → Nat × Nat := unpackForestF packedNum_178 11 11
set_option maxRecDepth 10000 in
def l_398 : Nat → Nat → Option Nat := unpackLinksF packedNum_196 packedNum_235 18 6 11 11 7
set_option maxHeartbeats 0 in
theorem rc_398 : dagCheckRootsF m_398 g_398 bds_398 (dagRefF 1931 (dagTraceF m_398 s_398 10 f_398) l_398 0) s_398 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_0 : treeBlockF 0 32 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_1 : treeBlockF 32 64 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_2 : treeBlockF 64 96 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_3 : treeBlockF 96 128 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_4 : treeBlockF 128 160 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_5 : treeBlockF 160 192 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_6 : treeBlockF 192 224 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_7 : treeBlockF 224 256 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_8 : treeBlockF 256 288 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_9 : treeBlockF 288 320 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_10 : treeBlockF 320 352 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_11 : treeBlockF 352 384 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_12 : treeBlockF 384 416 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_13 : treeBlockF 416 448 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_14 : treeBlockF 448 480 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_15 : treeBlockF 480 512 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_16 : treeBlockF 512 544 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_17 : treeBlockF 544 576 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_18 : treeBlockF 576 608 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_19 : treeBlockF 608 640 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_20 : treeBlockF 640 672 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_21 : treeBlockF 672 704 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_22 : treeBlockF 704 736 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_23 : treeBlockF 736 768 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_24 : treeBlockF 768 800 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_25 : treeBlockF 800 832 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_26 : treeBlockF 832 864 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_27 : treeBlockF 864 896 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_28 : treeBlockF 896 928 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_29 : treeBlockF 928 960 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_30 : treeBlockF 960 992 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_31 : treeBlockF 992 1024 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_32 : treeBlockF 1024 1056 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_33 : treeBlockF 1056 1088 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_34 : treeBlockF 1088 1120 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_35 : treeBlockF 1120 1152 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_36 : treeBlockF 1152 1184 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_37 : treeBlockF 1184 1216 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_38 : treeBlockF 1216 1248 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_39 : treeBlockF 1248 1280 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_40 : treeBlockF 1280 1312 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_41 : treeBlockF 1312 1344 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_42 : treeBlockF 1344 1376 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_43 : treeBlockF 1376 1408 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_44 : treeBlockF 1408 1440 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_45 : treeBlockF 1440 1472 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_46 : treeBlockF 1472 1504 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_47 : treeBlockF 1504 1536 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_48 : treeBlockF 1536 1568 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_49 : treeBlockF 1568 1600 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_50 : treeBlockF 1600 1632 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_51 : treeBlockF 1632 1664 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_52 : treeBlockF 1664 1696 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_53 : treeBlockF 1696 1728 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_54 : treeBlockF 1728 1760 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_55 : treeBlockF 1760 1792 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_56 : treeBlockF 1792 1824 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_57 : treeBlockF 1824 1856 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_58 : treeBlockF 1856 1888 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_59 : treeBlockF 1888 1920 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_60 : treeBlockF 1920 1931 (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
theorem nj_398_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_398_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_398_1 h1 h2)
theorem nj_398_2 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_1 (fun _ h1 h2 => treeBlockF_at nb_398_2 h1 h2)
theorem nj_398_3 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_2 (fun _ h1 h2 => treeBlockF_at nb_398_3 h1 h2)
theorem nj_398_4 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_3 (fun _ h1 h2 => treeBlockF_at nb_398_4 h1 h2)
theorem nj_398_5 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_4 (fun _ h1 h2 => treeBlockF_at nb_398_5 h1 h2)
theorem nj_398_6 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_5 (fun _ h1 h2 => treeBlockF_at nb_398_6 h1 h2)
theorem nj_398_7 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_6 (fun _ h1 h2 => treeBlockF_at nb_398_7 h1 h2)
theorem nj_398_8 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_7 (fun _ h1 h2 => treeBlockF_at nb_398_8 h1 h2)
theorem nj_398_9 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_8 (fun _ h1 h2 => treeBlockF_at nb_398_9 h1 h2)
theorem nj_398_10 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_9 (fun _ h1 h2 => treeBlockF_at nb_398_10 h1 h2)
theorem nj_398_11 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_10 (fun _ h1 h2 => treeBlockF_at nb_398_11 h1 h2)
theorem nj_398_12 : ∀ k, 0 ≤ k → k < 416 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_11 (fun _ h1 h2 => treeBlockF_at nb_398_12 h1 h2)
theorem nj_398_13 : ∀ k, 0 ≤ k → k < 448 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_12 (fun _ h1 h2 => treeBlockF_at nb_398_13 h1 h2)
theorem nj_398_14 : ∀ k, 0 ≤ k → k < 480 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_13 (fun _ h1 h2 => treeBlockF_at nb_398_14 h1 h2)
theorem nj_398_15 : ∀ k, 0 ≤ k → k < 512 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_14 (fun _ h1 h2 => treeBlockF_at nb_398_15 h1 h2)
theorem nj_398_16 : ∀ k, 0 ≤ k → k < 544 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_15 (fun _ h1 h2 => treeBlockF_at nb_398_16 h1 h2)
theorem nj_398_17 : ∀ k, 0 ≤ k → k < 576 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_16 (fun _ h1 h2 => treeBlockF_at nb_398_17 h1 h2)
theorem nj_398_18 : ∀ k, 0 ≤ k → k < 608 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_17 (fun _ h1 h2 => treeBlockF_at nb_398_18 h1 h2)
theorem nj_398_19 : ∀ k, 0 ≤ k → k < 640 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_18 (fun _ h1 h2 => treeBlockF_at nb_398_19 h1 h2)
theorem nj_398_20 : ∀ k, 0 ≤ k → k < 672 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_19 (fun _ h1 h2 => treeBlockF_at nb_398_20 h1 h2)
theorem nj_398_21 : ∀ k, 0 ≤ k → k < 704 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_20 (fun _ h1 h2 => treeBlockF_at nb_398_21 h1 h2)
theorem nj_398_22 : ∀ k, 0 ≤ k → k < 736 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_21 (fun _ h1 h2 => treeBlockF_at nb_398_22 h1 h2)
theorem nj_398_23 : ∀ k, 0 ≤ k → k < 768 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_22 (fun _ h1 h2 => treeBlockF_at nb_398_23 h1 h2)
theorem nj_398_24 : ∀ k, 0 ≤ k → k < 800 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_23 (fun _ h1 h2 => treeBlockF_at nb_398_24 h1 h2)
theorem nj_398_25 : ∀ k, 0 ≤ k → k < 832 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_24 (fun _ h1 h2 => treeBlockF_at nb_398_25 h1 h2)
theorem nj_398_26 : ∀ k, 0 ≤ k → k < 864 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_25 (fun _ h1 h2 => treeBlockF_at nb_398_26 h1 h2)
theorem nj_398_27 : ∀ k, 0 ≤ k → k < 896 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_26 (fun _ h1 h2 => treeBlockF_at nb_398_27 h1 h2)
theorem nj_398_28 : ∀ k, 0 ≤ k → k < 928 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_27 (fun _ h1 h2 => treeBlockF_at nb_398_28 h1 h2)
theorem nj_398_29 : ∀ k, 0 ≤ k → k < 960 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_28 (fun _ h1 h2 => treeBlockF_at nb_398_29 h1 h2)
theorem nj_398_30 : ∀ k, 0 ≤ k → k < 992 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_29 (fun _ h1 h2 => treeBlockF_at nb_398_30 h1 h2)
theorem nj_398_31 : ∀ k, 0 ≤ k → k < 1024 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_30 (fun _ h1 h2 => treeBlockF_at nb_398_31 h1 h2)
theorem nj_398_32 : ∀ k, 0 ≤ k → k < 1056 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_31 (fun _ h1 h2 => treeBlockF_at nb_398_32 h1 h2)
theorem nj_398_33 : ∀ k, 0 ≤ k → k < 1088 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_32 (fun _ h1 h2 => treeBlockF_at nb_398_33 h1 h2)
theorem nj_398_34 : ∀ k, 0 ≤ k → k < 1120 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_33 (fun _ h1 h2 => treeBlockF_at nb_398_34 h1 h2)
theorem nj_398_35 : ∀ k, 0 ≤ k → k < 1152 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_34 (fun _ h1 h2 => treeBlockF_at nb_398_35 h1 h2)
theorem nj_398_36 : ∀ k, 0 ≤ k → k < 1184 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_35 (fun _ h1 h2 => treeBlockF_at nb_398_36 h1 h2)
theorem nj_398_37 : ∀ k, 0 ≤ k → k < 1216 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_36 (fun _ h1 h2 => treeBlockF_at nb_398_37 h1 h2)
theorem nj_398_38 : ∀ k, 0 ≤ k → k < 1248 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_37 (fun _ h1 h2 => treeBlockF_at nb_398_38 h1 h2)
theorem nj_398_39 : ∀ k, 0 ≤ k → k < 1280 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_38 (fun _ h1 h2 => treeBlockF_at nb_398_39 h1 h2)
theorem nj_398_40 : ∀ k, 0 ≤ k → k < 1312 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_39 (fun _ h1 h2 => treeBlockF_at nb_398_40 h1 h2)
theorem nj_398_41 : ∀ k, 0 ≤ k → k < 1344 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_40 (fun _ h1 h2 => treeBlockF_at nb_398_41 h1 h2)
theorem nj_398_42 : ∀ k, 0 ≤ k → k < 1376 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_41 (fun _ h1 h2 => treeBlockF_at nb_398_42 h1 h2)
theorem nj_398_43 : ∀ k, 0 ≤ k → k < 1408 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_42 (fun _ h1 h2 => treeBlockF_at nb_398_43 h1 h2)
theorem nj_398_44 : ∀ k, 0 ≤ k → k < 1440 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_43 (fun _ h1 h2 => treeBlockF_at nb_398_44 h1 h2)
theorem nj_398_45 : ∀ k, 0 ≤ k → k < 1472 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_44 (fun _ h1 h2 => treeBlockF_at nb_398_45 h1 h2)
theorem nj_398_46 : ∀ k, 0 ≤ k → k < 1504 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_45 (fun _ h1 h2 => treeBlockF_at nb_398_46 h1 h2)
theorem nj_398_47 : ∀ k, 0 ≤ k → k < 1536 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_46 (fun _ h1 h2 => treeBlockF_at nb_398_47 h1 h2)
theorem nj_398_48 : ∀ k, 0 ≤ k → k < 1568 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_47 (fun _ h1 h2 => treeBlockF_at nb_398_48 h1 h2)
theorem nj_398_49 : ∀ k, 0 ≤ k → k < 1600 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_48 (fun _ h1 h2 => treeBlockF_at nb_398_49 h1 h2)
theorem nj_398_50 : ∀ k, 0 ≤ k → k < 1632 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_49 (fun _ h1 h2 => treeBlockF_at nb_398_50 h1 h2)
theorem nj_398_51 : ∀ k, 0 ≤ k → k < 1664 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_50 (fun _ h1 h2 => treeBlockF_at nb_398_51 h1 h2)
theorem nj_398_52 : ∀ k, 0 ≤ k → k < 1696 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_51 (fun _ h1 h2 => treeBlockF_at nb_398_52 h1 h2)
theorem nj_398_53 : ∀ k, 0 ≤ k → k < 1728 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_52 (fun _ h1 h2 => treeBlockF_at nb_398_53 h1 h2)
theorem nj_398_54 : ∀ k, 0 ≤ k → k < 1760 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_53 (fun _ h1 h2 => treeBlockF_at nb_398_54 h1 h2)
theorem nj_398_55 : ∀ k, 0 ≤ k → k < 1792 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_54 (fun _ h1 h2 => treeBlockF_at nb_398_55 h1 h2)
theorem nj_398_56 : ∀ k, 0 ≤ k → k < 1824 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_55 (fun _ h1 h2 => treeBlockF_at nb_398_56 h1 h2)
theorem nj_398_57 : ∀ k, 0 ≤ k → k < 1856 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_56 (fun _ h1 h2 => treeBlockF_at nb_398_57 h1 h2)
theorem nj_398_58 : ∀ k, 0 ≤ k → k < 1888 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_57 (fun _ h1 h2 => treeBlockF_at nb_398_58 h1 h2)
theorem nj_398_59 : ∀ k, 0 ≤ k → k < 1920 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_58 (fun _ h1 h2 => treeBlockF_at nb_398_59 h1 h2)
theorem nj_398_60 : ∀ k, 0 ≤ k → k < 1931 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_59 (fun _ h1 h2 => treeBlockF_at nb_398_60 h1 h2)
theorem nc_398 : ∀ k, 0 ≤ k → k < 1931 → (dagCheckNodeF m_398 g_398 bds_398 1931 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := nj_398_60
theorem lb_398 : LowerBin m_398 s_398 g_398 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_398 sub_398 gl_398 rc_398 nc_398

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_398

def wg : List Gate := [⟨.and, [1, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [7, 13]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [14, 16]⟩]
def witness : Circuit := ⟨wg, 17⟩
theorem witness_mono : Monotone2 witness := by simp [Monotone2, witness, wg]
theorem witness_leg : ∀ g ∈ witness.gates, legal g := by
  intro g hg
  simp only [witness, wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by decide⟩
set_option maxHeartbeats 0 in
theorem witness_word_eq :
    (witness.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars).getD witness.output 0 &&& fullMask =
    targetTable &&& fullMask := by decide +kernel

theorem witness_eval (x : Fin 6 → Bool) :
    witness.eval (List.ofFn x) =
    Nat.testBit targetTable (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by
  let j := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
  have hj : j < 64 := by
    change (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) < 64
    rw [sum_eq_flat]
    exact flatSum_lt (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  rw [rawVars_ofFn x]
  change (witness.gates.foldl stepBool (rawVars.map (evalBit j))).getD witness.output false = targetTable.testBit j
  rw [foldl_evalBit witness.gates witness_leg rawVars hj, readBit]
  have heq := congrArg (fun w => w.testBit j) witness_word_eq
  simp only [Nat.testBit_and, fullMask_bit hj, Bool.and_true] at heq
  exact heq

theorem solve (t : Nat) (ht : t = targetTable) (s : Nat)
    (h : HasCircuitSize 6 (fun x : Fin 6 → Bool =>
      Nat.testBit t (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) s) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s ∧ ∀ x : Fin 6 → Bool,
      D.eval (List.ofFn x) = Nat.testBit t (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by
  subst ht
  classical
  obtain ⟨C, hfan, hsize, hC⟩ := h
  by_cases hm : Monotone2 C
  · exact ⟨C, hm, hsize, hC⟩
  · have hge := size_from_lowerBin_nonmono targetTable 11 root_lb C hfan hm hC
    have hws : witness.size = 12 := rfl
    exact ⟨witness, witness_mono, by omega, witness_eval⟩

end PEqualNP.Outside.L_meta_87831

theorem PEqualNP.Outside.L_meta_87831 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132992 * 2 ^ 32 + 3939033088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132992 * 2 ^ 32 + 3939033088) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_87831.solve _ (by decide +kernel)
