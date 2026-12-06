import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87821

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
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xeac88880, 0xeae8eac0])
set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500050, 0x500050])
set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300030, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300070, 0x100030])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc209800f, 0xf0836105, 0x9c211841, 0x2f085610, 0xdc21984, 0x43f08761, 0x149c2918, 0x852f0a56, 0x614dc299, 0x9853f0a7, 0x7618dc31, 0x92063f0c, 0x9841104, 0xaa615442, 0x30586090, 0xc261844, 0x3a7874c, 0x10fa41f4, 0x2c6048a5, 0x4e1a9a30, 0x8187028d, 0xe531ca23, 0x3c3c7860, 0x8fd21fa0, 0xc5014948, 0x7150d280, 0x145824a8, 0x2516492c, 0xe265c40b, 0xba997502])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21038001, 0x23623413, 0x4643e43a, 0xe14e04e0, 0x25225014, 0x6245a456, 0xa16a06a0, 0x26e26c16, 0x7e476472, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x860])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0xc1b0817, 0x1423101f, 0x1c2b1827, 0x2433202f, 0x2c3b2837, 0x3523303f, 0x3d2b3927, 0x4533412f, 0x4d3b4937, 0x5633513f, 0x5e3b5a37, 0x6524623f, 0x68446410, 0x71446c4c, 0x7824754c, 0x80447c2c, 0x8930844c, 0x93408d3c, 0x99449748, 0x9c249830, 0xa534a02c, 0xac14a938, 0xb544b018, 0xbc30b94c, 0xc740c03c, 0xce44cb48, 0xd014cd30, 0xd834d418, 0xe024dc38, 0xe924e428, 0xf040ed28, 0xf940f44c, 0xfd4c])
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0000])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x170000])
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x17003f])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550000, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330000, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0000, 0xf0000])
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x370000, 0x170000])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x2002a])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220022, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22002a, 0x2002a])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440044, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c, 0xc000c])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc, 0xcc])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4004c, 0x4000c])
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x37007f, 0x17003f])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x724dc01f, 0x562d1c94, 0x45a51591, 0x5b5d6d15, 0x325c857])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb788c581, 0x78f1c785, 0xf1e3c])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc49b801f, 0x6368e451, 0x6962b215, 0x45426cd1, 0xd755aabb, 0x955728b0, 0x49724aea, 0x1])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000, 0xf000])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000, 0x5000])
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000, 0x3000])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7000, 0x1000])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7070, 0x1030])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f000, 0xf000f000])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005000, 0x50005000])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003000, 0x30003000])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10007000, 0x10001000])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20202020, 0x20202020])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x200020, 0x200020])
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020, 0x2020])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x202020, 0x20])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10101010, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10303030, 0x10101030])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a0, 0xa0a0a0a0])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a0, 0xa000a0])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0, 0xa0a0])
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10307070, 0x10101030])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3104c01f, 0x33112c43, 0x632152c5, 0x88421928, 0x68856213, 0x56894221, 0x2968a422, 0x940b8c2e, 0x54606541, 0x24])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1a202e01, 0x64ec7338, 0x4383c0e0, 0x3a1d0e87, 0xa1d0e874, 0x1d0e8743, 0x3a])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc209801f, 0x3189620c, 0xc8aa5913, 0x423c9468, 0x15922720, 0x14258b4a, 0xe909aad3, 0x20227cb4, 0x4c48a017, 0x1442e584, 0x328045a9, 0x8b82190, 0x84330656, 0x50547])
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x837001f, 0x847083b, 0x946084b, 0xa36094a, 0xb470a3a, 0x105a1056, 0x115a1142, 0x14561356, 0x1856145a, 0x1a5a1956, 0x2252223a, 0x235d2345, 0x2b4a2846, 0x5a44505d, 0xaa5c714c])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xca706401, 0x6cd4744, 0xa00789e, 0x70986248, 0xa06719c2, 0x290a4290, 0xa4690a4, 0xc2b0a86a, 0xb0ac2b0a, 0x2b0ac2])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x837001f, 0x1847103b, 0x2946204b, 0x3a36314a, 0x4b47423a, 0x585a5056, 0x695a6142, 0x7c567356, 0x8856845a, 0x9a5a9156, 0x903a5036, 0xaa52a23a, 0x7b55b345, 0xc046bb5d, 0xcb4a5946, 0x983b6837, 0xc84ba047, 0xb0457035, 0xd05d7855, 0xe14cda44, 0xea5cd844, 0xd834])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaaaaaaaa])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020202, 0x2020202])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020a, 0x2000a])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2222, 0x2222])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x222222, 0x20022])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x222a, 0x2a])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222a, 0x2002a])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8221001f, 0xf0a46113, 0x3c2a1852, 0x390c6215, 0x4c32186, 0x16183e3, 0x45788a91, 0x125e24a4, 0xc55489a9, 0x2993e2cb, 0xa26d24ca, 0x249e3936, 0x888a4a4f, 0xe9a43505, 0x2])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8a006401, 0x74ccc728, 0xa0074d6, 0x70986248, 0x9c2709c2, 0x281a0271, 0xa4290a4, 0xc2a1a469, 0xb0ac2b0a, 0x2b0ac2])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8221001f, 0xf1a46213, 0x3caa1912, 0x393c6265, 0x4d321a2, 0x16583ea, 0xd54942f3, 0x3e5272bc, 0xd1d4a12f, 0xf495258b, 0x7cd4ca72, 0x195545a2, 0x69328f9f, 0x915f51b, 0xcc9388e6, 0x70a7d943, 0x1d252d48, 0x12ea8c53, 0x50e6a1b1, 0x903a9a72, 0x1c])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11333333, 0x11131133])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x404444c, 0x404040c])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x507070f, 0x507050f])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15007700, 0x15001500])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff0000])
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x15170000])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15370000, 0x15170000])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3300, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7700, 0x1500])
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x777f, 0x153f])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1517153f])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4444, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c, 0xc0c])
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x444c, 0x40c])
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1537777f, 0x1517153f])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4c0003f, 0x81b002, 0x3b00208c, 0x210c008, 0x6c0084b0, 0x9230021, 0x70024bc0, 0x24ec0093, 0xc0094300, 0x94b00251, 0x253c00, 0x56c00957, 0xa3b002, 0x4b00290c, 0x295800a, 0x6c00a5a0, 0xb470029, 0x7002d3c0, 0x315c00b5, 0x400c5b00, 0x3200407, 0x40f801, 0x11c01046, 0x104a004, 0x56004148, 0x415c010, 0x780105a0, 0x105f0041, 0xa0041980, 0x44c80106, 0x80114a00, 0x16a00454, 0x48c801, 0x91c0123e, 0x1257004, 0x6600497c, 0x499c012, 0x2c0126a0, 0x1353004d, 0x6004d6c0, 0x4da80136, 0xc0136b00, 0x45f00515, 0x519c01, 0x5ac01567, 0x1832005, 0x460060f8, 0x6128018, 0x58018520, 0x18570061, 0xe0061680, 0x617c0185, 0x80186600, 0xa320061a, 0x68f801, 0x9a801a66, 0x1b66006, 0x57006da8, 0x717c01c, 0x9c01c670, 0x1d6b0075, 0xe0080980, 0x81180202, 0x80204a00])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5600814, 0x816802, 0x1980205e, 0x206a008, 0x57008da8, 0x917c024, 0x9c024670, 0x256b0095, 0xe00a0980, 0xa0f80282, 0x80285200, 0x85a00a15, 0xa17802, 0x1a802866, 0x295200a, 0x3f00a5a8, 0xa95c02a, 0x9c02a5f0, 0x2b5300a9, 0x600ad6c0, 0xada802b6, 0xc02b6b00, 0xd6b00b59, 0xc07402, 0xb803026, 0x303e00c, 0x4500c110, 0xc118030, 0x34030470, 0x306600c1, 0xf00c1a80, 0xc91c0323, 0xc0325700, 0x34b00c99, 0xcd9803, 0xdac0336a, 0x345700c, 0x6700d19c, 0xe098035, 0xf80382e0, 0x384600e0, 0xa00e1980, 0xe5a80386, 0xc03a3f00, 0xa6700e91, 0xed2c03, 0xda803b66, 0x3b6b00e, 0x2600f19c, 0x100b8040, 0x180403e0, 0x40560101, 0xf0101780, 0x91c0423, 0xc0425701, 0x34b01097, 0x10d4c04, 0x15c0435b, 0x445f011, 0x3d012064, 0x12518049, 0x480494a0, 0x49560125, 0xa01255c0])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x25780495, 0x80495f01, 0x96701259, 0x125a804, 0xda804b52, 0x4c57012, 0x6701317c, 0x1359c04c, 0xa404d6b0, 0x52460140, 0x20149280, 0x49580525, 0x80525a01, 0x26601497, 0x149a805, 0x15c0536a, 0x545f015, 0x6701519c, 0x155ac055, 0xe4058410, 0x59530164, 0x601656c0, 0x65a80596, 0x40596b01, 0xa6601690, 0x169a805, 0x14805b56, 0x5c53017, 0x5a017158, 0x1716c05c, 0x9805c5e0, 0x5c6a0171, 0xb01759c0, 0x806405d6, 0x80613e01, 0x15601854, 0x1856806, 0x5980615e, 0x616a018, 0x6a018998, 0x18d4c062, 0x980635b0, 0x636a018d, 0x7018dac0, 0x95ac0656, 0x40681901, 0x92e01a4b, 0x1a4f806, 0x51406944, 0x694601a, 0x4d01a51c, 0x1a574069, 0x980695e0, 0x696701a5, 0x501a5a80, 0xa95806a5, 0xc06a5701, 0xb4b01a99, 0x1ad9806, 0xdac06b6a, 0x6c5701a, 0x6701b19c, 0x1c14006d, 0x48070510])
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x705301c1, 0x901c1780, 0xc5380714, 0x80716601, 0x16b01c5a, 0x1c94007, 0x94807251, 0x725e01c, 0x6a01c998, 0x1cd74072, 0x98073670, 0x756a01d5, 0xe01e0640, 0xe4f80792, 0x80794601, 0x96601e55, 0x1e5a807, 0x97807a5d, 0x7a5f01e, 0x6701e998, 0x1e9a807a, 0x4c07b4b0, 0x7b6601ed, 0xb01eda80, 0xf19c07b6, 0xc0804901, 0x2490205a, 0x2099808, 0xd140826a, 0x8357020, 0x66020d9c, 0x2119c084, 0x9c0846a0, 0x88610215, 0x902218c0, 0x29840895, 0xc08b4702, 0xb6d022d3, 0x2318408, 0x1b408c63, 0x8c6f023, 0x3e024064, 0x24518091, 0x58091470, 0x91570245, 0xf0245780, 0x4d2c0915, 0xc0935302, 0x457024d6, 0x2517c09, 0x96809a52, 0x9a6a026, 0x56026da8, 0x2759c09c, 0xa409d6b0, 0xa1250280, 0xd0284a40, 0x89180a23, 0xc0a26602, 0x26a02899, 0x28da80a, 0x19c0a457, 0xa567029, 0x2502a0a4])
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2a4a40a9, 0x980aa460, 0xaa6a02a9, 0x702ada80, 0xc8dc0ac6, 0xc0b23f02, 0x82b02e08, 0x2e48c0b, 0x4ac0b927, 0xb92f02e, 0x3b02e8dc, 0x2e90c0ba, 0x2c0ba470, 0xba4f02e9, 0xf02ed1c0, 0xa40bb4, 0x40c12503, 0x2460304a, 0x309580c, 0x15c0c25e, 0xc45f031, 0x51032144, 0x3254c0c9, 0x7c0c95d0, 0xca500325, 0x20329440, 0x294c0ca5, 0x80ca5e03, 0xb66032d3, 0x331980c, 0x5980cc6a, 0xcd6a033, 0x45034124, 0x345240d1, 0x980d2490, 0xd46a0351, 0xa0355980, 0x61840d56, 0x40d96103, 0xa610365b, 0x371840d, 0x1800dc6d, 0xe061038, 0x63038188, 0x381b80e0, 0x8c0e1610, 0xe16d0385, 0x10385bc0, 0x898c0e26, 0x40e36d03, 0x84903916, 0x3a5140e, 0x9240e949, 0xeb4503a, 0x6703c578, 0x415ac105, 0x4c108520, 0xa5b0429, 0xe0441981, 0x55a81106, 0x1183c04, 0x440480f, 0x4819012, 0xe812850])
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1426a050, 0x66050d9c, 0x51598144, 0x1c151370, 0x514f0545, 0x30548ec1, 0x492c1524, 0xc1534705, 0x455054d3, 0x5715c15, 0x51815c5f, 0x1615e058, 0x5f05915c, 0x5a490164, 0x901695e0, 0x714405c4, 0x705c5181, 0xe5181745, 0xc1795e05, 0xc5f05f15, 0x6099817, 0x17c18457, 0x18467061, 0x6b06159c, 0x6315c185, 0x9c18c5f0, 0x8d670631, 0xa0635ac1, 0x55e81956, 0x819b6006, 0x540679e, 0x695d81a, 0xd3c1ab47, 0x1ac6306a, 0x7d06b1bc, 0x6f15c1b5, 0xd01bc5f0, 0xcb760720, 0x7074dd81, 0x6d3c1db4, 0xc1e34707, 0x35f078d5, 0x7915c1e, 0xd981e45f, 0x1f06c07a, 0x6c07c1b4, 0x7cd801f2, 0xe81f5760, 0xf67a07d5, 0x607e1541, 0xf9d81fd7, 0x2057d07, 0x87e0821f, 0x8959c20, 0x1102256b, 0x2503c08e, 0x670969a8, 0x9719825b, 0x3c26b470, 0x704409ad, 0x709e9982, 0xf17c27c5, 0xc27c6709, 0xd6b09f59])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa099827, 0x15c28567, 0x2945f0a5, 0x4f0a6d1c, 0xa915c29b, 0xb02a45f0, 0xad760aa1, 0xa0ab5e82, 0xd5d82ae7, 0x42b6760a, 0x7c0af5f, 0xb01f82c, 0x15c2d567, 0x2dc5f0b7, 0x670b719c, 0xb75ac2dd, 0xb02f0240, 0xf0440bc0, 0xa0bc1902, 0x2d9c30a6, 0x30c660c, 0x3470c496, 0xc4d3c31, 0x5d831455, 0x32d7a0cb, 0x760cb9e8, 0xcd9d8335, 0xf833d7d0, 0x53660d01, 0x60d559c3, 0x6da83596, 0xc35d670d, 0x5670d75a, 0xd95ac36, 0x4bc36844, 0x3783c0dc, 0x660e09a8, 0xe24bc384, 0x3c389470, 0x8a430e25, 0xe0e292c3, 0xadd83a05, 0x83b3600e, 0x37a0ecdd, 0xed9e83b, 0xde83bb76, 0x3bd760ee, 0x760f2dd8, 0xf88dc3d3, 0x7c3e3570, 0xb660f8d, 0x610359c4, 0x49984116, 0xc4136a10, 0x46710515, 0x10559c41, 0x4fc4212f, 0x42147108, 0x3310855c, 0x8958422, 0x6c4225a1, 0x24571089, 0xf10c4bc4, 0x24dc4492])
set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc4495511, 0xa541128e, 0x11411044, 0x17045b76, 0x46376118, 0x7a118de8, 0x1a1b0465, 0xf046b601, 0x8a3711c1, 0x122d1c4, 0xcd9849b6, 0x84b96612, 0xc6712eda, 0x1324bc4b, 0x4dc4d12f, 0x4d23b134, 0x76136070, 0x3c9d84eb, 0xe84f3761, 0xf57a13cd, 0x713e1f84, 0x4d1c5123, 0x451a3514, 0x4571489f, 0x14d17c53, 0x55c5412f, 0x5415f150, 0x5b15094c, 0x524bc542, 0xd456b601, 0x8a351608, 0x1649b45, 0x59e05936, 0xc59a5516, 0x45f16915, 0x16a5985a, 0x605ad67, 0x5c144170, 0x66170590, 0x729405c1, 0xd85d1761, 0xd67a1759, 0x51789a85, 0x8d9c5e35, 0x85e46617, 0xd7617a5d, 0x17c9085e, 0x9a85f258, 0x5f34717c, 0x5517cd3c, 0x7cd9c5f3, 0x545f36f1, 0xf46317d1, 0xb17d19c5, 0xd1bc5f46, 0x45fd6517, 0x1817f5f, 0x182d9860, 0xd7860d67, 0x6196c184, 0x761865b8, 0x875d861c, 0xd861d7a1, 0x1e7a1879])
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x61895d86, 0xb5f46267, 0x86307218, 0x17218c1f, 0x18c5f063, 0x5f86317d, 0x6327218c, 0x7218c9f8, 0x8d1f4633, 0x54639551, 0x445718f1, 0x619117c6, 0xa0a065a6, 0x6726a19, 0x36719cd1, 0x19d19867, 0xd1c67a58, 0x67b4f19e, 0x761a49b8, 0xa55d8694, 0xd86957a1, 0x967a1a59, 0x61a75d86, 0x95f469e7, 0x86a8701a, 0x87e1aa1c, 0x1aa5c86a, 0x9c86a97e, 0x6aa7e1aa, 0x551ab1f4, 0xb25d86b4, 0x706cd7a1, 0xd57a1b45, 0x61bb5886, 0xd1586f26, 0xc6f5671b, 0x4521bd5a, 0x1c2d4070, 0x14071366, 0x722501c8, 0x691c95a0, 0xd41c074d, 0x9c754701, 0x6d6b1db5, 0xc1de1407, 0x29a87813, 0xc78c661e, 0x24b1e490, 0x1ecdd879, 0xd5c7bb76, 0x7cb5f1f2, 0x471f4db8, 0x255c809, 0x5880a332, 0xa5a2029, 0x720296c8, 0x459880c5, 0xc8136a20, 0x46b20519, 0x2085d881, 0x1d88237a, 0x82576209, 0x662095e8, 0xada8829])
set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xec83c662, 0x42542108, 0xb21098c8, 0xd9c8426, 0x48436f21, 0x1442131f, 0x21657085, 0x5b08615c, 0x86b6021a, 0x472224dc, 0x24d5888b, 0xf489b602, 0xa27c2285, 0x722a5f08, 0xc5588b03, 0x88b15a22, 0x25a22c95, 0x22cd5c8b, 0x9708c250, 0x8cb60230, 0x5c234540, 0x3c5748d1, 0x808f96c2, 0x25623ed, 0xa24095c9, 0xd5c9025, 0x90a6624, 0xa5c24918, 0x25018092, 0xdb094260, 0x95966250, 0x67256da8, 0x5e8ec95c, 0xb8980182, 0xa97c2685, 0x72704d09, 0x6d589d34, 0xa1c6c27, 0x86b2885c, 0x28ad9ca2, 0x1f0a4070, 0xa4c57291, 0x7129317c, 0x955f4a55, 0x20a6d702, 0x834429c5, 0x72a2d10a, 0x917caa45, 0xcab2532a, 0xd622ac96, 0x2b0940ab, 0x4d0acb60, 0xaea342ba, 0x602be5b0, 0xbf9e0afb, 0xf0b02542, 0x30702c48, 0xa2d2080b, 0x359cb4a6, 0xcb54572d, 0x5672d519, 0x2da18cb5, 0x58cb686b, 0xb696b2da])
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x552da960, 0xdad9cb6b, 0xc0b6b6f2, 0xaa6a2e61, 0x82ed19cb, 0x20a0bc25, 0xbe14d2f, 0x9352f918, 0x2fc178be, 0x17cbfc57, 0xc00182ff, 0x5e300578, 0x20c0c03, 0x5cc0b523, 0xc5f3031, 0xf30515cc, 0x6978c145, 0x4c2a5e30, 0x2830e54, 0x312524c4, 0x544c4b44, 0xc5250314, 0x49314970, 0x1915cc59, 0x80c645f3, 0x745731a0, 0x431d17cc, 0xa598c8b4, 0x4cb36032, 0xd6632cd8, 0x3309b0cb, 0x95ccca56, 0xcd266332, 0x2b33649c, 0x384a4cd9, 0x84cf96d3, 0x106033e9, 0xc344580d, 0x4980d116, 0x8d284034, 0x16634b1a, 0x35c1a0d3, 0x5cd9037, 0xda01f368, 0x6d3680bc, 0x68984da1, 0xb8da8263, 0xa83e36a0, 0x136a9f4d, 0xc184dab7, 0x8db06d36, 0x17d3704f, 0x370dc4dc, 0x494dd269, 0xde129378, 0x40380100, 0x86900e02, 0xa0e425c3, 0xbc683971, 0x83b0940e, 0x3190ec56, 0xecc743b, 0xa743b699, 0x3ba940ed])
set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5e0eec64, 0xef4643bb, 0x6c3bd590, 0xc0d80f00, 0x80f06783, 0x726c3d6d, 0x83dcd80f, 0xd54f767, 0xf84553e, 0x7c3e29b, 0x3f21f0fa, 0x1a8feb66, 0xd703ff, 0x6c406d11, 0xcd81032, 0xa9036784, 0x487c4109, 0xc4161710, 0x75c105a5, 0x10706c41, 0xc5441e15, 0x4201b107, 0x1b10836c, 0x9c66424, 0x664271a9, 0x2b59909d, 0x910b3664, 0x3d6843a1, 0x5454d551, 0x69b11545, 0x11887c45, 0x5c4659e, 0x4695c11a, 0xdb11b06c, 0x1c56646c, 0x6449f191, 0xa1591284, 0xf12e2364, 0x32644ba5, 0x84ce9413, 0x299133d6, 0x136b664d, 0xb6c4dd5c, 0x4fa8d937, 0x9393f360, 0x40a66502, 0x51506941, 0xe49d41b, 0x9145a645, 0x64785189, 0xa5249994, 0x21314926, 0x14fa7c53, 0x96c5451a, 0x55e9b157, 0x9e157b60, 0x5926055f, 0x58565181, 0x6897159c, 0xa1604555, 0x417c58f5, 0x65911f16, 0x719965b6, 0x16686259])
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x57c59d19, 0x5a095167, 0x15568266, 0x68c535a1, 0x5b5a315d, 0xa317d68c, 0x556924e5, 0x9b645a51, 0x45a71916, 0x75c169d6, 0x169d785a, 0x5645a919, 0x5aad796a, 0x1896ac6d, 0x6c06e5b0, 0x6e5b0589, 0xb09896c1, 0x496c36d5, 0xc45e5b11, 0x45b2d116, 0x4df16cd7, 0x96dd7c5b, 0x17c5c759, 0x5d05f173, 0x5917597c, 0x7697c5d8, 0x705da9f1, 0xdc1f176b, 0xc17717c5, 0xc15c5e6d, 0xc6055a17, 0xc9c18717, 0x18727c61, 0x87c61e1c, 0x61e5f187, 0x1998b468, 0x8dc55631, 0x7c63a1c1, 0x5c9918ea, 0x459aa506, 0xe35966ad, 0xc67a4d99, 0x11a19f17, 0xda313668, 0xa4f69291, 0x6a116da4, 0x16db4853, 0xb49536d2, 0x526d2915, 0xd295db4a, 0x7db4a5e6, 0x536c6d29, 0xe6d4db9b, 0xc0cdb6b6, 0xdb703b6d, 0x23f6dc8d, 0x7061b1b7, 0xd81c2c54, 0xc5e78716, 0x7071a971, 0x4ad79ce0, 0xedd70337, 0x713375c0, 0xb75c4ddd])
set_option maxRecDepth 10000 in
def packedNum_160 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc4fdd713, 0xddb34775, 0xc5576cd3, 0x770581db, 0x8d9dc360, 0xe6a3a79a, 0x5b7a214d, 0xa254de88, 0xc1e895b7, 0x117c7a80, 0xc7c65f1f, 0x8dc1f1a7, 0x5f2a697c, 0x27c7cc49, 0x7e08d1f4, 0xd1200254, 0x3236c8c6, 0x6c8cf152, 0xe4982391, 0x123a2608, 0xd4648f0d, 0x48f71b23, 0x893a5103, 0x252a5e94, 0x81895d1a, 0x9725925c, 0x1a25d040, 0x61030975, 0x2])
set_option maxRecDepth 10000 in
def packedNum_161 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_147, packedNum_148, packedNum_149, packedNum_150, packedNum_151, packedNum_152, packedNum_153, packedNum_154, packedNum_155, packedNum_156, packedNum_157, packedNum_158, packedNum_159, packedNum_160])
set_option maxRecDepth 10000 in
def packedNum_162 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1700001, 0x36407660, 0x68171304, 0x4225d06f, 0x2ed80a65, 0xad80d360, 0xd5103703, 0x21347c47, 0x1756c54e, 0xab74641b, 0x544721d1, 0x4c7d981e, 0x4884d20e, 0x91db22e6, 0x21926298, 0xe22a168a, 0x12dd5cae, 0x2f500bd0, 0xf70cbd42, 0xd04be832, 0x4bf832f, 0xc081301, 0xc0c53030, 0x24930804, 0x431208c, 0x63180cc5, 0x32110c6c, 0x2b14c946, 0x30ccc033, 0x10cd8333, 0x8cf41339, 0xd00133e0, 0x14334110, 0x8634808d, 0x235004d2, 0x36334d45, 0x7424dc04, 0x100df443, 0xe04238, 0x4e0c0383, 0xe1003830, 0x10238400, 0x8138610e, 0x138b08e2, 0x38e18e34, 0x9600e502, 0x808e5823, 0x24e68339, 0xce98739d, 0xec073ad0, 0xe813b70c, 0x13bb14e, 0x43c100f0, 0x3c500f04, 0xc510f140, 0xd00f2443, 0x18f3423c, 0xcf5453cf, 0xf7463da0, 0x9433e308, 0x23e810f, 0x13ee04fb, 0x3f004fbc, 0xf414fc43])
set_option maxRecDepth 10000 in
def packedNum_163 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x900fe403, 0xcfe413f, 0xff453fa, 0x1804021, 0x20240609, 0x4740a0d0, 0x34140103, 0x41709050, 0x19110640, 0x30107464, 0x108ca42, 0x10b4242d, 0xbc142f0, 0xd4143015, 0x85436110, 0x443f0d0e, 0x44605108, 0x4b1511c4, 0x10d14014, 0xd150145, 0xd1601455, 0x17004590, 0x74345c05, 0x40460051, 0x54610d18, 0x46909190, 0x6c091ac1, 0x2051b844, 0x11cc247, 0x11d42475, 0x1dc64770, 0xf8247d05, 0x80480091, 0x14820920, 0x48501210, 0x87092142, 0xf1122464, 0x924c248, 0x125c0495, 0x25c44970, 0x70349b05, 0xc449f012, 0x4a30927, 0x4b519295, 0xbc112ec1, 0x33130034, 0x1d33c64c, 0x537154d5, 0x3d824f11, 0xe004f801, 0x404f8053, 0x44f9093e, 0x4ff1d3ec, 0x6094180, 0x11542095, 0x3d458551, 0x14a8351b, 0x4b4052d0, 0xbc252d09, 0x80531054, 0x4532054c, 0x537094cc, 0x3c094e43, 0x2014f845])
set_option maxRecDepth 10000 in
def packedNum_164 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5508354, 0x15180545, 0x51805460, 0x30354619, 0x4054f095, 0x15510954, 0x5540554c, 0x56095541, 0xa0156025, 0x1568055, 0x9568255a, 0x578055c0, 0x84155e0d, 0xc1562055, 0x5640158, 0x56401590, 0x641d5900, 0xf015ac45, 0xd5bc556, 0x55dc0574, 0x5e075770, 0x10157f15, 0x81585056, 0x15870d61, 0x58b05628, 0x8e196302, 0x60565025, 0x965c459, 0x1674659b, 0x68c25a30, 0x9835a505, 0x405a9016, 0x25a9056a, 0x5ac096a8, 0xb8056b8a, 0xc0d6e435, 0x116fc35b, 0x971805c2, 0x72035c60, 0x3805cb0d, 0x805ce117, 0x25d20174, 0x5d405748, 0xd6057541, 0x80575c15, 0x576415d, 0x576c05da, 0x77015db0, 0x7425dd01, 0x15df057, 0x5e10178, 0x5e101784, 0xe2097841, 0x40579005, 0x1179425e, 0x17ac05e7, 0x7ac25eb0, 0xbc25ed09, 0x405f1017, 0x35f10d7c, 0x5f7017d0, 0xf80d7dc1, 0xc097ec15, 0x17f825f])
set_option maxRecDepth 10000 in
def packedNum_165 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x58002600, 0x80c16020, 0x14060405, 0x40605018, 0x16050d81, 0x6091d820, 0x15018405, 0x60185416, 0x1858061, 0x18581616, 0x85c06170, 0x74361719, 0x620018, 0x6203188, 0x62c018b0, 0x2d058b01, 0x118b826, 0x98d0063, 0x18d81634, 0x8dc46370, 0xf0163b05, 0x8463d058, 0x26420d8f, 0x64709914, 0x4d1d9244, 0x60995026, 0x5960565, 0x1978165d, 0x98c265f1, 0xac866519, 0x42673199, 0x267b099e, 0x67f099f4, 0x820da041, 0x709a1426, 0xda24068, 0x1a302689, 0xa48168e1, 0x6c169321, 0xc269c0da, 0x6a109a7, 0x6a311a8c, 0xac15a9c5, 0x721ac466, 0x15afc06b, 0x1b1036bf, 0xb1c56c70, 0x3056cc01, 0x406d101b, 0x46d105b4, 0x6d605b48, 0xd715b5c0, 0x201b7066, 0x15b8876e, 0x1bb856e9, 0xbcc86f30, 0xec96fb01, 0x870401b, 0x70c09c1, 0x70e01c38, 0x1001c382, 0xdc4007, 0x1c4c071, 0x1c4c0713])
set_option maxRecDepth 10000 in
def packedNum_166 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc4c17130, 0x50071401, 0x4171405c, 0x71601c5, 0x71601c58, 0x1601c580, 0x601c5807, 0x1c58071, 0x5c580716, 0xc5c27160, 0x6c071909, 0x4071b09c, 0x271d0dc7, 0x72209c80, 0x2701c903, 0x701c9c07, 0x1c9c072, 0x1c9c0727, 0xc9c07270, 0x9c072701, 0x72705c, 0x372801ca, 0x72b01ca0, 0x2d05cac2, 0xe05cb807, 0x1cbc272, 0x1cc40731, 0xcc407310, 0xc8073105, 0x8173201c, 0x173309cc, 0x73609cd4, 0x3a05ce02, 0xb05cec07, 0x1cf0073, 0x1cf0373c, 0xcfc273f0, 0x1007410d, 0xc07440dd, 0x174701d1, 0x74809d1c, 0x4c01d282, 0xd19d3017, 0xdd4c074, 0x9d586753, 0xd78175c0, 0x8c075f11, 0x176305d, 0x276505d9, 0x76801d98, 0x6801da00, 0x801da007, 0x1da0076, 0x5da00768, 0xda407680, 0xa4276901, 0x76b05d, 0x176c05db, 0x76e01db4, 0x6e05db80, 0x1dbc17, 0x1dc0277, 0x1dc82772, 0xdd037740])
set_option maxRecDepth 10000 in
def packedNum_167 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xdc077701, 0x4077709d, 0x77901de, 0x77905de4, 0x7a01de80, 0xa01de807, 0x1de8077, 0x1de8077a, 0xde8077a0, 0xe8077a01, 0x8077a01d, 0x77a01de, 0x77a05de8, 0x7d09dec2, 0x1dfc17, 0x5e00078, 0x1e041780, 0xe0807820, 0x8078201, 0x8178201e, 0x78305e0, 0x78401e10, 0x8401e100, 0x401e1007, 0x1e10078, 0x9e101784, 0xe1c07850, 0x20078705, 0x178801e, 0x178909e2, 0x78c05e2c, 0x8e01e341, 0xe01e3807, 0x1e38178, 0x1e3c178f, 0xe4007900, 0x40079001, 0x79001e, 0x179005e4, 0x79201e44, 0x9209e480, 0x409e5007, 0x1e58079, 0x5e580796, 0xe5c07960, 0x5c079701, 0x279705e, 0x79a01e6, 0x79a05e68, 0x9b09e6c0, 0x9e7437, 0x5e8817a, 0x5e9007a3, 0xe9407a40, 0xa007a50d, 0x807a809e, 0x7aa01ea, 0x7aa05ea8, 0xab01eac0, 0xc01eac17, 0x1eb007a, 0x1eb007ac, 0xeb007ac0, 0xb407ac05])
set_option maxRecDepth 10000 in
def packedNum_168 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x407ad01e, 0x17ad01eb, 0x7ae11eb4, 0xb201ec80, 0x405ec827, 0x1ed417b, 0x5ed807b6, 0xedc07b60, 0xdc27b701, 0x37b90de, 0x7bf01ef, 0x7bf01efc, 0xc005efc1, 0x101f0407, 0x1f0407c, 0x5f0407c1, 0xf0827c10, 0x1407c405, 0xc17c509f, 0x27c809f1, 0x7cc05f28, 0xd011f343, 0x615f5027, 0x19f6c27d, 0x5f8c07dd, 0xf9107e30, 0xe047f411, 0xc37fc0df, 0x180205ff, 0x8040200c, 0x5060101, 0x61201808, 0xa028080, 0x2030280a, 0x38280e0, 0x44181006, 0x28120a0, 0x38161205, 0x81d06068, 0x20020782, 0x20a08028, 0xe090382, 0x20a81827, 0xac182b0, 0xb0082c02, 0x82c020, 0x82c020b, 0x82c020b0, 0x2c020b00, 0xd020b018, 0x20b4082, 0x20b4082d, 0xb4082d0, 0xb8082d06, 0x8082e020, 0x382e020b, 0x8310e0b8, 0x350a0d01, 0x80a0dc18, 0x20e8083, 0x60e8183a, 0xf0183b0, 0xf4083d02, 0x8083d060])
set_option maxRecDepth 10000 in
def packedNum_169 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x83e0e0f, 0x84102104, 0x41021040, 0x10210408, 0x2104084, 0x21041841, 0x10808420, 0x8084202, 0x80842021, 0x18420210, 0x84302108, 0x440210c1, 0x40211008, 0xa110084, 0x21180844, 0x11808460, 0x18084602, 0x81846021, 0x18470611, 0x84906120, 0x4b021281, 0xc0212c18, 0x2130184, 0x2134184d, 0x138084e0, 0x40084e0a, 0x2850021, 0x8520614, 0x8530214c, 0x540214c1, 0x40615008, 0x2154285, 0x215c0857, 0x15c18570, 0x60085802, 0x858021, 0x8580216, 0x85802160, 0x58021600, 0x80216008, 0x2160085, 0x21600858, 0x16008580, 0x8828582a, 0x1864021, 0x58650619, 0x86b06198, 0x6c021b00, 0xc021b008, 0x21b0086, 0x21b0086c, 0x1b0086c0, 0xb0086c02, 0x86c021, 0x86c021b, 0x86c021b0, 0x6c021b00, 0xc061b008, 0x61b4086, 0x61b8086d, 0x1bc086e0, 0xbc286f02, 0xc08710a1, 0x873061c])
set_option maxRecDepth 10000 in
def packedNum_170 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x874021d0, 0x74021d00, 0x4021d008, 0xe1d0187, 0x21e04875, 0x1f0087c0, 0xf0087c02, 0x187c021, 0x87d021f, 0x87d021f4, 0x7d021f40, 0xd021f408, 0x61f4087, 0x61f8087d, 0x1fc187e0, 0x88002, 0x880022, 0x88800620, 0x88902204, 0x89022240, 0x90222408, 0x2224088, 0x62242889, 0x230488b0, 0x44089006, 0x40891022, 0x8910224, 0x89102244, 0x91062440, 0x30224818, 0x224c289, 0x22540895, 0x25408950, 0x54089502, 0x40895022, 0x8950a25, 0x8970625c, 0x98162600, 0xd0227408, 0x6274289, 0x2280089f, 0x28008a00, 0x8008a002, 0x8a0022, 0x8a00228, 0x8a002280, 0xa0022800, 0x10a28018, 0x1e28c18a, 0x22ac48a4, 0x2bc18af0, 0xc018b002, 0x418b1022, 0x8b20a2c, 0x8b4022d0, 0xb6062d02, 0x9022dc28, 0x22e408b, 0x22e408b9, 0x2e408b90, 0xe408b902, 0x408b9022, 0x8b9022e, 0x8b9022e4])
set_option maxRecDepth 10000 in
def packedNum_171 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xba022e41, 0xa022e808, 0x22e808b, 0x22e808ba, 0x2e808ba0, 0xe808ba02, 0x808ba022, 0x8ba022e, 0x8ba022e8, 0xba022e80, 0xa022e808, 0x22e808b, 0x22e808ba, 0x2e808ba0, 0xe808ba02, 0x808ba022, 0x8ba022e, 0x8ba022e8, 0xba022e80, 0xa022e808, 0x22e808b, 0x62e808ba, 0x2ec08ba0, 0xec08bb02, 0xc08bb022, 0x8bb022e, 0x8bb022ec, 0xbb022ec0, 0xb022ec08, 0x22ec08b, 0x22ec08bb, 0x2ec08bb0, 0xec08bb02, 0xc08bb022, 0x8bb022e, 0x8bb022ec, 0xbb022ec0, 0xb022ec08, 0x22ec08b, 0x22ec08bb, 0x2ec08bb0, 0xec08bb02, 0xc08bb022, 0x8bb022e, 0x8bb022ec, 0xbb022ec0, 0xb022ec08, 0x22ec08b, 0x22ec08bb, 0x2ec08bb0, 0xec08bb02, 0xc08bb022, 0x8bb022e, 0x8bb022ec, 0xbb022ec0, 0xb062ec08, 0x22f018b, 0x62f408bd, 0x2f818bd0, 0xfc08bf02, 0xc08bf022, 0x8bf022f, 0x8bf022fc, 0xbf022fc0])
set_option maxRecDepth 10000 in
def packedNum_172 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1022fc28, 0x630418c, 0x230c28c2, 0x31418c50, 0x1838c602, 0xc18c90a3, 0x8cc0632, 0x8cd02334, 0xcd023340, 0xd0233408, 0x633418c, 0x233c08ce, 0x33c18cf0, 0x4008d002, 0x8d0023, 0x8d00234, 0x8d002340, 0xd0023400, 0x234008, 0x234008d, 0x234008d0, 0x34008d00, 0x4008d002, 0x8d0023, 0x8d00234, 0x8d002340, 0xd0023400, 0x10234018, 0x634418d, 0x234c18d2, 0x35018d40, 0x5408d502, 0x408d5023, 0x18d50235, 0x8d602354, 0xd6023580, 0x60235808, 0x235808d, 0x235808d6, 0x35808d60, 0x6028d60a, 0x808da023, 0x8da0236, 0x8da02368, 0xda023680, 0xb0236818, 0x236c08d, 0x236c08db, 0x36c18db0, 0x7008dc02, 0x8dc023, 0x8dc0237, 0x8dc02370, 0xdc023700, 0xc0237008, 0x237008d, 0x237008dc, 0x37008dc0, 0x7008dc02, 0x8dc023, 0x8dc0237, 0x8dc02370, 0xdc023700, 0xc0237008])
set_option maxRecDepth 10000 in
def packedNum_173 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8d])
set_option maxRecDepth 10000 in
def packedNum_174 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_162, packedNum_163, packedNum_164, packedNum_165, packedNum_166, packedNum_167, packedNum_168, packedNum_169, packedNum_170, packedNum_171, packedNum_172, packedNum_173])
set_option maxRecDepth 10000 in
def packedNum_175 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4c0003f, 0x101b002, 0x3b00608c, 0xa10c020, 0x6c0304b0, 0x412300e1, 0x70124bc0, 0x64ec0513, 0xc0614301, 0x14b01a51, 0x1e53c07, 0x56c08157, 0x923b022, 0x4b02690c, 0x2a9580a2, 0x6c0b25a0, 0xc34702e9, 0x7032d3c0, 0x715c0d35, 0x40e45b03, 0x3203a07, 0x3e0f80f, 0x11c10046, 0x1104a042, 0x56046148, 0x4a15c120, 0x781305a0, 0x405f04e1, 0xa0521981, 0xa4a81506, 0x81593203, 0x95205852, 0x5c5a816, 0x8f817a32, 0x18a47060, 0x5f06495c, 0x6899819a, 0xa81aa670, 0xbb4b06c9, 0xb070d4c1, 0x4d981cb5, 0xc1db6a07, 0xc57078da, 0x7d17c1e, 0x59c1fc67, 0x20d6b081, 0x3203a074, 0x860f8210, 0x28220460, 0x305208a1, 0x708e1582, 0x21682405, 0xc2505e09, 0x6609617, 0x9a1a826, 0x8c80e922, 0x27a3e09c, 0x6a0a0998, 0xa4d9828a, 0x5c29b6a0, 0xac5f0a91, 0x70ad19c2, 0x15ac2bd6, 0x80f0220b])
set_option maxRecDepth 10000 in
def packedNum_176 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2a0b209, 0xb40b821, 0x1282d846, 0x2e8520b8, 0x5a0bc158, 0xc01782f8, 0xa8308660, 0x59220c41, 0x70c6da81, 0xb17c3245, 0xc334670c, 0x56b0cf59, 0x4408834, 0xa834826, 0x3502e08a, 0x3e0b80c8, 0xd8148358, 0x68368560, 0x785e0dc1, 0xa0e01983, 0x84883886, 0x83915205, 0x23f0e65a, 0xea95c3a, 0x99c3b25f, 0x3c3530ee, 0x660f2d6c, 0xf6da83d3, 0x9c3e36b0, 0xf56b0fb5, 0x20fe0743, 0x981182, 0x82302a10, 0x8321020b, 0x1040f82e, 0x11441844, 0x42846108, 0x4a10c11c, 0xe134360, 0xa8440661, 0x69221121, 0xa0e45281, 0x48fc3f95, 0xc45a4711, 0xa6711895, 0x11cd2c46, 0xda847b66, 0x48b6b120, 0x6712515c, 0x2959c49c, 0x883f81d1, 0xa82604c0, 0xe0920a84, 0xe0c84b02, 0x84b83e0b, 0x4a13011, 0x13219837, 0x5484d06a, 0x4d96a0fe, 0x471388fc, 0x3c99c4ea, 0x984fb4b1, 0xb6a140d, 0x7144dac5])
set_option maxRecDepth 10000 in
def packedNum_177 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x408851c6, 0x85202605, 0x82e09a0a, 0xc40c852, 0x1185303e, 0x3884a14e, 0x56112148, 0x34168540, 0x885485e1, 0x994a05c4, 0xf1365683, 0x691c5523, 0xc5625715, 0x34b15a97, 0x15ed4c57, 0x15c5835b, 0x5945f163, 0x1903c044, 0x5e084598, 0xf4270290, 0xa9461684, 0x216c5285, 0x5585b95, 0x85c95717, 0x95e17456, 0x17857c5d, 0x59c5e966, 0x5f96a17c, 0x521688f4, 0x82da8603, 0x7c614571, 0x24671871, 0xb18b59c6, 0x446356, 0x42781906, 0x82908408, 0xe812c63, 0x16c45053, 0x5506b138, 0x3d1684c4, 0x909185a2, 0x4864a4a1, 0x5a561949, 0xe1989686, 0xc99866a5, 0x867a6a19, 0xc571a0da, 0x1a517c68, 0x59c69c67, 0x6ad6b1a9, 0x4106204c, 0x8a1246b0, 0x6c458530, 0x586b13a1, 0x31ae4e45, 0x256c6c15, 0x86d1661b, 0x16b1b65a, 0x1ba9046e, 0x99864a49, 0x6fa6a1bc, 0x561aed38, 0xc3148703, 0x58714531])
set_option maxRecDepth 10000 in
def packedNum_178 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x245a1c71, 0xe1cb16c7, 0xf1987345, 0xc7446a1c, 0x56b1d359, 0x4404475, 0x4c875819, 0x7613e16c, 0x521ae514, 0xdc558769, 0x787795a1, 0x89661e05, 0x51e45a87, 0x69986ba4, 0xc7a26a1e, 0x35b1ead4, 0x1eed987b, 0xdac7c36a, 0x7d5671f2, 0x111f75ac, 0xf8064118, 0xb87e92d1, 0xb9321fc4, 0x41fe4f85, 0x25148014, 0xc8114620, 0x94a20651, 0x20853476, 0x5788295d, 0x8396620c, 0x6a21059c, 0xb091c849, 0x58852551, 0x62572169, 0xd1fa9688, 0xa99c82a5, 0x88734b21, 0x36a21ed9, 0x222dac88, 0x19c89457, 0x8a567227, 0x3b06404c, 0x1810c3a8, 0x448a8501, 0xb85222c1, 0x923014c8, 0x21782485, 0x45606b23, 0x94221450, 0x21850c85, 0x5388d149, 0x8315d236, 0x66236578, 0x3a5a88e1, 0x408f16b2, 0x25123e9, 0x92429489, 0x49786625, 0x891a6624, 0xb552489a, 0x24ad7471, 0x17493367, 0x8d45e1fd, 0x6a24f598])
set_option maxRecDepth 10000 in
def packedNum_179 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4c044945, 0xb4948190, 0x512e1fa4, 0xe1744c89, 0x85189593, 0x47794a25, 0x95623455, 0x25c59896, 0x91c9796a, 0x7ea521b2, 0x5d234954, 0x62978982, 0x989925f2, 0xa2672669, 0xb26a9a89, 0xed4c9b34, 0x89c36626, 0x36b272da, 0x27719c9d, 0xec19813, 0x230410ec, 0x6b278124, 0x5a514568, 0x448d9462, 0xd95620a5, 0xa2605648, 0x456c9895, 0x49e96b26, 0x24919490, 0x27e9989f, 0xd14a026a, 0x7334d282, 0x67284d5c, 0xb174a1b, 0x989545e2, 0x2c672891, 0x728d1a8a, 0x8044a3d6, 0x41a81306, 0x83b0a006, 0x11a10c3b, 0x1844f04b, 0xa4863290, 0x3609a1a4, 0xe64e86d1, 0x18869431, 0x994a2385, 0x926852c9, 0x6984a515, 0xc67a6929, 0xb4f298d1, 0x1ced94a6, 0x184a736d, 0xa846329f, 0x6924f194, 0xa31b4a34, 0xb8a946f2, 0x50112955, 0x12a60641, 0x20a41b02, 0x85f9320a, 0x9462a84f, 0x2ac51caa, 0x5487914a])
set_option maxRecDepth 10000 in
def packedNum_180 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xab956212, 0x5a2b055c, 0xb2578979, 0x94ad15f2, 0xda462945, 0xa1b891c6, 0xa9587a24, 0x88f25723, 0xa5f26a96, 0x2949949e, 0xd4cadb4b, 0xaeb5b2b8, 0x5f2bd15c, 0x6e04cafc, 0x4c2e0210, 0xf85b11c1, 0x115c1ac4, 0x24b45b12, 0xc8715319, 0x96b26c56, 0x2c0948ad, 0x9a8b0a5a, 0xb1b6a2c4, 0x672c9158, 0xcd5acb2d, 0x841c0132, 0x38290ba0, 0xb0f012cb, 0xe4845786, 0x4b412516, 0x12d2d24a, 0x1804c465, 0x56c7a94b, 0xae16b26e, 0x462d48f4, 0xc0928b5a, 0x9cb62662, 0x726a2da9, 0xa2d4d68b, 0x115cb7b6, 0xcb8c672e, 0x8132e559, 0xbe0841c, 0x12cb9829, 0x5806b0f2, 0x25174484, 0xea4a4ba1, 0x2c6612d2, 0xe96b1ec5, 0x62d48f4a, 0x2928bb24, 0x8bba662c, 0x3522f09a, 0x2f2da8b5, 0x4cbd467, 0x2901b074, 0x330f40ac, 0x400ec478, 0xac6f1271, 0x79331ee4, 0xb2464dc8, 0xe4fc9c13, 0xcbda3727, 0x8132f88f])
set_option maxRecDepth 10000 in
def packedNum_181 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa606c1d, 0xacbe823, 0x3d83b2fc, 0x4b12010c, 0xfe48c508, 0xacc01272, 0x112f3024, 0xb1be4dcc, 0x50c7c13, 0xc9214722, 0x14f27252, 0x3068dca0, 0x90cc223b, 0xc324730a, 0x4f30e92c, 0x12d1cc42, 0x4cc534f3, 0x10210780, 0x13160a43, 0x812c3183, 0xc488530f, 0x92114416, 0x3184945f, 0x4b4c6929, 0x6093119e, 0x4b1a04f4, 0x2254c7c9, 0x189d15b2, 0x124a31c9, 0x62dc948b, 0x968c7a5, 0x8c825e2f, 0xb522c6d2, 0x2f2d68b7, 0x17cc8c57, 0x1e813325, 0x230a806c, 0x2410c320, 0x64c98511, 0x886b0dc1, 0xf18448c5, 0x4d46892, 0xc891431c, 0x15128453, 0x32a54cca, 0x56471955, 0xcb15d1de, 0x6732e57c, 0xbc5aca61, 0xcb22392, 0xc2502e09, 0x2332944c, 0x694ccd25, 0x8b0a5933, 0xa6633897, 0x3129a8bd, 0xd38c8a6b, 0xceb5e33a, 0x6633cd98, 0x411a8cfc, 0xa8d0d663, 0xf0133455, 0x30aa06c1, 0x81043282])
set_option maxRecDepth 10000 in
def packedNum_182 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcd18490d, 0x9231641a, 0x1a44bc61, 0x51476941, 0xd2949348, 0x671cc534, 0xbe5aca69, 0x24b02412, 0xe26634c9, 0xb3149a8b, 0xad18c926, 0x8ceb5633, 0x46a34f19, 0x353598d4, 0x4cd556a, 0x2b01b07e, 0x430cc08c, 0x4612c498, 0xa4d58611, 0x21230e21, 0x31a64bc6, 0xc51c8994, 0xc9d94b24, 0x16128653, 0x1ce594d6, 0x5b479169, 0xb8a4335a, 0x612f492c, 0xc49a4d72, 0x84cf3462, 0xc6535f1, 0xd3511a4d, 0x4cd846, 0xc2b81b08, 0x83b0ce08, 0x12810c3e, 0x184d8860, 0xd9862364, 0x6936818c, 0x6a1b84d0, 0xbc629233, 0x49371a84, 0x31f44ec7, 0xe53c8a14, 0xcdb16128, 0x96536e58, 0x25e5a493, 0x5bcdc16d, 0xb2a3b372, 0x612e490c, 0x7698cdd2, 0x14bc2693, 0x4b4d33ed, 0xd342d94d, 0xb164de36, 0xcded6e37, 0x1b08204, 0xd008c2c, 0x1043f03b, 0xdf049112, 0x2f18c48c, 0xd44dc6a9, 0x47d93b1, 0xf9452125])
set_option maxRecDepth 10000 in
def packedNum_183 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd380524d, 0xc8eca314, 0x4b72412c, 0x34538292, 0x350d34e1, 0xd74d0355, 0xdec65354, 0x5e37b594, 0x8959ce19, 0x48e2d6b3, 0x3a5338c1, 0x639096ce, 0x41b8e486, 0xe5d6a39, 0x83c3980f, 0x39c110e6, 0x140e7864, 0xe48463a0, 0x6a3a20e8, 0xa6d9ce92, 0x98ea4663, 0x50463ab5, 0x73ac4dce, 0x53ceb94, 0xceca3b3b, 0xa4b3b490, 0x3b8d1ced, 0x154eeb4f, 0xefc573bd, 0x463c117c, 0xc4578f09, 0x7cf1c573, 0x885e3c91, 0xe3ca490e, 0x50f315, 0xe30463a, 0x1443ce49, 0x3d2518f4, 0x518f5457, 0xf615e3d6, 0x5f3db15c, 0xde998f74, 0x7cf84573, 0x94673e31, 0xb3e759cf, 0xb15cfa56, 0xcfb45f3e, 0x5673ef19, 0x3f35acfc, 0x5a8eb076, 0xfdd7a3f5, 0x603ae1d8, 0xfb9e8fe3, 0xd8ff0543, 0xfd763b01, 0xf400d1cf, 0x518d00b4, 0x501c6f40, 0xc574095f, 0x40d17d02, 0xd0ec876, 0xe385640e, 0x763b41d8, 0x90159043])
set_option maxRecDepth 10000 in
def packedNum_184 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd8ed8763, 0x5347412d, 0xe416d3d0, 0x8d1ce905, 0xd06b5741, 0xc5741cd7, 0x42117d07, 0x1b108b66, 0x986d424, 0x7a3b81d9, 0xc64c8ef8, 0xe8f51523, 0x82323da5, 0xc3ea8f8f, 0x9d90a26, 0x102a7a40, 0x37642ad8, 0x41ede905, 0x5e90b576, 0xc67a42f, 0x76432155, 0xc01e8ee8, 0xe8f21323, 0x8a323dc5, 0x63ec8f8f, 0xc9e900a7, 0x905b7640, 0x576420de, 0x4379d90d, 0x8c8e985e, 0xfba3e3e4, 0x3e4395f4, 0xaa170e20, 0xf0ef0643, 0xf07e43a1, 0xe3e68c90, 0xd154fc23, 0x90dc5d42, 0x23238a0f, 0x3f28f8fa, 0x59d0bc65, 0x1056b43f, 0x1c442111, 0x440f0e80, 0xa8e18124, 0x23674469, 0xc44b1991, 0xcd1ce181, 0x113b4f44, 0xa6645011, 0x45515d14, 0x19d15c5f, 0x16d67459, 0x6645d5ad, 0x6159d17a, 0x7d18c574, 0x9b474651, 0xe468d3d1, 0xb15d1185, 0x11b45f46, 0x7646e1b, 0x4548c913, 0xdd918a7a, 0x1ab7a466])
set_option maxRecDepth 10000 in
def packedNum_185 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7a4715d9, 0x759e91cd, 0xc9138764, 0x927a4568, 0xa468dd91, 0x75d91b37, 0x91e67647, 0x23244817, 0x47b5f516, 0x1f10f83e, 0x1f87e47c, 0x3e45a8c9, 0x71155182, 0xf91e45d4, 0x72324400, 0x74731951, 0x315d2056, 0xd2145f48, 0x56748719, 0x48b5ad22, 0x90f0812, 0x2382c48c, 0x64490111, 0xc4049248, 0x9d2526a3, 0x6466496d, 0x749a9612, 0xed3d2734, 0x92845549, 0x86449417, 0x4820b926, 0x48927076, 0x28d763c6, 0x7a4a55e9, 0x840b929e, 0x89278764, 0xa5763c84, 0xe4ab9d92, 0x61792182, 0x92b57d49, 0x2e48009, 0x4a019122, 0x1552b87e, 0x2ac5d4a3, 0x6548a0b9, 0xca041294, 0x9d2c3663, 0xd1664b35, 0x74b6da92, 0xb5ad2e56, 0xd2f5674b, 0x444bf5a, 0x4c24bd30, 0x493103c, 0x31a6a3cc, 0x2f4c9199, 0xcc51d329, 0xd3394f4, 0x4a4b4d09, 0x64d41793, 0xa1d93086, 0x935b764c, 0x3604cc1d, 0x4dadd936])
set_option maxRecDepth 10000 in
def packedNum_186 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9e93737a, 0x338764df, 0x7a4e0dd9, 0xe55d938b, 0xd9340764, 0x48764e6d, 0x64e8dd93, 0xa91d2c02, 0x93824f4d, 0x85e4b60b, 0x4ea8dd31, 0x97d37257, 0x3b3574e2, 0x264eed7d, 0xb80b92c8, 0xb92f03e4, 0xf83e4ba0, 0x3ce0412, 0xd98e802, 0x93cd674f, 0xa664f459, 0x4f8da93d, 0x19d3ec57, 0x3fd674fd, 0x2f3d0049, 0x24fd401, 0x5d411475, 0x22335065, 0xa50a9594, 0xe96d4325, 0x94445750, 0x92f3d204, 0x4c011144, 0x4dd4512f, 0x46155516, 0x5451a8ed, 0x1e111472, 0x59400545, 0x50765121, 0xc520dd94, 0x61d94885, 0x94937651, 0x57a526de, 0x5041114a, 0xd814a86c, 0x3d82c52c, 0x64506111, 0x2e1f1460, 0x99468765, 0x28344f00, 0x751c1514, 0x80b94923, 0xd430444f, 0xa475308d, 0x532d1d49, 0xb943854, 0xf51224fa, 0x2e534d80, 0xf20993f0, 0x113f82e4, 0xdb665101, 0xa5385994, 0xd19d4eb6, 0xd4f92f53])
set_option maxRecDepth 10000 in
def packedNum_187 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9375404b, 0x5448ed50, 0x1595181c, 0x5007653e, 0x76548dd9, 0x4a9d9508, 0xe9533765, 0x457a54ed, 0x65521f95, 0x41d952a4, 0xd4d82654, 0x82e54c8d, 0x5548dd4e, 0xd1d53a47, 0x56235556, 0x7d53c0b9, 0x5d15d56a, 0x4957c5f5, 0x812f3d60, 0xf56255d5, 0x694d5915, 0xd5a25b56, 0x1256a4b, 0x4d40e8f6, 0x19958056, 0x5884656a, 0x4656cd81, 0x66159590, 0x595ba355, 0xc2355681, 0xe3be0895, 0xa4895702, 0x15ca6d3d, 0xe78574d8, 0x3c00895d, 0x4895782e, 0x5e2553dc, 0x5f57b15d, 0x7e5995f4, 0x61605675, 0x11445820, 0x65865916, 0xa9416216, 0x96317658, 0x67a58f9d, 0x5929a964, 0xd9d65355, 0x66466596, 0x7659a5d9, 0xde045675, 0xb5148193, 0x7a4257e4, 0xa5a09616, 0x4d1d68a6, 0x569b4f5a, 0xb675a8d5, 0x5acdbd6a, 0x18d6bc55, 0x6cc675b1, 0x6f5b51ad, 0x7e4f16dc, 0x79631565, 0xe56559a5, 0xd58f5d56])
set_option maxRecDepth 10000 in
def packedNum_188 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0616ed7, 0x9629345b, 0xb6659e59, 0x5c159d6f, 0x5916495e, 0x70b5e5a0, 0x2157a065, 0x540a4f80, 0xb16515c4, 0x196e5c45, 0x65a45d97, 0xb5d97247, 0x97357a5c, 0x67a5cf9d, 0x57c06574, 0xa4f8821, 0x69976456, 0x765d35d9, 0xe4085756, 0x79160293, 0xa1645965, 0x55c91596, 0x75f573d7, 0x4f98215d, 0x7245a0a, 0x5da1f976, 0x5916013d, 0x6e1655ae, 0x755dc5c9, 0xde5f1639, 0xf97817d5, 0x23d5e25, 0xe5e49c96, 0xd4979a7, 0x57a3725c, 0x45d5cb15, 0x5cf1d575, 0x857ac7d, 0x170293e8, 0x555ec555, 0xcd1957bc, 0x7d7c4575, 0xd2665f31, 0xc5f60a17, 0x89a962a3, 0xd7eb445f, 0xc665fcd9, 0x45e0657f, 0x10d3583b, 0x5204b520, 0x47600961, 0x4d3d80b, 0x917e35e6, 0xa811600d, 0xe5f00a4f, 0x29d981a6, 0x98247660, 0x57a60b5d, 0x60f9d983, 0x458467a, 0x7c8293ec, 0x766049d9, 0x159d984d, 0x78fb8116])
set_option maxRecDepth 10000 in
def packedNum_189 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x24565fc9, 0xd60f5d58, 0x4585d7, 0x1180193f, 0x8726181c, 0x61c1f986, 0x5c960131, 0x8817e61e, 0x725808f5, 0x249f988a, 0x7582c556, 0x3c756151, 0x16271f58, 0x9154fc81, 0x98346562, 0x57a62a5d, 0x62e5718b, 0x12d8c57a, 0x8cd6254a, 0x56634999, 0x3959d8dc, 0xd8ed6b6, 0x304b5241, 0xb52614d5, 0xd1495385, 0x18da3163, 0x96b63ed4, 0x63c9a98c, 0xd998fb44, 0x90850640, 0x68644941, 0xf404d91d, 0x4cfd8133, 0x405b5281, 0xb62c54d5, 0x95a58c15, 0x59287064, 0x47063890, 0x63a90593, 0x59d92478, 0x9456b64f, 0x5063e511, 0x544f1948, 0x9995a6a6, 0x6a436591, 0x665c92d9, 0xedd99697, 0x99717665, 0x95e660dd, 0x662d5d95, 0xdb99935f, 0x9393e666, 0x476504f9, 0x6a55d9a1, 0x599b2336, 0xc25a66e9, 0x767296d9, 0x65999d45, 0xd9e36a67, 0x46b67b19, 0x67e5d99f, 0x1d9a037a, 0xa1576683, 0x446875e9])
set_option maxRecDepth 10000 in
def packedNum_190 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x885998f9, 0x99a2b6a6, 0xa93768d1, 0x468e8ed8, 0x298da425, 0xda526b69, 0x36f696d9, 0x676511a6, 0x5319f946, 0xa1475688, 0x4469b1f5, 0x9e571a71, 0x11a815c6, 0x896c6685, 0x46a4d81a, 0xe5d99a94, 0x19b93468, 0x93769055, 0x670511a9, 0x51d9e145, 0xa294d680, 0x546a8d1d, 0xaad599c9, 0x15ab3606, 0x11756825, 0xc6ae5f5a, 0x4511ac27, 0xdac97c67, 0x9566b40d, 0x6b8569ad, 0x969aea56, 0xafb576bc, 0x5c6c0941, 0xc4d81b0a, 0x71b19506, 0x845c6c85, 0x6b6100e, 0xa575ae05, 0x1b316c6c, 0x136ced8, 0x4d80ecfe, 0x16d4b043, 0xa914356c, 0x566ce56d, 0xd295db42, 0x5db525a6, 0x62666d6d, 0x16c0141b, 0x6171b105, 0x1b08506c, 0xb5c6c817, 0x4da0ad62, 0x181ae840, 0x3703b6db, 0x506bc141, 0xdc971b52, 0x41af8506, 0x78606d69, 0xc6e0981b, 0xa04db8b6, 0x13783b3f, 0x9446d490, 0x6e45998f, 0x19db9b6a])
set_option maxRecDepth 10000 in
def packedNum_191 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe80506e9, 0x3b58a940, 0xec061baa, 0x11a79546, 0x89546a05, 0xc6ee5b9a, 0xa5d9bc17, 0x9bc9346e, 0x3476e64b, 0x6f6d59bd, 0xadba12e, 0x3883b4e0, 0x6c6e7179, 0xfa5c1be4, 0x4dba45e6, 0x903b3fe0, 0x76fc1ad3, 0x1c1bfb6, 0xdc0c7c70, 0xc5f70515, 0x7095c5c1, 0x45c2d7d, 0xc1071400, 0x1170d5c1, 0x61c5008, 0x11c39487, 0x1011710d, 0x47081c50, 0x804dc4b4, 0x50181140, 0x45770a1c, 0x71717dc5, 0x96dc6253, 0xc756271a, 0x6071e941, 0x224d1c83, 0xd1c61567, 0x69567248, 0x93be045c, 0xa085c501, 0x11882940, 0x3607265b, 0x72b9e1ca, 0x64f0011, 0x3021716, 0x544640a5, 0x2e8f1cb2, 0x81cc0707, 0xb86b7320, 0x7245a95, 0x49a962a3, 0xdcdd6773, 0xc6773915, 0x73d59dce, 0xed04013, 0xcf8634e6, 0x217401ad, 0x5e4ed6f9, 0xadd09636, 0x1a587445, 0x7748d55d, 0xcdbdd2b6, 0x5d1a6474, 0x9297384a])
set_option maxRecDepth 10000 in
def packedNum_192 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x748991ce, 0x495d3870, 0xcf129736, 0x6b5c04c5, 0x509a95c0, 0x4dd4c677, 0xa03b4120, 0x86604ed3, 0x60a1d525, 0x5d536475, 0x137524a, 0x46606d05, 0x181d614d, 0x581375b, 0x3546806d, 0x5e179d71, 0x5d268647, 0x8c5f7611, 0xe764061d, 0x591d995, 0x1da35e5a, 0x84b76a0c, 0x53014d3a, 0xd495505b, 0xdbc5776c, 0x5777117d, 0x7517ddcc, 0x91dda5e7, 0x60136009, 0xb53214d0, 0x854d5585, 0x9bd15b6a, 0xa6477897, 0x41a04dd1, 0x4ed3b03b, 0xde951662, 0x6477c0a1, 0x1c04dd52, 0x853b83b4, 0x913b7684, 0x477e5259, 0xe04de034, 0xd1a81b41, 0x9277600a, 0x7724addb, 0x941e0951, 0xe1a5c784, 0x1b42004d, 0x620ad1b0, 0xaddc1277, 0x21497744, 0xf78b15de, 0xe081e345, 0xd5605b78, 0xc5f79115, 0x6aa54de4, 0x4dbd95b, 0x70921422, 0x446664ed, 0x8a0a5e53, 0xa5e41297, 0x492978c0, 0x663e511e, 0x2da9e596])
set_option maxRecDepth 10000 in
def packedNum_193 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5e636078, 0x1179ad8, 0x5721ad0a, 0x599d6266, 0xe7a6c79d, 0x4342a04d, 0x7416d4d0, 0x6dab1435, 0x82567285, 0xa7a295de, 0x4999e125, 0xde99277a, 0x1517a84a, 0x7aa4a5e6, 0x575e6961, 0xcbc5c79e, 0x2f5c848d, 0xac5b5821, 0x4deba617, 0xc01b42c0, 0x34a208d1, 0xa4bd7292, 0xd0b81360, 0x2347206, 0x5cc48d29, 0x1818312f, 0x739237b0, 0x6060e4bd, 0xb45b1ec9, 0x4deda607, 0xd01b4300, 0x94a608d1, 0x48d5d86, 0x58412f5d, 0x24072a5a, 0x7b8101e1, 0x5a95e06b, 0xd726672c, 0x667bb1a9, 0xe999ef1, 0x4de236a7, 0xd81b4340, 0x34a808d1, 0x24bd7492, 0xd0d81361, 0x82347806, 0x5d448d2a, 0x9798512f, 0x5684b6fa, 0x427be1a1, 0xacd19ac1, 0x4debc567, 0xe81b4380, 0x34ac08d1, 0x64bd7592, 0xdf003761, 0x9376184b, 0x70053d92, 0x90dcc23b, 0xf081774e, 0x2f7c407d, 0xd848df18, 0xb58692f5, 0x2a617c85])
set_option maxRecDepth 10000 in
def packedNum_194 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe7cc099f, 0xf9f382, 0x5f4a7d7d, 0x8137d4dc, 0x61c07d76, 0x1b5f5861, 0x51d6c7d8, 0x327d61f1, 0xda4f9771, 0xc9f717d7, 0x7a3e5e48, 0x17dc9f58, 0x81c1f7b7, 0x1f48717c, 0x9227d81f, 0x6204b979, 0x985f7171, 0xf8269622, 0x707dd9f5, 0xd41c5f28, 0x95771217, 0x91297e24, 0x16224b5f, 0xe5c57a13, 0xd7a9237d, 0x8406264b, 0x7e8901f9, 0x4bd7b923, 0xfaa40628, 0x687ec971, 0xee1b1fbc, 0x41fc4687, 0xd5687f29, 0x47f7191f, 0xa991fe47, 0x1ff2747f, 0x4647fe94, 0x8035e200, 0x59201464, 0x345807, 0x6c806d36, 0xad82020, 0x82036788, 0x426c80ed, 0x8812d820, 0x6d560567, 0x20645581, 0xa6481a9b, 0x81c1f205, 0x1f206264, 0xfc07481e, 0x667f2199, 0xf41d2083, 0xa9fe4667, 0xd8648231, 0x7f81d1f, 0x6d120957, 0x20a26c82, 0x67882ad8, 0x7fc99a0b, 0x1920ba6a, 0xff0747fa, 0x5c8301f1, 0x349720c8])
set_option maxRecDepth 10000 in
def packedNum_195 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb20dd708, 0xe8548381, 0xc83d1520, 0xdb20f86, 0xa1086c84, 0xa6a83299, 0x84519a0f, 0x59a11c6a, 0xd6a849, 0x668105aa, 0x4b59a0d2, 0xa9ff8668, 0x395280a1, 0xa8125aa0, 0xcd9a0aa6, 0x21105c84, 0x86c80019, 0x80217211, 0x5e203078, 0xb278814, 0x64804192, 0x4e192018, 0xba071228, 0x456881e4, 0x5852d561, 0x69b21545, 0x214a6485, 0x7c85499, 0x85b9e216, 0x5c21705c, 0x1806c85f, 0x66862db2, 0x609aa172, 0xd2195668, 0x6a788501, 0x48584ba1, 0x919219c6, 0x61ad6486, 0xb4d866d1, 0x8661921a, 0x1921a064, 0x1b23686a, 0x6486e5f2, 0x729421c2, 0x921d5688, 0xc0648769, 0x687219a1, 0xb5c21e36, 0x21f36c87, 0x8648741d, 0x86c0b21d, 0xd821fa36, 0x20a4e880, 0x5088499a, 0x88d4621a, 0x92229278, 0x3a6488c9, 0x78911e22, 0x41122392, 0xa2306488, 0x26a89299, 0x8911aa25, 0x1922484c, 0x2505c88e])
set_option maxRecDepth 10000 in
def packedNum_196 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44890132, 0x7e0b2218, 0x522584c8, 0x2e88a1, 0xc80e48a2, 0xb1a22627, 0x22687489, 0x16c8980b, 0x89e9b227, 0x9e228360, 0x292608a3, 0x588a7182, 0xaa9722a4, 0xb2290468, 0x412089e0, 0xe80a08a0, 0x248a2802, 0xa0302281, 0x1228a20b, 0x8ad15605, 0x5a22b164, 0x2c17c8af, 0x748b31f2, 0xb4d9a2b9, 0x522dc668, 0xe0628b4d, 0x48b6d162, 0xd5f22ec6, 0x22e9648b, 0x2668be95, 0x8c315630, 0x15e31453, 0x3245b8c7, 0x4e8cb17e, 0xcf156332, 0x92343648, 0x55648d31, 0x88d75c23, 0xb1923657, 0x6375648d, 0x81981604, 0x8d0d1a14, 0x19637b5e, 0x3846d8d5, 0x118ded92, 0x54066060, 0xba388628, 0xb12d8e41, 0xe8e658a2, 0x290a3a16, 0xa33a5a8c, 0xb458ea98, 0x8dcd3634, 0xdb635365, 0x3bc528ec, 0x688f117a, 0xf2d12312, 0xd23bd648, 0x1a588f55, 0x8f6df23, 0xf5f23d46, 0x2322688a, 0x57c8bb19, 0x8ca9a23e])
set_option maxRecDepth 10000 in
def packedNum_197 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1e23c464, 0x2b13c8f9, 0x548bc572, 0xc25922f9, 0x66068118, 0xed668560, 0xc8d95aa3, 0x5922d14, 0x2349648d, 0x1648fc5f, 0x8fe5f235, 0x5923615c, 0x371648da, 0x649005f2, 0xe05d2409, 0xf2389648, 0x1a7c9045, 0x4908dc24, 0xa1f23905, 0x24317c90, 0x3458b05f, 0x900d363f, 0x1f241070, 0x3996490a, 0x7090edc2, 0xc1f2418, 0xc23a1549, 0xa9649081, 0x490e9c23, 0x5723b16, 0x244d6891, 0x17c9129d, 0x9169c245, 0x1c24627c, 0x4707c91a, 0x7c91e5f2, 0x141c2468, 0xc24707c9, 0x60709161, 0x891e1f24, 0x5d24846, 0x648c6692, 0x87092515, 0x92499249, 0x9064a27c, 0x4aa64926, 0x5092a592, 0x2ed464b2, 0xda4c3599, 0xd17c9324, 0x89305d24, 0x45f24dc6, 0xa4d97493, 0xa479384d, 0x93c93e4e, 0x5f24ea54, 0x4f264937, 0x4493f16e, 0x325524b1, 0x124e15c9, 0x80139345, 0x38780ae0, 0x216e5005, 0x65115394])
set_option maxRecDepth 10000 in
def packedNum_198 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x25294691, 0x94a95e52, 0x97e5325e, 0x5436c94e, 0x54952dba, 0x54dba51a, 0xce1e82b9, 0x603b9560, 0xf95a8de5, 0xc0ae5723, 0x25786c87, 0x1196115, 0x82604609, 0xd8258061, 0x59678962, 0x11966972, 0xa0460a0, 0x86588198, 0x301182a0, 0x19640660, 0xa0a60b02, 0xa5a07085, 0xb6496ad7, 0x9684965a, 0x4e0d011, 0x1781b836, 0x3b96c0ce, 0x704ce5b8, 0xee5c9379, 0xd93f9744, 0xf978d1e5, 0xd1565eb4, 0x25e03097, 0x35097e58, 0x980d825f, 0x4e5e830, 0x5fa3683c, 0x1b84004e, 0x828da188, 0x466123a9, 0x301384a0, 0xb98614e1, 0xa54e6205, 0x26315b98, 0x96098e0c, 0x98498260, 0x5f26417c, 0x6527c992, 0x15996dc2, 0x94076640, 0x8a648659, 0x512e9064, 0x99169864, 0x60f66626, 0x66692599, 0x1319164b, 0x99c9f242, 0x4ba6702c, 0x4301291a, 0x3491c07a, 0xe90267a, 0xc2660709, 0x797099a1, 0x49a09526])
set_option maxRecDepth 10000 in
def packedNum_199 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2d126805, 0x26936c9a, 0xa4c9a715, 0x9a85b269, 0x9826aa60, 0x6a0609ac, 0x609aa182, 0xaed126b1, 0x5268a589, 0xc4649af1, 0xc9b0d126, 0x49226cc6, 0x26cc549a, 0x9649a855, 0x9ac5926a, 0x93a6d034, 0x6e25e9b6, 0x549b89b2, 0xbb1a26da, 0x926f0189, 0x409be5, 0x9c31a27, 0x45427103, 0x9c])
set_option maxRecDepth 10000 in
def packedNum_200 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_175, packedNum_176, packedNum_177, packedNum_178, packedNum_179, packedNum_180, packedNum_181, packedNum_182, packedNum_183, packedNum_184, packedNum_185, packedNum_186, packedNum_187, packedNum_188, packedNum_189, packedNum_190, packedNum_191, packedNum_192, packedNum_193, packedNum_194, packedNum_195, packedNum_196, packedNum_197, packedNum_198, packedNum_199])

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

def m_348 : Nat := packedNum_12
def s_348 : List Nat := [packedNum_13, packedNum_14, packedNum_15, 0xf000f0]
def g_348 : Nat := packedNum_16
def bds_348 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_348 : KnownBin bds_348 := by intro b hb; simp [bds_348] at hb
theorem sub_348 : ∀ b ∈ bds_348, m_348 &&& b.1 = b.1 := by intro b hb; simp [bds_348] at hb
theorem gl_348 : ∀ b ∈ bds_348, canon b.1 g_348 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_348] at hb
set_option maxRecDepth 10000 in
def f_348 : Nat → Nat × Nat := unpackForestF packedNum_17 5 10
set_option maxRecDepth 10000 in
def l_348 : Nat → Nat → Option Nat := unpackLinksF packedNum_18 packedNum_19 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_348 : dagCheckRootsF m_348 g_348 bds_348 (dagRefF 64 (dagTraceF m_348 s_348 5 f_348) l_348 0) s_348 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_348_0 : treeBlockF 0 32 (dagCheckNodeF m_348 g_348 bds_348 64 (dagTraceF m_348 s_348 5 f_348) l_348) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_348_1 : treeBlockF 32 64 (dagCheckNodeF m_348 g_348 bds_348 64 (dagTraceF m_348 s_348 5 f_348) l_348) = true := by decide +kernel
theorem nj_348_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_348 g_348 bds_348 64 (dagTraceF m_348 s_348 5 f_348) l_348) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_348_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_348_1 h1 h2)
theorem nc_348 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_348 g_348 bds_348 64 (dagTraceF m_348 s_348 5 f_348) l_348) k = true := nj_348_1
theorem lb_348 : LowerBin m_348 s_348 g_348 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_348 sub_348 gl_348 rc_348 nc_348
def m_289 : Nat := 0xcc00cc
def s_289 : List Nat := [0x440044, 0xc000c, 0xcc]
def g_289 : Nat := 0x4004c
def bds_289 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_289 : KnownBin bds_289 := by intro b hb; simp [bds_289] at hb
theorem sub_289 : ∀ b ∈ bds_289, m_289 &&& b.1 = b.1 := by intro b hb; simp [bds_289] at hb
theorem gl_289 : ∀ b ∈ bds_289, canon b.1 g_289 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_289] at hb
set_option maxRecDepth 10000 in
def f_289 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_289 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_289 : dagCheckRootsF m_289 g_289 bds_289 (dagRefF 1 (dagTraceF m_289 s_289 3 f_289) l_289 0) s_289 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_289_0 : treeBlockF 0 1 (dagCheckNodeF m_289 g_289 bds_289 1 (dagTraceF m_289 s_289 3 f_289) l_289) = true := by decide +kernel
theorem nc_289 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_289 g_289 bds_289 1 (dagTraceF m_289 s_289 3 f_289) l_289) k = true := (fun _ h1 h2 => treeBlockF_at nb_289_0 h1 h2)
theorem lb_289 : LowerBin m_289 s_289 g_289 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_289 sub_289 gl_289 rc_289 nc_289
def m_381 : Nat := 0xff00ff
def s_381 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_381 : Nat := 0x37007f
def bds_381 : List (Nat × List Nat × Nat × Nat) := [(m_289, s_289, 4, g_289)]
theorem kn_381 : KnownBin bds_381 := by
  intro b hb; simp only [bds_381, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_289
theorem sub_381 : ∀ b ∈ bds_381, m_381 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_381, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_381 : ∀ b ∈ bds_381, canon b.1 g_381 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_381, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_381 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_381 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_381 : dagCheckRootsF m_381 g_381 bds_381 (dagRefF 0 (dagTraceF m_381 s_381 4 f_381) l_381 0) s_381 4 = true := by decide +kernel
theorem nc_381 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_381 g_381 bds_381 0 (dagTraceF m_381 s_381 4 f_381) l_381) k = true := by omega
theorem lb_381 : LowerBin m_381 s_381 g_381 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_381 sub_381 gl_381 rc_381 nc_381
def m_321 : Nat := packedNum_20
def s_321 : List Nat := [packedNum_21, packedNum_22, packedNum_23]
def g_321 : Nat := packedNum_24
def bds_321 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_321 : KnownBin bds_321 := by intro b hb; simp [bds_321] at hb
theorem sub_321 : ∀ b ∈ bds_321, m_321 &&& b.1 = b.1 := by intro b hb; simp [bds_321] at hb
theorem gl_321 : ∀ b ∈ bds_321, canon b.1 g_321 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_321] at hb
set_option maxRecDepth 10000 in
def f_321 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_321 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_321 : dagCheckRootsF m_321 g_321 bds_321 (dagRefF 1 (dagTraceF m_321 s_321 3 f_321) l_321 0) s_321 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_321_0 : treeBlockF 0 1 (dagCheckNodeF m_321 g_321 bds_321 1 (dagTraceF m_321 s_321 3 f_321) l_321) = true := by decide +kernel
theorem nc_321 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_321 g_321 bds_321 1 (dagTraceF m_321 s_321 3 f_321) l_321) k = true := (fun _ h1 h2 => treeBlockF_at nb_321_0 h1 h2)
theorem lb_321 : LowerBin m_321 s_321 g_321 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_321 sub_321 gl_321 rc_321 nc_321
def m_379 : Nat := packedNum_25
def s_379 : List Nat := [packedNum_26, packedNum_27, packedNum_28, packedNum_29]
def g_379 : Nat := packedNum_30
def bds_379 : List (Nat × List Nat × Nat × Nat) := [(m_321, s_321, 4, g_321)]
theorem kn_379 : KnownBin bds_379 := by
  intro b hb; simp only [bds_379, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_321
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
def m_363 : Nat := packedNum_31
def s_363 : List Nat := [packedNum_32, packedNum_33, packedNum_34, 0xff0000]
def g_363 : Nat := packedNum_35
def bds_363 : List (Nat × List Nat × Nat × Nat) := [(m_321, s_321, 4, g_321)]
theorem kn_363 : KnownBin bds_363 := by
  intro b hb; simp only [bds_363, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_321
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
def m_277 : Nat := packedNum_36
def s_277 : List Nat := [packedNum_37, packedNum_38, packedNum_39]
def g_277 : Nat := packedNum_40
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
def m_340 : Nat := packedNum_41
def s_340 : List Nat := [packedNum_42, packedNum_43, packedNum_44, 0xaa00aa]
def g_340 : Nat := packedNum_45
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
def m_344 : Nat := packedNum_46
def s_344 : List Nat := [packedNum_47, packedNum_48, packedNum_49, 0xcc00cc]
def g_344 : Nat := packedNum_50
def bds_344 : List (Nat × List Nat × Nat × Nat) := [(m_289, s_289, 4, g_289)]
theorem kn_344 : KnownBin bds_344 := by
  intro b hb; simp only [bds_344, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_289
theorem sub_344 : ∀ b ∈ bds_344, m_344 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_344, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_344 : ∀ b ∈ bds_344, canon b.1 g_344 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_344, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_344 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_344 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_344 : dagCheckRootsF m_344 g_344 bds_344 (dagRefF 0 (dagTraceF m_344 s_344 4 f_344) l_344 0) s_344 4 = true := by decide +kernel
theorem nc_344 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_344 g_344 bds_344 0 (dagTraceF m_344 s_344 4 f_344) l_344) k = true := by omega
theorem lb_344 : LowerBin m_344 s_344 g_344 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_344 sub_344 gl_344 rc_344 nc_344
def m_393 : Nat := packedNum_9
def s_393 : List Nat := [packedNum_51, packedNum_52, packedNum_53, packedNum_54, 0xff00ff]
def g_393 : Nat := packedNum_55
def bds_393 : List (Nat × List Nat × Nat × Nat) := [(m_348, s_348, 6, g_348), (m_381, s_381, 5, g_381), (m_379, s_379, 5, g_379), (m_363, s_363, 5, g_363), (m_340, s_340, 5, g_340), (m_344, s_344, 5, g_344), (m_277, s_277, 4, g_277), (m_289, s_289, 4, g_289), (m_321, s_321, 4, g_321)]
theorem kn_393 : KnownBin bds_393 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_348
  · exact lb_381
  · exact lb_379
  · exact lb_363
  · exact lb_340
  · exact lb_344
  · exact lb_277
  · exact lb_289
  · exact lb_321
theorem sub_393 : ∀ b ∈ bds_393, m_393 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_393 : ∀ b ∈ bds_393, canon b.1 g_393 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_393 : Nat → Nat × Nat := unpackForestF packedNum_56 3 11
set_option maxRecDepth 10000 in
def l_393 : Nat → Nat → Option Nat := unpackLinksF packedNum_57 packedNum_58 7 3 11 4 4
set_option maxHeartbeats 0 in
theorem rc_393 : dagCheckRootsF m_393 g_393 bds_393 (dagRefF 11 (dagTraceF m_393 s_393 7 f_393) l_393 0) s_393 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_393_0 : treeBlockF 0 11 (dagCheckNodeF m_393 g_393 bds_393 11 (dagTraceF m_393 s_393 7 f_393) l_393) = true := by decide +kernel
theorem nc_393 : ∀ k, 0 ≤ k → k < 11 → (dagCheckNodeF m_393 g_393 bds_393 11 (dagTraceF m_393 s_393 7 f_393) l_393) k = true := (fun _ h1 h2 => treeBlockF_at nb_393_0 h1 h2)
theorem lb_393 : LowerBin m_393 s_393 g_393 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_393 sub_393 gl_393 rc_393 nc_393
def m_294 : Nat := 0xf000f000
def s_294 : List Nat := [0x50005000, 0x30003000, 0xf000]
def g_294 : Nat := 0x10007000
def bds_294 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_294 : KnownBin bds_294 := by intro b hb; simp [bds_294] at hb
theorem sub_294 : ∀ b ∈ bds_294, m_294 &&& b.1 = b.1 := by intro b hb; simp [bds_294] at hb
theorem gl_294 : ∀ b ∈ bds_294, canon b.1 g_294 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_294] at hb
set_option maxRecDepth 10000 in
def f_294 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_294 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_294 : dagCheckRootsF m_294 g_294 bds_294 (dagRefF 1 (dagTraceF m_294 s_294 3 f_294) l_294 0) s_294 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_294_0 : treeBlockF 0 1 (dagCheckNodeF m_294 g_294 bds_294 1 (dagTraceF m_294 s_294 3 f_294) l_294) = true := by decide +kernel
theorem nc_294 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_294 g_294 bds_294 1 (dagTraceF m_294 s_294 3 f_294) l_294) k = true := (fun _ h1 h2 => treeBlockF_at nb_294_0 h1 h2)
theorem lb_294 : LowerBin m_294 s_294 g_294 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_294 sub_294 gl_294 rc_294 nc_294
def m_376 : Nat := 0xf0f0f0f0
def s_376 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_376 : Nat := 0x10307070
def bds_376 : List (Nat × List Nat × Nat × Nat) := [(m_294, s_294, 4, g_294)]
theorem kn_376 : KnownBin bds_376 := by
  intro b hb; simp only [bds_376, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_294
theorem sub_376 : ∀ b ∈ bds_376, m_376 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_376, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_376 : ∀ b ∈ bds_376, canon b.1 g_376 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_376, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_376 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_376 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_376 : dagCheckRootsF m_376 g_376 bds_376 (dagRefF 0 (dagTraceF m_376 s_376 4 f_376) l_376 0) s_376 4 = true := by decide +kernel
theorem nc_376 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_376 g_376 bds_376 0 (dagTraceF m_376 s_376 4 f_376) l_376) k = true := by omega
theorem lb_376 : LowerBin m_376 s_376 g_376 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_376 sub_376 gl_376 rc_376 nc_376
def m_254 : Nat := packedNum_59
def s_254 : List Nat := [packedNum_60, packedNum_61, 0xf000]
def g_254 : Nat := packedNum_62
def bds_254 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_254 : KnownBin bds_254 := by intro b hb; simp [bds_254] at hb
theorem sub_254 : ∀ b ∈ bds_254, m_254 &&& b.1 = b.1 := by intro b hb; simp [bds_254] at hb
theorem gl_254 : ∀ b ∈ bds_254, canon b.1 g_254 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_254] at hb
set_option maxRecDepth 10000 in
def f_254 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_254 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_254 : dagCheckRootsF m_254 g_254 bds_254 (dagRefF 1 (dagTraceF m_254 s_254 3 f_254) l_254 0) s_254 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_254_0 : treeBlockF 0 1 (dagCheckNodeF m_254 g_254 bds_254 1 (dagTraceF m_254 s_254 3 f_254) l_254) = true := by decide +kernel
theorem nc_254 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_254 g_254 bds_254 1 (dagTraceF m_254 s_254 3 f_254) l_254) k = true := (fun _ h1 h2 => treeBlockF_at nb_254_0 h1 h2)
theorem lb_254 : LowerBin m_254 s_254 g_254 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_254 sub_254 gl_254 rc_254 nc_254
def m_360 : Nat := packedNum_63
def s_360 : List Nat := [packedNum_64, packedNum_65, packedNum_15, 0xf0f0]
def g_360 : Nat := packedNum_66
def bds_360 : List (Nat × List Nat × Nat × Nat) := [(m_254, s_254, 4, g_254)]
theorem kn_360 : KnownBin bds_360 := by
  intro b hb; simp only [bds_360, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_254
theorem sub_360 : ∀ b ∈ bds_360, m_360 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_360, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_360 : ∀ b ∈ bds_360, canon b.1 g_360 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_360, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_360 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_360 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_360 : dagCheckRootsF m_360 g_360 bds_360 (dagRefF 0 (dagTraceF m_360 s_360 4 f_360) l_360 0) s_360 4 = true := by decide +kernel
theorem nc_360 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_360 g_360 bds_360 0 (dagTraceF m_360 s_360 4 f_360) l_360) k = true := by omega
theorem lb_360 : LowerBin m_360 s_360 g_360 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_360 sub_360 gl_360 rc_360 nc_360
def m_346 : Nat := packedNum_67
def s_346 : List Nat := [packedNum_68, packedNum_69, packedNum_59, 0xf000f000]
def g_346 : Nat := packedNum_70
def bds_346 : List (Nat × List Nat × Nat × Nat) := [(m_294, s_294, 4, g_294)]
theorem kn_346 : KnownBin bds_346 := by
  intro b hb; simp only [bds_346, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_294
theorem sub_346 : ∀ b ∈ bds_346, m_346 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_346, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_346 : ∀ b ∈ bds_346, canon b.1 g_346 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_346, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_346 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_346 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_346 : dagCheckRootsF m_346 g_346 bds_346 (dagRefF 0 (dagTraceF m_346 s_346 4 f_346) l_346 0) s_346 4 = true := by decide +kernel
theorem nc_346 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_346 g_346 bds_346 0 (dagTraceF m_346 s_346 4 f_346) l_346) k = true := by omega
theorem lb_346 : LowerBin m_346 s_346 g_346 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_346 sub_346 gl_346 rc_346 nc_346
def m_197 : Nat := packedNum_71
def s_197 : List Nat := [packedNum_72, packedNum_73, 0x20202020]
def g_197 : Nat := packedNum_74
def bds_197 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_197 : KnownBin bds_197 := by intro b hb; simp [bds_197] at hb
theorem sub_197 : ∀ b ∈ bds_197, m_197 &&& b.1 = b.1 := by intro b hb; simp [bds_197] at hb
theorem gl_197 : ∀ b ∈ bds_197, canon b.1 g_197 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_197] at hb
set_option maxRecDepth 10000 in
def f_197 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_197 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_197 : dagCheckRootsF m_197 g_197 bds_197 (dagRefF 1 (dagTraceF m_197 s_197 3 f_197) l_197 0) s_197 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_197_0 : treeBlockF 0 1 (dagCheckNodeF m_197 g_197 bds_197 1 (dagTraceF m_197 s_197 3 f_197) l_197) = true := by decide +kernel
theorem nc_197 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_197 g_197 bds_197 1 (dagTraceF m_197 s_197 3 f_197) l_197) k = true := (fun _ h1 h2 => treeBlockF_at nb_197_0 h1 h2)
theorem lb_197 : LowerBin m_197 s_197 g_197 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_197 sub_197 gl_197 rc_197 nc_197
def m_335 : Nat := packedNum_75
def s_335 : List Nat := [packedNum_76, packedNum_14, packedNum_65, 0x30303030]
def g_335 : Nat := packedNum_77
def bds_335 : List (Nat × List Nat × Nat × Nat) := [(m_197, s_197, 4, g_197)]
theorem kn_335 : KnownBin bds_335 := by
  intro b hb; simp only [bds_335, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_197
theorem sub_335 : ∀ b ∈ bds_335, m_335 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_335, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_335 : ∀ b ∈ bds_335, canon b.1 g_335 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_335, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_335 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_335 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_335 : dagCheckRootsF m_335 g_335 bds_335 (dagRefF 0 (dagTraceF m_335 s_335 4 f_335) l_335 0) s_335 4 = true := by decide +kernel
theorem nc_335 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_335 g_335 bds_335 0 (dagTraceF m_335 s_335 4 f_335) l_335) k = true := by omega
theorem lb_335 : LowerBin m_335 s_335 g_335 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_335 sub_335 gl_335 rc_335 nc_335
def m_331 : Nat := packedNum_78
def s_331 : List Nat := [packedNum_71, packedNum_79, packedNum_80, 0xa0a0a0a0]
def g_331 : Nat := packedNum_74
def bds_331 : List (Nat × List Nat × Nat × Nat) := [(m_197, s_197, 4, g_197)]
theorem kn_331 : KnownBin bds_331 := by
  intro b hb; simp only [bds_331, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_197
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
def m_390 : Nat := packedNum_2
def s_390 : List Nat := [packedNum_81, packedNum_75, packedNum_12, packedNum_63, 0xf0f0f0f0]
def g_390 : Nat := packedNum_82
def bds_390 : List (Nat × List Nat × Nat × Nat) := [(m_348, s_348, 6, g_348), (m_376, s_376, 5, g_376), (m_360, s_360, 5, g_360), (m_346, s_346, 5, g_346), (m_335, s_335, 5, g_335), (m_331, s_331, 5, g_331), (m_197, s_197, 4, g_197), (m_254, s_254, 4, g_254)]
theorem kn_390 : KnownBin bds_390 := by
  intro b hb; simp only [bds_390, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_348
  · exact lb_376
  · exact lb_360
  · exact lb_346
  · exact lb_335
  · exact lb_331
  · exact lb_197
  · exact lb_254
theorem sub_390 : ∀ b ∈ bds_390, m_390 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_390, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_390 : ∀ b ∈ bds_390, canon b.1 g_390 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_390, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_390 : Nat → Nat × Nat := unpackForestF packedNum_83 4 10
set_option maxRecDepth 10000 in
def l_390 : Nat → Nat → Option Nat := unpackLinksF packedNum_84 packedNum_85 9 4 10 5 5
set_option maxHeartbeats 0 in
theorem rc_390 : dagCheckRootsF m_390 g_390 bds_390 (dagRefF 21 (dagTraceF m_390 s_390 7 f_390) l_390 0) s_390 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_390_0 : treeBlockF 0 21 (dagCheckNodeF m_390 g_390 bds_390 21 (dagTraceF m_390 s_390 7 f_390) l_390) = true := by decide +kernel
theorem nc_390 : ∀ k, 0 ≤ k → k < 21 → (dagCheckNodeF m_390 g_390 bds_390 21 (dagTraceF m_390 s_390 7 f_390) l_390) k = true := (fun _ h1 h2 => treeBlockF_at nb_390_0 h1 h2)
theorem lb_390 : LowerBin m_390 s_390 g_390 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_390 sub_390 gl_390 rc_390 nc_390
def m_380 : Nat := 0xff00ff00
def s_380 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_380 : Nat := 0x15007700
def bds_380 : List (Nat × List Nat × Nat × Nat) := [(m_294, s_294, 4, g_294)]
theorem kn_380 : KnownBin bds_380 := by
  intro b hb; simp only [bds_380, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_294
theorem sub_380 : ∀ b ∈ bds_380, m_380 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_380, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_380 : ∀ b ∈ bds_380, canon b.1 g_380 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_380, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_380 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_380 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_380 : dagCheckRootsF m_380 g_380 bds_380 (dagRefF 0 (dagTraceF m_380 s_380 4 f_380) l_380 0) s_380 4 = true := by decide +kernel
theorem nc_380 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_380 g_380 bds_380 0 (dagTraceF m_380 s_380 4 f_380) l_380) k = true := by omega
theorem lb_380 : LowerBin m_380 s_380 g_380 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_380 sub_380 gl_380 rc_380 nc_380
def m_268 : Nat := 0xa0a0a0a
def s_268 : List Nat := [0x2020202, 0xa000a, 0xa0a]
def g_268 : Nat := 0x2020a
def bds_268 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_268 : KnownBin bds_268 := by intro b hb; simp [bds_268] at hb
theorem sub_268 : ∀ b ∈ bds_268, m_268 &&& b.1 = b.1 := by intro b hb; simp [bds_268] at hb
theorem gl_268 : ∀ b ∈ bds_268, canon b.1 g_268 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_268] at hb
set_option maxRecDepth 10000 in
def f_268 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_268 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_268 : dagCheckRootsF m_268 g_268 bds_268 (dagRefF 1 (dagTraceF m_268 s_268 3 f_268) l_268 0) s_268 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_268_0 : treeBlockF 0 1 (dagCheckNodeF m_268 g_268 bds_268 1 (dagTraceF m_268 s_268 3 f_268) l_268) = true := by decide +kernel
theorem nc_268 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_268 g_268 bds_268 1 (dagTraceF m_268 s_268 3 f_268) l_268) k = true := (fun _ h1 h2 => treeBlockF_at nb_268_0 h1 h2)
theorem lb_268 : LowerBin m_268 s_268 g_268 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_268 sub_268 gl_268 rc_268 nc_268
def m_377 : Nat := 0xf0f0f0f
def s_377 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_377 : Nat := 0x507070f
def bds_377 : List (Nat × List Nat × Nat × Nat) := [(m_268, s_268, 4, g_268)]
theorem kn_377 : KnownBin bds_377 := by
  intro b hb; simp only [bds_377, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_268
theorem sub_377 : ∀ b ∈ bds_377, m_377 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_377, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_377 : ∀ b ∈ bds_377, canon b.1 g_377 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_377, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_377 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_377 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_377 : dagCheckRootsF m_377 g_377 bds_377 (dagRefF 0 (dagTraceF m_377 s_377 4 f_377) l_377 0) s_377 4 = true := by decide +kernel
theorem nc_377 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_377 g_377 bds_377 0 (dagTraceF m_377 s_377 4 f_377) l_377) k = true := by omega
theorem lb_377 : LowerBin m_377 s_377 g_377 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_377 sub_377 gl_377 rc_377 nc_377
def m_372 : Nat := 0xcccccccc
def s_372 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_372 : Nat := 0x404444c
def bds_372 : List (Nat × List Nat × Nat × Nat) := [(m_289, s_289, 4, g_289)]
theorem kn_372 : KnownBin bds_372 := by
  intro b hb; simp only [bds_372, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_289
theorem sub_372 : ∀ b ∈ bds_372, m_372 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_372, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_372 : ∀ b ∈ bds_372, canon b.1 g_372 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_372, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_372 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_372 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_372 : dagCheckRootsF m_372 g_372 bds_372 (dagRefF 0 (dagTraceF m_372 s_372 4 f_372) l_372 0) s_372 4 = true := by decide +kernel
theorem nc_372 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_372 g_372 bds_372 0 (dagTraceF m_372 s_372 4 f_372) l_372) k = true := by omega
theorem lb_372 : LowerBin m_372 s_372 g_372 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_372 sub_372 gl_372 rc_372 nc_372
def m_368 : Nat := 0xaaaaaaaa
def s_368 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_368 : Nat := 0x22222a
def bds_368 : List (Nat × List Nat × Nat × Nat) := [(m_268, s_268, 4, g_268)]
theorem kn_368 : KnownBin bds_368 := by
  intro b hb; simp only [bds_368, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_268
theorem sub_368 : ∀ b ∈ bds_368, m_368 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_368, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_368 : ∀ b ∈ bds_368, canon b.1 g_368 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_368, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_368 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_368 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_368 : dagCheckRootsF m_368 g_368 bds_368 (dagRefF 0 (dagTraceF m_368 s_368 4 f_368) l_368 0) s_368 4 = true := by decide +kernel
theorem nc_368 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_368 g_368 bds_368 0 (dagTraceF m_368 s_368 4 f_368) l_368) k = true := by omega
theorem lb_368 : LowerBin m_368 s_368 g_368 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_368 sub_368 gl_368 rc_368 nc_368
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
def m_397 : Nat := 0xffffffff
def s_397 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_397 : Nat := 0x1537777f
def bds_397 : List (Nat × List Nat × Nat × Nat) := [(m_381, s_381, 5, g_381), (m_380, s_380, 5, g_380), (m_377, s_377, 5, g_377), (m_376, s_376, 5, g_376), (m_372, s_372, 5, g_372), (m_368, s_368, 5, g_368), (m_384, s_384, 4, g_384), (m_294, s_294, 4, g_294), (m_289, s_289, 4, g_289), (m_268, s_268, 4, g_268)]
theorem kn_397 : KnownBin bds_397 := by
  intro b hb; simp only [bds_397, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_381
  · exact lb_380
  · exact lb_377
  · exact lb_376
  · exact lb_372
  · exact lb_368
  · exact lb_384
  · exact lb_294
  · exact lb_289
  · exact lb_268
theorem sub_397 : ∀ b ∈ bds_397, m_397 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_397, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_397 : ∀ b ∈ bds_397, canon b.1 g_397 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_397, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_397 : Nat → Nat × Nat := unpackForestF packedNum_86 5 11
set_option maxRecDepth 10000 in
def l_397 : Nat → Nat → Option Nat := unpackLinksF packedNum_87 packedNum_88 10 4 11 5 5
set_option maxHeartbeats 0 in
theorem rc_397 : dagCheckRootsF m_397 g_397 bds_397 (dagRefF 30 (dagTraceF m_397 s_397 7 f_397) l_397 0) s_397 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_397_0 : treeBlockF 0 30 (dagCheckNodeF m_397 g_397 bds_397 30 (dagTraceF m_397 s_397 7 f_397) l_397) = true := by decide +kernel
theorem nc_397 : ∀ k, 0 ≤ k → k < 30 → (dagCheckNodeF m_397 g_397 bds_397 30 (dagTraceF m_397 s_397 7 f_397) l_397) k = true := (fun _ h1 h2 => treeBlockF_at nb_397_0 h1 h2)
theorem lb_397 : LowerBin m_397 s_397 g_397 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_397 sub_397 gl_397 rc_397 nc_397
def m_366 : Nat := packedNum_89
def s_366 : List Nat := [packedNum_90, packedNum_91, packedNum_36, packedNum_92]
def g_366 : Nat := packedNum_40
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
def m_333 : Nat := packedNum_93
def s_333 : List Nat := [packedNum_94, packedNum_43, packedNum_95, 0xa0a0a0a]
def g_333 : Nat := packedNum_96
def bds_333 : List (Nat × List Nat × Nat × Nat) := [(m_268, s_268, 4, g_268)]
theorem kn_333 : KnownBin bds_333 := by
  intro b hb; simp only [bds_333, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_268
theorem sub_333 : ∀ b ∈ bds_333, m_333 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_333, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_333 : ∀ b ∈ bds_333, canon b.1 g_333 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_333, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_333 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_333 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_333 : dagCheckRootsF m_333 g_333 bds_333 (dagRefF 0 (dagTraceF m_333 s_333 4 f_333) l_333 0) s_333 4 = true := by decide +kernel
theorem nc_333 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_333 g_333 bds_333 0 (dagTraceF m_333 s_333 4 f_333) l_333) k = true := by omega
theorem lb_333 : LowerBin m_333 s_333 g_333 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_333 sub_333 gl_333 rc_333 nc_333
def m_330 : Nat := packedNum_97
def s_330 : List Nat := [packedNum_94, packedNum_42, packedNum_98, 0x22222222]
def g_330 : Nat := packedNum_99
def bds_330 : List (Nat × List Nat × Nat × Nat) := [(m_197, s_197, 4, g_197)]
theorem kn_330 : KnownBin bds_330 := by
  intro b hb; simp only [bds_330, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_197
theorem sub_330 : ∀ b ∈ bds_330, m_330 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_330, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_330 : ∀ b ∈ bds_330, canon b.1 g_330 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_330, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_330 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_330 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_330 : dagCheckRootsF m_330 g_330 bds_330 (dagRefF 0 (dagTraceF m_330 s_330 4 f_330) l_330 0) s_330 4 = true := by decide +kernel
theorem nc_330 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_330 g_330 bds_330 0 (dagTraceF m_330 s_330 4 f_330) l_330) k = true := by omega
theorem lb_330 : LowerBin m_330 s_330 g_330 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_330 sub_330 gl_330 rc_330 nc_330
def m_352 : Nat := packedNum_100
def s_352 : List Nat := [packedNum_98, packedNum_95, packedNum_44, 0xaaaa]
def g_352 : Nat := packedNum_101
def bds_352 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_352 : KnownBin bds_352 := by intro b hb; simp [bds_352] at hb
theorem sub_352 : ∀ b ∈ bds_352, m_352 &&& b.1 = b.1 := by intro b hb; simp [bds_352] at hb
theorem gl_352 : ∀ b ∈ bds_352, canon b.1 g_352 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_352] at hb
set_option maxRecDepth 10000 in
def f_352 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_352 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_352 : dagCheckRootsF m_352 g_352 bds_352 (dagRefF 1 (dagTraceF m_352 s_352 3 f_352) l_352 0) s_352 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_352_0 : treeBlockF 0 1 (dagCheckNodeF m_352 g_352 bds_352 1 (dagTraceF m_352 s_352 3 f_352) l_352) = true := by decide +kernel
theorem nc_352 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_352 g_352 bds_352 1 (dagTraceF m_352 s_352 3 f_352) l_352) k = true := (fun _ h1 h2 => treeBlockF_at nb_352_0 h1 h2)
theorem lb_352 : LowerBin m_352 s_352 g_352 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_352 sub_352 gl_352 rc_352 nc_352
def m_386 : Nat := packedNum_0
def s_386 : List Nat := [packedNum_97, packedNum_93, packedNum_41, packedNum_100, 0xaaaaaaaa]
def g_386 : Nat := packedNum_102
def bds_386 : List (Nat × List Nat × Nat × Nat) := [(m_368, s_368, 5, g_368), (m_366, s_366, 5, g_366), (m_340, s_340, 5, g_340), (m_333, s_333, 5, g_333), (m_331, s_331, 5, g_331), (m_330, s_330, 5, g_330), (m_352, s_352, 4, g_352), (m_197, s_197, 4, g_197), (m_268, s_268, 4, g_268), (m_277, s_277, 4, g_277)]
theorem kn_386 : KnownBin bds_386 := by
  intro b hb; simp only [bds_386, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_368
  · exact lb_366
  · exact lb_340
  · exact lb_333
  · exact lb_331
  · exact lb_330
  · exact lb_352
  · exact lb_197
  · exact lb_268
  · exact lb_277
theorem sub_386 : ∀ b ∈ bds_386, m_386 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_386, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_386 : ∀ b ∈ bds_386, canon b.1 g_386 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_386, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_386 : Nat → Nat × Nat := unpackForestF packedNum_103 5 10
set_option maxRecDepth 10000 in
def l_386 : Nat → Nat → Option Nat := unpackLinksF packedNum_104 packedNum_105 10 4 10 5 5
set_option maxHeartbeats 0 in
theorem rc_386 : dagCheckRootsF m_386 g_386 bds_386 (dagRefF 30 (dagTraceF m_386 s_386 7 f_386) l_386 0) s_386 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_386_0 : treeBlockF 0 30 (dagCheckNodeF m_386 g_386 bds_386 30 (dagTraceF m_386 s_386 7 f_386) l_386) = true := by decide +kernel
theorem nc_386 : ∀ k, 0 ≤ k → k < 30 → (dagCheckNodeF m_386 g_386 bds_386 30 (dagTraceF m_386 s_386 7 f_386) l_386) k = true := (fun _ h1 h2 => treeBlockF_at nb_386_0 h1 h2)
theorem lb_386 : LowerBin m_386 s_386 g_386 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_386 sub_386 gl_386 rc_386 nc_386
def m_389 : Nat := packedNum_7
def s_389 : List Nat := [packedNum_106, packedNum_107, packedNum_52, packedNum_108, 0x33333333]
def g_389 : Nat := packedNum_109
def bds_389 : List (Nat × List Nat × Nat × Nat) := [(m_330, s_330, 5, g_330)]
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
theorem rc_389 : dagCheckRootsF m_389 g_389 bds_389 (dagRefF 0 (dagTraceF m_389 s_389 5 f_389) l_389 0) s_389 5 = true := by decide +kernel
theorem nc_389 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_389 g_389 bds_389 0 (dagTraceF m_389 s_389 5 f_389) l_389) k = true := by omega
theorem lb_389 : LowerBin m_389 s_389 g_389 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_389 sub_389 gl_389 rc_389 nc_389
def m_388 : Nat := packedNum_1
def s_388 : List Nat := [packedNum_110, packedNum_111, packedNum_46, packedNum_112, 0xcccccccc]
def g_388 : Nat := packedNum_113
def bds_388 : List (Nat × List Nat × Nat × Nat) := [(m_372, s_372, 5, g_372)]
theorem kn_388 : KnownBin bds_388 := by
  intro b hb; simp only [bds_388, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_372
theorem sub_388 : ∀ b ∈ bds_388, m_388 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_388, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_388 : ∀ b ∈ bds_388, canon b.1 g_388 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_388, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_388 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_388 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_388 : dagCheckRootsF m_388 g_388 bds_388 (dagRefF 0 (dagTraceF m_388 s_388 5 f_388) l_388 0) s_388 5 = true := by decide +kernel
theorem nc_388 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_388 g_388 bds_388 0 (dagTraceF m_388 s_388 5 f_388) l_388) k = true := by omega
theorem lb_388 : LowerBin m_388 s_388 g_388 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_388 sub_388 gl_388 rc_388 nc_388
def m_391 : Nat := packedNum_8
def s_391 : List Nat := [packedNum_114, packedNum_107, packedNum_53, packedNum_115, 0xf0f0f0f]
def g_391 : Nat := packedNum_116
def bds_391 : List (Nat × List Nat × Nat × Nat) := [(m_377, s_377, 5, g_377)]
theorem kn_391 : KnownBin bds_391 := by
  intro b hb; simp only [bds_391, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_377
theorem sub_391 : ∀ b ∈ bds_391, m_391 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_391, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_391 : ∀ b ∈ bds_391, canon b.1 g_391 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_391, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_391 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_391 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_391 : dagCheckRootsF m_391 g_391 bds_391 (dagRefF 0 (dagTraceF m_391 s_391 5 f_391) l_391 0) s_391 5 = true := by decide +kernel
theorem nc_391 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_391 g_391 bds_391 0 (dagTraceF m_391 s_391 5 f_391) l_391) k = true := by omega
theorem lb_391 : LowerBin m_391 s_391 g_391 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_391 sub_391 gl_391 rc_391 nc_391
def m_392 : Nat := packedNum_3
def s_392 : List Nat := [packedNum_117, packedNum_118, packedNum_119, packedNum_120, 0xff00ff00]
def g_392 : Nat := packedNum_121
def bds_392 : List (Nat × List Nat × Nat × Nat) := [(m_380, s_380, 5, g_380)]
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
theorem rc_392 : dagCheckRootsF m_392 g_392 bds_392 (dagRefF 0 (dagTraceF m_392 s_392 5 f_392) l_392 0) s_392 5 = true := by decide +kernel
theorem nc_392 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_392 g_392 bds_392 0 (dagTraceF m_392 s_392 5 f_392) l_392) k = true := by omega
theorem lb_392 : LowerBin m_392 s_392 g_392 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_392 sub_392 gl_392 rc_392 nc_392
def m_382 : Nat := packedNum_122
def s_382 : List Nat := [packedNum_123, packedNum_124, packedNum_125, packedNum_20]
def g_382 : Nat := packedNum_126
def bds_382 : List (Nat × List Nat × Nat × Nat) := [(m_321, s_321, 4, g_321)]
theorem kn_382 : KnownBin bds_382 := by
  intro b hb; simp only [bds_382, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_321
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
def s_394 : List Nat := [packedNum_127, packedNum_128, packedNum_129, packedNum_31, 0xffff0000]
def g_394 : Nat := packedNum_130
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
def m_364 : Nat := packedNum_120
def s_364 : List Nat := [packedNum_131, packedNum_132, packedNum_133, 0xff00]
def g_364 : Nat := packedNum_134
def bds_364 : List (Nat × List Nat × Nat × Nat) := [(m_254, s_254, 4, g_254)]
theorem kn_364 : KnownBin bds_364 := by
  intro b hb; simp only [bds_364, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_254
theorem sub_364 : ∀ b ∈ bds_364, m_364 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_364, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_364 : ∀ b ∈ bds_364, canon b.1 g_364 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_364, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_364 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_364 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_364 : dagCheckRootsF m_364 g_364 bds_364 (dagRefF 0 (dagTraceF m_364 s_364 4 f_364) l_364 0) s_364 4 = true := by decide +kernel
theorem nc_364 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_364 g_364 bds_364 0 (dagTraceF m_364 s_364 4 f_364) l_364) k = true := by omega
theorem lb_364 : LowerBin m_364 s_364 g_364 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_364 sub_364 gl_364 rc_364 nc_364
def m_395 : Nat := packedNum_10
def s_395 : List Nat := [packedNum_135, packedNum_108, packedNum_115, packedNum_54, 0xffff]
def g_395 : Nat := packedNum_136
def bds_395 : List (Nat × List Nat × Nat × Nat) := [(m_364, s_364, 5, g_364)]
theorem kn_395 : KnownBin bds_395 := by
  intro b hb; simp only [bds_395, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_364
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
def s_396 : List Nat := [packedNum_137, packedNum_138, packedNum_139, packedNum_25, packedNum_140]
def g_396 : Nat := packedNum_141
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
def m_356 : Nat := packedNum_112
def s_356 : List Nat := [packedNum_142, packedNum_143, packedNum_49, 0xcccc]
def g_356 : Nat := packedNum_144
def bds_356 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_356 : KnownBin bds_356 := by intro b hb; simp [bds_356] at hb
theorem sub_356 : ∀ b ∈ bds_356, m_356 &&& b.1 = b.1 := by intro b hb; simp [bds_356] at hb
theorem gl_356 : ∀ b ∈ bds_356, canon b.1 g_356 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_356] at hb
set_option maxRecDepth 10000 in
def f_356 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_356 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_356 : dagCheckRootsF m_356 g_356 bds_356 (dagRefF 1 (dagTraceF m_356 s_356 3 f_356) l_356 0) s_356 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_356_0 : treeBlockF 0 1 (dagCheckNodeF m_356 g_356 bds_356 1 (dagTraceF m_356 s_356 3 f_356) l_356) = true := by decide +kernel
theorem nc_356 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_356 g_356 bds_356 1 (dagTraceF m_356 s_356 3 f_356) l_356) k = true := (fun _ h1 h2 => treeBlockF_at nb_356_0 h1 h2)
theorem lb_356 : LowerBin m_356 s_356 g_356 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_356 sub_356 gl_356 rc_356 nc_356
def m_398 : Nat := packedNum_145
def s_398 : List Nat := [packedNum_6, packedNum_7, packedNum_8, packedNum_9, packedNum_10, 0xffffffff]
def g_398 : Nat := packedNum_146
def bds_398 : List (Nat × List Nat × Nat × Nat) := [(m_393, s_393, 8, g_393), (m_390, s_390, 8, g_390), (m_397, s_397, 8, g_397), (m_386, s_386, 8, g_386), (m_389, s_389, 6, g_389), (m_388, s_388, 6, g_388), (m_391, s_391, 6, g_391), (m_392, s_392, 6, g_392), (m_394, s_394, 6, g_394), (m_395, s_395, 6, g_395), (m_396, s_396, 6, g_396), (m_348, s_348, 6, g_348), (m_360, s_360, 5, g_360), (m_363, s_363, 5, g_363), (m_364, s_364, 5, g_364), (m_366, s_366, 5, g_366), (m_368, s_368, 5, g_368), (m_372, s_372, 5, g_372), (m_376, s_376, 5, g_376), (m_377, s_377, 5, g_377), (m_379, s_379, 5, g_379), (m_380, s_380, 5, g_380), (m_381, s_381, 5, g_381), (m_382, s_382, 5, g_382), (m_330, s_330, 5, g_330), (m_340, s_340, 5, g_340), (m_344, s_344, 5, g_344), (m_331, s_331, 5, g_331), (m_346, s_346, 5, g_346), (m_335, s_335, 5, g_335), (m_333, s_333, 5, g_333), (m_352, s_352, 4, g_352), (m_384, s_384, 4, g_384), (m_356, s_356, 4, g_356)]
theorem kn_398 : KnownBin bds_398 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_393
  · exact lb_390
  · exact lb_397
  · exact lb_386
  · exact lb_389
  · exact lb_388
  · exact lb_391
  · exact lb_392
  · exact lb_394
  · exact lb_395
  · exact lb_396
  · exact lb_348
  · exact lb_360
  · exact lb_363
  · exact lb_364
  · exact lb_366
  · exact lb_368
  · exact lb_372
  · exact lb_376
  · exact lb_377
  · exact lb_379
  · exact lb_380
  · exact lb_381
  · exact lb_382
  · exact lb_330
  · exact lb_340
  · exact lb_344
  · exact lb_331
  · exact lb_346
  · exact lb_335
  · exact lb_333
  · exact lb_352
  · exact lb_384
  · exact lb_356
theorem sub_398 : ∀ b ∈ bds_398, m_398 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_398 : ∀ b ∈ bds_398, canon b.1 g_398 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_398 : Nat → Nat × Nat := unpackForestF packedNum_161 11 11
set_option maxRecDepth 10000 in
def l_398 : Nat → Nat → Option Nat := unpackLinksF packedNum_174 packedNum_200 18 6 11 11 7
set_option maxHeartbeats 0 in
theorem rc_398 : dagCheckRootsF m_398 g_398 bds_398 (dagRefF 1251 (dagTraceF m_398 s_398 10 f_398) l_398 0) s_398 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_0 : treeBlockF 0 32 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_1 : treeBlockF 32 64 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_2 : treeBlockF 64 96 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_3 : treeBlockF 96 128 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_4 : treeBlockF 128 160 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_5 : treeBlockF 160 192 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_6 : treeBlockF 192 224 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_7 : treeBlockF 224 256 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_8 : treeBlockF 256 288 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_9 : treeBlockF 288 320 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_10 : treeBlockF 320 352 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_11 : treeBlockF 352 384 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_12 : treeBlockF 384 416 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_13 : treeBlockF 416 448 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_14 : treeBlockF 448 480 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_15 : treeBlockF 480 512 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_16 : treeBlockF 512 544 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_17 : treeBlockF 544 576 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_18 : treeBlockF 576 608 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_19 : treeBlockF 608 640 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_20 : treeBlockF 640 672 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_21 : treeBlockF 672 704 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_22 : treeBlockF 704 736 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_23 : treeBlockF 736 768 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_24 : treeBlockF 768 800 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_25 : treeBlockF 800 832 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_26 : treeBlockF 832 864 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_27 : treeBlockF 864 896 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_28 : treeBlockF 896 928 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_29 : treeBlockF 928 960 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_30 : treeBlockF 960 992 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_31 : treeBlockF 992 1024 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_32 : treeBlockF 1024 1056 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_33 : treeBlockF 1056 1088 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_34 : treeBlockF 1088 1120 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_35 : treeBlockF 1120 1152 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_36 : treeBlockF 1152 1184 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_37 : treeBlockF 1184 1216 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_38 : treeBlockF 1216 1248 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_39 : treeBlockF 1248 1251 (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
theorem nj_398_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_398_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_398_1 h1 h2)
theorem nj_398_2 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_1 (fun _ h1 h2 => treeBlockF_at nb_398_2 h1 h2)
theorem nj_398_3 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_2 (fun _ h1 h2 => treeBlockF_at nb_398_3 h1 h2)
theorem nj_398_4 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_3 (fun _ h1 h2 => treeBlockF_at nb_398_4 h1 h2)
theorem nj_398_5 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_4 (fun _ h1 h2 => treeBlockF_at nb_398_5 h1 h2)
theorem nj_398_6 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_5 (fun _ h1 h2 => treeBlockF_at nb_398_6 h1 h2)
theorem nj_398_7 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_6 (fun _ h1 h2 => treeBlockF_at nb_398_7 h1 h2)
theorem nj_398_8 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_7 (fun _ h1 h2 => treeBlockF_at nb_398_8 h1 h2)
theorem nj_398_9 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_8 (fun _ h1 h2 => treeBlockF_at nb_398_9 h1 h2)
theorem nj_398_10 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_9 (fun _ h1 h2 => treeBlockF_at nb_398_10 h1 h2)
theorem nj_398_11 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_10 (fun _ h1 h2 => treeBlockF_at nb_398_11 h1 h2)
theorem nj_398_12 : ∀ k, 0 ≤ k → k < 416 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_11 (fun _ h1 h2 => treeBlockF_at nb_398_12 h1 h2)
theorem nj_398_13 : ∀ k, 0 ≤ k → k < 448 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_12 (fun _ h1 h2 => treeBlockF_at nb_398_13 h1 h2)
theorem nj_398_14 : ∀ k, 0 ≤ k → k < 480 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_13 (fun _ h1 h2 => treeBlockF_at nb_398_14 h1 h2)
theorem nj_398_15 : ∀ k, 0 ≤ k → k < 512 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_14 (fun _ h1 h2 => treeBlockF_at nb_398_15 h1 h2)
theorem nj_398_16 : ∀ k, 0 ≤ k → k < 544 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_15 (fun _ h1 h2 => treeBlockF_at nb_398_16 h1 h2)
theorem nj_398_17 : ∀ k, 0 ≤ k → k < 576 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_16 (fun _ h1 h2 => treeBlockF_at nb_398_17 h1 h2)
theorem nj_398_18 : ∀ k, 0 ≤ k → k < 608 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_17 (fun _ h1 h2 => treeBlockF_at nb_398_18 h1 h2)
theorem nj_398_19 : ∀ k, 0 ≤ k → k < 640 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_18 (fun _ h1 h2 => treeBlockF_at nb_398_19 h1 h2)
theorem nj_398_20 : ∀ k, 0 ≤ k → k < 672 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_19 (fun _ h1 h2 => treeBlockF_at nb_398_20 h1 h2)
theorem nj_398_21 : ∀ k, 0 ≤ k → k < 704 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_20 (fun _ h1 h2 => treeBlockF_at nb_398_21 h1 h2)
theorem nj_398_22 : ∀ k, 0 ≤ k → k < 736 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_21 (fun _ h1 h2 => treeBlockF_at nb_398_22 h1 h2)
theorem nj_398_23 : ∀ k, 0 ≤ k → k < 768 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_22 (fun _ h1 h2 => treeBlockF_at nb_398_23 h1 h2)
theorem nj_398_24 : ∀ k, 0 ≤ k → k < 800 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_23 (fun _ h1 h2 => treeBlockF_at nb_398_24 h1 h2)
theorem nj_398_25 : ∀ k, 0 ≤ k → k < 832 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_24 (fun _ h1 h2 => treeBlockF_at nb_398_25 h1 h2)
theorem nj_398_26 : ∀ k, 0 ≤ k → k < 864 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_25 (fun _ h1 h2 => treeBlockF_at nb_398_26 h1 h2)
theorem nj_398_27 : ∀ k, 0 ≤ k → k < 896 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_26 (fun _ h1 h2 => treeBlockF_at nb_398_27 h1 h2)
theorem nj_398_28 : ∀ k, 0 ≤ k → k < 928 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_27 (fun _ h1 h2 => treeBlockF_at nb_398_28 h1 h2)
theorem nj_398_29 : ∀ k, 0 ≤ k → k < 960 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_28 (fun _ h1 h2 => treeBlockF_at nb_398_29 h1 h2)
theorem nj_398_30 : ∀ k, 0 ≤ k → k < 992 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_29 (fun _ h1 h2 => treeBlockF_at nb_398_30 h1 h2)
theorem nj_398_31 : ∀ k, 0 ≤ k → k < 1024 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_30 (fun _ h1 h2 => treeBlockF_at nb_398_31 h1 h2)
theorem nj_398_32 : ∀ k, 0 ≤ k → k < 1056 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_31 (fun _ h1 h2 => treeBlockF_at nb_398_32 h1 h2)
theorem nj_398_33 : ∀ k, 0 ≤ k → k < 1088 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_32 (fun _ h1 h2 => treeBlockF_at nb_398_33 h1 h2)
theorem nj_398_34 : ∀ k, 0 ≤ k → k < 1120 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_33 (fun _ h1 h2 => treeBlockF_at nb_398_34 h1 h2)
theorem nj_398_35 : ∀ k, 0 ≤ k → k < 1152 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_34 (fun _ h1 h2 => treeBlockF_at nb_398_35 h1 h2)
theorem nj_398_36 : ∀ k, 0 ≤ k → k < 1184 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_35 (fun _ h1 h2 => treeBlockF_at nb_398_36 h1 h2)
theorem nj_398_37 : ∀ k, 0 ≤ k → k < 1216 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_36 (fun _ h1 h2 => treeBlockF_at nb_398_37 h1 h2)
theorem nj_398_38 : ∀ k, 0 ≤ k → k < 1248 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_37 (fun _ h1 h2 => treeBlockF_at nb_398_38 h1 h2)
theorem nj_398_39 : ∀ k, 0 ≤ k → k < 1251 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_38 (fun _ h1 h2 => treeBlockF_at nb_398_39 h1 h2)
theorem nc_398 : ∀ k, 0 ≤ k → k < 1251 → (dagCheckNodeF m_398 g_398 bds_398 1251 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := nj_398_39
theorem lb_398 : LowerBin m_398 s_398 g_398 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_398 sub_398 gl_398 rc_398 nc_398

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_398

def wg : List Gate := [⟨.and, [0, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [13, 16]⟩]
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

end PEqualNP.Outside.L_meta_87821

theorem PEqualNP.Outside.L_meta_87821 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132992 * 2 ^ 32 + 3939010688) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132992 * 2 ^ 32 + 3939010688) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_87821.solve _ (by decide +kernel)
