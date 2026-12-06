import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97215__k12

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
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f1f1fff, 0x11131557, 0x111315ff, 0x11131557])
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2222, 0x2222])
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x202, 0x202])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22, 0x22])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x222, 0x2])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaa, 0x2])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1111, 0x1111])
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x303, 0x303])
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33, 0x33])
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1333, 0x1113])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1557])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3300, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f00, 0x1500])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10f0, 0x1050])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1fff, 0x1557])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf19381f, 0x1])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220022, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa00aa, 0x20002])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x130057])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550000, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330000, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0000, 0xf0000])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f0000, 0x130000])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440044, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c, 0xc000c])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc, 0xcc])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc00cc, 0x44])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500050, 0x500050])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300030, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1000f0, 0x100050])
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f00ff, 0x130057])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc40b801f, 0x7106e209, 0xdc493884, 0x37128e24, 0xd1c5238a, 0x95c44982, 0xf16181e2, 0xa6b8])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x82c03401, 0xb4582b15, 0xc5e0f070, 0x20100803, 0x1008040])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc40b801f, 0x7306e409, 0xdd493a04, 0x37728ec4, 0xd1e523c2, 0x15cb4994, 0xd16341e6, 0xf6b9])
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1030507])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11131557])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x210e801f, 0x33148c44, 0x54314ec5, 0xc633152c, 0x2c64318e, 0xd1c74319, 0x1d3c74b1, 0x62138842, 0x493d04c3, 0x93c5060f, 0x201874f1, 0xa292890a, 0xe3028b4, 0xd8e3538d, 0xe543850, 0xf0e3a5])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10207c01, 0x15856049, 0x85916057, 0xd1705b16, 0x94a23791, 0x280a0271, 0xa0280a0, 0x280a028, 0x80a0280a, 0xa0280a02, 0x280a0280, 0x280a0])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x43a001f, 0xd230842, 0x153b1133, 0x1d4b1943, 0x263b2233, 0x2e4b2a43, 0x37473343, 0x3f4f3b4b, 0x444e4042, 0x403a4836, 0x53494f41, 0x593c5418, 0x60185d3c, 0x69286428, 0x70286d28, 0x4c507438, 0x7e387938, 0x85508050, 0x8c388a50, 0x40405050])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0xaaaaaaaa])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0aaa, 0x20002])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020202, 0x2020202])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020222, 0x20002])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x13131333, 0x11131113])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0x1030507])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x101010f0, 0x10101050])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccccccc, 0xcccccccc])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0ccc, 0x444])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040404, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4444, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040444, 0x444])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15151555, 0x11111555])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f1f1fff, 0x11131557])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf2d0c03f, 0x5b2d5cb4, 0x46044e0b, 0xa4e2])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x160a4601, 0x408101cb])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf2d0c03f, 0x5b6d5d34, 0x460a4e23, 0xe4e3])
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x1557])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x130057])
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x1030507])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x11131557])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x55555555, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33333333, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0f0f, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff00ff, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffff, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x111315ff, 0x11131557])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555, 0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333, 0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f, 0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff, 0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1fff, 0x1557, 0x15ff, 0x1557])
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x550055, 0x550055, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x330033, 0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f, 0xf000f, 0xf000f, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f00ff, 0x130057, 0x1300ff, 0x130057])
set_option maxRecDepth 10000 in
def packedNum_160 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_161 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_162 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_163 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_164 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_165 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x111315ff])
set_option maxRecDepth 10000 in
def packedNum_166 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0x0, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_167 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x0, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_168 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3300, 0x0, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_169 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00, 0x0, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_170 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f00, 0x0, 0x1500])
set_option maxRecDepth 10000 in
def packedNum_171 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_172 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_173 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_174 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_175 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1fff, 0x0, 0x15ff])
set_option maxRecDepth 10000 in
def packedNum_176 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0x0, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_177 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550000, 0x0, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_178 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330000, 0x0, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_179 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0000, 0x0, 0xf0000])
set_option maxRecDepth 10000 in
def packedNum_180 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f0000, 0x0, 0x130000])
set_option maxRecDepth 10000 in
def packedNum_181 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff0000, 0x0, 0xffff0000])
set_option maxRecDepth 10000 in
def packedNum_182 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x0, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_183 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x0, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_184 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0x0, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_185 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f1f0000, 0x0, 0x11130000])
set_option maxRecDepth 10000 in
def packedNum_186 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_187 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_188 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f, 0x0, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_189 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f00ff, 0x0, 0x1300ff])
set_option maxRecDepth 10000 in
def packedNum_190 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff00, 0x0, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_191 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x0, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_192 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_193 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0x0, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_194 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f001f00, 0x0, 0x11001500])
set_option maxRecDepth 10000 in
def packedNum_195 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x0, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_196 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020202, 0x0, 0x2020202])
set_option maxRecDepth 10000 in
def packedNum_197 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220022, 0x0, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_198 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2222, 0x0, 0x2222])
set_option maxRecDepth 10000 in
def packedNum_199 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020222, 0x0, 0x20022])
set_option maxRecDepth 10000 in
def packedNum_200 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_201 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_202 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_203 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x13131333, 0x0, 0x11131133])
set_option maxRecDepth 10000 in
def packedNum_204 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x0, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_205 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040404, 0x0, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_206 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440044, 0x0, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_207 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4444, 0x0, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_208 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040444, 0x0, 0x444])
set_option maxRecDepth 10000 in
def packedNum_209 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccccccc, 0x0, 0xcccccccc])
set_option maxRecDepth 10000 in
def packedNum_210 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0x0, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_211 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0x0, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_212 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0x0, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_213 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0ccc, 0x0, 0x4cc])
set_option maxRecDepth 10000 in
def packedNum_214 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_215 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_216 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15151555, 0x0, 0x11111555])
set_option maxRecDepth 10000 in
def packedNum_217 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0x0, 0xaaaaaaaa])
set_option maxRecDepth 10000 in
def packedNum_218 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0x0, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_219 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0x0, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_220 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0x0, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_221 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0aaa, 0x0, 0x200aa])
set_option maxRecDepth 10000 in
def packedNum_222 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_223 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f1f1fff, 0x0, 0x111315ff])
set_option maxRecDepth 10000 in
def packedNum_224 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555, 0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_225 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333, 0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_226 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f, 0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_227 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff, 0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_228 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff, 0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_229 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11131557, 0x0, 0x11131557])
set_option maxRecDepth 10000 in
def packedNum_230 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111, 0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_231 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x3030303, 0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_232 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x13131333, 0x11131113, 0x11131133, 0x11131113])
set_option maxRecDepth 10000 in
def packedNum_233 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222, 0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_234 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a, 0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_235 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa, 0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_236 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa, 0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_237 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0aaa, 0x20002, 0x200aa, 0x20002])
set_option maxRecDepth 10000 in
def packedNum_238 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a, 0xa0a, 0xa0a, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_239 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x202, 0x202, 0x202, 0x202])
set_option maxRecDepth 10000 in
def packedNum_240 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa, 0xa, 0xa, 0xa])
set_option maxRecDepth 10000 in
def packedNum_241 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a, 0x0, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_242 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a, 0x2, 0xa, 0x2])
set_option maxRecDepth 10000 in
def packedNum_243 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020202, 0x2020202, 0x2020202, 0x2020202])
set_option maxRecDepth 10000 in
def packedNum_244 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a, 0xa000a, 0xa000a, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_245 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0x20002, 0x2000a, 0x20002])
set_option maxRecDepth 10000 in
def packedNum_246 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c, 0xc000c, 0xc000c, 0xc000c])
set_option maxRecDepth 10000 in
def packedNum_247 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40004, 0x40004, 0x40004, 0x40004])
set_option maxRecDepth 10000 in
def packedNum_248 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc, 0xc, 0xc, 0xc])
set_option maxRecDepth 10000 in
def packedNum_249 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c, 0x0, 0xc000c])
set_option maxRecDepth 10000 in
def packedNum_250 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c, 0x4, 0xc, 0x4])
set_option maxRecDepth 10000 in
def packedNum_251 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0xc0c0c0c, 0xc0c0c0c, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_252 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040404, 0x4040404, 0x4040404, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_253 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c, 0xc0c, 0xc0c, 0xc0c])
set_option maxRecDepth 10000 in
def packedNum_254 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0x404, 0x40c, 0x404])
set_option maxRecDepth 10000 in
def packedNum_255 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_256 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_257 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf000f, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_258 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_259 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x103050f, 0x1030507])
set_option maxRecDepth 10000 in
def packedNum_260 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x5050505, 0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_261 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0x1030507, 0x103050f, 0x1030507])
set_option maxRecDepth 10000 in
def packedNum_262 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x44444444, 0x44444444, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_263 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440044, 0x440044, 0x440044, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_264 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4444, 0x4444, 0x4444, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_265 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040444, 0x444, 0x444, 0x444])
set_option maxRecDepth 10000 in
def packedNum_266 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xcccc, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_267 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x4444, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_268 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xc0c, 0xc0c])
set_option maxRecDepth 10000 in
def packedNum_269 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xcc, 0xcc])
set_option maxRecDepth 10000 in
def packedNum_270 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_271 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x4cc, 0x444])
set_option maxRecDepth 10000 in
def packedNum_272 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xcccccccc, 0xcccccccc])
set_option maxRecDepth 10000 in
def packedNum_273 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x44444444, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_274 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xc0c0c0c, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_275 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xcc00cc, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_276 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xcccccccc])
set_option maxRecDepth 10000 in
def packedNum_277 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0xcc00cc, 0xcc00cc, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_278 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc, 0xcc, 0xcc, 0xcc])
set_option maxRecDepth 10000 in
def packedNum_279 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc00cc, 0x44, 0xcc, 0x44])
set_option maxRecDepth 10000 in
def packedNum_280 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0xcccc, 0xcccc, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_281 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xccc, 0x444, 0x4cc, 0x444])
set_option maxRecDepth 10000 in
def packedNum_282 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0ccc, 0x444, 0x4cc, 0x444])
set_option maxRecDepth 10000 in
def packedNum_283 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_284 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_285 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_286 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_287 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_288 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x10f0, 0x1050])
set_option maxRecDepth 10000 in
def packedNum_289 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_290 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_291 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_292 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x15ff, 0x1557])
set_option maxRecDepth 10000 in
def packedNum_293 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x820f001f, 0xb0a4e111, 0xec29b852, 0x470a8614, 0x53c2a585, 0x6470c6e1, 0x1d1c3278, 0x8460e9e, 0xa30d4425, 0xe0c41187, 0x98551081, 0xa1d3430, 0x28884d10, 0x32e245c4, 0x58889d71, 0x1c22375c, 0x8088f97])
set_option maxRecDepth 10000 in
def packedNum_294 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10207c01, 0x15c56149, 0x51a36458, 0x4088a117, 0x98651906, 0x280a0271, 0xa0280a0, 0x280a028, 0x80a0280a, 0xa0280a02, 0x280a0280, 0x280a0])
set_option maxRecDepth 10000 in
def packedNum_295 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x41e001f, 0xd270846, 0x1537112b, 0x1d43193b, 0x254b2147, 0x2e37294f, 0x364f3247, 0x3f4f3b47, 0x444a4046, 0x4c3d4835, 0x44495041, 0x5944543c, 0x61345c4c, 0x69346414, 0x48446d44, 0x765c705c, 0x441c7b5c, 0x4c547c44, 0x8444835c, 0x8c448a5c])
set_option maxRecDepth 10000 in
def packedNum_296 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff00, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_297 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_298 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_299 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_300 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f001f00, 0x11001500])
set_option maxRecDepth 10000 in
def packedNum_301 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500, 0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_302 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300, 0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_303 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0xf000f00, 0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_304 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00, 0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_305 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f001f00, 0x11001500, 0x11001500, 0x11001500])
set_option maxRecDepth 10000 in
def packedNum_306 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff0000, 0xffff0000])
set_option maxRecDepth 10000 in
def packedNum_307 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_308 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_309 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_310 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f1f0000, 0x11130000])
set_option maxRecDepth 10000 in
def packedNum_311 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000, 0x55550000, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_312 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000, 0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_313 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0xf0f0000, 0xf0f0000, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_314 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0xff0000, 0xff0000, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_315 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f1f0000, 0x11130000, 0x11130000, 0x11130000])
set_option maxRecDepth 10000 in
def packedNum_316 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15151555, 0x11111555, 0x11111555, 0x11111555])
set_option maxRecDepth 10000 in
def packedNum_317 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220022, 0x220022, 0x220022, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_318 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2222, 0x2222, 0x2222, 0x2222])
set_option maxRecDepth 10000 in
def packedNum_319 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020222, 0x20002, 0x20022, 0x20002])
set_option maxRecDepth 10000 in
def packedNum_320 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1111, 0x1111, 0x1111, 0x1111])
set_option maxRecDepth 10000 in
def packedNum_321 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x303, 0x303, 0x303, 0x303])
set_option maxRecDepth 10000 in
def packedNum_322 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33, 0x33, 0x33, 0x33])
set_option maxRecDepth 10000 in
def packedNum_323 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1333, 0x1113, 0x1133, 0x1113])
set_option maxRecDepth 10000 in
def packedNum_324 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa, 0xaa, 0xaa, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_325 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaa, 0x2, 0xaa, 0x2])
set_option maxRecDepth 10000 in
def packedNum_326 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050, 0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_327 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030, 0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_328 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0, 0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_329 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0, 0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_330 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0x0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_331 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x101010f0, 0x10101050, 0x101010f0, 0x10101050])
set_option maxRecDepth 10000 in
def packedNum_332 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0f0f0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_333 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_334 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_335 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_336 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_337 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x101010f0, 0x10101050])
set_option maxRecDepth 10000 in
def packedNum_338 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa00aa, 0x20002, 0x200aa, 0x20002])
set_option maxRecDepth 10000 in
def packedNum_339 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x505, 0x505, 0x505, 0x505])
set_option maxRecDepth 10000 in
def packedNum_340 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf, 0xf, 0xf, 0xf])
set_option maxRecDepth 10000 in
def packedNum_341 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0x507, 0x50f, 0x507])
set_option maxRecDepth 10000 in
def packedNum_342 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_343 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4090007f, 0x66021080, 0x80a43014, 0x294c0525, 0x63014b60, 0xc053580a, 0x169602d0, 0xad80b530, 0x602d8c05, 0xc53016d, 0x16c062b8, 0x3018be03, 0x63380c6, 0x8de031ac, 0x380d6301, 0x35ac06b, 0x4e01ade, 0x2c09a181, 0x26a604d, 0x9b18135b, 0xa604dac0, 0x81457028, 0x517c0a2d, 0x67028c60, 0xc0a35814, 0x2ac6051b, 0xb5815670, 0x6055bc0a, 0x1b530368, 0xd8c0dad8, 0x3036d606, 0xe2d81c5, 0x8d60718c, 0x381d6303, 0x75ac0eb, 0x25203ade, 0x78112b82, 0x44be089, 0x13b0226f, 0xf4089dc1, 0x2352044, 0x8dc811b5, 0x62048a40, 0xc123d024, 0x4ade0958, 0xbd825770, 0xc099ec12, 0x2a760549, 0x18c153d0, 0xb058f60b, 0x192702e7, 0x6d40c9d8, 0x98347b06, 0x109381e2, 0x453084bc, 0x38222d84, 0x94bc129, 0x62d84c53, 0xb61514c2, 0x856790a8, 0x68ec2d1c, 0x6f0b6ce1, 0xc2dbb05b, 0xb6f416dd])
set_option maxRecDepth 10000 in
def packedNum_344 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3985b7f0, 0x6179dc2f, 0x5e7f0bcf, 0xdd8311c8, 0x70c8f418, 0x333f8667, 0x6bc1a8e4, 0xf06b760d, 0x1cd78373, 0x2390f6bc, 0x2041af08, 0x11492229, 0x63b08b49, 0xc2239f84, 0x89b49126, 0x8d64512c, 0x4814aec2, 0x855a48ab, 0x64e22b17, 0xb80b3711, 0x22d5f05a, 0xba4b1749, 0xd2c5da48, 0x8186d22e, 0x65ac0ca5, 0x8a832d64, 0xc8cc5819, 0x34dc4662, 0x3691a8e2, 0x4c72348e, 0x1d4b63a9, 0x5358ea63, 0xce3b58c7, 0x8ed6b1da, 0xe0d076b7, 0x7e200683, 0x89124106, 0x50d8499f, 0xa4138542, 0x521f0a1, 0x4d7c29ae, 0x150ac321, 0x82c4b058, 0xb22a1635, 0x6ec59160, 0xb1883430, 0x639f8c5b, 0xb5c326b8, 0x24d52419, 0x358ec6ad, 0xda41ae7e, 0x926ed24d, 0x1c854386, 0x2d60e52c, 0x58396b27, 0xe9b89cc, 0xc6d2751c, 0xbb1fd6e3, 0x48b188fe, 0x335e458f, 0xd791a292, 0x6478a48e, 0x262f2447, 0x8bc931d9])
set_option maxRecDepth 10000 in
def packedNum_345 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x225a544a, 0x9aa31313, 0x2544dd00, 0x11593527, 0x5e488ba9, 0x64230a44, 0xc49118, 0x35e8c6bd, 0xcd91b934, 0x7a6f718d, 0x9d5c6394, 0xf47ef19f, 0x2140e7e7, 0x14656264, 0x456ea34b, 0x1d33ab85, 0x1a9])
set_option maxRecDepth 10000 in
def packedNum_346 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_343, packedNum_344, packedNum_345])
set_option maxRecDepth 10000 in
def packedNum_347 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300ec001, 0x9317b439, 0xae427a07, 0x4b862d84, 0x50ce5311, 0x4a100936, 0x4a0d2234, 0x250a12ea, 0xc5558d52, 0x70759955, 0x59025fa5, 0x99a66652, 0x3a1be86c, 0x7785de07, 0x17985e03, 0xc27a85e8, 0xf207c05e, 0xdf417c85, 0x5fc07d8, 0x285fe67f, 0x838e0c18, 0x1858e141, 0x87861c, 0x28088122, 0x62c18a0a, 0x23828b9, 0x823c38f, 0x908a4209, 0x9182460, 0x60918246, 0x4a2918a4, 0xe523938a, 0x865e2960, 0xa0e64298, 0x9c026e19, 0x9c02700, 0x219c0670, 0x7419d027, 0x27619d82, 0x27809e0, 0xe8a7819e, 0xa0027e19, 0x1a08e801, 0xa0a28288, 0x8a0a2828, 0x28a0a282, 0xa8a3a28, 0x502940a4, 0xa606942a, 0x1a6829a0, 0xc1a7029a, 0xa00a7869, 0xaa02a802, 0x86a83a90, 0xc82b01ab, 0xad0eb21a, 0x1ae8aba0, 0x60b00ebe, 0xc60b182c, 0xac60b182, 0x2ca1b18, 0x302cc0b3, 0xb406cc2b, 0x1b482d20])
set_option maxRecDepth 10000 in
def packedNum_348 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40b502d2, 0xda2b50ed, 0xae01b786, 0x6e61b88, 0xb06ea1ba, 0xbb82ee0b, 0xbb82ee0, 0x20bb8aee, 0xf20bc82f, 0x6f21bc82, 0x82f60bd0, 0xd82f60bd, 0xbd82f60b, 0xbd82f60, 0x61bd82f6, 0xfa0be06f, 0x2fa0be82, 0x82fa0be8, 0xe82fa0be, 0xbe82fa0b, 0xbe82fa0, 0xa0be82fa, 0xfa0be82f, 0x2fa0be82, 0x82fa0be8, 0xe82fa0be, 0xbf02fa1b, 0xbf02fc0, 0xc1bf02fc, 0xbf86f, 0x3000c003, 0x3000c00, 0x83001c0, 0xc083020c, 0x1c083020, 0x40c10302, 0x40c1030, 0x3040c103, 0x3040c10, 0x103040c1, 0xc103040c, 0xc103040, 0xc10304])
set_option maxRecDepth 10000 in
def packedNum_349 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_347, packedNum_348])
set_option maxRecDepth 10000 in
def packedNum_350 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4090007f, 0x66041080, 0x82243034, 0xc94c1525, 0x63074b60, 0xc2535842, 0xb69614d0, 0xad863530, 0x61cd8c35, 0x84530f6d, 0x16c462b8, 0x3138be25, 0x56338a46, 0x8de2d1ac, 0x38c56317, 0x355ac66b, 0x4e1bade, 0x2c75a18e, 0x1f6a63cd, 0x5b19035b, 0xa644dac8, 0x92457238, 0xd17c962d, 0x67278c64, 0xca635944, 0xbac6551b, 0xb5965672, 0x65d5bcb6, 0x83532f68, 0xd8cc5ad9, 0x3336d664, 0xd62d9a45, 0x8d66d18c, 0x39c56337, 0x755ace6b, 0x2523bade, 0x78f52b9e, 0x3f4be7c9, 0x53b2026f, 0xf4849dd0, 0x22352434, 0xcdc915b5, 0x62478a48, 0xd263d244, 0xbade9558, 0xbda65774, 0x49d9ed36, 0x7a4e3c48, 0x9e9413b2, 0x344684a2, 0x4e3da946, 0x49ca99ed, 0x52b27655, 0xb11ed5db, 0x24e598a6, 0x96d2f2d, 0x576b48ad, 0x62dae453, 0xbcbc9397, 0xa33425f4, 0x316d8229, 0x5243484c, 0xd8a29a8a, 0x4cf2c716])
set_option maxRecDepth 10000 in
def packedNum_351 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x290e8126, 0x2788c4bc, 0x323b6547, 0x98d1d20b, 0x35c4d6b2, 0x893db027, 0x6deced9d, 0xbb4b7668, 0xd6de9a9b, 0xe736c6fe, 0xedbb3bb6, 0x70cfedf9, 0x51c8f012, 0xe6ba9adc, 0x31a7b614, 0x71e9c9bb, 0x7f74ceee, 0x87c093ae, 0x64726014, 0x29a42417, 0xceed7949, 0xce7e786e, 0x14880093, 0x27a6bc62, 0xc8291081, 0x24f6d78, 0x89985222, 0xf88e50d1, 0xa5349482, 0x49612da9, 0x7d6bcd6d, 0xc0939c5a, 0x66681488, 0xbf2484a4, 0xd25fd24, 0x7e818ed0, 0x49009416, 0x502506d8, 0xa49a8522, 0x64c04a11, 0x2a594b46, 0x5da19acc, 0x2270250f, 0x21a41b05, 0x8bd12d26, 0x9940128a, 0x169c5311, 0xd708c6e3, 0xf63abe46, 0x29025159, 0x5199b852, 0x92a29053, 0xc824b8f4, 0x2d25ada0, 0x12926972, 0xa4db4950, 0x80845604, 0xa1ca2583, 0x32ad61b5, 0xbc54966b, 0x166622c4, 0x22c02533, 0xb9a19c84, 0x6e2e8d2d])
set_option maxRecDepth 10000 in
def packedNum_352 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x94dc719a, 0x74108b40, 0x2434e466, 0xd913caa, 0x2e024ded, 0x1a19d842, 0xa2ead2dc, 0xce369796, 0xb1a60a28, 0x5b9e4a73, 0xe8131cfa, 0x2ac7429a, 0xb5d1d67a, 0x94b5be92, 0x3834a606, 0x9fa782f5, 0xe9f0bd51, 0x842f5005, 0xcfd52922, 0xa5586caa, 0x5ad22b02, 0xd70ae0f9, 0x92c2be57, 0xa209d621, 0xd2c59054, 0xa968d62c, 0x5b458b58, 0x813a8c27, 0x51a509d4, 0xaaa28d43, 0x80696edd, 0x3f5cb76b, 0x976d72eb, 0xea48bc6b, 0x1daf9a4d, 0x8c0cfd7f, 0x9a4e0b4, 0xa986d27, 0xc62a58c4, 0x8ed6719a, 0xb71c88b1, 0x472a3864, 0xcb6d374d, 0x2b760451, 0xc59b5db3, 0x67c7ace8, 0x314b41af, 0x52d26bda, 0xb45b569c, 0x48eda6dc, 0x2f67352d, 0x5ad1db56, 0xbc5ecf6a, 0x973612a6, 0xcd94c998, 0x694666a5, 0x4a9b7a03, 0x867350dc, 0xba9ab3da, 0x232dd69d, 0x43792268, 0xdf489a2d, 0x12269232, 0x9a6d438])
set_option maxRecDepth 10000 in
def packedNum_353 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x71244e19, 0x88c6dc21, 0x80e14c3a, 0x3934671e, 0x66c9ca9a, 0x3d73b8ce, 0x9d0927a2, 0xaa31e971, 0x10bab3f6, 0x2d646372, 0xe8295401, 0xa1d4d7a, 0x8de050bb, 0x5204b5d1, 0xa3fbd085, 0xfaf82975, 0xbf085d99, 0x2955012, 0x25d8d270, 0x60842ad0, 0xe04b0829, 0x12db4675, 0xb0c29580, 0x50856604, 0x972b43c, 0x58c10ad0, 0xa812c70a, 0x10ad8095, 0x2c80a1da, 0x28286485, 0x2b19614b, 0x777a58ee, 0xe00d3c2b, 0x84eee09d, 0xd3c6b877, 0xf26c1e51, 0x9a078a5c, 0x3c])
set_option maxRecDepth 10000 in
def packedNum_354 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_350, packedNum_351, packedNum_352, packedNum_353])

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

def m_684 : Nat := packedNum_15
def s_684 : List Nat := [packedNum_16, packedNum_17, 0x2222]
def g_684 : Nat := packedNum_18
def bds_684 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_684 : KnownBin bds_684 := by intro b hb; simp [bds_684] at hb
theorem sub_684 : ∀ b ∈ bds_684, m_684 &&& b.1 = b.1 := by intro b hb; simp [bds_684] at hb
theorem gl_684 : ∀ b ∈ bds_684, canon b.1 g_684 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_684] at hb
set_option maxRecDepth 10000 in
def f_684 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_684 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_684 : dagCheckRootsF m_684 g_684 bds_684 (dagRefF 1 (dagTraceF m_684 s_684 3 f_684) l_684 0) s_684 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_684_0 : treeBlockF 0 1 (dagCheckNodeF m_684 g_684 bds_684 1 (dagTraceF m_684 s_684 3 f_684) l_684) = true := by decide +kernel
theorem nc_684 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_684 g_684 bds_684 1 (dagTraceF m_684 s_684 3 f_684) l_684) k = true := (fun _ h1 h2 => treeBlockF_at nb_684_0 h1 h2)
theorem lb_684 : LowerBin m_684 s_684 g_684 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_684 sub_684 gl_684 rc_684 nc_684
def m_1079 : Nat := packedNum_19
def s_1079 : List Nat := [packedNum_15, packedNum_20, packedNum_21, 0xaaaa]
def g_1079 : Nat := packedNum_22
def bds_1079 : List (Nat × List Nat × Nat × Nat) := [(m_684, s_684, 4, g_684)]
theorem kn_1079 : KnownBin bds_1079 := by
  intro b hb; simp only [bds_1079, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_684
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
def m_1087 : Nat := packedNum_23
def s_1087 : List Nat := [packedNum_24, packedNum_25, packedNum_26, 0x3333]
def g_1087 : Nat := packedNum_27
def bds_1087 : List (Nat × List Nat × Nat × Nat) := [(m_684, s_684, 4, g_684)]
theorem kn_1087 : KnownBin bds_1087 := by
  intro b hb; simp only [bds_1087, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_684
theorem sub_1087 : ∀ b ∈ bds_1087, m_1087 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1087, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1087 : ∀ b ∈ bds_1087, canon b.1 g_1087 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1087, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1087 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1087 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1087 : dagCheckRootsF m_1087 g_1087 bds_1087 (dagRefF 0 (dagTraceF m_1087 s_1087 4 f_1087) l_1087 0) s_1087 4 = true := by decide +kernel
theorem nc_1087 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1087 g_1087 bds_1087 0 (dagTraceF m_1087 s_1087 4 f_1087) l_1087) k = true := by omega
theorem lb_1087 : LowerBin m_1087 s_1087 g_1087 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1087 sub_1087 gl_1087 rc_1087 nc_1087
def m_1140 : Nat := packedNum_28
def s_1140 : List Nat := [packedNum_29, packedNum_30, packedNum_31, packedNum_32]
def g_1140 : Nat := packedNum_33
def bds_1140 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1140 : KnownBin bds_1140 := by intro b hb; simp [bds_1140] at hb
theorem sub_1140 : ∀ b ∈ bds_1140, m_1140 &&& b.1 = b.1 := by intro b hb; simp [bds_1140] at hb
theorem gl_1140 : ∀ b ∈ bds_1140, canon b.1 g_1140 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1140] at hb
set_option maxRecDepth 10000 in
def f_1140 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1140 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1140 : dagCheckRootsF m_1140 g_1140 bds_1140 (dagRefF 1 (dagTraceF m_1140 s_1140 4 f_1140) l_1140 0) s_1140 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1140_0 : treeBlockF 0 1 (dagCheckNodeF m_1140 g_1140 bds_1140 1 (dagTraceF m_1140 s_1140 4 f_1140) l_1140) = true := by decide +kernel
theorem nc_1140 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1140 g_1140 bds_1140 1 (dagTraceF m_1140 s_1140 4 f_1140) l_1140) k = true := (fun _ h1 h2 => treeBlockF_at nb_1140_0 h1 h2)
theorem lb_1140 : LowerBin m_1140 s_1140 g_1140 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1140 sub_1140 gl_1140 rc_1140 nc_1140
def m_1102 : Nat := packedNum_34
def s_1102 : List Nat := [packedNum_35, packedNum_36, packedNum_37, 0xff00]
def g_1102 : Nat := packedNum_38
def bds_1102 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1102 : KnownBin bds_1102 := by intro b hb; simp [bds_1102] at hb
theorem sub_1102 : ∀ b ∈ bds_1102, m_1102 &&& b.1 = b.1 := by intro b hb; simp [bds_1102] at hb
theorem gl_1102 : ∀ b ∈ bds_1102, canon b.1 g_1102 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1102] at hb
set_option maxRecDepth 10000 in
def f_1102 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1102 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1102 : dagCheckRootsF m_1102 g_1102 bds_1102 (dagRefF 1 (dagTraceF m_1102 s_1102 3 f_1102) l_1102 0) s_1102 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1102_0 : treeBlockF 0 1 (dagCheckNodeF m_1102 g_1102 bds_1102 1 (dagTraceF m_1102 s_1102 3 f_1102) l_1102) = true := by decide +kernel
theorem nc_1102 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1102 g_1102 bds_1102 1 (dagTraceF m_1102 s_1102 3 f_1102) l_1102) k = true := (fun _ h1 h2 => treeBlockF_at nb_1102_0 h1 h2)
theorem lb_1102 : LowerBin m_1102 s_1102 g_1102 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1102 sub_1102 gl_1102 rc_1102 nc_1102
def m_1094 : Nat := packedNum_39
def s_1094 : List Nat := [packedNum_40, packedNum_41, packedNum_42, 0xf0f0]
def g_1094 : Nat := packedNum_43
def bds_1094 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1094 : KnownBin bds_1094 := by intro b hb; simp [bds_1094] at hb
theorem sub_1094 : ∀ b ∈ bds_1094, m_1094 &&& b.1 = b.1 := by intro b hb; simp [bds_1094] at hb
theorem gl_1094 : ∀ b ∈ bds_1094, canon b.1 g_1094 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1094] at hb
set_option maxRecDepth 10000 in
def f_1094 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1094 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1094 : dagCheckRootsF m_1094 g_1094 bds_1094 (dagRefF 1 (dagTraceF m_1094 s_1094 3 f_1094) l_1094 0) s_1094 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1094_0 : treeBlockF 0 1 (dagCheckNodeF m_1094 g_1094 bds_1094 1 (dagTraceF m_1094 s_1094 3 f_1094) l_1094) = true := by decide +kernel
theorem nc_1094 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1094 g_1094 bds_1094 1 (dagTraceF m_1094 s_1094 3 f_1094) l_1094) k = true := (fun _ h1 h2 => treeBlockF_at nb_1094_0 h1 h2)
theorem lb_1094 : LowerBin m_1094 s_1094 g_1094 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1094 sub_1094 gl_1094 rc_1094 nc_1094
def m_1221 : Nat := packedNum_44
def s_1221 : List Nat := [packedNum_45, packedNum_23, packedNum_46, packedNum_47, 0xffff]
def g_1221 : Nat := packedNum_48
def bds_1221 : List (Nat × List Nat × Nat × Nat) := [(m_1079, s_1079, 5, g_1079), (m_1087, s_1087, 5, g_1087), (m_1140, s_1140, 5, g_1140), (m_1102, s_1102, 4, g_1102), (m_1094, s_1094, 4, g_1094)]
theorem kn_1221 : KnownBin bds_1221 := by
  intro b hb; simp only [bds_1221, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_1079
  · exact lb_1087
  · exact lb_1140
  · exact lb_1102
  · exact lb_1094
theorem sub_1221 : ∀ b ∈ bds_1221, m_1221 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1221, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1221 : ∀ b ∈ bds_1221, canon b.1 g_1221 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1221, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1221 : Nat → Nat × Nat := unpackForestF packedNum_49 2 9
set_option maxRecDepth 10000 in
def l_1221 : Nat → Nat → Option Nat := unpackLinksF 0xd59 packedNum_49 3 1 9 2 2
set_option maxHeartbeats 0 in
theorem rc_1221 : dagCheckRootsF m_1221 g_1221 bds_1221 (dagRefF 3 (dagTraceF m_1221 s_1221 6 f_1221) l_1221 0) s_1221 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1221_0 : treeBlockF 0 3 (dagCheckNodeF m_1221 g_1221 bds_1221 3 (dagTraceF m_1221 s_1221 6 f_1221) l_1221) = true := by decide +kernel
theorem nc_1221 : ∀ k, 0 ≤ k → k < 3 → (dagCheckNodeF m_1221 g_1221 bds_1221 3 (dagTraceF m_1221 s_1221 6 f_1221) l_1221) k = true := (fun _ h1 h2 => treeBlockF_at nb_1221_0 h1 h2)
theorem lb_1221 : LowerBin m_1221 s_1221 g_1221 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1221 sub_1221 gl_1221 rc_1221 nc_1221
def m_1055 : Nat := packedNum_50
def s_1055 : List Nat := [packedNum_51, packedNum_52, packedNum_21, 0xaa00aa]
def g_1055 : Nat := packedNum_53
def bds_1055 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1055 : KnownBin bds_1055 := by intro b hb; simp [bds_1055] at hb
theorem sub_1055 : ∀ b ∈ bds_1055, m_1055 &&& b.1 = b.1 := by intro b hb; simp [bds_1055] at hb
theorem gl_1055 : ∀ b ∈ bds_1055, canon b.1 g_1055 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1055] at hb
set_option maxRecDepth 10000 in
def f_1055 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1055 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1055 : dagCheckRootsF m_1055 g_1055 bds_1055 (dagRefF 1 (dagTraceF m_1055 s_1055 3 f_1055) l_1055 0) s_1055 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1055_0 : treeBlockF 0 1 (dagCheckNodeF m_1055 g_1055 bds_1055 1 (dagTraceF m_1055 s_1055 3 f_1055) l_1055) = true := by decide +kernel
theorem nc_1055 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1055 g_1055 bds_1055 1 (dagTraceF m_1055 s_1055 3 f_1055) l_1055) k = true := (fun _ h1 h2 => treeBlockF_at nb_1055_0 h1 h2)
theorem lb_1055 : LowerBin m_1055 s_1055 g_1055 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1055 sub_1055 gl_1055 rc_1055 nc_1055
def m_1132 : Nat := packedNum_54
def s_1132 : List Nat := [packedNum_55, packedNum_56, packedNum_57, packedNum_32]
def g_1132 : Nat := packedNum_58
def bds_1132 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1132 : KnownBin bds_1132 := by intro b hb; simp [bds_1132] at hb
theorem sub_1132 : ∀ b ∈ bds_1132, m_1132 &&& b.1 = b.1 := by intro b hb; simp [bds_1132] at hb
theorem gl_1132 : ∀ b ∈ bds_1132, canon b.1 g_1132 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1132] at hb
set_option maxRecDepth 10000 in
def f_1132 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1132 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1132 : dagCheckRootsF m_1132 g_1132 bds_1132 (dagRefF 1 (dagTraceF m_1132 s_1132 3 f_1132) l_1132 0) s_1132 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1132_0 : treeBlockF 0 1 (dagCheckNodeF m_1132 g_1132 bds_1132 1 (dagTraceF m_1132 s_1132 3 f_1132) l_1132) = true := by decide +kernel
theorem nc_1132 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1132 g_1132 bds_1132 1 (dagTraceF m_1132 s_1132 3 f_1132) l_1132) k = true := (fun _ h1 h2 => treeBlockF_at nb_1132_0 h1 h2)
theorem lb_1132 : LowerBin m_1132 s_1132 g_1132 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1132 sub_1132 gl_1132 rc_1132 nc_1132
def m_1101 : Nat := packedNum_59
def s_1101 : List Nat := [packedNum_60, packedNum_61, packedNum_62, 0xff0000]
def g_1101 : Nat := packedNum_63
def bds_1101 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1101 : KnownBin bds_1101 := by intro b hb; simp [bds_1101] at hb
theorem sub_1101 : ∀ b ∈ bds_1101, m_1101 &&& b.1 = b.1 := by intro b hb; simp [bds_1101] at hb
theorem gl_1101 : ∀ b ∈ bds_1101, canon b.1 g_1101 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1101] at hb
set_option maxRecDepth 10000 in
def f_1101 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1101 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1101 : dagCheckRootsF m_1101 g_1101 bds_1101 (dagRefF 1 (dagTraceF m_1101 s_1101 3 f_1101) l_1101 0) s_1101 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1101_0 : treeBlockF 0 1 (dagCheckNodeF m_1101 g_1101 bds_1101 1 (dagTraceF m_1101 s_1101 3 f_1101) l_1101) = true := by decide +kernel
theorem nc_1101 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1101 g_1101 bds_1101 1 (dagTraceF m_1101 s_1101 3 f_1101) l_1101) k = true := (fun _ h1 h2 => treeBlockF_at nb_1101_0 h1 h2)
theorem lb_1101 : LowerBin m_1101 s_1101 g_1101 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1101 sub_1101 gl_1101 rc_1101 nc_1101
def m_1063 : Nat := packedNum_64
def s_1063 : List Nat := [packedNum_65, packedNum_66, packedNum_67, 0xcc00cc]
def g_1063 : Nat := packedNum_68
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
def m_1071 : Nat := packedNum_69
def s_1071 : List Nat := [packedNum_70, packedNum_71, packedNum_42, 0xf000f0]
def g_1071 : Nat := packedNum_72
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
def m_1217 : Nat := packedNum_73
def s_1217 : List Nat := [packedNum_74, packedNum_75, packedNum_76, packedNum_47, 0xff00ff]
def g_1217 : Nat := packedNum_77
def bds_1217 : List (Nat × List Nat × Nat × Nat) := [(m_1055, s_1055, 4, g_1055), (m_1132, s_1132, 4, g_1132), (m_1101, s_1101, 4, g_1101), (m_1063, s_1063, 4, g_1063), (m_1071, s_1071, 4, g_1071)]
theorem kn_1217 : KnownBin bds_1217 := by
  intro b hb; simp only [bds_1217, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_1055
  · exact lb_1132
  · exact lb_1101
  · exact lb_1063
  · exact lb_1071
theorem sub_1217 : ∀ b ∈ bds_1217, m_1217 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1217, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1217 : ∀ b ∈ bds_1217, canon b.1 g_1217 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1217, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1217 : Nat → Nat × Nat := unpackForestF packedNum_78 4 11
set_option maxRecDepth 10000 in
def l_1217 : Nat → Nat → Option Nat := unpackLinksF packedNum_79 packedNum_80 9 4 11 4 5
set_option maxHeartbeats 0 in
theorem rc_1217 : dagCheckRootsF m_1217 g_1217 bds_1217 (dagRefF 16 (dagTraceF m_1217 s_1217 6 f_1217) l_1217 0) s_1217 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1217_0 : treeBlockF 0 16 (dagCheckNodeF m_1217 g_1217 bds_1217 16 (dagTraceF m_1217 s_1217 6 f_1217) l_1217) = true := by decide +kernel
theorem nc_1217 : ∀ k, 0 ≤ k → k < 16 → (dagCheckNodeF m_1217 g_1217 bds_1217 16 (dagTraceF m_1217 s_1217 6 f_1217) l_1217) k = true := (fun _ h1 h2 => treeBlockF_at nb_1217_0 h1 h2)
theorem lb_1217 : LowerBin m_1217 s_1217 g_1217 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1217 sub_1217 gl_1217 rc_1217 nc_1217
def m_1125 : Nat := packedNum_81
def s_1125 : List Nat := [packedNum_82, packedNum_83, packedNum_57, packedNum_31]
def g_1125 : Nat := packedNum_84
def bds_1125 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1125 : KnownBin bds_1125 := by intro b hb; simp [bds_1125] at hb
theorem sub_1125 : ∀ b ∈ bds_1125, m_1125 &&& b.1 = b.1 := by intro b hb; simp [bds_1125] at hb
theorem gl_1125 : ∀ b ∈ bds_1125, canon b.1 g_1125 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1125] at hb
set_option maxRecDepth 10000 in
def f_1125 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1125 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1125 : dagCheckRootsF m_1125 g_1125 bds_1125 (dagRefF 1 (dagTraceF m_1125 s_1125 3 f_1125) l_1125 0) s_1125 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1125_0 : treeBlockF 0 1 (dagCheckNodeF m_1125 g_1125 bds_1125 1 (dagTraceF m_1125 s_1125 3 f_1125) l_1125) = true := by decide +kernel
theorem nc_1125 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1125 g_1125 bds_1125 1 (dagTraceF m_1125 s_1125 3 f_1125) l_1125) k = true := (fun _ h1 h2 => treeBlockF_at nb_1125_0 h1 h2)
theorem lb_1125 : LowerBin m_1125 s_1125 g_1125 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1125 sub_1125 gl_1125 rc_1125 nc_1125
def m_1224 : Nat := packedNum_85
def s_1224 : List Nat := [packedNum_86, packedNum_87, packedNum_81, packedNum_54, packedNum_28]
def g_1224 : Nat := packedNum_88
def bds_1224 : List (Nat × List Nat × Nat × Nat) := [(m_1140, s_1140, 5, g_1140), (m_1132, s_1132, 4, g_1132), (m_1125, s_1125, 4, g_1125)]
theorem kn_1224 : KnownBin bds_1224 := by
  intro b hb; simp only [bds_1224, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_1140
  · exact lb_1132
  · exact lb_1125
theorem sub_1224 : ∀ b ∈ bds_1224, m_1224 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1224, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_1224 : ∀ b ∈ bds_1224, canon b.1 g_1224 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1224, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1224 : Nat → Nat × Nat := unpackForestF packedNum_89 4 10
set_option maxRecDepth 10000 in
def l_1224 : Nat → Nat → Option Nat := unpackLinksF packedNum_90 packedNum_91 10 4 10 6 5
set_option maxHeartbeats 0 in
theorem rc_1224 : dagCheckRootsF m_1224 g_1224 bds_1224 (dagRefF 36 (dagTraceF m_1224 s_1224 6 f_1224) l_1224 0) s_1224 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1224_0 : treeBlockF 0 16 (dagCheckNodeF m_1224 g_1224 bds_1224 36 (dagTraceF m_1224 s_1224 6 f_1224) l_1224) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1224_1 : treeBlockF 16 32 (dagCheckNodeF m_1224 g_1224 bds_1224 36 (dagTraceF m_1224 s_1224 6 f_1224) l_1224) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1224_2 : treeBlockF 32 36 (dagCheckNodeF m_1224 g_1224 bds_1224 36 (dagTraceF m_1224 s_1224 6 f_1224) l_1224) = true := by decide +kernel
theorem nj_1224_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1224 g_1224 bds_1224 36 (dagTraceF m_1224 s_1224 6 f_1224) l_1224) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1224_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1224_1 h1 h2)
theorem nj_1224_2 : ∀ k, 0 ≤ k → k < 36 → (dagCheckNodeF m_1224 g_1224 bds_1224 36 (dagTraceF m_1224 s_1224 6 f_1224) l_1224) k = true := block_join nj_1224_1 (fun _ h1 h2 => treeBlockF_at nb_1224_2 h1 h2)
theorem nc_1224 : ∀ k, 0 ≤ k → k < 36 → (dagCheckNodeF m_1224 g_1224 bds_1224 36 (dagTraceF m_1224 s_1224 6 f_1224) l_1224) k = true := nj_1224_2
theorem lb_1224 : LowerBin m_1224 s_1224 g_1224 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1224 sub_1224 gl_1224 rc_1224 nc_1224
def m_1204 : Nat := packedNum_92
def s_1204 : List Nat := [packedNum_93, packedNum_94, packedNum_50, packedNum_19, 0xaaaaaaaa]
def g_1204 : Nat := packedNum_95
def bds_1204 : List (Nat × List Nat × Nat × Nat) := [(m_1079, s_1079, 5, g_1079)]
theorem kn_1204 : KnownBin bds_1204 := by
  intro b hb; simp only [bds_1204, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1079
theorem sub_1204 : ∀ b ∈ bds_1204, m_1204 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1204, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1204 : ∀ b ∈ bds_1204, canon b.1 g_1204 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1204, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1204 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1204 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1204 : dagCheckRootsF m_1204 g_1204 bds_1204 (dagRefF 0 (dagTraceF m_1204 s_1204 5 f_1204) l_1204 0) s_1204 5 = true := by decide +kernel
theorem nc_1204 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1204 g_1204 bds_1204 0 (dagTraceF m_1204 s_1204 5 f_1204) l_1204) k = true := by omega
theorem lb_1204 : LowerBin m_1204 s_1204 g_1204 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1204 sub_1204 gl_1204 rc_1204 nc_1204
def m_1033 : Nat := packedNum_93
def s_1033 : List Nat := [packedNum_96, packedNum_51, packedNum_15, 0x22222222]
def g_1033 : Nat := packedNum_97
def bds_1033 : List (Nat × List Nat × Nat × Nat) := [(m_684, s_684, 4, g_684)]
theorem kn_1033 : KnownBin bds_1033 := by
  intro b hb; simp only [bds_1033, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_684
theorem sub_1033 : ∀ b ∈ bds_1033, m_1033 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1033, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1033 : ∀ b ∈ bds_1033, canon b.1 g_1033 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1033, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1033 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1033 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1033 : dagCheckRootsF m_1033 g_1033 bds_1033 (dagRefF 0 (dagTraceF m_1033 s_1033 4 f_1033) l_1033 0) s_1033 4 = true := by decide +kernel
theorem nc_1033 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1033 g_1033 bds_1033 0 (dagTraceF m_1033 s_1033 4 f_1033) l_1033) k = true := by omega
theorem lb_1033 : LowerBin m_1033 s_1033 g_1033 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1033 sub_1033 gl_1033 rc_1033 nc_1033
def m_1209 : Nat := packedNum_98
def s_1209 : List Nat := [packedNum_99, packedNum_100, packedNum_75, packedNum_23, 0x33333333]
def g_1209 : Nat := packedNum_101
def bds_1209 : List (Nat × List Nat × Nat × Nat) := [(m_1033, s_1033, 5, g_1033)]
theorem kn_1209 : KnownBin bds_1209 := by
  intro b hb; simp only [bds_1209, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1033
theorem sub_1209 : ∀ b ∈ bds_1209, m_1209 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1209, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1209 : ∀ b ∈ bds_1209, canon b.1 g_1209 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1209, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1209 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1209 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1209 : dagCheckRootsF m_1209 g_1209 bds_1209 (dagRefF 0 (dagTraceF m_1209 s_1209 5 f_1209) l_1209 0) s_1209 5 = true := by decide +kernel
theorem nc_1209 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1209 g_1209 bds_1209 0 (dagTraceF m_1209 s_1209 5 f_1209) l_1209) k = true := by omega
theorem lb_1209 : LowerBin m_1209 s_1209 g_1209 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1209 sub_1209 gl_1209 rc_1209 nc_1209
def m_1213 : Nat := packedNum_102
def s_1213 : List Nat := [packedNum_103, packedNum_100, packedNum_76, packedNum_46, 0xf0f0f0f]
def g_1213 : Nat := packedNum_104
def bds_1213 : List (Nat × List Nat × Nat × Nat) := [(m_1125, s_1125, 4, g_1125)]
theorem kn_1213 : KnownBin bds_1213 := by
  intro b hb; simp only [bds_1213, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1125
theorem sub_1213 : ∀ b ∈ bds_1213, m_1213 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1213, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1213 : ∀ b ∈ bds_1213, canon b.1 g_1213 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1213, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1213 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1213 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1213 : dagCheckRootsF m_1213 g_1213 bds_1213 (dagRefF 0 (dagTraceF m_1213 s_1213 4 f_1213) l_1213 0) s_1213 4 = true := by decide +kernel
theorem nc_1213 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1213 g_1213 bds_1213 0 (dagTraceF m_1213 s_1213 4 f_1213) l_1213) k = true := by omega
theorem lb_1213 : LowerBin m_1213 s_1213 g_1213 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1213 sub_1213 gl_1213 rc_1213 nc_1213
def m_1212 : Nat := packedNum_105
def s_1212 : List Nat := [packedNum_106, packedNum_107, packedNum_69, packedNum_39, 0xf0f0f0f0]
def g_1212 : Nat := packedNum_108
def bds_1212 : List (Nat × List Nat × Nat × Nat) := [(m_1094, s_1094, 4, g_1094)]
theorem kn_1212 : KnownBin bds_1212 := by
  intro b hb; simp only [bds_1212, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1094
theorem sub_1212 : ∀ b ∈ bds_1212, m_1212 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1212, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1212 : ∀ b ∈ bds_1212, canon b.1 g_1212 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1212, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1212 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1212 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1212 : dagCheckRootsF m_1212 g_1212 bds_1212 (dagRefF 0 (dagTraceF m_1212 s_1212 4 f_1212) l_1212 0) s_1212 4 = true := by decide +kernel
theorem nc_1212 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1212 g_1212 bds_1212 0 (dagTraceF m_1212 s_1212 4 f_1212) l_1212) k = true := by omega
theorem lb_1212 : LowerBin m_1212 s_1212 g_1212 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1212 sub_1212 gl_1212 rc_1212 nc_1212
def m_1208 : Nat := packedNum_109
def s_1208 : List Nat := [packedNum_110, packedNum_111, packedNum_64, packedNum_112, 0xcccccccc]
def g_1208 : Nat := packedNum_113
def bds_1208 : List (Nat × List Nat × Nat × Nat) := [(m_1063, s_1063, 4, g_1063)]
theorem kn_1208 : KnownBin bds_1208 := by
  intro b hb; simp only [bds_1208, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1063
theorem sub_1208 : ∀ b ∈ bds_1208, m_1208 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1208, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1208 : ∀ b ∈ bds_1208, canon b.1 g_1208 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1208, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1208 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1208 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1208 : dagCheckRootsF m_1208 g_1208 bds_1208 (dagRefF 0 (dagTraceF m_1208 s_1208 4 f_1208) l_1208 0) s_1208 4 = true := by decide +kernel
theorem nc_1208 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1208 g_1208 bds_1208 0 (dagTraceF m_1208 s_1208 4 f_1208) l_1208) k = true := by omega
theorem lb_1208 : LowerBin m_1208 s_1208 g_1208 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1208 sub_1208 gl_1208 rc_1208 nc_1208
def m_1032 : Nat := packedNum_110
def s_1032 : List Nat := [packedNum_114, packedNum_65, packedNum_115, 0x44444444]
def g_1032 : Nat := packedNum_116
def bds_1032 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1032 : KnownBin bds_1032 := by intro b hb; simp [bds_1032] at hb
theorem sub_1032 : ∀ b ∈ bds_1032, m_1032 &&& b.1 = b.1 := by intro b hb; simp [bds_1032] at hb
theorem gl_1032 : ∀ b ∈ bds_1032, canon b.1 g_1032 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1032] at hb
set_option maxRecDepth 10000 in
def f_1032 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1032 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1032 : dagCheckRootsF m_1032 g_1032 bds_1032 (dagRefF 1 (dagTraceF m_1032 s_1032 3 f_1032) l_1032 0) s_1032 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1032_0 : treeBlockF 0 1 (dagCheckNodeF m_1032 g_1032 bds_1032 1 (dagTraceF m_1032 s_1032 3 f_1032) l_1032) = true := by decide +kernel
theorem nc_1032 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1032 g_1032 bds_1032 1 (dagTraceF m_1032 s_1032 3 f_1032) l_1032) k = true := (fun _ h1 h2 => treeBlockF_at nb_1032_0 h1 h2)
theorem lb_1032 : LowerBin m_1032 s_1032 g_1032 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1032 sub_1032 gl_1032 rc_1032 nc_1032
def m_1205 : Nat := packedNum_117
def s_1205 : List Nat := [packedNum_99, packedNum_103, packedNum_74, packedNum_45, 0x55555555]
def g_1205 : Nat := packedNum_118
def bds_1205 : List (Nat × List Nat × Nat × Nat) := [(m_1032, s_1032, 4, g_1032)]
theorem kn_1205 : KnownBin bds_1205 := by
  intro b hb; simp only [bds_1205, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1032
theorem sub_1205 : ∀ b ∈ bds_1205, m_1205 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1205, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1205 : ∀ b ∈ bds_1205, canon b.1 g_1205 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1205, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1205 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1205 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1205 : dagCheckRootsF m_1205 g_1205 bds_1205 (dagRefF 0 (dagTraceF m_1205 s_1205 4 f_1205) l_1205 0) s_1205 4 = true := by decide +kernel
theorem nc_1205 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1205 g_1205 bds_1205 0 (dagTraceF m_1205 s_1205 4 f_1205) l_1205) k = true := by omega
theorem lb_1205 : LowerBin m_1205 s_1205 g_1205 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1205 sub_1205 gl_1205 rc_1205 nc_1205
def m_1239 : Nat := packedNum_13
def s_1239 : List Nat := [packedNum_117, packedNum_98, packedNum_102, packedNum_73, packedNum_44, 0xffffffff]
def g_1239 : Nat := packedNum_119
def bds_1239 : List (Nat × List Nat × Nat × Nat) := [(m_1221, s_1221, 7, g_1221), (m_1217, s_1217, 7, g_1217), (m_1224, s_1224, 7, g_1224), (m_1204, s_1204, 6, g_1204), (m_1209, s_1209, 6, g_1209), (m_1213, s_1213, 5, g_1213), (m_1212, s_1212, 5, g_1212), (m_1208, s_1208, 5, g_1208), (m_1205, s_1205, 5, g_1205), (m_1033, s_1033, 5, g_1033)]
theorem kn_1239 : KnownBin bds_1239 := by
  intro b hb; simp only [bds_1239, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1221
  · exact lb_1217
  · exact lb_1224
  · exact lb_1204
  · exact lb_1209
  · exact lb_1213
  · exact lb_1212
  · exact lb_1208
  · exact lb_1205
  · exact lb_1033
theorem sub_1239 : ∀ b ∈ bds_1239, m_1239 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1239, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1239 : ∀ b ∈ bds_1239, canon b.1 g_1239 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1239, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1239 : Nat → Nat × Nat := unpackForestF packedNum_120 3 11
set_option maxRecDepth 10000 in
def l_1239 : Nat → Nat → Option Nat := unpackLinksF packedNum_121 packedNum_122 7 3 11 3 4
set_option maxHeartbeats 0 in
theorem rc_1239 : dagCheckRootsF m_1239 g_1239 bds_1239 (dagRefF 8 (dagTraceF m_1239 s_1239 8 f_1239) l_1239 0) s_1239 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1239_0 : treeBlockF 0 8 (dagCheckNodeF m_1239 g_1239 bds_1239 8 (dagTraceF m_1239 s_1239 8 f_1239) l_1239) = true := by decide +kernel
theorem nc_1239 : ∀ k, 0 ≤ k → k < 8 → (dagCheckNodeF m_1239 g_1239 bds_1239 8 (dagTraceF m_1239 s_1239 8 f_1239) l_1239) k = true := (fun _ h1 h2 => treeBlockF_at nb_1239_0 h1 h2)
theorem lb_1239 : LowerBin m_1239 s_1239 g_1239 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1239 sub_1239 gl_1239 rc_1239 nc_1239
def m_1136 : Nat := packedNum_123
def s_1136 : List Nat := [packedNum_124, packedNum_125, packedNum_126, packedNum_127]
def g_1136 : Nat := packedNum_128
def bds_1136 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1136 : KnownBin bds_1136 := by intro b hb; simp [bds_1136] at hb
theorem sub_1136 : ∀ b ∈ bds_1136, m_1136 &&& b.1 = b.1 := by intro b hb; simp [bds_1136] at hb
theorem gl_1136 : ∀ b ∈ bds_1136, canon b.1 g_1136 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1136] at hb
set_option maxRecDepth 10000 in
def f_1136 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1136 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1136 : dagCheckRootsF m_1136 g_1136 bds_1136 (dagRefF 1 (dagTraceF m_1136 s_1136 4 f_1136) l_1136 0) s_1136 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1136_0 : treeBlockF 0 1 (dagCheckNodeF m_1136 g_1136 bds_1136 1 (dagTraceF m_1136 s_1136 4 f_1136) l_1136) = true := by decide +kernel
theorem nc_1136 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1136 g_1136 bds_1136 1 (dagTraceF m_1136 s_1136 4 f_1136) l_1136) k = true := (fun _ h1 h2 => treeBlockF_at nb_1136_0 h1 h2)
theorem lb_1136 : LowerBin m_1136 s_1136 g_1136 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1136 sub_1136 gl_1136 rc_1136 nc_1136
def m_1128 : Nat := packedNum_129
def s_1128 : List Nat := [packedNum_130, packedNum_131, packedNum_132, packedNum_127]
def g_1128 : Nat := packedNum_133
def bds_1128 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1128 : KnownBin bds_1128 := by intro b hb; simp [bds_1128] at hb
theorem sub_1128 : ∀ b ∈ bds_1128, m_1128 &&& b.1 = b.1 := by intro b hb; simp [bds_1128] at hb
theorem gl_1128 : ∀ b ∈ bds_1128, canon b.1 g_1128 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1128] at hb
set_option maxRecDepth 10000 in
def f_1128 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1128 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1128 : dagCheckRootsF m_1128 g_1128 bds_1128 (dagRefF 1 (dagTraceF m_1128 s_1128 3 f_1128) l_1128 0) s_1128 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1128_0 : treeBlockF 0 1 (dagCheckNodeF m_1128 g_1128 bds_1128 1 (dagTraceF m_1128 s_1128 3 f_1128) l_1128) = true := by decide +kernel
theorem nc_1128 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1128 g_1128 bds_1128 1 (dagTraceF m_1128 s_1128 3 f_1128) l_1128) k = true := (fun _ h1 h2 => treeBlockF_at nb_1128_0 h1 h2)
theorem lb_1128 : LowerBin m_1128 s_1128 g_1128 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1128 sub_1128 gl_1128 rc_1128 nc_1128
def m_1121 : Nat := packedNum_134
def s_1121 : List Nat := [packedNum_135, packedNum_136, packedNum_132, packedNum_126]
def g_1121 : Nat := packedNum_137
def bds_1121 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1121 : KnownBin bds_1121 := by intro b hb; simp [bds_1121] at hb
theorem sub_1121 : ∀ b ∈ bds_1121, m_1121 &&& b.1 = b.1 := by intro b hb; simp [bds_1121] at hb
theorem gl_1121 : ∀ b ∈ bds_1121, canon b.1 g_1121 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1121] at hb
set_option maxRecDepth 10000 in
def f_1121 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1121 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1121 : dagCheckRootsF m_1121 g_1121 bds_1121 (dagRefF 1 (dagTraceF m_1121 s_1121 3 f_1121) l_1121 0) s_1121 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1121_0 : treeBlockF 0 1 (dagCheckNodeF m_1121 g_1121 bds_1121 1 (dagTraceF m_1121 s_1121 3 f_1121) l_1121) = true := by decide +kernel
theorem nc_1121 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1121 g_1121 bds_1121 1 (dagTraceF m_1121 s_1121 3 f_1121) l_1121) k = true := (fun _ h1 h2 => treeBlockF_at nb_1121_0 h1 h2)
theorem lb_1121 : LowerBin m_1121 s_1121 g_1121 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1121 sub_1121 gl_1121 rc_1121 nc_1121
def m_1222 : Nat := packedNum_138
def s_1222 : List Nat := [packedNum_139, packedNum_140, packedNum_134, packedNum_129, packedNum_123]
def g_1222 : Nat := packedNum_141
def bds_1222 : List (Nat × List Nat × Nat × Nat) := [(m_1136, s_1136, 5, g_1136), (m_1128, s_1128, 4, g_1128), (m_1121, s_1121, 4, g_1121)]
theorem kn_1222 : KnownBin bds_1222 := by
  intro b hb; simp only [bds_1222, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_1136
  · exact lb_1128
  · exact lb_1121
theorem sub_1222 : ∀ b ∈ bds_1222, m_1222 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1222, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_1222 : ∀ b ∈ bds_1222, canon b.1 g_1222 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1222, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1222 : Nat → Nat × Nat := unpackForestF packedNum_89 4 10
set_option maxRecDepth 10000 in
def l_1222 : Nat → Nat → Option Nat := unpackLinksF packedNum_90 packedNum_91 10 4 10 6 5
set_option maxHeartbeats 0 in
theorem rc_1222 : dagCheckRootsF m_1222 g_1222 bds_1222 (dagRefF 36 (dagTraceF m_1222 s_1222 6 f_1222) l_1222 0) s_1222 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1222_0 : treeBlockF 0 16 (dagCheckNodeF m_1222 g_1222 bds_1222 36 (dagTraceF m_1222 s_1222 6 f_1222) l_1222) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1222_1 : treeBlockF 16 32 (dagCheckNodeF m_1222 g_1222 bds_1222 36 (dagTraceF m_1222 s_1222 6 f_1222) l_1222) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1222_2 : treeBlockF 32 36 (dagCheckNodeF m_1222 g_1222 bds_1222 36 (dagTraceF m_1222 s_1222 6 f_1222) l_1222) = true := by decide +kernel
theorem nj_1222_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1222 g_1222 bds_1222 36 (dagTraceF m_1222 s_1222 6 f_1222) l_1222) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1222_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1222_1 h1 h2)
theorem nj_1222_2 : ∀ k, 0 ≤ k → k < 36 → (dagCheckNodeF m_1222 g_1222 bds_1222 36 (dagTraceF m_1222 s_1222 6 f_1222) l_1222) k = true := block_join nj_1222_1 (fun _ h1 h2 => treeBlockF_at nb_1222_2 h1 h2)
theorem nc_1222 : ∀ k, 0 ≤ k → k < 36 → (dagCheckNodeF m_1222 g_1222 bds_1222 36 (dagTraceF m_1222 s_1222 6 f_1222) l_1222) k = true := nj_1222_2
theorem lb_1222 : LowerBin m_1222 s_1222 g_1222 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1222 sub_1222 gl_1222 rc_1222 nc_1222
def m_1238 : Nat := packedNum_6
def s_1238 : List Nat := [packedNum_142, packedNum_143, packedNum_144, packedNum_145, packedNum_146, packedNum_147]
def g_1238 : Nat := packedNum_148
def bds_1238 : List (Nat × List Nat × Nat × Nat) := [(m_1222, s_1222, 7, g_1222)]
theorem kn_1238 : KnownBin bds_1238 := by
  intro b hb; simp only [bds_1238, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1222
theorem sub_1238 : ∀ b ∈ bds_1238, m_1238 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1238, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1238 : ∀ b ∈ bds_1238, canon b.1 g_1238 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1238, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1238 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1238 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1238 : dagCheckRootsF m_1238 g_1238 bds_1238 (dagRefF 0 (dagTraceF m_1238 s_1238 7 f_1238) l_1238 0) s_1238 7 = true := by decide +kernel
theorem nc_1238 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1238 g_1238 bds_1238 0 (dagTraceF m_1238 s_1238 7 f_1238) l_1238) k = true := by omega
theorem lb_1238 : LowerBin m_1238 s_1238 g_1238 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1238 sub_1238 gl_1238 rc_1238 nc_1238
def m_1235 : Nat := packedNum_11
def s_1235 : List Nat := [packedNum_149, packedNum_150, packedNum_151, packedNum_152, packedNum_153, packedNum_44]
def g_1235 : Nat := packedNum_154
def bds_1235 : List (Nat × List Nat × Nat × Nat) := [(m_1221, s_1221, 7, g_1221)]
theorem kn_1235 : KnownBin bds_1235 := by
  intro b hb; simp only [bds_1235, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1221
theorem sub_1235 : ∀ b ∈ bds_1235, m_1235 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1235, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1235 : ∀ b ∈ bds_1235, canon b.1 g_1235 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1235, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1235 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1235 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1235 : dagCheckRootsF m_1235 g_1235 bds_1235 (dagRefF 0 (dagTraceF m_1235 s_1235 7 f_1235) l_1235 0) s_1235 7 = true := by decide +kernel
theorem nc_1235 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1235 g_1235 bds_1235 0 (dagTraceF m_1235 s_1235 7 f_1235) l_1235) k = true := by omega
theorem lb_1235 : LowerBin m_1235 s_1235 g_1235 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1235 sub_1235 gl_1235 rc_1235 nc_1235
def m_1233 : Nat := packedNum_10
def s_1233 : List Nat := [packedNum_155, packedNum_156, packedNum_157, packedNum_152, packedNum_158, packedNum_73]
def g_1233 : Nat := packedNum_159
def bds_1233 : List (Nat × List Nat × Nat × Nat) := [(m_1217, s_1217, 7, g_1217)]
theorem kn_1233 : KnownBin bds_1233 := by
  intro b hb; simp only [bds_1233, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1217
theorem sub_1233 : ∀ b ∈ bds_1233, m_1233 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1233, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1233 : ∀ b ∈ bds_1233, canon b.1 g_1233 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1233, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1233 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1233 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1233 : dagCheckRootsF m_1233 g_1233 bds_1233 (dagRefF 0 (dagTraceF m_1233 s_1233 7 f_1233) l_1233 0) s_1233 7 = true := by decide +kernel
theorem nc_1233 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1233 g_1233 bds_1233 0 (dagTraceF m_1233 s_1233 7 f_1233) l_1233) k = true := by omega
theorem lb_1233 : LowerBin m_1233 s_1233 g_1233 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1233 sub_1233 gl_1233 rc_1233 nc_1233
def m_1223 : Nat := packedNum_147
def s_1223 : List Nat := [packedNum_160, packedNum_161, packedNum_162, packedNum_163, packedNum_164]
def g_1223 : Nat := packedNum_165
def bds_1223 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1223 : KnownBin bds_1223 := by intro b hb; simp [bds_1223] at hb
theorem sub_1223 : ∀ b ∈ bds_1223, m_1223 &&& b.1 = b.1 := by intro b hb; simp [bds_1223] at hb
theorem gl_1223 : ∀ b ∈ bds_1223, canon b.1 g_1223 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1223] at hb
set_option maxRecDepth 10000 in
def f_1223 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxRecDepth 10000 in
def l_1223 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x1f 2 1 5 1 2
set_option maxHeartbeats 0 in
theorem rc_1223 : dagCheckRootsF m_1223 g_1223 bds_1223 (dagRefF 1 (dagTraceF m_1223 s_1223 5 f_1223) l_1223 0) s_1223 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1223_0 : treeBlockF 0 1 (dagCheckNodeF m_1223 g_1223 bds_1223 1 (dagTraceF m_1223 s_1223 5 f_1223) l_1223) = true := by decide +kernel
theorem nc_1223 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1223 g_1223 bds_1223 1 (dagTraceF m_1223 s_1223 5 f_1223) l_1223) k = true := (fun _ h1 h2 => treeBlockF_at nb_1223_0 h1 h2)
theorem lb_1223 : LowerBin m_1223 s_1223 g_1223 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1223 sub_1223 gl_1223 rc_1223 nc_1223
def m_1027 : Nat := packedNum_166
def s_1027 : List Nat := [packedNum_167, packedNum_168, packedNum_169, 0xff00]
def g_1027 : Nat := packedNum_170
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
def m_1201 : Nat := packedNum_153
def s_1201 : List Nat := [packedNum_171, packedNum_172, packedNum_173, packedNum_174, 0xffff]
def g_1201 : Nat := packedNum_175
def bds_1201 : List (Nat × List Nat × Nat × Nat) := [(m_1027, s_1027, 4, g_1027)]
theorem kn_1201 : KnownBin bds_1201 := by
  intro b hb; simp only [bds_1201, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1027
theorem sub_1201 : ∀ b ∈ bds_1201, m_1201 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1201, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1201 : ∀ b ∈ bds_1201, canon b.1 g_1201 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1201, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1201 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1201 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1201 : dagCheckRootsF m_1201 g_1201 bds_1201 (dagRefF 0 (dagTraceF m_1201 s_1201 4 f_1201) l_1201 0) s_1201 4 = true := by decide +kernel
theorem nc_1201 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1201 g_1201 bds_1201 0 (dagTraceF m_1201 s_1201 4 f_1201) l_1201) k = true := by omega
theorem lb_1201 : LowerBin m_1201 s_1201 g_1201 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1201 sub_1201 gl_1201 rc_1201 nc_1201
def m_1026 : Nat := packedNum_176
def s_1026 : List Nat := [packedNum_177, packedNum_178, packedNum_179, 0xff0000]
def g_1026 : Nat := packedNum_180
def bds_1026 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1026 : KnownBin bds_1026 := by intro b hb; simp [bds_1026] at hb
theorem sub_1026 : ∀ b ∈ bds_1026, m_1026 &&& b.1 = b.1 := by intro b hb; simp [bds_1026] at hb
theorem gl_1026 : ∀ b ∈ bds_1026, canon b.1 g_1026 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1026] at hb
set_option maxRecDepth 10000 in
def f_1026 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1026 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1026 : dagCheckRootsF m_1026 g_1026 bds_1026 (dagRefF 1 (dagTraceF m_1026 s_1026 3 f_1026) l_1026 0) s_1026 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1026_0 : treeBlockF 0 1 (dagCheckNodeF m_1026 g_1026 bds_1026 1 (dagTraceF m_1026 s_1026 3 f_1026) l_1026) = true := by decide +kernel
theorem nc_1026 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1026 g_1026 bds_1026 1 (dagTraceF m_1026 s_1026 3 f_1026) l_1026) k = true := (fun _ h1 h2 => treeBlockF_at nb_1026_0 h1 h2)
theorem lb_1026 : LowerBin m_1026 s_1026 g_1026 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1026 sub_1026 gl_1026 rc_1026 nc_1026
def m_1200 : Nat := packedNum_181
def s_1200 : List Nat := [packedNum_182, packedNum_183, packedNum_184, packedNum_176, 0xffff0000]
def g_1200 : Nat := packedNum_185
def bds_1200 : List (Nat × List Nat × Nat × Nat) := [(m_1026, s_1026, 4, g_1026)]
theorem kn_1200 : KnownBin bds_1200 := by
  intro b hb; simp only [bds_1200, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1026
theorem sub_1200 : ∀ b ∈ bds_1200, m_1200 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1200, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1200 : ∀ b ∈ bds_1200, canon b.1 g_1200 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1200, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1200 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1200 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1200 : dagCheckRootsF m_1200 g_1200 bds_1200 (dagRefF 0 (dagTraceF m_1200 s_1200 4 f_1200) l_1200 0) s_1200 4 = true := by decide +kernel
theorem nc_1200 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1200 g_1200 bds_1200 0 (dagTraceF m_1200 s_1200 4 f_1200) l_1200) k = true := by omega
theorem lb_1200 : LowerBin m_1200 s_1200 g_1200 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1200 sub_1200 gl_1200 rc_1200 nc_1200
def m_1197 : Nat := packedNum_158
def s_1197 : List Nat := [packedNum_186, packedNum_187, packedNum_188, packedNum_174, 0xff00ff]
def g_1197 : Nat := packedNum_189
def bds_1197 : List (Nat × List Nat × Nat × Nat) := [(m_1026, s_1026, 4, g_1026)]
theorem kn_1197 : KnownBin bds_1197 := by
  intro b hb; simp only [bds_1197, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1026
theorem sub_1197 : ∀ b ∈ bds_1197, m_1197 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1197, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1197 : ∀ b ∈ bds_1197, canon b.1 g_1197 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1197, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1197 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1197 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1197 : dagCheckRootsF m_1197 g_1197 bds_1197 (dagRefF 0 (dagTraceF m_1197 s_1197 4 f_1197) l_1197 0) s_1197 4 = true := by decide +kernel
theorem nc_1197 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1197 g_1197 bds_1197 0 (dagTraceF m_1197 s_1197 4 f_1197) l_1197) k = true := by omega
theorem lb_1197 : LowerBin m_1197 s_1197 g_1197 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1197 sub_1197 gl_1197 rc_1197 nc_1197
def m_1196 : Nat := packedNum_190
def s_1196 : List Nat := [packedNum_191, packedNum_192, packedNum_193, packedNum_166, 0xff00ff00]
def g_1196 : Nat := packedNum_194
def bds_1196 : List (Nat × List Nat × Nat × Nat) := [(m_1027, s_1027, 4, g_1027)]
theorem kn_1196 : KnownBin bds_1196 := by
  intro b hb; simp only [bds_1196, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1027
theorem sub_1196 : ∀ b ∈ bds_1196, m_1196 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1196, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1196 : ∀ b ∈ bds_1196, canon b.1 g_1196 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1196, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1196 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1196 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1196 : dagCheckRootsF m_1196 g_1196 bds_1196 (dagRefF 0 (dagTraceF m_1196 s_1196 4 f_1196) l_1196 0) s_1196 4 = true := by decide +kernel
theorem nc_1196 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1196 g_1196 bds_1196 0 (dagTraceF m_1196 s_1196 4 f_1196) l_1196) k = true := by omega
theorem lb_1196 : LowerBin m_1196 s_1196 g_1196 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1196 sub_1196 gl_1196 rc_1196 nc_1196
def m_959 : Nat := packedNum_195
def s_959 : List Nat := [packedNum_196, packedNum_197, packedNum_198, 0x22222222]
def g_959 : Nat := packedNum_199
def bds_959 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_959 : KnownBin bds_959 := by intro b hb; simp [bds_959] at hb
theorem sub_959 : ∀ b ∈ bds_959, m_959 &&& b.1 = b.1 := by intro b hb; simp [bds_959] at hb
theorem gl_959 : ∀ b ∈ bds_959, canon b.1 g_959 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_959] at hb
set_option maxRecDepth 10000 in
def f_959 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_959 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_959 : dagCheckRootsF m_959 g_959 bds_959 (dagRefF 1 (dagTraceF m_959 s_959 3 f_959) l_959 0) s_959 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_959_0 : treeBlockF 0 1 (dagCheckNodeF m_959 g_959 bds_959 1 (dagTraceF m_959 s_959 3 f_959) l_959) = true := by decide +kernel
theorem nc_959 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_959 g_959 bds_959 1 (dagTraceF m_959 s_959 3 f_959) l_959) k = true := (fun _ h1 h2 => treeBlockF_at nb_959_0 h1 h2)
theorem lb_959 : LowerBin m_959 s_959 g_959 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_959 sub_959 gl_959 rc_959 nc_959
def m_1189 : Nat := packedNum_200
def s_1189 : List Nat := [packedNum_201, packedNum_202, packedNum_187, packedNum_172, 0x33333333]
def g_1189 : Nat := packedNum_203
def bds_1189 : List (Nat × List Nat × Nat × Nat) := [(m_959, s_959, 4, g_959)]
theorem kn_1189 : KnownBin bds_1189 := by
  intro b hb; simp only [bds_1189, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_959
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
def m_958 : Nat := packedNum_204
def s_958 : List Nat := [packedNum_205, packedNum_206, packedNum_207, 0x44444444]
def g_958 : Nat := packedNum_208
def bds_958 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_958 : KnownBin bds_958 := by intro b hb; simp [bds_958] at hb
theorem sub_958 : ∀ b ∈ bds_958, m_958 &&& b.1 = b.1 := by intro b hb; simp [bds_958] at hb
theorem gl_958 : ∀ b ∈ bds_958, canon b.1 g_958 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_958] at hb
set_option maxRecDepth 10000 in
def f_958 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_958 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_958 : dagCheckRootsF m_958 g_958 bds_958 (dagRefF 1 (dagTraceF m_958 s_958 3 f_958) l_958 0) s_958 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_958_0 : treeBlockF 0 1 (dagCheckNodeF m_958 g_958 bds_958 1 (dagTraceF m_958 s_958 3 f_958) l_958) = true := by decide +kernel
theorem nc_958 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_958 g_958 bds_958 1 (dagTraceF m_958 s_958 3 f_958) l_958) k = true := (fun _ h1 h2 => treeBlockF_at nb_958_0 h1 h2)
theorem lb_958 : LowerBin m_958 s_958 g_958 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_958 sub_958 gl_958 rc_958 nc_958
def m_1188 : Nat := packedNum_209
def s_1188 : List Nat := [packedNum_204, packedNum_210, packedNum_211, packedNum_212, 0xcccccccc]
def g_1188 : Nat := packedNum_213
def bds_1188 : List (Nat × List Nat × Nat × Nat) := [(m_958, s_958, 4, g_958)]
theorem kn_1188 : KnownBin bds_1188 := by
  intro b hb; simp only [bds_1188, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_958
theorem sub_1188 : ∀ b ∈ bds_1188, m_1188 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1188, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1188 : ∀ b ∈ bds_1188, canon b.1 g_1188 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1188, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1188 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1188 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1188 : dagCheckRootsF m_1188 g_1188 bds_1188 (dagRefF 0 (dagTraceF m_1188 s_1188 4 f_1188) l_1188 0) s_1188 4 = true := by decide +kernel
theorem nc_1188 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1188 g_1188 bds_1188 0 (dagTraceF m_1188 s_1188 4 f_1188) l_1188) k = true := by omega
theorem lb_1188 : LowerBin m_1188 s_1188 g_1188 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1188 sub_1188 gl_1188 rc_1188 nc_1188
def m_1185 : Nat := packedNum_214
def s_1185 : List Nat := [packedNum_201, packedNum_215, packedNum_186, packedNum_171, 0x55555555]
def g_1185 : Nat := packedNum_216
def bds_1185 : List (Nat × List Nat × Nat × Nat) := [(m_958, s_958, 4, g_958)]
theorem kn_1185 : KnownBin bds_1185 := by
  intro b hb; simp only [bds_1185, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_958
theorem sub_1185 : ∀ b ∈ bds_1185, m_1185 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1185, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1185 : ∀ b ∈ bds_1185, canon b.1 g_1185 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1185, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1185 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1185 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1185 : dagCheckRootsF m_1185 g_1185 bds_1185 (dagRefF 0 (dagTraceF m_1185 s_1185 4 f_1185) l_1185 0) s_1185 4 = true := by decide +kernel
theorem nc_1185 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1185 g_1185 bds_1185 0 (dagTraceF m_1185 s_1185 4 f_1185) l_1185) k = true := by omega
theorem lb_1185 : LowerBin m_1185 s_1185 g_1185 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1185 sub_1185 gl_1185 rc_1185 nc_1185
def m_1184 : Nat := packedNum_217
def s_1184 : List Nat := [packedNum_195, packedNum_218, packedNum_219, packedNum_220, 0xaaaaaaaa]
def g_1184 : Nat := packedNum_221
def bds_1184 : List (Nat × List Nat × Nat × Nat) := [(m_959, s_959, 4, g_959)]
theorem kn_1184 : KnownBin bds_1184 := by
  intro b hb; simp only [bds_1184, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_959
theorem sub_1184 : ∀ b ∈ bds_1184, m_1184 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1184, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1184 : ∀ b ∈ bds_1184, canon b.1 g_1184 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1184, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1184 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1184 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1184 : dagCheckRootsF m_1184 g_1184 bds_1184 (dagRefF 0 (dagTraceF m_1184 s_1184 4 f_1184) l_1184 0) s_1184 4 = true := by decide +kernel
theorem nc_1184 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1184 g_1184 bds_1184 0 (dagTraceF m_1184 s_1184 4 f_1184) l_1184) k = true := by omega
theorem lb_1184 : LowerBin m_1184 s_1184 g_1184 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1184 sub_1184 gl_1184 rc_1184 nc_1184
def m_1237 : Nat := packedNum_12
def s_1237 : List Nat := [packedNum_214, packedNum_200, packedNum_222, packedNum_158, packedNum_153, 0xffffffff]
def g_1237 : Nat := packedNum_223
def bds_1237 : List (Nat × List Nat × Nat × Nat) := [(m_1223, s_1223, 6, g_1223), (m_1201, s_1201, 5, g_1201), (m_1200, s_1200, 5, g_1200), (m_1197, s_1197, 5, g_1197), (m_1196, s_1196, 5, g_1196), (m_1189, s_1189, 5, g_1189), (m_1188, s_1188, 5, g_1188), (m_1185, s_1185, 5, g_1185), (m_1184, s_1184, 5, g_1184)]
theorem kn_1237 : KnownBin bds_1237 := by
  intro b hb; simp only [bds_1237, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1223
  · exact lb_1201
  · exact lb_1200
  · exact lb_1197
  · exact lb_1196
  · exact lb_1189
  · exact lb_1188
  · exact lb_1185
  · exact lb_1184
theorem sub_1237 : ∀ b ∈ bds_1237, m_1237 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1237, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1237 : ∀ b ∈ bds_1237, canon b.1 g_1237 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1237, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1237 : Nat → Nat × Nat := unpackForestF 0x3f3f 1 6
set_option maxRecDepth 10000 in
def l_1237 : Nat → Nat → Option Nat := unpackLinksF 0x119 0x3f3f 3 1 6 1 2
set_option maxHeartbeats 0 in
theorem rc_1237 : dagCheckRootsF m_1237 g_1237 bds_1237 (dagRefF 2 (dagTraceF m_1237 s_1237 7 f_1237) l_1237 0) s_1237 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1237_0 : treeBlockF 0 2 (dagCheckNodeF m_1237 g_1237 bds_1237 2 (dagTraceF m_1237 s_1237 7 f_1237) l_1237) = true := by decide +kernel
theorem nc_1237 : ∀ k, 0 ≤ k → k < 2 → (dagCheckNodeF m_1237 g_1237 bds_1237 2 (dagTraceF m_1237 s_1237 7 f_1237) l_1237) k = true := (fun _ h1 h2 => treeBlockF_at nb_1237_0 h1 h2)
theorem lb_1237 : LowerBin m_1237 s_1237 g_1237 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1237 sub_1237 gl_1237 rc_1237 nc_1237
def m_1236 : Nat := packedNum_5
def s_1236 : List Nat := [packedNum_224, packedNum_225, packedNum_226, packedNum_227, packedNum_228, packedNum_85]
def g_1236 : Nat := packedNum_229
def bds_1236 : List (Nat × List Nat × Nat × Nat) := [(m_1224, s_1224, 7, g_1224)]
theorem kn_1236 : KnownBin bds_1236 := by
  intro b hb; simp only [bds_1236, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1224
theorem sub_1236 : ∀ b ∈ bds_1236, m_1236 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1236, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1236 : ∀ b ∈ bds_1236, canon b.1 g_1236 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1236, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1236 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1236 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1236 : dagCheckRootsF m_1236 g_1236 bds_1236 (dagRefF 0 (dagTraceF m_1236 s_1236 6 f_1236) l_1236 0) s_1236 6 = true := by decide +kernel
theorem nc_1236 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1236 g_1236 bds_1236 0 (dagTraceF m_1236 s_1236 6 f_1236) l_1236) k = true := by omega
theorem lb_1236 : LowerBin m_1236 s_1236 g_1236 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1236 sub_1236 gl_1236 rc_1236 nc_1236
def m_1229 : Nat := packedNum_8
def s_1229 : List Nat := [packedNum_230, packedNum_231, packedNum_156, packedNum_150, packedNum_200, packedNum_98]
def g_1229 : Nat := packedNum_232
def bds_1229 : List (Nat × List Nat × Nat × Nat) := [(m_1209, s_1209, 6, g_1209)]
theorem kn_1229 : KnownBin bds_1229 := by
  intro b hb; simp only [bds_1229, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1209
theorem sub_1229 : ∀ b ∈ bds_1229, m_1229 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1229, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1229 : ∀ b ∈ bds_1229, canon b.1 g_1229 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1229, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1229 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1229 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1229 : dagCheckRootsF m_1229 g_1229 bds_1229 (dagRefF 0 (dagTraceF m_1229 s_1229 6 f_1229) l_1229 0) s_1229 6 = true := by decide +kernel
theorem nc_1229 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1229 g_1229 bds_1229 0 (dagTraceF m_1229 s_1229 6 f_1229) l_1229) k = true := by omega
theorem lb_1229 : LowerBin m_1229 s_1229 g_1229 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1229 sub_1229 gl_1229 rc_1229 nc_1229
def m_1226 : Nat := packedNum_0
def s_1226 : List Nat := [packedNum_233, packedNum_234, packedNum_235, packedNum_236, packedNum_217, packedNum_92]
def g_1226 : Nat := packedNum_237
def bds_1226 : List (Nat × List Nat × Nat × Nat) := [(m_1204, s_1204, 6, g_1204)]
theorem kn_1226 : KnownBin bds_1226 := by
  intro b hb; simp only [bds_1226, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1204
theorem sub_1226 : ∀ b ∈ bds_1226, m_1226 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1226, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1226 : ∀ b ∈ bds_1226, canon b.1 g_1226 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1226, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1226 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1226 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1226 : dagCheckRootsF m_1226 g_1226 bds_1226 (dagRefF 0 (dagTraceF m_1226 s_1226 6 f_1226) l_1226 0) s_1226 6 = true := by decide +kernel
theorem nc_1226 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1226 g_1226 bds_1226 0 (dagTraceF m_1226 s_1226 6 f_1226) l_1226) k = true := by omega
theorem lb_1226 : LowerBin m_1226 s_1226 g_1226 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1226 sub_1226 gl_1226 rc_1226 nc_1226
def m_924 : Nat := packedNum_238
def s_924 : List Nat := [packedNum_239, packedNum_240, packedNum_241, packedNum_20]
def g_924 : Nat := packedNum_242
def bds_924 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_924 : KnownBin bds_924 := by intro b hb; simp [bds_924] at hb
theorem sub_924 : ∀ b ∈ bds_924, m_924 &&& b.1 = b.1 := by intro b hb; simp [bds_924] at hb
theorem gl_924 : ∀ b ∈ bds_924, canon b.1 g_924 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_924] at hb
set_option maxRecDepth 10000 in
def f_924 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_924 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_924 : dagCheckRootsF m_924 g_924 bds_924 (dagRefF 1 (dagTraceF m_924 s_924 3 f_924) l_924 0) s_924 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_924_0 : treeBlockF 0 1 (dagCheckNodeF m_924 g_924 bds_924 1 (dagTraceF m_924 s_924 3 f_924) l_924) = true := by decide +kernel
theorem nc_924 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_924 g_924 bds_924 1 (dagTraceF m_924 s_924 3 f_924) l_924) k = true := (fun _ h1 h2 => treeBlockF_at nb_924_0 h1 h2)
theorem lb_924 : LowerBin m_924 s_924 g_924 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_924 sub_924 gl_924 rc_924 nc_924
def m_1148 : Nat := packedNum_234
def s_1148 : List Nat := [packedNum_243, packedNum_244, packedNum_238, packedNum_218, packedNum_94]
def g_1148 : Nat := packedNum_245
def bds_1148 : List (Nat × List Nat × Nat × Nat) := [(m_924, s_924, 4, g_924)]
theorem kn_1148 : KnownBin bds_1148 := by
  intro b hb; simp only [bds_1148, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_924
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
def m_912 : Nat := packedNum_246
def s_912 : List Nat := [packedNum_247, packedNum_248, packedNum_249, packedNum_66]
def g_912 : Nat := packedNum_250
def bds_912 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_912 : KnownBin bds_912 := by intro b hb; simp [bds_912] at hb
theorem sub_912 : ∀ b ∈ bds_912, m_912 &&& b.1 = b.1 := by intro b hb; simp [bds_912] at hb
theorem gl_912 : ∀ b ∈ bds_912, canon b.1 g_912 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_912] at hb
set_option maxRecDepth 10000 in
def f_912 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_912 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_912 : dagCheckRootsF m_912 g_912 bds_912 (dagRefF 1 (dagTraceF m_912 s_912 3 f_912) l_912 0) s_912 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_912_0 : treeBlockF 0 1 (dagCheckNodeF m_912 g_912 bds_912 1 (dagTraceF m_912 s_912 3 f_912) l_912) = true := by decide +kernel
theorem nc_912 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_912 g_912 bds_912 1 (dagTraceF m_912 s_912 3 f_912) l_912) k = true := (fun _ h1 h2 => treeBlockF_at nb_912_0 h1 h2)
theorem lb_912 : LowerBin m_912 s_912 g_912 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_912 sub_912 gl_912 rc_912 nc_912
def m_1152 : Nat := packedNum_251
def s_1152 : List Nat := [packedNum_252, packedNum_246, packedNum_253, packedNum_210, packedNum_111]
def g_1152 : Nat := packedNum_254
def bds_1152 : List (Nat × List Nat × Nat × Nat) := [(m_912, s_912, 4, g_912)]
theorem kn_1152 : KnownBin bds_1152 := by
  intro b hb; simp only [bds_1152, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_912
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
def m_1211 : Nat := packedNum_144
def s_1211 : List Nat := [packedNum_255, packedNum_256, packedNum_257, packedNum_258, packedNum_162]
def g_1211 : Nat := packedNum_259
def bds_1211 : List (Nat × List Nat × Nat × Nat) := [(m_1121, s_1121, 4, g_1121)]
theorem kn_1211 : KnownBin bds_1211 := by
  intro b hb; simp only [bds_1211, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1121
theorem sub_1211 : ∀ b ∈ bds_1211, m_1211 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1211, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1211 : ∀ b ∈ bds_1211, canon b.1 g_1211 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1211, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1211 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1211 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1211 : dagCheckRootsF m_1211 g_1211 bds_1211 (dagRefF 0 (dagTraceF m_1211 s_1211 4 f_1211) l_1211 0) s_1211 4 = true := by decide +kernel
theorem nc_1211 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1211 g_1211 bds_1211 0 (dagTraceF m_1211 s_1211 4 f_1211) l_1211) k = true := by omega
theorem lb_1211 : LowerBin m_1211 s_1211 g_1211 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1211 sub_1211 gl_1211 rc_1211 nc_1211
def m_1231 : Nat := packedNum_9
def s_1231 : List Nat := [packedNum_260, packedNum_231, packedNum_157, packedNum_151, packedNum_222, packedNum_102]
def g_1231 : Nat := packedNum_261
def bds_1231 : List (Nat × List Nat × Nat × Nat) := [(m_1213, s_1213, 5, g_1213), (m_1148, s_1148, 5, g_1148), (m_1152, s_1152, 5, g_1152), (m_1211, s_1211, 5, g_1211)]
theorem kn_1231 : KnownBin bds_1231 := by
  intro b hb; simp only [bds_1231, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_1213
  · exact lb_1148
  · exact lb_1152
  · exact lb_1211
theorem sub_1231 : ∀ b ∈ bds_1231, m_1231 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1231, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1231 : ∀ b ∈ bds_1231, canon b.1 g_1231 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1231, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1231 : Nat → Nat × Nat := unpackForestF 0x3f 1 6
set_option maxRecDepth 10000 in
def l_1231 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x3f 2 1 6 1 2
set_option maxHeartbeats 0 in
theorem rc_1231 : dagCheckRootsF m_1231 g_1231 bds_1231 (dagRefF 1 (dagTraceF m_1231 s_1231 6 f_1231) l_1231 0) s_1231 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1231_0 : treeBlockF 0 1 (dagCheckNodeF m_1231 g_1231 bds_1231 1 (dagTraceF m_1231 s_1231 6 f_1231) l_1231) = true := by decide +kernel
theorem nc_1231 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1231 g_1231 bds_1231 1 (dagTraceF m_1231 s_1231 6 f_1231) l_1231) k = true := (fun _ h1 h2 => treeBlockF_at nb_1231_0 h1 h2)
theorem lb_1231 : LowerBin m_1231 s_1231 g_1231 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1231 sub_1231 gl_1231 rc_1231 nc_1231
def m_1144 : Nat := packedNum_262
def s_1144 : List Nat := [packedNum_252, packedNum_263, packedNum_264, packedNum_204, packedNum_110]
def g_1144 : Nat := packedNum_265
def bds_1144 : List (Nat × List Nat × Nat × Nat) := [(m_1032, s_1032, 4, g_1032)]
theorem kn_1144 : KnownBin bds_1144 := by
  intro b hb; simp only [bds_1144, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1032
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
def m_1082 : Nat := packedNum_266
def s_1082 : List Nat := [packedNum_267, packedNum_268, packedNum_269, packedNum_270]
def g_1082 : Nat := packedNum_271
def bds_1082 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1082 : KnownBin bds_1082 := by intro b hb; simp [bds_1082] at hb
theorem sub_1082 : ∀ b ∈ bds_1082, m_1082 &&& b.1 = b.1 := by intro b hb; simp [bds_1082] at hb
theorem gl_1082 : ∀ b ∈ bds_1082, canon b.1 g_1082 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1082] at hb
set_option maxRecDepth 10000 in
def f_1082 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1082 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1082 : dagCheckRootsF m_1082 g_1082 bds_1082 (dagRefF 1 (dagTraceF m_1082 s_1082 3 f_1082) l_1082 0) s_1082 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1082_0 : treeBlockF 0 1 (dagCheckNodeF m_1082 g_1082 bds_1082 1 (dagTraceF m_1082 s_1082 3 f_1082) l_1082) = true := by decide +kernel
theorem nc_1082 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1082 g_1082 bds_1082 1 (dagTraceF m_1082 s_1082 3 f_1082) l_1082) k = true := (fun _ h1 h2 => treeBlockF_at nb_1082_0 h1 h2)
theorem lb_1082 : LowerBin m_1082 s_1082 g_1082 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1082 sub_1082 gl_1082 rc_1082 nc_1082
def m_1206 : Nat := packedNum_272
def s_1206 : List Nat := [packedNum_273, packedNum_274, packedNum_275, packedNum_266, packedNum_276]
def g_1206 : Nat := packedNum_271
def bds_1206 : List (Nat × List Nat × Nat × Nat) := [(m_1082, s_1082, 4, g_1082)]
theorem kn_1206 : KnownBin bds_1206 := by
  intro b hb; simp only [bds_1206, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1082
theorem sub_1206 : ∀ b ∈ bds_1206, m_1206 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1206, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1206 : ∀ b ∈ bds_1206, canon b.1 g_1206 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1206, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1206 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1206 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1206 : dagCheckRootsF m_1206 g_1206 bds_1206 (dagRefF 0 (dagTraceF m_1206 s_1206 4 f_1206) l_1206 0) s_1206 4 = true := by decide +kernel
theorem nc_1206 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1206 g_1206 bds_1206 0 (dagTraceF m_1206 s_1206 4 f_1206) l_1206) k = true := by omega
theorem lb_1206 : LowerBin m_1206 s_1206 g_1206 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1206 sub_1206 gl_1206 rc_1206 nc_1206
def m_1160 : Nat := packedNum_277
def s_1160 : List Nat := [packedNum_263, packedNum_246, packedNum_278, packedNum_211, packedNum_64]
def g_1160 : Nat := packedNum_279
def bds_1160 : List (Nat × List Nat × Nat × Nat) := [(m_1063, s_1063, 4, g_1063)]
theorem kn_1160 : KnownBin bds_1160 := by
  intro b hb; simp only [bds_1160, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1063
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
def m_1172 : Nat := packedNum_280
def s_1172 : List Nat := [packedNum_264, packedNum_253, packedNum_278, packedNum_212, packedNum_112]
def g_1172 : Nat := packedNum_281
def bds_1172 : List (Nat × List Nat × Nat × Nat) := [(m_1082, s_1082, 4, g_1082)]
theorem kn_1172 : KnownBin bds_1172 := by
  intro b hb; simp only [bds_1172, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1082
theorem sub_1172 : ∀ b ∈ bds_1172, m_1172 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1172, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1172 : ∀ b ∈ bds_1172, canon b.1 g_1172 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1172, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1172 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1172 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1172 : dagCheckRootsF m_1172 g_1172 bds_1172 (dagRefF 0 (dagTraceF m_1172 s_1172 4 f_1172) l_1172 0) s_1172 4 = true := by decide +kernel
theorem nc_1172 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1172 g_1172 bds_1172 0 (dagTraceF m_1172 s_1172 4 f_1172) l_1172) k = true := by omega
theorem lb_1172 : LowerBin m_1172 s_1172 g_1172 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1172 sub_1172 gl_1172 rc_1172 nc_1172
def m_1228 : Nat := packedNum_1
def s_1228 : List Nat := [packedNum_262, packedNum_251, packedNum_277, packedNum_280, packedNum_209, packedNum_109]
def g_1228 : Nat := packedNum_282
def bds_1228 : List (Nat × List Nat × Nat × Nat) := [(m_1208, s_1208, 5, g_1208), (m_1144, s_1144, 5, g_1144), (m_1206, s_1206, 5, g_1206), (m_1160, s_1160, 5, g_1160), (m_1172, s_1172, 5, g_1172)]
theorem kn_1228 : KnownBin bds_1228 := by
  intro b hb; simp only [bds_1228, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_1208
  · exact lb_1144
  · exact lb_1206
  · exact lb_1160
  · exact lb_1172
theorem sub_1228 : ∀ b ∈ bds_1228, m_1228 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1228, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1228 : ∀ b ∈ bds_1228, canon b.1 g_1228 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1228, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1228 : Nat → Nat × Nat := unpackForestF 0x3f 1 6
set_option maxRecDepth 10000 in
def l_1228 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x3f 2 1 6 1 2
set_option maxHeartbeats 0 in
theorem rc_1228 : dagCheckRootsF m_1228 g_1228 bds_1228 (dagRefF 1 (dagTraceF m_1228 s_1228 6 f_1228) l_1228 0) s_1228 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1228_0 : treeBlockF 0 1 (dagCheckNodeF m_1228 g_1228 bds_1228 1 (dagTraceF m_1228 s_1228 6 f_1228) l_1228) = true := by decide +kernel
theorem nc_1228 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1228 g_1228 bds_1228 1 (dagTraceF m_1228 s_1228 6 f_1228) l_1228) k = true := (fun _ h1 h2 => treeBlockF_at nb_1228_0 h1 h2)
theorem lb_1228 : LowerBin m_1228 s_1228 g_1228 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1228 sub_1228 gl_1228 rc_1228 nc_1228
def m_1090 : Nat := packedNum_283
def s_1090 : List Nat := [packedNum_284, packedNum_285, packedNum_286, packedNum_287]
def g_1090 : Nat := packedNum_288
def bds_1090 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1090 : KnownBin bds_1090 := by intro b hb; simp [bds_1090] at hb
theorem sub_1090 : ∀ b ∈ bds_1090, m_1090 &&& b.1 = b.1 := by intro b hb; simp [bds_1090] at hb
theorem gl_1090 : ∀ b ∈ bds_1090, canon b.1 g_1090 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1090] at hb
set_option maxRecDepth 10000 in
def f_1090 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_1090 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_1090 : dagCheckRootsF m_1090 g_1090 bds_1090 (dagRefF 1 (dagTraceF m_1090 s_1090 3 f_1090) l_1090 0) s_1090 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1090_0 : treeBlockF 0 1 (dagCheckNodeF m_1090 g_1090 bds_1090 1 (dagTraceF m_1090 s_1090 3 f_1090) l_1090) = true := by decide +kernel
theorem nc_1090 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_1090 g_1090 bds_1090 1 (dagTraceF m_1090 s_1090 3 f_1090) l_1090) k = true := (fun _ h1 h2 => treeBlockF_at nb_1090_0 h1 h2)
theorem lb_1090 : LowerBin m_1090 s_1090 g_1090 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1090 sub_1090 gl_1090 rc_1090 nc_1090
def m_1219 : Nat := packedNum_146
def s_1219 : List Nat := [packedNum_289, packedNum_290, packedNum_258, packedNum_291, packedNum_164]
def g_1219 : Nat := packedNum_292
def bds_1219 : List (Nat × List Nat × Nat × Nat) := [(m_1136, s_1136, 5, g_1136), (m_1082, s_1082, 4, g_1082), (m_1090, s_1090, 4, g_1090)]
theorem kn_1219 : KnownBin bds_1219 := by
  intro b hb; simp only [bds_1219, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_1136
  · exact lb_1082
  · exact lb_1090
theorem sub_1219 : ∀ b ∈ bds_1219, m_1219 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1219, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_1219 : ∀ b ∈ bds_1219, canon b.1 g_1219 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1219, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1219 : Nat → Nat × Nat := unpackForestF packedNum_293 5 10
set_option maxRecDepth 10000 in
def l_1219 : Nat → Nat → Option Nat := unpackLinksF packedNum_294 packedNum_295 10 4 10 6 5
set_option maxHeartbeats 0 in
theorem rc_1219 : dagCheckRootsF m_1219 g_1219 bds_1219 (dagRefF 36 (dagTraceF m_1219 s_1219 6 f_1219) l_1219 0) s_1219 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1219_0 : treeBlockF 0 16 (dagCheckNodeF m_1219 g_1219 bds_1219 36 (dagTraceF m_1219 s_1219 6 f_1219) l_1219) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1219_1 : treeBlockF 16 32 (dagCheckNodeF m_1219 g_1219 bds_1219 36 (dagTraceF m_1219 s_1219 6 f_1219) l_1219) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1219_2 : treeBlockF 32 36 (dagCheckNodeF m_1219 g_1219 bds_1219 36 (dagTraceF m_1219 s_1219 6 f_1219) l_1219) = true := by decide +kernel
theorem nj_1219_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1219 g_1219 bds_1219 36 (dagTraceF m_1219 s_1219 6 f_1219) l_1219) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1219_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1219_1 h1 h2)
theorem nj_1219_2 : ∀ k, 0 ≤ k → k < 36 → (dagCheckNodeF m_1219 g_1219 bds_1219 36 (dagTraceF m_1219 s_1219 6 f_1219) l_1219) k = true := block_join nj_1219_1 (fun _ h1 h2 => treeBlockF_at nb_1219_2 h1 h2)
theorem nc_1219 : ∀ k, 0 ≤ k → k < 36 → (dagCheckNodeF m_1219 g_1219 bds_1219 36 (dagTraceF m_1219 s_1219 6 f_1219) l_1219) k = true := nj_1219_2
theorem lb_1219 : LowerBin m_1219 s_1219 g_1219 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1219 sub_1219 gl_1219 rc_1219 nc_1219
def m_1216 : Nat := packedNum_296
def s_1216 : List Nat := [packedNum_297, packedNum_298, packedNum_299, packedNum_34, 0xff00ff00]
def g_1216 : Nat := packedNum_300
def bds_1216 : List (Nat × List Nat × Nat × Nat) := [(m_1102, s_1102, 4, g_1102)]
theorem kn_1216 : KnownBin bds_1216 := by
  intro b hb; simp only [bds_1216, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1102
theorem sub_1216 : ∀ b ∈ bds_1216, m_1216 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1216, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1216 : ∀ b ∈ bds_1216, canon b.1 g_1216 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1216, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1216 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1216 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1216 : dagCheckRootsF m_1216 g_1216 bds_1216 (dagRefF 0 (dagTraceF m_1216 s_1216 4 f_1216) l_1216 0) s_1216 4 = true := by decide +kernel
theorem nc_1216 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1216 g_1216 bds_1216 0 (dagTraceF m_1216 s_1216 4 f_1216) l_1216) k = true := by omega
theorem lb_1216 : LowerBin m_1216 s_1216 g_1216 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1216 sub_1216 gl_1216 rc_1216 nc_1216
def m_1232 : Nat := packedNum_3
def s_1232 : List Nat := [packedNum_301, packedNum_302, packedNum_303, packedNum_304, packedNum_190, packedNum_296]
def g_1232 : Nat := packedNum_305
def bds_1232 : List (Nat × List Nat × Nat × Nat) := [(m_1216, s_1216, 5, g_1216)]
theorem kn_1232 : KnownBin bds_1232 := by
  intro b hb; simp only [bds_1232, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1216
theorem sub_1232 : ∀ b ∈ bds_1232, m_1232 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1232, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1232 : ∀ b ∈ bds_1232, canon b.1 g_1232 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1232, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1232 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1232 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1232 : dagCheckRootsF m_1232 g_1232 bds_1232 (dagRefF 0 (dagTraceF m_1232 s_1232 5 f_1232) l_1232 0) s_1232 5 = true := by decide +kernel
theorem nc_1232 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1232 g_1232 bds_1232 0 (dagTraceF m_1232 s_1232 5 f_1232) l_1232) k = true := by omega
theorem lb_1232 : LowerBin m_1232 s_1232 g_1232 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1232 sub_1232 gl_1232 rc_1232 nc_1232
def m_1220 : Nat := packedNum_306
def s_1220 : List Nat := [packedNum_307, packedNum_308, packedNum_309, packedNum_59, 0xffff0000]
def g_1220 : Nat := packedNum_310
def bds_1220 : List (Nat × List Nat × Nat × Nat) := [(m_1101, s_1101, 4, g_1101)]
theorem kn_1220 : KnownBin bds_1220 := by
  intro b hb; simp only [bds_1220, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1101
theorem sub_1220 : ∀ b ∈ bds_1220, m_1220 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1220, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1220 : ∀ b ∈ bds_1220, canon b.1 g_1220 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1220, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1220 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1220 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1220 : dagCheckRootsF m_1220 g_1220 bds_1220 (dagRefF 0 (dagTraceF m_1220 s_1220 4 f_1220) l_1220 0) s_1220 4 = true := by decide +kernel
theorem nc_1220 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1220 g_1220 bds_1220 0 (dagTraceF m_1220 s_1220 4 f_1220) l_1220) k = true := by omega
theorem lb_1220 : LowerBin m_1220 s_1220 g_1220 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1220 sub_1220 gl_1220 rc_1220 nc_1220
def m_1234 : Nat := packedNum_4
def s_1234 : List Nat := [packedNum_311, packedNum_312, packedNum_313, packedNum_314, packedNum_181, packedNum_306]
def g_1234 : Nat := packedNum_315
def bds_1234 : List (Nat × List Nat × Nat × Nat) := [(m_1220, s_1220, 5, g_1220)]
theorem kn_1234 : KnownBin bds_1234 := by
  intro b hb; simp only [bds_1234, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1220
theorem sub_1234 : ∀ b ∈ bds_1234, m_1234 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1234, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1234 : ∀ b ∈ bds_1234, canon b.1 g_1234 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1234, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1234 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1234 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1234 : dagCheckRootsF m_1234 g_1234 bds_1234 (dagRefF 0 (dagTraceF m_1234 s_1234 5 f_1234) l_1234 0) s_1234 5 = true := by decide +kernel
theorem nc_1234 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1234 g_1234 bds_1234 0 (dagTraceF m_1234 s_1234 5 f_1234) l_1234) k = true := by omega
theorem lb_1234 : LowerBin m_1234 s_1234 g_1234 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1234 sub_1234 gl_1234 rc_1234 nc_1234
def m_1227 : Nat := packedNum_7
def s_1227 : List Nat := [packedNum_230, packedNum_260, packedNum_155, packedNum_149, packedNum_214, packedNum_117]
def g_1227 : Nat := packedNum_316
def bds_1227 : List (Nat × List Nat × Nat × Nat) := [(m_1205, s_1205, 5, g_1205)]
theorem kn_1227 : KnownBin bds_1227 := by
  intro b hb; simp only [bds_1227, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1205
theorem sub_1227 : ∀ b ∈ bds_1227, m_1227 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1227, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1227 : ∀ b ∈ bds_1227, canon b.1 g_1227 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1227, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1227 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1227 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1227 : dagCheckRootsF m_1227 g_1227 bds_1227 (dagRefF 0 (dagTraceF m_1227 s_1227 5 f_1227) l_1227 0) s_1227 5 = true := by decide +kernel
theorem nc_1227 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1227 g_1227 bds_1227 0 (dagTraceF m_1227 s_1227 5 f_1227) l_1227) k = true := by omega
theorem lb_1227 : LowerBin m_1227 s_1227 g_1227 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1227 sub_1227 gl_1227 rc_1227 nc_1227
def m_1145 : Nat := packedNum_233
def s_1145 : List Nat := [packedNum_243, packedNum_317, packedNum_318, packedNum_195, packedNum_93]
def g_1145 : Nat := packedNum_319
def bds_1145 : List (Nat × List Nat × Nat × Nat) := [(m_1033, s_1033, 5, g_1033)]
theorem kn_1145 : KnownBin bds_1145 := by
  intro b hb; simp only [bds_1145, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1033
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
def m_1173 : Nat := packedNum_150
def s_1173 : List Nat := [packedNum_320, packedNum_321, packedNum_322, packedNum_172, packedNum_23]
def g_1173 : Nat := packedNum_323
def bds_1173 : List (Nat × List Nat × Nat × Nat) := [(m_1087, s_1087, 5, g_1087)]
theorem kn_1173 : KnownBin bds_1173 := by
  intro b hb; simp only [bds_1173, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1087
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
def m_1168 : Nat := packedNum_236
def s_1168 : List Nat := [packedNum_318, packedNum_238, packedNum_324, packedNum_220, packedNum_19]
def g_1168 : Nat := packedNum_325
def bds_1168 : List (Nat × List Nat × Nat × Nat) := [(m_1079, s_1079, 5, g_1079)]
theorem kn_1168 : KnownBin bds_1168 := by
  intro b hb; simp only [bds_1168, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1079
theorem sub_1168 : ∀ b ∈ bds_1168, m_1168 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1168, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1168 : ∀ b ∈ bds_1168, canon b.1 g_1168 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1168, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1168 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1168 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1168 : dagCheckRootsF m_1168 g_1168 bds_1168 (dagRefF 0 (dagTraceF m_1168 s_1168 5 f_1168) l_1168 0) s_1168 5 = true := by decide +kernel
theorem nc_1168 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1168 g_1168 bds_1168 0 (dagTraceF m_1168 s_1168 5 f_1168) l_1168) k = true := by omega
theorem lb_1168 : LowerBin m_1168 s_1168 g_1168 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1168 sub_1168 gl_1168 rc_1168 nc_1168
def m_1230 : Nat := packedNum_2
def s_1230 : List Nat := [packedNum_326, packedNum_327, packedNum_328, packedNum_329, packedNum_330, packedNum_105]
def g_1230 : Nat := packedNum_331
def bds_1230 : List (Nat × List Nat × Nat × Nat) := [(m_1212, s_1212, 5, g_1212)]
theorem kn_1230 : KnownBin bds_1230 := by
  intro b hb; simp only [bds_1230, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1212
theorem sub_1230 : ∀ b ∈ bds_1230, m_1230 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1230, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1230 : ∀ b ∈ bds_1230, canon b.1 g_1230 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1230, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1230 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1230 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1230 : dagCheckRootsF m_1230 g_1230 bds_1230 (dagRefF 0 (dagTraceF m_1230 s_1230 4 f_1230) l_1230 0) s_1230 4 = true := by decide +kernel
theorem nc_1230 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1230 g_1230 bds_1230 0 (dagTraceF m_1230 s_1230 4 f_1230) l_1230) k = true := by omega
theorem lb_1230 : LowerBin m_1230 s_1230 g_1230 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1230 sub_1230 gl_1230 rc_1230 nc_1230
def m_1210 : Nat := packedNum_332
def s_1210 : List Nat := [packedNum_333, packedNum_334, packedNum_335, packedNum_283, packedNum_336]
def g_1210 : Nat := packedNum_337
def bds_1210 : List (Nat × List Nat × Nat × Nat) := [(m_1090, s_1090, 4, g_1090)]
theorem kn_1210 : KnownBin bds_1210 := by
  intro b hb; simp only [bds_1210, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1090
theorem sub_1210 : ∀ b ∈ bds_1210, m_1210 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1210, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1210 : ∀ b ∈ bds_1210, canon b.1 g_1210 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1210, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1210 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1210 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1210 : dagCheckRootsF m_1210 g_1210 bds_1210 (dagRefF 0 (dagTraceF m_1210 s_1210 4 f_1210) l_1210 0) s_1210 4 = true := by decide +kernel
theorem nc_1210 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1210 g_1210 bds_1210 0 (dagTraceF m_1210 s_1210 4 f_1210) l_1210) k = true := by omega
theorem lb_1210 : LowerBin m_1210 s_1210 g_1210 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1210 sub_1210 gl_1210 rc_1210 nc_1210
def m_1156 : Nat := packedNum_235
def s_1156 : List Nat := [packedNum_317, packedNum_244, packedNum_324, packedNum_219, packedNum_50]
def g_1156 : Nat := packedNum_338
def bds_1156 : List (Nat × List Nat × Nat × Nat) := [(m_1055, s_1055, 4, g_1055)]
theorem kn_1156 : KnownBin bds_1156 := by
  intro b hb; simp only [bds_1156, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1055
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
def m_1177 : Nat := packedNum_151
def s_1177 : List Nat := [packedNum_339, packedNum_321, packedNum_340, packedNum_173, packedNum_46]
def g_1177 : Nat := packedNum_341
def bds_1177 : List (Nat × List Nat × Nat × Nat) := [(m_924, s_924, 4, g_924)]
theorem kn_1177 : KnownBin bds_1177 := by
  intro b hb; simp only [bds_1177, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_924
theorem sub_1177 : ∀ b ∈ bds_1177, m_1177 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1177, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1177 : ∀ b ∈ bds_1177, canon b.1 g_1177 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1177, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1177 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1177 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1177 : dagCheckRootsF m_1177 g_1177 bds_1177 (dagRefF 0 (dagTraceF m_1177 s_1177 4 f_1177) l_1177 0) s_1177 4 = true := by decide +kernel
theorem nc_1177 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1177 g_1177 bds_1177 0 (dagTraceF m_1177 s_1177 4 f_1177) l_1177) k = true := by omega
theorem lb_1177 : LowerBin m_1177 s_1177 g_1177 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1177 sub_1177 gl_1177 rc_1177 nc_1177
def m_1240 : Nat := packedNum_342
def s_1240 : List Nat := [packedNum_7, packedNum_8, packedNum_9, packedNum_10, packedNum_11, packedNum_12, packedNum_13]
def g_1240 : Nat := packedNum_14
def bds_1240 : List (Nat × List Nat × Nat × Nat) := [(m_1239, s_1239, 9, g_1239), (m_1238, s_1238, 8, g_1238), (m_1235, s_1235, 8, g_1235), (m_1233, s_1233, 8, g_1233), (m_1237, s_1237, 8, g_1237), (m_1236, s_1236, 7, g_1236), (m_1229, s_1229, 7, g_1229), (m_1226, s_1226, 7, g_1226), (m_1231, s_1231, 7, g_1231), (m_1228, s_1228, 7, g_1228), (m_1219, s_1219, 7, g_1219), (m_1222, s_1222, 7, g_1222), (m_1232, s_1232, 6, g_1232), (m_1234, s_1234, 6, g_1234), (m_1227, s_1227, 6, g_1227), (m_1145, s_1145, 6, g_1145), (m_1173, s_1173, 6, g_1173), (m_1168, s_1168, 6, g_1168), (m_1230, s_1230, 5, g_1230), (m_1196, s_1196, 5, g_1196), (m_1210, s_1210, 5, g_1210), (m_1211, s_1211, 5, g_1211), (m_1144, s_1144, 5, g_1144), (m_1152, s_1152, 5, g_1152), (m_1185, s_1185, 5, g_1185), (m_1156, s_1156, 5, g_1156), (m_1177, s_1177, 5, g_1177)]
theorem kn_1240 : KnownBin bds_1240 := by
  intro b hb; simp only [bds_1240, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1239
  · exact lb_1238
  · exact lb_1235
  · exact lb_1233
  · exact lb_1237
  · exact lb_1236
  · exact lb_1229
  · exact lb_1226
  · exact lb_1231
  · exact lb_1228
  · exact lb_1219
  · exact lb_1222
  · exact lb_1232
  · exact lb_1234
  · exact lb_1227
  · exact lb_1145
  · exact lb_1173
  · exact lb_1168
  · exact lb_1230
  · exact lb_1196
  · exact lb_1210
  · exact lb_1211
  · exact lb_1144
  · exact lb_1152
  · exact lb_1185
  · exact lb_1156
  · exact lb_1177
theorem sub_1240 : ∀ b ∈ bds_1240, m_1240 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1240, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1240 : ∀ b ∈ bds_1240, canon b.1 g_1240 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1240, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1240 : Nat → Nat × Nat := unpackForestF packedNum_346 8 11
set_option maxRecDepth 10000 in
def l_1240 : Nat → Nat → Option Nat := unpackLinksF packedNum_349 packedNum_354 14 5 11 8 6
set_option maxHeartbeats 0 in
theorem rc_1240 : dagCheckRootsF m_1240 g_1240 bds_1240 (dagRefF 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240 0) s_1240 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1240_0 : treeBlockF 0 16 (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1240_1 : treeBlockF 16 32 (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1240_2 : treeBlockF 32 48 (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1240_3 : treeBlockF 48 64 (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1240_4 : treeBlockF 64 80 (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1240_5 : treeBlockF 80 96 (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1240_6 : treeBlockF 96 112 (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1240_7 : treeBlockF 112 128 (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1240_8 : treeBlockF 128 144 (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1240_9 : treeBlockF 144 160 (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1240_10 : treeBlockF 160 176 (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1240_11 : treeBlockF 176 192 (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1240_12 : treeBlockF 192 208 (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1240_13 : treeBlockF 208 224 (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1240_14 : treeBlockF 224 240 (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1240_15 : treeBlockF 240 243 (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) = true := by decide +kernel
theorem nj_1240_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1240_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1240_1 h1 h2)
theorem nj_1240_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) k = true := block_join nj_1240_1 (fun _ h1 h2 => treeBlockF_at nb_1240_2 h1 h2)
theorem nj_1240_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) k = true := block_join nj_1240_2 (fun _ h1 h2 => treeBlockF_at nb_1240_3 h1 h2)
theorem nj_1240_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) k = true := block_join nj_1240_3 (fun _ h1 h2 => treeBlockF_at nb_1240_4 h1 h2)
theorem nj_1240_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) k = true := block_join nj_1240_4 (fun _ h1 h2 => treeBlockF_at nb_1240_5 h1 h2)
theorem nj_1240_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) k = true := block_join nj_1240_5 (fun _ h1 h2 => treeBlockF_at nb_1240_6 h1 h2)
theorem nj_1240_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) k = true := block_join nj_1240_6 (fun _ h1 h2 => treeBlockF_at nb_1240_7 h1 h2)
theorem nj_1240_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) k = true := block_join nj_1240_7 (fun _ h1 h2 => treeBlockF_at nb_1240_8 h1 h2)
theorem nj_1240_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) k = true := block_join nj_1240_8 (fun _ h1 h2 => treeBlockF_at nb_1240_9 h1 h2)
theorem nj_1240_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) k = true := block_join nj_1240_9 (fun _ h1 h2 => treeBlockF_at nb_1240_10 h1 h2)
theorem nj_1240_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) k = true := block_join nj_1240_10 (fun _ h1 h2 => treeBlockF_at nb_1240_11 h1 h2)
theorem nj_1240_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) k = true := block_join nj_1240_11 (fun _ h1 h2 => treeBlockF_at nb_1240_12 h1 h2)
theorem nj_1240_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) k = true := block_join nj_1240_12 (fun _ h1 h2 => treeBlockF_at nb_1240_13 h1 h2)
theorem nj_1240_14 : ∀ k, 0 ≤ k → k < 240 → (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) k = true := block_join nj_1240_13 (fun _ h1 h2 => treeBlockF_at nb_1240_14 h1 h2)
theorem nj_1240_15 : ∀ k, 0 ≤ k → k < 243 → (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) k = true := block_join nj_1240_14 (fun _ h1 h2 => treeBlockF_at nb_1240_15 h1 h2)
theorem nc_1240 : ∀ k, 0 ≤ k → k < 243 → (dagCheckNodeF m_1240 g_1240 bds_1240 243 (dagTraceF m_1240 s_1240 10 f_1240) l_1240) k = true := nj_1240_15
theorem lb_1240 : LowerBin m_1240 s_1240 g_1240 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1240 sub_1240 gl_1240 rc_1240 nc_1240

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_1240

def wg : List Gate := [⟨.or, [2, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [10, 16]⟩, ⟨.not, [17]⟩]
def witness : Circuit := ⟨wg, 18⟩
theorem witness_fan : FanInTwo witness := by simp [FanInTwo, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = targetTable.testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.V_meta_97215__k12

theorem PEqualNP.Outside.V_meta_97215__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22695962397391865622764846753878319103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22695962397391865622764846753878319103 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_97215__k12.witness, PEqualNP.Outside.V_meta_97215__k12.witness_fan, by decide +kernel, PEqualNP.Outside.V_meta_97215__k12.witness_eval⟩
  · exact PEqualNP.Outside.V_meta_97215__k12.size_from_lowerBin_not PEqualNP.Outside.V_meta_97215__k12.targetTable 11 PEqualNP.Outside.V_meta_97215__k12.root_lb (by decide +kernel) (by decide +kernel)
