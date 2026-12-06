import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88005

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
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xeac0a800, 0xeee0e8a0])
set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1700])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x175f])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11001700])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5000500])
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3000300])
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1000700])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10f070f])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x40444])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11151555])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc0c])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcc])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x44c])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcccccccc])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc044c])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x111f175f])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3108c01f, 0x4f14dc44, 0x64318ec5, 0x885e2148, 0xa4c3e254, 0x11202470, 0x8])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x533b0e01, 0x6a686868, 0x8888887a, 0x888888])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3108c01f, 0x4f34dc84, 0xa4358ed1, 0xa05e7149, 0xf9c32954, 0x86532a0, 0xc092c297, 0x3444])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4444, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c, 0xc0c])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc, 0xcc])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44cc, 0x44c])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44004400, 0x44004400])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4000400, 0x4000400])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4400, 0x4400])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4004400, 0x400])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc00, 0xcc00cc00])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c00, 0xc000c00])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00, 0xcc00])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040404, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440044, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4044444, 0x40444])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0, 0xc0c0])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040, 0x4040])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0, 0xc0])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40c0, 0x40])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c0, 0xc0c0c0c0])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40404040, 0x40404040])
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c0, 0xc000c0])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40c44cc, 0xc044c])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc413801f, 0x3125620d, 0x3c51b894, 0x46208c2d, 0x9349a513, 0x940609a6, 0x26284])
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x533b0e01, 0x786a6868, 0x88887a78, 0x888888])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc413801f, 0x3325640d, 0x3d51ba14, 0x46708ccd, 0x9a5a543, 0x24d848ae, 0x6136022d, 0x6c50c281])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc209800f, 0xf0836105, 0x9c211841, 0x2f085610, 0xdc21984, 0x43f08761, 0x149c2918, 0x852f0a56, 0x614dc299, 0x9853f0a7, 0x7618dc31, 0x92063f0c, 0x7840d04, 0xa9e15342, 0x404864d0, 0x1292202c, 0xc504894a, 0xf141a282, 0x4c5a80a0, 0x9317202d, 0x147468b, 0x109200c4, 0x48148851, 0x924d240c, 0x64c40927, 0x99390262, 0x1458249c, 0x2516492c, 0xe265c40b, 0xba997502])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21038001, 0x23623413, 0x4013e13a, 0xa4462422, 0x5a05244, 0x5c15a15a, 0x646225e2, 0x7606e46, 0x7e476476, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x860])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0xc1b0817, 0x1423101f, 0x1c2b1827, 0x2433202f, 0x2c3b2837, 0x3523303f, 0x3d2b3927, 0x4533412f, 0x4d3b4937, 0x5633513f, 0x5e3b5a37, 0x6524623f, 0x68346410, 0x71346c3c, 0x7934753c, 0x7c247820, 0x8524802c, 0x8c248928, 0x9434902c, 0x9d40983c, 0xa640a14c, 0xae34aa4c, 0xb014ad20, 0xb824b418, 0xc014bc28, 0xc934c418, 0xd040cd3c, 0xda40d44c, 0xe024de4c, 0xe924e428, 0xf040ed28, 0xf940f44c, 0xfd4c])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3300, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5700, 0x1700])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000500, 0x5000500])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000300, 0x3000300])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000700, 0x1000700])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11001100, 0x11001100])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15005500, 0x11001500])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15005700, 0x11001700])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x210e801f, 0x3b148c44, 0x63b150c5, 0x9146190c, 0x79152452, 0x94924a45, 0x4d4934a4, 0x964f953e, 0x4484a5d2, 0x2d])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2002e01, 0xcce06884, 0x38193b1, 0x3a1d0e0f, 0xa1d0e874, 0x1d0e8743, 0x3a])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x821d001f, 0xb1a46210, 0xecaa1913, 0x463c8668, 0x5492a521, 0x24a5abca, 0xed29b293, 0x25327ea4, 0x4c8ca09f, 0x9453e526, 0x529485b1, 0x90b93192, 0xa6334a54, 0x51447])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc209800f, 0xf0836105, 0x9c211841, 0x2f085610, 0xdc21984, 0x43f08761, 0x149c2918, 0x852f0a56, 0x614dc299, 0x9853f0a7, 0x7618dc31, 0x1a063f0c, 0x8820f04, 0x718084c1, 0x1c8038e0, 0xc9a0e48, 0x44098811, 0x11326264, 0x3c6068a5, 0x8e1b1a30, 0x8187028d, 0xe531ca23, 0x3c3c7860, 0x8fd21fa0, 0xa4818902, 0x8124f249, 0x204c4c98, 0x68939327, 0x146024b, 0xc87190d3])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x24038001, 0x4203a43, 0x44142142, 0xe14a2462, 0x25225014, 0x6245a456, 0xa46a06a0, 0x7a07246, 0x7c17a17a, 0x608227e2, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x860])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0xc1b0817, 0x1423101f, 0x1c2b1827, 0x2433202f, 0x2c3b2837, 0x3523303f, 0x3d2b3927, 0x4533412f, 0x4d3b4937, 0x5633513f, 0x5e3b5a37, 0x6434623f, 0x6c44683c, 0x7630704c, 0x7e407a38, 0x85348248, 0x88448420, 0x92448c4c, 0x9944964c, 0x9c349830, 0xa634a03c, 0xac14aa38, 0xb544b018, 0xbc30b94c, 0xc740c03c, 0xcc14cb48, 0xd534d018, 0xdc40d93c, 0xe640e04c, 0xef44ea4c, 0xf024ee30, 0xf834f428, 0xfc38])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2a02aa, 0xa020a])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50f0, 0x1050])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x57ff, 0x175f])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x153f0000, 0x111f0000])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1026001f, 0x40d8205c, 0x46081f0, 0x158209c1, 0x66082f04, 0xd820dc10, 0x6083f041, 0x8211c108, 0x84f0425, 0x249c1246, 0x92f04958, 0x4dc12660, 0x3f049d82, 0x1c128609, 0xf04a5825, 0xc1466094, 0x51d828d, 0x14860a3f, 0x5258291c, 0x6860a4f0, 0xa582d1c1, 0xa80b4f05, 0x80417020, 0x81a380d1, 0xc130608, 0x393c1c98, 0x40f0a068, 0xc582e281, 0xb0e0485, 0x5c3da81c, 0x6120287b, 0xc48a2240, 0x122a8914, 0x4c182457, 0x8028983c, 0xaa30061, 0x68c15c6, 0x1a320e19, 0x28ca3865, 0x834061a0, 0xd85c6c2, 0x36971b4a, 0xdb5c6da8, 0xc0a1e048, 0x84c7c203, 0x531f280f, 0x587e283e, 0xa24048fc, 0xc9122480, 0x25089224, 0x94a24a12, 0x60692948, 0x89a4c0e2, 0x46931389, 0x284c8e26, 0x1385c9c])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80d0001, 0xb4056129, 0x12d09680, 0x880c405e, 0x6613109, 0x509a80d4, 0xe406e13, 0xe13919c8, 0x20810407, 0x44820410, 0x490a2890, 0x81440963, 0xa63510a8, 0x2c81640, 0x644b2059, 0x1611ae89, 0x481a40ce, 0xd206903, 0x903481a4, 0x1a40d206, 0x20690348, 0x3481a40d, 0x40d20690, 0x6903481a, 0x81a40d20, 0xd2069034, 0x3481a40, 0xa40d2069, 0x6903481, 0x481a40d2, 0xd206903, 0x903481a4, 0x1a40d206, 0x20690348, 0x3481a40d, 0x40d20690, 0x6903481a, 0x81a40d20, 0xd2069034, 0x3481a40, 0xa40d2069, 0x6903481, 0x481a40d2, 0x3])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x204c001f, 0x6c10170, 0x8c201f06, 0xc30270a0, 0x402f0e0a, 0x37120cc, 0x3f160ec5, 0x71a10c60, 0x1e12c704, 0x248c804f, 0x4ac91272, 0xcca12f26, 0xcb1372a4, 0xc13f2e4e, 0x1473250c, 0x4f3652cd, 0x73a8cce1, 0x3e8ecf23, 0x290d023f, 0x92d12474, 0xd224f46, 0xd33474ad, 0x434f4ed2, 0x5c52151, 0x38568c15, 0xc5a11162, 0x5e4c1704, 0x20d1813c, 0x141903c6, 0x91a45867, 0x1b02c6a0, 0xc35c6ed4, 0x1872051, 0x4c76511d, 0xc7a551e1, 0x7e0c1f15, 0x2052003c, 0x55210188, 0xd2215c86, 0x230388a0, 0x42388e8d, 0x1892052, 0x5c961425, 0xc9a94260, 0x9ed42725, 0x2092835c, 0x1029028a, 0x2a04ca6, 0x2b14caa5, 0xc458af14, 0x28b2092, 0x4cb6912d, 0x8ba112e2, 0xbe512f04, 0x20d30148, 0x4d31038c, 0xd32138c6, 0x33238ca8, 0x405cce14, 0x3])
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50f070f, 0x10f070f])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x103050f0, 0x10101050])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15155555, 0x11151555])
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020202, 0x2020202])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220022, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2222, 0x2222])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220222, 0x20202])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11331333, 0x11131313])
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2aa, 0x20a])
set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x153f57ff, 0x111f175f])
set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2e0003f, 0x80207c01, 0x83700413, 0xc0107e00, 0x42b80211, 0xe0085f00, 0x24ac0124, 0x70049980, 0x12760093, 0x38024fc0, 0x94b004a, 0x5c012a60, 0x4ad8025, 0x6e0095f0, 0x28fc014, 0x57005238, 0x14be00a, 0xa5802d1c, 0xb53005, 0xd6c016ae, 0x5af802, 0x8be00c57, 0x490801, 0x25a00925, 0x8028ae01, 0xca700651, 0xe0195600, 0x716c038a, 0x7010a180, 0x42960214, 0xb80853c0, 0x215b010a, 0x28046840, 0x11ad008d, 0xb6024570, 0xa4cc048, 0x570149f8, 0x52b6029, 0x2d00ad6c, 0x315b016, 0x4cc066ac, 0x1c9b80e, 0x27e0393b, 0x80ed4407, 0x13301dae, 0xc0826e04, 0x9f8104e, 0x60414702, 0xd1c0829, 0x1021a581, 0x86da0436, 0x98111b40, 0x49370249, 0xfc092760, 0x24a38124, 0x8e0494b0, 0x12d2c096, 0x59025aa8, 0x98aa04b, 0xad014528, 0x5342028, 0xd680a694, 0x29b5014, 0x8ce05457])
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8151bc0a, 0x56f02ab3, 0x80b28c05, 0xcab01653, 0xc0596602, 0x69580b48, 0xb02e2b81, 0xb8c605c5, 0x581719c0, 0x5c6f02e3, 0xbc0bace0, 0x300a0175, 0xac061360, 0x185980c2, 0x56031230, 0xc68e062, 0xb3818d5c, 0x636f031, 0x1bc0c8ce, 0x32b3819, 0x49a0656f, 0x81a95c0d, 0xa6f03533, 0x80d8b406, 0x6b381b1a, 0xc06d6f03, 0xc5580e26, 0xe038b301, 0xe6ae0724, 0x781cd9c0, 0x7567039b, 0x680eade0, 0x3d1a81e5, 0xae07a470, 0x1e99c0f4, 0x5603d378, 0xf6cc07b, 0x3781f19c, 0x7d6703e, 0x5a80fade, 0x411b820, 0x4ba08245, 0x82099c10, 0x35104137, 0xc106ba08, 0x1b7820d9, 0xc0856a04, 0x25181126, 0x6044a702, 0x14cc0896, 0x7822d1c1, 0x8b67045a, 0x8c116de0, 0x46338231, 0xde08c6b0, 0x244d8118, 0x4e048a30, 0x122ac091, 0xa7824d1c, 0x9357049, 0x16c128ae, 0x4d1b825, 0x4da09a47, 0x826d1c13])
set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb6d04db0, 0x8138da09, 0xa30284d, 0xc0a14e05, 0x8d1c142a, 0x7051a782, 0x48ae0a35, 0xb82916c1, 0xaa470551, 0x1c154aa0, 0x55aa82ad, 0xaa0ab590, 0x2c50c158, 0x3e058a78, 0x166b60b2, 0xb582cd8c, 0xb456059, 0x16c168b4, 0x5a3182d, 0x8d40b466, 0x82d1ac16, 0x56f05ab3, 0x8176ac0b, 0xdb302ed6, 0xe0bb6a05, 0xf5bc17ac, 0xb060ab82, 0x84cc0c15, 0x8830d141, 0xc357061a, 0x74186b60, 0x61b1830d, 0xd60c3670, 0x30dbc186, 0x67062b30, 0x18ad40c5, 0x310315bc, 0xc86c064, 0x58c190dc, 0x64b7832, 0x6960cb47, 0x832d5419, 0xb61065ae, 0x4196c60c, 0x5b7832db, 0xe0cc6d06, 0x4d2c1a68, 0x9069aa83, 0xa6ca0d35, 0xe8351541, 0xdb4906d2, 0xa81b6cc0, 0x6eb3036d, 0x6e0dd6a0, 0x388d41c0, 0x660711b8, 0x1c6ce0e3, 0xb7838da8, 0xe466071, 0x1a81c8ce, 0x7237839, 0x69c0ea35, 0x83ad581d, 0x16307632])
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x41e2de0f, 0x9ac83c9b, 0x80f46d07, 0xe0d81f06, 0x507c1d03, 0xf6ac0fa3, 0x683ed981, 0x25507e3, 0x8c208aa1, 0x84b78425, 0xc210a6d0, 0x42d8c216, 0x6f085b68, 0x224aa10b, 0xac844d54, 0x13c5a089, 0x9982c2cc, 0xb22c058, 0x6d41646a, 0x5b5a82d, 0x46a0b8b3, 0x82f2d417, 0xe3305eda, 0x21834a0b, 0x2578308c, 0x60c62d06, 0x669419a5, 0x70d703, 0xd14c0e63, 0xec3c26e1, 0x4aa0784, 0xac213541, 0x8a5f0452, 0x7d1152b0, 0x468b422d, 0xbe88d1c0, 0x2395611a, 0x56847afa, 0x121ab090, 0xafa2437c, 0x892d4448, 0xd70125be, 0x44a29c24, 0xabe0951f, 0xa2637c12, 0x95f04c6f, 0x613a2a89, 0xaca2825, 0x28a35945, 0x995a14ab, 0x4453aca2, 0x51b28a8d, 0xca2a94e1, 0xaf190558, 0x67162368, 0x5bade2dd, 0x378b919c, 0x2ec6e172, 0x5bc5eace, 0x17e338bd, 0x6e02fd6e, 0xc55f462, 0xd6518db4, 0x8646e031])
set_option maxRecDepth 10000 in
def packedNum_160 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xab38cd16, 0xe3356f19, 0xdac686c, 0x71aa2d0d, 0xaade3556, 0x78d6d9c6, 0x636c1adb, 0xd86c8f43, 0xba330db5, 0xcc37d7d1, 0xe2d90708, 0x561c6b28, 0x754ac3a9, 0xab0ea998, 0x3ab571d5, 0xd6c756b4, 0x1d5b18ea, 0x6d63ab67, 0x8eadbc75, 0xd6f1d6b3, 0xc7648a3a, 0xa330ec99, 0xa3c14c1d, 0x299c7948, 0xa1e5378f, 0xb6ec3d57, 0xd0f79d87, 0xe0721ef3, 0xf87c0f83, 0xf0be0f81, 0xfc3e17e1, 0xf91c87c4, 0x7e1f23e0, 0x7cafa3e4, 0xbe0fb594, 0x3f9641f8, 0x5f8802f8, 0x201be900, 0x4cc40b65, 0x904d6882, 0x56f20ab3, 0x8834ec41, 0xf3d1079d, 0x84207220, 0x81f8840f, 0x2122d10, 0x48e44247, 0x29095f48, 0x4172216b, 0xc0884fa4, 0x22391111, 0xce44a652, 0x155bc8aa, 0x5d22d229, 0x8b4ce45a, 0xbb1171b8, 0x47676239, 0x1c88ecf4, 0x23c3e11e, 0x2fc4787e, 0x91f1c88f, 0x56523ebe, 0x8912fc48, 0x5be9229f])
set_option maxRecDepth 10000 in
def packedNum_161 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa4936524, 0x699c9346, 0x624d3792, 0x4ace4a45, 0xe1295bc9, 0xad7a255a, 0x50964ec4, 0x5b3b12cd, 0xe44b67a2, 0x2e1f0970, 0x7225c3f1, 0x976ac4b9, 0xbf12edf0, 0x4bd7d25d, 0x1b898aca, 0x2753e933, 0x6fc4eb7c, 0x13c9949d, 0xa3727c93, 0x89f48a4f, 0x23014050, 0xc5046128, 0x2d9ca14c, 0xf289b394, 0x30f85136, 0x6946d44a, 0x1b7d28db, 0x44a3ae05, 0x91b2948d, 0x6a523752, 0x4e9f4a54, 0x7029e3e1, 0xa84ca53d, 0x319515a0, 0x554672aa, 0x1bcaa8d6, 0x2b11a955, 0x4de56267, 0x95c8dcac, 0x95e2b936, 0xaf4bc57, 0x6369621f, 0x858c7d2c, 0x5194b1af, 0x52ca3a96, 0x46fa59b4, 0x296a110b, 0xac642d5a, 0x18b66ca5, 0xdd2b16e9, 0x8e5bb432, 0x6ed2cb76, 0x562dda79, 0xb76ae5bb, 0xad96ed68, 0x5bc572dd, 0xd68b78b6, 0x2e22d170, 0x48a5ca35, 0x9748dcb9, 0x2452e91f, 0xcba4ba5d, 0x9a297497, 0xe5d3532e])
set_option maxRecDepth 10000 in
def packedNum_162 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6570ba6b, 0xe2ecaf17, 0xd8da5da5, 0xc17cdb4b, 0xf9442fb3, 0x58bf68a5, 0x22d1811, 0xe2604703, 0x815f4c08, 0x5d305a29, 0xc1af860b, 0x2e984d1c, 0x61c7c30d, 0xd58c446a, 0x31e2b98e, 0x8b463c5b, 0x9928d4c8, 0x23f3291b, 0x4ca48a65, 0xcae194d2, 0xc6595e32, 0x75a8cbac, 0x53323319, 0xd8da66c5, 0x219cdb4c, 0x7b4533ca, 0xa0d02846, 0x42349a11, 0xc8685653, 0xa2d74d14, 0x47346b21, 0xd34ba693, 0xb31aa8d4, 0x6bd6a35c, 0x5e8d7ae4, 0x362331af, 0xaf46c56a, 0x9b8d70d8, 0x13b3789b, 0x8deadc6f, 0xf3f1bf5e, 0x87036637, 0x6d98e18d, 0x1392381c, 0x58d27247, 0x61d89b0e, 0x72353b23, 0xa8ee4ba7, 0xc2371ded, 0x6878c6c3, 0xe6d88f24, 0x543d11a1, 0xf46c87a3, 0xaa1eb5f0, 0x7b3643d9, 0x590f74c8, 0x3e1b01ef, 0x2e07c36c, 0x1f25f0f9, 0xb703e53e, 0xf96f87c, 0xb09f31f, 0x27e35d3f, 0xa8dcfc6c])
set_option maxRecDepth 10000 in
def packedNum_163 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x13f51d9f, 0xe0da7f06, 0x69fc984f, 0xf94e3f93, 0xc4ff8da7, 0xfe3e9ff1, 0xd28035d3, 0xdf5006, 0x7c409b6a, 0x26fa813, 0xb72055f1, 0x83c55412, 0x1d10b8c8, 0x43236a17, 0x2768b933, 0xa2ed8d17, 0xb6b45db3, 0x9176de8b, 0x1bf230dd, 0xa8c57646, 0xadb51c4c, 0x3479be23, 0x12769093, 0xd242d5d2, 0xb5b485a, 0x8d246d89, 0xc8b7a645, 0xde9926d4, 0x66519324, 0x7d4ce38a, 0x346ca99c, 0x1aa68df5, 0x9e2354d9, 0x4d13f690, 0x5092e282, 0x4d8a3a44, 0x29318149, 0xd70562b8, 0x15faf8ae, 0x2b42c6df, 0x8b337c59, 0xc5f166af, 0xc5be382d, 0x4ae0b937, 0x82f2dc17, 0xe3685edb, 0xc1856e0b, 0x2ab83111, 0xf8c5b6c6, 0x209918f8, 0x66664a23, 0x9a492cc9, 0xb5335599, 0xcd86266a, 0x5b99b0dc, 0x66d28b36, 0x6c4cda59, 0xb36db99b, 0x47466e36, 0x1a14f8d0, 0xa3e3435f, 0xd1a6468, 0x8df1a46e, 0xc6953234])
set_option maxRecDepth 10000 in
def packedNum_164 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x84dad387, 0xe354999a, 0x5b7c6ac3, 0xf1abae0d, 0xbcbe35c5, 0xf8d88146, 0x631c1b12, 0x7c6cc3e3, 0xb36e0d99, 0x31366df1, 0xda06e6d0, 0x5f1b66f8, 0x6f932b76, 0xc4e096c, 0x3841b9c2, 0x3707113e, 0x1c54c8e2, 0x63838f1c, 0xe534a72, 0x11c1cb6e, 0x74d1aba, 0xa0f8eac6, 0xabb55c1d, 0xf97c76d2, 0xf1df8e0e, 0x85b83c21, 0xf8f587c7, 0xdd1f1eba, 0x7c7c5a23, 0xf62e0fa3, 0x233ecdf1, 0xfc0707dd, 0xdf1f84f8, 0x7fd2abfc, 0x6d900a65, 0x4189f203, 0xa6483238, 0x60d8d106, 0xd1a41c90, 0x907b7c83, 0x15a20f8f, 0x846b442, 0x5ae10a57, 0x24329161, 0xe3488712, 0x221d6e10, 0x7a3243cd, 0xf90fb688, 0x42df2210, 0x7c8863e4, 0x238e110d, 0x18c6653a, 0x19a398cd, 0x992346bb, 0x8d62a46a, 0x8b91b25c, 0x47091237, 0x2448e936, 0x23e6891f, 0x9a747cd2, 0xb21c6090, 0xcd56456b, 0x49212ec8, 0x22992715])
set_option maxRecDepth 10000 in
def packedNum_165 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe4a75c25, 0xcc7c951b, 0xd65b4b92, 0xc11ecce8, 0xb93bc649, 0x4d52794, 0x3eaa0a75, 0xae4b3568, 0x1a5631f2, 0x5b37cad9, 0x592b68f9, 0xb0e3a582, 0x4c962c7c, 0x59a592c6, 0xa6cb5db8, 0x3156c182, 0x1b66c093, 0xe0])
set_option maxRecDepth 10000 in
def packedNum_166 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_156, packedNum_157, packedNum_158, packedNum_159, packedNum_160, packedNum_161, packedNum_162, packedNum_163, packedNum_164, packedNum_165])
set_option maxRecDepth 10000 in
def packedNum_167 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc20001, 0x4c282210, 0xb0c0acb0, 0xc303c081, 0x96110b07, 0x705a2c27, 0xc1cd30ca, 0x9438431, 0x2d111449, 0xd92462a8, 0xa8a1c440, 0xb607a0e3, 0x9b22658f, 0x309cb047, 0x92bab151, 0x8c6105cd, 0x35489945, 0xe4246ecd, 0xca01da2c, 0x28079403, 0xa09e500f, 0x79803c, 0x1e600f3, 0x479843cc, 0x9ec08f50, 0x7c433dc1, 0xf700fa06, 0xec43ee21, 0xf04ff807, 0x140001f, 0x5008280, 0x24060202, 0x1028080c, 0x40a02050, 0x2828140, 0xe020605, 0x38881c04, 0xc120b0d0, 0x8840441, 0x218110a, 0x8703438, 0x21f0d0f8, 0x8a024443, 0x2b051502, 0xb8345812, 0x40118868, 0x444680a3, 0x111c808d, 0x247a1239, 0x920828fc, 0x48812420, 0x23009180, 0x94224611, 0x88693834, 0xe02540d2, 0x8095c24a, 0x12590d2c, 0x297824b8, 0x26105300, 0x99834c42, 0x6c093486, 0xc004dc12, 0xd19381a9, 0xc1506027])
set_option maxRecDepth 10000 in
def packedNum_168 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5420ea0, 0xf5183a8b, 0x55104a4c, 0x54a0aa40, 0x5604a986, 0x6422ae11, 0x2ad8a5, 0xc02c1156, 0x86b18758, 0x3ad00966, 0x2b6405a4, 0xada116c8, 0xb9c15bc4, 0xee11740c, 0xe045e432, 0xe157e04b, 0x826065af, 0x1880ec3, 0x162e0b17, 0xd8c8ac60, 0x6421b1e0, 0x9408c904, 0x5c3b2c09, 0xc8ccd446, 0xe3b3f019, 0x80d18567, 0x34b11a5, 0xd3c769e, 0xb5609ab0, 0xd6c06b01, 0x6111ad8c, 0x9c46ca13, 0xf11b588d, 0xc26e6636, 0x25c084df, 0x17183383, 0x1c988e48, 0x73623971, 0xd288e7c6, 0x582ba90d, 0x900ec417, 0xa23b20dd, 0x2ee4176, 0x33bb15dd, 0xcf182780, 0x3ce11e40, 0xf5847a42, 0xdd0ded06, 0x8807c013, 0x309f102f, 0xc57ca33e, 0x1f800fa, 0x17e003f0, 0x5f884fc0, 0x7f023f31, 0xff02ff02, 0x223ff09, 0x38701428, 0x6040a060, 0x8102c081, 0x40b0205, 0x102c2816, 0x40d1e068, 0x6018282])
set_option maxRecDepth 10000 in
def packedNum_169 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1a060c83, 0x8048362c, 0x60e12050, 0x46852242, 0x12198d0b, 0x787a0439, 0x222110f4, 0x8a83c4c2, 0x300516c5, 0xce046216, 0x70119c78, 0x6246e163, 0x8d1dc48e, 0x1481023d, 0x120c4902, 0x4870e438, 0x23859142, 0x93024981, 0x54092614, 0x6024a832, 0x8392c449, 0x6508127, 0x394404a1, 0x65289288, 0x95404a90, 0x55112a80, 0x641cb202, 0xb012d419, 0xc1cb6025, 0x892e4096, 0x4bd065c, 0x52f8097c, 0x4c0125f0, 0x31019880, 0xca1e628b, 0x5439a224, 0xc066c093, 0x809ba0cd, 0x126f0537, 0x19c804e0, 0x27281390, 0x9ca0ce50, 0x73833981, 0xd204e806, 0x4813a409, 0x20ce9027, 0x73a809d, 0x4ed0675, 0x13b809dc, 0x4ee02770, 0x3b809dc0, 0xee027701, 0xb809dc04, 0xe0277013, 0x819dc04e, 0x277813b, 0x9de04ef, 0x277833bc, 0x9e00cf00, 0x78813c40, 0xe40cf106, 0xa033cc19, 0xe04f50a7, 0x813dc29e])
set_option maxRecDepth 10000 in
def packedNum_170 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4f9027c, 0x13e409f2, 0xcf9067c8, 0x3ec09f40, 0xfb067d81, 0xf019f804, 0xd027e813, 0x409fa04f, 0x27e833f, 0x19fc0cfe, 0x280013fc, 0xa0005000, 0x80014000, 0x2050006, 0x1034041a, 0x80503068, 0x814101a0, 0xd050682, 0x141c0a0c, 0xd0702838, 0x4201a0e0, 0x9028481, 0x240a1205, 0xa0284834, 0xc0a140d0, 0x12858542, 0xa22550d, 0x28d8146c, 0xa360d1b0, 0x8f074702, 0x4615210a, 0x4034943a, 0x20d29029, 0x814a81a5, 0x2d2b0a95, 0x14c80a5a, 0x5320a990, 0x4d81a681, 0x3b0a9b89, 0x83a7a2d, 0x70ea2855, 0x41a941d4, 0x6a70753, 0xaa40d51, 0xaa98154c, 0xaaa05530, 0xab855542, 0xb605590a, 0xe8356c2a, 0xc0d5e02a, 0x8557c0ab, 0x156106af, 0x15901ac4, 0x5650ab28, 0x59c1ace0, 0x680ab401, 0xb00ad415, 0xe02b6055, 0x80adc056, 0xab7015b, 0xae00d6e, 0x2b8815c4, 0xae215710, 0xba055cc1])
set_option maxRecDepth 10000 in
def packedNum_171 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf015760a, 0xd015e80a, 0x4057a02b, 0x35e80af, 0x157b02bd, 0x15f40af6, 0x57d06be8, 0x5f80afc0, 0x7f02bf03, 0xfc1afe05, 0xac0015, 0x2b04158, 0x6c30561, 0x2b120588, 0x6c583624, 0xb1a0d8c0, 0xc7856381, 0x22159102, 0x98164c0b, 0x6059302c, 0x8164c0b2, 0x59306c9, 0x56502b28, 0x5980acb0, 0x6781b342, 0xa206cf87, 0x8c1b4605, 0x506d2036, 0x1b4c15a, 0xed4876a, 0x2b5e15ac, 0xad9836c4, 0xb6c0db40, 0xdb896dc0, 0x760dbb02, 0xe016f00b, 0x815bc02d, 0x36f80b7, 0x5bf0adf, 0x37040b82, 0x5c202e08, 0x7080b840, 0xc302e103, 0x181b861d, 0xa0ae3877, 0x82b9815c, 0x6e80173, 0xba205d0, 0xee881744, 0xba805d10, 0xea017500, 0xaa0dd406, 0xb037580b, 0x5d706e, 0x17602bb, 0x5da02ed, 0x37680bb4, 0xddb0eed0, 0x77c0bbc0, 0xe00eef83, 0x901bc60d, 0x602f2837, 0x80bcc05e, 0x2f30379])
set_option maxRecDepth 10000 in
def packedNum_172 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1bce0de7, 0x2f4817a0, 0xbd205e90, 0xf4817a40, 0xd205e902, 0x4817a40b, 0x20de902f, 0x17a80bd, 0x5ea02f5, 0x17a80bd4, 0x5ea02f50, 0x7a81bd40, 0xec02f583, 0xb00bd805, 0xc02f6017, 0x40bd80de, 0x6f6837b, 0xbde05ee, 0x2f7817bc, 0xbde05ef0, 0xf7817bc0, 0xe005ef06, 0x8017c00b, 0x5f002f, 0x17c00be, 0x5f002f8, 0x17c00be0, 0x5f002f80, 0x7c00be00, 0xf002f801, 0xc00be005, 0x2f8017, 0xbe005f, 0x2f8017c, 0xbe005f0, 0x2f8017c0, 0xbe005f00, 0xf8017c00, 0xe005f002, 0x8017c00b, 0x5f002f, 0x17c02be, 0x5f20af9, 0x57d00be8, 0x5f60afa0, 0x7e81bf01, 0xfe02fd87, 0xf81bfc05, 0xf12ff817, 0x80c061df, 0x3030181, 0xc0c0606, 0x30301818, 0xc0c06060, 0x3038180, 0xe0e0703, 0x4838201c, 0x8060a0b0, 0x818301c1, 0x60d0706, 0x38380c1c, 0x60f03070, 0x83c0c1e0, 0xf030781])
set_option maxRecDepth 10000 in
def packedNum_173 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3c0c1e06, 0xf0307818, 0x1c1e0e0, 0x3088184, 0xc220611, 0x30881844, 0xc2206110, 0x8818440, 0x22061103, 0x8818440c, 0x20611030, 0x818440c2, 0x6110308, 0x18440c22, 0x61103088, 0x8440c220, 0x11030881, 0x440c2206, 0x10308818, 0x40c22061, 0x3088184, 0xc220611, 0x30881844, 0xc2206110, 0x8818440, 0x22061103, 0x8838440c, 0x40612030, 0x818481c2, 0x6130309, 0x184c0c26, 0x61303098, 0x84c0c260, 0x13030981, 0x4c0c2606, 0x40309838, 0x40c280e1, 0x30a8185, 0xc2a0615, 0x30a81854, 0xc2a06150, 0xa818540, 0x2a061503, 0xa818540c, 0xa0615030, 0x818540c2, 0x615030a, 0x18540c2a, 0x615030a8, 0x8540c2a0, 0x15030a81, 0x540c2a06, 0x5030a818, 0x40c2a061, 0x30a8185, 0xc2a0615, 0x30a81854, 0xc2a06150, 0xa818540, 0x2a061503, 0xa818540c, 0xa0615030, 0x818540c2, 0x615030a])
set_option maxRecDepth 10000 in
def packedNum_174 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x18540c2a, 0x615030a8, 0x8540c2a0, 0x15030a81, 0x540c2a06, 0x5030a818, 0x40c2a061, 0x30a8185, 0xc2a0615, 0x30a81854, 0xc2a06150, 0xb018541, 0x2e061607, 0xb8185c0c, 0xe0617030, 0x8185c0c2, 0x617030b, 0x185c0c2e, 0x617030b8, 0x85c0c2e0, 0x17030b81, 0x5c0c2e06, 0x7030b818, 0xc0c2e061, 0x30b8185, 0xc2e0617, 0x30b8185c, 0xc2e06170, 0xc0385c1, 0x32061903, 0xc818640c, 0x20619030, 0x18640c3])
set_option maxRecDepth 10000 in
def packedNum_175 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_167, packedNum_168, packedNum_169, packedNum_170, packedNum_171, packedNum_172, packedNum_173, packedNum_174])
set_option maxRecDepth 10000 in
def packedNum_176 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2e0003f, 0x80407c01, 0x3700c13, 0xc0507e02, 0xc2b80c11, 0xe0405f01, 0x44ac0924, 0x702c9981, 0xd2760613, 0x381c4fc0, 0x814b03ca, 0x5c112a60, 0x4cad8245, 0x6e0a15f0, 0x2c8fc154, 0x5705d238, 0x194be0c2, 0xa5834d1c, 0xe35306d, 0xd6c1d6ae, 0x7daf83c, 0x8be10457, 0x4490821, 0x25a08d25, 0x8258ae12, 0xca704c51, 0xe1415609, 0x516c298a, 0x70aca185, 0xd2961614, 0xb85c53c2, 0x815b0bca, 0x28316841, 0xcdad064d, 0xb61a4570, 0x6c4cc358, 0x570dc9f8, 0x392b61c1, 0x2d074d6c, 0x1e15b0ee, 0x4cc3d6ac, 0xfc9b87c, 0x27e2013b, 0x884d4441, 0x13310dae, 0xc4526e22, 0xc9f88c4e, 0x62414711, 0x4d1c4929, 0x112da589, 0xd6da2636, 0x989d1b44, 0x813713c9, 0xfc512762, 0x4ca38a44, 0x8e2a14b1, 0xacd2c556, 0x5915daa8, 0x598aa2c3, 0xad0b4528, 0x2e34216c, 0xd685d694, 0x17db50bc, 0x8ce30457])
set_option maxRecDepth 10000 in
def packedNum_177 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8c51bc61, 0x56f18eb3, 0x86528c32, 0xcab0cc53, 0xc3416619, 0x49586948, 0xb1ae2b8d, 0xd8c63645, 0x58dd19c6, 0x846f1be3, 0xbc71ace3, 0xcc0a0e55, 0x8e158371, 0x7c15c360, 0x6f110338, 0x7426c278, 0xb30ea558, 0x3ba461d8, 0xd1c784ac, 0x1e9ab8f2, 0x6de3db67, 0x8fb19c7c, 0xd671fa37, 0xc80ade3f, 0xc2b85809, 0xe228670f, 0x24a8500d, 0xd1dc990d, 0x24ae40a4, 0x790699c8, 0x2c5a2113, 0x9c868d44, 0x22b790f5, 0xae168372, 0x8c19c400, 0x36144378, 0x8a2ac449, 0x1b116598, 0x4624e169, 0xd9c8d6ae, 0x23db791c, 0xade48567, 0x85c09c91, 0x8570dc23, 0xc470ce20, 0xa50a41b, 0xa4915a23, 0x891c9346, 0x72552b92, 0x74de4b26, 0x3130d589, 0xd467265b, 0x9c9b8de4, 0x76b79395, 0x6e178272, 0x9019c380, 0x2a14c378, 0x78264351, 0x1b93c5a8, 0x5024527d, 0x99ca14ba, 0x28d37944, 0x6ba52351, 0x94cd9ca5])
set_option maxRecDepth 10000 in
def packedNum_178 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x56a29db7, 0xc3006e54, 0x2787211, 0xe248670f, 0x24d8540d, 0xe2a8a315, 0xc2cc5594, 0x70b68d8a, 0x6a662492, 0x3cae68e5, 0xc1b395ed, 0xc658b6f2, 0x6719cb28, 0x6f2d2359, 0xb626c5ac, 0xa716e518, 0x5c9562e0, 0xd3cba68e, 0x2f1ab976, 0x8b65ec57, 0x95a528be, 0x2472fd1b, 0xcc14da60, 0xdb0984d1, 0xa6236d30, 0xc4d8c58d, 0xe31ca318, 0x92ac6414, 0x393c958c, 0x5b4f329a, 0x5ccc6ae6, 0x3a2d99b1, 0x8e67a373, 0xa2954d04, 0x55349a39, 0xd46b269b, 0x999ab154, 0x4a13f1e4, 0x53cd6286, 0x27cab9ae, 0x2c65715b, 0x97e59cba, 0x96f328b5, 0x8d847c67, 0x5ad9b093, 0x66d36336, 0x9158db6d, 0xb3762d1b, 0xf8c66f45, 0x51c1198d, 0x146b3863, 0xbce3ace7, 0xbcad9c95, 0xd65d9632, 0xb08d8cb2, 0x56361231, 0xe66b472b, 0xb51ced98, 0x74d673a1, 0x4cceaade, 0x2089b8f4, 0x27e4693b, 0x94051495, 0x15b3acab])
set_option maxRecDepth 10000 in
def packedNum_179 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcbc2c676, 0xb598059, 0xc6816f33, 0xcd14ed4c, 0x53bda89d, 0x6ae6e35, 0xd9ccd64f, 0x935d3c5a, 0x9cf36c67, 0xd5b59e8d, 0xcc7b36f3, 0xf159cf7a, 0x6f3e6b51, 0xfb0c47d5, 0x371f81b0, 0x3d9333f4, 0x4ec8326e, 0x2589f91c, 0x29651147, 0x9fc58cb0, 0xa463fcb7, 0xd0068e76, 0x9aaa02d2, 0x281b5d40, 0xad8d046c, 0x9381b2a0, 0x66da7436, 0x2a0edbd0, 0x446d3de3, 0xdc7c2668, 0x3c9d9084, 0x8e4b93f2, 0x6252ca32, 0x4b425a39, 0xb6aa853, 0xb2a18d65, 0x87455435, 0x7c2502e, 0xd013852, 0xde25067, 0x8c049c55, 0x9631ac95, 0xcc22ce5e, 0x8b799a5a, 0xa7724534, 0xe974dc4a, 0xf40133a1, 0x69284a6, 0x5222d991, 0x845e449b, 0xa913acc8, 0xa80fa295, 0x6e1a8270, 0x7411d150, 0x6f12c338, 0x6c2562b0, 0xb597c58c, 0x8b235338, 0x8f51746e, 0x365239cc, 0x4de80a67, 0x220d550a, 0xb67461b3, 0xd1a6d48c])
set_option maxRecDepth 10000 in
def packedNum_180 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22aa36db, 0xe8e46644, 0xd1a91d8c, 0xb47e37a3, 0x22b63692, 0x3a408d4b, 0x9a573692, 0x592169c7, 0x8e32a44d, 0x56309274, 0xfa4cc6e2, 0x472689f8, 0xb3296531, 0xb7a4858c, 0x7a247494, 0x975024aa, 0x38132a1a, 0x68c9326d, 0xa38d2911, 0xb51475a5, 0x5276b291, 0x236a2719, 0xc90d6d4a, 0x20d127ad, 0xa4a81b25, 0xf2569583, 0xa96856c6, 0x423d4b11, 0x5cdb48e7, 0xb5ab1ea9, 0xca8d35a4, 0x5cd99276, 0x5a44a2b2, 0x278ca8f4, 0x93a5f1b5, 0x3812b188, 0x4fc7e266, 0x29ca3936, 0x48e5a94b, 0xa60954f6, 0xb4b40d32, 0x52e6aa8f, 0x62aa5eda, 0x6319274c, 0xe4cc7125, 0xb21c9b8f, 0xc27e4813, 0x7a6458c9, 0x1a374ccb, 0x94e947e7, 0xd1369ee9, 0xc69ab614, 0x26d95366, 0x6d469b4a, 0x386de9bb, 0x958c849d, 0x401331c8, 0x4ec8826e, 0x2749f922, 0x47e72237, 0xa72954ea, 0xb594e9aa, 0x93c8b49d, 0x93327a59])
set_option maxRecDepth 10000 in
def packedNum_181 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x49fc584f, 0x2da9408d, 0x650ab528, 0x48d4a196, 0x528a5a94, 0x3c66519b, 0x293e284a, 0x2630a90d, 0xbca515e5, 0x97169454, 0x574fca0a, 0x4b2b6a41, 0xa1a98959, 0xa0947500, 0x53d44296, 0x535a528c, 0x8c0a735c, 0xaa05314f, 0x13b5449b, 0x1532a8a9, 0x4ab2a8d5, 0xcab17c55, 0x15f5574a, 0x5662d2b, 0xbafaad47, 0xeab85595, 0xf15a576b, 0xf15f6aca, 0x86beac0d, 0xa2ab9325, 0xc6df5626, 0x4e592b82, 0x5e49cb29, 0xbe2cd1f5, 0xb437c59e, 0x5f1696fa, 0x58ca3ad5, 0x8aab314b, 0xab04cd6b, 0x93b56c9b, 0x56127eae, 0x9a4ace52, 0xab62565a, 0xd5956dac, 0xa5beb2ad, 0x1acab815, 0x8ad84c97, 0x9b655c9a, 0x397429cb, 0xd632ae09, 0x8ebb4645, 0xea52d732, 0x6d5d9a52, 0x6d266bbc, 0x9dadc4dd, 0xb893f5bc, 0x5bd78ace, 0x5ea33af3, 0x8dcbdc6f, 0xafb59d7c, 0xc675fab7, 0x980adcbf, 0xdad2f456, 0xac0b705f])
set_option maxRecDepth 10000 in
def packedNum_182 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x656982af, 0x85f1a02f, 0x4acac1b6, 0x52f05298, 0x2b705f5a, 0x2979294c, 0x1ac2fcd, 0xcec345a6, 0x115bd87a, 0x6b625b3b, 0x8b8b4c53, 0xb7b1959d, 0xc7367636, 0xdb18f6de, 0x6463d320, 0x8ccc9576, 0x31255993, 0x45a6392b, 0x994afac9, 0x63331459, 0xcc8d6665, 0xcd918f4a, 0x665eb2b2, 0xc48cc394, 0x33105198, 0xc1566352, 0x99994acc, 0x6dab3349, 0xb4ce3576, 0x3cd6d9d6, 0x6767db1b, 0xa16d6d03, 0xb3b44dbd, 0xd256f68e, 0x19d3d04e, 0x69522aaa, 0x4cecda55, 0x34f199a6, 0x276a0a6, 0xd570ce9f, 0x932d81b, 0xed4a4566, 0x69bdaa4c, 0x46b2bd35, 0x52a8cc93, 0xa336591a, 0x6b766a52, 0xe9aececd, 0xc03935f9, 0xfcd887c6, 0x344d1b20, 0x7c698ab3, 0xb42fcd99, 0x3f354959, 0xd6b566d5, 0x1f1b68e4, 0x6e23f36f, 0xafad7575, 0xb56959b9, 0x97c6eab2, 0x9bc2c8dd, 0xcaa3464d, 0xcde97c69, 0xcdd5be2f])
set_option maxRecDepth 10000 in
def packedNum_183 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x66fdbeb5, 0x6cad213, 0xd382999c, 0x1d67709a, 0xd9c4adee, 0xa3438a9, 0xf4e36767, 0x901c9c7c, 0x7e7243e3, 0xc1498e50, 0x2d38a959, 0xe647072e, 0x5d5cd8e4, 0x73abeb8d, 0x4ee7d65, 0x2b219d42, 0x23d62c95, 0x9cb4cee1, 0xb93184a, 0xae1a4d74, 0x29f5c64e, 0x274a383a, 0xd254e9c7, 0x2b889358, 0xad677513, 0x9dd6adee, 0x4c22a860, 0x8aae0675, 0xb0975d74, 0x6e76533b, 0xa8268ed4, 0xbb3ae551, 0xee67676d, 0x1c9ddcf4, 0x77c3e3bc, 0x2acf007e, 0x3c25f9d9, 0x47276dab, 0x5dcaeaf1, 0x2b2bc75f, 0xcea93679, 0x8d9e52f, 0x57993f2f, 0x76faee37, 0xa3ac4d9e, 0xca36768a, 0x9de86cab, 0x7833a8a0, 0x6ab806f5, 0xd499de94, 0x5a7ad37b, 0xec8acf49, 0xb7bdb59d, 0xf7b5c7ba, 0x9d9f0af4, 0x7c9aa3e2, 0xcecf6364, 0x3e99e9f3, 0x7c7d439, 0x9f70fcfb, 0xb93d456, 0xcf8a567e, 0x4df1f96a, 0x57edbf3f])
set_option maxRecDepth 10000 in
def packedNum_184 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcafaf9d7, 0x2bd6569f, 0x38277f6b, 0x9d5408aa, 0xc922abe1, 0xcef62557, 0xfd1b9f94, 0x646f1be3, 0xed46addb, 0x3ebe69d5, 0x37c7fd, 0x8d6016fd, 0x80932bdc, 0x24cff354, 0xc088de03, 0x14281522, 0x2042f503, 0x230c0f18, 0x4d493282, 0x299a052d, 0x7829b3c1, 0xc6df05b6, 0x941a1f20, 0x4a446a89, 0xb60e6a30, 0x41bec1ed, 0x6508d708, 0x24d45ab2, 0x7584db2c, 0x4904f0a3, 0x37ac419d, 0xaa355c8, 0x9be0e4cf, 0x63895424, 0x4bb05245, 0xc289b60b, 0xc7c8593e, 0xa18ae10b, 0x12eb1e4a, 0xb0ca6583, 0x55a20f4e, 0x786e31c3, 0xd8d70e46, 0x3c3d1be1, 0x80455281, 0xbd650cea, 0x7d1aae81, 0xdf102678, 0x448de214, 0x5e88d36c, 0x254bd121, 0x3e4449da, 0x1014e898, 0x1b5ea49d, 0x8a23ec4f, 0x29d14d7c, 0xbd693a21, 0xc758aa32, 0x61b26d15, 0x9b458d1, 0xabd23687, 0xadf62b6d, 0x68b82245, 0xf68b0e93])
set_option maxRecDepth 10000 in
def packedNum_185 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb4611922, 0xda368789, 0xd6316cab, 0xc92344ed, 0x8719a568, 0x6ad1e346, 0x4f8d9a5c, 0x386ad1bb, 0xad472d5e, 0x1db5b8e9, 0x16e3c8af, 0x8f9ad47b, 0x46b1fc5a, 0xc8291640, 0xa3f9091b, 0x64448b21, 0x52ec7095, 0xb2325f91, 0xd4e4768, 0x4925afc9, 0x12991913, 0xf4945724, 0x116692ca, 0x9a4c4bd2, 0xcc9a4865, 0xc9221548, 0x9b1b6382, 0x548f09b4, 0x4e6db239, 0x9b49f9e2, 0x281448f4, 0xd163e2a9, 0x888ad4a2, 0x8b529456, 0xca91c253, 0x57d95638, 0x65768b2b, 0x1aeca4d5, 0x52cd7c96, 0x4d1e2329, 0x59662ecb, 0x24ab2ba4, 0xecb69765, 0xe47c9693, 0xde5d46b2, 0x652ecac8, 0xad2e3459, 0xbcd5a032, 0x5b97e2bc, 0x618b5304, 0x1bcc48d6, 0x3223f98d, 0x9566548b, 0x999a4cbc, 0x2bd3395c, 0x4c659a68, 0xd6681133, 0xa6aad534, 0xe334c859, 0x9329549a, 0xa9525e2c, 0x59b22ac0, 0xd8db34c6, 0xacbe4da6])
set_option maxRecDepth 10000 in
def packedNum_186 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4b659b1a, 0xda6e6db3, 0xbca24c04, 0x8b331649, 0xe250a706, 0x699ca344, 0x74acb39c, 0xaecea992, 0x3bd649d9, 0xd1e7548d, 0x9de32cf0, 0x4cb3ca5d, 0xcf48d678, 0xa659d11b, 0xa7b2cd3b, 0x53f40c99, 0x53e56a9c, 0xd5ea7dae, 0x2894b54f, 0xf8cd2617, 0xd5015aa7, 0x135ca06b, 0xae522cf4, 0xc9bcd25, 0xcf4213ba, 0xd45ae532, 0x51a16b74, 0x802bb3e1, 0x3f50d5ea, 0x3e951a1f, 0x1b2886cd, 0x6b0a1d13, 0x2a2f814f, 0x5025767e, 0x56aa29b3, 0x68b8e143, 0x62c5191c, 0x343c59a1, 0x65ae8d8d, 0xca39364d, 0xd24747c6, 0x5b8a49da, 0x892f76c9, 0xd60926af, 0x452ed208, 0xd72b967a, 0x2099a6c2, 0x6ea49b55, 0x948d949c, 0xb1d2a8d2, 0x2c167934, 0x5be6d2d7, 0xa59b14ec, 0x6a94ba34, 0x532d9298, 0x145a5a36, 0x29aaf905, 0x1b2536d5, 0x949454a7, 0x29d29d4c, 0x4a4da852, 0xe2674f56, 0xdb8c4dda, 0x993f7709])
set_option maxRecDepth 10000 in
def packedNum_187 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb29f6c0f, 0x84b8540d, 0xf95117ca, 0x48dc2a34, 0x7ca95be5, 0xaf267534, 0x9db8e4dd, 0xfa13f774, 0x4ddb0266, 0x7789db90, 0x2c2fa93f, 0xd50d76a7, 0x823aa5b0, 0xdc904ed8, 0x817bbe0a, 0x7068377d, 0x48de2607, 0x3aad1dd5, 0xa04ed902, 0x7bc00adc, 0x60617dc1, 0x86ad0db5, 0xbd36d5c9, 0xf953870a, 0x6053aac0, 0x6d7e1275, 0xb28e358c, 0x3e5671f6, 0xda932ab4, 0xda6b46ba, 0xad9bed6a, 0x4895507c, 0xd561f290, 0x37caddb6, 0x2b96fb5c, 0x315755f, 0x707947aa, 0x258e2729, 0x6ad0b7d6, 0xbadd48a4, 0xe5521c2b, 0xb141ab83, 0xc5e2292d, 0xdc98d645, 0x97081476, 0x79156282, 0x31abc3e5, 0xb32e2dc1, 0x99d6c5f6, 0xe71376e4, 0x4fde3276, 0x8a4a4bf8, 0x8c95d349, 0xd7d1d2bd, 0x14b84ca3, 0x6bd69515, 0xa3d7f1b, 0x51594b85, 0x44cebe69, 0xb73c9bb7, 0xd27ef213, 0x1b204a5f, 0xd967938b, 0xbe6e2d72])
set_option maxRecDepth 10000 in
def packedNum_188 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4495cf25, 0xc3492456, 0x804ce4f2, 0x63b049dd, 0x702d7289, 0xb3d84d8e, 0x6236bb0d, 0xddac56df, 0xb1dbf58c, 0x46b64576, 0xd8e8d6c6, 0xa75b2532, 0xd922575b, 0x92ed908d, 0x96536daf, 0x84cecb6f, 0xbb349dd9, 0x74ad1615, 0xbd32d5a9, 0x7b5ab39a, 0xaed06b76, 0x6122b264, 0xd94ca55a, 0x2c51ed16, 0x6d8b4a5c, 0x8224f4d4, 0xa2b284ad, 0x4d25d85c, 0x56e2e097, 0xa71ab45e, 0x292ca92b, 0xd3691630, 0xb64a712a, 0xd9625368, 0x4a5c3251, 0xb4ea468c, 0x849e9e8a, 0x365c95b0, 0x32df6916, 0x6d3c996d, 0xaa6fb513, 0x1ad628d6, 0x5e38ba09, 0x756c47db, 0xb2d95e62, 0x33b69bed, 0xd126edf9, 0x9fbce4ed, 0x6da357fc, 0x5c6d72e3, 0xb68bedb0, 0x26ee0133, 0xbd04edd4, 0x2358089f, 0xadd6916e, 0x89a5ba95, 0x96fa5cb7, 0xa502e048, 0xb85365b, 0x26b17146, 0x85c75c2e, 0x2d7cb92b, 0xf2e52b17, 0x9eb45ccd])
set_option maxRecDepth 10000 in
def packedNum_189 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf971932b, 0xd35f2e86, 0x4eba4a75, 0xea2f972a, 0xbe5d71c2, 0x76d70bb1, 0xdc2ee6e1, 0xbc1b45de, 0x2b57795a, 0x5e2dc2f0, 0x470bb8a5, 0x2f3ae179, 0x63e5e8db, 0x97b264bd, 0xc91af54a, 0x6bdca25e, 0x72897c16, 0x35f2926f, 0xdd6abeab, 0xbafc0c57, 0xe0a35fa1, 0xa37f16eb, 0x966ff4, 0x6ec05b16, 0xfa8cb813, 0xb26071b6, 0x7fb74be5, 0x9f3048e9, 0xc11b060a, 0x6e98357c, 0x60f1f300, 0xb78c2132, 0x2fa4e983, 0x9be612dc, 0x985a64c2, 0xa9b70c0f, 0x6bdc9261, 0xf0f98726, 0x25f04930, 0x837cc392, 0xf311ae18, 0x39226245, 0xf97d134c, 0xf64d3132, 0x34c500a5, 0x152f97e1, 0x2362d1c3, 0x87946c30, 0x1f2fd049, 0xc60be62e, 0x6f98cb70, 0x63618b1a, 0x246c7037, 0x3150e189, 0x3e62e1f, 0x97f124c6, 0xc1c31d6f, 0x4c643e62, 0x48d8093, 0xa6341f31, 0xea7cc089, 0xf3032698, 0x7d32e3c5, 0xa98526dc])
set_option maxRecDepth 10000 in
def packedNum_190 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x145f30d2, 0x6cc2c9a6, 0x210c5901, 0x3e6441bb, 0x92370c8d, 0x1c3254c9, 0xc852664d, 0x69593c70, 0x6444f328, 0x7cca5b8, 0x3270e194, 0xa386521f, 0x191a4cca, 0x68d7248e, 0xcc911ee5, 0xc8c192a4, 0x865a1f32, 0x7a55cbab, 0xc3302f99, 0xb4236631, 0xe19907cc, 0x601c3336, 0x70cc83e6, 0x330f9988, 0x3e65e553, 0x9ad7ccd0, 0xd13368f9, 0xce1be66e, 0x6f99c970, 0x66812b3a, 0x70ced23, 0x33d4f99e, 0x3e6721c, 0x19d87ccf, 0xa1f33a0e, 0xccd4ac67, 0xf4ab9f37, 0x2e6cdf33, 0xb26dd013, 0xb33f6a99, 0x3891682d, 0xe1a127cc, 0x88993438, 0x22d16346, 0x46483878, 0x1a68c1f3, 0xa437cd1d, 0x5a3498f9, 0xc4098695, 0xad1a4b50, 0x6224cb4b, 0xd70d32b8, 0x3474cda6, 0xeb868497, 0xb7a92ad0, 0x69374e48, 0x8d3536e8, 0x44b97b12, 0x6e8b5a34, 0x5265d152, 0x234f489a, 0x45b86a0d, 0xc9a9348d, 0xa8da3538])
set_option maxRecDepth 10000 in
def packedNum_191 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7cd543e6, 0x578f9ab3, 0x386b15f3, 0xaa83ed66, 0x5333427d, 0xd60a76ae, 0x2699aa4e, 0x6a64db4f, 0xa31d68a7, 0x75c473ad, 0x9326bad7, 0x9adb54d7, 0x9735f8a, 0x4d7da06c, 0x18b9ae35, 0xc6c49136, 0x1a6cd85a, 0x1364489b, 0x99a46cad, 0xc1b3b4ed, 0xd2d77688, 0x4dda9aae, 0x6b4bbb52, 0x9a6b4493, 0xb6154d74, 0x553692c9, 0xd951aed6, 0x289b2134, 0x6da53365, 0xb7cdbab8, 0x3592b5b7, 0x52e6e11f, 0xbb8a7cdc, 0x68f77246, 0x4dc8b26e, 0x54b9ba46, 0xa6ea9937, 0xb94edd9a, 0x73949db, 0xc4a4e2c5, 0x7dbc03ec, 0x3008b3c2, 0x31de52ce, 0x330738c8, 0x38634087, 0xbc07cddc, 0x5337a8f9, 0xde43e6f4, 0x6f9bda34, 0x6fb1f37c, 0xb78c7498, 0x37cae9be, 0xe3a6fc59, 0x9bfb60df, 0x2993808f, 0x4e01bc70, 0x1469c0a6, 0x87045938, 0x1954e0db, 0x93844d9c, 0x15b07089, 0x99c2814e, 0xc913864, 0x64e1db67])
set_option maxRecDepth 10000 in
def packedNum_192 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1c3b])
set_option maxRecDepth 10000 in
def packedNum_193 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_176, packedNum_177, packedNum_178, packedNum_179, packedNum_180, packedNum_181, packedNum_182, packedNum_183, packedNum_184, packedNum_185, packedNum_186, packedNum_187, packedNum_188, packedNum_189, packedNum_190, packedNum_191, packedNum_192])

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

set_option maxHeartbeats 0 in
theorem rawVars_ofFn (x : Fin 6 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) := by
  revert x
  decide +kernel

set_option maxHeartbeats 0 in
theorem sum_bits_n (m : Nat) (hm : m < 64) :
    (∑ i : Fin 6, if m.testBit i.val then 2 ^ (i : Nat) else 0) = m := by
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

def targetFn (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (4007717024 * 2 ^ 32 + 3938494464) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxHeartbeats 0 in
theorem targetFn_eq : ∀ x : Fin 6 → Bool, targetFn x =
    Nat.testBit targetTable (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by
  decide +kernel

def m_323 : Nat := packedNum_12
def s_323 : List Nat := [packedNum_13, packedNum_14, packedNum_15]
def g_323 : Nat := packedNum_16
def bds_323 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_323 : KnownBin bds_323 := by intro b hb; simp [bds_323] at hb
theorem sub_323 : ∀ b ∈ bds_323, m_323 &&& b.1 = b.1 := by intro b hb; simp [bds_323] at hb
theorem gl_323 : ∀ b ∈ bds_323, canon b.1 g_323 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_323] at hb
set_option maxRecDepth 10000 in
def f_323 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_323 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_323 : dagCheckRootsF m_323 g_323 bds_323 (dagRefF 1 (dagTraceF m_323 s_323 3 f_323) l_323 0) s_323 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_323_0 : treeBlockF 0 1 (dagCheckNodeF m_323 g_323 bds_323 1 (dagTraceF m_323 s_323 3 f_323) l_323) = true := by decide +kernel
theorem nc_323 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_323 g_323 bds_323 1 (dagTraceF m_323 s_323 3 f_323) l_323) k = true := (fun _ h1 h2 => treeBlockF_at nb_323_0 h1 h2)
theorem lb_323 : LowerBin m_323 s_323 g_323 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_323 sub_323 gl_323 rc_323 nc_323
def m_383 : Nat := packedNum_17
def s_383 : List Nat := [packedNum_18, packedNum_19, packedNum_20, packedNum_21]
def g_383 : Nat := packedNum_22
def bds_383 : List (Nat × List Nat × Nat × Nat) := [(m_323, s_323, 4, g_323)]
theorem kn_383 : KnownBin bds_383 := by
  intro b hb; simp only [bds_383, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_323
theorem sub_383 : ∀ b ∈ bds_383, m_383 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_383, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_383 : ∀ b ∈ bds_383, canon b.1 g_383 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_383, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_383 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_383 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_383 : dagCheckRootsF m_383 g_383 bds_383 (dagRefF 0 (dagTraceF m_383 s_383 4 f_383) l_383 0) s_383 4 = true := by decide +kernel
theorem nc_383 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_383 g_383 bds_383 0 (dagTraceF m_383 s_383 4 f_383) l_383) k = true := by omega
theorem lb_383 : LowerBin m_383 s_383 g_383 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_383 sub_383 gl_383 rc_383 nc_383
def m_378 : Nat := packedNum_23
def s_378 : List Nat := [packedNum_24, packedNum_25, packedNum_26, packedNum_12]
def g_378 : Nat := packedNum_27
def bds_378 : List (Nat × List Nat × Nat × Nat) := [(m_323, s_323, 4, g_323)]
theorem kn_378 : KnownBin bds_378 := by
  intro b hb; simp only [bds_378, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_323
theorem sub_378 : ∀ b ∈ bds_378, m_378 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_378, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_378 : ∀ b ∈ bds_378, canon b.1 g_378 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_378, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_378 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_378 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_378 : dagCheckRootsF m_378 g_378 bds_378 (dagRefF 0 (dagTraceF m_378 s_378 4 f_378) l_378 0) s_378 4 = true := by decide +kernel
theorem nc_378 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_378 g_378 bds_378 0 (dagTraceF m_378 s_378 4 f_378) l_378) k = true := by omega
theorem lb_378 : LowerBin m_378 s_378 g_378 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_378 sub_378 gl_378 rc_378 nc_378
def m_293 : Nat := packedNum_26
def s_293 : List Nat := [packedNum_28, packedNum_29, packedNum_15]
def g_293 : Nat := packedNum_30
def bds_293 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_293 : KnownBin bds_293 := by intro b hb; simp [bds_293] at hb
theorem sub_293 : ∀ b ∈ bds_293, m_293 &&& b.1 = b.1 := by intro b hb; simp [bds_293] at hb
theorem gl_293 : ∀ b ∈ bds_293, canon b.1 g_293 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_293] at hb
set_option maxRecDepth 10000 in
def f_293 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_293 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_293 : dagCheckRootsF m_293 g_293 bds_293 (dagRefF 1 (dagTraceF m_293 s_293 3 f_293) l_293 0) s_293 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_293_0 : treeBlockF 0 1 (dagCheckNodeF m_293 g_293 bds_293 1 (dagTraceF m_293 s_293 3 f_293) l_293) = true := by decide +kernel
theorem nc_293 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_293 g_293 bds_293 1 (dagTraceF m_293 s_293 3 f_293) l_293) k = true := (fun _ h1 h2 => treeBlockF_at nb_293_0 h1 h2)
theorem lb_293 : LowerBin m_293 s_293 g_293 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_293 sub_293 gl_293 rc_293 nc_293
def m_375 : Nat := packedNum_31
def s_375 : List Nat := [packedNum_32, packedNum_33, packedNum_34, packedNum_20]
def g_375 : Nat := packedNum_35
def bds_375 : List (Nat × List Nat × Nat × Nat) := [(m_293, s_293, 4, g_293)]
theorem kn_375 : KnownBin bds_375 := by
  intro b hb; simp only [bds_375, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_293
theorem sub_375 : ∀ b ∈ bds_375, m_375 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_375, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_375 : ∀ b ∈ bds_375, canon b.1 g_375 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_375, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_375 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_375 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_375 : dagCheckRootsF m_375 g_375 bds_375 (dagRefF 0 (dagTraceF m_375 s_375 4 f_375) l_375 0) s_375 4 = true := by decide +kernel
theorem nc_375 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_375 g_375 bds_375 0 (dagTraceF m_375 s_375 4 f_375) l_375) k = true := by omega
theorem lb_375 : LowerBin m_375 s_375 g_375 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_375 sub_375 gl_375 rc_375 nc_375
def m_258 : Nat := packedNum_36
def s_258 : List Nat := [packedNum_37, packedNum_38, packedNum_39]
def g_258 : Nat := packedNum_40
def bds_258 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_258 : KnownBin bds_258 := by intro b hb; simp [bds_258] at hb
theorem sub_258 : ∀ b ∈ bds_258, m_258 &&& b.1 = b.1 := by intro b hb; simp [bds_258] at hb
theorem gl_258 : ∀ b ∈ bds_258, canon b.1 g_258 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_258] at hb
set_option maxRecDepth 10000 in
def f_258 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_258 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_258 : dagCheckRootsF m_258 g_258 bds_258 (dagRefF 1 (dagTraceF m_258 s_258 3 f_258) l_258 0) s_258 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_258_0 : treeBlockF 0 1 (dagCheckNodeF m_258 g_258 bds_258 1 (dagTraceF m_258 s_258 3 f_258) l_258) = true := by decide +kernel
theorem nc_258 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_258 g_258 bds_258 1 (dagTraceF m_258 s_258 3 f_258) l_258) k = true := (fun _ h1 h2 => treeBlockF_at nb_258_0 h1 h2)
theorem lb_258 : LowerBin m_258 s_258 g_258 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_258 sub_258 gl_258 rc_258 nc_258
def m_367 : Nat := packedNum_41
def s_367 : List Nat := [packedNum_42, packedNum_32, packedNum_43, packedNum_18]
def g_367 : Nat := packedNum_44
def bds_367 : List (Nat × List Nat × Nat × Nat) := [(m_258, s_258, 4, g_258)]
theorem kn_367 : KnownBin bds_367 := by
  intro b hb; simp only [bds_367, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_258
theorem sub_367 : ∀ b ∈ bds_367, m_367 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_367, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_367 : ∀ b ∈ bds_367, canon b.1 g_367 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_367, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_367 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_367 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_367 : dagCheckRootsF m_367 g_367 bds_367 (dagRefF 0 (dagTraceF m_367 s_367 4 f_367) l_367 0) s_367 4 = true := by decide +kernel
theorem nc_367 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_367 g_367 bds_367 0 (dagTraceF m_367 s_367 4 f_367) l_367) k = true := by omega
theorem lb_367 : LowerBin m_367 s_367 g_367 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_367 sub_367 gl_367 rc_367 nc_367
def m_307 : Nat := packedNum_45
def s_307 : List Nat := [packedNum_39, packedNum_46, packedNum_47]
def g_307 : Nat := packedNum_48
def bds_307 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_307 : KnownBin bds_307 := by intro b hb; simp [bds_307] at hb
theorem sub_307 : ∀ b ∈ bds_307, m_307 &&& b.1 = b.1 := by intro b hb; simp [bds_307] at hb
theorem gl_307 : ∀ b ∈ bds_307, canon b.1 g_307 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_307] at hb
set_option maxRecDepth 10000 in
def f_307 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_307 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_307 : dagCheckRootsF m_307 g_307 bds_307 (dagRefF 1 (dagTraceF m_307 s_307 3 f_307) l_307 0) s_307 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_307_0 : treeBlockF 0 1 (dagCheckNodeF m_307 g_307 bds_307 1 (dagTraceF m_307 s_307 3 f_307) l_307) = true := by decide +kernel
theorem nc_307 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_307 g_307 bds_307 1 (dagTraceF m_307 s_307 3 f_307) l_307) k = true := (fun _ h1 h2 => treeBlockF_at nb_307_0 h1 h2)
theorem lb_307 : LowerBin m_307 s_307 g_307 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_307 sub_307 gl_307 rc_307 nc_307
def m_370 : Nat := packedNum_49
def s_370 : List Nat := [packedNum_36, packedNum_50, packedNum_51, packedNum_45]
def g_370 : Nat := packedNum_52
def bds_370 : List (Nat × List Nat × Nat × Nat) := [(m_307, s_307, 4, g_307)]
theorem kn_370 : KnownBin bds_370 := by
  intro b hb; simp only [bds_370, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_307
theorem sub_370 : ∀ b ∈ bds_370, m_370 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_370, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_370 : ∀ b ∈ bds_370, canon b.1 g_370 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_370, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_370 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_370 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_370 : dagCheckRootsF m_370 g_370 bds_370 (dagRefF 0 (dagTraceF m_370 s_370 4 f_370) l_370 0) s_370 4 = true := by decide +kernel
theorem nc_370 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_370 g_370 bds_370 0 (dagTraceF m_370 s_370 4 f_370) l_370) k = true := by omega
theorem lb_370 : LowerBin m_370 s_370 g_370 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_370 sub_370 gl_370 rc_370 nc_370
def m_396 : Nat := packedNum_5
def s_396 : List Nat := [packedNum_41, packedNum_53, packedNum_31, packedNum_54, packedNum_17]
def g_396 : Nat := packedNum_55
def bds_396 : List (Nat × List Nat × Nat × Nat) := [(m_383, s_383, 5, g_383), (m_378, s_378, 5, g_378), (m_375, s_375, 5, g_375), (m_367, s_367, 5, g_367), (m_370, s_370, 5, g_370), (m_258, s_258, 4, g_258), (m_293, s_293, 4, g_293), (m_307, s_307, 4, g_307), (m_323, s_323, 4, g_323)]
theorem kn_396 : KnownBin bds_396 := by
  intro b hb; simp only [bds_396, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_383
  · exact lb_378
  · exact lb_375
  · exact lb_367
  · exact lb_370
  · exact lb_258
  · exact lb_293
  · exact lb_307
  · exact lb_323
theorem sub_396 : ∀ b ∈ bds_396, m_396 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_396, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_396 : ∀ b ∈ bds_396, canon b.1 g_396 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_396, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_396 : Nat → Nat × Nat := unpackForestF packedNum_56 4 10
set_option maxRecDepth 10000 in
def l_396 : Nat → Nat → Option Nat := unpackLinksF packedNum_57 packedNum_58 8 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_396 : dagCheckRootsF m_396 g_396 bds_396 (dagRefF 14 (dagTraceF m_396 s_396 7 f_396) l_396 0) s_396 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_396_0 : treeBlockF 0 14 (dagCheckNodeF m_396 g_396 bds_396 14 (dagTraceF m_396 s_396 7 f_396) l_396) = true := by decide +kernel
theorem nc_396 : ∀ k, 0 ≤ k → k < 14 → (dagCheckNodeF m_396 g_396 bds_396 14 (dagTraceF m_396 s_396 7 f_396) l_396) k = true := (fun _ h1 h2 => treeBlockF_at nb_396_0 h1 h2)
theorem lb_396 : LowerBin m_396 s_396 g_396 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_396 sub_396 gl_396 rc_396 nc_396
def m_356 : Nat := packedNum_59
def s_356 : List Nat := [packedNum_60, packedNum_61, packedNum_62, 0xcccc]
def g_356 : Nat := packedNum_63
def bds_356 : List (Nat × List Nat × Nat × Nat) := [(m_307, s_307, 4, g_307)]
theorem kn_356 : KnownBin bds_356 := by
  intro b hb; simp only [bds_356, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_307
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
def m_202 : Nat := packedNum_64
def s_202 : List Nat := [packedNum_65, packedNum_66, 0x44004400]
def g_202 : Nat := packedNum_67
def bds_202 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_202 : KnownBin bds_202 := by intro b hb; simp [bds_202] at hb
theorem sub_202 : ∀ b ∈ bds_202, m_202 &&& b.1 = b.1 := by intro b hb; simp [bds_202] at hb
theorem gl_202 : ∀ b ∈ bds_202, canon b.1 g_202 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_202] at hb
set_option maxRecDepth 10000 in
def f_202 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_202 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_202 : dagCheckRootsF m_202 g_202 bds_202 (dagRefF 1 (dagTraceF m_202 s_202 3 f_202) l_202 0) s_202 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_202_0 : treeBlockF 0 1 (dagCheckNodeF m_202 g_202 bds_202 1 (dagTraceF m_202 s_202 3 f_202) l_202) = true := by decide +kernel
theorem nc_202 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_202 g_202 bds_202 1 (dagTraceF m_202 s_202 3 f_202) l_202) k = true := (fun _ h1 h2 => treeBlockF_at nb_202_0 h1 h2)
theorem lb_202 : LowerBin m_202 s_202 g_202 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_202 sub_202 gl_202 rc_202 nc_202
def m_343 : Nat := packedNum_68
def s_343 : List Nat := [packedNum_64, packedNum_69, packedNum_70, 0xcc00cc00]
def g_343 : Nat := packedNum_67
def bds_343 : List (Nat × List Nat × Nat × Nat) := [(m_202, s_202, 4, g_202)]
theorem kn_343 : KnownBin bds_343 := by
  intro b hb; simp only [bds_343, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_202
theorem sub_343 : ∀ b ∈ bds_343, m_343 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_343, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_343 : ∀ b ∈ bds_343, canon b.1 g_343 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_343, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_343 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_343 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_343 : dagCheckRootsF m_343 g_343 bds_343 (dagRefF 0 (dagTraceF m_343 s_343 4 f_343) l_343 0) s_343 4 = true := by decide +kernel
theorem nc_343 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_343 g_343 bds_343 0 (dagTraceF m_343 s_343 4 f_343) l_343) k = true := by omega
theorem lb_343 : LowerBin m_343 s_343 g_343 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_343 sub_343 gl_343 rc_343 nc_343
def m_329 : Nat := packedNum_71
def s_329 : List Nat := [packedNum_72, packedNum_73, packedNum_60, 0x44444444]
def g_329 : Nat := packedNum_74
def bds_329 : List (Nat × List Nat × Nat × Nat) := [(m_258, s_258, 4, g_258)]
theorem kn_329 : KnownBin bds_329 := by
  intro b hb; simp only [bds_329, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_258
theorem sub_329 : ∀ b ∈ bds_329, m_329 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_329, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_329 : ∀ b ∈ bds_329, canon b.1 g_329 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_329, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_329 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_329 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_329 : dagCheckRootsF m_329 g_329 bds_329 (dagRefF 0 (dagTraceF m_329 s_329 4 f_329) l_329 0) s_329 4 = true := by decide +kernel
theorem nc_329 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_329 g_329 bds_329 0 (dagTraceF m_329 s_329 4 f_329) l_329) k = true := by omega
theorem lb_329 : LowerBin m_329 s_329 g_329 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_329 sub_329 gl_329 rc_329 nc_329
def m_234 : Nat := packedNum_75
def s_234 : List Nat := [packedNum_76, packedNum_77, 0xc0c0]
def g_234 : Nat := packedNum_78
def bds_234 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_234 : KnownBin bds_234 := by intro b hb; simp [bds_234] at hb
theorem sub_234 : ∀ b ∈ bds_234, m_234 &&& b.1 = b.1 := by intro b hb; simp [bds_234] at hb
theorem gl_234 : ∀ b ∈ bds_234, canon b.1 g_234 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_234] at hb
set_option maxRecDepth 10000 in
def f_234 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_234 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_234 : dagCheckRootsF m_234 g_234 bds_234 (dagRefF 1 (dagTraceF m_234 s_234 3 f_234) l_234 0) s_234 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_234_0 : treeBlockF 0 1 (dagCheckNodeF m_234 g_234 bds_234 1 (dagTraceF m_234 s_234 3 f_234) l_234) = true := by decide +kernel
theorem nc_234 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_234 g_234 bds_234 1 (dagTraceF m_234 s_234 3 f_234) l_234) k = true := (fun _ h1 h2 => treeBlockF_at nb_234_0 h1 h2)
theorem lb_234 : LowerBin m_234 s_234 g_234 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_234 sub_234 gl_234 rc_234 nc_234
def m_335 : Nat := packedNum_79
def s_335 : List Nat := [packedNum_80, packedNum_81, packedNum_75, 0xc0c0c0c0]
def g_335 : Nat := packedNum_78
def bds_335 : List (Nat × List Nat × Nat × Nat) := [(m_234, s_234, 4, g_234)]
theorem kn_335 : KnownBin bds_335 := by
  intro b hb; simp only [bds_335, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_234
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
def m_388 : Nat := packedNum_1
def s_388 : List Nat := [packedNum_71, packedNum_82, packedNum_83, packedNum_59, 0xcccccccc]
def g_388 : Nat := packedNum_84
def bds_388 : List (Nat × List Nat × Nat × Nat) := [(m_370, s_370, 5, g_370), (m_356, s_356, 5, g_356), (m_343, s_343, 5, g_343), (m_329, s_329, 5, g_329), (m_335, s_335, 5, g_335), (m_307, s_307, 4, g_307), (m_234, s_234, 4, g_234), (m_258, s_258, 4, g_258), (m_202, s_202, 4, g_202)]
theorem kn_388 : KnownBin bds_388 := by
  intro b hb; simp only [bds_388, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_370
  · exact lb_356
  · exact lb_343
  · exact lb_329
  · exact lb_335
  · exact lb_307
  · exact lb_234
  · exact lb_258
  · exact lb_202
theorem sub_388 : ∀ b ∈ bds_388, m_388 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_388, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_388 : ∀ b ∈ bds_388, canon b.1 g_388 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_388, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_388 : Nat → Nat × Nat := unpackForestF packedNum_85 4 11
set_option maxRecDepth 10000 in
def l_388 : Nat → Nat → Option Nat := unpackLinksF packedNum_86 packedNum_87 8 3 11 4 4
set_option maxHeartbeats 0 in
theorem rc_388 : dagCheckRootsF m_388 g_388 bds_388 (dagRefF 14 (dagTraceF m_388 s_388 7 f_388) l_388 0) s_388 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_388_0 : treeBlockF 0 14 (dagCheckNodeF m_388 g_388 bds_388 14 (dagTraceF m_388 s_388 7 f_388) l_388) = true := by decide +kernel
theorem nc_388 : ∀ k, 0 ≤ k → k < 14 → (dagCheckNodeF m_388 g_388 bds_388 14 (dagTraceF m_388 s_388 7 f_388) l_388) k = true := (fun _ h1 h2 => treeBlockF_at nb_388_0 h1 h2)
theorem lb_388 : LowerBin m_388 s_388 g_388 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_388 sub_388 gl_388 rc_388 nc_388
def m_380 : Nat := 0xff00ff00
def s_380 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_380 : Nat := 0x15005700
def bds_380 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_380 : KnownBin bds_380 := by intro b hb; simp [bds_380] at hb
theorem sub_380 : ∀ b ∈ bds_380, m_380 &&& b.1 = b.1 := by intro b hb; simp [bds_380] at hb
theorem gl_380 : ∀ b ∈ bds_380, canon b.1 g_380 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_380] at hb
set_option maxRecDepth 10000 in
def f_380 : Nat → Nat × Nat := unpackForestF packedNum_88 5 10
set_option maxRecDepth 10000 in
def l_380 : Nat → Nat → Option Nat := unpackLinksF packedNum_89 packedNum_90 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_380 : dagCheckRootsF m_380 g_380 bds_380 (dagRefF 64 (dagTraceF m_380 s_380 5 f_380) l_380 0) s_380 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_380_0 : treeBlockF 0 32 (dagCheckNodeF m_380 g_380 bds_380 64 (dagTraceF m_380 s_380 5 f_380) l_380) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_380_1 : treeBlockF 32 64 (dagCheckNodeF m_380 g_380 bds_380 64 (dagTraceF m_380 s_380 5 f_380) l_380) = true := by decide +kernel
theorem nj_380_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_380 g_380 bds_380 64 (dagTraceF m_380 s_380 5 f_380) l_380) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_380_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_380_1 h1 h2)
theorem nc_380 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_380 g_380 bds_380 64 (dagTraceF m_380 s_380 5 f_380) l_380) k = true := nj_380_1
theorem lb_380 : LowerBin m_380 s_380 g_380 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_380 sub_380 gl_380 rc_380 nc_380
def m_364 : Nat := packedNum_91
def s_364 : List Nat := [packedNum_92, packedNum_93, packedNum_94, 0xff00]
def g_364 : Nat := packedNum_95
def bds_364 : List (Nat × List Nat × Nat × Nat) := [(m_323, s_323, 4, g_323)]
theorem kn_364 : KnownBin bds_364 := by
  intro b hb; simp only [bds_364, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_323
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
def m_348 : Nat := packedNum_96
def s_348 : List Nat := [packedNum_97, packedNum_98, packedNum_94, 0xf000f00]
def g_348 : Nat := packedNum_99
def bds_348 : List (Nat × List Nat × Nat × Nat) := [(m_293, s_293, 4, g_293)]
theorem kn_348 : KnownBin bds_348 := by
  intro b hb; simp only [bds_348, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_293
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
def m_340 : Nat := packedNum_100
def s_340 : List Nat := [packedNum_101, packedNum_97, packedNum_92, 0x55005500]
def g_340 : Nat := packedNum_102
def bds_340 : List (Nat × List Nat × Nat × Nat) := [(m_202, s_202, 4, g_202)]
theorem kn_340 : KnownBin bds_340 := by
  intro b hb; simp only [bds_340, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_202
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
def m_392 : Nat := packedNum_3
def s_392 : List Nat := [packedNum_100, packedNum_103, packedNum_96, packedNum_91, 0xff00ff00]
def g_392 : Nat := packedNum_104
def bds_392 : List (Nat × List Nat × Nat × Nat) := [(m_380, s_380, 6, g_380), (m_378, s_378, 5, g_378), (m_364, s_364, 5, g_364), (m_348, s_348, 5, g_348), (m_340, s_340, 5, g_340), (m_343, s_343, 5, g_343), (m_202, s_202, 4, g_202), (m_293, s_293, 4, g_293)]
theorem kn_392 : KnownBin bds_392 := by
  intro b hb; simp only [bds_392, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_380
  · exact lb_378
  · exact lb_364
  · exact lb_348
  · exact lb_340
  · exact lb_343
  · exact lb_202
  · exact lb_293
theorem sub_392 : ∀ b ∈ bds_392, m_392 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_392, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_392 : ∀ b ∈ bds_392, canon b.1 g_392 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_392, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_392 : Nat → Nat × Nat := unpackForestF packedNum_105 4 10
set_option maxRecDepth 10000 in
def l_392 : Nat → Nat → Option Nat := unpackLinksF packedNum_106 packedNum_107 9 4 10 5 5
set_option maxHeartbeats 0 in
theorem rc_392 : dagCheckRootsF m_392 g_392 bds_392 (dagRefF 21 (dagTraceF m_392 s_392 7 f_392) l_392 0) s_392 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_392_0 : treeBlockF 0 21 (dagCheckNodeF m_392 g_392 bds_392 21 (dagTraceF m_392 s_392 7 f_392) l_392) = true := by decide +kernel
theorem nc_392 : ∀ k, 0 ≤ k → k < 21 → (dagCheckNodeF m_392 g_392 bds_392 21 (dagTraceF m_392 s_392 7 f_392) l_392) k = true := (fun _ h1 h2 => treeBlockF_at nb_392_0 h1 h2)
theorem lb_392 : LowerBin m_392 s_392 g_392 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_392 sub_392 gl_392 rc_392 nc_392
def m_368 : Nat := 0xaaaaaaaa
def s_368 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_368 : Nat := 0x2a02aa
def bds_368 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_368 : KnownBin bds_368 := by intro b hb; simp [bds_368] at hb
theorem sub_368 : ∀ b ∈ bds_368, m_368 &&& b.1 = b.1 := by intro b hb; simp [bds_368] at hb
theorem gl_368 : ∀ b ∈ bds_368, canon b.1 g_368 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_368] at hb
set_option maxRecDepth 10000 in
def f_368 : Nat → Nat × Nat := unpackForestF packedNum_108 5 10
set_option maxRecDepth 10000 in
def l_368 : Nat → Nat → Option Nat := unpackLinksF packedNum_109 packedNum_110 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_368 : dagCheckRootsF m_368 g_368 bds_368 (dagRefF 64 (dagTraceF m_368 s_368 5 f_368) l_368 0) s_368 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_368_0 : treeBlockF 0 32 (dagCheckNodeF m_368 g_368 bds_368 64 (dagTraceF m_368 s_368 5 f_368) l_368) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_368_1 : treeBlockF 32 64 (dagCheckNodeF m_368 g_368 bds_368 64 (dagTraceF m_368 s_368 5 f_368) l_368) = true := by decide +kernel
theorem nj_368_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_368 g_368 bds_368 64 (dagTraceF m_368 s_368 5 f_368) l_368) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_368_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_368_1 h1 h2)
theorem nc_368 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_368 g_368 bds_368 64 (dagTraceF m_368 s_368 5 f_368) l_368) k = true := nj_368_1
theorem lb_368 : LowerBin m_368 s_368 g_368 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_368 sub_368 gl_368 rc_368 nc_368
def m_397 : Nat := 0xffffffff
def s_397 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_397 : Nat := 0x153f57ff
def bds_397 : List (Nat × List Nat × Nat × Nat) := [(m_368, s_368, 6, g_368)]
theorem kn_397 : KnownBin bds_397 := by
  intro b hb; simp only [bds_397, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_368
theorem sub_397 : ∀ b ∈ bds_397, m_397 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_397, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_397 : ∀ b ∈ bds_397, canon b.1 g_397 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_397, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_397 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_397 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_397 : dagCheckRootsF m_397 g_397 bds_397 (dagRefF 0 (dagTraceF m_397 s_397 6 f_397) l_397 0) s_397 6 = true := by decide +kernel
theorem nc_397 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_397 g_397 bds_397 0 (dagTraceF m_397 s_397 6 f_397) l_397) k = true := by omega
theorem lb_397 : LowerBin m_397 s_397 g_397 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_397 sub_397 gl_397 rc_397 nc_397
def m_386 : Nat := packedNum_0
def s_386 : List Nat := [packedNum_111, packedNum_112, packedNum_113, packedNum_114, 0xaaaaaaaa]
def g_386 : Nat := packedNum_115
def bds_386 : List (Nat × List Nat × Nat × Nat) := [(m_368, s_368, 6, g_368)]
theorem kn_386 : KnownBin bds_386 := by
  intro b hb; simp only [bds_386, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_368
theorem sub_386 : ∀ b ∈ bds_386, m_386 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_386, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_386 : ∀ b ∈ bds_386, canon b.1 g_386 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_386, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_386 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_386 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_386 : dagCheckRootsF m_386 g_386 bds_386 (dagRefF 0 (dagTraceF m_386 s_386 6 f_386) l_386 0) s_386 6 = true := by decide +kernel
theorem nc_386 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_386 g_386 bds_386 0 (dagTraceF m_386 s_386 6 f_386) l_386) k = true := by omega
theorem lb_386 : LowerBin m_386 s_386 g_386 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_386 sub_386 gl_386 rc_386 nc_386
def m_360 : Nat := packedNum_116
def s_360 : List Nat := [packedNum_117, packedNum_118, packedNum_119, 0xf0f0]
def g_360 : Nat := packedNum_120
def bds_360 : List (Nat × List Nat × Nat × Nat) := [(m_234, s_234, 4, g_234)]
theorem kn_360 : KnownBin bds_360 := by
  intro b hb; simp only [bds_360, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_234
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
def m_395 : Nat := packedNum_10
def s_395 : List Nat := [packedNum_121, packedNum_122, packedNum_123, packedNum_124, 0xffff]
def g_395 : Nat := packedNum_125
def bds_395 : List (Nat × List Nat × Nat × Nat) := [(m_383, s_383, 5, g_383), (m_364, s_364, 5, g_364), (m_360, s_360, 5, g_360), (m_356, s_356, 5, g_356)]
theorem kn_395 : KnownBin bds_395 := by
  intro b hb; simp only [bds_395, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_383
  · exact lb_364
  · exact lb_360
  · exact lb_356
theorem sub_395 : ∀ b ∈ bds_395, m_395 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_395, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_395 : ∀ b ∈ bds_395, canon b.1 g_395 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_395, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_395 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxRecDepth 10000 in
def l_395 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x1f 2 1 5 1 2
set_option maxHeartbeats 0 in
theorem rc_395 : dagCheckRootsF m_395 g_395 bds_395 (dagRefF 1 (dagTraceF m_395 s_395 6 f_395) l_395 0) s_395 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_395_0 : treeBlockF 0 1 (dagCheckNodeF m_395 g_395 bds_395 1 (dagTraceF m_395 s_395 6 f_395) l_395) = true := by decide +kernel
theorem nc_395 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_395 g_395 bds_395 1 (dagTraceF m_395 s_395 6 f_395) l_395) k = true := (fun _ h1 h2 => treeBlockF_at nb_395_0 h1 h2)
theorem lb_395 : LowerBin m_395 s_395 g_395 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_395 sub_395 gl_395 rc_395 nc_395
def m_394 : Nat := packedNum_4
def s_394 : List Nat := [packedNum_126, packedNum_127, packedNum_128, packedNum_129, 0xffff0000]
def g_394 : Nat := packedNum_130
def bds_394 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_394 : KnownBin bds_394 := by intro b hb; simp [bds_394] at hb
theorem sub_394 : ∀ b ∈ bds_394, m_394 &&& b.1 = b.1 := by intro b hb; simp [bds_394] at hb
theorem gl_394 : ∀ b ∈ bds_394, canon b.1 g_394 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_394] at hb
set_option maxRecDepth 10000 in
def f_394 : Nat → Nat × Nat := unpackForestF packedNum_131 6 11
set_option maxRecDepth 10000 in
def l_394 : Nat → Nat → Option Nat := unpackLinksF packedNum_132 packedNum_133 13 6 11 7 7
set_option maxHeartbeats 0 in
theorem rc_394 : dagCheckRootsF m_394 g_394 bds_394 (dagRefF 105 (dagTraceF m_394 s_394 6 f_394) l_394 0) s_394 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_394_0 : treeBlockF 0 32 (dagCheckNodeF m_394 g_394 bds_394 105 (dagTraceF m_394 s_394 6 f_394) l_394) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_394_1 : treeBlockF 32 64 (dagCheckNodeF m_394 g_394 bds_394 105 (dagTraceF m_394 s_394 6 f_394) l_394) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_394_2 : treeBlockF 64 96 (dagCheckNodeF m_394 g_394 bds_394 105 (dagTraceF m_394 s_394 6 f_394) l_394) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_394_3 : treeBlockF 96 105 (dagCheckNodeF m_394 g_394 bds_394 105 (dagTraceF m_394 s_394 6 f_394) l_394) = true := by decide +kernel
theorem nj_394_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_394 g_394 bds_394 105 (dagTraceF m_394 s_394 6 f_394) l_394) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_394_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_394_1 h1 h2)
theorem nj_394_2 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_394 g_394 bds_394 105 (dagTraceF m_394 s_394 6 f_394) l_394) k = true := block_join nj_394_1 (fun _ h1 h2 => treeBlockF_at nb_394_2 h1 h2)
theorem nj_394_3 : ∀ k, 0 ≤ k → k < 105 → (dagCheckNodeF m_394 g_394 bds_394 105 (dagTraceF m_394 s_394 6 f_394) l_394) k = true := block_join nj_394_2 (fun _ h1 h2 => treeBlockF_at nb_394_3 h1 h2)
theorem nc_394 : ∀ k, 0 ≤ k → k < 105 → (dagCheckNodeF m_394 g_394 bds_394 105 (dagTraceF m_394 s_394 6 f_394) l_394) k = true := nj_394_3
theorem lb_394 : LowerBin m_394 s_394 g_394 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_394 sub_394 gl_394 rc_394 nc_394
def m_391 : Nat := packedNum_8
def s_391 : List Nat := [packedNum_134, packedNum_135, packedNum_136, packedNum_123, 0xf0f0f0f]
def g_391 : Nat := packedNum_137
def bds_391 : List (Nat × List Nat × Nat × Nat) := [(m_375, s_375, 5, g_375)]
theorem kn_391 : KnownBin bds_391 := by
  intro b hb; simp only [bds_391, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_375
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
def m_390 : Nat := packedNum_2
def s_390 : List Nat := [packedNum_138, packedNum_139, packedNum_140, packedNum_116, 0xf0f0f0f0]
def g_390 : Nat := packedNum_141
def bds_390 : List (Nat × List Nat × Nat × Nat) := [(m_360, s_360, 5, g_360)]
theorem kn_390 : KnownBin bds_390 := by
  intro b hb; simp only [bds_390, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_360
theorem sub_390 : ∀ b ∈ bds_390, m_390 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_390, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_390 : ∀ b ∈ bds_390, canon b.1 g_390 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_390, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_390 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_390 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_390 : dagCheckRootsF m_390 g_390 bds_390 (dagRefF 0 (dagTraceF m_390 s_390 5 f_390) l_390 0) s_390 5 = true := by decide +kernel
theorem nc_390 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_390 g_390 bds_390 0 (dagTraceF m_390 s_390 5 f_390) l_390) k = true := by omega
theorem lb_390 : LowerBin m_390 s_390 g_390 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_390 sub_390 gl_390 rc_390 nc_390
def m_387 : Nat := packedNum_6
def s_387 : List Nat := [packedNum_142, packedNum_134, packedNum_143, packedNum_121, 0x55555555]
def g_387 : Nat := packedNum_144
def bds_387 : List (Nat × List Nat × Nat × Nat) := [(m_367, s_367, 5, g_367)]
theorem kn_387 : KnownBin bds_387 := by
  intro b hb; simp only [bds_387, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_367
theorem sub_387 : ∀ b ∈ bds_387, m_387 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_387, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_387 : ∀ b ∈ bds_387, canon b.1 g_387 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_387, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_387 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_387 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_387 : dagCheckRootsF m_387 g_387 bds_387 (dagRefF 0 (dagTraceF m_387 s_387 5 f_387) l_387 0) s_387 5 = true := by decide +kernel
theorem nc_387 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_387 g_387 bds_387 0 (dagTraceF m_387 s_387 5 f_387) l_387) k = true := by omega
theorem lb_387 : LowerBin m_387 s_387 g_387 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_387 sub_387 gl_387 rc_387 nc_387
def m_330 : Nat := packedNum_111
def s_330 : List Nat := [packedNum_145, packedNum_146, packedNum_147, 0x22222222]
def g_330 : Nat := packedNum_148
def bds_330 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_330 : KnownBin bds_330 := by intro b hb; simp [bds_330] at hb
theorem sub_330 : ∀ b ∈ bds_330, m_330 &&& b.1 = b.1 := by intro b hb; simp [bds_330] at hb
theorem gl_330 : ∀ b ∈ bds_330, canon b.1 g_330 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_330] at hb
set_option maxRecDepth 10000 in
def f_330 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_330 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_330 : dagCheckRootsF m_330 g_330 bds_330 (dagRefF 1 (dagTraceF m_330 s_330 3 f_330) l_330 0) s_330 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_330_0 : treeBlockF 0 1 (dagCheckNodeF m_330 g_330 bds_330 1 (dagTraceF m_330 s_330 3 f_330) l_330) = true := by decide +kernel
theorem nc_330 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_330 g_330 bds_330 1 (dagTraceF m_330 s_330 3 f_330) l_330) k = true := (fun _ h1 h2 => treeBlockF_at nb_330_0 h1 h2)
theorem lb_330 : LowerBin m_330 s_330 g_330 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_330 sub_330 gl_330 rc_330 nc_330
def m_389 : Nat := packedNum_7
def s_389 : List Nat := [packedNum_142, packedNum_135, packedNum_149, packedNum_122, 0x33333333]
def g_389 : Nat := packedNum_150
def bds_389 : List (Nat × List Nat × Nat × Nat) := [(m_330, s_330, 4, g_330)]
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
theorem rc_389 : dagCheckRootsF m_389 g_389 bds_389 (dagRefF 0 (dagTraceF m_389 s_389 4 f_389) l_389 0) s_389 4 = true := by decide +kernel
theorem nc_389 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_389 g_389 bds_389 0 (dagTraceF m_389 s_389 4 f_389) l_389) k = true := by omega
theorem lb_389 : LowerBin m_389 s_389 g_389 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_389 sub_389 gl_389 rc_389 nc_389
def m_352 : Nat := packedNum_114
def s_352 : List Nat := [packedNum_147, packedNum_151, packedNum_152, 0xaaaa]
def g_352 : Nat := packedNum_153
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
def m_398 : Nat := packedNum_154
def s_398 : List Nat := [packedNum_6, packedNum_7, packedNum_8, packedNum_9, packedNum_10, 0xffffffff]
def g_398 : Nat := packedNum_155
def bds_398 : List (Nat × List Nat × Nat × Nat) := [(m_396, s_396, 8, g_396), (m_388, s_388, 8, g_388), (m_392, s_392, 8, g_392), (m_397, s_397, 7, g_397), (m_386, s_386, 7, g_386), (m_395, s_395, 7, g_395), (m_394, s_394, 7, g_394), (m_391, s_391, 6, g_391), (m_390, s_390, 6, g_390), (m_387, s_387, 6, g_387), (m_380, s_380, 6, g_380), (m_368, s_368, 6, g_368), (m_389, s_389, 5, g_389), (m_383, s_383, 5, g_383), (m_329, s_329, 5, g_329), (m_378, s_378, 5, g_378), (m_375, s_375, 5, g_375), (m_370, s_370, 5, g_370), (m_367, s_367, 5, g_367), (m_364, s_364, 5, g_364), (m_360, s_360, 5, g_360), (m_356, s_356, 5, g_356), (m_343, s_343, 5, g_343), (m_335, s_335, 5, g_335), (m_348, s_348, 5, g_348), (m_340, s_340, 5, g_340), (m_352, s_352, 4, g_352), (m_330, s_330, 4, g_330)]
theorem kn_398 : KnownBin bds_398 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_396
  · exact lb_388
  · exact lb_392
  · exact lb_397
  · exact lb_386
  · exact lb_395
  · exact lb_394
  · exact lb_391
  · exact lb_390
  · exact lb_387
  · exact lb_380
  · exact lb_368
  · exact lb_389
  · exact lb_383
  · exact lb_329
  · exact lb_378
  · exact lb_375
  · exact lb_370
  · exact lb_367
  · exact lb_364
  · exact lb_360
  · exact lb_356
  · exact lb_343
  · exact lb_335
  · exact lb_348
  · exact lb_340
  · exact lb_352
  · exact lb_330
theorem sub_398 : ∀ b ∈ bds_398, m_398 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_398 : ∀ b ∈ bds_398, canon b.1 g_398 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_398 : Nat → Nat × Nat := unpackForestF packedNum_166 10 11
set_option maxRecDepth 10000 in
def l_398 : Nat → Nat → Option Nat := unpackLinksF packedNum_175 packedNum_193 17 6 11 10 7
set_option maxHeartbeats 0 in
theorem rc_398 : dagCheckRootsF m_398 g_398 bds_398 (dagRefF 904 (dagTraceF m_398 s_398 10 f_398) l_398 0) s_398 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_0 : treeBlockF 0 32 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_1 : treeBlockF 32 64 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_2 : treeBlockF 64 96 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_3 : treeBlockF 96 128 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_4 : treeBlockF 128 160 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_5 : treeBlockF 160 192 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_6 : treeBlockF 192 224 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_7 : treeBlockF 224 256 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_8 : treeBlockF 256 288 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_9 : treeBlockF 288 320 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_10 : treeBlockF 320 352 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_11 : treeBlockF 352 384 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_12 : treeBlockF 384 416 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_13 : treeBlockF 416 448 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_14 : treeBlockF 448 480 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_15 : treeBlockF 480 512 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_16 : treeBlockF 512 544 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_17 : treeBlockF 544 576 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_18 : treeBlockF 576 608 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_19 : treeBlockF 608 640 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_20 : treeBlockF 640 672 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_21 : treeBlockF 672 704 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_22 : treeBlockF 704 736 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_23 : treeBlockF 736 768 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_24 : treeBlockF 768 800 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_25 : treeBlockF 800 832 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_26 : treeBlockF 832 864 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_27 : treeBlockF 864 896 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_28 : treeBlockF 896 904 (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
theorem nj_398_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_398_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_398_1 h1 h2)
theorem nj_398_2 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_1 (fun _ h1 h2 => treeBlockF_at nb_398_2 h1 h2)
theorem nj_398_3 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_2 (fun _ h1 h2 => treeBlockF_at nb_398_3 h1 h2)
theorem nj_398_4 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_3 (fun _ h1 h2 => treeBlockF_at nb_398_4 h1 h2)
theorem nj_398_5 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_4 (fun _ h1 h2 => treeBlockF_at nb_398_5 h1 h2)
theorem nj_398_6 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_5 (fun _ h1 h2 => treeBlockF_at nb_398_6 h1 h2)
theorem nj_398_7 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_6 (fun _ h1 h2 => treeBlockF_at nb_398_7 h1 h2)
theorem nj_398_8 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_7 (fun _ h1 h2 => treeBlockF_at nb_398_8 h1 h2)
theorem nj_398_9 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_8 (fun _ h1 h2 => treeBlockF_at nb_398_9 h1 h2)
theorem nj_398_10 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_9 (fun _ h1 h2 => treeBlockF_at nb_398_10 h1 h2)
theorem nj_398_11 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_10 (fun _ h1 h2 => treeBlockF_at nb_398_11 h1 h2)
theorem nj_398_12 : ∀ k, 0 ≤ k → k < 416 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_11 (fun _ h1 h2 => treeBlockF_at nb_398_12 h1 h2)
theorem nj_398_13 : ∀ k, 0 ≤ k → k < 448 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_12 (fun _ h1 h2 => treeBlockF_at nb_398_13 h1 h2)
theorem nj_398_14 : ∀ k, 0 ≤ k → k < 480 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_13 (fun _ h1 h2 => treeBlockF_at nb_398_14 h1 h2)
theorem nj_398_15 : ∀ k, 0 ≤ k → k < 512 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_14 (fun _ h1 h2 => treeBlockF_at nb_398_15 h1 h2)
theorem nj_398_16 : ∀ k, 0 ≤ k → k < 544 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_15 (fun _ h1 h2 => treeBlockF_at nb_398_16 h1 h2)
theorem nj_398_17 : ∀ k, 0 ≤ k → k < 576 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_16 (fun _ h1 h2 => treeBlockF_at nb_398_17 h1 h2)
theorem nj_398_18 : ∀ k, 0 ≤ k → k < 608 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_17 (fun _ h1 h2 => treeBlockF_at nb_398_18 h1 h2)
theorem nj_398_19 : ∀ k, 0 ≤ k → k < 640 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_18 (fun _ h1 h2 => treeBlockF_at nb_398_19 h1 h2)
theorem nj_398_20 : ∀ k, 0 ≤ k → k < 672 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_19 (fun _ h1 h2 => treeBlockF_at nb_398_20 h1 h2)
theorem nj_398_21 : ∀ k, 0 ≤ k → k < 704 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_20 (fun _ h1 h2 => treeBlockF_at nb_398_21 h1 h2)
theorem nj_398_22 : ∀ k, 0 ≤ k → k < 736 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_21 (fun _ h1 h2 => treeBlockF_at nb_398_22 h1 h2)
theorem nj_398_23 : ∀ k, 0 ≤ k → k < 768 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_22 (fun _ h1 h2 => treeBlockF_at nb_398_23 h1 h2)
theorem nj_398_24 : ∀ k, 0 ≤ k → k < 800 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_23 (fun _ h1 h2 => treeBlockF_at nb_398_24 h1 h2)
theorem nj_398_25 : ∀ k, 0 ≤ k → k < 832 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_24 (fun _ h1 h2 => treeBlockF_at nb_398_25 h1 h2)
theorem nj_398_26 : ∀ k, 0 ≤ k → k < 864 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_25 (fun _ h1 h2 => treeBlockF_at nb_398_26 h1 h2)
theorem nj_398_27 : ∀ k, 0 ≤ k → k < 896 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_26 (fun _ h1 h2 => treeBlockF_at nb_398_27 h1 h2)
theorem nj_398_28 : ∀ k, 0 ≤ k → k < 904 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_27 (fun _ h1 h2 => treeBlockF_at nb_398_28 h1 h2)
theorem nc_398 : ∀ k, 0 ≤ k → k < 904 → (dagCheckNodeF m_398 g_398 bds_398 904 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := nj_398_28
theorem lb_398 : LowerBin m_398 s_398 g_398 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_398 sub_398 gl_398 rc_398 nc_398

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_398

def wg : List Gate := [⟨.and, [0, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [14, 16]⟩]
def witness : Circuit := ⟨wg, 17⟩
theorem witness_mono : Monotone2 witness := by simp [Monotone2, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = targetFn x := by decide +kernel

theorem solve (s : Nat) (h : HasCircuitSize 6 targetFn s) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s ∧ ∀ x : Fin 6 → Bool, D.eval (List.ofFn x) = targetFn x := by
  classical
  obtain ⟨C, hfan, hsize, hC⟩ := h
  by_cases hm : Monotone2 C
  · exact ⟨C, hm, hsize, hC⟩
  · have hC' : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
        Nat.testBit targetTable (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) :=
      fun x => (hC x).trans (targetFn_eq x)
    have hge := size_from_lowerBin_nonmono targetTable 11 root_lb C hfan hm hC'
    have hws : witness.size = 12 := rfl
    exact ⟨witness, witness_mono, by omega, witness_eval⟩

end PEqualNP.Outside.L_meta_88005

theorem PEqualNP.Outside.L_meta_88005 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 3938494464) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3938494464) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88005.solve
