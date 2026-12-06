import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88175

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
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xeca8e0a0, 0xeee8e8a8])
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
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1757])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0000])
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x170000])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff0000])
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11170000])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x170057])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11001700])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050000])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030000])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1070000])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1070707])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x40444])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcccccccc])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11151555])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11171757])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x90f1d81f, 0x1])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4363b01f, 0xa])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440044, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c, 0xc000c])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc, 0xcc])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44004c, 0x40044])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc209800f, 0xf0836105, 0x9c211841, 0x2f085610, 0xdc21984, 0x43f08761, 0x149c2918, 0x852f0a56, 0x614dc299, 0x9853f0a7, 0x7618dc31, 0x92063f0c, 0x7840d04, 0xa9e15342, 0x404864d0, 0x1292202c, 0xc504894a, 0xf141a282, 0x4c5a80a0, 0x9317202d, 0x147468b, 0x109200c4, 0x48148851, 0x924d240c, 0x64c40927, 0x99390262, 0x1458249c, 0x2516492c, 0xe265c40b, 0xba997502])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21038001, 0x23623413, 0x4013e13a, 0xa4462422, 0x5a05244, 0x5c15a15a, 0x646225e2, 0x7606e46, 0x7e476476, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x860])
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0xc1b0817, 0x1423101f, 0x1c2b1827, 0x2433202f, 0x2c3b2837, 0x3523303f, 0x3d2b3927, 0x4533412f, 0x4d3b4937, 0x5633513f, 0x5e3b5a37, 0x6524623f, 0x68346410, 0x71346c3c, 0x7934753c, 0x7c247820, 0x8524802c, 0x8c248928, 0x9434902c, 0x9d40983c, 0xa640a14c, 0xae34aa4c, 0xb014ad20, 0xb824b418, 0xc014bc28, 0xc934c418, 0xd040cd3c, 0xda40d44c, 0xe024de4c, 0xe924e428, 0xf040ed28, 0xf940f44c, 0xfd4c])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550000, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330000, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0000, 0xf0000])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x570000, 0x170000])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x57005f, 0x170057])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x109c001f, 0x11c042f0, 0x9c044f01, 0xc052f014, 0x54f0151, 0x6470190c, 0x4f0192c0, 0x6020b806, 0x2958085, 0x2d480a5a, 0xd680b560, 0x780b5e02, 0x80d24031, 0xe520349, 0xe5a03958, 0x56039780, 0xe03d680f, 0x4570104, 0x4944115e, 0x914125d0, 0xb8164905, 0x81956064, 0x1a5a0695, 0xb5606d48, 0x5e06d681, 0x6070901b, 0x75781c2, 0x79581e52, 0x9781e5a0, 0x681f5607, 0x8205c07d, 0x214e0817, 0x25d08944, 0x49099142, 0x50a09026, 0xa098282, 0xa490282a, 0x49829250, 0xf4292a0a, 0x2a3e0a8, 0x2a450a91, 0xa5e0a974, 0x560ad542, 0xc0b1482b, 0xb1742c5, 0xb5482c5e, 0x5742d5c0, 0x242d5e0b, 0x2e4e0b9, 0x2f5e0bd7, 0x1250c094, 0x560c8f83, 0xe0cd7432, 0xd114335, 0xf9403545, 0x91049240, 0x704c5c12, 0x84f5c135, 0x5d4a1751, 0x64419490, 0x5c1b4906, 0x24d7091, 0x2a0909e5, 0xb170aa44])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd70ad5c2, 0x28ba462b, 0xc4242e9, 0xcc243191, 0x35c3c170, 0x4a3e918f, 0x840050fa, 0x40511001, 0x19110524, 0x9290a464, 0x11114442, 0x91a44459, 0x203a480d, 0x13a484d9, 0x46489152, 0xc4893522, 0x4d971325, 0xed71395c, 0x17144504, 0x71465c51, 0x9565c52d, 0x603e580c, 0x13e584c9, 0x5c5c9116, 0xc6053177, 0x88091844, 0x2643c])
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_84, packedNum_85])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x900b0001, 0x290b2c1a, 0x629151c4, 0xc8a91d2c, 0xe0ab4271, 0x8b103034, 0x4e853a04, 0x34f013c0, 0x80508d3c, 0x48152014, 0xd4e05289, 0x85541538, 0x60558055, 0x57015a15, 0x157015c0, 0xe357815c, 0x64059015, 0x16605905, 0xd663598, 0xc817205b, 0x5d817225, 0x15e0d761, 0x2060057e, 0x84160858, 0x18606181, 0x1861618, 0x38188362, 0x64818e26, 0x2668d924, 0x446901a0, 0xb236b0da, 0x9b886e01, 0x81d41721, 0x691d6275, 0x7a01e237, 0x37a0de80, 0x407d01ee, 0xfa07d0df, 0x1fa47e81, 0x820a0809, 0x40e0a382, 0x86061618, 0x87061a1, 0xe087821e, 0x1e087821, 0x21e08782, 0x821e0878, 0x7821e087, 0x87821e08, 0x87821e0, 0xe087821e, 0x1e087821, 0x21e08782, 0x821e0878, 0x7821e087, 0x87821e08, 0x87821e0, 0xe087821e, 0x1e087821, 0x21e18782, 0x82201880, 0x88222088, 0x88822208, 0x8882220])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20888222, 0x22088822, 0x62208882, 0x6240888, 0x98226089, 0x89822608, 0x8982260])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_87, packedNum_88])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4138001f, 0x8e040bc0, 0x8204f030, 0xc4bc1493, 0x4f0728e0, 0xc2521841, 0xb4961491, 0x170624f0, 0xc1a0f834, 0x7a560e0a, 0xd48412d0, 0xa126ac22, 0x51af09b5, 0x6c1a098, 0x20a85e0d, 0x2e498589, 0xa56184a4, 0x78692d0c, 0x1c6ac369, 0x8130eb5a, 0xbc3c1383, 0xf95c1e0, 0x294480af, 0x59124aa4, 0x8892e8d2, 0xe08c2a0b, 0x208f0561, 0x24691461, 0xa24d2449, 0x4f894970, 0x6262ac4a, 0xa12d13a5, 0x6ac52d48, 0xf15b5a2a, 0x5a090b1a, 0x9262e04c, 0x78949b12, 0x304a45e5, 0x92d18a56, 0xac66978c, 0x1ab5a346, 0xe178d82e, 0x4e2624c6, 0x4e0af1c1, 0xa4aa7294, 0x2e992592, 0xc5e4b8e9, 0xc1563828, 0x914c1209, 0xd3c49276, 0xf4121624, 0x4c7c094, 0x6a002a3f, 0x82490601, 0x9264224a, 0xb5109521, 0x4547a604, 0xd222323e, 0xba909151, 0xa525e494, 0x8d592daa, 0x5d456b49, 0x43c12a4b, 0xd0a4380b])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2e090554, 0xc9e17538, 0x3925500b, 0x548d0969, 0xc2a2aaa2, 0x4caea915, 0x482a8579, 0x4a62424b, 0xac939552, 0x25e4a4ba, 0x795dae2b, 0x468bab0d, 0x412aac5e, 0x6a340b56, 0x8e83d100, 0x44b56892, 0x3d2826a6, 0x9151e9a9, 0x54aab68f, 0xa92e2565, 0xaaad5515, 0xf35e5d6b, 0x1357c22a, 0xd6028a28, 0x71229614, 0x4a2ac919, 0xcab25649, 0xbc969752, 0xc5e498ba, 0x9185282d, 0x62248c20, 0x2e31a44, 0xb8ca5719, 0x32144666, 0x5299ca3, 0x2461048d, 0x1a922349, 0xb248c817, 0x9a339246, 0x8c2091a0, 0x615c640b, 0x941b5ae3, 0x46f048dc, 0xc1223712, 0x2b8e2171, 0x339b5c72, 0xea929d12, 0x2472288, 0x11b8923b, 0x722b8ee9, 0x123c024, 0x48ea0d1d, 0x3c85c6e2, 0x4d71c8ae, 0x4a7b48cf, 0x1f40a3e2, 0xc278fc06, 0x123f9447, 0x90049184, 0x12468148, 0x520d254, 0xc80030fa, 0x10a24193, 0x248fc092])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x242a446e, 0x6491f01, 0x83686489, 0xda201d43, 0x8a275124, 0x12345a45, 0x9b0c92a3, 0x3f8248d4, 0x84920414, 0x3c852510, 0x2352e432, 0xb4891a91, 0x124725c8, 0x904491ec, 0x7a5c8c46, 0x571902e4, 0x916b920, 0x4c2e4905, 0xb928972, 0xe3915c92, 0x2014255a, 0x25c930b9, 0xfa5c194b, 0x99265300, 0x4284d13e, 0xa1281724, 0x4b15c952, 0xc4918412, 0x5c9b488d, 0x1c8ae320, 0xe4a938d7, 0xa647a448, 0x93c13274, 0xf8249f04, 0xf2801e4, 0x140])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_90, packedNum_91, packedNum_92])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050000, 0x5050000])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030000, 0x3030000])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3070000, 0x1070000])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x13570000, 0x11170000])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20dc001f, 0x11c083f0, 0x8c084f02, 0xc0933024, 0x943024e, 0xa330252c, 0x43028ec0, 0x30292c0a, 0x2d1c0b4, 0x2d3c0b4b, 0x16814520, 0x781b5605, 0x4235106d, 0x2b4508d7, 0x140ad24, 0x420c0583, 0xa0c51831, 0xc538314, 0xc5583152, 0x578315a0, 0x48324a0c, 0x833420c9, 0x38140cd6, 0x92d0e058, 0x520e4f83, 0xa0e55839, 0xe578395, 0x4f83a52, 0x55841521, 0x78415a10, 0x4425a105, 0x493e124b, 0x94e12518, 0x59131444, 0x6140504c, 0x144f8501, 0x45385146, 0x16454511, 0xf4592915, 0x85a52168, 0x5a5a1695, 0xb5216978, 0x5e171485, 0x6180905c, 0x184a4602, 0x89586252, 0x978625a1, 0x48635a18, 0x645e191, 0x68261a09, 0xa3d1a4a4, 0x4e1a9186, 0x61c4a46a, 0x1c938724, 0xe0d87834, 0x4d8783a1, 0xe479381e, 0x8793a1e4, 0x7a381e8d, 0xa3a1e8e4, 0x4e1ed347, 0xe1ed747b, 0x1f1547b5, 0x1487c56])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x178805c2, 0x44815020, 0x88152205, 0x82502057, 0x25220944, 0x49209788, 0x920d3883, 0x228e4893, 0x2d588b4e, 0x1788c5d2, 0x24914923, 0x9a38249, 0xb9382a54, 0x93a32940, 0x3236508d, 0x436928da, 0x3a570e95, 0x2510f230, 0x501094c4, 0x9493a44, 0x1692c525, 0x71505a4f, 0x2486a4f1, 0x246e051b, 0x474901c0, 0x8e4a2303, 0x5423a3c, 0xd242509, 0xa2724a96, 0x2c24aa64, 0x1024c04e, 0x124c40a3, 0x38c44a31, 0x4c68e319, 0xc84a3212, 0xe8e33a34, 0xd738150c, 0x738a50e0, 0x39150e2d, 0xa050e494, 0x150e8173, 0x49e8573a, 0xcee943ab, 0xf0543ba5, 0x2d3bc15c, 0xf])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_101, packedNum_102])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x200c4001, 0xc20a0824, 0x34e0c082, 0x66a142c, 0x3092d1eb, 0x7acc4d2b, 0x4264f4a3, 0xe59393b5, 0xe0670580, 0xa0067859, 0x5a206805, 0x11a40688, 0xb09ac069, 0x6c81b016, 0x16c89b20, 0x806e01b6, 0xba26e05b, 0x9c216f89, 0x85c81710, 0x309cc072, 0x7481d017, 0x7489d20, 0x607581d6, 0xda27589d, 0x1e217789, 0x1e42790, 0xa01e807a, 0x7b05e827, 0x17b81ee0, 0x7c01ee, 0xf017c01f, 0x1f627c89, 0x89fa07e8, 0xf81fe07e, 0x8085fe27, 0x8102040, 0x81810a04, 0xe0828a0, 0x60e28382, 0x6140848, 0x60216185, 0x86021808, 0x48702182, 0x84890a1c, 0x3008c022, 0x23848c12, 0x12400900, 0x20248090, 0x92024809, 0x2930a482, 0x44950250, 0x600970a5, 0xa6a49816, 0x967609c8, 0x2068049d, 0xa3028a1a, 0x2a30a8c0, 0x61a50690, 0x980a6029, 0x2980a602, 0x2980a60, 0x602980a6, 0xa602980a, 0xa602980])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80a60298, 0x980a6029, 0x2980a602, 0x2980a60, 0x602980a6, 0xa602980a, 0xa602980, 0x80a60298, 0x980a6029, 0x2980a602, 0x2980a60, 0x602980a6, 0xa602980a, 0xa602980, 0x80a60298, 0x980a6029, 0x2980a602, 0x2980a60, 0x602980a6, 0xa602980a, 0xa602980, 0x298])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_104, packedNum_105])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x41b8001f, 0x8e040fc0, 0x8204f030, 0xc4cc1491, 0x43072760, 0xc24a5841, 0xb476148c, 0x25862430, 0xe1cd0c35, 0x834b0f68, 0x14845a78, 0x6138b425, 0x55af0a35, 0x6ba2cd44, 0x48c34517, 0x3405065a, 0x1421b02c, 0x2874a30e, 0x1f29c3c5, 0x4ab10152, 0xbc445688, 0x1224a232, 0xcd089529, 0x14276b44, 0x4a40b140, 0xc264544b, 0xa91593e1, 0x45a558b0, 0x795e2e2b, 0x948a9251, 0x22a25a60, 0xc49f0f13, 0x2ac64548, 0xf1a15a33, 0x488c8d4a, 0x25a2a484, 0xc8dc969b, 0x3827c404, 0x4a316142, 0x9c64528e, 0x12a323a2, 0xe968c121, 0x593b8a26, 0x8f40a1e4, 0x725a7c05, 0x9f111323, 0xc5c508fc, 0xa14a4028, 0x92904a71, 0x1374a46c, 0xe2ca145, 0x25238485, 0xe9313144, 0x8c949151, 0x25a474ac, 0x29252f24, 0x4a6a48ad, 0x22f25c52, 0x4c9a0913, 0x8f1214e0, 0xa8f53c94, 0x56504a48, 0x9492d28a, 0x5684a697])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x292a35a4, 0x8ad17956, 0xc0265704, 0x4a48090a, 0x25a47ab2, 0x6d232324, 0x49ca0929, 0xd253425c, 0x4448569a, 0x9315d252, 0x9691e93, 0x5e48c909, 0xd272924a, 0xa4a8d297, 0x300345a6, 0x40e9841b, 0x362c262c, 0x5909c319, 0x6274ca4e, 0xac9d9516, 0xc8c8c508, 0x42386746, 0x8e9a51cb, 0x94b482d4, 0xada6aaa4, 0x6bad8d39, 0xab735e6d, 0xe1159be2, 0xc5d6b8b4, 0x71c42936, 0x730bce41, 0x4a8ba150, 0xb2ec549d, 0x3b95e342, 0x2945e128, 0x597a4a4f, 0x5ed2f292, 0x684ded0, 0xa73e3497, 0xcdcd75f5, 0x645d7d6b, 0x4c5f22f3, 0x17e2725c, 0xcac9e15, 0x472908c5, 0x735b4d7f, 0xf8d5601a, 0xc52816ac, 0x75f22ab5, 0x838bd051, 0xa499141, 0x72988c61, 0xa8241564, 0x2d161524, 0x517d68d0, 0x5f5ab36b, 0x36b504d6, 0x2f36c5d8, 0x10c8e202, 0x4138872a, 0x4ea25284, 0x28b28514, 0x35254623, 0x2b91c552])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2482308f, 0x2453244a, 0x1493281, 0x522c0a45, 0x8c029265, 0x40a48144, 0x85284ea3, 0x4a02c952, 0xc4b2500a, 0x50972792, 0x2540a4c1, 0x82593049, 0xa44c93c9, 0x93492258, 0xb1249b02, 0x50270124, 0xa9d48130, 0x70a14d93, 0x271380b2, 0x44f03496, 0x408f27c9, 0x250a12a1, 0xd28c1a51, 0x9e465448, 0x89e5224a, 0x794a4a27, 0x50248a24, 0x8d2901a, 0x4aa34654, 0x2989e532, 0x24814c09, 0x1c53938a, 0x15009281, 0x5124a905, 0x4e2ac945, 0x4ad47158, 0xb8925402, 0x4795e4a2, 0xc5483496, 0x608d2b01, 0x24b1471, 0xa2b89255, 0xa0479604, 0x41c55834, 0x715e4d2b, 0x59150b12, 0x8942cdae, 0x50b56b96, 0x2dd285b1, 0x90b97014, 0xae5d150b, 0x364d06ec, 0xb050bc69, 0x942e02e5, 0xcbe4b97a, 0xe42e5e45, 0x2b97e542, 0x14c45cc0, 0x82d3ad1a, 0x5cb70a1, 0x72f4a85d, 0xc16b97e5, 0x8a85d85c, 0xb980572f])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5e150a28, 0xc4e30528, 0x50a04712, 0x289284c1, 0x568966d5, 0xb])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_107, packedNum_108, packedNum_109, packedNum_110])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440c4c, 0x40444])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3300, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f00, 0x1700])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5000500])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3000300])
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1000700])
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000500, 0x5000500])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000300, 0x3000300])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000f00, 0x1000700])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a00, 0xa000a00])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2000200, 0x2000200])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa00, 0xa00])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2000a00, 0x200])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa00, 0xaa00aa00])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22002200, 0x22002200])
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00, 0xaa00])
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x13001f00, 0x11001700])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020202, 0x2020202])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020a0a, 0x20202])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3070f0f, 0x1070707])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1f5f, 0x1757])
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11551555, 0x11151555])
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040404, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4444, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440444, 0x40444])
set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c, 0xc0c])
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc4c, 0x444])
set_option maxRecDepth 10000 in
def packedNum_160 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40c0c, 0x40404])
set_option maxRecDepth 10000 in
def packedNum_161 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_162 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x13571f5f, 0x11171757])
set_option maxRecDepth 10000 in
def packedNum_163 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5c0003f, 0x82f002, 0x3f0020dc, 0x211c008, 0x5c0084f0, 0x85f0021, 0x70024bc0, 0x24fc0093, 0xc0094700, 0x95700253, 0x257c00, 0x8ec00a33, 0xa43002, 0x5300292c, 0x296c00a, 0x1c00b430, 0xb4b002d, 0x3002d3c0, 0x2d5c00b5, 0xc00b5b00, 0xc53002d7, 0x315c00, 0x17c00c5b, 0x104e003, 0x66004158, 0x4538010, 0x8011560, 0x124e0049, 0xa0049580, 0x49880125, 0x80126600, 0x26e0049a, 0x514c01, 0x16c01457, 0x145f005, 0x6700518c, 0x51ac014, 0x8c0146f0, 0x15670055, 0xf0055ac0, 0x61380156, 0x40186600, 0xa4e00649, 0x695801, 0x9b801a66, 0x1c5b006, 0x670071ac, 0x819801d, 0x5c0214d0, 0x215f0085, 0xa00859c0, 0x91880245, 0xc0246a00, 0x56b00959, 0xa15802, 0x4bc0286e, 0x293500a, 0x4f00a4fc, 0xa55c029, 0x9c0295f0, 0x296f00a5, 0x300a8cc0, 0xa94c02a4, 0xc02a5b00])
set_option maxRecDepth 10000 in
def packedNum_164 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa6b00a98, 0xad4c02, 0xd6802b56, 0x2b5b00a, 0x6300ad88, 0xad9802b, 0xac02b6a0, 0x2b6e00ad, 0xb00b14c0, 0xb18c02c5, 0xc02c6b00, 0xd6700b58, 0xb5ac02, 0x19802d6f, 0x312f00c, 0x3f00c4dc, 0xc51c031, 0x74031570, 0x316700c5, 0x300c5bc0, 0xc8ec0323, 0xc0325b00, 0x26b00c98, 0xcd1c03, 0xd440334b, 0x335700c, 0x6300cd6c, 0xcd9c033, 0xbc0336b0, 0x346700cd, 0x200d1bc0, 0xd5980356, 0x80356700, 0x56e00d5a, 0xd5bc03, 0x4fc03937, 0x394500e, 0x4900e5bc, 0xed8c03b, 0x9803b6f0, 0x3c6e00f1, 0xf0101780, 0x4dc0412, 0xc0413f01, 0x15f01051, 0x105b404, 0x8cc0416f, 0x423b010, 0x5301092c, 0x1098c042, 0x2c043470, 0x4353010d, 0x1010d7c0, 0xd8c0436, 0x40436f01, 0x93f0111b, 0x1251c04, 0x5540494f, 0x4b43012, 0x59012d2c, 0x1315404b, 0x38050250, 0x524e0145, 0x60149580])
set_option maxRecDepth 10000 in
def packedNum_165 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x49b80526, 0xc0545b01, 0x5670151a, 0x1613405, 0x18805c5a, 0x5c6a017, 0x6b01759c, 0x180d405d, 0xb8061560, 0x63560185, 0x2018d680, 0x8d980636, 0x80636a01, 0x453018db, 0x1916c06, 0x1ac06463, 0x6563019, 0x6b01959c, 0x195bc065, 0x980685d0, 0x6b4701a5, 0x101ad2c0, 0xad4c06b5, 0xc06b5f01, 0xb6701ad8, 0x1adac06, 0x19c06b6f, 0x6c6f01b, 0x6301b588, 0x1b59806d, 0xac06d6a0, 0x6d6e01b5, 0x901c1140, 0xcd8c0734, 0x80736f01, 0x46e01d19, 0x1e1b407, 0xd1c0795e, 0x7b4b01e, 0x5f01ed4c, 0x1ed8407b, 0xbc07b630, 0x7c6d01ed, 0x30201540, 0xd2c0834, 0x40835902, 0x45702115, 0x2116c08, 0x1ac08467, 0x8825021, 0x56022494, 0x2299808a, 0x6c08a6e0, 0x8c6b0231, 0x502359c0, 0x44940902, 0x80925602, 0x26e02499, 0x2559c09, 0x9409824, 0x9924026, 0x4e026494, 0x2699809a, 0xac09a6e0])
set_option maxRecDepth 10000 in
def packedNum_166 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa8250291, 0xe02a4940, 0xa9580aa4, 0xc0ac5b02, 0x2502b59, 0x2c4940b, 0x9580b24e, 0xb45b02c, 0x3502e0d4, 0x2ed380b9, 0xb80bb660, 0xbc6302ed, 0xd02f5b80, 0x5740c05, 0xc0c36a03, 0x56203119, 0x315a80c, 0xdc0c835, 0xc83f032, 0x370324d4, 0x324fc0c9, 0xec0ca330, 0xcb620328, 0x6032d8c0, 0x2d9c0cb6, 0xc0cb6a03, 0xb6e032da, 0x32dbc0c, 0x1980cc63, 0xcc6a033, 0x620331ac, 0x3359c0cd, 0xbc0cd6e0, 0xd0440335, 0x40341140, 0x45140d14, 0x80d24803, 0x46e03519, 0x360d00d, 0xd80d835, 0xd837036, 0x350360e8, 0x364dc0d9, 0x380db4d0, 0xdb56036d, 0xf036d5c0, 0x71980db5, 0xc0dd6703, 0x6c0375a, 0x381b40e, 0x5b40e16c, 0xe260038, 0x6c039180, 0x391b40e4, 0xd40e8350, 0xeb4e03a4, 0xe03ad580, 0xc1540ec6, 0x40f15503, 0x46703d15, 0x3d1ac0f, 0x1140f844, 0xf94403e, 0x4803e514])
set_option maxRecDepth 10000 in
def packedNum_167 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3ed100fa, 0x240fb480, 0xfc6e03ed, 0xd03f5980, 0x5b41006, 0x1016f04, 0x26204098, 0x4098c10, 0xd841026e, 0x10363040, 0x5e040dbc, 0x42114104, 0x24109450, 0xc66042d, 0x50435b81, 0x45541105, 0x81135904, 0x85604613, 0x4655811, 0xd581195a, 0x11b5a046, 0x6a046d98, 0x4714c11b, 0x8c11c5b0, 0x1c6b0471, 0x704758c1, 0x75ac11d6, 0x811d6f04, 0x460480f, 0x484c812, 0xd1c1213e, 0x1234b048, 0x63048d44, 0x48d9c123, 0xbc1236b0, 0x2467048d, 0x60491bc1, 0x95a81256, 0x81283e04, 0x86e04a11, 0x4a51812, 0xd1c1294a, 0x12b4b04a, 0x5f04ad4c, 0x4ad8412b, 0xbc12b630, 0x2c6d04ad, 0x604c5681, 0xd16c1335, 0xc1346304, 0x56704d1a, 0x4d5bc13, 0xd1c13932, 0x13b4b04e, 0x6304ed44, 0x4ed9c13b, 0xbc13b6b0, 0x3c6704ed, 0x604f1bc1, 0x114c1415, 0xc1445b05, 0x46b05118, 0x5158c14, 0x5ac14567])
set_option maxRecDepth 10000 in
def packedNum_168 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1456f051, 0x5b052d58, 0x5318c14c, 0x9c14c6b0, 0x4d6f0535, 0xb054d1c1, 0x4d441534, 0xc1536305, 0x36b054d9, 0x54dbc15, 0x1bc15467, 0x1594e055, 0x5b05715c, 0x5718c15c, 0xac15c670, 0x5c6f0571, 0xf05759c1, 0x855815d6, 0x816b6105, 0xc5505c53, 0x6011017, 0x1f81845e, 0x1867e061, 0x7a0621b0, 0x639c818c, 0x381904e0, 0x92420645, 0x20649381, 0x51f81947, 0x81957606, 0x6720655e, 0x659f819, 0x5f819854, 0x1a044067, 0x46068118, 0x689281a2, 0xf01a4660, 0xad7006a1, 0xd06b5f01, 0xd1781ad7, 0x1b46606, 0xd6506e19, 0x701501b, 0x1601c454, 0x1c459071, 0x710715f8, 0x741501cc, 0x901d4590, 0xdc690761, 0x60780541, 0x8d981e15, 0xc1e36a07, 0x81507959, 0x7a5181e, 0xd841eb4b, 0x1eb6307a, 0x5a07cd08, 0x7d16c1f3, 0x9c1f46b0, 0xfd6707d5, 0xb080d441, 0x51542036, 0x821a4e08, 0x4660875e])
set_option maxRecDepth 10000 in
def packedNum_169 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8b1c422, 0x11c2303d, 0x2326208c, 0x6008cd28, 0x8cd88233, 0xb023d670, 0x43600901, 0x911682, 0x11c82446, 0x824c5809, 0x45a0931c, 0x951c025, 0x4fc2557d, 0x25b6b096, 0x5609759c, 0x9d1c0263, 0x9427c580, 0x803f0a00, 0xd0a011c2, 0x19c2805, 0xc2806f0a, 0x3630a0d2, 0xa0dac28, 0x1bc28467, 0x288470a1, 0x550a213c, 0xa3154288, 0x98292660, 0x94760a51, 0x70a71682, 0x75bc29d6, 0x82a3660a, 0xc7a0ab1a, 0xacd582a, 0xd802b35a, 0x2b3720ac, 0x600acdf8, 0xad1842b4, 0x602b8540, 0xbb720aed, 0x90aedf82, 0x1f02bc5, 0x82c3560b, 0x3700b0d6, 0xb11c42c, 0xd582c57d, 0x2cb5a0b2, 0x680b2da0, 0xb35942cc, 0x902d0240, 0xd2660b44, 0x40b69982, 0x84902e02, 0x2e24c0b, 0x25c0bc93, 0xbc9982f, 0x902f466, 0x2fa4c0be, 0x660be998, 0xc00d02fc, 0x703034c0, 0xc670c0d, 0x60c31bc3, 0x4d9c3103])
set_option maxRecDepth 10000 in
def packedNum_170 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc3136f0c, 0x46b0c518, 0xc559c31, 0xd03156f, 0x323560c6, 0x660ca0d0, 0xced3832b, 0x983435c0, 0x4c550d0d, 0x60d75e83, 0xc1503636, 0x371540d, 0x3580dc96, 0xdd16037, 0x9c03787c, 0x37b700de, 0x540df1c4, 0xe0d60380, 0x9c384590, 0x902f0e40, 0xd0e41343, 0x49843906, 0x8398240e, 0xa7e0e693, 0xe718439, 0x13039e7a, 0x3a45a0e8, 0x720e91a0, 0xe99d83a4, 0x583a67a0, 0xab7e0ead, 0x60eb1843, 0xb9e83ae7, 0x43b06c0e, 0x3610ecd1, 0xed1f83b, 0x9c83b57e, 0x3bb610ed, 0x490ef9c8, 0xf0d8c3c3, 0xac3c3670, 0xc36f0f0d, 0x10f2d443, 0x35f03cb7, 0x43d0640f, 0x3690f4d4, 0xf51943d, 0x903d564, 0x3da640f6, 0x610f69f8, 0xf79e83dc, 0x503e0240, 0xe2640f89, 0xa0f89f83, 0xa9383e67, 0x3ea7e0f, 0x24e0fc09, 0xfc9503f, 0x1843f264, 0x3f8240fd, 0x640fe938, 0xff1843fa, 0xc84006c0, 0x8341019])
set_option maxRecDepth 10000 in
def packedNum_171 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe102dc84, 0x35f840b7, 0xc4146210, 0x46b10518, 0x1051b841, 0x9c841c6c, 0x4237e107, 0x3610a0d0, 0xad58428, 0x9442b641, 0x2b6d10ad, 0xc10c1f04, 0xc9c04317, 0x4347c10, 0xb4e10d5f, 0x11019043, 0x59044465, 0x4487c111, 0x711129c0, 0x185b044b, 0x84463601, 0x697c118d, 0x11a9c04, 0xadc446b7, 0x46b7c11, 0x34911b1f, 0x120da447, 0x1c848c58, 0x48d76123, 0x7e1240d0, 0x25164493, 0x44495761, 0x9b63126d, 0x9126dbc4, 0x8da44a34, 0xc4a46412, 0xb6312a4f, 0x12b18c4a, 0xd84b034, 0x4b35412c, 0x6412cd54, 0x30d844bc, 0x584da4e1, 0xdc711369, 0xa1375f44, 0x91c04e45, 0x44e47213, 0x8341395f, 0x13ad584e, 0x1c44eb7e, 0x4ed7d13b, 0x7113cd44, 0x3d5c04f3, 0x2c503471, 0x359140d, 0xf140d8c5, 0x11545036, 0x450b7114, 0x24142df, 0x14495851, 0x1c45127c, 0x5157d145, 0x7c146958, 0x475f451a])
set_option maxRecDepth 10000 in
def packedNum_172 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x38524711, 0x347114c9, 0x414f5c05, 0xd85403, 0x45437015, 0x37c150dc, 0x1511c454, 0x5f05457c, 0x55836155, 0x3f1564dc, 0x568cc559, 0x5855a3b1, 0x5b57156d, 0x6156d6c5, 0xed585603, 0x57d6515, 0x35116017, 0x160da458, 0xd2458465, 0x58b69162, 0x61164d2c, 0x651b4593, 0xa05a3691, 0xa5651691, 0xb16cd845, 0xf1ac5bc5, 0x85bd6716, 0x56717055, 0x17359c5c, 0xd445d05d, 0x5d36b174, 0x55178150, 0x791545e0, 0xd85ea4e1, 0xec7a17b1, 0x617b5e85, 0xe9f85f46, 0xc5fc7117, 0x56b18159, 0x1820d460, 0xdac6083f, 0x60d67182, 0x351840d0, 0x84d58610, 0xc86207d1, 0x227e1889, 0x21891c06, 0xa1546247, 0xc62c5818, 0x56718d58, 0x18d5ac63, 0xd2c6356f, 0x63b6318e, 0x6718edac, 0x8f1bc63c, 0x74644551, 0x4c671921, 0x41931bc6, 0x4d386503, 0xc6546319, 0x5671951a, 0x1955bc65, 0xd5865834, 0x66b4e196])
set_option maxRecDepth 10000 in
def packedNum_173 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5519c154, 0x9e0d4674, 0xd467b761, 0x83761a00, 0xa1a0de86, 0x20d06857, 0x8688351a, 0x8541a2d9, 0x1a615469, 0x1f469c58, 0x6a17e1a8, 0x7e1a89c8, 0xa8dc86a2, 0xc46a37e1, 0xa8551a91, 0x61ab1646, 0xc1946ad7, 0xc6bb471a, 0xb631aed2, 0x1aed9c6b, 0xdbc6bb6b, 0x6bc671ae, 0x611af1bc, 0xb21b46c2, 0x486cb501, 0xcc761b2d, 0x51b39c86, 0x4dc86d03, 0x6d37e1b, 0x4611b518, 0x1b51886d, 0x5f86d46e, 0x6d8351b5, 0x3f1b60dc, 0xb6d8c6d8, 0xac6db671, 0xdb6f1b6d, 0x31b71886, 0x71ac6dc6, 0xc6dc6e1b, 0xd6f1b759, 0x1b8dc86d, 0x1c86e37e, 0x6e47e1b9, 0x7a1b99c8, 0xba1106e6, 0xf86eb721, 0xee7a1bb1, 0x51bc0d06, 0xc0d86f03, 0x86f03a1b, 0x3541bc4d, 0x1bcd546f, 0xd746f356, 0x6f3651bc, 0x6d1bcdb0, 0xbcdb86f3, 0xf46f87c1, 0xfc7c1be1, 0x11bf5c06, 0xd46fd7, 0x87034e1c, 0x8651c0db, 0x1c319470])
set_option maxRecDepth 10000 in
def packedNum_174 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5a470d68, 0x7107d1c3, 0x601c4dc4, 0xc5584715, 0x1071d711, 0x20451c81, 0x61ca1107, 0xad247284, 0x7306c1c, 0x3611ccd8, 0x1ced2473, 0x15474349, 0x753631d3, 0x351d4dbc, 0xd60fc758, 0x8c75b631, 0x60341d71, 0x61d80d47, 0x80e87603, 0x4763541d, 0x3641d8d5, 0x1d8d9476, 0x19076865, 0x773611db, 0x4b1e0d1c, 0xe4174783, 0xd4795701, 0x9b701e60, 0xc1e6dc47, 0x71c479b7, 0x79d7c1e, 0xd7c1e80d, 0x1ec0d47a, 0xfc7b037, 0x7b3561ec, 0x5b1ecd5c, 0xf4d0c7b3, 0xd47d34b1, 0xdb641f60, 0x51f6dd07, 0x8d907e03, 0x47e3681f, 0x4681f8da, 0x1f95947e, 0x1b47f067, 0x7f3611fc, 0x7c1fcdac, 0x519080d, 0xac81c5b2, 0x1d672071, 0xb2089688, 0x91ac8245, 0xc8256720, 0x85d20a15, 0x20a17c82, 0xdac82b49, 0x82c6620a, 0x6b20b59c, 0xe15482d, 0x9483c552, 0x447620f1, 0xa2111e88, 0x49f08457, 0x48527e21])
set_option maxRecDepth 10000 in
def packedNum_175 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd672151c, 0x21959c85, 0x17486857, 0x86d6721a, 0x5521e150, 0x1f154878, 0xf88827c2, 0x893f2209, 0x22264cc8, 0x316c8a24, 0x88d24223, 0x45b23496, 0x23559c8d, 0x1688db5a, 0x8e057237, 0x5f238174, 0x38d448e0, 0x6c8e3532, 0xea44238d, 0xb23a9388, 0x9088fc5, 0xc9025a24, 0xb5a24116, 0x244d2490, 0x93891a44, 0x92463246, 0x3524b18c, 0x4c0fc930, 0x449313f2, 0x3b6124ed, 0x52521109, 0x31909484, 0xc95c6725, 0x7d25919, 0x25c5f497, 0x58097370, 0x9757025d, 0x4525e110, 0x62d8c978, 0x8c98b6b2, 0x8c6b2631, 0xf26359c9, 0x44f498d6, 0x89914d26, 0x37a264dc, 0x2655e899, 0x4d49967e, 0x99945266, 0x72266534, 0x671d899c, 0xf899c7a2, 0x9d762671, 0x22675e89, 0x79f899e7, 0xc9a46326, 0x5672691a, 0x2695bc9a, 0xdc89a84d, 0x9ab7a26a, 0x7e26b5e8, 0x6c0d09ae, 0xd89b0352, 0xb03a26c0, 0x226cd749])
set_option maxRecDepth 10000 in
def packedNum_176 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd1d89b47, 0x89b47a26, 0x57626d1f, 0x26d5e89b, 0x9f89b672, 0x9b82526d, 0x7626e494, 0x6f1e89bc, 0x949bd7a2, 0xc1252700, 0xa2711e89, 0x20d09c57, 0x9c83527, 0x352740d, 0x2744d49d, 0xd989d364, 0x9d474274, 0x7d276d44, 0x785f49e0, 0xd49e56c2, 0xf13527c0, 0xc27c8e09, 0xcd789f35, 0x49f47c27, 0xc6527e15, 0x2801949f, 0x1e0a0165, 0xa0834281, 0x352820d4, 0x84db4a09, 0xf4a2b552, 0x317d28c1, 0x728c9c0a, 0x9ca483, 0xca802f2a, 0x2432a08f, 0x2a091ca8, 0x93ca824b, 0xa84572a0, 0x532a116c, 0xa2d68a8b, 0x94a8b5b2, 0x90372a40, 0x62a40fca, 0x4978a925, 0xca93532a, 0x35b2a4d5, 0x2a4d7ca9, 0x534a9935, 0xa9b662a6, 0x6a2a6db8, 0xa8d58a9c, 0x9caab5a2, 0xb04d2ab5, 0xa2acd98a, 0x215cab46, 0xcac85d2b, 0x9572b217, 0x2b257cac, 0x1b4acb53, 0xad16d2b4, 0x552b6154, 0xb8db0ad9, 0xf0ae97d2])
set_option maxRecDepth 10000 in
def packedNum_177 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf1552bad, 0xf2bcd50a, 0xed7caf85, 0xcb284f2b, 0x35a2ca53, 0x2d20d4b4, 0x19cb6c67, 0xb706d2dc, 0x7d2dc59c, 0xe0514b79, 0xecb88372, 0x9a332e28, 0xf2e8d04b, 0xe4fcbb83, 0x4bd46c2e, 0xa7c2f8da, 0x2fada4be, 0xdf4beb71, 0xbf9272fa, 0x3f2fe8dc, 0xfed84bfa, 0x38c01252, 0x4713009, 0xd302984c, 0x40d4c0a6, 0xcc103730, 0x1373040f, 0x3044fcc1, 0x8ecc1233, 0xc1935304, 0x41308594, 0x100d4c3b, 0xfcc403f3, 0x5b513104, 0xa318d44c, 0xcd68c705, 0x8c736a31, 0xa4a31e91, 0x31ed40c7, 0xd38c7b51, 0xcd45832a, 0x6633cd44, 0x3d5a8cf5, 0xd4cf8223, 0xfa5133e8, 0x233edb8c, 0x91b8d246, 0xd347c34, 0xb61356d8, 0x358d24d5, 0x918d684a, 0xd6a6e35a, 0x6d35ad84, 0x5c904d6c, 0x80d72613, 0x7a6135d1, 0x1360984d, 0x55c0d8b6, 0xd9b7036, 0xd7c3675f, 0x36c0f8da, 0xd58db136, 0xde83436c, 0x6c380190])
set_option maxRecDepth 10000 in
def packedNum_178 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x84d40e10, 0xf8e1c603, 0x24623880, 0x43891b8e, 0xad50e283, 0xe307c38, 0x57038d1f, 0x390190e3, 0xd04e4568, 0xe5b49396, 0x44398110, 0xa0150e70, 0x60e81543, 0x897c3a11, 0x43a31c0e, 0x4550e905, 0xea3493a, 0x3503b0df, 0x3b7180ed, 0x1b8ee462, 0xeeb6c3b9, 0x703bd1f0, 0xc15a0ef5, 0x10f206c3, 0x387c3cc1, 0x43cf5f0f, 0xe130f486, 0x8fd0343e, 0x138406d6, 0x41417902, 0x9490515e, 0x525e414, 0x42424139, 0x30d45092, 0x850d3664, 0x26143ed, 0x64444d91, 0x91a91225, 0x114c7044, 0x25045ad7, 0x464dc119, 0x92d19570, 0x1c34a46a, 0x3e470d89, 0x731691c8, 0xb11cc624, 0xf354478d, 0xc47edc11, 0xd591fd7, 0x12103448, 0xb68494d8, 0x4a6d4126, 0x18130350, 0x31b544c3, 0x604c6db1, 0xc8d4131c, 0xd9325684, 0x48344ca0, 0x44d2d513, 0x519134b6, 0x136d704d, 0xb564dcdf, 0x4e4da137, 0xd9139568])
set_option maxRecDepth 10000 in
def packedNum_179 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x39c684e6, 0x564e8d59, 0xff1593f3, 0xb1403544, 0x13565029, 0xc506d594, 0x21f142a6, 0x944a7051, 0x25a51699, 0x550dc14a, 0x95555261, 0x5625d558, 0x7056b9e1, 0x6d1c15b3, 0xc15bc585, 0x2c665771, 0xc58b1a96, 0x4df163d7, 0x56547059, 0x364598d6, 0x5a2d8567, 0x5a969351, 0x6b2545a5, 0x515b6951, 0xc491170b, 0x8171b515, 0x2b515c91, 0x65cc9117, 0xc1117684, 0x177c5c5d, 0xc5d5ea9b, 0x60e4dd7b, 0xd98393f, 0x8935461e, 0x666271c1, 0x2b1918a4, 0xa18db686, 0xf0346371, 0x463e0d18, 0x49519003, 0x99185664, 0xb7064c0d, 0x6575f195, 0xdc196356, 0x9a37c668, 0x546691c1, 0x6adb19ab, 0x259b0466, 0xcb5666cd, 0xd67ed859, 0x15c19fc6, 0x1a057c68, 0x57c6891f, 0x6911c1a2, 0x9c1a5b61, 0xa657c698, 0x5569a0d9, 0x9cd91a6b, 0xb5a98256, 0x983d6a60, 0xa6a6959a, 0x6d69a9a5, 0x1af3556a, 0xb566c51a])
set_option maxRecDepth 10000 in
def packedNum_180 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6ced71b2, 0xd65b8470, 0xba34f6e2, 0x436eb175, 0x892dc22, 0xc1c2b5a7, 0x4b707111, 0x471d161c, 0x6951c982, 0xdc9a6c72, 0xb5b736d4, 0x73715dcd, 0x189cdc5f, 0xce834739, 0x5d73ad91, 0x58099d24, 0xf1d997c7, 0xaa70768d, 0xc76a9f1d, 0xcd41e047, 0x1e3d6278, 0x447935c, 0x7951b1e5, 0xd1e5c60, 0xe6460798, 0x6879ad41, 0x9d5b9e6d, 0xd1e8c6c7, 0xb35c7ac0, 0xc7ad1d1e, 0xf181eb87, 0x1ebd7c7a, 0x47c7b0d7, 0x7b31c1ec, 0x115ed044, 0xed0467b4, 0x467b4129, 0xb5155ed1, 0x75ed4567, 0xd8447b51, 0x57b7191e, 0xad55ee85, 0x1eec557b, 0x347bd1c, 0x7c0db1f0, 0x111f0d78, 0xf14547c4, 0x6a7c8151, 0xce0d1f35, 0x91f3b547, 0x45787d11, 0x67d2d21f, 0x4945f502, 0x1f52597d, 0x247d6d8, 0x7d8951f6, 0x991f625c, 0xf626c7d8, 0x6c7dad51, 0xdc951f6b, 0xb9f795e7, 0xf0447ee1, 0x4810d2df, 0xda0803])
set_option maxRecDepth 10000 in
def packedNum_181 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20883482, 0xb6482e0d, 0x8300d20b, 0xd620ca49, 0xda54834, 0x54836992, 0x38d920e3, 0xc20fc5e8, 0x4b55850d, 0x1854d921, 0xd6a1726, 0x21db6886, 0xa368771a, 0x87a8ea1e, 0x9c221369, 0x28b6689a, 0x6a8a2daa, 0xa6d8628c, 0x7629c598, 0xc56e8ad1, 0xf8b29f22, 0xb1763234, 0xa36a568c, 0xb4d8da96, 0x8e8d6638, 0x95a3d35c, 0x3e25a8f8, 0x48908112, 0x9192423, 0xfa440349, 0x5b4c9148, 0xb9215e24, 0x4dc24a34, 0x24fb4c93, 0xb7c94cdf, 0x956d9254, 0xd3256834, 0x56b6495a, 0x3495edc2, 0x64d32590, 0x8a59b4c9, 0xb36696cd, 0xe96cdaa5, 0xd19a5b36, 0xa5b46a96, 0x56e96d58, 0x9709725b, 0xd25cb5c, 0x5e37c976, 0x7c97cd92, 0x82d725fb, 0x9260b649, 0x2a7c9831, 0xb9949126, 0x314a6624, 0x269b6c9a, 0xa399ad1e, 0x9d896a71, 0xd6a76342, 0x76b5a9d8, 0x259de092, 0xde93a778, 0x46783509, 0x88259e0d])
set_option maxRecDepth 10000 in
def packedNum_182 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd9e4d267, 0x69867986, 0x67a0459e, 0x9349e892, 0x9f00ba7a, 0x1767c35a, 0x7da419f6, 0x519f6926, 0xf81167da, 0x667e2499, 0xe8249f89, 0x89fd1827, 0x8da281b5, 0x285358a0, 0xb55a2b14, 0xa3a5168d, 0x1f28f045, 0x93340a48, 0x35a4e906, 0x5c8da960, 0xc297a69a, 0x847ca611, 0xca681329, 0x8dc29a14, 0x29ac70a6, 0x125a711c, 0xa765569d, 0x492a0824, 0xa4034a82, 0x40a90d72, 0x9ed42a72, 0xfaaab60a, 0x3260abc0, 0x4accd82b, 0x8e6b3a4, 0x2b525cad, 0x844aea90, 0xaf4152bc, 0xd82bda50, 0xd8b48b5e, 0x44c868e2, 0xa4d43268, 0xb32c364c, 0xe044cb4d, 0x4cbc1132, 0x20db3004, 0x331834cc, 0x5ccc6d7, 0xcf40d336, 0x9333d950, 0x6f824cfa, 0x24ddad03, 0x3798])
set_option maxRecDepth 10000 in
def packedNum_183 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_163, packedNum_164, packedNum_165, packedNum_166, packedNum_167, packedNum_168, packedNum_169, packedNum_170, packedNum_171, packedNum_172, packedNum_173, packedNum_174, packedNum_175, packedNum_176, packedNum_177, packedNum_178, packedNum_179, packedNum_180, packedNum_181, packedNum_182])
set_option maxRecDepth 10000 in
def packedNum_184 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1840001, 0xb2808990, 0x94114a03, 0x41d2304f, 0x281d0972, 0x2cc0bd38, 0x190d7243, 0x90f97038, 0x11e48454, 0x432c4c13, 0x62053881, 0x24578315, 0x5a87161, 0x5f4c1713, 0xc48189a0, 0xce1b9786, 0xe1e55875, 0x209387ec, 0x393485e2, 0x84091922, 0x3c9a1025, 0x4a1ca278, 0xa78b2913, 0xc0b2a91c, 0xc12bb30a, 0x12c804b1, 0x2ca04b24, 0xd124b2c6, 0xe08b6942, 0x24bc0f2e, 0xc20d2ff, 0xc7483152, 0xc043252c, 0x4533434c, 0x734618d0, 0x35304d30, 0x5800d504, 0x910d6013, 0x10d74535, 0x8d986362, 0xdb8636c0, 0xd8337408, 0xc437918d, 0x338300df, 0x38604e0c, 0x9410e1cd, 0xb10e6033, 0x10e7c139, 0x8e90b3a0, 0xed473af1, 0x833bc18, 0xc33c508f, 0x43ca00f1, 0x3ce10f28, 0xd528f483, 0xb04f7cc3, 0x8fb043e, 0xfc833f0, 0xfe423f51, 0xf833fb0c, 0x8640114f, 0x640c1501, 0x4172d044, 0x26190884])
set_option maxRecDepth 10000 in
def packedNum_185 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2150b064, 0x290dc743, 0xd120943e, 0x15074510, 0x80745b15, 0x5467151, 0x5471091b, 0x478111cc, 0x821d1f06, 0x611224d4, 0x39268249, 0xd2a8849c, 0x2e484b21, 0x2074c11d, 0xc64cf013, 0x74d51d33, 0x4e305370, 0xe50d3901, 0xc0d3a044, 0x153bc34e, 0x93dc64f2, 0x3fc34fd0, 0x8050201, 0x86502114, 0x650c2541, 0x51b01454, 0x220d46c7, 0xa0d49455, 0x14b4152, 0xd4b8252e, 0x4cca5300, 0x353d0d, 0x875434d5, 0x855d0d55, 0x56809580, 0x71115a87, 0x9015d445, 0xd5e4457, 0x1600557d, 0x62425851, 0x38658b0d, 0x4594016, 0x55981565, 0x5a219674, 0xac1d6a04, 0x8016cc55, 0xd6e085b, 0x570c65c0, 0x73815c91, 0x5865cf1d, 0x805dc097, 0x45de0577, 0x5e30977c, 0xed1d7948, 0xb117d075, 0x117fd05f, 0x184c860f, 0x89c161b3, 0xc4d62825, 0x8863e618, 0x965e1995, 0x67d21991, 0x8e29a149, 0x32da60b6])
set_option maxRecDepth 10000 in
def packedNum_186 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1dab846a, 0x5ae436b2, 0xaf436bc0, 0x446c005, 0xb6c51db, 0x16d70db3, 0x6db01b68, 0xe001b6c5, 0x321b8036, 0x5bac16e, 0x1bb4c6ec, 0xbe416f90, 0xfc56fa15, 0x870411b, 0xa71019c2, 0x72001c58, 0x2105c801, 0x31dc8817, 0x2dca8472, 0x1ce4072e, 0xcf467391, 0x20874315, 0xc17500dd, 0x75419d4, 0x75a11d68, 0x6205d784, 0x509d8c27, 0x5d9c176, 0x1da40768, 0xda407690, 0xb4476911, 0x8a77115d, 0x178019dd, 0x78715e18, 0x8f0de303, 0x619e4847, 0x5e70679, 0x1e8c57a2, 0xeb017a81, 0xd017ad1d, 0xc17b519e, 0x87bc05ee, 0x7c51def4, 0xcc39f300, 0x239f6887, 0x19fc047e, 0x9fe937f4, 0x4c480d1, 0x74a8171a, 0xc7827120, 0xc832120a, 0x842160d8, 0x4d2a11c6, 0xb2a15c48, 0x12194785, 0xa1c0a86c, 0x200687a1, 0x1c188606, 0x888022, 0x8880222, 0x88806220, 0x9a3a2251, 0x32a2a0b8, 0xe2f448b])
set_option maxRecDepth 10000 in
def packedNum_187 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x231088c1, 0x33008cc0, 0x78a8cc4a, 0x818e81a3, 0x38ef123b, 0x8f60e3cc, 0xfd063e44, 0xe063f808, 0xe3fc18f, 0x640c4900, 0x42019070, 0x3c39091a, 0xc5912064, 0x79180644, 0x9200e464, 0x250e48c2, 0xc0a4a049, 0x64b8192, 0xe4c0192f, 0x4d049310, 0xe4193806, 0x8593a224, 0x39471a50, 0x9501a534, 0x59165583, 0x31a57959, 0x25e4497, 0xe5f4597d, 0x61479820, 0x38198c0a, 0x8198f0e6, 0x39930664, 0x99712650, 0x9b0666c0, 0xd0a67019, 0xa67c099, 0x2684099f, 0x68409a10, 0x8419a102, 0x809a2026, 0x49a20268, 0x9a616688, 0xac026ac1, 0xd026b019, 0x66b439a, 0x26c419b0, 0x6c819b20, 0xcc19b302, 0xc29b40e6, 0x39b91e6d, 0x9c306700, 0xc50a7101, 0x80a71c19, 0x672809c, 0x672c89ca, 0x75019d30, 0x6029d50e, 0xc19da067, 0x19dc0676, 0x9de06774, 0xe00677c1, 0x40a78439, 0xe79899e, 0x27c839ef])
set_option maxRecDepth 10000 in
def packedNum_188 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7d439f50, 0xe019f802, 0xc29f90a7, 0x19fd067e, 0x9ff027f8, 0x20a7fc3, 0x6028102a, 0x68181a0, 0x28200a07, 0x8201a080, 0x241a0902, 0xc4a0a068, 0x2a0f0a82, 0xa1302844, 0x150284c2, 0x5028540a, 0x28541a1, 0xa8581a16, 0x8640a170, 0x680a1906, 0x80a1a028, 0xa1a0286, 0xa1a02868, 0x1b028681, 0xb0286c0a, 0x286c2a1, 0x68740a1d, 0x8782a1d0, 0x843a2006, 0xa24028, 0xa240289, 0xa2402890, 0x24028900, 0x4168900a, 0x28a41a2, 0x68a81a2a, 0x8b02a2b0, 0xb84a2e02, 0x80a32128, 0x2a36028d, 0xa38028d8, 0x39028e01, 0xb0a8e42a, 0x68f40a3, 0x28f81a3d, 0x8fc2a3f0, 0x41a4102, 0x81a42029, 0xa430290, 0xa430690c, 0x45029101, 0x8029143a, 0x29202a4, 0x69280a4a, 0x92c0a4a0, 0x300a4b06, 0xa4c029, 0xa4c0693, 0xa4d02934, 0x4e029341, 0x1029383a, 0xa9440a5, 0x294c0a51, 0x94c2a530])
set_option maxRecDepth 10000 in
def packedNum_189 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x642a5512, 0xc4a5b029, 0x1a5f0296, 0xa600a97c, 0x640a9882, 0x8029982a, 0x29a00a6, 0x29a00a68, 0x9a00a680, 0xa01a6802, 0x40a69029, 0xa69069a, 0xa6a029a8, 0x6a029a80, 0xa069a80a, 0x29ac0a6, 0x29ac0a6b, 0x9ac0a6b0, 0xac0a6b02, 0xc0a6b029, 0x1a6b029a, 0xa6c069ac, 0x6f0a9b42, 0x1129c40a, 0x229d42a7, 0x29fc1a77, 0xa000a800, 0xc1a800e, 0xa8402a, 0x1a8406a1, 0xa8606a14, 0x8702a1c0, 0x90aa1c2a, 0xea2c1a8, 0x2a3c0a8c, 0xa3c0a8f0, 0x3c0a8f02, 0xc0a8f02a, 0x1a8f02a3, 0xa9006a3c, 0x920ea441, 0x606a541a, 0xaa5c0a9, 0x2a640a97, 0xa640a990, 0x6c0a990a, 0x1a9b06a, 0xa9d02a7, 0xa9d02a74, 0x9d02a740, 0xd0aa740a, 0x2a7c1a9, 0x2a801aa0, 0xa840aa10, 0x840aa102, 0x40aa102a, 0xaa102a8, 0xaa102a84, 0xa206a841, 0x402a8c1a, 0x2a900aa, 0x2a900aa4, 0xa901aa40, 0x941aa502])
set_option maxRecDepth 10000 in
def packedNum_190 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x84aa602a, 0xaaa02a9, 0xaaa02aa8, 0xaa02aa80, 0xa02aa80a, 0x6aa80aa, 0xaaac2aaa, 0xabc0aad0, 0xbc1aaf02, 0x81ab00aa, 0x1ab302ac, 0xab40eacc, 0xb802adc1, 0x802ae00a, 0xaae00ab, 0xaae80ab8, 0xaf01aba0, 0xf42abd02, 0x1abf06a, 0x1ac102b0, 0xac20ab04, 0xc406b100, 0x702b142a, 0x6b1c0ac, 0x2b202ac7, 0xb280aca0, 0x280aca02, 0xc0aca06b, 0xacb02b2, 0xacb02b2c, 0xcb06b2c0, 0xd06b301a, 0x6b381ac, 0x2b403acf, 0xb4c0ad30, 0x4c0ad302, 0xc0ad302b, 0x1ad30ab4, 0xad606b54, 0xd902b5c2, 0x902b640a, 0xab641ad, 0x6b700ada, 0xb740adc0, 0x780add06, 0x80ade02b, 0xade0eb7, 0xae106b84, 0xe202b880, 0x202b880a, 0x2b880ae, 0xeb880ae2, 0xb943ae20, 0xa00ae802, 0xae802b, 0xae802ba, 0xae80aba0, 0xea02ba80, 0xb06ba81a, 0x6bb01ae, 0x6bb80aed, 0xbbc0aee0, 0xbc0aef02, 0x42aef0ab])
set_option maxRecDepth 10000 in
def packedNum_191 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1af306bc, 0xaf506bd0, 0xf706bd81, 0x906be01a, 0x2be81af, 0x2bec1afb, 0xbf00afc0, 0xf00afc02, 0x83afc0ab, 0x2b0102bf, 0xb0302c04, 0x406c0c1, 0x606c141b, 0x1ec1c5b0, 0x2c4c5b0c, 0xc600b180, 0x640b1806, 0x40b1902c, 0xb1906c6, 0xb1a0ac68, 0x1e06c702, 0xac7c1b, 0x6c882b2, 0x2c942b24, 0xc9c1b270, 0xa41b2806, 0xc2b2a06c, 0x2b2d0eca, 0xb3202cc0, 0x340acc82, 0x722cd81b, 0xacfc2b3, 0x2d0c1b41, 0xd104b440, 0x2c2b480e, 0x40b4d02d, 0x1b4d02d3, 0xb4e0ad34, 0x5006d400, 0x206d441b, 0x6d4c0b5, 0x6d500b53, 0xd540b540, 0x581b5506, 0xc0b5702d, 0xb5702d5, 0xb5702d5c, 0x5806d5c1, 0x902d640b, 0x6d641b5, 0x2d6c0b5a, 0xd6c0b5b0, 0x6c0b5b02, 0xc0b5b02d, 0xb5b06d6, 0xb5c02d70, 0x5c02d700, 0xc02d700b, 0x6d702b5, 0x2d7c0b5e, 0xd7c1b5f0, 0x840b6006, 0xc0b610ad, 0x1b6302d8])
set_option maxRecDepth 10000 in
def packedNum_192 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb6402d8c, 0x6402d900, 0x40ed900b, 0x2d9c0b6, 0x2d9c0b67, 0xd9c0b670, 0x9c0b6702, 0xc1b6712d, 0x1b6c12da, 0xb7106dc0, 0x7302dc81, 0x302dcc0b, 0x2dcc1b7, 0x2dd00b74, 0xdd00b740, 0xd00b7402, 0x4b7402d, 0x2b7806dd, 0xb7b02de4, 0x7b06dec0, 0xc06df00b, 0xedf41b7, 0xae041b7e, 0xe100b820, 0x100b8402, 0x1b8402e, 0xb8502e1, 0xb8502e14, 0x8602e141, 0x602e180b, 0x2e180b8, 0xee182b86, 0xe2c0b880, 0x304b8b06, 0x43b9006e, 0x6b940ae4, 0xb9c02e58, 0x9c06e700, 0xe02e741b, 0xae781b9, 0x2e843b9f, 0xea02ba41, 0xb0dbaa0a, 0xc1bb90ae, 0x1bbc16ee, 0xbc20af04, 0xc606f102, 0x902f1c2b, 0xaf242bc, 0xef341bcb, 0xf443bce0, 0x609bd412, 0x6be10ef, 0x3bea12f9, 0xbf11efb8, 0xfc06fe04, 0xaff43b, 0xb0081c0, 0x70140c03, 0x181c050, 0x281c070f, 0xc0c0b030, 0x1c0b1302, 0xc100b03c])
set_option maxRecDepth 10000 in
def packedNum_193 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x13070481, 0x4030500c, 0x30502c1, 0x30580c16, 0x581c160, 0x5c2c1703, 0x41c19030, 0xc1a0306, 0xc1a03068, 0x1c130682, 0x30800c, 0x30800c2, 0xb0800c20, 0x882c200, 0x981c240b, 0x43c270b0, 0x2c2c030a, 0xc2e0b0b0, 0x32030c02, 0x2030c80c, 0x30c80c3, 0x30c80c32, 0xc81c320, 0xd01c3307, 0x41c35030, 0x1c36030d, 0xc37030d8, 0x38030dc1, 0x80b0e00c, 0x70e81c3, 0x30f00c3b, 0xf00c3c0, 0xf00c3c03, 0x80c3c0b0, 0xc3e0b0f, 0xc400b100, 0x42031080, 0x3031081c, 0x310c0c4, 0x310c0c43, 0x10c0c430, 0xc0c4303, 0xc0c43031, 0xc430710, 0xc4403110, 0x440f1100, 0x90f11c2c, 0x71300c4, 0x31341c4c, 0x1381c4e0, 0x441c4f0b, 0xc0c52071, 0x1c530314, 0xc540314c, 0x54031500, 0x4031500c, 0x71501c5, 0x31580c55, 0x1580c560, 0x580c5603, 0x80c56031, 0x1c560b15, 0xc5907160, 0x5a071680])
set_option maxRecDepth 10000 in
def packedNum_194 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb0316c0c, 0x316c1c5, 0x71701c5c, 0x1781c5d0, 0x7c1c5f03, 0x2c60031, 0x1c620718, 0xc640318c, 0x64031900, 0x4031900c, 0x31903c6, 0x719c0c67, 0x1a01c670, 0xa43c6903, 0x41c6c071, 0xc6e031b, 0xc6e031b8, 0x6f031b81, 0xf071bc0c, 0x71c02c6, 0x31cc0c72, 0x1cc0c730, 0xcc1c7303, 0x1c74031, 0xc75031d, 0xc75071d4, 0x76031d80, 0x6031d80c, 0x31d82c7, 0x31e01c78, 0x1e40c790, 0xe80c7907, 0xc0c7a071, 0xc7b0f1e, 0xc7e071f8, 0x7f031fc0, 0x2071fc3c, 0x320c0c8, 0x320c8c83, 0x22c1c8b0, 0x382c8c0b, 0x2c90132, 0x3c960725, 0xc9a0b25c, 0x9d132701, 0x3032842c, 0xb28c0ca, 0x72941ca3, 0x29c0ca60, 0x9c1ca703, 0x2ca8032, 0x3caa032a, 0xcad032a8, 0xad0f2b40, 0x72c00c, 0x32c40cb, 0x32c41cb1, 0x2c80cb20, 0xc80cb203, 0xc0cb2072, 0xcb3072c, 0xcb4032d0, 0xb4032d00, 0x4132d00c])
set_option maxRecDepth 10000 in
def packedNum_195 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x32e00cb, 0x72e00cb8, 0x2e40cb80, 0xe40cb903, 0x46cb9032, 0xcbf132e, 0xcc31330c, 0xcb1b31c4, 0x20b3441c, 0xb3502cd, 0x33603cd6, 0x36c4cdb0, 0x801cdf07, 0x4ce11f3, 0x2cec0f3a, 0xcf10f3bc, 0xf5033d01, 0x5073d40c, 0xf3d81cf, 0x33e82cf7, 0x3f00cfc0, 0xf02cfc03, 0x1cfe0b3, 0xd010340, 0xd0107404, 0x3074081, 0x4074100d, 0xb4140d0, 0x741c0d05, 0x4200d070, 0x280d080b, 0xd0a0b4, 0x3d0c0f43, 0xd120343c, 0x13034481, 0x30344c0d, 0x344c2d1, 0x74541d15, 0x45c0d160, 0x5c0d1703, 0x1d17074, 0x1d190346, 0xd1a0f464, 0x20074743, 0x2034841d, 0x74883d2, 0x34982d25, 0x4a01d280, 0xa82d2907, 0x41d2c074, 0xd2e034b, 0xd2e034b8, 0x2f0f4b81, 0x2074c80d, 0xb4cc1d3, 0x34d80d34, 0x4d82d360, 0xe40d3807, 0x40d39034, 0x1d39034e, 0xd3a074e4, 0x3d034ec2, 0xd034f40d, 0x74f40d3])
set_option maxRecDepth 10000 in
def packedNum_196 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x34f80d3d, 0x4f80d3e0, 0xfc0d3e07, 0xc0d3f034, 0x1d3f034f, 0xd40074fc, 0x41035040, 0x1035040d, 0x35040d4, 0xf5042d41, 0x5182d430, 0x201d4803, 0x40d49035, 0xd490352, 0xd4903524, 0x49035240, 0xa035241d, 0x75280d4, 0x752c1d4a, 0x5340d4c0, 0x381d4d07, 0x40d4f0b5, 0xd510354, 0xd5103544, 0x52035441, 0x2035480d, 0x35480d5, 0x35480d52, 0x5480d520, 0x480d5203, 0x80d52035, 0xd520354, 0xd5203548, 0x52035480, 0x2035480d, 0x35480d5, 0x35480d52, 0x5480d520, 0x480d5203, 0x81d52035, 0xd530354, 0xd530354c, 0x530354c0, 0x30354c0d, 0x354c0d5, 0x354c0d53, 0x54c0d530, 0x4c0d5303, 0xc0d53035, 0xd530354, 0xd530754c, 0x55075501, 0x6035580d, 0x35580d5, 0x75580d56, 0x55c0d560, 0x5c0d5703, 0xc0d57035, 0xd570355, 0xd570355c, 0x570755c0, 0x9035601d, 0x75640d5, 0x35680d59])
set_option maxRecDepth 10000 in
def packedNum_197 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5680d5a0, 0x680d5a03, 0x80d5a035, 0xd5a0356, 0xd5a03568, 0x5a035680, 0xa035680d, 0x35680d5, 0x35680d5a, 0x5680d5a0, 0x680d5a03, 0x80d5a035, 0xd5a0356, 0xd5a03568, 0x5a035680, 0xa035680d, 0x35680d5, 0x35680d5a, 0x5681d5a0, 0x6c0d5b03, 0xc0d5b035, 0xd5b0356, 0xd5b0356c, 0x5b0356c0, 0xb0356c0d, 0x356c0d5, 0x356c0d5b, 0x56c0d5b0, 0x6c0d5b03, 0xc0d5b035, 0xd5b0356, 0xd5b0356c, 0x5b0756c0, 0xc035700d, 0x35700d5, 0x35700d5c, 0x5700d5c0, 0x700d5c03, 0xd5c035, 0xd5c0357, 0xd5c03570, 0x5c035700, 0xd035701d, 0x75742d5, 0x35800d5f, 0x5801d600, 0x840d6103, 0x40d61035, 0xd610358, 0xd6103584, 0x61035840, 0x1035840d, 0x35840d6, 0x35840d61, 0x5840d610, 0x840d6103, 0x40d61035, 0xd610358, 0xd6103584, 0x61035840, 0x1035840d, 0x35840d6, 0x35840d61, 0x5840d610])
set_option maxRecDepth 10000 in
def packedNum_198 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x840d6103, 0x40d61035, 0xd610358, 0xd6103584, 0x61035840, 0x20b5841d, 0x35900d6, 0x35900d64, 0x5900d640, 0x900d6403, 0x1d64035, 0xd650759, 0xd6607598, 0x670359c0, 0x80759c1d, 0x35a40d6, 0x35a40d69, 0x5a41d690, 0xa82d6a03, 0x1d6c035, 0x1d6d035b, 0xd6e075b4, 0x700f5bc1, 0x40b5cc1d, 0x75d81d7, 0x35e00d77, 0x5e01d780, 0xe40d7903, 0x81d79075, 0xd7b035e, 0xd7b035ec, 0x7b035ec0, 0xb035ec0d, 0x35ec0d7, 0x35ec1d7b, 0x5f00d7c0, 0xf01d7c03, 0xc1d7d0b5, 0x1d80075f, 0xd8207604, 0x830760c0, 0x4036100d, 0x36100d8, 0x36100d84, 0x6100d840, 0x100d8403, 0xd84036, 0xd840b61, 0xd8603618, 0x86036180, 0x6036180d, 0x36180d8, 0x36180d86, 0x6180d860, 0x180d8603, 0x80d86036, 0xd860361, 0xd8603618, 0x86036180, 0x6036180d, 0x36180d8, 0x36180d86, 0x6180d860, 0x180d8603])
set_option maxRecDepth 10000 in
def packedNum_199 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80d86036, 0xd860361, 0xd8603618, 0x86036180, 0x6036180d, 0x36180d8, 0x36180d86, 0x6180d860, 0x180d8603, 0x80d86036, 0xd860361, 0xd8603618, 0x86036180, 0x6036180d, 0x36180d8, 0x36180d86, 0x6180d860, 0x180d8603, 0x80d86036, 0xd860361, 0xd8603618, 0x86036180, 0x7036181d, 0x361c0d8, 0x361c0d87, 0x61c0d870, 0x1c0d8703, 0xc0d87036, 0xd870361, 0xd870761c, 0x88036200, 0x8036200d, 0x36200d8, 0x36200d88, 0x6200d880, 0x200d8803, 0xd88036, 0xd880762, 0xd8903624, 0x89036240, 0x9076240d, 0x36280d8, 0x36281d8a, 0x62c0d8b0, 0x300d8b07, 0xd8c036, 0x1d8c0363, 0xd8d03630, 0x8d036340, 0xd036340d, 0x36340d8, 0x36340d8d, 0x6340d8d0, 0x340d8d03, 0x40d8d036, 0xd8d0363, 0xd8d03634, 0x8d036340, 0xd036340d, 0x36340d8, 0x36340d8d, 0x6340d8d0, 0x340d8d03, 0x40d8d036])
set_option maxRecDepth 10000 in
def packedNum_200 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd8d0363, 0xd8d03634, 0x8d036340, 0xd036340d, 0x36340d8, 0x36340d8d, 0x6340d8d0, 0x340d8d03, 0x40d8d036, 0xd8d0363, 0xd8d03634, 0x8d036340, 0xd036340d, 0x36340d8, 0xd8d])
set_option maxRecDepth 10000 in
def packedNum_201 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_184, packedNum_185, packedNum_186, packedNum_187, packedNum_188, packedNum_189, packedNum_190, packedNum_191, packedNum_192, packedNum_193, packedNum_194, packedNum_195, packedNum_196, packedNum_197, packedNum_198, packedNum_199, packedNum_200])
set_option maxRecDepth 10000 in
def packedNum_202 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5c0003f, 0x102f002, 0x3f0060dc, 0xa11c020, 0x5c0304f0, 0x405f00e1, 0x70124bc0, 0x64fc0513, 0xc0614701, 0x15701a53, 0x1e57c07, 0x8ec08233, 0x9243022, 0x5302692c, 0x2a96c0a2, 0x1c0b3430, 0xc34b02ed, 0x3032d3c0, 0x6d5c0d35, 0xc0e35b03, 0x45303ad7, 0x3f15c0f, 0x17c1045b, 0x1104e043, 0x66046158, 0x4a538120, 0x8131560, 0x424e04e9, 0xa0529581, 0x69881525, 0x81626605, 0x26e05a9a, 0x5f14c17, 0x16c18457, 0x1945f063, 0x6706718c, 0x6b1ac1a4, 0x8c1b46f0, 0xc56706f5, 0xf0735ac1, 0x61381d56, 0x41e06607, 0x24e07a49, 0x7e9581f, 0x9b820266, 0x2145b082, 0x670871ac, 0x8a198225, 0x5c2314d0, 0x415f08e5, 0xa09259c2, 0x71882545, 0xc2646a09, 0x56b09b59, 0x4405827, 0x1581d82e, 0x2806e09e, 0x350a24bc, 0x504f4291, 0x3c2993f0, 0xa9570a85, 0x70ac57c2, 0x5bc2b96, 0xc2ca330b])
set_option maxRecDepth 10000 in
def packedNum_203 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa530b490, 0xb896c2d, 0x9ac2ea63, 0x2fb530bc, 0x5a0c0d58, 0xc4d6c30b, 0x8c31b620, 0x2b660c8d, 0xb0ccda83, 0xdb833b6, 0xc34c530d, 0xc630d516, 0xd91ac35, 0x59c36d63, 0x37d6b0dd, 0x160e15bc, 0x9e0f8118, 0xbc388660, 0x99370e44, 0x70e84fc3, 0x25543a94, 0x43b15705, 0x1670ee57, 0xf25bc3c, 0x8ec3d233, 0x3e25b0f6, 0x6b0fa98c, 0xfed1c3f2, 0x444034b0, 0x1357102d, 0xb0c2d644, 0x8d8c41b5, 0xc42b6710, 0xb6f10cda, 0x11119c43, 0x58844c6f, 0x45d66115, 0x6a11959c, 0x1d5b846d, 0xdc47d6f1, 0x893f1204, 0xf1245144, 0x8d244996, 0xc4ab6312, 0xc6612cdb, 0x1311b84b, 0xb812016, 0x22836078, 0x5e0e2118, 0x321b84c8, 0xdc4d12f1, 0xe13f1364, 0xf13a51c4, 0x85944f15, 0xc4f96d05, 0xa331405b, 0x1448ec50, 0x94c51a4b, 0x52a63148, 0x4b14cd1c, 0x50d4c53b, 0x8454b5f1, 0x5b63154d, 0xf0ccda45])
set_option maxRecDepth 10000 in
def packedNum_204 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x71945636, 0x856c6d11, 0x8560a00f, 0x1321984c, 0x51c5713f, 0x5814f15e, 0x5d162554, 0x64d0c171, 0x4459b4b1, 0xa3590c6d, 0xd16b1545, 0xc0944745, 0xc2884f16, 0x670e415, 0x16e5384d, 0x9585c24e, 0x5d266172, 0x5b1769b8, 0x7b1ac5e4, 0x345f5671, 0x985717e1, 0x712017c3, 0x11684d86, 0x860c6218, 0xd671851a, 0x1895ac61, 0xd412815, 0x1403d18a, 0x570a813c, 0x2217c3a0, 0xbc4e0671, 0xb92e15c1, 0xe18c5585, 0xd586396, 0x864b5a19, 0xb66194d8, 0x198da865, 0x14c66b6e, 0x67c5b19d, 0x6b1a118c, 0xa558c68c, 0xac69d671, 0xad6f1a95, 0x704c0546, 0xa0fc2383, 0x43a8470a, 0x5d05215, 0x13a19c6b, 0x4f85786f, 0x6b96618c, 0x4b1b0d1c, 0xb4d446cb, 0x646db531, 0xe35f192d, 0x71bad8c6, 0xedac6f36, 0xc7036f1b, 0x46f1c319, 0x1c758871, 0x59872563, 0x7356a1cb, 0x6e1cf5ac, 0x900dc745, 0x142b03f0])
set_option maxRecDepth 10000 in
def packedNum_205 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x806f1d21, 0x31d4d245, 0x8dbc75b6, 0x876c661d, 0x8371dd1b, 0xae0fc24, 0x1943c047, 0x7786d058, 0x5e1ae518, 0xe05b8781, 0x2c78b471, 0x9b531e4d, 0x11e8d7c7, 0xcd8c7ab6, 0xc663691e, 0xc651eedb, 0x1f11b472, 0x11c2c03f, 0x4984f0f2, 0x5d1f2154, 0x3c19c170, 0x586393e1, 0x81661e05, 0xb1f4d0c7, 0x4d447db4, 0x47e35919, 0x4571fb15, 0x1ff16c7f, 0x19c7445d, 0x80c6b201, 0x4f204094, 0xf415c2d0, 0x94508670, 0x22562064, 0xe20a9988, 0xf16c8326, 0xc8446b20, 0x2521359, 0xf615c85, 0x49451067, 0x86256216, 0x6e21a998, 0x1f59c872, 0x94880242, 0xd84f2220, 0x52244902, 0x89388992, 0x88aa6622, 0x4f22c9b, 0x14619c2e, 0x948bc6b, 0x2e84f230, 0x670fa15c, 0x32494520, 0x588d24e2, 0xe45b2369, 0x523b59c8, 0xc13c8f02, 0x43f0570b, 0x24e23e49, 0x24295890, 0x5c9145b, 0x9183505e, 0x6f0d213c])
set_option maxRecDepth 10000 in
def packedNum_206 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x484d4590, 0xbc6714f2, 0x2b4e1f45, 0xe24cd989, 0x118c93b6, 0xc94d6e25, 0x84706005, 0x2541743f, 0x51c53067, 0x9595d1b0, 0x6a1e259c, 0x4b174963, 0x8896c672, 0x7d6a25d5, 0xf06205c9, 0xd42102, 0x49883726, 0x3f0c20f, 0xd413c99, 0x19c40057, 0x5986f14e, 0x351784bc, 0x684dc999, 0xfc6493d2, 0x794f26a4, 0x71b255c6, 0x65bc7916, 0xc9b2331f, 0xa4326e8e, 0x23898c83, 0xd889126b, 0x9cb63270, 0x67274d98, 0x78da89db, 0xb89eb6b2, 0xfb6f27cd, 0x628118c9, 0x51a8a0c6, 0x8a1c6b28, 0xd6728958, 0x28d5b8a2, 0x5ca3d6f, 0xa4044064, 0x44292114, 0x96514a51, 0x98a62482, 0x746e29b1, 0x406605ca, 0xd4a783, 0xca88362a, 0x83a2a40d, 0xc60f4a9, 0x15c3584f, 0x4a85f108, 0x3515019c, 0xaa4dcaa1, 0x3c6513d2, 0xe9571a05, 0x71d657c6, 0xcd347996, 0x8abb4e2a, 0xb572b0d5, 0x270d68ac, 0x14cad35f])
set_option maxRecDepth 10000 in
def packedNum_207 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa045b251, 0x6a2b7198, 0xb959cab4, 0x5caed6b2, 0x28470680, 0xd2bc1b04, 0xc51caf86, 0x4b016c1b, 0x2602c25b, 0x282d28b1, 0x180adb52, 0xb246c2c7, 0x6d2cb1b4, 0x6a05cabd, 0xd42182f0, 0x303d2cc0, 0x70d813c3, 0xa4bc4305, 0x4b393517, 0x94f1984f, 0x1be55c68, 0x96c84243, 0xab34d22e, 0x562d0d38, 0x78d68b4b, 0x68964562, 0x1c5b2851, 0xe2ad188a, 0xc05cb546, 0xc4384706, 0x85512c13, 0x15219cb5, 0x53c70147, 0xb61551d8, 0x6a1e859c, 0xdb154b53, 0xacb74672, 0x456e2df1, 0xf06e05cb, 0x1103683, 0xcb88452e, 0x1441a44f, 0x2e6514b9, 0xd10ba248, 0xbb3482ea, 0x592eed24, 0xf11b8a23, 0x5cbcd662, 0x202f0700, 0xf09a0dc2, 0x11c3703, 0x44586511, 0x12f2f41b, 0x1864dc5f, 0x51c6993f, 0x8015f1c2, 0x6d1ca594, 0xf85bcbd9, 0xec84a332, 0xea5321e8, 0x22fa9808, 0xe98cbf26, 0xcc026e2f, 0xb4b25ad1])
set_option maxRecDepth 10000 in
def packedNum_208 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2b8d4ca2, 0xd84b735f, 0xc1363302, 0x6f278da4, 0xf3148c1b, 0xb4c245e2, 0x246e2f11, 0x707205cc, 0xe0fc2703, 0xcc28450d, 0x13f1884d, 0x30c5146a, 0xd248096f, 0xaeb6330e, 0x662dedbc, 0x135b8c44, 0xfc1d0173, 0x48470e00, 0xd3141544, 0xa4fc4705, 0x4711471a, 0x15d31655, 0x252d0474, 0xd2ca3349, 0x9c35128e, 0x55318d64, 0x9158c44, 0xa8c24663, 0x684e3131, 0x631c158c, 0x568c795, 0x8c8b5632, 0xb66324d6, 0x328da8c9, 0x16ccac53, 0xcbc6332d, 0x633311ac, 0x3559cccd, 0xbccdd6b3, 0xe83e3395, 0x233c118c, 0x4f8cf93, 0xcd0b4734, 0xb51344d2, 0x324d64d1, 0xd9cd2363, 0xd336b34a, 0x6734edbc, 0x531bcd44, 0xa8d55663, 0x603e3575, 0xe35a118d, 0xe518d706, 0xcd814a35, 0x34b362d1, 0x366d4cd9, 0xd84da35f, 0xdb36336a, 0x6f328da4, 0x55194dbb, 0x38dc46d3, 0xe85631a1, 0xa358198c, 0x4d58dc95])
set_option maxRecDepth 10000 in
def packedNum_209 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcddc5b37, 0xc6b37918, 0x37d59cde, 0xf8dfd6f, 0xcf04631c, 0x3235a198, 0x82d1ce01, 0x44e134b3, 0x2363386d, 0xb38ad9ce, 0xedbce336, 0xce446738, 0x8563931b, 0x394558cf, 0x14ce0256, 0xe645b397, 0x6b39b18c, 0x9f58ce74, 0xace85673, 0x956f3a35, 0x6340158e, 0x916ce9b5, 0xceac633a, 0xd673ad1a, 0x3b15bceb, 0x198c783e, 0xecb4735e, 0x513b4d2c, 0xb8d8cedb, 0xaceeb673, 0xfb6f3bcd, 0xf3c119ce, 0x138f0c6, 0x8d806632, 0xa4e3c453, 0x3c715cdc, 0x18cf245b, 0xf34673cb, 0x6f3cf1ac, 0xd359cf44, 0x58f556f3, 0x63613d65, 0x53da538f, 0xe110f745, 0x8ca85e3d, 0x45e39694, 0x3e31f8f8, 0x158f967e, 0xf986c342, 0x563621d8, 0xb2958e09, 0xe8f1a5a3, 0x856d3e91, 0xc3eb9c8f, 0xc138c904, 0x8cb05e3e, 0x7634419, 0x3ee538d9, 0x598dd95e, 0xfc242384, 0x523f2938, 0xa8978e62, 0xa8ed2663, 0xd4723c89])
set_option maxRecDepth 10000 in
def packedNum_210 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x63f71f8f, 0xb5e8fe57, 0x8ff6723f, 0x543ff9f, 0x4035f900, 0x11901044, 0xcb85e406, 0x76348198, 0x78578d98, 0x18e21663, 0x2a4a4089, 0xe39a9490, 0x8998eaa5, 0x8f2a6a3b, 0x46a40d19, 0x34a158fd, 0x5590387c, 0xeea5638a, 0x5a3cc968, 0x115c0fe4, 0xf504d7c4, 0xa04c4155, 0x6330178c, 0xa578d306, 0x8e316637, 0x25e39c94, 0x3bc998eb, 0x178f3a6a, 0x6466417, 0x6a3e9599, 0x4e158fed, 0xd9068643, 0x39563681, 0xa3be958e, 0xd594f425, 0x905e7e41, 0x85433213, 0x39e90907, 0x16108454, 0x9459423, 0x7e3fd1a5, 0x3413909d, 0xd0d40563, 0xf14e3541, 0x2390558d, 0xe938e824, 0x8f02563a, 0x4713d296, 0x4275f50a, 0x150cd84e, 0xe8a4242a, 0x4e42d164, 0x52158ce0, 0x390b8643, 0x495637e5, 0xe3a4908e, 0x2958ec24, 0x4f525a3c, 0xc593e514, 0x3f5184ff, 0x550c469, 0xd156432, 0x6a436d99, 0x3b59d0e3])
set_option maxRecDepth 10000 in
def packedNum_211 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x190f0154, 0x34b43e5, 0x3442d851, 0x8da51136, 0x90c84e43, 0xb4243c19, 0x448d6911, 0x1ad12c5b, 0x13d6744d, 0x3e45159d, 0x3e1990d0, 0xad14b514, 0x5c55454d, 0x54401d91, 0x89391292, 0x116d7a45, 0x12543813, 0x45499913, 0x5a917466, 0xe84e45b, 0x4e44e495, 0x5f1c5142, 0x1d1803d4, 0x92624621, 0x466d291, 0xad891a36, 0xd1806646, 0x86c46d59, 0x4621d91b, 0x1691c360, 0x1d460473, 0x584771c9, 0x7b1c91e4, 0xc11f45a4, 0x57d47f1, 0xf4661992, 0x255d2093, 0xd1f16747, 0xd67484da, 0x4680d121, 0x57d1d957, 0x2235647a, 0x5a46c535, 0x8b1c121c, 0x95234584, 0x2d48e0, 0x74900fcd, 0xe1552484, 0xd2505d31, 0x6f49619, 0x49ad2d26, 0xdad27363, 0x2846749e, 0x474a31bd, 0xa613d290, 0x552a0554, 0xb2664ab1, 0x64af1992, 0xe1592c47, 0xd2cc5a48, 0xd6f4b559, 0x4b8d992d, 0x198c6814, 0x2ec6a490])
set_option maxRecDepth 10000 in
def packedNum_212 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x144bd1e9, 0x92158c70, 0xf8c78644, 0xfb564a41, 0x4c0d692, 0x4dc930b6, 0x131b7e4c, 0xc614c918, 0x4cc15132, 0xd612987e, 0x343724ce, 0x594d2df9, 0x96159354, 0x593587c4, 0x6b5a4d8d, 0x14dcdc13, 0x15f537c7, 0x9260564e, 0x35a4e2d5, 0x4e6da139, 0x5953a468, 0x3b0244eb, 0x664ee491, 0xec0913c2, 0x913ca664, 0xd9244f40, 0xc4f89313, 0xc9713ea4, 0x93fa664f, 0x82450119, 0x50493140, 0x19941a66, 0x42834509, 0x5c50cd31, 0x2205943b, 0x1d2b92f3, 0x61674be5, 0x34e25bd3, 0x89ad4026, 0xd4345d50, 0xc6f51119, 0x32405944, 0x53d45036, 0x301574ba, 0x6f4da59d, 0x16d9d391, 0x8d4636f5, 0x746b51b1, 0xf51f59d4, 0x20d14856, 0xd1a03452, 0x15f4c455, 0x524d5934, 0xd9949834, 0xc9816528, 0x2f4360b8, 0x280592c1, 0x3d0e02e3, 0xab4e4bc5, 0x652cd714, 0x651d4bb6, 0x53494f4c, 0x81653115, 0x50a0d0ca])
set_option maxRecDepth 10000 in
def packedNum_213 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x594334c, 0x4883432c, 0x4d49a199, 0x335e8ea1, 0xd0cb8165, 0x70665260, 0x63aa5352, 0xb1a94d36, 0x8cc01651, 0x14d49e19, 0x51d1a8eb, 0x594cd6a, 0x4d854332, 0x58538551, 0x3cd614ea, 0x594fc585, 0xe82e3340, 0xc4a01590, 0x44d55007, 0xeb93d4b, 0x3565429c, 0x51ed6944, 0x1c551370, 0xcd816547, 0x58548150, 0x4d16552b, 0x58ce0165, 0xd9354a21, 0x63b04f52, 0xd6944b5, 0xd5382752, 0x8455500b, 0x552134d7, 0x9855506d, 0x56024556, 0x7e55a939, 0x5f185572, 0x315867a5, 0x38765621, 0x85651695, 0x91c959c6, 0x95ae7656, 0x81456d9e, 0x3400f0ce, 0x1d92404e, 0x5bb56550, 0x61570df9, 0xbb1a55cc, 0xe95d6764, 0xf0145779, 0xc4920f8c, 0xad155e06, 0x53035957, 0xc7e57cd8, 0x5815f95f, 0x1b160e72, 0x61361578, 0x3e5879c9, 0x52199250, 0x8d623495, 0x336758ad, 0xf58edad6, 0x60f96436, 0x564b5149])
set_option maxRecDepth 10000 in
def packedNum_214 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3714dad6, 0x5975f165, 0x1912603e, 0x66b51598, 0x694e4d65, 0x9f195673, 0x91685645, 0x92645a20, 0x15a69f96, 0xb9e96a46, 0x16b0245a, 0x2645ae95, 0x5b29f96c, 0x9396d67a, 0x6e27e5b6, 0x4e5ba091, 0xbe9516f2, 0x85702645, 0x10245c31, 0x45c69397, 0xb1857226, 0xd08165c, 0x9455cc1b, 0x3b25555e, 0x9c94356c, 0xd10165cf, 0x4e5d00d0, 0xb4595268, 0xf974b723, 0x5d7e5d4d, 0xf3460597, 0x253d5792, 0xd6496757, 0x24359a5b, 0x5c298d6a, 0xd3972a6b, 0x7646250c, 0x6b5db18d, 0xdf1b9774, 0xb17306c5, 0x356c5e11, 0x45e39c94, 0x4df97403, 0xd20165e, 0x365e60d, 0x49c1397a, 0x5b4ee165, 0x7ab5658a, 0x645d2d69, 0xeed957b3, 0x817c36d5, 0x6c615d91, 0x651b1a57, 0x21f0d281, 0x4ee9555f, 0x17c58c57, 0x5f69c17d, 0x5f17e47c, 0xd30165fb, 0x6549e138, 0x8e5b4ef1, 0x857f34e5, 0x74695dd1, 0x434e0594])
set_option maxRecDepth 10000 in
def packedNum_215 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe5557f86, 0x16415d3b, 0x4655ded4, 0x60359180, 0x597f67e, 0x2803e350, 0x556041f1, 0x69c0f01, 0xc547b596, 0x4816608d, 0x54a20f8d, 0x25555f94, 0x575b493c, 0xb61520d6, 0x35405974, 0x4fd5a937, 0x8296c574, 0x6160cd81, 0x41f183b, 0xc18417c6, 0x53706129, 0xc616dc58, 0xb1f18637, 0xcd581661, 0x1375604b, 0x5764fd5b, 0x8ed6aa33, 0x873495b4, 0x6958051d, 0x2116187b, 0xd988c726, 0x98346255, 0x9628df98, 0xd5d98ac5, 0xd8bb5162, 0xb6f630d8, 0x634d258c, 0x1918db69, 0x8e93f639, 0x6f62a53d, 0x3cd8d8d1, 0xd18fc636, 0x8366400, 0x46305559, 0x6d559135, 0x58fc5964, 0x46463251, 0x6244dd92, 0xd858b13f, 0x9324e64a, 0x7164e959, 0x535f5944, 0x69538566, 0x5c706551, 0x56591c99, 0xb5f55ad7, 0xd601465, 0x5665c0d, 0x65ed5954, 0x1c59837e, 0x2f479663, 0x7d5755d5, 0x5a051995, 0x51188363])
set_option maxRecDepth 10000 in
def packedNum_216 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9b5135e1, 0x668dc59, 0x41199ad7, 0xd9b34755, 0x35966ed2, 0x672d8d9c, 0x1559d36f, 0xd7014677, 0x7d678dc4, 0x7c0919eb, 0xf19fa566, 0xc716809, 0x66855f5a, 0x89f1a1a5, 0x5a2d7d68, 0xa4e68d1c, 0x6911c5a3, 0x5f4d8816, 0xa4d7066c, 0x2e364059, 0x940d1100, 0xf5a58366, 0x637066e5, 0xc69adc5a, 0xf1c5a737, 0x9a857c69, 0x83436605, 0x6725f51a, 0x5f4da016, 0xa8d7c674, 0x2e36a059, 0x680d1108, 0x59a90364, 0x412f5561, 0xf6a64dd9, 0x253daa13, 0xd9a15766, 0x23b6aa8c, 0x68290dab, 0xd59a325b, 0xac3576ae, 0x5b698d69, 0x9f16dacb, 0xb8db0166, 0xa8344440, 0x46b40d91, 0x85f51904, 0x9a427167, 0x97d36e05, 0x52b5f19e, 0x4bcdc016, 0x96937652, 0x336644fd, 0x8a8eda12, 0x45a83496, 0xdb56698d, 0xe6b9595a, 0xa1712903, 0x5af3516b, 0xb694c4d8, 0x6c1195af, 0xf96046d, 0xb0b494a6, 0x694d0d85])
set_option maxRecDepth 10000 in
def packedNum_217 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa80f9b13, 0x85b1b4b4, 0x2c6d6c8d, 0x96c6595b, 0xf1a1b336, 0xdb45656c, 0x15f6be55, 0x6cf169b1, 0x4fd2a83e, 0xb01476b8, 0x616d0d2d, 0x58159b4b, 0xadb545b5, 0x65676d71, 0x76da559b, 0xa15db756, 0xd9306755, 0x3f6df59, 0x6e01752b, 0x4f993867, 0xb8b516da, 0x476e4dad, 0xe6151570, 0x55ba0556, 0x50256eb1, 0x66ec939b, 0x11e9bbc7, 0x5bcd7a6f, 0x2666d609, 0x6f5199b9, 0x5a9bc46a, 0xb60256f3, 0x4e6dc539, 0xf69f9b7a, 0xe5be4716, 0x88566f11, 0x75671695, 0xd5adbed6, 0x5bf8356f, 0x3f5660f, 0x56415dc0, 0xdad95067, 0xc1567702, 0x357060d1, 0x6815dc20, 0x598885f5, 0xe84d70ad, 0xd56a1d5b, 0xe9c9c307, 0x9c427e70, 0xc7070516, 0x7151c9c4, 0x155bf04d, 0xc6458716, 0x66626179, 0x1b58d970, 0xadc75677, 0x856f71f5, 0x3722d2dc, 0x6dadc936, 0xdca46772, 0x45572b1b, 0x374055cb, 0x1755b847])
set_option maxRecDepth 10000 in
def packedNum_218 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9786772e, 0x676b61bd, 0x331bdcc4, 0x39cd0347, 0xe463736d, 0x773b1adc, 0xf5bdcf56, 0x9d003473, 0x34e742d5, 0x57011dd1, 0x1558a04f, 0xd2455746, 0x7674a0d5, 0x76055d33, 0xf5d38353, 0xa04d4ba0, 0x6722598e, 0x2de9d437, 0x5d557a75, 0x83437805, 0x7580d5d5, 0x598ea84d, 0xd6b66724, 0x157391a9, 0xbc0f4de8, 0x98eb04d4, 0x4b6a7265, 0xa73b1a9d, 0xa0d5d556, 0x5d705471, 0x45875e15, 0x37c055d8, 0xf5c7035, 0x5d0753ae, 0x2e7621f5, 0x28559b71, 0xc9d917e7, 0xa27e7669, 0xa730d59d, 0xadc9cf35, 0x5db37e76, 0xc7976f1c, 0x71e0d5d4, 0x165dc055, 0xdd576773, 0x3537e055, 0xb00f5c80, 0x59dd8653, 0xcb5672a5, 0x573ed69c, 0xe0d9dd56, 0x95e04646, 0x3476ba1b, 0x77ad2dde, 0xd8d30b51, 0xdfb6777c, 0x6f780dad, 0x8519de0b, 0x85e1c6f7, 0x8157889, 0x557a114e, 0x8174ec85, 0x1e286d77, 0xb5278cd4])
set_option maxRecDepth 10000 in
def packedNum_219 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7911d9e3, 0x55e4e72, 0xe5035384, 0x654c00f5, 0x7a1b4ed0, 0xc9c894e7, 0x637e796d, 0x179b181e, 0xf189e746, 0x9e846e79, 0x8157a35f, 0x7a40d4e1, 0xf5e9837, 0xea03f4c2, 0x4d470115, 0xca13d320, 0x9d5f0574, 0xf06f6661, 0x77aad8da, 0xedadeb36, 0x9ec36f7a, 0xc5a78d15, 0x79d16de6, 0x18decc62, 0xedc6b7b5, 0x677b91b9, 0xbd5bdeed, 0xf9efb727, 0x3c567c0d, 0x279f169e, 0x51f9f0c7, 0x9f1e727c, 0x8447c99e, 0x7a0d69f2, 0x1b1f3372, 0xf3c7e737, 0x157d19e9, 0xd20d0e20, 0xd9f50357, 0x603a7d60, 0x54c40f5f, 0xc1b4ee06, 0x9f693677, 0x35472453, 0x7ded55f7, 0xd69f8356, 0xf8b5d796, 0x657bed89, 0xe6db1f93, 0xb9fa36d7, 0xcc607ead, 0x27b5185e, 0x91a5f0c6, 0x5f346e73, 0x85538a05, 0x77e174ee, 0x1f5fb07c, 0xfc47c7ee, 0x717f35c1, 0x8c055fd5, 0x95fd8353, 0x6d3bc1, 0xe726539e, 0xadb9fe34])
set_option maxRecDepth 10000 in
def packedNum_220 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5edc617f, 0x81573b1a, 0x3be154e3, 0x195e085d, 0xee3507fc, 0x657c4d49, 0x15a1ffc, 0xfa00d698, 0x40157f99, 0xd3c0154e, 0x41f5e105, 0x5ca13e80, 0xb51790d1, 0x73cd65ee, 0x58201b71, 0x2d61809, 0x45392056, 0xc21555f8, 0xb5e185d3, 0xa93e5801, 0x17a2d25c, 0xed65ef35, 0x5e5b6173, 0x84480d5c, 0x81011603, 0x59560857, 0x4844809, 0x4181411a, 0x16d25efb, 0xd5f1b618, 0x357d80b5, 0x8181b20, 0xcd8606b6, 0x607b4981, 0x361820d2, 0x7d0db5f2, 0xfa08c55, 0x33b494cc, 0x6f824d8d, 0x280d609b, 0xfd3383d8, 0x504f82a0, 0x36c21bd3, 0xf18e0b36, 0x60c03482, 0x368320d, 0x8360ea0d, 0x1553403d, 0xe354824, 0x6483ad56, 0x3ed960f3, 0x160bc598, 0x658261, 0x18431921, 0x60fa1136, 0xe11b474d, 0x361848d2, 0x5971b537, 0x1f61285d, 0x13570846, 0x3d84e0d6, 0x481f5368, 0xc6143708, 0x537c852d])
set_option maxRecDepth 10000 in
def packedNum_221 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc8571c61, 0xa0d21657, 0x61757c85, 0x3785e0d, 0x4dc0f618, 0x13e1883f, 0x650574de, 0x56788559, 0x66d5e193, 0x6e1435a8, 0x5c5b868d, 0x77455f21, 0xfd2003, 0x56585d4e, 0x351858d2, 0x59811a14, 0xd2e1ab43, 0x39b5986c, 0x355a1155, 0x6a1961b8, 0xd21c3648, 0xd035872d, 0x54e40f61, 0x6d921b06, 0x61e36887, 0x46887ada, 0x87f5961f, 0x1353983d, 0x670574e8, 0x5a63617d, 0x7d16a1e3, 0x1d3a83f8, 0x806559e1, 0xd88019d6, 0xc4fa2086, 0x61fb4b72, 0x369884d8, 0x886dae1e, 0x5f208c64, 0x22c64889, 0x564ec13a, 0x7c199688, 0x6d692566, 0x3c6b88d1, 0xa89159e2, 0x516e24a5, 0xe25c6b89, 0x83f89959, 0x5a41553c, 0x17626857, 0x2785f89c, 0x4967e19e, 0xa2dae283, 0x9e294668, 0xa56b8a75, 0x55a611e2, 0xd1562a85, 0x62bc658a, 0x12588c09, 0x8a099225, 0x1ea2c476, 0x2d57a8b3, 0x2588e096, 0xa299a259])
set_option maxRecDepth 10000 in
def packedNum_222 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa2cc6a8, 0x40258b55, 0x48984962, 0xe9b22925, 0xa2da7c8a, 0xc718b89f, 0x8b31e62e, 0x9596b056, 0x2f5675b0, 0x458bf59e, 0xb01556b8, 0x76300575, 0x18678c21, 0x78c559da, 0x61516c84, 0x6320558c, 0x258cb15, 0x8be4962f, 0x9fa3327c, 0x3413f8ce, 0x4e4f413a, 0xf60fd3e2, 0xa349334, 0xe03d8d49, 0xe5ba1593, 0x9593ea4, 0xa35c5b5c, 0xa5a8d890, 0x8dd16e36, 0xf637d67, 0x3f04d4fa, 0x5a5bc15d, 0xe316a383, 0x153f83f8, 0x555be1, 0xd8e415d7, 0x817e3985, 0xe3ab518e, 0x3598ecd4, 0x8eed6e38, 0x49635825, 0x3c2448dc, 0x4e8e0932, 0xe29723ca, 0x3a379258, 0x10565021, 0x65049397, 0x516d7225, 0xa3da428f, 0xc5b8f896, 0x5040f63e, 0xd6971857, 0x4183f8fc, 0x495c8155, 0xfcd663fb, 0x963d0258, 0x2448fa4, 0xe8fc9324, 0xe99240a4, 0x8f78168f, 0x94f50a13, 0x86e5bdd2, 0x18d4334e, 0x41c63905])
set_option maxRecDepth 10000 in
def packedNum_223 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x353e005e, 0xc0f6420, 0xfe4283f5, 0x313f90c4, 0x1872575d, 0xd8643b5, 0x4f881791, 0x8449040d, 0x91411644, 0xd1241935, 0x43b74910, 0x17917192, 0xe6058f90, 0x1d730463, 0x296778a5, 0x750d1761, 0xb19e4646, 0x4fa01791, 0x7d91817, 0x79051647, 0x5f64695d, 0x4837091e, 0x70923582, 0xea05e495, 0x16498443, 0x38579281, 0x679255d7, 0x35964945, 0x94503e92, 0x5652213, 0x69419974, 0x55dd394f, 0x13967794, 0x638745be, 0x2cdae4ab, 0xae4bc639, 0xcd679311, 0xc9355be4, 0x61d94503, 0x64d93d69, 0xb7293853, 0x93cdea4e, 0x9fa4fd7a, 0xfb016941, 0x35514110, 0xf24f6509, 0x36511453, 0x24729465, 0xa94b1da5, 0xf1fa5347, 0xa5457694, 0x6729535e, 0x9579fa55, 0x1ae56463, 0x5756795b, 0x3d95f5be, 0x60136510, 0xea58b729, 0x9d7a964d, 0x59699fa5, 0xa0d0fb81, 0xa5b03596, 0x3a96e0d, 0x3f20f65c])
set_option maxRecDepth 10000 in
def packedNum_224 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1364d845, 0xe6b5c946, 0x5e972d75, 0x751c9e73, 0xea5dc769, 0xec7e9791, 0xa97d5da5, 0x19ca5fd7, 0x660e7e98, 0x92598409, 0x8a099261, 0x1ea62476, 0x6357a98b, 0x2598e096, 0x931ea641, 0x5e6557a9, 0x58343f40, 0x79980d66, 0x655d7485, 0x24935679, 0x3599a0d, 0x93a11667, 0x4d65204d, 0x5894599e, 0x64974536, 0xa2d9a683, 0xbe694749, 0x413f6ee4, 0x18b08cdd, 0xa0f669b5, 0x66a07d94, 0x97d9764f, 0x9888c66a, 0x5b269360, 0xbc12f9ad, 0x4375253d, 0x10d3a2ca, 0x166b8359, 0x304d93c1, 0x59b04d65, 0x85365914, 0x66ca3897, 0xa4998a90, 0x9b4d7264, 0x1f26db5e, 0xfd8179b9, 0x555d411c, 0x9851e6e8, 0xf66f4657, 0xf86594e0, 0x597a4f66, 0x8de27016, 0x270c789b, 0x8359c40d, 0x92e11671, 0x4d54684d, 0x561459c8, 0x64738536, 0xa2d9a683, 0x5e69c749, 0x403f3f80, 0xd97c4fe5, 0xa05e72b6, 0xd1682f3f])
set_option maxRecDepth 10000 in
def packedNum_225 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x84f93e11, 0x6f24be54, 0x53e59947, 0x6324397e, 0x6d99492e, 0x3011670c, 0x754704d9, 0x69455321, 0xd73a5365, 0x4945d515, 0xcff0178b, 0x13f9540f, 0x9ccd5660, 0xf64c835, 0x7387d51e, 0x3d95c4d6, 0xd05f5cf1, 0xb274a709, 0xd4709bcd, 0x79b71c66, 0xdcff81, 0xe5583f94, 0x93f9684d, 0x9acd9660, 0xf64d035, 0x75855520, 0x3d95e4d5, 0xa2555cf9, 0x5a750377, 0x8174000, 0xf9d609d0, 0x60fe7602, 0xdf484775, 0x85783013, 0x6a48ce16, 0x90e76a3f, 0x77a479dc, 0x4f9e092e, 0x6a95e78a, 0x2e44b434, 0x94579c4d, 0x69e716e7, 0x61390101, 0x97985652, 0x86664017, 0x75853d1a, 0x57df5157, 0x7a353832, 0x5a5ecd5a, 0xecd6e7ab, 0x6e454539, 0xb8259c71, 0xf9f00de7, 0x615e7c83, 0xa0d05f7d, 0xa5e9f495, 0x9f8d4e7d, 0xd6e7eb57, 0x7fb5f9fc, 0x6640605a, 0x421b97a0, 0x16801356, 0x94d4085, 0xea04d9a8])
set_option maxRecDepth 10000 in
def packedNum_226 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf19a81b6, 0x28246a5e, 0x1574680d, 0x83657df6, 0xd6a82b56, 0x7245ba0c, 0x34a0f59e, 0xd67b8, 0x3502045a, 0x6966a101, 0x6a12d99f, 0x51a9f946, 0xd03017a1, 0x8475340f, 0x5ec1557a, 0x17685857, 0x8685fa18, 0x4575a4fe, 0xe051df71, 0x5e0f14d7, 0x795fa1c5, 0x9916d068, 0x2d2e6834, 0xe443519a, 0x34a20d4, 0xa040d67d, 0x19682838, 0x8886d5ee, 0x55a124d6, 0x3e575f79, 0xb5f91658, 0xd834a245, 0x5a060d67, 0x85568985, 0x1f8965a2, 0xb6c924d5, 0x9e40d28a, 0x5f683935, 0x8bb7ca2c, 0x559e60d2, 0x32d528c1, 0x7dfb037a, 0xdb5fa341, 0x640e05a8, 0xe51d7c84, 0xd7ec6d7e, 0x8475f40d, 0x41005d7d, 0x13d04817, 0x8e94fa38, 0x4541405e, 0xfa1757e0, 0x5dfc1455, 0xf35a7f65, 0x441605e8, 0xe0d51a03, 0xd7f057a3, 0x3567f855, 0x41805e49, 0x4bd1702f, 0x8ab546f4, 0x4641a05a, 0xfc51d7f8, 0x561014f7])
set_option maxRecDepth 10000 in
def packedNum_227 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4676031, 0x741c05e9, 0x21958004, 0x69086760, 0x947a441b, 0xa4659dff, 0x5f690155, 0x8cd7ca48, 0x64a4a516, 0x5c0be8bc, 0xee930377, 0x7816a4e8, 0xf5360f90, 0xcd25d793, 0xd4e02f53, 0xb41a508c, 0x53a0fe94, 0x5d08017, 0x9503f422, 0x17a564fe, 0x3c0f5090, 0x354f84d5, 0x98177605, 0xea591b10, 0x41195003, 0xdc313760, 0x1477624f, 0x91cd1e01, 0xd8673b4b, 0x47b47544, 0x539d0d2e, 0x48d7e8b3, 0xfa96b69a, 0x727c7644, 0x976ad869, 0xdc697b6, 0xe98b7da6, 0x8475420f, 0x9d2d2d81, 0x4de99127, 0xd993f70e, 0x3fa668dd, 0x6ad869a2, 0x3a9b125a, 0xc471a6e9, 0xf71049e9, 0xc5b5da12, 0x69ca61a5, 0x17a749b, 0x45e0bd0a, 0xde9d835, 0x5103da78, 0x4fa7a0fd, 0x815d518, 0xddbe12f6, 0xf93fa7c4, 0x776e53e9, 0x8ce0195, 0xea0a3ba8, 0x3568ba90, 0xa20d5e49, 0x16a48456, 0x6dc5b9b5, 0x3da844d6])
set_option maxRecDepth 10000 in
def packedNum_228 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x605f5da9, 0xc69aa70a, 0xca7ca709, 0xda865969, 0x49f29897, 0xa4467ca7, 0x3e42a05, 0x7164dd52, 0xd25dc13f, 0xa234154a, 0x6fa30d8e, 0x2c05e92b, 0xf6a28354, 0x303f54a0, 0xf54c13ea, 0x253ea393, 0x5dd13f77, 0x454910d8, 0x42e05a96, 0xd45dd93f, 0xa4b51a90, 0x5a43005e, 0x96d6aa50, 0x1aa636aa, 0x724aa9a9, 0x1a9ed42a, 0x453aa835, 0xaa6846a9, 0x56a9613, 0xa9813aa7, 0x162a8b4e, 0xa9b51aa5, 0x66a96d66, 0xab5aaaa5, 0xd6ab022a, 0x7249aae8, 0xeab0946a, 0xc51aacb6, 0xaab844aa, 0x462aa613, 0xab71baad, 0x1f2ad460, 0xadb50ab9, 0x3eab2112, 0xbad82aa0, 0xfaaf361a, 0xfb49aaa0, 0x6ac012aa, 0x49bab0a4, 0x6b1b61ac, 0x465a98da, 0xac91b6aa, 0x986b2a41, 0xb3c60acc, 0x61ad0986, 0xc04fab4a, 0xc2b5361a, 0x6370ad75, 0xcadb5f2b, 0xe0fab757, 0xab184ead, 0x136acc15, 0xad255ab8, 0xd5ab515a])
set_option maxRecDepth 10000 in
def packedNum_229 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb635aae2, 0x7cad01f2, 0xc80faa8d, 0x46b6b49a, 0x504ead8d, 0x6ac019aa, 0x60f2b086, 0x2b9034a9, 0x74a980f, 0xae6192aa, 0x112ab046, 0xba06caae, 0x3caead42, 0xed182a70, 0x32bb83ea, 0x804ea9e1, 0x6ab015aa, 0xb15ab286, 0xabb45aae, 0xc6eaf118, 0xaf40d2bc, 0x182bdb54, 0xbe07caf1, 0x70afb1f2, 0xfe192bf5, 0xa2bcb50a, 0xc844b015, 0x9b02d06a, 0x6112c134, 0x2c0964b0, 0x44b0459, 0xb0a152c2, 0x162c3154, 0xc417cb0f, 0x54b131c2, 0x16552c50, 0x92c6349b, 0x6b7cb191, 0xb1cd42c, 0xd15ac7c6, 0xac7c5ab1, 0xc6eb2118, 0xb24db2c8, 0x1f2c8460, 0xca570b27, 0x68b22d42, 0x2c1b2cad, 0xf2cb844b, 0xcd7cb301, 0x2b34192c, 0x811ac194, 0x2cb14aae, 0x84cb3613, 0xaecd72cd, 0xd2c1164, 0xc7b5cb38, 0x4eb18d92, 0xf415ab90, 0x6ac2142a, 0xeb5ab2e5, 0x4b3c4e2c, 0x6552cf04, 0xabe046af, 0x85eb3052])
set_option maxRecDepth 10000 in
def packedNum_230 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb4057acf, 0x97ad0a52, 0xae054b44, 0x54afa552, 0x32962c9a, 0x2abf846b, 0x2932b345, 0x2b4613ac, 0x4172d224, 0x2c3a50aa, 0x132b1294, 0xae60fac5, 0xd9ad2b51, 0xd3015b4c, 0x61b4ed86, 0x4e056d42, 0x5ad4936b, 0x5256b505, 0xb571aad, 0x91c2d5b5, 0x2d6b5cb5, 0x250b5897, 0xb5edc2d7, 0x11ed8570, 0xd8a4bb5e, 0x62b64d2a, 0x680fad9b, 0x6ad7066b, 0xb462b6b1, 0xb641b2d, 0xe0d2dac6, 0x2d986cb5, 0x460b6edb, 0xb70d52db, 0x5f2dcb70, 0xddb56b75, 0x58b72d6a, 0x73182dd4, 0x72de034b, 0xeb60b6ad, 0xb7cda2d, 0x6052dfb5, 0x2a6014a9, 0x350a9a05, 0xa9c052e0, 0xd2e0c60, 0xe1354b5e, 0x60b86db2, 0x8ad42e24, 0x52e3568b, 0x3836a9e0, 0xeb7a15ae, 0x115adf86, 0xae0c5ab8, 0xc6eb8918, 0xaa0052e2, 0xd52e4034, 0xe5364b92, 0x70b97192, 0x9adf2e65, 0xa2e7356b, 0x8568b9ed, 0x8ba2d92e, 0x6d5ae946])
set_option maxRecDepth 10000 in
def packedNum_231 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xadf056ba, 0x45ab9f15, 0xba8d5ae9, 0xd52eac56, 0xeaa4cbac, 0x6cbac952, 0xb0d5aeba, 0x92ecb56b, 0xd26cbb00, 0xbb61f2e, 0xa99aee27, 0x6ee834bb, 0x14db8451, 0xbbc96ae5, 0x5aa8816, 0xeda46aa4, 0x70bb8d5a, 0xc0986efb, 0x76b4855b, 0xa55bc01, 0x8bc4976f, 0x8dc2f1e7, 0x2f2c70bc, 0xc70bcd16, 0xaa6052f1, 0x1c2aa014, 0xaa814bcf, 0x14aae052, 0x7a132ac0, 0x52e0c68b, 0x4466ab20, 0x8bd31aaf, 0x55f2f434, 0x2f4c58bd, 0x470bd6df, 0xbd9182f6, 0xd92f6b59, 0xdf04cbdc, 0x61ba51a2, 0xe0d46f7b, 0x92f8d6ab, 0x8824be00, 0x4be4952f, 0x8d46f9a5, 0x6faa44be, 0xc60becd4, 0xbf0d46fb, 0x912fb024, 0xfba5cbf2, 0x46ab405a, 0xf6112fd0, 0x5afe45cb, 0xe56eab60, 0xcbf6d46f, 0x5182fea6, 0x2ff45dbf, 0x16bfa0d, 0xb26516ae, 0x182f514d, 0xae816bf9, 0x3fbfe4de, 0xbc05b001, 0x36f2145a, 0xf816bce5])
set_option maxRecDepth 10000 in
def packedNum_232 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4c020daa, 0x71c30135, 0x302466c0, 0x34c0b19, 0xc0cda302, 0xd6303c68, 0x3c58c0c, 0x34c0cda7, 0x120d3040, 0x2705034c, 0x5a54c14d, 0x4c1815b0, 0xa0db0583, 0x307370c1, 0x856c1f5f, 0xc20d5aef, 0x1630735a, 0x7460c1f, 0x14ac2053, 0xc6052b10, 0x52b2014a, 0x7044aca0, 0xcc22dc2d, 0x71c30937, 0x2b3014c2, 0x864b5e0d, 0xc28d52b4, 0xdb308b60, 0x9c60c2a, 0x36ace053, 0x2c11ad80, 0x2708b41c, 0xc356c2ed, 0x1ad00530, 0x51b70cb6, 0x30dd70c3, 0x45dc395f, 0xc320930e, 0x9b30d024, 0xec7cc38, 0x5dc3d5f3, 0x3a9530f4, 0xc30f26cc, 0xfa5cc3f1, 0x1ad605b0, 0x29c31036, 0xb1157cc4, 0x836ad805, 0xc48d5711, 0xd9310844, 0x10044c4a, 0x16c4ad93, 0x440dab68, 0x96b7016c, 0x382dc4c0, 0xdae00d71, 0x295b1403, 0xb1525ac5, 0xb5abc2d5, 0xc4c0d315, 0x52b8044, 0x13844ade, 0x16c3e973, 0x28516b88])
set_option maxRecDepth 10000 in
def packedNum_233 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7b12b49c, 0x4834c491, 0x8bc21931, 0x41131235, 0x712464c5, 0x84cc58d5, 0xb89182df, 0x1a31605c, 0x16c58c5b, 0x5cc5cd5b, 0x5f1c317b, 0xc317c5ac, 0x8b59c611, 0xdc64d3f1, 0x97319c5, 0xf1a243c6, 0x35ac6a92, 0xc6f1c31b, 0x9c31c370, 0x1c27cc6e, 0x24c73163, 0x769531d0, 0x4f1e26cc, 0xf35bc7ad, 0xfc7f15f1, 0x318b2045, 0x321034c8, 0xb64c7a11, 0xc8317321, 0xd31f044, 0x20034c7e, 0x26c89177, 0x7415b228, 0x6b13a31c, 0x9014c84d, 0x8c76552b, 0x211721b5, 0x32317cc7, 0x17cc8edf, 0xc909c323, 0x9f324a7c, 0x23a70c90, 0x14c929f3, 0x951f2b98, 0x42ba014c, 0xa815c96d, 0x2c96176b, 0xb5c32656, 0x327044c9, 0xc54c98d8, 0xc9f1b326, 0xd328460, 0x26b54ca2, 0x50ca5183, 0xa95a329b, 0x16bb015c, 0x84dca01, 0xeca518ae, 0xb5bb29c6, 0x32b46cca, 0x85ccab14, 0xaee052e3, 0xd2da054, 0x2c35ccae])
set_option maxRecDepth 10000 in
def packedNum_234 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7ccb31d3, 0xb2d832d0, 0xf32dc60c, 0xeb5ccb95, 0x8cbd1f32, 0xf1c32f37, 0x2bc015cb, 0x845cc011, 0xcc411b30, 0x1373184a, 0x32146b88, 0x6dcb6d97, 0xcb1572fb, 0x6b33456c, 0x3c5dca51, 0x4cd01133, 0x317334c6, 0x6bc815c8, 0xb55cd415, 0xcd915735, 0x1c320d6e, 0x2ac58cdb, 0x34ca5183, 0xdedb3370, 0x1338578c, 0x9454ce21, 0x8ce61533, 0xdf32c45, 0xb2ec58ce, 0x834ce95a, 0xcecd533a, 0x19320c6c, 0x37d68cef, 0x54cf15e3, 0xf2d233a0, 0xf337c54c, 0xd026cf15, 0x1c740fb3, 0x89673da5, 0x730350cf, 0xb52cd0d4, 0xc84d6738, 0x533ab5e, 0x3eb60af4, 0x24cc3183, 0xfe9533f0, 0x934025cc, 0x126cd029, 0x4cc51834, 0x6d52d783, 0x34236cd0, 0x24cc718, 0xd0a9533f, 0x5732460, 0x1d93eaf6, 0x41d0c57b, 0xe4d0b34b, 0x3b21b49c, 0xf834cecd, 0x4d060e33, 0xb1434293, 0x333350cc, 0xb54d000d, 0xccf18326])
set_option maxRecDepth 10000 in
def packedNum_235 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xdb340834, 0x1e13ecde, 0x38d040d3, 0xe1bb420, 0x56be014d, 0x9845afa0, 0x5c94136c, 0xe0d2bf01, 0x326b54b5, 0xc60cdedb, 0xd1011320, 0xd42bf814, 0x36350cd4, 0x54b00057, 0xdb18326b, 0x4744b4bc, 0xb351ce69, 0x4cb11830, 0x60db4503, 0x346034d1, 0xc60cdedb, 0xcf31b32e, 0xd9346834, 0x47834d1c, 0x49d1cd93, 0x1ed27482, 0x5348b58d, 0x9a64d249, 0x4b900d34, 0xad934a35, 0x349034d2, 0x349d280e, 0xd2d17b47, 0xe349834, 0x4bb70d2a, 0x64d30d57, 0x32d934cb, 0x6b4d261d, 0xcb49d36d, 0x8d3117b4, 0x11934c35, 0x34e368d3, 0x236d3b1a, 0xd3e8eb4f, 0x1374e845, 0x50369ba4, 0x66d429c3, 0x46dab513, 0x635246ad, 0x2458d46d, 0x9d4ad875, 0xd16751b6, 0x753574d4, 0x56ed4f17, 0xd4495354, 0x99354a7c, 0x52264d46, 0x4fd4a993, 0x57177553, 0x6b56256d, 0x6a42d5a9, 0xdd5a9035, 0xed675734, 0x35734dd5])
set_option maxRecDepth 10000 in
def packedNum_236 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x460d5d1a, 0xd60d7357, 0x96b58a56, 0x59242d64, 0x44d64903, 0x68d23598, 0xd35ac64d, 0xb034b380, 0xed660975, 0xc9935ba3, 0x75c34cd6, 0xd78d6a4d, 0xc9a5175c, 0xd2f27047, 0xff45ad74, 0x5cd76dc2, 0x78d33283, 0x72cd814d, 0xeb7cb82d, 0x4d7cdf35, 0xd35fb6, 0x360b4cd8, 0xb70d84d9, 0xd880d361, 0xd9362b4c, 0x6334cd84, 0x66d8ed8b, 0x92dab643, 0x9b6536ed, 0x646ad971, 0xed9b58b6, 0xe9736756, 0x2ce034d9, 0x844da0d7, 0xda012367, 0x11368834, 0x21b64d8e, 0x34ca5173, 0xa4df3640, 0xd364844d, 0x9b4cd940, 0x4da6d932, 0x8df36583, 0x366044da, 0xb5cd9a0d, 0xdacd936a, 0xd36bc64, 0x2ab5cd9c, 0x7cd44953, 0x469936c2, 0x1352264d, 0x8847db29, 0x5db492f2, 0x20f76203, 0x711a31da, 0x93dd844d, 0xdb714b21, 0x1e36e36c, 0x6db55dbb, 0x35db8d93, 0x840f7600, 0xe715231c, 0xb93ddbc8, 0x6c8a13b6])
set_option maxRecDepth 10000 in
def packedNum_237 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x90b3d05, 0xb6fa5aae, 0xb5adc0d0, 0xc4e90b70, 0xd0b3e25a, 0x7135ac50, 0x25dc6093, 0x628fb720, 0xcb72a4eb, 0x3350bc28, 0xddced477, 0x96d8c5, 0x73e02ddd, 0x3ddbe0d, 0xc5490b71, 0xd2715b42, 0x7506ddd2, 0x45dd6987, 0xda927760, 0x3377134d, 0xe816bfcd, 0xedb40dac, 0xe0baef04, 0xb3f056dd, 0x35ad02d5, 0xb3c93378, 0x11777834, 0x4984dcfe, 0x5dd02157, 0xe4907788, 0x4779a49d, 0xa845de89, 0x9d001577, 0xe9677b24, 0x37c024de, 0x364de88d, 0xbfa9b379, 0x8d37cc60, 0x79b64dec, 0x54deedb3, 0xf4d6305a, 0x137db68d, 0xd464b621, 0x5df71b37, 0xa5374194, 0x342954d2, 0x44df8d6, 0xdf919378, 0x1b37d46c, 0x43144df9, 0x34db7163, 0xea0d3788, 0xd37ec50d, 0x6034dd40, 0x6dfb1437, 0xcd574383, 0x6cf816df, 0x14ddfe51, 0xb40056d1, 0x13780045, 0xff35ab44, 0x70e021f2, 0x4d03363, 0x5b81a41e])
set_option maxRecDepth 10000 in
def packedNum_238 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2035b460, 0xee0a8db8, 0x9872312, 0x383269c9, 0xc70e0c9f, 0xe111f383, 0xde383c78, 0x8484ce10, 0x70e14533, 0x191c385b, 0x3785a45e, 0x6c70e189, 0x5e1a9738, 0x4b78712, 0xb87955c9, 0xb5cbfcd6, 0xe2009383, 0x97388924, 0x8727ce1a, 0x62e1e9f3, 0x51bb7ec, 0x7389034e, 0x2816e26d, 0xe28902d, 0x8d1b8ab5, 0x38ab4ae2, 0xb58e2cd8, 0xe2e0fb8a, 0x9838b04c, 0x8cb60e30, 0x50e34913, 0x32d438c2, 0xe78c231e, 0xe25ce368, 0xe341138, 0xa1738ea4, 0x38a84ce3, 0x854e3c11, 0xe409438f, 0x9038f350, 0x8aa4ce3e, 0x50e42d83, 0x44d2390b, 0x5390844e, 0xa814e280, 0x4e421138, 0xe0538b01, 0x38c014e2, 0x844e3205, 0xe3405390, 0x1138d814, 0x91a38e42, 0x14e42d33, 0x481138e8, 0x4392250e, 0x2844e4ad, 0x4e4cd939, 0xedb39303, 0x394044e4, 0xb64e5211, 0xe5411393, 0x95795836, 0x9525de50, 0x34e3c053])
set_option maxRecDepth 10000 in
def packedNum_239 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5ad73960, 0xd390844e, 0x6844e580, 0xce3e0539, 0x2d739705, 0x397834e4, 0xb50e6054, 0xe600d395, 0x5398a4c, 0x96350e40, 0x50e5ad43, 0x5ed7394b, 0x9392b4ce, 0x9b40e640, 0xe680939, 0x895399b4, 0x399844e6])
set_option maxRecDepth 10000 in
def packedNum_240 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_202, packedNum_203, packedNum_204, packedNum_205, packedNum_206, packedNum_207, packedNum_208, packedNum_209, packedNum_210, packedNum_211, packedNum_212, packedNum_213, packedNum_214, packedNum_215, packedNum_216, packedNum_217, packedNum_218, packedNum_219, packedNum_220, packedNum_221, packedNum_222, packedNum_223, packedNum_224, packedNum_225, packedNum_226, packedNum_227, packedNum_228, packedNum_229, packedNum_230, packedNum_231, packedNum_232, packedNum_233, packedNum_234, packedNum_235, packedNum_236, packedNum_237, packedNum_238, packedNum_239])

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

def m_322 : Nat := packedNum_12
def s_322 : List Nat := [packedNum_13, packedNum_14, packedNum_15]
def g_322 : Nat := packedNum_16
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
def m_383 : Nat := packedNum_17
def s_383 : List Nat := [packedNum_18, packedNum_19, packedNum_20, packedNum_21]
def g_383 : Nat := packedNum_22
def bds_383 : List (Nat × List Nat × Nat × Nat) := [(m_322, s_322, 4, g_322)]
theorem kn_383 : KnownBin bds_383 := by
  intro b hb; simp only [bds_383, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_322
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
def m_321 : Nat := packedNum_23
def s_321 : List Nat := [packedNum_24, packedNum_25, packedNum_26]
def g_321 : Nat := packedNum_27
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
def m_382 : Nat := packedNum_28
def s_382 : List Nat := [packedNum_29, packedNum_30, packedNum_31, packedNum_23]
def g_382 : Nat := packedNum_32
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
def m_379 : Nat := packedNum_33
def s_379 : List Nat := [packedNum_34, packedNum_35, packedNum_36, packedNum_21]
def g_379 : Nat := packedNum_37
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
def m_378 : Nat := packedNum_38
def s_378 : List Nat := [packedNum_39, packedNum_40, packedNum_41, packedNum_12]
def g_378 : Nat := packedNum_42
def bds_378 : List (Nat × List Nat × Nat × Nat) := [(m_322, s_322, 4, g_322)]
theorem kn_378 : KnownBin bds_378 := by
  intro b hb; simp only [bds_378, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_322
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
def m_314 : Nat := packedNum_31
def s_314 : List Nat := [packedNum_43, packedNum_44, packedNum_26]
def g_314 : Nat := packedNum_45
def bds_314 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_314 : KnownBin bds_314 := by intro b hb; simp [bds_314] at hb
theorem sub_314 : ∀ b ∈ bds_314, m_314 &&& b.1 = b.1 := by intro b hb; simp [bds_314] at hb
theorem gl_314 : ∀ b ∈ bds_314, canon b.1 g_314 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_314] at hb
set_option maxRecDepth 10000 in
def f_314 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_314 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_314 : dagCheckRootsF m_314 g_314 bds_314 (dagRefF 1 (dagTraceF m_314 s_314 3 f_314) l_314 0) s_314 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_0 : treeBlockF 0 1 (dagCheckNodeF m_314 g_314 bds_314 1 (dagTraceF m_314 s_314 3 f_314) l_314) = true := by decide +kernel
theorem nc_314 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_314 g_314 bds_314 1 (dagTraceF m_314 s_314 3 f_314) l_314) k = true := (fun _ h1 h2 => treeBlockF_at nb_314_0 h1 h2)
theorem lb_314 : LowerBin m_314 s_314 g_314 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_314 sub_314 gl_314 rc_314 nc_314
def m_375 : Nat := packedNum_46
def s_375 : List Nat := [packedNum_47, packedNum_48, packedNum_36, packedNum_20]
def g_375 : Nat := packedNum_49
def bds_375 : List (Nat × List Nat × Nat × Nat) := [(m_314, s_314, 4, g_314)]
theorem kn_375 : KnownBin bds_375 := by
  intro b hb; simp only [bds_375, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_314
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
def m_256 : Nat := packedNum_50
def s_256 : List Nat := [packedNum_51, packedNum_52, packedNum_53]
def g_256 : Nat := packedNum_54
def bds_256 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_256 : KnownBin bds_256 := by intro b hb; simp [bds_256] at hb
theorem sub_256 : ∀ b ∈ bds_256, m_256 &&& b.1 = b.1 := by intro b hb; simp [bds_256] at hb
theorem gl_256 : ∀ b ∈ bds_256, canon b.1 g_256 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_256] at hb
set_option maxRecDepth 10000 in
def f_256 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_256 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_256 : dagCheckRootsF m_256 g_256 bds_256 (dagRefF 1 (dagTraceF m_256 s_256 3 f_256) l_256 0) s_256 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_256_0 : treeBlockF 0 1 (dagCheckNodeF m_256 g_256 bds_256 1 (dagTraceF m_256 s_256 3 f_256) l_256) = true := by decide +kernel
theorem nc_256 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_256 g_256 bds_256 1 (dagTraceF m_256 s_256 3 f_256) l_256) k = true := (fun _ h1 h2 => treeBlockF_at nb_256_0 h1 h2)
theorem lb_256 : LowerBin m_256 s_256 g_256 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_256 sub_256 gl_256 rc_256 nc_256
def m_370 : Nat := packedNum_55
def s_370 : List Nat := [packedNum_50, packedNum_56, packedNum_57, packedNum_58]
def g_370 : Nat := packedNum_54
def bds_370 : List (Nat × List Nat × Nat × Nat) := [(m_256, s_256, 4, g_256)]
theorem kn_370 : KnownBin bds_370 := by
  intro b hb; simp only [bds_370, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_256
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
def m_367 : Nat := packedNum_59
def s_367 : List Nat := [packedNum_60, packedNum_47, packedNum_34, packedNum_18]
def g_367 : Nat := packedNum_61
def bds_367 : List (Nat × List Nat × Nat × Nat) := [(m_256, s_256, 4, g_256)]
theorem kn_367 : KnownBin bds_367 := by
  intro b hb; simp only [bds_367, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_256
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
def m_396 : Nat := packedNum_5
def s_396 : List Nat := [packedNum_59, packedNum_62, packedNum_46, packedNum_33, packedNum_17]
def g_396 : Nat := packedNum_63
def bds_396 : List (Nat × List Nat × Nat × Nat) := [(m_383, s_383, 5, g_383), (m_382, s_382, 5, g_382), (m_379, s_379, 5, g_379), (m_378, s_378, 5, g_378), (m_375, s_375, 5, g_375), (m_370, s_370, 5, g_370), (m_367, s_367, 5, g_367), (m_256, s_256, 4, g_256)]
theorem kn_396 : KnownBin bds_396 := by
  intro b hb; simp only [bds_396, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_383
  · exact lb_382
  · exact lb_379
  · exact lb_378
  · exact lb_375
  · exact lb_370
  · exact lb_367
  · exact lb_256
theorem sub_396 : ∀ b ∈ bds_396, m_396 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_396, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_396 : ∀ b ∈ bds_396, canon b.1 g_396 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_396, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_396 : Nat → Nat × Nat := unpackForestF packedNum_64 1 10
set_option maxRecDepth 10000 in
def l_396 : Nat → Nat → Option Nat := unpackLinksF 0xcc61 packedNum_65 4 2 10 2 3
set_option maxHeartbeats 0 in
theorem rc_396 : dagCheckRootsF m_396 g_396 bds_396 (dagRefF 3 (dagTraceF m_396 s_396 7 f_396) l_396 0) s_396 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_396_0 : treeBlockF 0 3 (dagCheckNodeF m_396 g_396 bds_396 3 (dagTraceF m_396 s_396 7 f_396) l_396) = true := by decide +kernel
theorem nc_396 : ∀ k, 0 ≤ k → k < 3 → (dagCheckNodeF m_396 g_396 bds_396 3 (dagTraceF m_396 s_396 7 f_396) l_396) k = true := (fun _ h1 h2 => treeBlockF_at nb_396_0 h1 h2)
theorem lb_396 : LowerBin m_396 s_396 g_396 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_396 sub_396 gl_396 rc_396 nc_396
def m_344 : Nat := packedNum_66
def s_344 : List Nat := [packedNum_67, packedNum_68, packedNum_69, 0xcc00cc]
def g_344 : Nat := packedNum_70
def bds_344 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_344 : KnownBin bds_344 := by intro b hb; simp [bds_344] at hb
theorem sub_344 : ∀ b ∈ bds_344, m_344 &&& b.1 = b.1 := by intro b hb; simp [bds_344] at hb
theorem gl_344 : ∀ b ∈ bds_344, canon b.1 g_344 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_344] at hb
set_option maxRecDepth 10000 in
def f_344 : Nat → Nat × Nat := unpackForestF packedNum_71 5 10
set_option maxRecDepth 10000 in
def l_344 : Nat → Nat → Option Nat := unpackLinksF packedNum_72 packedNum_73 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_344 : dagCheckRootsF m_344 g_344 bds_344 (dagRefF 64 (dagTraceF m_344 s_344 5 f_344) l_344 0) s_344 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_344_0 : treeBlockF 0 32 (dagCheckNodeF m_344 g_344 bds_344 64 (dagTraceF m_344 s_344 5 f_344) l_344) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_344_1 : treeBlockF 32 64 (dagCheckNodeF m_344 g_344 bds_344 64 (dagTraceF m_344 s_344 5 f_344) l_344) = true := by decide +kernel
theorem nj_344_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_344 g_344 bds_344 64 (dagTraceF m_344 s_344 5 f_344) l_344) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_344_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_344_1 h1 h2)
theorem nc_344 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_344 g_344 bds_344 64 (dagTraceF m_344 s_344 5 f_344) l_344) k = true := nj_344_1
theorem lb_344 : LowerBin m_344 s_344 g_344 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_344 sub_344 gl_344 rc_344 nc_344
def m_363 : Nat := packedNum_74
def s_363 : List Nat := [packedNum_75, packedNum_76, packedNum_77, 0xff0000]
def g_363 : Nat := packedNum_78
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
def m_393 : Nat := packedNum_9
def s_393 : List Nat := [packedNum_79, packedNum_80, packedNum_81, packedNum_82, 0xff00ff]
def g_393 : Nat := packedNum_83
def bds_393 : List (Nat × List Nat × Nat × Nat) := [(m_344, s_344, 6, g_344), (m_379, s_379, 5, g_379), (m_363, s_363, 5, g_363), (m_321, s_321, 4, g_321)]
theorem kn_393 : KnownBin bds_393 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_344
  · exact lb_379
  · exact lb_363
  · exact lb_321
theorem sub_393 : ∀ b ∈ bds_393, m_393 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_393 : ∀ b ∈ bds_393, canon b.1 g_393 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_393 : Nat → Nat × Nat := unpackForestF packedNum_86 8 10
set_option maxRecDepth 10000 in
def l_393 : Nat → Nat → Option Nat := unpackLinksF packedNum_89 packedNum_93 14 5 11 8 6
set_option maxHeartbeats 0 in
theorem rc_393 : dagCheckRootsF m_393 g_393 bds_393 (dagRefF 161 (dagTraceF m_393 s_393 7 f_393) l_393 0) s_393 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_393_0 : treeBlockF 0 32 (dagCheckNodeF m_393 g_393 bds_393 161 (dagTraceF m_393 s_393 7 f_393) l_393) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_393_1 : treeBlockF 32 64 (dagCheckNodeF m_393 g_393 bds_393 161 (dagTraceF m_393 s_393 7 f_393) l_393) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_393_2 : treeBlockF 64 96 (dagCheckNodeF m_393 g_393 bds_393 161 (dagTraceF m_393 s_393 7 f_393) l_393) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_393_3 : treeBlockF 96 128 (dagCheckNodeF m_393 g_393 bds_393 161 (dagTraceF m_393 s_393 7 f_393) l_393) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_393_4 : treeBlockF 128 160 (dagCheckNodeF m_393 g_393 bds_393 161 (dagTraceF m_393 s_393 7 f_393) l_393) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_393_5 : treeBlockF 160 161 (dagCheckNodeF m_393 g_393 bds_393 161 (dagTraceF m_393 s_393 7 f_393) l_393) = true := by decide +kernel
theorem nj_393_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_393 g_393 bds_393 161 (dagTraceF m_393 s_393 7 f_393) l_393) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_393_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_393_1 h1 h2)
theorem nj_393_2 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_393 g_393 bds_393 161 (dagTraceF m_393 s_393 7 f_393) l_393) k = true := block_join nj_393_1 (fun _ h1 h2 => treeBlockF_at nb_393_2 h1 h2)
theorem nj_393_3 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_393 g_393 bds_393 161 (dagTraceF m_393 s_393 7 f_393) l_393) k = true := block_join nj_393_2 (fun _ h1 h2 => treeBlockF_at nb_393_3 h1 h2)
theorem nj_393_4 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_393 g_393 bds_393 161 (dagTraceF m_393 s_393 7 f_393) l_393) k = true := block_join nj_393_3 (fun _ h1 h2 => treeBlockF_at nb_393_4 h1 h2)
theorem nj_393_5 : ∀ k, 0 ≤ k → k < 161 → (dagCheckNodeF m_393 g_393 bds_393 161 (dagTraceF m_393 s_393 7 f_393) l_393) k = true := block_join nj_393_4 (fun _ h1 h2 => treeBlockF_at nb_393_5 h1 h2)
theorem nc_393 : ∀ k, 0 ≤ k → k < 161 → (dagCheckNodeF m_393 g_393 bds_393 161 (dagTraceF m_393 s_393 7 f_393) l_393) k = true := nj_393_5
theorem lb_393 : LowerBin m_393 s_393 g_393 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_393 sub_393 gl_393 rc_393 nc_393
def m_359 : Nat := packedNum_94
def s_359 : List Nat := [packedNum_95, packedNum_96, packedNum_77, 0xf0f0000]
def g_359 : Nat := packedNum_97
def bds_359 : List (Nat × List Nat × Nat × Nat) := [(m_314, s_314, 4, g_314)]
theorem kn_359 : KnownBin bds_359 := by
  intro b hb; simp only [bds_359, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_314
theorem sub_359 : ∀ b ∈ bds_359, m_359 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_359, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_359 : ∀ b ∈ bds_359, canon b.1 g_359 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_359, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_359 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_359 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_359 : dagCheckRootsF m_359 g_359 bds_359 (dagRefF 0 (dagTraceF m_359 s_359 4 f_359) l_359 0) s_359 4 = true := by decide +kernel
theorem nc_359 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_359 g_359 bds_359 0 (dagTraceF m_359 s_359 4 f_359) l_359) k = true := by omega
theorem lb_359 : LowerBin m_359 s_359 g_359 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_359 sub_359 gl_359 rc_359 nc_359
def m_384 : Nat := 0xffff0000
def s_384 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_384 : Nat := 0x13570000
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
def m_394 : Nat := packedNum_4
def s_394 : List Nat := [packedNum_98, packedNum_99, packedNum_94, packedNum_74, 0xffff0000]
def g_394 : Nat := packedNum_100
def bds_394 : List (Nat × List Nat × Nat × Nat) := [(m_382, s_382, 5, g_382), (m_363, s_363, 5, g_363), (m_359, s_359, 5, g_359), (m_384, s_384, 4, g_384), (m_314, s_314, 4, g_314), (m_321, s_321, 4, g_321)]
theorem kn_394 : KnownBin bds_394 := by
  intro b hb; simp only [bds_394, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_382
  · exact lb_363
  · exact lb_359
  · exact lb_384
  · exact lb_314
  · exact lb_321
theorem sub_394 : ∀ b ∈ bds_394, m_394 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_394, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_394 : ∀ b ∈ bds_394, canon b.1 g_394 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_394, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_394 : Nat → Nat × Nat := unpackForestF packedNum_103 7 11
set_option maxRecDepth 10000 in
def l_394 : Nat → Nat → Option Nat := unpackLinksF packedNum_106 packedNum_111 14 5 11 8 6
set_option maxHeartbeats 0 in
theorem rc_394 : dagCheckRootsF m_394 g_394 bds_394 (dagRefF 194 (dagTraceF m_394 s_394 7 f_394) l_394 0) s_394 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_394_0 : treeBlockF 0 32 (dagCheckNodeF m_394 g_394 bds_394 194 (dagTraceF m_394 s_394 7 f_394) l_394) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_394_1 : treeBlockF 32 64 (dagCheckNodeF m_394 g_394 bds_394 194 (dagTraceF m_394 s_394 7 f_394) l_394) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_394_2 : treeBlockF 64 96 (dagCheckNodeF m_394 g_394 bds_394 194 (dagTraceF m_394 s_394 7 f_394) l_394) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_394_3 : treeBlockF 96 128 (dagCheckNodeF m_394 g_394 bds_394 194 (dagTraceF m_394 s_394 7 f_394) l_394) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_394_4 : treeBlockF 128 160 (dagCheckNodeF m_394 g_394 bds_394 194 (dagTraceF m_394 s_394 7 f_394) l_394) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_394_5 : treeBlockF 160 192 (dagCheckNodeF m_394 g_394 bds_394 194 (dagTraceF m_394 s_394 7 f_394) l_394) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_394_6 : treeBlockF 192 194 (dagCheckNodeF m_394 g_394 bds_394 194 (dagTraceF m_394 s_394 7 f_394) l_394) = true := by decide +kernel
theorem nj_394_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_394 g_394 bds_394 194 (dagTraceF m_394 s_394 7 f_394) l_394) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_394_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_394_1 h1 h2)
theorem nj_394_2 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_394 g_394 bds_394 194 (dagTraceF m_394 s_394 7 f_394) l_394) k = true := block_join nj_394_1 (fun _ h1 h2 => treeBlockF_at nb_394_2 h1 h2)
theorem nj_394_3 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_394 g_394 bds_394 194 (dagTraceF m_394 s_394 7 f_394) l_394) k = true := block_join nj_394_2 (fun _ h1 h2 => treeBlockF_at nb_394_3 h1 h2)
theorem nj_394_4 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_394 g_394 bds_394 194 (dagTraceF m_394 s_394 7 f_394) l_394) k = true := block_join nj_394_3 (fun _ h1 h2 => treeBlockF_at nb_394_4 h1 h2)
theorem nj_394_5 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_394 g_394 bds_394 194 (dagTraceF m_394 s_394 7 f_394) l_394) k = true := block_join nj_394_4 (fun _ h1 h2 => treeBlockF_at nb_394_5 h1 h2)
theorem nj_394_6 : ∀ k, 0 ≤ k → k < 194 → (dagCheckNodeF m_394 g_394 bds_394 194 (dagTraceF m_394 s_394 7 f_394) l_394) k = true := block_join nj_394_5 (fun _ h1 h2 => treeBlockF_at nb_394_6 h1 h2)
theorem nc_394 : ∀ k, 0 ≤ k → k < 194 → (dagCheckNodeF m_394 g_394 bds_394 194 (dagTraceF m_394 s_394 7 f_394) l_394) k = true := nj_394_6
theorem lb_394 : LowerBin m_394 s_394 g_394 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_394 sub_394 gl_394 rc_394 nc_394
def m_388 : Nat := packedNum_1
def s_388 : List Nat := [packedNum_112, packedNum_113, packedNum_66, packedNum_114, 0xcccccccc]
def g_388 : Nat := packedNum_115
def bds_388 : List (Nat × List Nat × Nat × Nat) := [(m_344, s_344, 6, g_344)]
theorem kn_388 : KnownBin bds_388 := by
  intro b hb; simp only [bds_388, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_344
theorem sub_388 : ∀ b ∈ bds_388, m_388 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_388, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_388 : ∀ b ∈ bds_388, canon b.1 g_388 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_388, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_388 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_388 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_388 : dagCheckRootsF m_388 g_388 bds_388 (dagRefF 0 (dagTraceF m_388 s_388 6 f_388) l_388 0) s_388 6 = true := by decide +kernel
theorem nc_388 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_388 g_388 bds_388 0 (dagTraceF m_388 s_388 6 f_388) l_388) k = true := by omega
theorem lb_388 : LowerBin m_388 s_388 g_388 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_388 sub_388 gl_388 rc_388 nc_388
def m_364 : Nat := packedNum_116
def s_364 : List Nat := [packedNum_117, packedNum_118, packedNum_119, 0xff00]
def g_364 : Nat := packedNum_120
def bds_364 : List (Nat × List Nat × Nat × Nat) := [(m_322, s_322, 4, g_322)]
theorem kn_364 : KnownBin bds_364 := by
  intro b hb; simp only [bds_364, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_322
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
def m_290 : Nat := packedNum_41
def s_290 : List Nat := [packedNum_121, packedNum_122, packedNum_15]
def g_290 : Nat := packedNum_123
def bds_290 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_290 : KnownBin bds_290 := by intro b hb; simp [bds_290] at hb
theorem sub_290 : ∀ b ∈ bds_290, m_290 &&& b.1 = b.1 := by intro b hb; simp [bds_290] at hb
theorem gl_290 : ∀ b ∈ bds_290, canon b.1 g_290 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_290] at hb
set_option maxRecDepth 10000 in
def f_290 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_290 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_290 : dagCheckRootsF m_290 g_290 bds_290 (dagRefF 1 (dagTraceF m_290 s_290 3 f_290) l_290 0) s_290 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_290_0 : treeBlockF 0 1 (dagCheckNodeF m_290 g_290 bds_290 1 (dagTraceF m_290 s_290 3 f_290) l_290) = true := by decide +kernel
theorem nc_290 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_290 g_290 bds_290 1 (dagTraceF m_290 s_290 3 f_290) l_290) k = true := (fun _ h1 h2 => treeBlockF_at nb_290_0 h1 h2)
theorem lb_290 : LowerBin m_290 s_290 g_290 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_290 sub_290 gl_290 rc_290 nc_290
def m_347 : Nat := packedNum_124
def s_347 : List Nat := [packedNum_125, packedNum_126, packedNum_119, 0xf000f00]
def g_347 : Nat := packedNum_127
def bds_347 : List (Nat × List Nat × Nat × Nat) := [(m_290, s_290, 4, g_290)]
theorem kn_347 : KnownBin bds_347 := by
  intro b hb; simp only [bds_347, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_290
theorem sub_347 : ∀ b ∈ bds_347, m_347 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_347, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_347 : ∀ b ∈ bds_347, canon b.1 g_347 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_347, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_347 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_347 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_347 : dagCheckRootsF m_347 g_347 bds_347 (dagRefF 0 (dagTraceF m_347 s_347 4 f_347) l_347 0) s_347 4 = true := by decide +kernel
theorem nc_347 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_347 g_347 bds_347 0 (dagTraceF m_347 s_347 4 f_347) l_347) k = true := by omega
theorem lb_347 : LowerBin m_347 s_347 g_347 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_347 sub_347 gl_347 rc_347 nc_347
def m_207 : Nat := packedNum_128
def s_207 : List Nat := [packedNum_129, packedNum_130, 0xa000a00]
def g_207 : Nat := packedNum_131
def bds_207 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_207 : KnownBin bds_207 := by intro b hb; simp [bds_207] at hb
theorem sub_207 : ∀ b ∈ bds_207, m_207 &&& b.1 = b.1 := by intro b hb; simp [bds_207] at hb
theorem gl_207 : ∀ b ∈ bds_207, canon b.1 g_207 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_207] at hb
set_option maxRecDepth 10000 in
def f_207 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_207 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_207 : dagCheckRootsF m_207 g_207 bds_207 (dagRefF 1 (dagTraceF m_207 s_207 3 f_207) l_207 0) s_207 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_207_0 : treeBlockF 0 1 (dagCheckNodeF m_207 g_207 bds_207 1 (dagTraceF m_207 s_207 3 f_207) l_207) = true := by decide +kernel
theorem nc_207 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_207 g_207 bds_207 1 (dagTraceF m_207 s_207 3 f_207) l_207) k = true := (fun _ h1 h2 => treeBlockF_at nb_207_0 h1 h2)
theorem lb_207 : LowerBin m_207 s_207 g_207 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_207 sub_207 gl_207 rc_207 nc_207
def m_338 : Nat := packedNum_132
def s_338 : List Nat := [packedNum_133, packedNum_128, packedNum_134, 0xaa00aa00]
def g_338 : Nat := packedNum_131
def bds_338 : List (Nat × List Nat × Nat × Nat) := [(m_207, s_207, 4, g_207)]
theorem kn_338 : KnownBin bds_338 := by
  intro b hb; simp only [bds_338, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_207
theorem sub_338 : ∀ b ∈ bds_338, m_338 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_338, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_338 : ∀ b ∈ bds_338, canon b.1 g_338 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_338, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_338 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_338 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_338 : dagCheckRootsF m_338 g_338 bds_338 (dagRefF 0 (dagTraceF m_338 s_338 4 f_338) l_338 0) s_338 4 = true := by decide +kernel
theorem nc_338 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_338 g_338 bds_338 0 (dagTraceF m_338 s_338 4 f_338) l_338) k = true := by omega
theorem lb_338 : LowerBin m_338 s_338 g_338 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_338 sub_338 gl_338 rc_338 nc_338
def m_392 : Nat := packedNum_3
def s_392 : List Nat := [packedNum_135, packedNum_136, packedNum_124, packedNum_116, 0xff00ff00]
def g_392 : Nat := packedNum_137
def bds_392 : List (Nat × List Nat × Nat × Nat) := [(m_378, s_378, 5, g_378), (m_364, s_364, 5, g_364), (m_347, s_347, 5, g_347), (m_338, s_338, 5, g_338)]
theorem kn_392 : KnownBin bds_392 := by
  intro b hb; simp only [bds_392, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_378
  · exact lb_364
  · exact lb_347
  · exact lb_338
theorem sub_392 : ∀ b ∈ bds_392, m_392 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_392, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_392 : ∀ b ∈ bds_392, canon b.1 g_392 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_392, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_392 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxRecDepth 10000 in
def l_392 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x1f 2 1 5 1 2
set_option maxHeartbeats 0 in
theorem rc_392 : dagCheckRootsF m_392 g_392 bds_392 (dagRefF 1 (dagTraceF m_392 s_392 6 f_392) l_392 0) s_392 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_392_0 : treeBlockF 0 1 (dagCheckNodeF m_392 g_392 bds_392 1 (dagTraceF m_392 s_392 6 f_392) l_392) = true := by decide +kernel
theorem nc_392 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_392 g_392 bds_392 1 (dagTraceF m_392 s_392 6 f_392) l_392) k = true := (fun _ h1 h2 => treeBlockF_at nb_392_0 h1 h2)
theorem lb_392 : LowerBin m_392 s_392 g_392 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_392 sub_392 gl_392 rc_392 nc_392
def m_332 : Nat := packedNum_138
def s_332 : List Nat := [packedNum_139, packedNum_140, packedNum_141, 0xa0a0a0a]
def g_332 : Nat := packedNum_142
def bds_332 : List (Nat × List Nat × Nat × Nat) := [(m_207, s_207, 4, g_207)]
theorem kn_332 : KnownBin bds_332 := by
  intro b hb; simp only [bds_332, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_207
theorem sub_332 : ∀ b ∈ bds_332, m_332 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_332, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_332 : ∀ b ∈ bds_332, canon b.1 g_332 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_332, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_332 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_332 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_332 : dagCheckRootsF m_332 g_332 bds_332 (dagRefF 0 (dagTraceF m_332 s_332 4 f_332) l_332 0) s_332 4 = true := by decide +kernel
theorem nc_332 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_332 g_332 bds_332 0 (dagTraceF m_332 s_332 4 f_332) l_332) k = true := by omega
theorem lb_332 : LowerBin m_332 s_332 g_332 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_332 sub_332 gl_332 rc_332 nc_332
def m_391 : Nat := packedNum_8
def s_391 : List Nat := [packedNum_143, packedNum_144, packedNum_81, packedNum_145, 0xf0f0f0f]
def g_391 : Nat := packedNum_146
def bds_391 : List (Nat × List Nat × Nat × Nat) := [(m_375, s_375, 5, g_375), (m_359, s_359, 5, g_359), (m_347, s_347, 5, g_347), (m_332, s_332, 5, g_332)]
theorem kn_391 : KnownBin bds_391 := by
  intro b hb; simp only [bds_391, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_375
  · exact lb_359
  · exact lb_347
  · exact lb_332
theorem sub_391 : ∀ b ∈ bds_391, m_391 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_391, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_391 : ∀ b ∈ bds_391, canon b.1 g_391 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_391, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_391 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxRecDepth 10000 in
def l_391 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x1f 2 1 5 1 2
set_option maxHeartbeats 0 in
theorem rc_391 : dagCheckRootsF m_391 g_391 bds_391 (dagRefF 1 (dagTraceF m_391 s_391 6 f_391) l_391 0) s_391 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_391_0 : treeBlockF 0 1 (dagCheckNodeF m_391 g_391 bds_391 1 (dagTraceF m_391 s_391 6 f_391) l_391) = true := by decide +kernel
theorem nc_391 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_391 g_391 bds_391 1 (dagTraceF m_391 s_391 6 f_391) l_391) k = true := (fun _ h1 h2 => treeBlockF_at nb_391_0 h1 h2)
theorem lb_391 : LowerBin m_391 s_391 g_391 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_391 sub_391 gl_391 rc_391 nc_391
def m_395 : Nat := packedNum_10
def s_395 : List Nat := [packedNum_147, packedNum_148, packedNum_145, packedNum_82, 0xffff]
def g_395 : Nat := packedNum_149
def bds_395 : List (Nat × List Nat × Nat × Nat) := [(m_383, s_383, 5, g_383)]
theorem kn_395 : KnownBin bds_395 := by
  intro b hb; simp only [bds_395, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_383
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
def m_387 : Nat := packedNum_6
def s_387 : List Nat := [packedNum_150, packedNum_143, packedNum_79, packedNum_147, 0x55555555]
def g_387 : Nat := packedNum_151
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
def m_386 : Nat := packedNum_0
def s_386 : List Nat := [packedNum_152, packedNum_138, packedNum_153, packedNum_154, 0xaaaaaaaa]
def g_386 : Nat := packedNum_142
def bds_386 : List (Nat × List Nat × Nat × Nat) := [(m_338, s_338, 5, g_338)]
theorem kn_386 : KnownBin bds_386 := by
  intro b hb; simp only [bds_386, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_338
theorem sub_386 : ∀ b ∈ bds_386, m_386 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_386, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_386 : ∀ b ∈ bds_386, canon b.1 g_386 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_386, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_386 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_386 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_386 : dagCheckRootsF m_386 g_386 bds_386 (dagRefF 0 (dagTraceF m_386 s_386 5 f_386) l_386 0) s_386 5 = true := by decide +kernel
theorem nc_386 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_386 g_386 bds_386 0 (dagTraceF m_386 s_386 5 f_386) l_386) k = true := by omega
theorem lb_386 : LowerBin m_386 s_386 g_386 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_386 sub_386 gl_386 rc_386 nc_386
def m_397 : Nat := 0xffffffff
def s_397 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_397 : Nat := 0x13571f5f
def bds_397 : List (Nat × List Nat × Nat × Nat) := [(m_384, s_384, 4, g_384)]
theorem kn_397 : KnownBin bds_397 := by
  intro b hb; simp only [bds_397, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_384
theorem sub_397 : ∀ b ∈ bds_397, m_397 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_397, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_397 : ∀ b ∈ bds_397, canon b.1 g_397 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_397, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_397 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_397 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_397 : dagCheckRootsF m_397 g_397 bds_397 (dagRefF 0 (dagTraceF m_397 s_397 4 f_397) l_397 0) s_397 4 = true := by decide +kernel
theorem nc_397 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_397 g_397 bds_397 0 (dagTraceF m_397 s_397 4 f_397) l_397) k = true := by omega
theorem lb_397 : LowerBin m_397 s_397 g_397 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_397 sub_397 gl_397 rc_397 nc_397
def m_329 : Nat := packedNum_112
def s_329 : List Nat := [packedNum_155, packedNum_67, packedNum_156, 0x44444444]
def g_329 : Nat := packedNum_157
def bds_329 : List (Nat × List Nat × Nat × Nat) := [(m_256, s_256, 4, g_256)]
theorem kn_329 : KnownBin bds_329 := by
  intro b hb; simp only [bds_329, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_256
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
def m_356 : Nat := packedNum_114
def s_356 : List Nat := [packedNum_156, packedNum_158, packedNum_69, 0xcccc]
def g_356 : Nat := packedNum_159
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
def m_336 : Nat := packedNum_113
def s_336 : List Nat := [packedNum_155, packedNum_68, packedNum_158, 0xc0c0c0c]
def g_336 : Nat := packedNum_160
def bds_336 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_336 : KnownBin bds_336 := by intro b hb; simp [bds_336] at hb
theorem sub_336 : ∀ b ∈ bds_336, m_336 &&& b.1 = b.1 := by intro b hb; simp [bds_336] at hb
theorem gl_336 : ∀ b ∈ bds_336, canon b.1 g_336 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_336] at hb
set_option maxRecDepth 10000 in
def f_336 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_336 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_336 : dagCheckRootsF m_336 g_336 bds_336 (dagRefF 1 (dagTraceF m_336 s_336 3 f_336) l_336 0) s_336 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_336_0 : treeBlockF 0 1 (dagCheckNodeF m_336 g_336 bds_336 1 (dagTraceF m_336 s_336 3 f_336) l_336) = true := by decide +kernel
theorem nc_336 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_336 g_336 bds_336 1 (dagTraceF m_336 s_336 3 f_336) l_336) k = true := (fun _ h1 h2 => treeBlockF_at nb_336_0 h1 h2)
theorem lb_336 : LowerBin m_336 s_336 g_336 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_336 sub_336 gl_336 rc_336 nc_336
def m_380 : Nat := 0xff00ff00
def s_380 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_380 : Nat := 0x13001f00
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
def m_398 : Nat := packedNum_161
def s_398 : List Nat := [packedNum_6, packedNum_7, packedNum_8, packedNum_9, packedNum_10, 0xffffffff]
def g_398 : Nat := packedNum_162
def bds_398 : List (Nat × List Nat × Nat × Nat) := [(m_396, s_396, 8, g_396), (m_393, s_393, 8, g_393), (m_394, s_394, 8, g_394), (m_388, s_388, 7, g_388), (m_392, s_392, 7, g_392), (m_391, s_391, 7, g_391), (m_395, s_395, 6, g_395), (m_387, s_387, 6, g_387), (m_386, s_386, 6, g_386), (m_344, s_344, 6, g_344), (m_397, s_397, 5, g_397), (m_383, s_383, 5, g_383), (m_382, s_382, 5, g_382), (m_379, s_379, 5, g_379), (m_378, s_378, 5, g_378), (m_363, s_363, 5, g_363), (m_375, s_375, 5, g_375), (m_370, s_370, 5, g_370), (m_367, s_367, 5, g_367), (m_364, s_364, 5, g_364), (m_359, s_359, 5, g_359), (m_329, s_329, 5, g_329), (m_347, s_347, 5, g_347), (m_338, s_338, 5, g_338), (m_332, s_332, 5, g_332), (m_356, s_356, 4, g_356), (m_336, s_336, 4, g_336), (m_384, s_384, 4, g_384), (m_380, s_380, 4, g_380)]
theorem kn_398 : KnownBin bds_398 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_396
  · exact lb_393
  · exact lb_394
  · exact lb_388
  · exact lb_392
  · exact lb_391
  · exact lb_395
  · exact lb_387
  · exact lb_386
  · exact lb_344
  · exact lb_397
  · exact lb_383
  · exact lb_382
  · exact lb_379
  · exact lb_378
  · exact lb_363
  · exact lb_375
  · exact lb_370
  · exact lb_367
  · exact lb_364
  · exact lb_359
  · exact lb_329
  · exact lb_347
  · exact lb_338
  · exact lb_332
  · exact lb_356
  · exact lb_336
  · exact lb_384
  · exact lb_380
theorem sub_398 : ∀ b ∈ bds_398, m_398 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_398 : ∀ b ∈ bds_398, canon b.1 g_398 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_398 : Nat → Nat × Nat := unpackForestF packedNum_183 11 11
set_option maxRecDepth 10000 in
def l_398 : Nat → Nat → Option Nat := unpackLinksF packedNum_201 packedNum_240 18 6 11 11 7
set_option maxHeartbeats 0 in
theorem rc_398 : dagCheckRootsF m_398 g_398 bds_398 (dagRefF 1845 (dagTraceF m_398 s_398 10 f_398) l_398 0) s_398 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_0 : treeBlockF 0 32 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_1 : treeBlockF 32 64 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_2 : treeBlockF 64 96 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_3 : treeBlockF 96 128 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_4 : treeBlockF 128 160 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_5 : treeBlockF 160 192 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_6 : treeBlockF 192 224 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_7 : treeBlockF 224 256 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_8 : treeBlockF 256 288 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_9 : treeBlockF 288 320 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_10 : treeBlockF 320 352 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_11 : treeBlockF 352 384 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_12 : treeBlockF 384 416 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_13 : treeBlockF 416 448 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_14 : treeBlockF 448 480 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_15 : treeBlockF 480 512 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_16 : treeBlockF 512 544 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_17 : treeBlockF 544 576 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_18 : treeBlockF 576 608 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_19 : treeBlockF 608 640 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_20 : treeBlockF 640 672 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_21 : treeBlockF 672 704 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_22 : treeBlockF 704 736 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_23 : treeBlockF 736 768 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_24 : treeBlockF 768 800 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_25 : treeBlockF 800 832 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_26 : treeBlockF 832 864 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_27 : treeBlockF 864 896 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_28 : treeBlockF 896 928 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_29 : treeBlockF 928 960 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_30 : treeBlockF 960 992 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_31 : treeBlockF 992 1024 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_32 : treeBlockF 1024 1056 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_33 : treeBlockF 1056 1088 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_34 : treeBlockF 1088 1120 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_35 : treeBlockF 1120 1152 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_36 : treeBlockF 1152 1184 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_37 : treeBlockF 1184 1216 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_38 : treeBlockF 1216 1248 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_39 : treeBlockF 1248 1280 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_40 : treeBlockF 1280 1312 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_41 : treeBlockF 1312 1344 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_42 : treeBlockF 1344 1376 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_43 : treeBlockF 1376 1408 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_44 : treeBlockF 1408 1440 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_45 : treeBlockF 1440 1472 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_46 : treeBlockF 1472 1504 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_47 : treeBlockF 1504 1536 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_48 : treeBlockF 1536 1568 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_49 : treeBlockF 1568 1600 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_50 : treeBlockF 1600 1632 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_51 : treeBlockF 1632 1664 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_52 : treeBlockF 1664 1696 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_53 : treeBlockF 1696 1728 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_54 : treeBlockF 1728 1760 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_55 : treeBlockF 1760 1792 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_56 : treeBlockF 1792 1824 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_57 : treeBlockF 1824 1845 (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
theorem nj_398_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_398_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_398_1 h1 h2)
theorem nj_398_2 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_1 (fun _ h1 h2 => treeBlockF_at nb_398_2 h1 h2)
theorem nj_398_3 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_2 (fun _ h1 h2 => treeBlockF_at nb_398_3 h1 h2)
theorem nj_398_4 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_3 (fun _ h1 h2 => treeBlockF_at nb_398_4 h1 h2)
theorem nj_398_5 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_4 (fun _ h1 h2 => treeBlockF_at nb_398_5 h1 h2)
theorem nj_398_6 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_5 (fun _ h1 h2 => treeBlockF_at nb_398_6 h1 h2)
theorem nj_398_7 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_6 (fun _ h1 h2 => treeBlockF_at nb_398_7 h1 h2)
theorem nj_398_8 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_7 (fun _ h1 h2 => treeBlockF_at nb_398_8 h1 h2)
theorem nj_398_9 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_8 (fun _ h1 h2 => treeBlockF_at nb_398_9 h1 h2)
theorem nj_398_10 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_9 (fun _ h1 h2 => treeBlockF_at nb_398_10 h1 h2)
theorem nj_398_11 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_10 (fun _ h1 h2 => treeBlockF_at nb_398_11 h1 h2)
theorem nj_398_12 : ∀ k, 0 ≤ k → k < 416 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_11 (fun _ h1 h2 => treeBlockF_at nb_398_12 h1 h2)
theorem nj_398_13 : ∀ k, 0 ≤ k → k < 448 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_12 (fun _ h1 h2 => treeBlockF_at nb_398_13 h1 h2)
theorem nj_398_14 : ∀ k, 0 ≤ k → k < 480 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_13 (fun _ h1 h2 => treeBlockF_at nb_398_14 h1 h2)
theorem nj_398_15 : ∀ k, 0 ≤ k → k < 512 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_14 (fun _ h1 h2 => treeBlockF_at nb_398_15 h1 h2)
theorem nj_398_16 : ∀ k, 0 ≤ k → k < 544 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_15 (fun _ h1 h2 => treeBlockF_at nb_398_16 h1 h2)
theorem nj_398_17 : ∀ k, 0 ≤ k → k < 576 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_16 (fun _ h1 h2 => treeBlockF_at nb_398_17 h1 h2)
theorem nj_398_18 : ∀ k, 0 ≤ k → k < 608 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_17 (fun _ h1 h2 => treeBlockF_at nb_398_18 h1 h2)
theorem nj_398_19 : ∀ k, 0 ≤ k → k < 640 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_18 (fun _ h1 h2 => treeBlockF_at nb_398_19 h1 h2)
theorem nj_398_20 : ∀ k, 0 ≤ k → k < 672 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_19 (fun _ h1 h2 => treeBlockF_at nb_398_20 h1 h2)
theorem nj_398_21 : ∀ k, 0 ≤ k → k < 704 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_20 (fun _ h1 h2 => treeBlockF_at nb_398_21 h1 h2)
theorem nj_398_22 : ∀ k, 0 ≤ k → k < 736 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_21 (fun _ h1 h2 => treeBlockF_at nb_398_22 h1 h2)
theorem nj_398_23 : ∀ k, 0 ≤ k → k < 768 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_22 (fun _ h1 h2 => treeBlockF_at nb_398_23 h1 h2)
theorem nj_398_24 : ∀ k, 0 ≤ k → k < 800 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_23 (fun _ h1 h2 => treeBlockF_at nb_398_24 h1 h2)
theorem nj_398_25 : ∀ k, 0 ≤ k → k < 832 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_24 (fun _ h1 h2 => treeBlockF_at nb_398_25 h1 h2)
theorem nj_398_26 : ∀ k, 0 ≤ k → k < 864 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_25 (fun _ h1 h2 => treeBlockF_at nb_398_26 h1 h2)
theorem nj_398_27 : ∀ k, 0 ≤ k → k < 896 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_26 (fun _ h1 h2 => treeBlockF_at nb_398_27 h1 h2)
theorem nj_398_28 : ∀ k, 0 ≤ k → k < 928 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_27 (fun _ h1 h2 => treeBlockF_at nb_398_28 h1 h2)
theorem nj_398_29 : ∀ k, 0 ≤ k → k < 960 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_28 (fun _ h1 h2 => treeBlockF_at nb_398_29 h1 h2)
theorem nj_398_30 : ∀ k, 0 ≤ k → k < 992 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_29 (fun _ h1 h2 => treeBlockF_at nb_398_30 h1 h2)
theorem nj_398_31 : ∀ k, 0 ≤ k → k < 1024 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_30 (fun _ h1 h2 => treeBlockF_at nb_398_31 h1 h2)
theorem nj_398_32 : ∀ k, 0 ≤ k → k < 1056 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_31 (fun _ h1 h2 => treeBlockF_at nb_398_32 h1 h2)
theorem nj_398_33 : ∀ k, 0 ≤ k → k < 1088 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_32 (fun _ h1 h2 => treeBlockF_at nb_398_33 h1 h2)
theorem nj_398_34 : ∀ k, 0 ≤ k → k < 1120 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_33 (fun _ h1 h2 => treeBlockF_at nb_398_34 h1 h2)
theorem nj_398_35 : ∀ k, 0 ≤ k → k < 1152 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_34 (fun _ h1 h2 => treeBlockF_at nb_398_35 h1 h2)
theorem nj_398_36 : ∀ k, 0 ≤ k → k < 1184 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_35 (fun _ h1 h2 => treeBlockF_at nb_398_36 h1 h2)
theorem nj_398_37 : ∀ k, 0 ≤ k → k < 1216 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_36 (fun _ h1 h2 => treeBlockF_at nb_398_37 h1 h2)
theorem nj_398_38 : ∀ k, 0 ≤ k → k < 1248 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_37 (fun _ h1 h2 => treeBlockF_at nb_398_38 h1 h2)
theorem nj_398_39 : ∀ k, 0 ≤ k → k < 1280 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_38 (fun _ h1 h2 => treeBlockF_at nb_398_39 h1 h2)
theorem nj_398_40 : ∀ k, 0 ≤ k → k < 1312 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_39 (fun _ h1 h2 => treeBlockF_at nb_398_40 h1 h2)
theorem nj_398_41 : ∀ k, 0 ≤ k → k < 1344 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_40 (fun _ h1 h2 => treeBlockF_at nb_398_41 h1 h2)
theorem nj_398_42 : ∀ k, 0 ≤ k → k < 1376 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_41 (fun _ h1 h2 => treeBlockF_at nb_398_42 h1 h2)
theorem nj_398_43 : ∀ k, 0 ≤ k → k < 1408 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_42 (fun _ h1 h2 => treeBlockF_at nb_398_43 h1 h2)
theorem nj_398_44 : ∀ k, 0 ≤ k → k < 1440 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_43 (fun _ h1 h2 => treeBlockF_at nb_398_44 h1 h2)
theorem nj_398_45 : ∀ k, 0 ≤ k → k < 1472 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_44 (fun _ h1 h2 => treeBlockF_at nb_398_45 h1 h2)
theorem nj_398_46 : ∀ k, 0 ≤ k → k < 1504 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_45 (fun _ h1 h2 => treeBlockF_at nb_398_46 h1 h2)
theorem nj_398_47 : ∀ k, 0 ≤ k → k < 1536 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_46 (fun _ h1 h2 => treeBlockF_at nb_398_47 h1 h2)
theorem nj_398_48 : ∀ k, 0 ≤ k → k < 1568 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_47 (fun _ h1 h2 => treeBlockF_at nb_398_48 h1 h2)
theorem nj_398_49 : ∀ k, 0 ≤ k → k < 1600 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_48 (fun _ h1 h2 => treeBlockF_at nb_398_49 h1 h2)
theorem nj_398_50 : ∀ k, 0 ≤ k → k < 1632 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_49 (fun _ h1 h2 => treeBlockF_at nb_398_50 h1 h2)
theorem nj_398_51 : ∀ k, 0 ≤ k → k < 1664 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_50 (fun _ h1 h2 => treeBlockF_at nb_398_51 h1 h2)
theorem nj_398_52 : ∀ k, 0 ≤ k → k < 1696 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_51 (fun _ h1 h2 => treeBlockF_at nb_398_52 h1 h2)
theorem nj_398_53 : ∀ k, 0 ≤ k → k < 1728 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_52 (fun _ h1 h2 => treeBlockF_at nb_398_53 h1 h2)
theorem nj_398_54 : ∀ k, 0 ≤ k → k < 1760 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_53 (fun _ h1 h2 => treeBlockF_at nb_398_54 h1 h2)
theorem nj_398_55 : ∀ k, 0 ≤ k → k < 1792 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_54 (fun _ h1 h2 => treeBlockF_at nb_398_55 h1 h2)
theorem nj_398_56 : ∀ k, 0 ≤ k → k < 1824 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_55 (fun _ h1 h2 => treeBlockF_at nb_398_56 h1 h2)
theorem nj_398_57 : ∀ k, 0 ≤ k → k < 1845 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_56 (fun _ h1 h2 => treeBlockF_at nb_398_57 h1 h2)
theorem nc_398 : ∀ k, 0 ≤ k → k < 1845 → (dagCheckNodeF m_398 g_398 bds_398 1845 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := nj_398_57
theorem lb_398 : LowerBin m_398 s_398 g_398 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_398 sub_398 gl_398 rc_398 nc_398

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_398

def wg : List Gate := [⟨.and, [3, 4]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [13, 16]⟩]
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

end PEqualNP.Outside.L_meta_88175

theorem PEqualNP.Outside.L_meta_88175 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241320 * 2 ^ 32 + 3970490528) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241320 * 2 ^ 32 + 3970490528) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88175.solve _ (by decide +kernel)
