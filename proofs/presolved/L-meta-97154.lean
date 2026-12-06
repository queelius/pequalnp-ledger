import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97154__k12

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
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555777, 0x150337, 0x11151317, 0x150317])
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x55])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x17])
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x1317])
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55, 0x0, 0x55])
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33, 0x0, 0x33])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf, 0x0, 0xf])
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x77, 0x0, 0x17])
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0, 0x0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50, 0x0, 0x50])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30, 0x0, 0x30])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x70, 0x0, 0x10])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0x0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x0, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x0, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5070, 0x0, 0x1010])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0x0, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x0, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3300, 0x0, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00, 0x0, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5700, 0x0, 0x1300])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5777, 0x0, 0x1317])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x209c001f, 0xfc08370, 0x3c084702, 0xc0933021, 0x943024e, 0xa370252c, 0x47028fc0, 0x30293c0a, 0x2d1c0b4, 0x2d3c0b4b, 0x17810460, 0xc8113004, 0x8124e044, 0x13420495, 0x34a04d18, 0x5204d381, 0xa04d5813, 0x4d78135, 0x6158183e, 0xd581a4d0, 0x481b5a06, 0x81c56071, 0x1c5e0716, 0x13808178, 0x35084e82, 0x608d4822, 0x8d68235, 0x9158235e, 0x138245a0, 0x4829500a, 0x42a5d0a5, 0x2b5d0ad4, 0x3450c914, 0x560cd243, 0x60e57839, 0x10578415, 0x25384946, 0x53851461, 0x584d14, 0x85942165, 0x5a56168f, 0xc5617148, 0x5e171685, 0xe180d45c, 0x18d48625, 0x8d686356, 0x174635e1, 0x146a4e1a, 0x46b4d1ad, 0x6b5d1ad4, 0x1481c114, 0x451c5287, 0x51cd2473, 0x1cd74735, 0xe0d47834, 0xe878361, 0xe079361e, 0x793a1e4, 0x7a351e8d, 0xa3a1e8d8, 0x4e1ed347, 0xe1ed747b, 0x1f1547b5, 0x1487c56])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x174805c2, 0x40805e20, 0x88152205, 0x82522057, 0x25d20970, 0x49209788, 0x520d3883, 0x228d4883, 0x2d588b4e, 0x1788c5d2, 0x14904523, 0x9820249, 0xa020268c, 0xa462a8f8, 0x5030900a, 0x35160d4, 0x3cd70f35, 0x41410828, 0x8d113504, 0x71385c4c, 0x150284e9, 0xa0505c8d, 0x85c76971, 0x4c80911e, 0xe880d20a, 0x8c91a323, 0x61724b50, 0x5225a5c9, 0x7280349e, 0x2a938a21, 0xb46b00d, 0x824c2d2b, 0x24c60a31, 0x8c64a319, 0xc88d3213, 0xa4932238, 0x8e33a34c, 0x374345ce, 0x3835cd0d, 0x9150e2d7, 0x25ce4943, 0x5cea1439, 0xcea543a8, 0xee943a95, 0x573ba5c, 0xf])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_48, packedNum_49])
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe00c4001, 0x8d103024, 0x88a1cac5, 0x8a022708, 0x2ca82290, 0x5b0c2a2b, 0x4254eed3, 0xe5939339, 0x1670980, 0xaa06891a, 0x5ac26a85, 0x81b226c0, 0xd85b606d, 0x6f01b826, 0x26f05bc0, 0x207081be, 0xc227081c, 0x1ca07189, 0x89ca2728, 0x501d2173, 0x7605d427, 0x7681da0, 0xa17681da, 0xe017709d, 0x1e217881, 0x9e40790, 0xa05e8079, 0x7a81ea07, 0x7b05ea1, 0xe17b81ee, 0xf027c01e, 0x9f617d05, 0x89fc17e0, 0x820207f, 0x808a0208, 0x828a062, 0xe083820e, 0x10083860, 0x21028402, 0xa140850, 0x68618185, 0x87021c08, 0x870a1c0, 0xa4881620, 0x3608c8a2, 0x23e28d92, 0x12425908, 0x58254193, 0x96025619, 0x4970a582, 0x809a0260, 0x7009a126, 0x27829c12, 0x28409f1, 0x302844a1, 0xa3028c0a, 0x2a30a8c0, 0x61a50690, 0x980a6029, 0x2980a602, 0x2980a60, 0x602980a6, 0xa602980a, 0xa602980])
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80a60298, 0x980a6029, 0x2980a602, 0x2980a60, 0x602980a6, 0xa602980a, 0xa602980, 0x80a60298, 0x980a6029, 0x2980a602, 0x2980a60, 0x602980a6, 0xa602980a, 0xa602980, 0x80a60298, 0x980a6029, 0x2980a602, 0x2980a60, 0x602980a6, 0xa602980a, 0xa602980, 0x298])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_51, packedNum_52])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4138001f, 0x7e040dc0, 0x82047030, 0xc4cc1427, 0x43072760, 0xc24a5841, 0xb47e148d, 0x27862470, 0xe1cd0c35, 0x834b0f68, 0x11845a78, 0x130bc24, 0x54990a13, 0x4ac2c938, 0x30c34217, 0x34d2865a, 0x3521b69c, 0x6875ab0e, 0x1f6bc3cd, 0x1f09026, 0xac401388, 0x8ca45210, 0x6d588926, 0x52246b44, 0x89a2b12c, 0x88bc4f16, 0x23100362, 0x5217880, 0x593a2a27, 0x8f4b11a9, 0x62d6a436, 0xbdad1735, 0x8ac60d78, 0xb1945a31, 0x66138841, 0x150330bc, 0x54d4a91a, 0x364ba3a9, 0x9aa9bb51, 0xba5ed649, 0x9826386, 0x6118a41f, 0x45330ac6, 0x47d269ca, 0xa68a5ad0, 0xa69db493, 0xc78558a1, 0xf1563d2b, 0x518fcaf1, 0x64129c80, 0xca72114, 0x9a32115, 0x12294044, 0x8e8f918a, 0x2564749c, 0x59262924, 0x4b8b4951, 0x812a645e, 0x7a9a0d45, 0x23a361b0, 0xc9791d23, 0x564f6a49, 0x945ad283, 0x704aa4d7])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2e8e8551, 0xc908d94c, 0xa25e5449, 0xd3555a2a, 0x5576a2ac, 0x45aca535, 0x8ab0d75, 0x40f84d59, 0xb652968a, 0x2464e47c, 0x5512b2a, 0x5c68a9ed, 0x1a6aeb49, 0xbabcd553, 0xb00345f6, 0x40d9841a, 0x3d63074c, 0x1909b168, 0x6274ca4e, 0x1ab3a346, 0x4d28d9a1, 0x7a3d6a47, 0xd39ada6a, 0xe6d6bad8, 0xbe2ab735, 0x8b4e1159, 0xab6c5d6b, 0x620f48c1, 0x55710a4, 0x75c82e13, 0x740bce61, 0x8a93a950, 0x8aee579d, 0x2f24d554, 0x4955e129, 0x5d794b89, 0x5ed2f3d2, 0x684ded0, 0xa73e3497, 0xcdcd75f5, 0x645d7d6b, 0xd5f22f3, 0x52f07afc, 0xc8269204, 0x47afe8d4, 0x735b4d51, 0xf8d5601a, 0xc52816ac, 0x75f22ab5, 0x838bd051, 0x26c2045, 0x9b0a914a, 0xab2554c4, 0x2d157d2e, 0x517d68d0, 0x5f5ab36b, 0x36b504d6, 0x2f36c5d8, 0x10c08202, 0x40208746, 0x13a181b4, 0x68947d10, 0x24904524, 0x48114482])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8438448b, 0x1b162322, 0x3508b6a9, 0xa23dae47, 0x910a1200, 0x81a49350, 0xb9268d24, 0x4aa5c940, 0x89125814, 0x4e9006d2, 0x2401a4b0, 0x7469240d, 0x284a05c9, 0xd220da60, 0xc05c9809, 0x172481a4, 0xc994b928, 0x6d224d05, 0x6938932, 0x34f23e9d, 0x3c9327d2, 0x9309e281, 0xd281a84f, 0xa10b9408, 0xca45125c, 0x69449128, 0x50234a40, 0x4972942e, 0x34a62714, 0xa811a538, 0x648d468f, 0x2e53244a, 0x550d1a89, 0x5024a969, 0x492ac145, 0xcad25158, 0x481a54a4, 0x4695c4e2, 0x258238af, 0x62492a81, 0x38ab069, 0xe2c91a57, 0xb468b668, 0x125ab4d, 0x495e0a2b, 0x59128b12, 0xa0d2d52e, 0x38b00715, 0x2811a599, 0x5469520d, 0xae5a234b, 0x9500d2d9, 0xa05cb76b, 0x942e0a84, 0xba4b972, 0xf02e5d85, 0x2b97a542, 0xe5c050be, 0x7e942ec2, 0x5cc04b9, 0x4304ae5e, 0xbd0b9721, 0x92e5f950, 0xb9741428])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x60150be0, 0x40d304ae, 0x5ca04692, 0x2892e4a0, 0x76896cd5, 0xb])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_54, packedNum_55, packedNum_56, packedNum_57])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1111])
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x505])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x115])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1111, 0x1111])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x505, 0x505])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55, 0x55])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x115])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x1111])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x505])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x55])
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x115])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x1111, 0x1111])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x505, 0x505])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x55, 0x55])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x1115, 0x115])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5555, 0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1111, 0x0, 0x1111])
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x505, 0x0, 0x505])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55, 0x0, 0x55])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x115, 0x0, 0x115])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500, 0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1100, 0x1100, 0x1100, 0x1100])
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500, 0x500, 0x500, 0x500])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x100, 0x1100, 0x100])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x5050, 0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1010, 0x1010, 0x1010, 0x1010])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50, 0x50, 0x50, 0x50])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x10, 0x1010, 0x10])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555, 0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1111, 0x1111, 0x1111, 0x1111])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x505, 0x505, 0x505, 0x505])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55, 0x55, 0x55, 0x55])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x115, 0x1115, 0x115])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1cc6e01f, 0x74732799, 0xe3d70e9e, 0xb2])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x862c0681, 0x408101cb])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1cc6e01f, 0x347727a9, 0xe6d72e9f, 0xf2])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x33])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xf])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x17])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x0, 0x317])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x33, 0x33])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf, 0xf])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x17, 0x17])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xffff, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x0, 0x1317, 0x317])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xdd46601f, 0xa3f51da8, 0x4972250, 0x1c50ca])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x874a8601, 0x48912244, 0x24])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc519801f, 0xf347648d, 0x71494223, 0x507280c9, 0x44])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x337])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff, 0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33, 0x0, 0x33])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf, 0x0, 0xf])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x37, 0x0, 0x17])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff, 0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3333, 0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f, 0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x337, 0x0, 0x317])
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0, 0xf0, 0xf0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30, 0x30, 0x30, 0x30])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x70, 0x30, 0x10, 0x10])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff, 0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33, 0x33, 0x33, 0x33])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf, 0xf, 0xf, 0xf])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x77, 0x37, 0x17, 0x17])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4774301f, 0x474f74b7, 0xc5ca3483, 0xe5c])
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x71d0c01f, 0x4f3d2cb4, 0xa3450d13, 0x225c7171])
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5777, 0x337])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0, 0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030, 0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5070, 0x30, 0x1010, 0x10])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00, 0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3300, 0x3300, 0x3300, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00, 0xf00, 0xf00, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5700, 0x300, 0x1300, 0x300])
set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1030, 0x30, 0x1010, 0x10])
set_option maxRecDepth 10000 in
def packedNum_160 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333, 0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_161 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x303, 0x303, 0x303, 0x303])
set_option maxRecDepth 10000 in
def packedNum_162 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1333, 0x333, 0x1313, 0x313])
set_option maxRecDepth 10000 in
def packedNum_163 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f, 0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_164 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5777, 0x337, 0x1317, 0x317])
set_option maxRecDepth 10000 in
def packedNum_165 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x82f0003f, 0xf0083700, 0x8470083, 0x5f0084f0, 0x952008, 0xa3b00a33, 0xb00a4300, 0xa5300a4, 0x4700b430, 0xb4b00b, 0xb5300b4f, 0x300b5f00, 0xc5f00c5, 0x56012460, 0x125e012, 0x45f01457, 0x301a4101, 0x1a5b01a5, 0x5f01b570, 0x1c5201b, 0x35601c5a, 0xb0235e02, 0x2a4302a3, 0x5d02a510, 0x323302b, 0x2490323b, 0xb0325303, 0x33450325, 0x57033530, 0x335b033, 0xa330335f, 0x303a3b03, 0x3a4b03a4, 0x4703b430, 0x3b4b03b, 0x23303b4f, 0x30423b04, 0x424b0424, 0x43042510, 0x4347043, 0x34f0434b, 0x60482404, 0x4a5e04a5, 0x5204a6e0, 0x4c5e04b, 0x25204d63, 0x20525a05, 0x535a0526, 0x5e053620, 0x5563054, 0x8270556f, 0xd0592a05, 0x5a4605a3, 0x6205a470, 0x5a6e05a, 0xc5705b62, 0xf05c5f05, 0x5d6305c6, 0x2705d6f0, 0x6246060, 0x26e06262, 0x30646f06, 0x6a460656, 0x5606a470])
set_option maxRecDepth 10000 in
def packedNum_166 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6a5706a, 0xa5f06a5e, 0xf06c5706, 0x703406c5, 0x5e072380, 0x736c073, 0x4560736e, 0x30746e07, 0x785f0756, 0x5107a500, 0x7a5207a, 0xa5e07a53, 0xf07b4e07, 0x7c6307b6, 0x6307d620, 0x7d6e07d, 0x36e08356, 0x30845e08, 0x884f0856, 0x4908a430, 0x8b6208a, 0xb6f08b6e, 0x308c6208, 0x8c6e08c6, 0x5608d630, 0x935e093, 0xa5909a53, 0x509c5309, 0x9c5909c5, 0x6d09c5f0, 0xa04409c, 0x4a0a046, 0x90a2430a, 0xa24b0a24, 0x450a3430, 0xa3470a3, 0x34f0a34b, 0x90a46d0a, 0xaa5b0aa5, 0x520ab550, 0xc3450b4, 0x2440da5e, 0xc0e25c0e, 0xf2600ea5, 0x600f4500, 0x1246c0fc, 0x25413246, 0x21524614, 0x6b4e16b4, 0x7c172381, 0x17a60173, 0x35417c6c, 0x81a27c18, 0xb37c1b23, 0x241ba501, 0x1d2561d1, 0x45e1d25e, 0xe1db601d, 0xe1241dc5, 0x601e2461, 0x1ea461e3, 0x2571f247, 0x71f25f1f, 0xf45f1f45])
set_option maxRecDepth 10000 in
def packedNum_167 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x381f9341, 0x1fb5e1fa, 0xc561fb6c, 0x2202501f, 0x25e2025, 0x602034e2, 0x20561205, 0xc5e20b56, 0x22225020, 0x2c622256, 0x542334e2, 0x24a54248, 0x45e2625e, 0x42745e26, 0x8c642805, 0x4229a462, 0x2aa622aa, 0xc622ab5e, 0x42ac6e2a, 0xba462ba4, 0x6d2ba5e2, 0x2c4612c3, 0x2642e854, 0xe3036e2f, 0x20543046, 0x56322543, 0x32c5232b, 0xb5c32c5e, 0x53446c33, 0x4b5534b4, 0x6c34b5d3, 0x3745335a, 0xc6237b6e, 0x23805f37, 0x84533815, 0x5038c613, 0x3935c392, 0x5439562, 0x3a4543a, 0xaa6c3aa6, 0x2a3b0273, 0x3b34e3b1, 0x4533b35f, 0xa3bc5e3b, 0xc5623c12, 0x623d5623, 0x3e5703dd, 0x2583e844, 0xe40d6240, 0x20544134, 0x59423544, 0x4584644a, 0xb454584a, 0x445b4645, 0x63444604, 0x50470444, 0x48a4447a, 0xb444925e, 0x44b25849, 0xc9314b35, 0x314c9394, 0x4ca354ca, 0xa3d4ca39, 0x14cb6d4c])
set_option maxRecDepth 10000 in
def packedNum_168 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd2494d24, 0x454d3414, 0x4d3494d3, 0x46d4d34d, 0xc4da444d, 0xda6c4da4, 0x384e2464, 0x4f36c4f2, 0xc5c4f454, 0x5224650, 0x1c5e6056, 0x1e628126, 0x63260628, 0x46c63460, 0x66626c65, 0x92506734, 0x606935c6, 0x69b4e695, 0xd606a560, 0x6b5606a, 0xf94c6cd6, 0x44780446, 0x82844800, 0x4482b44, 0xc8392a83, 0x7b4e8524, 0x34890448, 0x9693c969, 0xa4c97928, 0x49934c97, 0xa2449a02, 0x389a24c9, 0x9b36c9b2, 0x140a0b4c, 0xa6450a6])
set_option maxRecDepth 10000 in
def packedNum_169 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_165, packedNum_166, packedNum_167, packedNum_168])
set_option maxRecDepth 10000 in
def packedNum_170 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x401a0001, 0x2068e0a9, 0xa8232042, 0x290c5013, 0x63042507, 0xdae162a2, 0x44ac7b70, 0x1567252e, 0x650cb2c, 0x51bb7336, 0xc07f04f4, 0x1fe13f, 0x280010, 0x30a0224, 0x41828209, 0x109020e2, 0x14240848, 0x50a0212, 0x8142c285, 0x6850d021, 0x1c043808, 0x880d0e12, 0xa2a144c4, 0x8b81160, 0x22e145c, 0x828c0918, 0xb0236046, 0x7c48d911, 0x240a4234, 0x4b0a929d, 0xd3b1262a, 0x351009e9, 0x89471288, 0x8252c2a4, 0x8814e1a9, 0xa425442a, 0xaa095402, 0xab215586, 0x2ad815a0, 0x42b8056c, 0x46b2055c, 0xc12d0459, 0xb82b7016, 0x7112de25, 0x5d00b985, 0x57702e83, 0x25e04bb8, 0x857c1af4, 0x236002bf, 0x40584230, 0x1a56248c, 0xc9119203, 0x33246586, 0x2d0919d2, 0x134c5694, 0x2d6adab, 0xe0b7256e, 0xc8df91b, 0xcb138e47, 0x7488e695, 0x5d71bac1, 0x276c6ed0, 0x5e013bc, 0x6078c0f1])
set_option maxRecDepth 10000 in
def packedNum_171 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x281e313c, 0xd227948f, 0xf589eb03, 0xbdc07b42, 0x2f789ee0, 0xbe407c4, 0xc0f991f2, 0xf43ee87d, 0x3cd03a1f, 0x16142a18, 0x87c90c1e, 0x22724464, 0x18bc5159, 0x6320462, 0x608cc119, 0x98233046, 0x6608cc11, 0x19823304, 0x46608cc1, 0x11982330, 0x46608cc, 0xc1198233, 0x3046608c, 0xcc119823, 0x33046608, 0x8cc11982, 0x23404661, 0x18d031a0, 0xa36146a, 0x608e831c, 0xd863b047, 0x7818f011, 0x1f063d0c, 0x47e08fc1, 0x51f923f0, 0xc8a290c, 0x85240a47, 0xf0c98392, 0x44128064, 0x5204a219, 0x94832902, 0x25304a60, 0x94c3298, 0x25404a8, 0x8195012a, 0xa865504a, 0xac095812, 0x2b025604, 0xcac19581, 0x12c02570, 0x4b00960, 0x12c0258, 0x804b0096, 0x6032c025, 0x5904b209, 0x96432c82, 0x25b04b41, 0x96c12d8, 0x8a5b14b6, 0x2197c52e, 0x18e620cc, 0xce099833, 0x33826704, 0x4d2299c5])
set_option maxRecDepth 10000 in
def packedNum_172 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x135866b0, 0xcd819b0, 0xc337066d, 0xce009b, 0xc4338827, 0x7204e409, 0x9c813902, 0x27204e40, 0x9c81390, 0x27204e4, 0x409c8139, 0x9027204e, 0xe409c813, 0x3a82721c, 0x4f009d47, 0x13c06780, 0x4f239e4, 0xc13e0e7c, 0xf0cfe09f, 0x540027, 0x8405042a, 0xa1054202, 0x686150c0, 0xa241440, 0x82890512, 0x20a24144, 0x48289051, 0x122a2414, 0x46028b0d, 0x51a0a303, 0x146828d0, 0x51a0a34, 0x4146828d, 0xd051a0a3, 0x34146828, 0x8d051a0a, 0xa3414682, 0x28d051a0, 0xa341468, 0x828d051a, 0xa0a34146, 0x6828d051, 0xa3414])
set_option maxRecDepth 10000 in
def packedNum_173 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_170, packedNum_171, packedNum_172])
set_option maxRecDepth 10000 in
def packedNum_174 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x82f0003f, 0xf0103700, 0x20470183, 0x5f0284f0, 0x3952030, 0xa3b04233, 0xb0524304, 0x625305a4, 0x4706b430, 0x7b4b073, 0xb530834f, 0x30935f08, 0xa45f09c5, 0x560aa460, 0xba5e0b2, 0xc5f0c457, 0x30d2410c, 0xe25b0da5, 0x5f0eb570, 0xfc520f3, 0xb561045a, 0xb1135e10, 0x224311a3, 0x5d12a511, 0x13a33133, 0xa491423b, 0xb1525314, 0x634515a5, 0x5716b531, 0x17b5b173, 0xa331835f, 0x31923b18, 0xa24b19a4, 0x471ab431, 0x1bb4b1b3, 0xa331c34f, 0x31d23b1c, 0xe24b1da4, 0x431ea511, 0x1fb471f3, 0xb4f2034b, 0xf2102420, 0x886f1385, 0x561c9621, 0x2225e21a, 0x35222a6e, 0x323c5e23, 0x18572456, 0x6f1405f1, 0x1d162190, 0x25a24a52, 0xa25a6225, 0x6b622635, 0x632745e2, 0x2856f27d, 0x84728827, 0xf120570d, 0x986f1505, 0x622912a1, 0x29a3d1d9, 0xa472a246, 0x224a4a2a, 0xba6e2b26, 0x5a233422])
set_option maxRecDepth 10000 in
def packedNum_175 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2c36229b, 0x45f2cc57, 0x32dc6f2d, 0xed6f2e56, 0x472f0272, 0x1585f0e0, 0x1621a06f, 0x629a3d1e, 0x524a2fa4, 0x6e302622, 0x2634a30a, 0x46f29b52, 0x31d6331, 0x22461e96, 0x4a32a473, 0x2b25225a, 0xa5733256, 0xe3025a33, 0x4a5f3425, 0x5226b4a3, 0x354572c3, 0x3435c5f, 0xf1685f36, 0xf1621a86, 0x5e36a381, 0x37b6c373, 0xc563836e, 0x33946e38, 0xc02f39d6, 0x4f0e8370, 0x3a05f170, 0x9621b06f, 0x2ca431f, 0xb2513aa5, 0x533ba523, 0x252593c2, 0x2633ca5e, 0xe38b4235, 0x735d3d34, 0x6f3d35e3, 0x3e4633db, 0x5633ed62, 0xf3fd6e3f, 0xb86f1785, 0x56201621, 0x40b6e403, 0xd634145e, 0x70c82f41, 0x204f0f03, 0x6f1805f4, 0x209621c0, 0x23923a31, 0x324a4127, 0x324942a4, 0x632d2534, 0x4034535a, 0x3563d346, 0x24135a3d, 0x436e43b6, 0x6244b6f4, 0x45c63454, 0xd634646e, 0xe4735646, 0x3c5e47b5])
set_option maxRecDepth 10000 in
def packedNum_176 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4b2da434, 0x25a51312, 0xa5948253, 0x73934248, 0x434e3db4, 0x5144b4f4, 0x49453454, 0x45949c55, 0xf3fc5d4a, 0xb46d4ac5, 0x464b8444, 0x4c84a4c0, 0xa3b24233, 0x32b24127, 0xda494d24, 0x534e24b4, 0x31a5b2e2, 0x3454eb43, 0xb4fb474f, 0x534d5034, 0x5350b4f4, 0x3e35739b, 0xb5f41b5b, 0xd5146d46, 0x823b5156, 0x512ea432, 0x51a59302, 0xb555225b, 0xd3fb5d52, 0x14614b36, 0x525156d5, 0x53b45534, 0xa445425e, 0xc5525c54, 0x626055a5, 0x6056c505, 0x56c55574, 0xc6c5745d, 0x95824657, 0x8a5457a3, 0x42592465, 0x5a34e59b, 0x37c5aa38, 0x59c545b, 0xc46c5ba6, 0x545cb545, 0x5d27c5a3, 0x37c5da38, 0x45ea505e, 0xfa565f12, 0x5e6025e5, 0x6136060c, 0x12461c5e, 0x62a4662, 0x3a466336, 0x57642476, 0x6525f64a, 0x3526134a, 0xf65c5763, 0x69346645, 0x5e672386, 0x6836c67b, 0x25068c56, 0xe69a5269])
set_option maxRecDepth 10000 in
def packedNum_177 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5a616a25, 0x4e68b426, 0x67b5d6ab, 0x5606ab5e, 0x66bd616b, 0xcc5e6c35, 0x3960a316, 0x6626161a, 0xb466c345, 0xa6ab566a, 0xf9626cb5, 0x626d2505, 0x601626dd, 0xb4e6e462, 0x46e4516e, 0x9626d23, 0x546ea6e6, 0x6fa546f0, 0x23c6e25c, 0xe7025e6d, 0x116070c5, 0x627145e6, 0x70a62619, 0x85471362, 0x67246471, 0x483572a4, 0x40629625, 0x732426d2, 0x35e73a62, 0xe74c6274, 0x29287546, 0x4675a447, 0x76a5e762, 0x35d5d06d, 0x17736d75, 0x316077c6, 0x4473a466, 0x7526c742, 0x547727c, 0x477a7c78, 0x396278a6, 0x6e7936e6, 0x79b5d79c, 0xa6c79244, 0x47a05479, 0xb3567aa5, 0x5e7bc527, 0x641707c4, 0x9707cb5c, 0xc76a6c64, 0xdb457d46, 0x557c34d7, 0x7eb5d7e3, 0x97065170, 0xc7b24465, 0xf26c7e25, 0x48661707, 0x7c25c70a, 0x3487ea6c, 0xf5a84f71, 0x71525d85, 0x627fc536, 0x8036e679, 0x4f80c62])
set_option maxRecDepth 10000 in
def packedNum_178 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x28105f5b, 0x24538195, 0x605e06d8, 0x80c51681, 0x96282c61, 0xc8325068, 0x456283b5, 0x548034e8, 0x7fa38848, 0xb7c80b5c, 0x8545482, 0x626c85a6, 0x37868278, 0x5b84f560, 0x12a5e85f, 0x76915287, 0x33427323, 0x5f87b4e8, 0x88c53883, 0x85d8945e, 0x28992a85, 0x7b5c6996, 0x6c8a5628, 0x8605d894, 0x45c6a162, 0x28ad626d, 0x7a506a96, 0x62892518, 0x882508b5, 0xd608035c, 0x48bd7080, 0x8a608c04, 0x4d6b1608, 0x8435280b, 0xb6d8b35e, 0x6b9708b, 0xaa6c8a26, 0x588b36c8, 0x6c1628ca, 0x5626d250, 0x28db4e8d, 0x3b446c96, 0x548db6e8, 0x8eb548e0, 0x46c5a344, 0x17424457, 0xf25970a5, 0x4a8f8468, 0x90b45900, 0x84491346, 0x49234491, 0x23449284, 0x44932509, 0x9425e93a, 0xb448f45e, 0x880c5e94, 0x5b549525, 0x7c80d6c9, 0x6f1238bd, 0x1437192b, 0x37a14b78, 0xc24784a4, 0x4f8e24b8, 0x9613192a])
set_option maxRecDepth 10000 in
def packedNum_179 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x23196939, 0x997a3597, 0x8a3d9823, 0x6d9936d9, 0x99a41995, 0xb419a249, 0x99b3459a, 0xc34d9bb4, 0x6d9cc6d9, 0x960549cd, 0x24499858, 0xc9da4c9d, 0x7a7c9e26, 0x549ea467, 0x9a058968, 0x85897054, 0xc9f2389a, 0xfb6c80b5, 0x5482b7c9, 0x80b4da04, 0x3529134e, 0x49235e85, 0xb0489784, 0x4ca03409, 0x98054913, 0xb549b858, 0x4a0c5c90, 0xc0589885, 0x58913549, 0x99046a0b, 0x2469c84a, 0x72239a1, 0x245ea1d6, 0x12a2360a, 0xa301ea28, 0x460a3a60, 0xca3a46a4, 0x526ca4c6, 0x46a2348a, 0xa5934a5b, 0xb5ca6250, 0x2a7560a6, 0x7b4ea634, 0x60a7b5ca, 0xa8d60a85, 0x560a7a50, 0xea7352a9, 0x8260a935, 0x6ca8a6ca, 0xa9d60a93, 0x960a6b44, 0xaa14ca1, 0x3960a216, 0x44a4160a, 0xaa96caa8, 0x160a4960, 0x4ab044a5, 0xc344ab84, 0x44ac844a, 0xad12aac3, 0x952a6152, 0x8a7160a6, 0xda4cab12, 0x6caca6ca])
set_option maxRecDepth 10000 in
def packedNum_180 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xad342ac3, 0x12aae34e, 0x4a7952ae, 0xe35cae84, 0x60a8160a, 0xa9160a89, 0x960ae950, 0xcaf134a9, 0xa96caf93, 0x4cb0128a, 0xaca6cb0a, 0x824b134c, 0xcb2244b1, 0x1034b2a4, 0x6cb3238b, 0xb0844b3b, 0x48af044, 0x8af844b2, 0x44b284, 0x4cb3048b, 0xac36cb43, 0x940b4344, 0x4b5450b4, 0x5134b493, 0xb])
set_option maxRecDepth 10000 in
def packedNum_181 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_174, packedNum_175, packedNum_176, packedNum_177, packedNum_178, packedNum_179, packedNum_180])
set_option maxRecDepth 10000 in
def packedNum_182 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff])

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

def m_844 : Nat := packedNum_15
def s_844 : List Nat := [packedNum_16, packedNum_17, packedNum_18]
def g_844 : Nat := packedNum_19
def bds_844 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_844 : KnownBin bds_844 := by intro b hb; simp [bds_844] at hb
theorem sub_844 : ∀ b ∈ bds_844, m_844 &&& b.1 = b.1 := by intro b hb; simp [bds_844] at hb
theorem gl_844 : ∀ b ∈ bds_844, canon b.1 g_844 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_844] at hb
set_option maxRecDepth 10000 in
def f_844 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_844 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_844 : dagCheckRootsF m_844 g_844 bds_844 (dagRefF 1 (dagTraceF m_844 s_844 3 f_844) l_844 0) s_844 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_844_0 : treeBlockF 0 1 (dagCheckNodeF m_844 g_844 bds_844 1 (dagTraceF m_844 s_844 3 f_844) l_844) = true := by decide +kernel
theorem nc_844 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_844 g_844 bds_844 1 (dagTraceF m_844 s_844 3 f_844) l_844) k = true := (fun _ h1 h2 => treeBlockF_at nb_844_0 h1 h2)
theorem lb_844 : LowerBin m_844 s_844 g_844 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_844 sub_844 gl_844 rc_844 nc_844
def m_1095 : Nat := packedNum_20
def s_1095 : List Nat := [packedNum_21, packedNum_22, packedNum_23, packedNum_15]
def g_1095 : Nat := packedNum_24
def bds_1095 : List (Nat × List Nat × Nat × Nat) := [(m_844, s_844, 4, g_844)]
theorem kn_1095 : KnownBin bds_1095 := by
  intro b hb; simp only [bds_1095, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_844
theorem sub_1095 : ∀ b ∈ bds_1095, m_1095 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1095, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1095 : ∀ b ∈ bds_1095, canon b.1 g_1095 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1095, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1095 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1095 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1095 : dagCheckRootsF m_1095 g_1095 bds_1095 (dagRefF 0 (dagTraceF m_1095 s_1095 4 f_1095) l_1095 0) s_1095 4 = true := by decide +kernel
theorem nc_1095 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1095 g_1095 bds_1095 0 (dagTraceF m_1095 s_1095 4 f_1095) l_1095) k = true := by omega
theorem lb_1095 : LowerBin m_1095 s_1095 g_1095 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1095 sub_1095 gl_1095 rc_1095 nc_1095
def m_987 : Nat := packedNum_25
def s_987 : List Nat := [packedNum_26, packedNum_27, packedNum_28, 0xff]
def g_987 : Nat := packedNum_29
def bds_987 : List (Nat × List Nat × Nat × Nat) := [(m_844, s_844, 4, g_844)]
theorem kn_987 : KnownBin bds_987 := by
  intro b hb; simp only [bds_987, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_844
theorem sub_987 : ∀ b ∈ bds_987, m_987 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_987, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_987 : ∀ b ∈ bds_987, canon b.1 g_987 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_987, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_987 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_987 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_987 : dagCheckRootsF m_987 g_987 bds_987 (dagRefF 0 (dagTraceF m_987 s_987 4 f_987) l_987 0) s_987 4 = true := by decide +kernel
theorem nc_987 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_987 g_987 bds_987 0 (dagTraceF m_987 s_987 4 f_987) l_987) k = true := by omega
theorem lb_987 : LowerBin m_987 s_987 g_987 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_987 sub_987 gl_987 rc_987 nc_987
def m_602 : Nat := packedNum_30
def s_602 : List Nat := [packedNum_31, packedNum_32, 0xf0]
def g_602 : Nat := packedNum_33
def bds_602 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_602 : KnownBin bds_602 := by intro b hb; simp [bds_602] at hb
theorem sub_602 : ∀ b ∈ bds_602, m_602 &&& b.1 = b.1 := by intro b hb; simp [bds_602] at hb
theorem gl_602 : ∀ b ∈ bds_602, canon b.1 g_602 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_602] at hb
set_option maxRecDepth 10000 in
def f_602 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_602 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_602 : dagCheckRootsF m_602 g_602 bds_602 (dagRefF 1 (dagTraceF m_602 s_602 3 f_602) l_602 0) s_602 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_602_0 : treeBlockF 0 1 (dagCheckNodeF m_602 g_602 bds_602 1 (dagTraceF m_602 s_602 3 f_602) l_602) = true := by decide +kernel
theorem nc_602 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_602 g_602 bds_602 1 (dagTraceF m_602 s_602 3 f_602) l_602) k = true := (fun _ h1 h2 => treeBlockF_at nb_602_0 h1 h2)
theorem lb_602 : LowerBin m_602 s_602 g_602 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_602 sub_602 gl_602 rc_602 nc_602
def m_979 : Nat := packedNum_34
def s_979 : List Nat := [packedNum_35, packedNum_36, packedNum_30, 0xf0f0]
def g_979 : Nat := packedNum_37
def bds_979 : List (Nat × List Nat × Nat × Nat) := [(m_602, s_602, 4, g_602)]
theorem kn_979 : KnownBin bds_979 := by
  intro b hb; simp only [bds_979, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_602
theorem sub_979 : ∀ b ∈ bds_979, m_979 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_979, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_979 : ∀ b ∈ bds_979, canon b.1 g_979 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_979, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_979 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_979 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_979 : dagCheckRootsF m_979 g_979 bds_979 (dagRefF 0 (dagTraceF m_979 s_979 4 f_979) l_979 0) s_979 4 = true := by decide +kernel
theorem nc_979 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_979 g_979 bds_979 0 (dagTraceF m_979 s_979 4 f_979) l_979) k = true := by omega
theorem lb_979 : LowerBin m_979 s_979 g_979 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_979 sub_979 gl_979 rc_979 nc_979
def m_986 : Nat := packedNum_38
def s_986 : List Nat := [packedNum_39, packedNum_40, packedNum_41, 0xff00]
def g_986 : Nat := packedNum_42
def bds_986 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_986 : KnownBin bds_986 := by intro b hb; simp [bds_986] at hb
theorem sub_986 : ∀ b ∈ bds_986, m_986 &&& b.1 = b.1 := by intro b hb; simp [bds_986] at hb
theorem gl_986 : ∀ b ∈ bds_986, canon b.1 g_986 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_986] at hb
set_option maxRecDepth 10000 in
def f_986 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_986 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_986 : dagCheckRootsF m_986 g_986 bds_986 (dagRefF 1 (dagTraceF m_986 s_986 3 f_986) l_986 0) s_986 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_986_0 : treeBlockF 0 1 (dagCheckNodeF m_986 g_986 bds_986 1 (dagTraceF m_986 s_986 3 f_986) l_986) = true := by decide +kernel
theorem nc_986 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_986 g_986 bds_986 1 (dagTraceF m_986 s_986 3 f_986) l_986) k = true := (fun _ h1 h2 => treeBlockF_at nb_986_0 h1 h2)
theorem lb_986 : LowerBin m_986 s_986 g_986 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_986 sub_986 gl_986 rc_986 nc_986
def m_1157 : Nat := packedNum_43
def s_1157 : List Nat := [packedNum_44, packedNum_45, packedNum_46, packedNum_25, 0xffff]
def g_1157 : Nat := packedNum_47
def bds_1157 : List (Nat × List Nat × Nat × Nat) := [(m_1095, s_1095, 5, g_1095), (m_987, s_987, 5, g_987), (m_979, s_979, 5, g_979), (m_986, s_986, 4, g_986), (m_602, s_602, 4, g_602), (m_844, s_844, 4, g_844)]
theorem kn_1157 : KnownBin bds_1157 := by
  intro b hb; simp only [bds_1157, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1095
  · exact lb_987
  · exact lb_979
  · exact lb_986
  · exact lb_602
  · exact lb_844
theorem sub_1157 : ∀ b ∈ bds_1157, m_1157 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1157, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1157 : ∀ b ∈ bds_1157, canon b.1 g_1157 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1157, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1157 : Nat → Nat × Nat := unpackForestF packedNum_50 7 11
set_option maxRecDepth 10000 in
def l_1157 : Nat → Nat → Option Nat := unpackLinksF packedNum_53 packedNum_58 14 5 11 8 6
set_option maxHeartbeats 0 in
theorem rc_1157 : dagCheckRootsF m_1157 g_1157 bds_1157 (dagRefF 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157 0) s_1157 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1157_0 : treeBlockF 0 16 (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1157_1 : treeBlockF 16 32 (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1157_2 : treeBlockF 32 48 (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1157_3 : treeBlockF 48 64 (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1157_4 : treeBlockF 64 80 (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1157_5 : treeBlockF 80 96 (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1157_6 : treeBlockF 96 112 (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1157_7 : treeBlockF 112 128 (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1157_8 : treeBlockF 128 144 (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1157_9 : treeBlockF 144 160 (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1157_10 : treeBlockF 160 176 (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1157_11 : treeBlockF 176 192 (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1157_12 : treeBlockF 192 194 (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) = true := by decide +kernel
theorem nj_1157_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1157_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1157_1 h1 h2)
theorem nj_1157_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) k = true := block_join nj_1157_1 (fun _ h1 h2 => treeBlockF_at nb_1157_2 h1 h2)
theorem nj_1157_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) k = true := block_join nj_1157_2 (fun _ h1 h2 => treeBlockF_at nb_1157_3 h1 h2)
theorem nj_1157_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) k = true := block_join nj_1157_3 (fun _ h1 h2 => treeBlockF_at nb_1157_4 h1 h2)
theorem nj_1157_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) k = true := block_join nj_1157_4 (fun _ h1 h2 => treeBlockF_at nb_1157_5 h1 h2)
theorem nj_1157_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) k = true := block_join nj_1157_5 (fun _ h1 h2 => treeBlockF_at nb_1157_6 h1 h2)
theorem nj_1157_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) k = true := block_join nj_1157_6 (fun _ h1 h2 => treeBlockF_at nb_1157_7 h1 h2)
theorem nj_1157_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) k = true := block_join nj_1157_7 (fun _ h1 h2 => treeBlockF_at nb_1157_8 h1 h2)
theorem nj_1157_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) k = true := block_join nj_1157_8 (fun _ h1 h2 => treeBlockF_at nb_1157_9 h1 h2)
theorem nj_1157_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) k = true := block_join nj_1157_9 (fun _ h1 h2 => treeBlockF_at nb_1157_10 h1 h2)
theorem nj_1157_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) k = true := block_join nj_1157_10 (fun _ h1 h2 => treeBlockF_at nb_1157_11 h1 h2)
theorem nj_1157_12 : ∀ k, 0 ≤ k → k < 194 → (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) k = true := block_join nj_1157_11 (fun _ h1 h2 => treeBlockF_at nb_1157_12 h1 h2)
theorem nc_1157 : ∀ k, 0 ≤ k → k < 194 → (dagCheckNodeF m_1157 g_1157 bds_1157 194 (dagTraceF m_1157 s_1157 7 f_1157) l_1157) k = true := nj_1157_12
theorem lb_1157 : LowerBin m_1157 s_1157 g_1157 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1157 sub_1157 gl_1157 rc_1157 nc_1157
def m_804 : Nat := packedNum_59
def s_804 : List Nat := [packedNum_60, packedNum_61, packedNum_62]
def g_804 : Nat := packedNum_63
def bds_804 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_804 : KnownBin bds_804 := by intro b hb; simp [bds_804] at hb
theorem sub_804 : ∀ b ∈ bds_804, m_804 &&& b.1 = b.1 := by intro b hb; simp [bds_804] at hb
theorem gl_804 : ∀ b ∈ bds_804, canon b.1 g_804 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_804] at hb
set_option maxRecDepth 10000 in
def f_804 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_804 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_804 : dagCheckRootsF m_804 g_804 bds_804 (dagRefF 1 (dagTraceF m_804 s_804 3 f_804) l_804 0) s_804 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_804_0 : treeBlockF 0 1 (dagCheckNodeF m_804 g_804 bds_804 1 (dagTraceF m_804 s_804 3 f_804) l_804) = true := by decide +kernel
theorem nc_804 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_804 g_804 bds_804 1 (dagTraceF m_804 s_804 3 f_804) l_804) k = true := (fun _ h1 h2 => treeBlockF_at nb_804_0 h1 h2)
theorem lb_804 : LowerBin m_804 s_804 g_804 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_804 sub_804 gl_804 rc_804 nc_804
def m_1036 : Nat := packedNum_64
def s_1036 : List Nat := [packedNum_65, packedNum_66, packedNum_67, 0x5555]
def g_1036 : Nat := packedNum_68
def bds_1036 : List (Nat × List Nat × Nat × Nat) := [(m_804, s_804, 4, g_804)]
theorem kn_1036 : KnownBin bds_1036 := by
  intro b hb; simp only [bds_1036, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_804
theorem sub_1036 : ∀ b ∈ bds_1036, m_1036 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1036, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1036 : ∀ b ∈ bds_1036, canon b.1 g_1036 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1036, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1036 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1036 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1036 : dagCheckRootsF m_1036 g_1036 bds_1036 (dagRefF 0 (dagTraceF m_1036 s_1036 4 f_1036) l_1036 0) s_1036 4 = true := by decide +kernel
theorem nc_1036 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1036 g_1036 bds_1036 0 (dagTraceF m_1036 s_1036 4 f_1036) l_1036) k = true := by omega
theorem lb_1036 : LowerBin m_1036 s_1036 g_1036 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1036 sub_1036 gl_1036 rc_1036 nc_1036
def m_798 : Nat := packedNum_69
def s_798 : List Nat := [packedNum_70, packedNum_71, packedNum_72]
def g_798 : Nat := packedNum_73
def bds_798 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_798 : KnownBin bds_798 := by intro b hb; simp [bds_798] at hb
theorem sub_798 : ∀ b ∈ bds_798, m_798 &&& b.1 = b.1 := by intro b hb; simp [bds_798] at hb
theorem gl_798 : ∀ b ∈ bds_798, canon b.1 g_798 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_798] at hb
set_option maxRecDepth 10000 in
def f_798 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_798 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_798 : dagCheckRootsF m_798 g_798 bds_798 (dagRefF 1 (dagTraceF m_798 s_798 3 f_798) l_798 0) s_798 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_798_0 : treeBlockF 0 1 (dagCheckNodeF m_798 g_798 bds_798 1 (dagTraceF m_798 s_798 3 f_798) l_798) = true := by decide +kernel
theorem nc_798 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_798 g_798 bds_798 1 (dagTraceF m_798 s_798 3 f_798) l_798) k = true := (fun _ h1 h2 => treeBlockF_at nb_798_0 h1 h2)
theorem lb_798 : LowerBin m_798 s_798 g_798 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_798 sub_798 gl_798 rc_798 nc_798
def m_1033 : Nat := packedNum_74
def s_1033 : List Nat := [packedNum_75, packedNum_76, packedNum_77, packedNum_21]
def g_1033 : Nat := packedNum_78
def bds_1033 : List (Nat × List Nat × Nat × Nat) := [(m_798, s_798, 4, g_798)]
theorem kn_1033 : KnownBin bds_1033 := by
  intro b hb; simp only [bds_1033, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_798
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
def m_961 : Nat := packedNum_79
def s_961 : List Nat := [packedNum_80, packedNum_81, packedNum_82, packedNum_59]
def g_961 : Nat := packedNum_83
def bds_961 : List (Nat × List Nat × Nat × Nat) := [(m_804, s_804, 4, g_804)]
theorem kn_961 : KnownBin bds_961 := by
  intro b hb; simp only [bds_961, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_804
theorem sub_961 : ∀ b ∈ bds_961, m_961 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_961, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_961 : ∀ b ∈ bds_961, canon b.1 g_961 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_961, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_961 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_961 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_961 : dagCheckRootsF m_961 g_961 bds_961 (dagRefF 0 (dagTraceF m_961 s_961 3 f_961) l_961 0) s_961 3 = true := by decide +kernel
theorem nc_961 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_961 g_961 bds_961 0 (dagTraceF m_961 s_961 3 f_961) l_961) k = true := by omega
theorem lb_961 : LowerBin m_961 s_961 g_961 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_961 sub_961 gl_961 rc_961 nc_961
def m_898 : Nat := packedNum_84
def s_898 : List Nat := [packedNum_85, packedNum_86, packedNum_39, packedNum_87]
def g_898 : Nat := packedNum_88
def bds_898 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_898 : KnownBin bds_898 := by intro b hb; simp [bds_898] at hb
theorem sub_898 : ∀ b ∈ bds_898, m_898 &&& b.1 = b.1 := by intro b hb; simp [bds_898] at hb
theorem gl_898 : ∀ b ∈ bds_898, canon b.1 g_898 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_898] at hb
set_option maxRecDepth 10000 in
def f_898 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_898 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_898 : dagCheckRootsF m_898 g_898 bds_898 (dagRefF 1 (dagTraceF m_898 s_898 3 f_898) l_898 0) s_898 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_898_0 : treeBlockF 0 1 (dagCheckNodeF m_898 g_898 bds_898 1 (dagTraceF m_898 s_898 3 f_898) l_898) = true := by decide +kernel
theorem nc_898 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_898 g_898 bds_898 1 (dagTraceF m_898 s_898 3 f_898) l_898) k = true := (fun _ h1 h2 => treeBlockF_at nb_898_0 h1 h2)
theorem lb_898 : LowerBin m_898 s_898 g_898 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_898 sub_898 gl_898 rc_898 nc_898
def m_885 : Nat := packedNum_89
def s_885 : List Nat := [packedNum_90, packedNum_91, packedNum_35, packedNum_92]
def g_885 : Nat := packedNum_93
def bds_885 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_885 : KnownBin bds_885 := by intro b hb; simp [bds_885] at hb
theorem sub_885 : ∀ b ∈ bds_885, m_885 &&& b.1 = b.1 := by intro b hb; simp [bds_885] at hb
theorem gl_885 : ∀ b ∈ bds_885, canon b.1 g_885 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_885] at hb
set_option maxRecDepth 10000 in
def f_885 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_885 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_885 : dagCheckRootsF m_885 g_885 bds_885 (dagRefF 1 (dagTraceF m_885 s_885 3 f_885) l_885 0) s_885 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_885_0 : treeBlockF 0 1 (dagCheckNodeF m_885 g_885 bds_885 1 (dagTraceF m_885 s_885 3 f_885) l_885) = true := by decide +kernel
theorem nc_885 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_885 g_885 bds_885 1 (dagTraceF m_885 s_885 3 f_885) l_885) k = true := (fun _ h1 h2 => treeBlockF_at nb_885_0 h1 h2)
theorem lb_885 : LowerBin m_885 s_885 g_885 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_885 sub_885 gl_885 rc_885 nc_885
def m_1125 : Nat := packedNum_94
def s_1125 : List Nat := [packedNum_95, packedNum_96, packedNum_97, packedNum_44, packedNum_64]
def g_1125 : Nat := packedNum_98
def bds_1125 : List (Nat × List Nat × Nat × Nat) := [(m_1036, s_1036, 5, g_1036), (m_1033, s_1033, 5, g_1033), (m_961, s_961, 4, g_961), (m_898, s_898, 4, g_898), (m_885, s_885, 4, g_885), (m_798, s_798, 4, g_798)]
theorem kn_1125 : KnownBin bds_1125 := by
  intro b hb; simp only [bds_1125, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1036
  · exact lb_1033
  · exact lb_961
  · exact lb_898
  · exact lb_885
  · exact lb_798
theorem sub_1125 : ∀ b ∈ bds_1125, m_1125 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1125, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1125 : ∀ b ∈ bds_1125, canon b.1 g_1125 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1125, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1125 : Nat → Nat × Nat := unpackForestF packedNum_99 3 10
set_option maxRecDepth 10000 in
def l_1125 : Nat → Nat → Option Nat := unpackLinksF packedNum_100 packedNum_101 7 3 10 3 4
set_option maxHeartbeats 0 in
theorem rc_1125 : dagCheckRootsF m_1125 g_1125 bds_1125 (dagRefF 8 (dagTraceF m_1125 s_1125 6 f_1125) l_1125 0) s_1125 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1125_0 : treeBlockF 0 8 (dagCheckNodeF m_1125 g_1125 bds_1125 8 (dagTraceF m_1125 s_1125 6 f_1125) l_1125) = true := by decide +kernel
theorem nc_1125 : ∀ k, 0 ≤ k → k < 8 → (dagCheckNodeF m_1125 g_1125 bds_1125 8 (dagTraceF m_1125 s_1125 6 f_1125) l_1125) k = true := (fun _ h1 h2 => treeBlockF_at nb_1125_0 h1 h2)
theorem lb_1125 : LowerBin m_1125 s_1125 g_1125 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1125 sub_1125 gl_1125 rc_1125 nc_1125
def m_840 : Nat := packedNum_102
def s_840 : List Nat := [packedNum_72, packedNum_103, packedNum_104]
def g_840 : Nat := packedNum_105
def bds_840 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_840 : KnownBin bds_840 := by intro b hb; simp [bds_840] at hb
theorem sub_840 : ∀ b ∈ bds_840, m_840 &&& b.1 = b.1 := by intro b hb; simp [bds_840] at hb
theorem gl_840 : ∀ b ∈ bds_840, canon b.1 g_840 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_840] at hb
set_option maxRecDepth 10000 in
def f_840 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_840 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_840 : dagCheckRootsF m_840 g_840 bds_840 (dagRefF 1 (dagTraceF m_840 s_840 3 f_840) l_840 0) s_840 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_840_0 : treeBlockF 0 1 (dagCheckNodeF m_840 g_840 bds_840 1 (dagTraceF m_840 s_840 3 f_840) l_840) = true := by decide +kernel
theorem nc_840 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_840 g_840 bds_840 1 (dagTraceF m_840 s_840 3 f_840) l_840) k = true := (fun _ h1 h2 => treeBlockF_at nb_840_0 h1 h2)
theorem lb_840 : LowerBin m_840 s_840 g_840 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_840 sub_840 gl_840 rc_840 nc_840
def m_1093 : Nat := packedNum_106
def s_1093 : List Nat := [packedNum_69, packedNum_107, packedNum_108, packedNum_102]
def g_1093 : Nat := packedNum_109
def bds_1093 : List (Nat × List Nat × Nat × Nat) := [(m_840, s_840, 4, g_840)]
theorem kn_1093 : KnownBin bds_1093 := by
  intro b hb; simp only [bds_1093, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_840
theorem sub_1093 : ∀ b ∈ bds_1093, m_1093 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1093, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1093 : ∀ b ∈ bds_1093, canon b.1 g_1093 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1093, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1093 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1093 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1093 : dagCheckRootsF m_1093 g_1093 bds_1093 (dagRefF 0 (dagTraceF m_1093 s_1093 4 f_1093) l_1093 0) s_1093 4 = true := by decide +kernel
theorem nc_1093 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1093 g_1093 bds_1093 0 (dagTraceF m_1093 s_1093 4 f_1093) l_1093) k = true := by omega
theorem lb_1093 : LowerBin m_1093 s_1093 g_1093 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1093 sub_1093 gl_1093 rc_1093 nc_1093
def m_1056 : Nat := packedNum_110
def s_1056 : List Nat := [packedNum_77, packedNum_111, packedNum_112, packedNum_15]
def g_1056 : Nat := packedNum_113
def bds_1056 : List (Nat × List Nat × Nat × Nat) := [(m_844, s_844, 4, g_844)]
theorem kn_1056 : KnownBin bds_1056 := by
  intro b hb; simp only [bds_1056, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_844
theorem sub_1056 : ∀ b ∈ bds_1056, m_1056 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1056, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1056 : ∀ b ∈ bds_1056, canon b.1 g_1056 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1056, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1056 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1056 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1056 : dagCheckRootsF m_1056 g_1056 bds_1056 (dagRefF 0 (dagTraceF m_1056 s_1056 3 f_1056) l_1056 0) s_1056 3 = true := by decide +kernel
theorem nc_1056 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1056 g_1056 bds_1056 0 (dagTraceF m_1056 s_1056 3 f_1056) l_1056) k = true := by omega
theorem lb_1056 : LowerBin m_1056 s_1056 g_1056 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1056 sub_1056 gl_1056 rc_1056 nc_1056
def m_1175 : Nat := packedNum_114
def s_1175 : List Nat := [packedNum_74, packedNum_115, packedNum_116, packedNum_110, packedNum_20]
def g_1175 : Nat := packedNum_117
def bds_1175 : List (Nat × List Nat × Nat × Nat) := [(m_1095, s_1095, 5, g_1095), (m_1093, s_1093, 5, g_1093), (m_1033, s_1033, 5, g_1033), (m_1056, s_1056, 4, g_1056), (m_844, s_844, 4, g_844)]
theorem kn_1175 : KnownBin bds_1175 := by
  intro b hb; simp only [bds_1175, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_1095
  · exact lb_1093
  · exact lb_1033
  · exact lb_1056
  · exact lb_844
theorem sub_1175 : ∀ b ∈ bds_1175, m_1175 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1175, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1175 : ∀ b ∈ bds_1175, canon b.1 g_1175 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1175, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1175 : Nat → Nat × Nat := unpackForestF packedNum_118 2 11
set_option maxRecDepth 10000 in
def l_1175 : Nat → Nat → Option Nat := unpackLinksF packedNum_119 packedNum_120 7 3 11 4 4
set_option maxHeartbeats 0 in
theorem rc_1175 : dagCheckRootsF m_1175 g_1175 bds_1175 (dagRefF 9 (dagTraceF m_1175 s_1175 6 f_1175) l_1175 0) s_1175 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1175_0 : treeBlockF 0 9 (dagCheckNodeF m_1175 g_1175 bds_1175 9 (dagTraceF m_1175 s_1175 6 f_1175) l_1175) = true := by decide +kernel
theorem nc_1175 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_1175 g_1175 bds_1175 9 (dagTraceF m_1175 s_1175 6 f_1175) l_1175) k = true := (fun _ h1 h2 => treeBlockF_at nb_1175_0 h1 h2)
theorem lb_1175 : LowerBin m_1175 s_1175 g_1175 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1175 sub_1175 gl_1175 rc_1175 nc_1175
def m_1097 : Nat := packedNum_121
def s_1097 : List Nat := [packedNum_59, packedNum_122, packedNum_123, packedNum_124]
def g_1097 : Nat := packedNum_125
def bds_1097 : List (Nat × List Nat × Nat × Nat) := [(m_804, s_804, 4, g_804)]
theorem kn_1097 : KnownBin bds_1097 := by
  intro b hb; simp only [bds_1097, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_804
theorem sub_1097 : ∀ b ∈ bds_1097, m_1097 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1097, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1097 : ∀ b ∈ bds_1097, canon b.1 g_1097 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1097, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1097 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1097 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1097 : dagCheckRootsF m_1097 g_1097 bds_1097 (dagRefF 0 (dagTraceF m_1097 s_1097 4 f_1097) l_1097 0) s_1097 4 = true := by decide +kernel
theorem nc_1097 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1097 g_1097 bds_1097 0 (dagTraceF m_1097 s_1097 4 f_1097) l_1097) k = true := by omega
theorem lb_1097 : LowerBin m_1097 s_1097 g_1097 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1097 sub_1097 gl_1097 rc_1097 nc_1097
def m_983 : Nat := packedNum_126
def s_983 : List Nat := [packedNum_82, packedNum_127, packedNum_128, packedNum_124]
def g_983 : Nat := packedNum_129
def bds_983 : List (Nat × List Nat × Nat × Nat) := [(m_840, s_840, 4, g_840)]
theorem kn_983 : KnownBin bds_983 := by
  intro b hb; simp only [bds_983, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_840
theorem sub_983 : ∀ b ∈ bds_983, m_983 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_983, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_983 : ∀ b ∈ bds_983, canon b.1 g_983 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_983, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_983 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_983 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_983 : dagCheckRootsF m_983 g_983 bds_983 (dagRefF 0 (dagTraceF m_983 s_983 4 f_983) l_983 0) s_983 4 = true := by decide +kernel
theorem nc_983 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_983 g_983 bds_983 0 (dagTraceF m_983 s_983 4 f_983) l_983) k = true := by omega
theorem lb_983 : LowerBin m_983 s_983 g_983 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_983 sub_983 gl_983 rc_983 nc_983
def m_1155 : Nat := packedNum_130
def s_1155 : List Nat := [packedNum_79, packedNum_131, packedNum_132, packedNum_126, packedNum_121]
def g_1155 : Nat := packedNum_133
def bds_1155 : List (Nat × List Nat × Nat × Nat) := [(m_1097, s_1097, 5, g_1097), (m_1093, s_1093, 5, g_1093), (m_983, s_983, 5, g_983), (m_961, s_961, 4, g_961), (m_804, s_804, 4, g_804)]
theorem kn_1155 : KnownBin bds_1155 := by
  intro b hb; simp only [bds_1155, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_1097
  · exact lb_1093
  · exact lb_983
  · exact lb_961
  · exact lb_804
theorem sub_1155 : ∀ b ∈ bds_1155, m_1155 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1155, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1155 : ∀ b ∈ bds_1155, canon b.1 g_1155 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1155, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1155 : Nat → Nat × Nat := unpackForestF packedNum_118 2 11
set_option maxRecDepth 10000 in
def l_1155 : Nat → Nat → Option Nat := unpackLinksF packedNum_119 packedNum_120 7 3 11 4 4
set_option maxHeartbeats 0 in
theorem rc_1155 : dagCheckRootsF m_1155 g_1155 bds_1155 (dagRefF 9 (dagTraceF m_1155 s_1155 6 f_1155) l_1155 0) s_1155 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1155_0 : treeBlockF 0 9 (dagCheckNodeF m_1155 g_1155 bds_1155 9 (dagTraceF m_1155 s_1155 6 f_1155) l_1155) = true := by decide +kernel
theorem nc_1155 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_1155 g_1155 bds_1155 9 (dagTraceF m_1155 s_1155 6 f_1155) l_1155) k = true := (fun _ h1 h2 => treeBlockF_at nb_1155_0 h1 h2)
theorem lb_1155 : LowerBin m_1155 s_1155 g_1155 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1155 sub_1155 gl_1155 rc_1155 nc_1155
def m_915 : Nat := packedNum_134
def s_915 : List Nat := [packedNum_91, packedNum_135, packedNum_30, packedNum_136]
def g_915 : Nat := packedNum_137
def bds_915 : List (Nat × List Nat × Nat × Nat) := [(m_602, s_602, 4, g_602)]
theorem kn_915 : KnownBin bds_915 := by
  intro b hb; simp only [bds_915, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_602
theorem sub_915 : ∀ b ∈ bds_915, m_915 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_915, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_915 : ∀ b ∈ bds_915, canon b.1 g_915 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_915, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_915 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_915 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_915 : dagCheckRootsF m_915 g_915 bds_915 (dagRefF 0 (dagTraceF m_915 s_915 4 f_915) l_915 0) s_915 4 = true := by decide +kernel
theorem nc_915 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_915 g_915 bds_915 0 (dagTraceF m_915 s_915 4 f_915) l_915) k = true := by omega
theorem lb_915 : LowerBin m_915 s_915 g_915 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_915 sub_915 gl_915 rc_915 nc_915
def m_1137 : Nat := packedNum_138
def s_1137 : List Nat := [packedNum_97, packedNum_139, packedNum_140, packedNum_25, packedNum_141]
def g_1137 : Nat := packedNum_142
def bds_1137 : List (Nat × List Nat × Nat × Nat) := [(m_987, s_987, 5, g_987), (m_983, s_983, 5, g_983), (m_915, s_915, 5, g_915), (m_1056, s_1056, 4, g_1056), (m_840, s_840, 4, g_840)]
theorem kn_1137 : KnownBin bds_1137 := by
  intro b hb; simp only [bds_1137, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_987
  · exact lb_983
  · exact lb_915
  · exact lb_1056
  · exact lb_840
theorem sub_1137 : ∀ b ∈ bds_1137, m_1137 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1137, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1137 : ∀ b ∈ bds_1137, canon b.1 g_1137 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1137, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1137 : Nat → Nat × Nat := unpackForestF packedNum_143 2 10
set_option maxRecDepth 10000 in
def l_1137 : Nat → Nat → Option Nat := unpackLinksF packedNum_119 packedNum_144 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_1137 : dagCheckRootsF m_1137 g_1137 bds_1137 (dagRefF 9 (dagTraceF m_1137 s_1137 6 f_1137) l_1137 0) s_1137 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1137_0 : treeBlockF 0 9 (dagCheckNodeF m_1137 g_1137 bds_1137 9 (dagTraceF m_1137 s_1137 6 f_1137) l_1137) = true := by decide +kernel
theorem nc_1137 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_1137 g_1137 bds_1137 9 (dagTraceF m_1137 s_1137 6 f_1137) l_1137) k = true := (fun _ h1 h2 => treeBlockF_at nb_1137_0 h1 h2)
theorem lb_1137 : LowerBin m_1137 s_1137 g_1137 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1137 sub_1137 gl_1137 rc_1137 nc_1137
def m_1177 : Nat := packedNum_145
def s_1177 : List Nat := [packedNum_64, packedNum_146, packedNum_147, packedNum_141, 0xffff]
def g_1177 : Nat := packedNum_148
def bds_1177 : List (Nat × List Nat × Nat × Nat) := [(m_1097, s_1097, 5, g_1097)]
theorem kn_1177 : KnownBin bds_1177 := by
  intro b hb; simp only [bds_1177, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1097
theorem sub_1177 : ∀ b ∈ bds_1177, m_1177 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1177, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1177 : ∀ b ∈ bds_1177, canon b.1 g_1177 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1177, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1177 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1177 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1177 : dagCheckRootsF m_1177 g_1177 bds_1177 (dagRefF 0 (dagTraceF m_1177 s_1177 5 f_1177) l_1177 0) s_1177 5 = true := by decide +kernel
theorem nc_1177 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1177 g_1177 bds_1177 0 (dagTraceF m_1177 s_1177 5 f_1177) l_1177) k = true := by omega
theorem lb_1177 : LowerBin m_1177 s_1177 g_1177 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1177 sub_1177 gl_1177 rc_1177 nc_1177
def m_1132 : Nat := packedNum_149
def s_1132 : List Nat := [packedNum_89, packedNum_150, packedNum_134, packedNum_34, packedNum_151]
def g_1132 : Nat := packedNum_152
def bds_1132 : List (Nat × List Nat × Nat × Nat) := [(m_979, s_979, 5, g_979)]
theorem kn_1132 : KnownBin bds_1132 := by
  intro b hb; simp only [bds_1132, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_979
theorem sub_1132 : ∀ b ∈ bds_1132, m_1132 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1132, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1132 : ∀ b ∈ bds_1132, canon b.1 g_1132 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1132, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1132 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1132 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1132 : dagCheckRootsF m_1132 g_1132 bds_1132 (dagRefF 0 (dagTraceF m_1132 s_1132 5 f_1132) l_1132 0) s_1132 5 = true := by decide +kernel
theorem nc_1132 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1132 g_1132 bds_1132 0 (dagTraceF m_1132 s_1132 5 f_1132) l_1132) k = true := by omega
theorem lb_1132 : LowerBin m_1132 s_1132 g_1132 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1132 sub_1132 gl_1132 rc_1132 nc_1132
def m_1136 : Nat := packedNum_153
def s_1136 : List Nat := [packedNum_84, packedNum_154, packedNum_155, packedNum_38, packedNum_156]
def g_1136 : Nat := packedNum_157
def bds_1136 : List (Nat × List Nat × Nat × Nat) := [(m_898, s_898, 4, g_898)]
theorem kn_1136 : KnownBin bds_1136 := by
  intro b hb; simp only [bds_1136, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_898
theorem sub_1136 : ∀ b ∈ bds_1136, m_1136 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1136, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1136 : ∀ b ∈ bds_1136, canon b.1 g_1136 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1136, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1136 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1136 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1136 : dagCheckRootsF m_1136 g_1136 bds_1136 (dagRefF 0 (dagTraceF m_1136 s_1136 4 f_1136) l_1136 0) s_1136 4 = true := by decide +kernel
theorem nc_1136 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1136 g_1136 bds_1136 0 (dagTraceF m_1136 s_1136 4 f_1136) l_1136) k = true := by omega
theorem lb_1136 : LowerBin m_1136 s_1136 g_1136 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1136 sub_1136 gl_1136 rc_1136 nc_1136
def m_893 : Nat := packedNum_150
def s_893 : List Nat := [packedNum_90, packedNum_135, packedNum_36, packedNum_158]
def g_893 : Nat := packedNum_159
def bds_893 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_893 : KnownBin bds_893 := by intro b hb; simp [bds_893] at hb
theorem sub_893 : ∀ b ∈ bds_893, m_893 &&& b.1 = b.1 := by intro b hb; simp [bds_893] at hb
theorem gl_893 : ∀ b ∈ bds_893, canon b.1 g_893 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_893] at hb
set_option maxRecDepth 10000 in
def f_893 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_893 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_893 : dagCheckRootsF m_893 g_893 bds_893 (dagRefF 1 (dagTraceF m_893 s_893 3 f_893) l_893 0) s_893 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_893_0 : treeBlockF 0 1 (dagCheckNodeF m_893 g_893 bds_893 1 (dagTraceF m_893 s_893 3 f_893) l_893) = true := by decide +kernel
theorem nc_893 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_893 g_893 bds_893 1 (dagTraceF m_893 s_893 3 f_893) l_893) k = true := (fun _ h1 h2 => treeBlockF_at nb_893_0 h1 h2)
theorem lb_893 : LowerBin m_893 s_893 g_893 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_893 sub_893 gl_893 rc_893 nc_893
def m_1129 : Nat := packedNum_160
def s_1129 : List Nat := [packedNum_95, packedNum_161, packedNum_139, packedNum_45, packedNum_146]
def g_1129 : Nat := packedNum_162
def bds_1129 : List (Nat × List Nat × Nat × Nat) := [(m_893, s_893, 4, g_893)]
theorem kn_1129 : KnownBin bds_1129 := by
  intro b hb; simp only [bds_1129, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_893
theorem sub_1129 : ∀ b ∈ bds_1129, m_1129 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1129, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1129 : ∀ b ∈ bds_1129, canon b.1 g_1129 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1129, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1129 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1129 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1129 : dagCheckRootsF m_1129 g_1129 bds_1129 (dagRefF 0 (dagTraceF m_1129 s_1129 4 f_1129) l_1129 0) s_1129 4 = true := by decide +kernel
theorem nc_1129 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1129 g_1129 bds_1129 0 (dagTraceF m_1129 s_1129 4 f_1129) l_1129) k = true := by omega
theorem lb_1129 : LowerBin m_1129 s_1129 g_1129 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1129 sub_1129 gl_1129 rc_1129 nc_1129
def m_1191 : Nat := packedNum_11
def s_1191 : List Nat := [packedNum_94, packedNum_160, packedNum_163, packedNum_138, packedNum_43, packedNum_145]
def g_1191 : Nat := packedNum_164
def bds_1191 : List (Nat × List Nat × Nat × Nat) := [(m_1157, s_1157, 8, g_1157), (m_1125, s_1125, 7, g_1125), (m_1175, s_1175, 7, g_1175), (m_1155, s_1155, 7, g_1155), (m_1137, s_1137, 7, g_1137), (m_1177, s_1177, 6, g_1177), (m_1132, s_1132, 6, g_1132), (m_1136, s_1136, 5, g_1136), (m_1129, s_1129, 5, g_1129), (m_1097, s_1097, 5, g_1097), (m_1036, s_1036, 5, g_1036), (m_1033, s_1033, 5, g_1033), (m_915, s_915, 5, g_915), (m_1056, s_1056, 4, g_1056), (m_885, s_885, 4, g_885), (m_893, s_893, 4, g_893), (m_898, s_898, 4, g_898)]
theorem kn_1191 : KnownBin bds_1191 := by
  intro b hb; simp only [bds_1191, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1157
  · exact lb_1125
  · exact lb_1175
  · exact lb_1155
  · exact lb_1137
  · exact lb_1177
  · exact lb_1132
  · exact lb_1136
  · exact lb_1129
  · exact lb_1097
  · exact lb_1036
  · exact lb_1033
  · exact lb_915
  · exact lb_1056
  · exact lb_885
  · exact lb_893
  · exact lb_898
theorem sub_1191 : ∀ b ∈ bds_1191, m_1191 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1191, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1191 : ∀ b ∈ bds_1191, canon b.1 g_1191 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1191, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1191 : Nat → Nat × Nat := unpackForestF packedNum_169 9 11
set_option maxRecDepth 10000 in
def l_1191 : Nat → Nat → Option Nat := unpackLinksF packedNum_173 packedNum_181 15 5 11 9 6
set_option maxHeartbeats 0 in
theorem rc_1191 : dagCheckRootsF m_1191 g_1191 bds_1191 (dagRefF 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191 0) s_1191 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_0 : treeBlockF 0 16 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_1 : treeBlockF 16 32 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_2 : treeBlockF 32 48 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_3 : treeBlockF 48 64 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_4 : treeBlockF 64 80 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_5 : treeBlockF 80 96 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_6 : treeBlockF 96 112 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_7 : treeBlockF 112 128 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_8 : treeBlockF 128 144 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_9 : treeBlockF 144 160 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_10 : treeBlockF 160 176 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_11 : treeBlockF 176 192 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_12 : treeBlockF 192 208 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_13 : treeBlockF 208 224 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_14 : treeBlockF 224 240 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_15 : treeBlockF 240 256 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_16 : treeBlockF 256 272 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_17 : treeBlockF 272 288 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_18 : treeBlockF 288 304 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_19 : treeBlockF 304 320 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_20 : treeBlockF 320 336 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_21 : treeBlockF 336 352 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1191_22 : treeBlockF 352 363 (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) = true := by decide +kernel
theorem nj_1191_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1191_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1191_1 h1 h2)
theorem nj_1191_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_1 (fun _ h1 h2 => treeBlockF_at nb_1191_2 h1 h2)
theorem nj_1191_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_2 (fun _ h1 h2 => treeBlockF_at nb_1191_3 h1 h2)
theorem nj_1191_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_3 (fun _ h1 h2 => treeBlockF_at nb_1191_4 h1 h2)
theorem nj_1191_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_4 (fun _ h1 h2 => treeBlockF_at nb_1191_5 h1 h2)
theorem nj_1191_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_5 (fun _ h1 h2 => treeBlockF_at nb_1191_6 h1 h2)
theorem nj_1191_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_6 (fun _ h1 h2 => treeBlockF_at nb_1191_7 h1 h2)
theorem nj_1191_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_7 (fun _ h1 h2 => treeBlockF_at nb_1191_8 h1 h2)
theorem nj_1191_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_8 (fun _ h1 h2 => treeBlockF_at nb_1191_9 h1 h2)
theorem nj_1191_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_9 (fun _ h1 h2 => treeBlockF_at nb_1191_10 h1 h2)
theorem nj_1191_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_10 (fun _ h1 h2 => treeBlockF_at nb_1191_11 h1 h2)
theorem nj_1191_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_11 (fun _ h1 h2 => treeBlockF_at nb_1191_12 h1 h2)
theorem nj_1191_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_12 (fun _ h1 h2 => treeBlockF_at nb_1191_13 h1 h2)
theorem nj_1191_14 : ∀ k, 0 ≤ k → k < 240 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_13 (fun _ h1 h2 => treeBlockF_at nb_1191_14 h1 h2)
theorem nj_1191_15 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_14 (fun _ h1 h2 => treeBlockF_at nb_1191_15 h1 h2)
theorem nj_1191_16 : ∀ k, 0 ≤ k → k < 272 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_15 (fun _ h1 h2 => treeBlockF_at nb_1191_16 h1 h2)
theorem nj_1191_17 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_16 (fun _ h1 h2 => treeBlockF_at nb_1191_17 h1 h2)
theorem nj_1191_18 : ∀ k, 0 ≤ k → k < 304 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_17 (fun _ h1 h2 => treeBlockF_at nb_1191_18 h1 h2)
theorem nj_1191_19 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_18 (fun _ h1 h2 => treeBlockF_at nb_1191_19 h1 h2)
theorem nj_1191_20 : ∀ k, 0 ≤ k → k < 336 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_19 (fun _ h1 h2 => treeBlockF_at nb_1191_20 h1 h2)
theorem nj_1191_21 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_20 (fun _ h1 h2 => treeBlockF_at nb_1191_21 h1 h2)
theorem nj_1191_22 : ∀ k, 0 ≤ k → k < 363 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := block_join nj_1191_21 (fun _ h1 h2 => treeBlockF_at nb_1191_22 h1 h2)
theorem nc_1191 : ∀ k, 0 ≤ k → k < 363 → (dagCheckNodeF m_1191 g_1191 bds_1191 363 (dagTraceF m_1191 s_1191 9 f_1191) l_1191) k = true := nj_1191_22
theorem lb_1191 : LowerBin m_1191 s_1191 g_1191 10 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1191 sub_1191 gl_1191 rc_1191 nc_1191
def m_1196 : Nat := packedNum_182
def s_1196 : List Nat := [packedNum_7, packedNum_8, packedNum_9, packedNum_10, packedNum_11, packedNum_12, packedNum_13]
def g_1196 : Nat := packedNum_14
def bds_1196 : List (Nat × List Nat × Nat × Nat) := [(m_1191, s_1191, 10, g_1191)]
theorem kn_1196 : KnownBin bds_1196 := by
  intro b hb; simp only [bds_1196, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1191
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

def wg : List Gate := [⟨.and, [1, 6]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [2, 11]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.not, [17]⟩]
def witness : Circuit := ⟨wg, 18⟩
theorem witness_fan : FanInTwo witness := by simp [FanInTwo, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = targetTable.testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.V_meta_97154__k12

theorem PEqualNP.Outside.V_meta_97154__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (109100908792502921709153026447857527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (109100908792502921709153026447857527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_97154__k12.witness, PEqualNP.Outside.V_meta_97154__k12.witness_fan, by decide +kernel, PEqualNP.Outside.V_meta_97154__k12.witness_eval⟩
  · exact PEqualNP.Outside.V_meta_97154__k12.size_from_lowerBin_not PEqualNP.Outside.V_meta_97154__k12.targetTable 11 PEqualNP.Outside.V_meta_97154__k12.root_lb (by decide +kernel) (by decide +kernel)
