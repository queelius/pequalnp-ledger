import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92010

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
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xeea8c800, 0xeee8e8e0])
set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc20b800f, 0x7086e109, 0xdc29b852, 0x46106c18, 0x51849b08, 0xa3a146c2, 0x29285230, 0x8d25188c, 0xc391869e, 0xa8f4a1e8, 0x6a453489, 0x1e924d24, 0xc8c5518a, 0xba517462, 0x346a6134, 0x4e269a4d, 0x44048753, 0x319a4243, 0x4c8268e9, 0x13369a51, 0x1d])
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1e00b001, 0xfc1781f0, 0x715f09e0, 0x42e45c0b, 0x5e03b17, 0xbd17a0f, 0x17e2fc1f, 0x10460840, 0x21842184, 0xc418630c, 0x8c118228, 0x1c238461, 0x384708e1, 0x708e11c2, 0xe11c2384, 0x8])
set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x417000f, 0xc370827, 0x15371127, 0x1c361a37, 0x25362046, 0x2e362946, 0x3646323a, 0x1c163a4a, 0x41253c46, 0x453d2d35, 0x4f464a46, 0x2016534a, 0x55353c26, 0x594d3545, 0x4e455e35, 0x2415624d, 0x2c354025, 0x6946643d, 0x73466e46, 0x2815774a, 0x34455435, 0x6926784d, 0x72457e35, 0x4825824d, 0x4c455c35, 0x6d25844d, 0x71457d35, 0x8c24894d, 0x8c249034, 0x97489034, 0x9d349a4c, 0x9c348c14, 0x9014a14c, 0xa5349c24, 0xa84ca534, 0xa524])
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050000])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030000])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0000])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1070000])
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5000500])
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3000300])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1000700])
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc000c])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc0c])
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4040c])
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x2020202])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x2020a])
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x107070f])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1117171f])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x107070f, 0x107070f])
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaaaaaaaa])
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020202, 0x2020202])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020a, 0x2020a])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220022, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x200aa, 0x2000a])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2222, 0x2222])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222, 0x20202])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x222aa, 0x2020a])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xbca4601f, 0x54f2a194, 0xe2570c86, 0x89])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x970c4681, 0x40810203])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xbca4601f, 0x14f6a1a4, 0xe6572c87, 0xe9])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcccccccc])
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040404, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c, 0xc000c])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c, 0xc0c])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040c, 0x4040c])
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4444, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc, 0xcc])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4cc, 0x40c])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440044, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440444, 0x40404])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4404cc, 0x4040c])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaca4601f, 0x6432a194, 0x42570c9e, 0xa9])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x870c4681, 0x408101cb])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaca4601f, 0x2436a1a4, 0x46572c9f, 0xe9])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x170000])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff0000])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11170000])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550000, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330000, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0000, 0xf0000])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x570000, 0x170000])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050000, 0x5050000])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030000, 0x3030000])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1070000, 0x1070000])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11570000, 0x11170000])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4774301f, 0x874f74b7, 0xd50a3893, 0xe50])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x874a8601, 0x48912244, 0x24])
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x71d0c01f, 0x4f3d2cb4, 0xa3854e13, 0x22507541])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1700])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11001700])
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3300, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3700, 0x1700])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000500, 0x5000500])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000300, 0x3000300])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1000700, 0x1000700])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11003700, 0x11001700])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x17001f])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5700ff, 0x17001f])
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x171f])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x37ff, 0x171f])
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30f0, 0x1010])
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x105030f0, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_160 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11133333, 0x11131313])
set_option maxRecDepth 10000 in
def packedNum_161 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11551555, 0x11151515])
set_option maxRecDepth 10000 in
def packedNum_162 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500050, 0x500050])
set_option maxRecDepth 10000 in
def packedNum_163 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300030, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_164 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000f0, 0x100010])
set_option maxRecDepth 10000 in
def packedNum_165 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_166 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x115737ff, 0x1117171f])
set_option maxRecDepth 10000 in
def packedNum_167 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1b00003f, 0x20e8004, 0x70012460, 0x49580092, 0x24bc00, 0x3f001266, 0x4a18009, 0x600251c0, 0x94f00129, 0x4a9800, 0xb600255c, 0x95f0012, 0xc0051980, 0x4860028f, 0xa47001, 0x3c005258, 0x14a60029, 0x800a5700, 0x97c0052d, 0x1686002, 0x9800b4b0, 0x2d6c005a, 0x18a600, 0x2d800c57, 0x317c006, 0x70020260, 0x80d80101, 0x407c00, 0x47002086, 0x8258010, 0x600413c0, 0x570020a, 0x82d801, 0x8600417c, 0x11470022, 0xc008a580, 0x2a600453, 0x1157002, 0x7c008ad8, 0x28a60045, 0x80145700, 0x17c00a2d, 0x3246005, 0x58019270, 0x64bc00c9, 0x328600, 0xa5801947, 0x653c00c, 0x70032a60, 0xcad80195, 0x657c00, 0x47003486, 0xd25801a, 0x600693c0, 0xa570034a, 0xd2d801, 0xa600697c, 0x1c570038, 0xc00e2d80, 0x29c00717, 0x2156004, 0x4c010b30, 0x48b60091, 0x80246300])
set_option maxRecDepth 10000 in
def packedNum_168 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x58c01235, 0x4ace009, 0x780256b0, 0xa0c8012b, 0x507c00, 0xb5002966, 0xa958014, 0x54b40, 0x5a0802b4, 0xad0801, 0x49005686, 0x15a7002b, 0xc00ad4c0, 0xb5a0056a, 0x15ad802, 0xcc00ad8c, 0x2b6a0056, 0xc015b580, 0x8b600b14, 0x2c63005, 0x8c016358, 0x5ace00b5, 0x802d6b00, 0x4d8016b7, 0x629c00c, 0x30031560, 0xc998018b, 0x68a600, 0x3180345b, 0xd1ac01a, 0x7006ac60, 0xab580356, 0xd5bc01, 0x5600749c, 0x1d33003a, 0x600ed580, 0xc5b0078a, 0x1e31803, 0xc600f1ac, 0x3d67007a, 0xc01eb580, 0x26c00f5b, 0x4156008, 0x98020b30, 0x86820109, 0x80435300, 0xd8c021ad, 0x86d6010, 0x38045630, 0x15ac022b, 0x8ade01, 0xb5004966, 0x128d4024, 0xf0094ae0, 0x533804a5, 0x129bc02, 0x570096ac, 0x25ad004b, 0xc012d7c0, 0xb670096c, 0x25b5004, 0xc6012dbc, 0x4d67009a, 0xc026b580])
set_option maxRecDepth 10000 in
def packedNum_169 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2680135b, 0x513600a, 0x380289e0, 0xa2cc0145, 0x80534300, 0xdac029b1, 0xa8c6014, 0x300546b0, 0x65a802cb, 0xb47e01, 0x2e805a47, 0x1699c02d, 0xb00b4de0, 0xda8805b4, 0x16d4c02, 0x6b00b6c6, 0x2e33805b, 0x60171bc0, 0xd6600bac, 0x2eb5005, 0x6c0175ac, 0x614e00c2, 0x8030ab00, 0x4cc01859, 0x634300c, 0x8c031ad8, 0xc6d6018d, 0x80645b00, 0x1ac03231, 0xcace019, 0xf80656f0, 0xa9140351, 0xd4ce01, 0xa4806a6f, 0x1ad8c035, 0x600d6d60, 0x89b006c6, 0x1c53803, 0x4300e2ac, 0x39a98073, 0x601cd6c0, 0x45b00e8a, 0x3c31007, 0x7e01e1b8, 0x7a4700f4, 0xc03d2780, 0x4da01e95, 0x7b4300f, 0x6c03da58, 0xf6c201ed, 0x807b6300, 0x16c03e2b, 0xf8c601f, 0x7807c6d0, 0x4d803e3, 0x1029c02, 0xb3008156, 0x20d0c040, 0xb0106a60, 0x1b580835, 0x2114c04, 0x6b0108b6, 0x42b38084, 0xe0215ac0])
set_option maxRecDepth 10000 in
def packedNum_170 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa4701147, 0x4527808, 0x86022954, 0x8b4b0116, 0x4045ac80, 0x24a02315, 0x9256012, 0x58049330, 0x2ac6024d, 0x80956701, 0x5bc04ab5, 0x1326a025, 0xd009a560, 0x6d5804d2, 0x136ae02, 0xaf809b5a, 0x26d9804d, 0xa0136ce0, 0xdb7809b6, 0x2758c04, 0x6b013ace, 0x4eb7809d, 0xc0284940, 0x26601449, 0x523180a, 0xa40291ac, 0xa85e0150, 0x8054ae80, 0x4d402a99, 0xab4b015, 0x4c055a88, 0x56c602ad, 0x80ab6b01, 0x1bc05633, 0x15ac602b, 0x500ad660, 0xb5ac056b, 0x1624a02, 0x2b00b24e, 0x2c998059, 0xb0166cc0, 0xa3180b45, 0x2d1ac05, 0x6f016ace, 0x5ca280b5, 0x602ed240, 0xb6b0176c, 0x5e3300b, 0x4a030490, 0xc1280182, 0x80612700, 0x8a603095, 0xc45b018, 0xc064b68, 0x9696032d, 0x80cb5b01, 0xd8c065b0, 0x198ae032, 0x180cc5b0, 0x31b40663, 0x198de03, 0x2700d125, 0x34958069, 0x301a4cc0])
set_option maxRecDepth 10000 in
def packedNum_171 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa2d80d45, 0x351ac06, 0x6b01aace, 0x6caa80d5, 0x6036d0c0, 0xb5901b69, 0x6e2a80d, 0x6a0384d4, 0xe36601c4, 0x40749980, 0x26e03a4d, 0xe93b01d, 0xcc0749f8, 0xd46a03a8, 0x80ea3701, 0x8fc0751d, 0x1d6c603a, 0x380eb660, 0xada8075b, 0x1d6d603, 0x3500eb6f, 0x3b59c076, 0x501dade0, 0x91a80f13, 0x3cd5807, 0x3501f266, 0x7c9b80f9, 0xe03e4ec0, 0xa3301f27, 0x7d1a80f, 0x7603e8dc, 0xfa3f01f4, 0x807da980, 0x6ae03ed5, 0xfb5b01f, 0x9c07daf8, 0xfad603f5, 0x81014401, 0x520080a2, 0x20488040, 0x40102450, 0xd200812, 0x2069204, 0xb3810963, 0x425ac084, 0xf0212da0, 0x53181096, 0x4299c08, 0x6d0214d6, 0x8537810a, 0x6042d840, 0xb6b0216c, 0x88a2810, 0x92044914, 0x14660226, 0x408caa81, 0x6b204695, 0x1203c023, 0x980902b0, 0x4ac60481, 0x81256702, 0x5bc092b5, 0x250cc049, 0xb01286a0])
set_option maxRecDepth 10000 in
def packedNum_172 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa568094a, 0x2546004, 0x20012a31, 0x4a904095, 0x60254a60, 0x52d012a5, 0x4a96c09, 0x660254c6, 0x9535012a, 0x604a9ac0, 0xd67025ac, 0x96b5812, 0x4c04b5bc, 0x30560260, 0x80983301, 0xac604c59, 0x13567026, 0xbc09ab58, 0x72ac04d5, 0x1396602, 0x58c09d2b, 0x27ace04f, 0x7813d6b0, 0x9009eb, 0x2804c05, 0x1e01402c, 0x501980a0, 0xb0284c60, 0x43301426, 0x521a80a, 0x5d02928e, 0xa4b38149, 0x525bc0, 0xa520294a, 0xa633814, 0xc60531bc, 0x4d66029a, 0xc0a6b501, 0x4c0535a, 0x1505602a, 0x980a8330, 0xa4b60545, 0x81526302, 0x59c0a935, 0x2aade055, 0x38159450, 0x65bc0acb, 0x2b69005, 0x13015c66, 0x581580b0, 0xb02c4a60, 0x4a381625, 0x5a53c0b, 0x6d02d2ae, 0xb5b00169, 0xe05ad880, 0xc5b02d8a, 0xb631816, 0xde05b1b4, 0x702602d8, 0x80b81e01, 0xcc05c15, 0x1725302e, 0xac0b92d8])
set_option maxRecDepth 10000 in
def packedNum_173 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xeace05c9, 0x81756b02, 0x53c0bca3, 0x2f2aa05e, 0xa817a580, 0x540be2, 0x302cc06, 0xb301885d, 0x625a80c4, 0x20316a00, 0x633818b5, 0x631bc0c, 0x66031ac6, 0xc6b5018d, 0xa0635ac0, 0x13c03202, 0xc8ab019, 0xcc064598, 0x95670324, 0x40cab781, 0x49006611, 0x19c66033, 0x540d00a0, 0x40300680, 0x1a13c03, 0x1b40d0ab, 0x354c006a, 0xb81aa620, 0xb16c0d62, 0x358c606, 0x3781ac6d, 0x6c0540d6, 0x60362ac0, 0xab381b16, 0x6d5ac0d, 0x580370aa, 0xde2a81bb, 0xa0701100, 0x4803808, 0xe0a201c, 0x90070514, 0xc2480382, 0xc0e1a401, 0xce07218, 0x1c86b039, 0xbc0e4368, 0x92c60721, 0x81c96703, 0x5b40e4b5, 0x392de072, 0x101ca600, 0x41140e53, 0x3a28a07, 0x2a81d466, 0x765540ec, 0x603c2ac0, 0x2b181e16, 0x7959c0f, 0x6f03cad6, 0xf41e01e5, 0x407a5a80, 0xb4003d4b, 0xf5ad01e, 0xc607ada8])
set_option maxRecDepth 10000 in
def packedNum_174 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xed6703da, 0xc0f6b581, 0x2ac07b5b, 0x1f16603e, 0x8c0f9330, 0xeace07d5, 0x81f56b03, 0x9580fab7, 0x3f4cc07e, 0x181fb560, 0xf59c0feb, 0x3fad607, 0x9a01fd6f, 0x804f0100, 0x30402cc0, 0x1b582036, 0x825a810, 0x6704148e, 0x537820a, 0xe08319c1, 0xd6a0418d, 0x108b3020, 0xb6084998, 0x13630426, 0xc109b582, 0xade08559, 0x21844042, 0xbc10d338, 0x38cc0869, 0x82215604, 0xd6c111a9, 0x450d8088, 0x7822a470, 0xa95c1152, 0x458ae08, 0x36822c5b, 0x8c558116, 0xb0466a60, 0x9b582335, 0x8d59c11, 0x47046ad6, 0x1d27823a, 0xc08f1541, 0x85c0484c, 0x12535024, 0xde09319c, 0x4d6a0498, 0x81293302, 0xace094d9, 0x2556f04a, 0x9012e330, 0xc2500984, 0x82625604, 0x16c1362b, 0x4d8da09b, 0x38272560, 0xd5ac13ab, 0x4f0a809, 0x22027c55, 0xa0510140, 0x40502900, 0x12402824, 0xa0d2014, 0x670512c6])
set_option maxRecDepth 10000 in
def packedNum_175 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44b58289, 0x60a25bc1, 0xa670514c, 0x14535828, 0xcc0a29bc, 0xa3560528, 0x8151ad02, 0x6d40a8d9, 0x2a563054, 0xac152b38, 0x4ade0a95, 0x82ab5105, 0xdac155a9, 0x558c40aa, 0x302ac6e0, 0xb5a8156b, 0x566960a, 0xb182b361, 0xad144159, 0xd0568b20, 0xca202b46, 0xaf1d815, 0x76058288, 0x623d02c4, 0x80b15e81, 0xc6605928, 0x168a202c, 0xa80b5198, 0xdc5805b2, 0x16e2c82, 0x2fc0b85f, 0x2e27e05c, 0xc4171bf0, 0xd2a80b91, 0x2ec5905, 0x590176bb, 0x5e8d20bc, 0xd02fb400, 0xeda817da, 0x5face0b, 0xad030340, 0xc0da8181, 0x6060ace0, 0x51803094, 0xc28c818, 0x57061494, 0x892d030c, 0x40c4d001, 0x35a06268, 0x18a29831, 0xd60c516c, 0x15670628, 0x18ab583, 0x4640c68c, 0x31a6a063, 0x18e338, 0x46840c8d, 0x83236a06, 0x18c1922d, 0x648d60c9, 0x78325670, 0xa098192b, 0x650540c, 0x23832a43])
set_option maxRecDepth 10000 in
def packedNum_176 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xca92c195, 0x306549e0, 0x52b832a5, 0xca96c19, 0x530654be, 0x962b832c, 0xe0cb16c1, 0x260658b, 0x1992b833, 0xa40cc99c, 0x345a0668, 0x819a3103, 0xace0cd1a, 0x33a56066, 0x6819d2b8, 0x74be0ce9, 0x833a6606, 0x9a819d33, 0x674de0ce, 0xd033c520, 0xf18819e2, 0x678d40c, 0xb3833d63, 0xcf5ac19e, 0x6067ade0, 0x13b03426, 0xd11881a, 0x720688d4, 0xa23d0344, 0x40d29301, 0xc5a0698a, 0x1a631034, 0xce0d31a8, 0x5356069a, 0xc1a9b303, 0x4980d559, 0x35a7606b, 0x401ae390, 0xc6a20d8d, 0x3656806, 0x9381b2b5, 0x6d4cc0da, 0x5836a6a0, 0xb5881b63, 0x6dadc0d, 0x3d03727a, 0xde9301ba, 0x6f4cc0, 0x1b083836, 0xe11b01c, 0x4e0708da, 0xc52b038a, 0x20e316c1, 0xd69071ac, 0x1cda4038, 0x900e71d8, 0xa4760746, 0x81d5a403, 0x6900eb19, 0x3b466076, 0x601ddac0, 0x86e00ef1, 0x3c37107, 0xdf81e1b9])
set_option maxRecDepth 10000 in
def packedNum_177 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x796b00f0, 0x403cd760, 0x6d081e9b, 0x7c6ac0f, 0xb183e366, 0xf959c1f2, 0xf07cad60, 0x5a883e56, 0xfadac1f, 0x4b07dad4, 0xf9b083f3, 0x60fd1b41, 0xb4b07f68, 0x1fdad83f, 0xb60ff15c, 0x47607f8, 0x82063b04, 0x8cc10519, 0x42458083, 0xc8214bf0, 0x56fc10ad, 0x4357608, 0xd98221ab, 0x88ac6110, 0x58445670, 0x15bc222b, 0x896a211, 0xb5044b6b, 0x14d2c226, 0xd08a6c21, 0xda584546, 0x116d8c22, 0x6708b6d6, 0x2e37845c, 0xc1191d82, 0x46608d8e, 0x23e33047, 0xe4121160, 0x897e0912, 0x82453f04, 0x2cc1255d, 0x4a25a094, 0x68251350, 0x46d4128d, 0x84a56709, 0x598252b5, 0x954a612a, 0x304aa6b0, 0xb1a82563, 0x95acc12, 0x2584ad6a, 0x2c98c259, 0xd0968aa1, 0xa3684b45, 0x12e5b825, 0x5b0978ae, 0x5e3184bc, 0x612f1bc2, 0x567098ac, 0x262b584c, 0x681315bc, 0xcb760992, 0x82689a04, 0x268134dd])
set_option maxRecDepth 10000 in
def packedNum_178 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4da3409b, 0xd026db30, 0xc6cc1384, 0x4e95409, 0xd602752a, 0x9d8b013a, 0xf04f17c0, 0xd1c0278b, 0x9e8e413, 0xbb04f954, 0x4059027e, 0x60a04c81, 0x62b850a4, 0x1444d828, 0x5a0a26ac, 0x8ab38513, 0xe1455ac2, 0xd6b0a3ac, 0x291b6051, 0xf4148dd8, 0x2b540a4c, 0x8296bb05, 0x6f814cd5, 0x5357d0a6, 0x9429db20, 0x8acc14f5, 0x5456a0a, 0xd982a9ab, 0xab4a8154, 0x7855d760, 0x91b42b13, 0xadafa15, 0xb3057356, 0x5f5942b9, 0x40b04a81, 0x22c05835, 0x162dc82c, 0x7e0b16f8, 0xc9aa058b, 0x81655d82, 0x220b36c, 0x2d01705a, 0xa61688cc, 0xa25b0b44, 0xc2d1a985, 0x484168d6, 0x5aa620b5, 0x82d5350, 0x56d416ad, 0x85b3530b, 0x98c2d9ad, 0xb74d616e, 0x505bb660, 0xf1a82ddb, 0xb846616, 0xb085c263, 0x70d8c2e1, 0x40b92681, 0x91a05d13, 0x174d782e, 0x5e0bb268, 0xf0a205db, 0x217a5102, 0x95e0be48])
set_option maxRecDepth 10000 in
def packedNum_179 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2fda885f, 0xd817ed4c, 0x3760c06, 0xc3033d06, 0xae018559, 0x625680c3, 0x98316300, 0x66ce18cd, 0x86336a0c, 0x188319b7, 0xc6ace18d, 0xb06356f0, 0xf9c831db, 0xc7cf418, 0xb6064354, 0x92db0321, 0x80caad01, 0x236065d7, 0x19a9b033, 0x610cd6c0, 0x3636866b, 0xc19cd243, 0x25a0d02c, 0x341a1068, 0xce1a0da8, 0x89660d0a, 0xc3452d86, 0x4d61a298, 0x68b660d1, 0x68345b50, 0x1ace1a31, 0x868d6f0d, 0x8cc349a8, 0xd36a21a6, 0x869b590, 0x715434db, 0xd38ba1a, 0x3706a062, 0xa85b8350, 0x40d46c61, 0x51a06a93, 0x1aadd835, 0x5e0d6468, 0x5c9a06b3, 0xc1ae8d03, 0x1340d76b, 0x361af06c, 0x881b2910, 0xd2440da2, 0x36ca206, 0x8e21b89f, 0x6ea640dc, 0x50376348, 0xeaec1bcd, 0x7047c0d, 0xd9838632, 0xe26d41c4, 0xa07146a0, 0x6d9038da, 0xe46a81c, 0xb0872a6f, 0xcad8c395, 0x20e64b41, 0x9ad07334])
set_option maxRecDepth 10000 in
def packedNum_180 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1ce94c39, 0x560e74b6, 0x9dad073b, 0x61cf1683, 0x2530e846, 0x3a1a8874, 0x681d0d4c, 0x51340e92, 0x3a9af07, 0x6bc1d64d, 0x761440eb, 0xb43b4a20, 0xf6da1dd1, 0x783560e, 0x5f43c1be, 0xf1ae01e1, 0x387947c0, 0x91ac3d23, 0xf56c81e, 0x3807ab7c, 0xeb5f03d6, 0xc0f66e01, 0xabe07b37, 0x1ef1c03d, 0x570f86ac, 0xe1af87c3, 0x61f159c3, 0xb560f8ad, 0x3e6b887c, 0xd81f35f4, 0xdd7c0fa8, 0x43f12207, 0x4b41fad6, 0x7fa6a0ff, 0x683fda10, 0xface1fed, 0x87fd6b0f, 0x96c40129, 0x4d6200, 0xd0803561, 0x11a8401a, 0x100ace20, 0x1988056b, 0x2d44405, 0xa1018cc2, 0x9b0880c6, 0x2064d040, 0x66103468, 0x109a081b, 0xc2088d04, 0x9341046b, 0x4151a082, 0x6820ad78, 0x335e1064, 0x41ca208, 0x28820e91, 0x84a44108, 0xc44293e0, 0xb4a82151, 0x85c5910, 0x594431b2, 0xdad0219, 0x20874641, 0xdd0441b])
set_option maxRecDepth 10000 in
def packedNum_181 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1116c822, 0x34088b68, 0x24d58446, 0xa1136c22, 0x13508a25, 0x228d5845, 0x6f114ace, 0x54a988a5, 0x422b1984, 0xd661158d, 0x456b508a, 0x8c22c58c, 0xb4551164, 0x445a2e88, 0x4bc22d1b, 0x8bc67117, 0x8c45e378, 0x7ad622f5, 0x8c15811, 0xd504612a, 0x188b0230, 0xf08ca7c1, 0x31c04653, 0x1198e423, 0xaa08d254, 0x355d8469, 0x711b4c82, 0x2b788e56, 0x23a99847, 0x3611d8ce, 0x79b308f2, 0xe23cda84, 0x56f11eac, 0x47caf88f, 0xd423f598, 0x67a11fa, 0x8485ab09, 0xaec242d9, 0x91c6d122, 0x98495ab0, 0x62c824ad, 0x9356512, 0xd5049caa, 0x278b024e, 0xe0943721, 0xdf84a1b, 0x1296a825, 0xb2094d76, 0x569084a9, 0x612b4d42, 0x1b509636, 0x2591a84b, 0x6112d2c6, 0xb5b1896b, 0x825c9104, 0x26a12f48, 0x4c2b5098, 0xd42625a8, 0x9467131a, 0x44ca3789, 0x24a26698, 0x9a23e134, 0x4c4d12f0, 0x58c0268d])
set_option maxRecDepth 10000 in
def packedNum_182 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x89b36613, 0xda84d9b3, 0x366de26c, 0x389b4621, 0xd5bc4dab, 0x1376ec26, 0x3d09be72, 0x70d504df, 0x81386d82, 0x5b609c67, 0x2739e04e, 0x7813aad0, 0xf0a209dd, 0x82791b04, 0xb6013d2d, 0x4f5b089e, 0x9227b1b4, 0x24213e6, 0xc501350a, 0xade28159, 0xa0b66140, 0x68505b50, 0x1ace2831, 0x8a0d6f14, 0xd84509a8, 0x438aa286, 0x70a1c5d1, 0x8d845113, 0x1446c628, 0x220a2b44, 0x8cd10519, 0xc1474882, 0x2388a437, 0x292d9052, 0x661498d2, 0x2db50a5b, 0x82971a85, 0x36414c6a, 0x535aa0a6, 0x2429cd84, 0x781e14f0, 0xc53c998a, 0x29629e50, 0xa7b4314f, 0x853da58, 0x4b42a09, 0x8a8b4315, 0xd58545a5, 0x526b42a4, 0x98a945a1, 0x6d4454ca, 0x1536a62a, 0x220aa244, 0xad15c555, 0xc1576c82, 0xe380abb7, 0x2b0dc055, 0x701586f8, 0x69ab0acc, 0xe2b4d5c5, 0x56715a6b, 0x56ab58ad, 0xe22b6d58, 0xdd7d15ba])
set_option maxRecDepth 10000 in
def packedNum_183 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x572360a, 0x6b22bb5f, 0xb0a4215f, 0x9c5852d0, 0x26ac2c35, 0xb135a16, 0x59c58a35, 0x62ad62c5, 0x48b1b411, 0x6d4458da, 0x1638cc2c, 0xb08b1c6a, 0xca910591, 0x41656882, 0xda20b324, 0x2d0df059, 0x541688e2, 0xa62c8b4b, 0x82d6d905, 0x36416b6e, 0x5b1b40b6, 0xac2d91a0, 0x716f16d6, 0xc5b9b08b, 0x6d42dcd8, 0xb836a16f, 0xbc5c4b18, 0x14c62e25, 0xb8a6f17, 0x9105c8b2, 0x736d42e4, 0x78b9d671, 0x91e85ceb, 0x1754982e, 0x320bb364, 0xeed105dd, 0x71786d42, 0x63d0bc56, 0x2f4d305e, 0x4c17b6c8, 0xf1ae0be3, 0x82f8d905, 0xc5517c8e, 0x5f62e8be, 0xd02fb5b8, 0xfb4d17e8, 0x85fdaa8b, 0x6cc2fed5, 0xc035c17f, 0xf0601b20, 0x12c83011, 0xc096818, 0xd546063c, 0x826ba304, 0xd0c2b5a1, 0xe54c619a, 0x1872be30, 0x2f8c3a53, 0x105d061d, 0xa1884883, 0x6b38c4b5, 0x3151a862, 0x7418b498, 0x353a0c63])
set_option maxRecDepth 10000 in
def packedNum_184 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x431ad106, 0x56718e6b, 0x63ab58c7, 0x9831f1a8, 0x8b741906, 0x649ae0c, 0x8c8324dd, 0xc9c66192, 0x7064e350, 0x56e832ad, 0xcac6c19, 0x9606592a, 0x9946632c, 0x98cd3411, 0xad046711, 0x19f06c33, 0x998cf83a, 0x3e4dc67c, 0xf19f2763, 0xd198cf93, 0x33e8dc67, 0x3f19f476, 0x849b0cfa, 0xc3425386, 0xa741a12f, 0x685b88d0, 0xe2342de4, 0xc791a18, 0x689368d, 0x4f83449c, 0xd127d1a2, 0xc4689b80, 0x326c344d, 0xd194e1a, 0xdc468d3e, 0xa38e2346, 0x28d23691, 0xa9d46953, 0x1a54fa34, 0x928d2b69, 0x4c938698, 0x41a64fc3, 0xa388d337, 0x34d1e469, 0x7c1a72e0, 0x9cbe8d39, 0x234edc06, 0x1251a76e, 0x6a1270d4, 0xe2350df0, 0x4b691a88, 0x46a8b28d, 0x26a354da, 0xd62351ac, 0xd46b49a8, 0xe68235a8, 0x8d7b411a, 0x98c6c4b1, 0xb16c2362, 0x88d8b631, 0x6d446c9a, 0x1b58a636, 0x2d8dac57, 0x6b17c6d6])
set_option maxRecDepth 10000 in
def packedNum_185 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe1b68c43, 0xab30db46, 0x36d5a86d, 0x591b78a2, 0xde368dbc, 0x3701506, 0x4581b86b, 0x6e43e0dc, 0xa8372dc0, 0xd8641ba0, 0x6f0230d, 0x26037848, 0xde14a1bc, 0x686f1b00, 0xd46037a5, 0xdea401b, 0x4806f52d, 0xbe26037c, 0x80df16a1, 0xe8c06f9a, 0x1bf48037, 0xa38dfa6a, 0x8053c700, 0xf1c02ae3, 0x2298e015, 0x38115c70, 0x5f1c08b6, 0x5a00e04, 0x4382d487, 0xb621c16b, 0x705b50e0, 0x8e38450c, 0x114b1c22, 0xc708a78e, 0x2ae38454, 0xe115b1c2, 0x4c708af8, 0x28ae3851, 0x8e145b1c, 0xd4870a2f, 0xc36b4386, 0x50e1b621, 0x84f070db, 0x1c54a038, 0xb40e2b50, 0x8b5a8716, 0xa1c62cc3, 0xab10e316, 0x38d5b871, 0x601c8278, 0x25b00e4a, 0xa3931b07, 0x1561c98d, 0x72ab08e5, 0xb03955a4, 0x64581cc4, 0x735380e, 0x4d039c96, 0xe82301cf, 0x40741200, 0x1ad43a29, 0xe946d1d, 0x16074db0, 0xd8ad43a9])
set_option maxRecDepth 10000 in
def packedNum_186 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x68eca601, 0x4d407663, 0x1db8b03b, 0x988ef930, 0xbe54c77c, 0x21df2b63, 0xb50f016, 0x3c090078, 0x531e04d4, 0x88ad8f11, 0x83c80907, 0x24c1e424, 0x794120f2, 0xc03cc500, 0x385e1e64, 0x879d280f, 0x6c03ce94, 0xf55701e8, 0xa07adb40, 0xc4ae3d75, 0x8f625f1e, 0x17c7b22b, 0xedac43d9, 0x40f6d6a1, 0xf5e07bab, 0x1f08d83d, 0x300f896c, 0xe2d807c5, 0x61f18da3, 0xad0fa06, 0x3e88c07d, 0x501f44d4, 0xda2a8faa, 0xc3ed1747, 0xb601f70d, 0x7ddb10fb, 0x983f0490, 0xc8241f84, 0x7e4920f, 0x483f293, 0xfd97c1fa, 0x907edb80, 0xe6903f85, 0xff47c1f, 0xda07fda4, 0xff8c83fe, 0x1100a601, 0x45688053, 0x20246040, 0x2810125a, 0x694880d, 0x42040484, 0x52610282, 0x40cd4081, 0x702066e0, 0x1db81035, 0x40f1f08, 0x1272086c, 0x82897905, 0x8e41490c, 0x524b20a4, 0xc8292790, 0x8b641515, 0x5c6120a])
set_option maxRecDepth 10000 in
def packedNum_187 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb082e369, 0xdaf84191, 0x10714420, 0x5a8844ad, 0x11480422, 0x1908a5a2, 0x452c848a, 0x2122b642, 0x2d909457, 0x2719884a, 0x2138d44, 0x41210a36, 0x42a49085, 0x24216048, 0x592610b1, 0x842e4908, 0x3702182f, 0x864aa10c, 0xd0434d40, 0xdc6421aa, 0x887c9810, 0x4c043e5a, 0x10262220, 0x888b01, 0x302a4449, 0x11195e22, 0xd4888da8, 0x2404e446, 0x991202f2, 0x895c8912, 0x2244b644, 0x2b91225f, 0x4917c892, 0xa225ac44, 0xab4112d6, 0x44f5e089, 0x6c228088, 0xa4361144, 0x4529808, 0xc6d2296c, 0x8b0a0114, 0xae4585a8, 0x6c5f22d8, 0x48b9a811, 0x8ba45f15, 0x1816e22f, 0x888c1301, 0x14f84609, 0x118b7023, 0xc08c932, 0x3606246c, 0x591b0432, 0xe5008d82, 0x2372b446, 0x2791e247, 0x7915c8f1, 0x123c8b64, 0x63691ec6, 0x47d1b08f, 0x3023faf8, 0xcad1219, 0x44891989, 0xa602448d, 0x9193e122])
set_option maxRecDepth 10000 in
def packedNum_188 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa848cdc0, 0x52602474, 0x9293112, 0x6e04a65d, 0x2a170253, 0xc0950be1, 0x46e04a89, 0x12a83c25, 0xdc0954be, 0x584e84aa, 0x812c3702, 0x21f09643, 0x2594e04b, 0x9e12cb70, 0xb49f0968, 0xd25a6e04, 0x91e92ea3, 0x4be90097, 0x60260680, 0x8531130a, 0x4c4d409, 0x4622634a, 0x99237132, 0xd44c9598, 0x2c51264a, 0x49962c93, 0xa84cb1b, 0x33154266, 0xf099a2c1, 0x82a84ce5, 0x13496426, 0x5289a82d, 0x6a8a64d4, 0xd9354572, 0x517c9aa2, 0x26b4b44d, 0xad135b40, 0xd8d009ad, 0x626c6d44, 0x52393682, 0x4da93c9b, 0x5f26d4ae, 0xb629936a, 0x64db15c9, 0xc5f26d8b, 0x9b933136, 0xc44dc9a8, 0x756e26ea, 0x49bd2b13, 0xad24df58, 0x3805426f, 0xc09c1ac1, 0x26b04e2d, 0x139b6827, 0x1b49d2b5, 0x770a84eb, 0x693dd6a2, 0xc1509f23, 0x2852684f, 0x36143134, 0x135c0a20, 0x828a0c85, 0xeb414556, 0x5195e0a2])
set_option maxRecDepth 10000 in
def packedNum_189 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5d28e8aa, 0x449a1474, 0xe5244d0a, 0x95f2952a, 0xa5a3e14a, 0xc852e190, 0xd1342978, 0xca6c9a14, 0x27e5384d, 0x4e14729c, 0x2ca71a39, 0xd0b8538d, 0x14ed7029, 0x1b0a7a3e, 0xa1af8541, 0x5151c662, 0x84d0a8e3, 0x2a526854, 0xb415485c, 0x55190aa6, 0xf2ad6ae5, 0xeb4156b5, 0x5615e0ab, 0x5d2b28aa, 0xea361594, 0xc5775f0a, 0xc6a2bd8c, 0xb213a15e, 0xe05921f0, 0x4a7c2c94, 0xb25b816, 0x6e85949f, 0x6687c2cc, 0xf0b34b81, 0xd6e059a5, 0x16737c2c, 0x5f0b79b0, 0xea2885ce, 0x317696c2, 0x2128bc42, 0x2f54f85e, 0xbe17b944, 0xfa91cbe8, 0x72fd4ae5, 0x93517ec5, 0x600dc0bf, 0x5730128e, 0x62b9809, 0x6045a8c, 0x9203046e, 0xc1491182, 0x2c60b180, 0x31373060, 0xcc18a398, 0x4e060cd1, 0x85340309, 0x98c29a11, 0xb0546160, 0x985a4330, 0x92cc2d23, 0xb49e616, 0xd985a573, 0x715cc2d2, 0x30b8b661])
set_option maxRecDepth 10000 in
def packedNum_190 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2d186452, 0x191a8c32, 0x430d49c6, 0x9a418714, 0x622dc0c3, 0x3731304c, 0x4d2b989a, 0x626d5cc, 0x8263164e, 0xc5c1518b, 0x9662e91c, 0xba533174, 0xcc5d2b98, 0x4be62e96, 0x8bc57317, 0x68c5e2f9, 0x88c46311, 0x18c46a31, 0x910c6527, 0x1b690636, 0x398eb703, 0xe53cc7ca, 0x31f2ae63, 0x2998f95f, 0x3f15cc7e, 0xf31f8b66, 0x12398fc5, 0x64093cc8, 0x5f3204ae, 0x82299902, 0x664115cc, 0x45f3208b, 0xc8532190, 0xd8642998, 0x12663214, 0x8c893519, 0x8d464519, 0x91566322, 0x58c8ab51, 0x34cc6469, 0x191b6632, 0x598c9233, 0x254a8649, 0xe192a563, 0xd154c952, 0x3268ba64, 0x2b19346d, 0x4e998c9d, 0x53288aa6, 0x52219446, 0x652914ca, 0x6d329490, 0xad229952, 0xa657198c, 0xc5232c4a, 0xcb62d196, 0xd465b188, 0x745032d8, 0xcba2c19, 0x8c065d18, 0x97c6832f, 0x98cbe381, 0x16d4660d, 0x19935633])
set_option maxRecDepth 10000 in
def packedNum_191 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x198cd238, 0x3e8cc67b, 0xb19fc563, 0x2950d022, 0x3424f868, 0xb01a2b50, 0x98998d19, 0x634d4d46, 0x2381a725, 0x6a6df0d4, 0x703556c0, 0x59b21aab, 0xe6ae0d8d, 0x8363576a, 0xd95a39b2, 0xc06dedc0, 0xbb483736, 0xdedb41b, 0x6f8718d9, 0xd3b5438c, 0x98e9db61, 0x96e076a9, 0x1ddb623b, 0x9f0eee31, 0xc82f8784, 0xa1e61543, 0xa5f0f31a, 0x3cd6f879, 0xb61e897c, 0xc45f0f58, 0x3e64f87, 0x921f7d7, 0x8409f104, 0x3643eac0, 0x35a12240, 0x28a0dc11, 0x6645f6c, 0x1e83523d, 0x848ff179, 0x626c4846, 0x9266b824, 0x9c93810, 0x56c7049c, 0xc12d1a12, 0x2248970d, 0x26496c4c, 0x8932d21, 0xcd05c99a, 0x12672424, 0xcda53412, 0x4d72889a, 0xb726c341, 0xd09c137e, 0x14f08a29, 0x53e27846, 0xa069f13d, 0x605084f8, 0x341b2a05, 0x2aa69c15, 0x2445656d, 0x59da8ab3, 0xe0adb179, 0xba7058f8, 0x9681b0ac])
set_option maxRecDepth 10000 in
def packedNum_192 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x248b595b, 0xdc1285b8, 0xc16ec9e2, 0x3478b7ad, 0x2e2b705c, 0x4d1731b6, 0xdf278bbe, 0x82f213c5, 0x68f1799b, 0x5ed6e0bd, 0x382fa35c, 0x14d01829, 0x60d2d8c, 0x91a306a6, 0xc1e4d183, 0x44610488, 0x4b3e3089, 0x4c2c0d98, 0x16661607, 0x870a230d, 0xc0c44901, 0x2a6c6252, 0x1899a231, 0x6cc4e91, 0x1583a62b, 0x118bd333, 0x690c609, 0x32336064, 0x4193c1a, 0x52040ca4, 0x3292406, 0x51819493, 0x6534a0ca, 0x1732ab60, 0xae8c1958, 0xe657480c, 0xd2032c81, 0xcbad4196, 0x2965e05c, 0x98a23301, 0x8cccd219, 0x5606672d, 0x9c2b4338, 0xd8ce9181, 0xb9446748, 0xd9dca433, 0x28ed4250, 0x5094b6a1, 0x49a84a7b, 0x24b4d449, 0x3518146a, 0x901a9520, 0xac280d4c, 0x7357a506, 0xad81b0c9, 0x6c6460d8, 0x30365260, 0x9a0b9b31, 0x6cf280d, 0xda836914, 0xdb4961b5, 0x606df460, 0x9d36373a, 0x8dd0971b])
set_option maxRecDepth 10000 in
def packedNum_193 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15c6ef24, 0xbc2b4378, 0x60dea511, 0xd2406f94, 0x1bed2037, 0x280e0e4c, 0x84940708, 0xd1c2c983, 0xe480e1a0, 0x38b24070, 0x941c61a8, 0x1a25ce32, 0x638f0247, 0xf1b1c7c3, 0x724088e3, 0x17394230, 0x724d1cb0, 0x373a4a0e, 0xc1bb9d83, 0xe760edce, 0x4273b07e, 0xf0a539e1, 0xe96981c, 0x86c75068, 0xd4cb03a9, 0x68ea6d81, 0xe06075b0, 0x1d70b63a, 0x268eb8d8, 0xb6844764, 0x11dbc363, 0xa294ee21, 0x3be24877, 0x99e01a0, 0x8304cf02, 0x23c50447, 0xad51e292, 0x7b38c0f5, 0xb63e002c, 0x9c981f38, 0xc7d42c0f, 0x40b3ea26, 0xfdad41fb, 0x3e7ee8c0, 0xbc9d3f78, 0xfe0541f, 0x8267f18b, 0xfd4153fa, 0xc8ff2491, 0x42407f94, 0x2029b640, 0x4a902291, 0x11144811, 0xb2089244, 0xa0890465, 0x41524482, 0xd520b8ad, 0x3c695062, 0xd4230368, 0xc0d21181, 0x89306911, 0x9844d844, 0xb654236c, 0x8db6a11])
set_option maxRecDepth 10000 in
def packedNum_194 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4a846e35, 0x1c04ba37, 0x148e605d, 0xcca24798, 0x91e81723, 0x8248f46b, 0x3e41847b, 0xa924a092, 0x314c9250, 0x249a2c49, 0x2a128c4c, 0xa3350946, 0xa251c174, 0xb0532920, 0x4a881e94, 0x102588a0, 0x12e6])
set_option maxRecDepth 10000 in
def packedNum_195 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_167, packedNum_168, packedNum_169, packedNum_170, packedNum_171, packedNum_172, packedNum_173, packedNum_174, packedNum_175, packedNum_176, packedNum_177, packedNum_178, packedNum_179, packedNum_180, packedNum_181, packedNum_182, packedNum_183, packedNum_184, packedNum_185, packedNum_186, packedNum_187, packedNum_188, packedNum_189, packedNum_190, packedNum_191, packedNum_192, packedNum_193, packedNum_194])
set_option maxRecDepth 10000 in
def packedNum_196 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3100001, 0xb0023600, 0x14cd01d, 0x7e3c0c0f, 0xd0469e0, 0x152a027, 0x64ac0bd3, 0xe5837d00, 0x80fa281d, 0x48120823, 0xd3426458, 0xa0a52813, 0x2d0e0578, 0xb1618448, 0xb0684c0c, 0x1c34035a, 0x78f0e996, 0x3c3db287, 0x110ca212, 0xb1209192, 0xa627c4c4, 0xa887147, 0xbd20552a, 0x47162902, 0x45a878b3, 0x760c2e32, 0xc88bc841, 0xc3072c5e, 0xc6041890, 0xd2c63888, 0x719c0c32, 0x68a78cf8, 0xe8c35424, 0xd0d8cc1a, 0x3892c6de, 0x7c61ca16, 0x1c74a50e, 0x1db0e3af, 0x8438ef45, 0x83c91c7, 0x8f5031e8, 0xe0207ae4, 0xc31f4063, 0x7dc48fa, 0xff863f72, 0xe3900851, 0x840e1c80, 0x64a20a8, 0x724846a1, 0x92201243, 0x8a451124, 0x30445c28, 0x111a0623, 0x470188dc, 0xf8a23b10, 0x1c910391, 0x24b0848f, 0x3c312684, 0x8c4a42c9, 0x12d4b257, 0xd2289809, 0x8726e2c4, 0x9f2313c, 0x818e4ff1])
set_option maxRecDepth 10000 in
def packedNum_197 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5942862, 0xe51b20a2, 0x4a862918, 0xb20a6059, 0x72a18853, 0xa9c2151c, 0xc905521c, 0x4158532a, 0x57c20ae8, 0x2862c20c, 0x14b20296, 0x2cd0e595, 0x46196842, 0x865a604b, 0x16a842d3, 0xb614b5c4, 0xc62dd885, 0x4b8a296f, 0xe78e5ca1, 0xe1975812, 0x65da08ba, 0x77c42ee0, 0xb10bc641, 0x82f78a5e, 0xbf8397d0, 0x48e60318, 0x11840530, 0x61710c2a, 0x78430d86, 0x28c44298, 0x3188c627, 0x78118dc5, 0x8463e14c, 0x19143321, 0x4a0cc901, 0xc5326846, 0xcca80193, 0x2b866540, 0xc0996843, 0x465f08cb, 0x98c33308, 0xe10ccc41, 0x93390466, 0xcfa319d0, 0x38c68310, 0x19a34734, 0x6971cd28, 0x90334f0c, 0x8d4e29a, 0x3570c6ac, 0x6e11ad03, 0x866b908d, 0x9af8335d, 0xc22cd820, 0x833668a6, 0x4daa11b4, 0x6e086d71, 0x631b8033, 0x46e91cdc, 0xbc873780, 0x20cdf249, 0x83829470, 0xe2e21c3c, 0x10c71b1c])
set_option maxRecDepth 10000 in
def packedNum_198 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11ca0539, 0x72f0ce5a, 0xd4739906, 0x8e7839c, 0x3a282743, 0x9219d183, 0x8474c0ce, 0x9d4433a7, 0x5b10ea83, 0x73af8a7, 0x4ed611d9, 0xb90c76d1, 0x219de013, 0x477c08ef, 0xe0033bf0, 0x70cf0621, 0x33c50478, 0xf1e29e30, 0xc0479410, 0x21e6883c, 0x7a624f44, 0xd853d78e, 0x14f7649e, 0x3e4907c4, 0xb441f449, 0x887e20cf, 0x1fa463f2, 0xf71cfde4, 0x443ff067, 0x500a1a00, 0x8948082, 0xa1a06c24, 0x28200d03, 0x9024118, 0x91104c1a, 0x84168a82, 0x74320c8, 0x38e8401d, 0x52138542, 0x85d150a6, 0xa024310c, 0x150d4121, 0x4388886c, 0xec121d41, 0xa878090, 0xa1fc043d, 0x820d0fe1, 0x8442868, 0x11201222, 0x4b088921, 0xe3a26854, 0x68a60513, 0x2a824538, 0xe0d15812, 0x8458848a, 0x176122cc, 0x2888bd21, 0x22324546, 0x8d22519c, 0x88546d8e, 0x251ce323, 0x47b0a8ed, 0x64a3ec8, 0x9090c0d2])
set_option maxRecDepth 10000 in
def packedNum_199 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa45c6487, 0x200d23a1, 0xc9491889, 0x52605249, 0x9d8893a0, 0x21a4fc24, 0x29441528, 0x54864a49, 0xc192b022, 0x34b10e95, 0x2d82a5a4, 0x98697109, 0xa5d824b, 0x9792d2f0, 0x2454c20a, 0xd31c226, 0x4ca8e992, 0x3c3a6702, 0x149a5253, 0xa6e034d7, 0xbe0d3761, 0xc74e0849, 0x53943a70, 0xe9049d10, 0xe1a75034, 0x49da1d3a, 0x78c24f08, 0x10d3ca62, 0x24fa089f, 0x3f40a7e0, 0xf069fb0d, 0x1280434f, 0xa0605408, 0x28450386, 0xd41c428, 0x50c8ca16, 0x462a87c4, 0x88a28154, 0x28c44516, 0x370946a1, 0x4351c98a, 0x94901a91, 0x2682a4b0, 0x21a93835, 0x4a54114a, 0x968152c0, 0xe114b61a, 0x353110a5, 0x4da229a8, 0xb08a7115, 0x229e8453, 0xa820d4fc, 0x20454286, 0xd5181aa, 0x5491ca8f, 0x4e5aa807, 0x12ab2315, 0xab1c555f, 0xd72d5985, 0x8957118a, 0xd5ee2abb, 0x8396afc2, 0xc3ac48c5, 0xab251163])
set_option maxRecDepth 10000 in
def packedNum_200 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcb855948, 0x4156668a, 0x55a488b4, 0x6a422d34, 0xd08b5611, 0x22d7865a, 0xb680d6c8, 0xb855b586, 0x156e622d, 0x5be08b77, 0x182ae00c, 0xab91457, 0xae9c35d1, 0xaf197542, 0xc35da84b, 0x97742aed, 0xe284bbf1, 0xa22f1c65, 0x8bd11179, 0xf6445ea8, 0xf057ba12, 0x15f002bd, 0x7c402f84, 0x100be201, 0x12f8815f, 0xbe5057c6, 0x9c05f302, 0x17ce02f, 0x5f388be7, 0xde02fac4, 0x80bef097, 0xafc455f8, 0xf9097ec1, 0x815fd86b, 0x57fe02ff, 0x4bff0, 0x1b00866, 0x4c0b0981, 0x3c26068, 0x6098222b, 0x560c02c1, 0x83c13064, 0x188c200d, 0x1b09c461, 0xc2e05856, 0xc8361786, 0x986a030, 0x61b86c35, 0x78130e82, 0x84c3e0d8, 0xb10c1620, 0x47118881, 0x4162584c, 0xd89c0313, 0x2e86c4e3, 0x41318026, 0x4c640d8c, 0x1a416338, 0xf158d42b, 0x263a06c6, 0x8f21b1dc, 0x108c7c19, 0x23218464, 0xc8e09914])
set_option maxRecDepth 10000 in
def packedNum_201 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44064802, 0x1922032, 0x64886c91, 0x2c032502, 0x8c96099, 0xb270f64c, 0xae099561, 0x8365804c, 0x996a2b2c, 0x5e02cba0, 0x42b2f456, 0x6cc70998, 0x33036648, 0x31199e23, 0x66b80cd, 0x9ae0335c, 0xd88cd711, 0x1337c066, 0xce1019be, 0x84667080, 0x99ce1b3, 0x67604cea, 0xe0133b82, 0x8acf2059, 0x33e03679, 0xfd0d9f61, 0xc068006c, 0x9a061340, 0x8380d050, 0xe0341c06, 0xd0701a0, 0x41c06838, 0x811a0e0b, 0x768604d0, 0xa2a2b438, 0xe02d1a09, 0x3b474268, 0xd2615a3e, 0xb4169584, 0x15a5c334, 0x69c86d34, 0x7e134f03, 0x6d410da, 0x351c46a2, 0x4f15a962, 0x826aa04d, 0x9ab01355, 0xb008d5a1, 0x5b59046, 0xad7315ad, 0x5f466bc0, 0x711b0623, 0x16c588d8, 0xb200b63c, 0x882d9101, 0x364806c, 0xd9201b24, 0x4c16c902, 0x5b28036, 0x6ca80d94, 0x2a036540, 0x80d9501b, 0xb65406ca, 0x9605b2a0])
set_option maxRecDepth 10000 in
def packedNum_202 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc16cb80d, 0x9b300b65, 0xcd82d990, 0xa1367016, 0xd9f09b3, 0x68406d08, 0x205b420b, 0x16d182da, 0xb4a13690, 0x486da709, 0x36b006d, 0xdac05b58, 0xb856d682, 0x9b661b6, 0x6dc02db6, 0x76136e42, 0x84dbd09b, 0x370416df, 0xc401b841, 0x416e202d, 0x5b8c1371, 0xe480dc80, 0x22b72406, 0x4dce01b9, 0x74026e70, 0x409ba413, 0x16eb00dd, 0xbae0b758, 0xc00dd801, 0x376006e, 0xdd805bb0, 0x6826ec82, 0x5bb8137, 0x6ef82dde, 0xc4037802, 0xde211b, 0x379806f3, 0xe601bcc0, 0xc16f302d, 0xdbd03b79, 0xf902def0, 0x83b7cc16, 0x2dfb0dbe, 0x7fc06ff0, 0xf01bfe03, 0x6ff80df, 0xbfe0b7fc, 0x82e0005, 0x3808170, 0xe0301c06, 0xc270180, 0xdc0a138, 0x70504e07, 0x18038300, 0x4e0c01c, 0x38382706, 0x1201c201, 0xc070902e, 0x5c260384, 0xa00e130, 0x80b85007, 0xe1501c2, 0x854270a8, 0x909c2e13])
set_option maxRecDepth 10000 in
def packedNum_203 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x70d84e1, 0xc3a0b874, 0xf84e1e05, 0x3884270, 0xe2305c46, 0x98071204, 0x5c4c238, 0x71582e2a, 0x5e1b8b03, 0x82e3205c, 0x38d03719, 0x3b15c6e2, 0x8172004e, 0x1c861390, 0x2496e451, 0x41b95067, 0x2e5d0dcb, 0x98417300, 0x405cc413, 0x27328ae6, 0xcd80b9a8, 0x796e6d09, 0x1b9e8673, 0xe8305d00, 0x1c174206, 0x5d1013a, 0x74598e8a, 0x4223a5ca, 0x8aea531d, 0x3ad86758, 0xc031d782, 0x467660ae, 0x1dae2bb4, 0x740cedc3, 0x82bbb867, 0xaef915de, 0xc0c477f0, 0xa11e0e1b, 0x478706f0, 0xe2a03c44, 0xb80f1509, 0x3c5c278, 0xf1909e32, 0x6c278d80, 0xde3a13c, 0x79104f1f, 0x4e1bc903, 0x84f2a0de, 0x3cbc2796, 0x3309e621, 0xc179a84f, 0x5e7013cd, 0x9d86f3a0, 0xe0bcf817, 0x2f4005e7, 0xd0837a08, 0x501e8a03, 0x17a284f4, 0xe9023d1c, 0x784f4c0d, 0xbd4417a, 0xf5305ea4, 0x5427aa02, 0x1eae13d])
set_option maxRecDepth 10000 in
def packedNum_204 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7ac84f59, 0xba2bd6c2, 0x2f6201e, 0x3d8c47b1, 0x6905ece1, 0xc17b502f, 0x9ed80bda, 0xb780f6d0, 0x213dbc27, 0x4f7305ee, 0xdd807ba0, 0x705eec0b, 0x7bc04f7, 0xef40bde8, 0xf04f7b0d, 0x23e0067b, 0xf8a01f0c, 0x3027c504, 0x9f1c13e, 0x7c902f90, 0x2603e4c0, 0x80f9301f, 0x3e4c07c9, 0x9305f260, 0x27ca00f, 0x1f2c03e5, 0xcb04f960, 0x403e6027, 0xf9a01f3, 0xe6807cd0, 0xb01f340b, 0x7cd80f9, 0xf3603e6c, 0xd80f9b01, 0x3e6c07c, 0xf9b01f36, 0x6c07cd80, 0x1f3603e, 0x7cd80f9b, 0x3603e6c0, 0x80f9b09f, 0x3e7417ce, 0xa001f3c1, 0x807d004f, 0x1f4403e8, 0xd100fa20, 0x40be8807, 0xfa301f4, 0xe8c07d18, 0x301f4603, 0x7d180fa, 0xf460be8c, 0x200fa401, 0x13e9007d, 0xfa601f48, 0xa007d304, 0x1f5003e, 0x7d400fa8, 0x5003ea00, 0x80fa805f, 0x3ea407d4, 0xa901f520, 0x417d480f, 0x9f5403ea])
set_option maxRecDepth 10000 in
def packedNum_205 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd600faa0, 0xc1beb027, 0xfb101f5, 0xec407d88, 0x201f620b, 0x7d902fb, 0xf6603ecc, 0xa00fb305, 0xbed007d, 0xfb501f68, 0xd407da80, 0x1f6a13e, 0x7db80fb7, 0x6e03edc0, 0xfb705f, 0x3ee007dc, 0xb805f700, 0x407dc80f, 0x1f7203ee, 0xdc80fb90, 0x203ee407, 0x2fb901f7, 0xee807dc8, 0xa01f7403, 0x7dd00fb, 0xf7403ee8, 0xd00fba01, 0x3ee807d, 0xfba01f74, 0xe807dd00, 0x1f7403e, 0x7dd00fba, 0x7403ee80, 0xfba01f, 0x3ee807dd, 0xba01f740, 0x817dd00f, 0x1f7603ee, 0xdd80fbb0, 0x603eec07, 0xfbb01f7, 0xeec27dd8, 0xe01f7a0b, 0x7df00fb, 0xf7c13ef8, 0x80fc005, 0x3f0417e, 0xfc201f84, 0xc17e102, 0x1f8803f, 0x7e200fc4, 0x8a03f101, 0x80fc501f, 0x3f1407e2, 0xc709f8a1, 0x827e482f, 0x1f9803f2, 0xe600fcc0, 0xa0bf3017, 0x2fce05f9, 0xf4007e78, 0x1fa003, 0x27e800fd, 0xfa413f40])
set_option maxRecDepth 10000 in
def packedNum_206 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa00fd401, 0x3f5017e, 0xfd505faa, 0x5817eb00, 0x5fae0bf, 0x7ec84fd8, 0xb803f6c1, 0xfdc01f, 0x3f7027ee, 0xe005fbc1, 0x817f082f, 0x5fc60bf8, 0xf280fe40, 0xc13f9417, 0x2fe809fc, 0xfac17f50, 0xc01fd803, 0x7f600fe, 0xfd803fb0, 0x600fec01, 0x3fb007f, 0xfec05fd8, 0xb407f680, 0x1fda03f, 0x7f686fed, 0xe403fc02, 0x2ff201f, 0x3fcc07f9, 0xf301fe60, 0xc17f980f, 0x9fe80bfc, 0xfb82ff50, 0x213fe017, 0xffb01ff, 0xfec07fd8, 0xb01ff603, 0x27fd82ff, 0xffc0bff0, 0xf80fff01, 0x13ffc07f, 0x111ffe, 0x14080281, 0x200a040, 0x80283005, 0xc040180, 0x83006060, 0x40202803, 0xc060141, 0x40806810, 0x201a0403, 0x68100d0, 0xc0403418, 0x300e0601, 0x4008078, 0x20202014, 0x18090501, 0x2a04050, 0xa8101502, 0xc054080, 0x160202a, 0x58580b01, 0x2036140, 0x80e8101d, 0x3c0c0741])
set_option maxRecDepth 10000 in
def packedNum_207 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8101f020, 0x407c080f, 0x1f0203e0, 0xc080f810, 0x203e0407, 0xf8101f0, 0xe0c07c08, 0x10200603, 0x8428108, 0x50604614, 0x28130102, 0x500c098, 0x50302906, 0x40ac181, 0x2c06058, 0xb8181683, 0x205e040, 0x8178102f, 0x600c0bc1, 0x1031060, 0x40c82819, 0x36020681, 0x8181b010, 0xa06e0c0d, 0x1d050380, 0x8240f008, 0x30400a07, 0x10c28210, 0x50608a04, 0x8230104, 0x8c04118, 0x4050460a, 0x4128282, 0x4c02098, 0x30282601, 0x209c141, 0x82803050, 0xa2041440, 0x81051020, 0x41440828, 0x51020a20, 0x42828810, 0x20a60414, 0x29810530, 0x60414c08, 0x1053020a, 0x14c28298, 0x5020aa04, 0x82a8105, 0xaa0c154, 0xb0505602, 0x4160082, 0x58060b0, 0x64082c81, 0x20b2141, 0x82d8105b, 0xb60416c0, 0x8305b020, 0x4170082d, 0x5c020b80, 0x182e010, 0x20ba0417, 0x2e8105d0, 0xa0417408])
set_option maxRecDepth 10000 in
def packedNum_208 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x105d020b, 0x174082e8, 0xd020ba04, 0x82e8105, 0xba04174, 0xe8105d02, 0x4174082, 0x5d020ba, 0x74082e81, 0x60ba041, 0x82f0105d, 0xbc041780, 0x505e020, 0x4180182f, 0x61020c20, 0x40830810, 0x60c20c18, 0x31810620, 0x60418c08, 0x1063020c, 0x18c08318, 0x3020c604, 0x18318306, 0xca04190, 0x30106506, 0x4198083, 0x66020cc, 0x98083301, 0x20cc041, 0x83301066, 0xce0c1981, 0x3068020, 0x41a41834, 0x6a020d40, 0x82835010, 0x60d8141a, 0x378306e0, 0x20c1c018, 0x3072060e, 0x1d008398, 0x5060e80c, 0x83b0307, 0xee041dc, 0xb8107702, 0xc1dc183, 0x79020f0, 0xe4283c81, 0x60f6141, 0x83f0307d, 0x41fc1, 0x81080061, 0x42040840, 0x830a1021, 0xc0842850, 0x210e0421, 0x43810870, 0xe0c21c08, 0x10880210, 0x22008440, 0x80211004, 0x18440508, 0x11604228, 0x58108b02, 0x422c184])
set_option maxRecDepth 10000 in
def packedNum_209 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8c02118, 0x30084601, 0x2118042, 0x8460108c, 0x18042300, 0x108c021, 0x42300846, 0x8c021180, 0x846010, 0x21180423, 0x460308c0, 0xc0c23418, 0x308f0611, 0x24428480, 0x40a1260c, 0x84b0509, 0x13014260, 0xd8309a06, 0x4270084, 0x9c02138, 0x70084e01, 0x2138042, 0x84e0109c, 0x3e142703, 0x10a1061, 0x42880851, 0xa2021440, 0xc2851030, 0x214a0c28, 0x53010a60, 0xe0429818, 0x10a70214, 0x29c08538, 0x70614e04, 0x854030a, 0x152042a4, 0x4810a902, 0x42a4285, 0xab02156, 0xb0085583, 0x21580c2, 0x856810ad, 0x5c042b41, 0x30ae021, 0xc2bc0857, 0xb00215e0, 0x40858030, 0x2162042c, 0x58810b10, 0x4042c418, 0x10b20216, 0x2c808590, 0x20216404, 0x859010b, 0x164042c8, 0x9030b202, 0x42cc085, 0xb302166, 0xcc085981, 0x2166042, 0x859850b3, 0x6a042d40, 0x810b5021, 0x42d4185a])
set_option maxRecDepth 10000 in
def packedNum_210 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb60616c0, 0xc185b810, 0x2170042d, 0x5c030b80, 0x20c2e408, 0x10ba0217, 0x2e8185d0, 0xb0217604, 0x185d810b, 0x178042ec, 0xe010bc02, 0xc2f0085, 0xbd02178, 0xf4085e81, 0x217a042, 0x85e810bd, 0x7c0c2f41, 0x810bf021, 0x42fc085f, 0xbf0217e0, 0xc085f810, 0xe17e042f, 0x61010bf0, 0x42430808, 0x30c60e18, 0x32828648, 0xd061980c, 0x2867070c, 0x1a604344, 0xa850d30a, 0xc35c086, 0xd8121ae, 0x74386e03, 0x21c00c3, 0x870830e1, 0xc8043882, 0x810e40e1, 0x439c0873, 0xeb0a1ce2, 0x83876830, 0x21e2143b, 0x79850f30, 0xe043d428, 0x90f7061e, 0x3f0387c0, 0x21fe0c, 0x18800110, 0x2020c400, 0x10110202, 0x4408288, 0x10402208, 0x10188201, 0x220a0c4, 0x88305106, 0x12044201, 0x81109022, 0x44240884, 0x9062120, 0x80885011, 0x22140442, 0x850110a0, 0x40c42808, 0x310b0221, 0x43008858])
set_option maxRecDepth 10000 in
def packedNum_211 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc1621804, 0x18888510, 0x2280c44c, 0xc8511512, 0x1446c188, 0x11e02238, 0x80188f05, 0x122420c4, 0x89303122, 0x520449c2, 0x81129022, 0x44a40894, 0x290a2520, 0x895831, 0x2258044b, 0x960112c0, 0x8044b008, 0x112c0225, 0x4b028960, 0xe0225c04, 0x28970112, 0x260044b8, 0x80513002, 0x44c8089, 0x13202264, 0xc8089901, 0x2264044, 0x89901132, 0x64044c80, 0x1132022, 0x44c80899, 0x32022640, 0x80899011, 0x2264044c, 0x99011320, 0x4044c808, 0x11320226, 0x4c818990, 0x50226614, 0x89a8113, 0x26a044d4, 0xa8113502, 0x44d4089, 0x1350226a, 0xd4089a81, 0x226a044, 0x89a81135, 0x6a244d40, 0x851390a2, 0x44f4189d, 0x400627c1, 0xc08a0851, 0x22860450, 0xa1811430, 0xa0450c28, 0x31450228, 0x51818a28, 0x70228e04, 0x8a38114, 0x28e0451c, 0x38114702, 0x451c08a, 0x1470228e, 0x1c08a381])
set_option maxRecDepth 10000 in
def packedNum_212 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x228e045, 0x8a381147, 0x8e0451c0, 0x83147022, 0xc52008a3, 0x49062900, 0xc08a5031, 0x62960452, 0xa60114b0, 0xa1453018, 0x314f0629, 0x54408a80, 0x1062a204, 0x8a90115, 0x2a404548, 0x98315206, 0x455008a, 0x154062a8, 0x5818aa83, 0x22ae045, 0x8ab83157, 0xb2045601, 0x81159022, 0x456408ac, 0x59022b20, 0x38ac871, 0x22be1457, 0xb0811610, 0x20458408, 0x3161062c, 0x58c28b10, 0x5022ca04, 0x8b28116, 0x2ca0c594, 0x30116602, 0x1459808b, 0x168062cc, 0xa828b483, 0x22d8045, 0x8b60116c, 0xd8045b00, 0x116c022, 0x45b008b6, 0x6c022d80, 0x418b6031, 0x22dc0c5b, 0xb78316f0, 0xc5c008, 0x1171062e, 0x5c808b90, 0x2062e404, 0x8b98117, 0x2e6045cc, 0xa0317306, 0xc5d418b, 0x1770a2ec, 0xe808bc83, 0x62f40c5, 0x8be0517b, 0xfc045f80, 0x117e022, 0x45f818bf, 0x7f022fe0, 0xc28bf811])
set_option maxRecDepth 10000 in
def packedNum_213 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2302045f, 0xc0811810, 0x40460418, 0x11820a30, 0x61008c20, 0x40230804, 0x8c20118, 0x30804610, 0x20118402, 0xc61008c, 0x18506308, 0x2828c309, 0x6318146, 0x8c78518e, 0x22046440, 0x81191023, 0x464408c8, 0x91023220, 0x408c8811, 0x23220c64, 0xc9031920, 0x60464c08, 0x31930232, 0x65018c98, 0x50232a04, 0x8ca8719, 0x3300c660, 0xc8119902, 0x466418c, 0x19a06334, 0x7438cd85, 0x6340046, 0x8d0811a0, 0x420c6840, 0x31a2023, 0x468c28d1, 0xa50234a0, 0x818d2831, 0x234e0469, 0xd3831a70, 0x20c6a018, 0x31aa0235, 0x6ac08d50, 0xc023560c, 0x28d6011a, 0x35c046b0, 0x7011ae02, 0x46b808d, 0x1ae0635c, 0xc018d783, 0x2362046, 0x8d8811b1, 0x66146c42, 0x851b5023, 0x46dc08da, 0xb90236e1, 0x408dc811, 0xa372046e, 0xdd811b90, 0x6046ec08, 0x11bb0237, 0x6ec08dd8, 0xb0237604, 0x8dd811b])
set_option maxRecDepth 10000 in
def packedNum_214 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x376146ec, 0xf011bd06, 0x46f808d, 0x1be0237c, 0xf808df01, 0x237c046, 0x8df011be, 0x7c046f80, 0x11be023, 0x46f808df, 0xbe0237c0, 0x808df011, 0x237c046f, 0xdf011be0, 0xc0c6f808, 0x31bf0237, 0x70018df8, 0x10238204, 0x8e0831c, 0x38404708, 0x1011c202, 0xc70818e, 0x1c402386, 0x1008e201, 0x2388047, 0x8e2011c4, 0x8a047101, 0x811c5023, 0x471408e2, 0xc50238a0, 0x408e2811, 0x238a0471, 0xe2811c50, 0xa0471408, 0x11c50a38, 0x71c18e38, 0x80239004, 0x28e4031c, 0x39604724, 0x6011cb06, 0xc73008e, 0x1cd02398, 0x3408e681, 0x239a047, 0x8e6811cd, 0x9a0c7340, 0x11ce023, 0x473808e7, 0xce0239c0, 0x808e7011, 0x239c0473, 0xe7011ce0, 0xc1473808, 0xb1d00a39, 0x75c28e90, 0xa023b20c, 0x8ed011d, 0x3b414768, 0xf031dc0a, 0x1477c18e, 0x1e2023c0, 0x8808f101, 0x23c4047, 0x8f1011e2])
set_option maxRecDepth 10000 in
def packedNum_215 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc4047880, 0x11e2023, 0x478808f1, 0xe2023c40, 0x828f1011, 0x63c80478, 0xf2811e40, 0xa0c79408, 0x11e6063c, 0x79c08f38, 0x9023ce14, 0x8f4811e, 0x3d2047a4, 0x4811e902, 0x47a408f, 0x1e9023d2, 0xa408f481, 0x23d2047, 0x8f4811e9, 0xd2047a40, 0x831e90a3, 0x47b008f5, 0xec023d80, 0x8f6011, 0xa3d8047b, 0xf7011ec0, 0xc047b808, 0x31ee063d, 0x7c008f78, 0x1023e00c, 0x8f8831f, 0x3e4047c8, 0x9811f206, 0x47cc08f, 0x1f3023e6, 0xcc18f981, 0x23e80c7, 0x8fa831f5, 0xec0c7d80, 0x811f7023, 0x47dc08fb, 0xf70a3ee0, 0xc08fc851, 0x23f60c7e, 0xfe011fc0, 0x8047f008, 0x11fc023f, 0x7f008fe0, 0xc023f804, 0x8fe011f, 0x3f8047f0, 0xe011fc02, 0x47f008f, 0x1fc023f8, 0xf008fe01, 0x23f8047, 0x8fe051fc, 0xfe047f81, 0x811ff023, 0x47fc08ff, 0xff023fe0, 0xc08ff811, 0x23fe047f, 0xff811ff0])
set_option maxRecDepth 10000 in
def packedNum_216 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe047fc08, 0x11ff023f, 0x7fc08ff8, 0xf023fe04, 0x8ff811f, 0x3fe047fc, 0xf811ff02, 0x47fc08f, 0x1ff023fe, 0xfc08ff81, 0x23fe047, 0x8ff811ff, 0xfe047fc0, 0x811ff023, 0x47fc08ff, 0xff063fe0, 0x900011, 0x64000480, 0x812000, 0x40480419, 0x12020640, 0x80c19018, 0x40240804, 0x19020320, 0x40c04814, 0x30120602, 0x4818090, 0x2060640c, 0x20090383, 0x6410048, 0x90481208, 0x140c8241, 0x8120b024, 0x482c0905, 0xb024160, 0xc0905812, 0x24160482, 0x58120b0, 0x60c82c09, 0x120c0641, 0x83409068, 0xd0641a04, 0x9070120, 0x41c04838, 0x70120e02, 0x4838090, 0x20e0241c, 0x38090701, 0x241c048, 0x9070120e, 0x1c048380, 0x120e024, 0x48382907, 0x12024201, 0x80909012, 0x24240484, 0x9012120, 0x40484809, 0x12120642, 0x84c29098, 0x70242a14, 0x90b8121, 0x42e0485c, 0xb8321702])
set_option maxRecDepth 10000 in
def packedNum_217 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4860090, 0x21802430, 0x6c190c07, 0xa438148, 0x9100721e, 0x4a0488c2, 0x1225064, 0x48980913, 0x260a44c0, 0x1914012, 0x2452048a, 0x14812290, 0x2048a409, 0x12290245, 0x8a409148, 0x90245204, 0x29148522, 0x45a048ac, 0x68322d02, 0x148b8091, 0x2300645c, 0xc4191881, 0x2464048, 0x91901232, 0x64048c80, 0x1232024, 0x48c80919, 0x32024640, 0x80919012, 0x24640c8c, 0x19812330, 0x6048cc09, 0x12330246, 0x8cc09198, 0x30246604, 0x9198123, 0x466048cc, 0x98123302, 0x48cc091, 0x23302466, 0xcc091981, 0x2466048, 0x91981233, 0x66048cc0, 0x81233024, 0x48cc0919, 0x350a4661, 0xc091b812, 0x246e0c8d, 0x1c012380, 0x48e009, 0x12380247, 0x8e0091c0, 0x80247004, 0x91c0123, 0x470048e0, 0xc0123802, 0x48e0091, 0x23802470, 0xe0091c01, 0x2470048, 0x91c01238, 0x70048e00, 0x1238024])
set_option maxRecDepth 10000 in
def packedNum_218 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x48e0091c, 0x380e4700, 0x4191d852, 0x247c148f, 0x20052400, 0x40490809, 0x12420248, 0x90809210, 0x40248414, 0x9220124, 0x48804910, 0x20124402, 0x4910092, 0x24402488, 0x10092201, 0x2488049, 0x92201244, 0x88049100, 0x83244064, 0x49181922, 0x470648e0, 0x924012, 0x24900492, 0x24012480, 0x492009, 0x12480249, 0x92009240, 0x80249004, 0x19240324, 0x4940c924, 0x58124b02, 0x492c092, 0x24b02496, 0x92581])
set_option maxRecDepth 10000 in
def packedNum_219 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_196, packedNum_197, packedNum_198, packedNum_199, packedNum_200, packedNum_201, packedNum_202, packedNum_203, packedNum_204, packedNum_205, packedNum_206, packedNum_207, packedNum_208, packedNum_209, packedNum_210, packedNum_211, packedNum_212, packedNum_213, packedNum_214, packedNum_215, packedNum_216, packedNum_217, packedNum_218])
set_option maxRecDepth 10000 in
def packedNum_220 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1b00003f, 0x40e8004, 0x70032460, 0x49580212, 0xc4bc01, 0x3f007266, 0x24a18041, 0x601451c0, 0x14f00b29, 0x34a9806, 0xb601c55c, 0x815f00f2, 0xc0451980, 0x4860248f, 0xa247013, 0x3c055258, 0x74a602c9, 0x80c25701, 0x97c0652d, 0x1b686034, 0x980e34b0, 0xcd6c075a, 0x1f8a603, 0x2d810457, 0x4517c086, 0x70230260, 0x40d81201, 0x4c07c09, 0x47027086, 0xa4258140, 0x605413c0, 0x5702b0a, 0xb42d816, 0x8605c17c, 0x814702f2, 0xc0c4a581, 0x2a606453, 0x1a157033, 0x7c0d4ad8, 0x78a606c5, 0x81c45703, 0x17c0e62d, 0x3b246075, 0x581e1270, 0xc4bc0f49, 0x3f28607, 0xa5820147, 0x8453c104, 0x70432a60, 0x4ad82215, 0x8c57c11, 0x47047486, 0x25258242, 0x609493c1, 0x25704b4a, 0x1352d826, 0xa609c97c, 0x845704f8, 0xc1462d82, 0x8c0a517, 0x1d84a023, 0x5814ca70, 0x52cc0a85, 0x82b45305])
set_option maxRecDepth 10000 in
def packedNum_221 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x18c15e2d, 0x598d60b1, 0x382d5630, 0x95ac16eb, 0x5dade0b, 0x1f02f032, 0x4811817c, 0x603c0940, 0x4b503016, 0xc495818, 0x400634b4, 0x95a08323, 0x60ccd081, 0x34906768, 0x1a5a7034, 0xac0d4d4c, 0x635a06b6, 0xc1b5ad83, 0x6cc0dcd8, 0x3836a06f, 0x4c1c5b58, 0x38b60e51, 0x83a46307, 0x58c1d635, 0x77ace0ed, 0x783c56b0, 0xa1181e6b, 0x3d09404, 0xa703d136, 0xf85581ec, 0x607d2cc0, 0xe2983f26, 0x10116c1f, 0x6b0818c6, 0xeb18414, 0x610959c2, 0x56f085ad, 0x9823043, 0x4a07c128, 0x3a4e07a2, 0x82212b04, 0x6ac11299, 0x45c5308a, 0x8c2322d8, 0xe8d611b1, 0x847d6308, 0x5ac242b3, 0x92ade123, 0xb0499360, 0xa598250a, 0x964cc12, 0xa984bb41, 0x32d6c261, 0xb09a6c61, 0x2b184db6, 0x13b59c27, 0x6f09ead6, 0x80b304fd, 0xa1425a82, 0xa3d0a246, 0x28d2b834, 0xce14897c, 0x326f0a54, 0xc29dab05])
set_option maxRecDepth 10000 in
def packedNum_222 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6b4150d5, 0x5535f0a9, 0x9c2adb30, 0xd6d4158d, 0x85736f0a, 0x59c2beb1, 0xb1ad6161, 0x305956f0, 0xe12809c2, 0xb326807, 0x9e05a136, 0x6c5382d4, 0x30b72cc1, 0x5b185c34, 0x174dac2e, 0x6b0bb8c6, 0xa01b05e4, 0xc0800e80, 0x16a0bd2c, 0x2fd1f85f, 0xaa18091c, 0xa5d06b4, 0xc3093386, 0x6961869b, 0x62b510c4, 0x64319a98, 0x76c6152d, 0x86436b0c, 0x1bc32633, 0xcbac6195, 0x50665660, 0xd5ac336b, 0x2908c19, 0x9b02084a, 0xa053833c, 0x60d12ac1, 0xd3306916, 0x1a8d0c34, 0x630d56b6, 0x5db586b3, 0x61b116c3, 0x46b0d98c, 0x36eb386d, 0x6c1b95bc, 0x103a02a0, 0xc344a282, 0x48a1ba8f, 0x6fa670de, 0x24381378, 0x26c61c2d, 0x71b6b0e, 0x11839233, 0x43094056, 0x70729360, 0xe558398a, 0xe86861c, 0xad874b53, 0xd714c3a9, 0x60ec8b61, 0x1d01603, 0x1da18811, 0x260ee0dc, 0xf8950301, 0xc12c4c81])
set_option maxRecDepth 10000 in
def packedNum_223 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9460a027, 0x34ca505e, 0x8e1de8fc, 0x8a4f0f04, 0x43c92b87, 0x4da0de99, 0x7a3430f3, 0x6c3d5a58, 0x76c21ecd, 0x87c3630f, 0x15c2b5b4, 0xfa8b61f3, 0x287dc630, 0x91b43323, 0xfd8de1f, 0x25016846, 0xfc4d8114, 0x60ff29c1, 0x4b308015, 0xc28d840, 0x560a149c, 0x9a185f2, 0x6206d4c4, 0xb6b1046b, 0x41a29882, 0xd620f16c, 0x4d671088, 0x842ab588, 0x7405c0d, 0x80955046, 0x1c42d1f8, 0xd49e2189, 0x88725510, 0xd2c43da1, 0x116b2220, 0x28894551, 0xe50444c9, 0xb82a612, 0xb186a15b, 0x45ac3a0, 0x61144ac2, 0x9ab08aa6, 0x22f58c45, 0x6b118ace, 0x6ab788cd, 0xa2364d44, 0x95706927, 0x374af85f, 0xde1de59c, 0xe25610b2, 0x84752d08, 0x6ae23cd5, 0x9035a11f, 0x98485af8, 0x36ce244d, 0x89236a12, 0x58c495b7, 0x27ace24d, 0x789456b1, 0xe1184a6b, 0x4709405, 0xa1895125, 0xd258c260, 0xe1032d61])
set_option maxRecDepth 10000 in
def packedNum_224 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x133095a4, 0x25b18c4b, 0x3612e8d6, 0x201d0180, 0xc25e1481, 0x1251300b, 0x22896831, 0x8e1464fc, 0x59550c02, 0xc4c4ae83, 0x2de1e059, 0x8b23210c, 0x984711f0, 0x34d42649, 0x89a34b13, 0xd4c4d5a8, 0x206b226c, 0x589bb631, 0x319c4e1b, 0x13a8de27, 0xb309dd63, 0x7b5a84f2, 0x613ead62, 0x42501884, 0x27e49412, 0x4306326a, 0x54ad84c9, 0x61d458c3, 0x24e1042d, 0x5052b0a0, 0x9c284998, 0x1b6611d6, 0xc5122d8a, 0x8d628b18, 0xa3d67146, 0xd8522b78, 0xa0740640, 0x85213f04, 0x59c524a2, 0xd2de1e2, 0x48a0a451, 0x6d8c529a, 0x14c6d629, 0x230a6c66, 0x961280cc, 0x514e2480, 0x940a792, 0x13450c54, 0x5b0b92a6, 0x452706b1, 0x62a49585, 0x45b1538a, 0xd01b0aa, 0x7e0980e8, 0x11470a52, 0xc37ca786, 0x2ca1e455, 0xaa96d06f, 0x284c9230, 0x66862869, 0x8abb4b15, 0xd84561ad, 0x5a6c62b2, 0xb8923691])
set_option maxRecDepth 10000 in
def packedNum_225 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x916c56e2, 0x15d8c62b, 0x3689e465, 0xbf1bc57a, 0xa03508c2, 0x9282684, 0x13650c58, 0x5b0ba2a6, 0x14b586b9, 0xc2c29384, 0xa661624a, 0x4cdab0b1, 0xb62c914c, 0x346b1658, 0xc59eb38b, 0x6c2d15a, 0x2703a036, 0x1c2989f8, 0x29e1865, 0x8b49550e, 0xd0c58d2a, 0x6b6962d4, 0xa8b63591, 0xc48c5b62, 0x7224e0a, 0x9783f92b, 0xdc4d422c, 0x70eb2c62, 0x8b587a16, 0x21e5bc41, 0x6316f46a, 0x59338a9a, 0xe2c89ac5, 0x36616a4d, 0x15c918b8, 0x560e649c, 0x612f0802, 0x45c49984, 0x26e2e44d, 0xba13b173, 0xfc2a49e8, 0x42ae2ea4, 0x86c15b0c, 0x59c3b0b1, 0x72d61ea, 0x988816f1, 0xe8d45d91, 0x17846e2e, 0x1e8bca3b, 0xf48fc481, 0xb1344ae2, 0x1318a225, 0x2ae99c55, 0x6f1654d6, 0xedb18b5a, 0xe2f8d985, 0x36a17d6c, 0x5fdb58bf, 0xd4300dbc, 0x15671818, 0xc60eb78c, 0x24e0b048, 0x4092b074, 0xd4234978])
set_option maxRecDepth 10000 in
def packedNum_226 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb2a63084, 0x8639570b, 0x57c364ad, 0x8546a1c4, 0xb896a531, 0xa96c4dd2, 0x14b4be28, 0x918c3356, 0xea49c164, 0xf0822560, 0xc9984712, 0x3104d461, 0x3b18926e, 0xb49e8c51, 0x63164fc2, 0x1570bc2a, 0x368ad864, 0xce1c657c, 0x416b0f62, 0x46311988, 0x46e31a8d, 0xc7a3b18e, 0xfc4911e8, 0xe4a63208, 0x89c25712, 0x97c5192d, 0x584ce298, 0x98b326b1, 0x4d58645a, 0x1936ae32, 0xad8bf35a, 0x2ad7c651, 0x71818b43, 0xeb58cb56, 0x6e0d865, 0x2304f074, 0xd89382d1, 0xe1064ac1, 0x13308f25, 0x2bc9f84e, 0x8a330510, 0xd1481992, 0xc45d198c, 0x48824c8f, 0xce24519b, 0x20675240, 0xf69233cd, 0x1c03619, 0x48c1401d, 0x7724e0b6, 0x784212b0, 0xa4cc2409, 0xb027e13, 0xa5864947, 0xf255c36c, 0x31092b61, 0xb28d016, 0x34259c33, 0x6d1a22d6, 0x90b78d19, 0xe2308cc6, 0xa4712747, 0x51d2589c, 0xb62b695c])
set_option maxRecDepth 10000 in
def packedNum_227 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2a631674, 0xc4f1328d, 0x4d634c99, 0xd426d1a7, 0x2c6a5378, 0x66b6304d, 0x8d536119, 0xda46adb1, 0xac6d62fc, 0xd01c8361, 0x848c1441, 0x7824e0b, 0x9784292b, 0x3c4cc244, 0x50b127e1, 0x8b38d694, 0x2145ac3e, 0x3f119466, 0xb9228942, 0x62b899c6, 0xb491684d, 0x65db58d7, 0x6c361198, 0x903a03a0, 0xc1749182, 0x2560f249, 0x4912f086, 0xfc27c998, 0xa28e1644, 0x86e14b0c, 0x8cc6c4aa, 0x2947e234, 0x589d2471, 0x49545212, 0x18369636, 0x2a8d9b59, 0x680f06c2, 0x61b50ac3, 0xeb18db06, 0x37159c6d, 0x6f1b9ad6, 0xec330dd5, 0xc3781a86, 0x15a1bd2a, 0x6fd180df, 0x803808c4, 0x12411c14, 0x870d298e, 0x4b438895, 0xe325b1c5, 0x9871d318, 0x94d43909, 0x8e526b1c, 0x59c72eb1, 0xcdad6399, 0x30e756f1, 0x15873c1, 0x1d10cc3a, 0xb18e9166, 0xa959c74e, 0xf1d5ad63, 0xc0a8eb56, 0x3ae55873, 0x561d82cc])
set_option maxRecDepth 10000 in
def packedNum_228 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6ab18eca, 0x63b759c7, 0xd6f1dcad, 0x778120ee, 0x583be098, 0x83c1e00, 0xc788330f, 0x4d63c698, 0xf28661e4, 0x1c798350, 0x42aa3ce5, 0x8f415d1c, 0x5bc7a4b3, 0xeb4a03d4, 0x38f62521, 0xd1bc7b63, 0x1efac63d, 0xb50f8566, 0xe55ac7c6, 0x61f304c3, 0x4330fa05, 0x3ec5987d, 0x631f74b6, 0xe5358fc2, 0xe3f559c7, 0x451fbad, 0x7f0a28fa, 0xde3fa59c, 0xfb481fe2, 0x8802330f, 0xac40209, 0x1a53202, 0x588112d9, 0x20343760, 0xf28461d, 0x51c7d825, 0x629e40a, 0x29039572, 0x5b4720b, 0x2096c041, 0x2b905362, 0x1916c82e, 0x520d8c64, 0xa368f846, 0x41f1bc83, 0x3c21004c, 0x482b1088, 0xc4261988, 0x1561bc24, 0x851298f3, 0xd642a96c, 0xbd672164, 0x4862b590, 0x28e42615, 0xd14f219, 0x6086caa9, 0xd8aa4389, 0x90f01521, 0x1ac80c31, 0x1f2cc428, 0xe8de8152, 0xe11c7640, 0x1c40aa3c, 0x3391005d])
set_option maxRecDepth 10000 in
def packedNum_229 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x321bc814, 0xa2212cc4, 0xda811116, 0x448d4888, 0x6f2258ce, 0x9eb19134, 0x44515988, 0x56b229ad, 0x8ac0a915, 0xb637c094, 0x20631f70, 0x8543590, 0x2ac4584f, 0x1716622d, 0x9c8bd331, 0x1ade4615, 0x91904523, 0x1bc81833, 0x2d28a434, 0x3119a482, 0xa0508d23, 0x23602a46, 0x2991b818, 0xf016c78c, 0x62382783, 0x42391c95, 0x3fa13c7a, 0x652070ae, 0xe8368e40, 0x44425188, 0xa6022f29, 0x8f13111d, 0xb647b15c, 0xfc6323e8, 0x48a23291, 0x8de4811b, 0x21015241, 0x6c790299, 0x60d63f21, 0x12195621, 0x958910b3, 0x45ace444, 0x392356b2, 0xc13c7a82, 0x2470aa3f, 0xac122155, 0x93154921, 0x71b70264, 0xc0d8e581, 0x3b407c74, 0x4524a088, 0x30241258, 0xa49a5109, 0x94824e28, 0x94124127, 0x264a2d20, 0x60171b80, 0xc7500d8e, 0x8e3b607, 0xfd04b1ed, 0x6c82c2b8, 0x20c642e1, 0x8f806525, 0x1ac94c33])
set_option maxRecDepth 10000 in
def packedNum_230 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550da4a8, 0x392b06f2, 0x52c894a, 0x23d2ae46, 0xb192295b, 0x5059495c, 0xb2582ce4, 0x8b692c96, 0x4b65bc96, 0x6225c4c0, 0xe40992ea, 0x639a05c6, 0x1f1d503, 0x978228ee, 0xd641819c, 0xf9452180, 0xc8f8b392, 0x8cc48c5a, 0xdd013260, 0x6c7380b8, 0xd03e3ac0, 0x8f70471d, 0x1547ec25, 0x2628e4c2, 0xa91894b2, 0x1154988a, 0x2632ac4c, 0xb1932166, 0xcd59c996, 0xf267ad64, 0x41e13456, 0x4d45a89a, 0x4026b4b4, 0xb5ad1363, 0x64dcda89, 0x56726fac, 0x9c6b5938, 0xac4e55bc, 0xa1662732, 0xc9d53313, 0xace4ed58, 0x3c56b277, 0x589e6b79, 0xb4cc4f49, 0x93e35627, 0x59c9f6b1, 0x7fad64fd, 0xa14056f2, 0x44f0a049, 0x2832cc50, 0xb5942363, 0xc5a8a15, 0x728748e5, 0x53794426, 0x51519ca2, 0x6a28b8de, 0x34b31465, 0x651c998a, 0x36328f6b, 0xa45b5948, 0xde52559c, 0xa044293a, 0xca553394, 0x8cc52c9b])
set_option maxRecDepth 10000 in
def packedNum_231 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4c156297, 0x6ca65a99, 0xb0d8534d, 0x13a92a29, 0x91ca38a5, 0x9d49e538, 0xb94f2572, 0x116ca7e2, 0x2a18da54, 0x1b151156, 0xc9589a9, 0xb2a36a65, 0x5b595235, 0x54d59ca9, 0x472a7ad6, 0xa5279542, 0x6555154a, 0x96b2992c, 0xaad33151, 0x5a558170, 0x394727c2, 0xca70b394, 0x4d45505b, 0x574672ad, 0xa8abe379, 0xb26a5615, 0x94795b26, 0x5aca68b1, 0xb14cc548, 0x39593662, 0x95bcaceb, 0x29d2ce56, 0x3315496f, 0x6c490ad6, 0x32b72505, 0xad94215, 0x570958a4, 0x4f28828e, 0x78ab94a9, 0xe564928a, 0x45b2b98a, 0xaee3695d, 0xb650a54c, 0x296b2912, 0x8af12b15, 0xace55ad5, 0x5f56b2bd, 0x1cafc2a1, 0x629e5125, 0x16045529, 0x48cb0422, 0x6f24e4ca, 0x793b12b2, 0x45109f49, 0x2c329058, 0x24162244, 0x8cd20b15, 0x72662465, 0xc9593812, 0x4fc4bc9d, 0x4b28a28e, 0x7cab9491, 0x654c56ca, 0x1672c72c])
set_option maxRecDepth 10000 in
def packedNum_232 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb24b5964, 0x8e5945bc, 0x9a4b2ae4, 0xcae52b95, 0x4c657a96, 0x662672cb, 0xbcb35359, 0x724659c9, 0x93892726, 0x4bc9e095, 0xa02ce4fe, 0x395396b2, 0xc9acae93, 0x2cf8cc57, 0x93934123, 0xf24ac9c8, 0x728025e4, 0xca594594, 0x55e91ca4, 0x552b4496, 0xd022167c, 0x45a0d586, 0x3662d16b, 0xb4db5169, 0xce5a958c, 0xb56b2d5a, 0x8b5eb796, 0x7436a0d, 0x6c351263, 0x64b65a99, 0xa6d65a2d, 0x16dc622d, 0x598b7237, 0xdead45bb, 0xd0db0362, 0xed2c9901, 0x2e06c25b, 0xb4970b63, 0xc5144b4d, 0x52e38b25, 0x23696ec6, 0x5ca510b9, 0x442e68ec, 0x44a61739, 0xc5be5d8b, 0xc7a2e88e, 0xbaabd174, 0xcc5d6510, 0x69442ec8, 0x8b4ca617, 0x8cc5b459, 0x74c6a2ee, 0x18baab51, 0x509436e1, 0x16a14e26, 0x590bbcaa, 0xe22e85b6, 0xc9784582, 0x118bc62, 0x26609437, 0xba16a94e, 0xe45f0b74, 0xe2f32fc5, 0x5bf17a27])
set_option maxRecDepth 10000 in
def packedNum_233 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5ed1c4bd, 0x462e98f2, 0x9c250dc8, 0x85ac5389, 0x9742f72a, 0xbe22c971, 0x8c5f35d8, 0x404a1ba0, 0xb5ca713, 0x2c85b855, 0x7dc692fa, 0xbe6b29, 0xd6b45f8d, 0x97f36a2f, 0xd00bfeb3, 0x16b4600, 0x398136a3, 0x60d8c0eb, 0x30428c37, 0x19182a30, 0xe928c19, 0x63088ae6, 0x8250de04, 0x6129689a, 0x4230a680, 0x31ad185b, 0x661b14cc, 0xc6b30e8b, 0xc42b3987, 0x6c6235ac, 0x21661bd0, 0x8c491818, 0x4d46268c, 0x8ac67314, 0x286f8231, 0x92d44d61, 0x18b34030, 0xda8c5da1, 0x198b6630, 0x598d4633, 0x959cc6e3, 0x31dade63, 0x1518f026, 0xa558c7c, 0x330a2b46, 0x52399024, 0x64492cc8, 0x5332349e, 0x952b9922, 0xe64c96cc, 0x3463274b, 0xc59a5189, 0xae65114c, 0x545b3298, 0x8cae2f99, 0x8065809, 0x8004c2fc, 0x9ccb52b9, 0xf8a465c9, 0x19845a32, 0x1a8cc631, 0x33ace665, 0x40df8443, 0xc5989b02])
set_option maxRecDepth 10000 in
def packedNum_234 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30b2d460, 0x2b99a256, 0x6c968cd5, 0x63374be6, 0x53399c26, 0x6749a8ce, 0x5633b4de, 0x5dad189b, 0x4679148c, 0x46233d8b, 0xcfe3519f, 0xce68158c, 0x156b341a, 0xd0eb79a, 0x4cc38015, 0xa2a76344, 0xa8d1a311, 0x88e468f1, 0x1a4c7a34, 0x148d2926, 0x4c8b4697, 0x51a6c623, 0xf59cd3a3, 0x34a69869, 0xb31a8356, 0xa559cd45, 0xc1c30ac6, 0x13b1a9a4, 0x65f140d5, 0x583468a4, 0x56391a5c, 0x3880d8d, 0xb513566a, 0xd4e2e9ab, 0xd46b15a0, 0x2846359a, 0x89b4250e, 0x2d460e59, 0x9b24230c, 0x98d69271, 0xc4d46b69, 0x1aec6b35, 0x5b8d7ab1, 0xfd0806bf, 0xb18084c2, 0x9e87182, 0x3308a06c, 0x2c1a3c52, 0xc31e8d32, 0xc1c70ac6, 0xd331b124, 0x663140d8, 0x583488a4, 0x56311a6c, 0x3900d8d, 0xb613646c, 0xd9a361b2, 0xda6cf1b4, 0x4846362a, 0x89b8250e, 0x49c67490, 0xb4a56368, 0x58d712d1, 0x86b4628d])
set_option maxRecDepth 10000 in
def packedNum_235 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9b545b31, 0x5a4daeb0, 0xfe0806d9, 0xb18104c2, 0x9a87282, 0x3328a06c, 0x2c1a4c52, 0xc31a8d3a, 0x830d2f46, 0x1a81b6b4, 0x6dd1d8cf, 0x6a30e2f4, 0xd9a018ca, 0x6ded20c, 0x37a33d6a, 0xdc23b1b5, 0x906349a8, 0xf3503716, 0x8dca3319, 0x4d461e5e, 0x9d34031b, 0x40dcda41, 0xd6d467ed, 0x1ba46635, 0x12872c23, 0x286804de, 0xc1a03423, 0xcda0dd5a, 0x36b6f06b, 0x191bb458, 0x60f8bfc, 0xa1cc08c6, 0xb313804, 0x6205a8c2, 0x5a3154ac, 0xa5a018e2, 0x4666d04c, 0xb4934168, 0xd49a71a7, 0xe26eedc0, 0xcb723786, 0x4d71bc1b, 0x6fc6c0de, 0xe684637a, 0xe89c4250, 0xa6806225, 0x1a134232, 0xde0dedac, 0x7caec6d8, 0x50e70463, 0xa9689c82, 0x32b68063, 0xac1a1b42, 0xfada0d7d, 0x637caca6, 0x9a00e784, 0x6fcd08d2, 0x6a3536b4, 0xf2b39b13, 0xc6fed58d, 0xd633806c, 0xe0ab39c0, 0xde7075ac, 0x8036384a])
set_option maxRecDepth 10000 in
def packedNum_236 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x49cc1d0e, 0x6d670ad4, 0xc3d6a386, 0xe87441b1, 0x86964e80, 0x9c4b6138, 0xd8e2a36, 0x750743a4, 0x59c5b432, 0xad6ce31a, 0x38e8ae71, 0x3b1c7c5b, 0x211d8e2d, 0x63882ec7, 0x63b1c627, 0x725198e4, 0x763862cc, 0x4e331c6a, 0x43a6118e, 0x94e27609, 0xe522c1c0, 0x943a8118, 0xe1362770, 0x8e08a71b, 0x4cc72a5f, 0xcb37238e, 0x18e5dbf1, 0x80943aa1, 0x1c194e27, 0x5d8e3d3b, 0xd608c731, 0x713c84a1, 0x1594e10a, 0x3996ac73, 0xb19cd366, 0x3959ce6e, 0xf39dad67, 0xc1b1cf56, 0x4f40e875, 0x6b39f6a2, 0x86b51d03, 0x43b00d8e, 0x34b27b07, 0xe8db09d1, 0x6c7491b4, 0xe03a1d90, 0xce95a593, 0x6d674cd8, 0xd44673a7, 0xd8ea6379, 0x24ec7551, 0x1d2b663a, 0xd98eae3b, 0xac8cc74c, 0x31d02663, 0xb198e9db, 0x1da08c75, 0x2713e84a, 0x5d160e6d, 0xa1db08c7, 0x9293f04, 0x75e5c8df, 0x4e3b02fc, 0xc53f1ce2])
set_option maxRecDepth 10000 in
def packedNum_237 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc750d58e, 0x84a1dc08, 0xe752713f, 0x8c7655d8, 0x4a1dd0, 0x8e792714, 0xaca752d5, 0xd99663b2, 0xa8ed12d1, 0xa68076a9, 0x1db35a34, 0x59ceddb5, 0xb9ad6771, 0x99dd1663, 0x89aceed2, 0x3bd8cc77, 0xb31df46a, 0x815a8efe, 0x33c14967, 0xe2a9e126, 0x789174f0, 0x6d3bf8ca, 0xcc931e2c, 0xc774518e, 0xc573c62d, 0xf222d9e3, 0xde79318c, 0x51343ca8, 0xcf2eb19a, 0xad679959, 0xe756f3cd, 0xd8f3c9a1, 0x12687a0d, 0x1da1443d, 0xdd8f04bb, 0xd32687a4, 0x31ea2343, 0xc4d0f55b, 0x3b52887a, 0xb31de166, 0xb0550f5d, 0x13d94a87, 0x9ac1e5b4, 0x7b7160f6, 0x543b826c, 0xcb21de9, 0x877e5d0f, 0x97e3dc2f, 0xf1d331ee, 0xe0798d04, 0xfc723de8, 0xee49b1e, 0x2c87c055, 0xe42763be, 0xd8f35a09, 0x22c87c35, 0x1e21743e, 0xd04f8d32, 0xe1aca79c, 0xb9f22463, 0xc4d8f962, 0x3e76ac7c, 0xb39f435a, 0xd55acfa6])
set_option maxRecDepth 10000 in
def packedNum_238 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb3ebace7, 0x5b61f656, 0x7dcdd8fb, 0x543efcf4, 0xc6bb1f83, 0x87e4d58f, 0x57d3f36f, 0xfd5b21fa, 0xcc7ed594, 0x396a3e42, 0x8fc9339f, 0xad47ef59, 0xf416a3f8, 0x98fe5ab1, 0xb4a87f4d, 0x1fcb543f, 0x91cff2bb, 0xfd4de7dc, 0x69fbc653, 0xf5f4ffa3, 0x4006ac7f, 0xb2200b66, 0x5595005, 0x44034a88, 0x62c20235, 0x7ca59901, 0x353e92d4, 0x491e9f5a, 0x880cdc8d, 0xb7c3f76e, 0x21bf203, 0x6a7d45e9, 0x4b543ec4, 0x102abb20, 0xaca816d9, 0x602240a, 0xd9034172, 0x10743bc0, 0xa0723328, 0x96d03d29, 0x116a6820, 0x320935b4, 0x690877c2, 0x4144c482, 0xa120aa6a, 0x2eda9059, 0xa1e006c8, 0x1a994103, 0x832d6d06, 0x631e1088, 0x6d35a0d2, 0x4838d990, 0x46a41d6d, 0x7881b20f, 0x665060e8, 0x26341f4, 0xd085b0a1, 0x6d2844d8, 0x1193441d, 0xd904ca22, 0x30ac83e5, 0x14205a1e, 0x5110909a, 0x1a2bc828])
set_option maxRecDepth 10000 in
def packedNum_239 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf212a344, 0x8159099a, 0x2850b43c, 0xa2213934, 0x36579054, 0x44286bc8, 0x9e20893, 0x85251106, 0x3c412268, 0xa8a220c9, 0x883a5310, 0x82641e2b, 0xad208f2, 0x743cc0d9, 0x615e2860, 0xd0b5a8a1, 0x6b285cd4, 0x17b6c3e8, 0xe90c1bb2, 0x706c8639, 0x14383a1e, 0x59c7a01b, 0xe906c865, 0x814403a1, 0x40d90ceb, 0x2890743d, 0x3021a568, 0xd61110d6, 0xa42b2cc3, 0x9b321696, 0x86ed9d0d, 0x6f4386d4, 0xd62d21cb, 0xe8751890, 0x56f43bac, 0x7b02221e, 0xec85c5e8, 0xf67243d6, 0x10ff3d21, 0x6d8880d5, 0x1d460441, 0xb10e1b02, 0xd06c884d, 0x94503a1e, 0xd450c92e, 0x43ad0876, 0xd0f70364, 0x8d44a2c1, 0x444af087, 0xb08f7836, 0x8b1b10f9, 0xc1f006c8, 0xdb022326, 0x890d8511, 0x6d4498da, 0xc41b222d, 0xe5180e87, 0x34143147, 0x129a4a1c, 0xda887595, 0x9036444a, 0x90fdb08f, 0x2cc3e611, 0x2625a44b])
set_option maxRecDepth 10000 in
def packedNum_240 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x69135a12, 0xe6d46a6d, 0x227d6744, 0x96d140b3, 0x524c68a2, 0x3229a6b4, 0xada9151b, 0x4568b48a, 0xb7a2bd67, 0xe80d9162, 0xa4596a23, 0x41b222d6, 0x51a0e87d, 0x5145a466, 0x71aca2db, 0x28bad851, 0x4554556d, 0x17e2ea2f, 0x6c8931b5, 0x703a1f60, 0x91803114, 0x24c8c21b, 0x2813e44b, 0x8d188b72, 0x42688c6d, 0x22d17646, 0xdd91951a, 0xf70ac8cc, 0xa14785a1, 0x8510d4c9, 0x4512bc89, 0xaf233a34, 0xf01591a1, 0x42900b43, 0x8af23493, 0x8d48d114, 0x5646b6bc, 0x442d0fc8, 0xc8d84d0a, 0xb5e4532b, 0x158ae236, 0x888dc911, 0xd97446f2, 0x11c12222, 0x2988e251, 0x2e174455, 0x287e8232, 0xf26c5241, 0x22b94e44, 0x9f1178b2, 0x738e28e4, 0x50fd8464, 0x538a4c2, 0x4492c88b, 0x3222f974, 0xeb1a51d1, 0x64766a88, 0x1b23bd7, 0x3fa0d87f, 0x7c295074, 0xf81b23c4, 0x852c0e87, 0x3664798c, 0x1edb523d])
set_option maxRecDepth 10000 in
def packedNum_241 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa88f91a9, 0xf36447d6, 0x11fdaa23, 0x8b08f6d6, 0x3647c, 0xfca5c1d1, 0x4de8ee8, 0xa40b6148, 0xda5209b1, 0x108c8f6, 0x1241a5a2, 0xad69211a, 0x4864a690, 0xab243a5b, 0x12d69221, 0x648a8b49, 0x1d10103, 0x9168cca6, 0x5148c4a6, 0x39a9a46b, 0x8912d652, 0x96648f26, 0x80c2b245, 0x68532168, 0x315e4902, 0x9245af24, 0xb440815, 0x4913429a, 0x7920ca22, 0x36bc90e5, 0x24a14449, 0x531254a2, 0x8a2b8912, 0x6a3014a4, 0x20e925a3, 0x4976da8c, 0xbe24c356, 0x355f5265, 0xa20506c9, 0x9214e03, 0x9375c0c1, 0x3a20606c, 0x723e14e8, 0x440e0d92, 0x3629e07, 0x27633904, 0x5493d1ad, 0xfb6438b2, 0x1281be24, 0xaf89431c, 0xc612a4a2, 0xf128db81, 0x5af8948d, 0x1c692a4a, 0xd5929a38, 0xa86ae94e, 0xfa51b5a4, 0x31492a5a, 0x4a68d494, 0xb5a55567, 0xc65692ae, 0x14ac6ac8, 0xabea56d7, 0x4160d92b])
set_option maxRecDepth 10000 in
def packedNum_242 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2629f074, 0x38951841, 0xc78e4c8e, 0xa6d3e527, 0x2a9b0a4e, 0x6c95f1b1, 0x3a20c0, 0x8e3c9515, 0x4fa7904c, 0x55b7149e, 0xd92c2be2, 0x926441a0, 0xa58a443c, 0x1f12b5b8, 0xe06c893, 0xf95083a2, 0x4d052691, 0x4a569294, 0xaca51b51, 0x5f1992c9, 0x64b08d49, 0x83810783, 0x92e1f125, 0x713ca264, 0x40232573, 0x49669688, 0xb424b44d, 0x2d9ad25a, 0xce6c4da9, 0xc56b4b7a, 0xc8442225, 0x4b697294, 0x5da6b4ba, 0x692f1ab2, 0xe8d497ad, 0xa5fd674b, 0xd9302b5, 0xa2074424, 0x8a60a332, 0xad65309a, 0x4c38cc97, 0xb526246a, 0x260d9116, 0xd4c56c24, 0x89a224c6, 0x98259931, 0x664c7468, 0x502b2643, 0x85461688, 0x95e4c926, 0x3291a25c, 0xac996d79, 0x205a2150, 0x13309a15, 0x2bc96651, 0x66a344ba, 0x78c25222, 0x60ac99cd, 0x15285a21, 0x510d889a, 0xbb2bc968, 0xf267a344, 0x2511341a, 0x30d46c9a])
set_option maxRecDepth 10000 in
def packedNum_243 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa2269244, 0x7a53134c, 0xc30e46c9, 0x8ae1f424, 0x61e8d92f, 0x464d4488, 0x982510b8, 0xc96e4d8a, 0x9544bf29, 0xc411b261, 0xf87d2938, 0xb4714d54, 0x88602326, 0x26c54e12, 0x6014e4b8, 0x91114aa2, 0x146c9885, 0x1f524e31, 0x16535d2a, 0xd96c89b1, 0xb26d5654, 0xe88641, 0x4dbad055, 0x1d10d036, 0xb9190aa4, 0x421b06c9, 0x9ba26eb6, 0x9bed9137, 0x684e06d0, 0x7022270c, 0x49c4d588, 0xc5a4e06b, 0x8741b270, 0x7e5540e8, 0x1b614da4, 0x9381b4a7, 0x2d48ca56, 0xa52404c7, 0xa93912d1, 0x66ac9ca9, 0xa73d674e, 0x54d3a2b7, 0xc82d69d2, 0x52754664, 0x95993ae3, 0x4edad49d, 0xb1a3314b, 0xde9193b8, 0xd4f08aa9, 0x232a78c5, 0x9e51b53b, 0x5e4e624a, 0xbd33279a, 0xe9e919d3, 0x5634f58d, 0x3deb5a7b, 0xb0796505, 0xca544f82, 0x13e9aa27, 0x24a9f716, 0xe61414e7, 0x913a92a1, 0xc4e89e09, 0x27e27c4e])
set_option maxRecDepth 10000 in
def packedNum_244 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd593f53f, 0xfe8e09e8, 0xa7fc724, 0x950f34a, 0x4eb4c8a0, 0xbb280b54, 0xd049540a, 0x43ce2829, 0x53a281a6, 0x9ead593c, 0x67502aca, 0x16b7a825, 0xea0c9994, 0x2365078c, 0x425b3284, 0xcea14da9, 0x656f50ba, 0xd434afa8, 0xacc93059, 0x87d6a50e, 0x594433d2, 0x26cca22d, 0x288b5451, 0x51d44ebb, 0x648c860, 0x2a84a4a5, 0x91b543a3, 0x50a4b4a2, 0xb328ab56, 0x2e591459, 0x55166c8a, 0x4aa28c56, 0xa34d5146, 0x3551b8b0, 0x489ea821, 0x4a0e958d, 0x37250b4b, 0x439ba28e, 0xfca3adf1, 0xfb5451e6, 0x5482bb28, 0x4b4a0a4d, 0x90b6450c, 0x19482b2a, 0xa2d443c1, 0x2912424c, 0x58d48d35, 0xcb2d6922, 0x52923664, 0xd1a9495b, 0x21f06ca4, 0x9995583a, 0x4e58cf40, 0x35286c2a, 0x5b4a94b6, 0xa5491149, 0x4c52b488, 0x992e292a, 0x4a589a94, 0x16a52dad, 0x4beb5297, 0xce4400d9, 0x8c6f5308, 0x48841329])
set_option maxRecDepth 10000 in
def packedNum_245 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6ca6498, 0x5683a222, 0x794b0291, 0x324aa5c1, 0x29a23e53, 0xd4d4d52f, 0xa525aa6c, 0x329bc603, 0x2d9d4e1b, 0x53a6d4a7, 0x2d29db6f, 0x791894de, 0xf53dacea, 0x93d29f56, 0xa7edd94d, 0x7a540ce4, 0x9896aa0e, 0x8a84d50e, 0x4605436d, 0x5133c29e, 0xc074e4b5, 0x2b6c53a6, 0x951b3c2a, 0x7444a0d, 0x8a9252ae, 0x74ea0969, 0x4464a605, 0xa83a3e4f, 0x5a14f5a8, 0x2606ca8f, 0x695783a2, 0x2574ea49, 0x4f5464a6, 0xbc29f351, 0x4e0d9522, 0x25492884, 0x1b0a7b23, 0xa951b150, 0x6c22806c, 0x31b02a59, 0xaa9ad855, 0x56d54e8d, 0x8a41b2a5, 0x7e5600e8, 0xd3413ef2, 0x553da4a9, 0x6d2a88d8, 0xa3d65546, 0xd9522b6a, 0xd0c04540, 0x29786c52, 0xd853dd19, 0x2b08ca82, 0x523395a2, 0x909334b, 0x3534b4aa, 0xb3aa8a6a, 0xa75bd54a, 0xb22c088a, 0xcb1a3415, 0x99c5ad24, 0x6a5546cc, 0x5a2d2aab, 0xeaaf59d5])
set_option maxRecDepth 10000 in
def packedNum_246 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x836558ad, 0x565a8916, 0x6ca955a9, 0x883a22e0, 0x4f489995, 0x6d2ab4d8, 0xadc55555, 0xb55722ea, 0xf06ca9d1, 0x15903a22, 0xd8557537, 0x5f6c6abc, 0xaa853695, 0xc970c649, 0x560688aa, 0x2218d135, 0xc4d11585, 0x431b26aa, 0x5262b1a4, 0xa14d3155, 0x4a23008c, 0x48929598, 0xc6384d55, 0xa6455749, 0x42da72ad, 0xe2ac8df1, 0x88465658, 0x4ad02511, 0x26aaa649, 0xac24e31d, 0xd1539322, 0xc69cab89, 0xab336450, 0xd959e34, 0x33088464, 0x52b43662, 0x51a95a5b, 0x56b6a8ad, 0xaa2b6364, 0xd2d615b5, 0x656a8b0a, 0x41d11a03, 0x7e24fcad, 0x6956e6c2, 0xbc092b4b, 0xcae00795, 0x3a23506, 0x5c49995b, 0x96ae450d, 0xa3435732, 0x95d5a5ab, 0x28446c11, 0x129523d4, 0x91a8ad2, 0x74b4aec9, 0x11b83657, 0xd0cadc1d, 0x79696af0, 0x991c0445, 0x656d098a, 0x57a6ac8d, 0x2d2bdb5a, 0x720d95f2, 0x32b80744])
set_option maxRecDepth 10000 in
def packedNum_247 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4a99ea93, 0xafcd455f, 0x5957f6a6, 0xd0922bdb, 0x8af04a15, 0x92458048, 0x5e4942ba, 0x98b02911, 0xe25c57b4, 0xc8e81b2b, 0x6c8b0515, 0xc237c583, 0xc1616382, 0x76f8b0cd, 0x2c447058, 0x9588ec22, 0x5e4b4a64, 0xbac4b565, 0xcd69629a, 0x58b6beb0, 0x352c2c52, 0x1959d622, 0x458dad6b, 0xd2d11e04, 0xb1cd5957, 0x7d58fae2, 0xf41b2c85, 0xa5720e88, 0x3615822d, 0x646362c6, 0x7447c0d9, 0x6b712ba0, 0x964abe2c, 0x6e247e0d, 0xa747c58f, 0xe89001b2, 0x427e5760, 0xac33513f, 0x19964dac, 0x928d4b23, 0x89208365, 0x4119641b, 0x4cf2d448, 0x2d2ca242, 0xc49a9655, 0x75336ac6, 0xa9acb56, 0x8da56d0a, 0x564d02d6, 0x5dab29a2, 0x4b30d696, 0x5675998d, 0x66eb5acd, 0x744860d9, 0xb9332bc0, 0x5671a09e, 0x6a2b3ad2, 0xcc35959e, 0xa967e332, 0xaad4b411, 0x92203654, 0x1b5685b0, 0xa2488a9d, 0x22ce2645])
set_option maxRecDepth 10000 in
def packedNum_248 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x891168da, 0x598498b4, 0x2e2cea64, 0x4ad11665, 0xa24508cb, 0x89295e84, 0xb3493965, 0x7c59f4a8, 0x9e38ad33, 0x448c1196, 0xa4e2be09, 0x5292a2cd, 0xa8b40991, 0x4c595a86, 0x91c1b2d, 0x6e8b54d9, 0xd63645ab, 0xa16b5b42, 0xf6acb5d1, 0x2d6b5a5a, 0xd96ba2d, 0xc0074492, 0x79fb13f2, 0x2d856c0b, 0x5b26c6b6, 0xb52d6b69, 0x66da9348, 0xa5a34d4b, 0x891ada36, 0x6dc49cb9, 0x2f390256, 0x7caa9d51, 0x69bc5752, 0x16f5b52c, 0x60d2aadb, 0xc6b56975, 0xc26f5b74, 0x1158ae2d, 0x488b7259, 0x3715a5ba, 0x9d6edb52, 0xdadeb795, 0x2dd1305b, 0x9316fa3d, 0xbf290b7e, 0x221ab5c5, 0xc971701b, 0x5c14c8aa, 0x2d2e1344, 0x86da9581, 0x5c4aceb, 0x63d2e123, 0xb8cd3171, 0x5c5c6490, 0x1db229bb, 0x8b90d317, 0x3645c96b, 0x72e3a2e5, 0x4e5d048d, 0x892b3702, 0x4eac979c, 0x8bab9915, 0xe456d5cd, 0x8173ab72])
set_option maxRecDepth 10000 in
def packedNum_249 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe6d0b96d, 0xae7c685c, 0xd34ba491, 0xd16aaba0, 0x2ae93565, 0x6d99739b, 0x5d46b8ba, 0x3a2eab64, 0xad1f173a, 0x85d72c8b, 0xdb22ec16, 0xbacde174, 0x235d98f0, 0x69aa9751, 0xabb6d757, 0xc6d5cf8c, 0x6f09aaec, 0xc8b888d5, 0xa4705cc6, 0x16f49aae, 0x6e8b90da, 0xe4c685cd, 0x691c0ad2, 0x24b4bb8d, 0xaeeb5a56, 0x49cbb091, 0x922566e4, 0x29d612f3, 0xc535100a, 0x5de2a68f, 0x22aef95f, 0xd8935509, 0xf5e04a6a, 0x8ae2f0a5, 0xbc45d12f, 0x6a5e3488, 0x91ad26a1, 0xbcb59d7, 0x46a5e326, 0x79d262f3, 0xb8bce521, 0x43744a66, 0x16652e2f, 0x688bd29d, 0xd2a6a5ea, 0x9d7adad2, 0xdad6bd95, 0x2f52305e, 0xd317ba35, 0xef490bde, 0xa2c435c5, 0xd317c1b, 0x5f16b8b9, 0x322f9374, 0xdc48d7ce, 0xb37424e5, 0x4979c992, 0xb91174eb, 0x665d18bc, 0xd6352fa4, 0xbe6d417, 0x4585d16b, 0x7d9ae2ed, 0xc8beedd1])
set_option maxRecDepth 10000 in
def packedNum_250 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc46c5d18, 0x17e52a2f, 0x6a8bf496, 0xfc3685d2, 0xd576e342, 0xc46abca4, 0x2fa3545e, 0x8d57da38, 0xc86b0bda, 0xc2fab645, 0x40997c62, 0x2c205449, 0x19a8c92f, 0x960d97ed, 0x13d92644, 0x1b2fe34, 0x5860e893, 0x264f8466, 0x10151268, 0x68064bcb, 0x365fd46, 0x3e919127, 0x6cbfcd05, 0x283a24f0, 0x8f689996, 0x74bfe0d, 0x78123600, 0xacdd8939, 0xe25e7284, 0xb009333a, 0x4ed8089b, 0x427ec06, 0xbb02a336, 0xe8ed8191, 0x60847ec0, 0x24128044, 0xe248cb18, 0xd3db2825, 0xd20a0294, 0xa369353e, 0x4a25208c, 0x249b1638, 0xcc145398, 0xa3e60b2f, 0x8313a1d7, 0xf2c1adc5, 0x7c7160e6, 0x98423cb0, 0x744a60d, 0x61602c8, 0xb582cbeb, 0x24e0c229, 0xb09a7c61, 0xdc18513e, 0x166e2c2a, 0xe257c7c6, 0x811910eb, 0x2c90944a, 0xa730b936, 0x86551860, 0xc45e2c89, 0x9b8b0ca7, 0xc371c586, 0x4a25506c])
set_option maxRecDepth 10000 in
def packedNum_251 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x54ad2391, 0xec38da53, 0x3660b8a, 0xb281d12b, 0x5c5e8488, 0xc9783b02, 0x587532b0, 0x4ea6f49b, 0xfa7d61e, 0xa5019b0b, 0x708cc40d, 0x96584a25, 0x4e588492, 0xd2e272c, 0x730d1796, 0x69f98892, 0x6246e8c4, 0x3cb12c71, 0xb00d989a, 0xd2cc0744, 0xcb830f16, 0xc505f189, 0x606292fa, 0x8d3eb122, 0x2c54dc18, 0xc7c62b6e, 0x51ebe2c8, 0x944b2119, 0x61252cd0, 0x9838b8b1, 0x4a8c5a93, 0xada6459f, 0xc58b9be2, 0xa06cc5f1, 0x2b224a25, 0xda56992d, 0x238aec60, 0xd12d8366, 0xa484b381, 0x3972525e, 0xb6b18965, 0x225d4de8, 0x861f2fac, 0x1b0b1727, 0xc64da547, 0x2325c088, 0x78a097b1, 0x68e656cf, 0x2414d62d, 0x5952da7f, 0x9ab4e9ad, 0xa45a5d06, 0x17da352e, 0x26a4ba11, 0x313d633, 0xc4f7ca0a, 0xb2f2c1e5, 0xb1a23561, 0x9054711e, 0x254e29fe, 0xc317a796, 0xa4d57423, 0x6102e2c6, 0x38b1b235])
set_option maxRecDepth 10000 in
def packedNum_252 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe8d51899, 0x5cc6c8b, 0x81b2e847, 0x9ae5a897, 0x6a637682, 0x7c1b222c, 0x4a028c89, 0x3415a84d, 0x52a3531c, 0xd65f048d, 0x4a6b4d82, 0x9721b52d, 0x6cbe31a, 0x6783a260, 0x9cbe4919, 0x82566f84, 0x9d912f39, 0x4fcf8499, 0x392c6814, 0x9b0596f6, 0x8fd4091, 0x63a4c6a4, 0xb0b11a6f, 0x78d8d8ed, 0x65c86d2c, 0xc9913083, 0x8e8528f8, 0x5d63d6a2, 0x881b224c, 0x2acc9289, 0x45d63e6a, 0xbec91aa7, 0xb68ea56c, 0x435a5674, 0xd7262d2e, 0x8aec7f14, 0x20c5b640, 0x8990a2fb, 0x48dcc871, 0x322d6664, 0x14591ab5, 0x488b2c8f, 0x6b22c656, 0xe0f19263, 0x64a0a8c7, 0x3a321864, 0x96d6191c, 0xc64c8b0c, 0x43a32003, 0xc9a1f191, 0x3c64e6e0, 0x3c2a3208, 0x8c901d19, 0x5464207, 0x94032322, 0x40ca2119, 0x99306522, 0x1950a532, 0x2b4caad8, 0x2ba30656, 0x69961203, 0x10cccb29, 0x32d12065, 0x5a996c98])
set_option maxRecDepth 10000 in
def packedNum_253 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5d6a0cb8, 0x832b06a6, 0xe9019791, 0x6604d4cb, 0x2d329056, 0xc251d95c, 0x766229ec, 0xafb3195, 0xcb491999, 0x5365e494, 0x9a2bb32c, 0xeccf16d9, 0xb406688b, 0x9a9a9334, 0xc4cd6d69, 0x6b6a66c6, 0x994c2b33, 0x262cb016, 0x37143669, 0x2d9bca3b, 0x129ece05, 0xb3915367, 0x56d9ccab, 0x752bece8, 0x532da466, 0xd14d97d2, 0x6778aece, 0x2fb3c45b, 0xd2d019e6, 0xa67a6a4c, 0x1b133db5, 0xcfada99f, 0x4067e278, 0xe9a83353, 0xcfe9419, 0x45d6806a, 0xa06b433f, 0xccd055a9, 0xc86a6540, 0x9a0cb332, 0xac4d085a, 0x4356e685, 0x419ada03, 0x7278cf6d, 0x33634068, 0x9819f1a8, 0x896c0d10, 0x6b4546c6, 0xf5b5a2e3, 0x68c2acd0, 0x2b34215a, 0xc0969971, 0x968dac2c, 0x5a034756, 0xcfad419b, 0x40665460, 0x3d2c33b2, 0xd0a9a1a, 0x45868d4f, 0x99918348, 0xe0cee901, 0x22786914, 0x199d1834, 0x4b0cf090])
set_option maxRecDepth 10000 in
def packedNum_254 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x47278692, 0x19a1183, 0x64b0cf29, 0x349a6868, 0x901a5118, 0x7e4b4d2a, 0x8343a6a6, 0xf5a9a592, 0x6988dad2, 0x2c34cb60, 0x375a9a6a, 0xd69c4c0d, 0x9a834ec6, 0xd3f161a7, 0x316a0260, 0x88a9b509, 0x4d4656da, 0x96a6a42c, 0xa9920352, 0xa6d4e9a9, 0x495b6a82, 0x1aa81235, 0x98d480d, 0x559246a8, 0x91ab1263, 0x5068d5a0, 0x35484c6a, 0x981ab8a0, 0xb00bcd5e, 0x9358a506, 0x6d81ac92, 0x6b4ae0d6, 0xb435ab68, 0x5c159ada, 0x76b10b4d, 0x12fb5ba5, 0xd7315dae, 0x6a6ba8be, 0xeeb13590, 0xd795a9a, 0xd686b94a, 0xae92835e, 0xc0d7d5e1, 0xfc6c6bb4, 0x1b00b635, 0x6c0d8298, 0x61c6d6c2, 0x95afeb6b, 0xeadad7b5, 0x35e2606b, 0x569b1033, 0xc6460d8a, 0x533f25a6, 0x941b1d3, 0x6bfad4d9, 0x2eb64c55, 0x871b5b2a, 0xe6c402cd, 0x1b036586, 0xd9ad89b3, 0x3467e048, 0x38923628, 0x8d9e931b, 0x9246d004])
set_option maxRecDepth 10000 in
def packedNum_255 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb4926368, 0xc8da6091, 0xa17c6c90, 0x1b55b836, 0xe8d8619, 0x6b1646ca, 0xf1b5da43, 0x9690db11, 0x36d3686d, 0x55db6e32, 0xd92bedae, 0x136e2606, 0xc569b753, 0x6df460db, 0x2837025a, 0xc4949b85, 0x46e3048d, 0x81a37202, 0xdca931b7, 0x50651028, 0x9db83733, 0xdd15c1b, 0x47c6e96e, 0xbadb0375, 0x34caa059, 0x78466990, 0xdb302535, 0x25edd849, 0x739476ed, 0x5dba4a7b, 0xe486dd65, 0xb77a476e, 0x93dbc125, 0xf28aede2, 0x5379c5b6, 0x9185b342, 0x6f58dade, 0x36379360, 0xe6dc1bda, 0x46f7af8d, 0x1b837c14, 0xd871f1bd, 0x6a6f68cc, 0xd5b837bc, 0x4df2569b, 0xa406fa2d, 0xbf12d37d, 0x86d0e9a9, 0xf14b6fd2, 0xdbfcadb7, 0x8b6e0115, 0x81466701, 0xa9c0e353, 0x46c0d7f5, 0x361c6d70, 0x131c1412, 0x6248dfa, 0xa3838247, 0xc131be41, 0x708248df, 0x2632b134, 0xe091c25, 0xc6fa068d, 0x89237f84])
set_option maxRecDepth 10000 in
def packedNum_256 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe000f1c2, 0x7c7020a8, 0x31b83859, 0x8e020f1c, 0x8646bf0a, 0xc34aa381, 0xd0e1cd41, 0x846470fa, 0x1c183538, 0x2d4e224c, 0x89a60712, 0x81c51313, 0x6480e2a5, 0x38b81571, 0xd41c60af, 0x1a6a4e32, 0xeb2e8157, 0x609da780, 0x71c05ee3, 0x2bb59847, 0x1c17db98, 0xa7162ace, 0x529b8c95, 0xe3c95dc7, 0x5f71f4b6, 0x862bb902, 0x4e4517dc, 0xd6271a2d, 0xc92b5391, 0xd0e42d41, 0x1350725a, 0x1c9abc39, 0x6c0e4e11, 0x9446c723, 0x81ca4363, 0xb6c0e549, 0xb9646d72, 0x595ca2b6, 0x26adae4b, 0xd3923607, 0x1a9b382, 0x72d280e1, 0xb533f15a, 0x9e12dcb8, 0xb6e50a6d, 0xe2bb8485, 0xe6117dcb, 0x6a7316a0, 0xca2ab945, 0xae67175c, 0x16e72c8d, 0xcd53039a, 0x78e6c989, 0x916472f2, 0x1cdd3e39, 0x278e70dc, 0x96164730, 0x91cccba3, 0xa060e729, 0xb9d83173, 0x12dcf021, 0xab0a4e7a, 0x36885a6, 0xe569cf8a])
set_option maxRecDepth 10000 in
def packedNum_257 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6ac086e7, 0xa336904b, 0x6a529c54, 0xf74048ee, 0xa2bba0a4, 0xe8716dd0, 0x61736294, 0x1636ba24, 0x8e84981d, 0xa707468d, 0xd1ebe3a1, 0xf8e889c1, 0x346672c8, 0x1d1e353a, 0xd4e8a9c, 0xa413070a, 0xa9d24ad3, 0x74acd0e5, 0x3a546671, 0x5a9d2e35, 0x4c4c0e51, 0xa39646d7, 0xa9f1d28a, 0x74e6e0e9, 0xb2394154, 0x9e951d2c, 0xf6b508ee, 0x13036d04, 0xea2989d4, 0x1364b026, 0x400bb260, 0xed3406da, 0x17469f03, 0xd4db83a9, 0xe0ea4181, 0xa97c7542, 0x1d59383a, 0x8f8eaedc, 0x5ed7c6f6, 0x51d601e3, 0x90c8e041, 0x3ac97c6c, 0x129d69b8, 0xb0b4da8, 0xa3ac8787, 0x8dc1d6d3, 0x75d0e0eb, 0xb03af07c, 0xbe9c1d6c, 0xc7606e0e, 0x6be3a347, 0xec24f1c9, 0x6474a2a8, 0x893e3991, 0x4ec6dc1d, 0x95a73729, 0xd88bc3a6, 0x96c9c04d, 0x605b6d50, 0xdce0a5b8, 0x47ae9c56, 0xa9861764, 0x85d6834b, 0x32d2eb85])
set_option maxRecDepth 10000 in
def packedNum_258 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3b2a3d76, 0x901c3435, 0xbf8d4ecc, 0x3a796a6, 0x11a9d9da, 0x7684c0e5, 0x253b4a62, 0xd4d41b58, 0xa6c38bae, 0xd2839c94, 0xe59175da, 0x6e76c8c4, 0xbab33b6c, 0x2edf5a9d, 0xc597708a, 0xdba32bb8, 0xa8ee51b5, 0xa1547730, 0x1db0b23b, 0x8b0ee05d, 0xb7174775, 0x51dd8be3, 0x12e8eee5, 0x3b695477, 0x169de0b2, 0x7a294ef2, 0xbbbdc537, 0xb16ddf22, 0x77e8beef, 0x2d3bc83c, 0xd01dfd, 0xc7816b4f, 0xcb53bd03, 0xf04d01df, 0x267836d4, 0xad3c20, 0xef0a91de, 0xa5778649, 0xe212fbc3, 0xa6f04d29, 0x54577898, 0xde2e2dbc, 0x2d4f1917, 0xc6a66781, 0x89e39353, 0xadcf1f5, 0x3c8a5679, 0xd69e392d, 0x92ac2f06, 0xe3c9d697, 0x8151dec1, 0x789680f2, 0xb43cab58, 0x24de1e3d, 0x77c078f, 0x9b83c534, 0xf1cde1e5, 0x4077d078, 0x5dac3c5b, 0x8f26de1e, 0x34077e07, 0xe41ac3c6, 0xd4f30da1, 0xd46d799a])
set_option maxRecDepth 10000 in
def packedNum_259 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9e6c2a3c, 0x8daf395a, 0xcf05479d, 0xd1e7c9a3, 0x10d8f404, 0x3d15707a, 0x5a1e8c32, 0xa5ad0f49, 0x2bd35787, 0xd5b5e96b, 0x7a78aaf4, 0x9a3d445d, 0x544d1ea4, 0x47a72c8f, 0xcabbd417, 0xf5857dea, 0x7c7ab088, 0xb0223d6c, 0x8f5c191e, 0x1347af8c, 0xec49a3d8, 0x7ef644dd, 0xa1477b32, 0xded5a3bd, 0xb8f6cd2, 0xd907c7b7, 0xf1ee2b83, 0x98f8f661, 0x3da06c7b, 0x1b1ed436, 0xb60f8f75, 0x33ddd7c7, 0x71a9eea3, 0x7bc8ccf7, 0x9a3dec6a, 0x7e4d1ef8, 0x477f488f, 0x4b23de15, 0xf80171ef, 0x647c1ad0, 0x841bbe14, 0xef6e15de, 0xb577c00b, 0xf11afbe1, 0xd0f86171, 0x205c7c5a, 0x5f1abc3e, 0xadaf8b59, 0xe3c557c6, 0x91f222eb, 0x84e8f8e9, 0x3e4c6c7c, 0x199f2abe, 0xca8d4f93, 0x53e5c667, 0x6951f323, 0x7cc4c8f9, 0x1fbd1837, 0xe604deb8, 0xb79402ee, 0x80fbcd81, 0xeea48de7, 0x7c7cd4e8, 0x34b03e70])
set_option maxRecDepth 10000 in
def packedNum_260 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8f9e9c1f, 0xb707d04f, 0xeea3e3e8, 0xa8f4b5f1, 0x39647bc2, 0x1f493e3d, 0x6e8fa45e, 0xea07c7d3, 0xf1f54b83, 0x34c0fac5, 0x3ebb707d, 0x5f1f263e, 0xcb4a8f8b, 0xe3e3a647, 0x9e1f61b, 0x63f088fb, 0x22320044, 0x84111904, 0xa64306cc, 0x1b3b603, 0xeda0e991, 0x3a64506c, 0x65b03b70, 0x4c8c0d9f, 0x83676f07, 0xdc01d323, 0x74c900d9, 0x48367710, 0x1dc81d32, 0x288fb45f, 0xee16c7db, 0xe99281b3, 0xd08cee80, 0x3ef04a7d, 0x16192c2a, 0x4d06ceea, 0xe3bb03a6, 0xe9f1f7d3, 0x64e0a8fb, 0x1b3f0144, 0xee0e993c, 0x67e12f8e, 0x1d32803, 0xcd2099de, 0x577e248e, 0x922bbf1a, 0x4fca9a9f, 0x3407e54b, 0xf99b83f2, 0x8efcade1, 0x41577e72, 0x9fa62bbf, 0x2b4fd45a, 0xf4b407ea, 0xe1fadb83, 0x104cfd4d, 0x3f612065, 0x181fb491, 0xef02cfdd, 0x3bf81377, 0x88d9fc4a, 0x7f268efd, 0x23329034, 0xa80d9fb5])
set_option maxRecDepth 10000 in
def packedNum_261 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7f2460c, 0x8233f9a7, 0xefe12995, 0x427f4680, 0xd8133fab, 0x6fee0a9f, 0xa477f848, 0xfe925bfc, 0xaeff693d, 0xea5b7fc4, 0xdfd1a53f, 0x8b6ffd15, 0x2b8447ff, 0x69e00243, 0x8a4fead, 0x400c5a80, 0x11a00a35, 0x81094cb2, 0x2401a4e7, 0xad22010a, 0x8006a100, 0xa8400b50, 0xfcd02009, 0x8066e0f, 0xc133ffb4, 0xfd855a01, 0x5780846e, 0x29abc04a, 0xccb40d20, 0x367ed2c, 0x291832e, 0x4d0169c2, 0x682a80c0, 0xdfd0ad40, 0x49701c91, 0x825380f, 0x6e0452bc, 0x34bf0249, 0xc0a45781, 0x1120562f, 0x82090cbc, 0xd3fa96a7, 0xf18a05a2, 0x8188d502, 0x25330046, 0x32939e0c, 0x48166a10, 0xda440d24, 0x2ed4206, 0x408186a1, 0x71b840a3, 0xd02ad020, 0x5a7ef0a, 0x74a3bfb, 0xaf03c53e, 0x15f81f2, 0xa01da341, 0x8a7018d2, 0x11457821, 0x7e08e2dc, 0x72b50491, 0xc12a477f, 0x95e09927, 0x284bf04e])
set_option maxRecDepth 10000 in
def packedNum_262 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9c06b4a8, 0x515e0a62, 0x82b8b705, 0xb541645f, 0x5a991fe0, 0xc82e4cd0, 0x413417a6, 0x4a0aa07, 0x6a7f02cd, 0xc1333fc9, 0xd0629aa0, 0x34a80868, 0xca33407, 0xcd0671aa, 0xad6a834a, 0x9fe8b541, 0x4cd06c95, 0x1c366837, 0x9a03e2d4, 0x605503c0, 0xbfd96a82, 0x19a0d922, 0x3aacd073, 0xb41da548, 0xa9720f12, 0x8108b507, 0x1540f826, 0xe255a09c, 0x67fc2b4f, 0x12541824, 0x12d1a0e, 0x55811695, 0xfe2ec1f4, 0xb0691960, 0x96a8408d, 0x1052b3fe, 0xad08499a, 0x945a8316, 0xa0801340, 0x4ab0500a, 0x9b4a842, 0x9610e2ac, 0x104d0891, 0x41482a82, 0x91611522, 0x4749108c, 0x54110268, 0x455a0a81, 0x7fe2b4fe, 0x26c19245, 0x7c9560e9, 0x58444bb0, 0x136c1a26, 0x14d1a12, 0x26814695, 0xac154118, 0xaffe5aa0, 0xa5584948, 0x12a33419, 0x5504809a, 0x5a5582c0, 0xa0fd32c2, 0x8ab02ad2, 0x34a4084a])
set_option maxRecDepth 10000 in
def packedNum_263 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6a132293, 0xe8c509b1, 0x427c6a84, 0x131f8820, 0x508a0fce, 0x428c588, 0x610214a3, 0x7e8098fc, 0x34429c60, 0xab1c2152, 0x584c04d0, 0x12ac2923, 0xacd9a14, 0x5584d04d, 0x5db5428a, 0xb09c09a1, 0xa6585546, 0x161ab429, 0xcb09e09a, 0xbb5a8544, 0x1f902042, 0x8e0fd213, 0x2bc78859, 0x21984224, 0x2088f0a1, 0x3c304866, 0x12198c22, 0x64088f0e, 0x53c40486, 0x519a000b, 0x8012d50b, 0x3340b35a, 0x2ed6a16e, 0xa85c8ad0, 0x1ad40116, 0xbb15a06, 0x48665089, 0x792a3c48, 0xccc1121, 0xa7c78a09, 0x99c2242f, 0x88f16121, 0x60486680, 0x20d9a03c, 0x6810c0d4, 0x30b60842, 0x919a82a4, 0xb0a90c09, 0x33605466, 0x1521853a, 0x3648ecda, 0xbc212578, 0x499a12a2, 0x8634d50c, 0x2d432256, 0x9493218d, 0x88658e10, 0x9a6431c7, 0xccdf212, 0x4067e08d, 0x89a442b3, 0x10ced821, 0x2348686e, 0x19d3a434])
set_option maxRecDepth 10000 in
def packedNum_264 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6d0d2d92, 0x5b5786a0, 0x99fc2243, 0x6cd020d, 0x196a682, 0xe9a0c1b4, 0x408cf1a0, 0x3c704a68, 0x129a1423, 0x8608cf1e, 0x3c804a6, 0x4131f942, 0x868498fd, 0x2c42bc50, 0xe11a18e, 0x8858680d, 0x5a843234, 0xd0d821a, 0x4786c06d, 0x2022436b, 0xcd140d9a, 0xa5a68b06, 0xa301b40c, 0x8cf220e9, 0x904a68d0, 0x9a38233c, 0x2d4f2612, 0x2d340805, 0x21b9b84, 0xb6b50b6d, 0x42e34081, 0xd021bdb0, 0x8f08d0ba, 0x3ca84a6, 0xed0211d2, 0x87069108, 0x25348846, 0xe6599e58, 0x68062d4f, 0x1ad405b5, 0xfcc10207, 0x507eb098, 0x962c42cc, 0x90e2da21, 0x46868cf, 0xe5c25349, 0xe1094d01, 0x98468686, 0x1e602534, 0x88d2811, 0x4b836696, 0xd9e641d3, 0xa074d300, 0x43936479, 0x9921cdbe, 0x9b06d0e4, 0x23ce03a6, 0xa0d9a702, 0x79d074d3, 0xb643a354, 0xe8d521d5, 0x8764cd0, 0xdb842534, 0xf0d8a1d])
set_option maxRecDepth 10000 in
def packedNum_265 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7c8798c5, 0xecbe43d2, 0x90f25121, 0x1548782a, 0x1f5aa43e, 0xf90944d2, 0xfb7c87e2, 0x2200be43, 0x2d90ec4d, 0x3e231881, 0xc61ecab4, 0x22f90fc8, 0x441a7c88, 0x55a212b8, 0xa208d106, 0x34429246, 0x8119a8c2, 0x885248d4, 0x23352846, 0x50151a9c, 0xc6a90a8d, 0x82344327, 0xf3e129aa, 0x346ab08c, 0xb02a4429, 0x4d5a119a, 0x347a009, 0xac013357, 0x88d62111, 0xa0366b20, 0x9e881d35, 0x74d6c0d, 0x5b8447a4, 0x11ae0223, 0xa088d721, 0x443d606b, 0xdd1aec22, 0xbc08910e, 0xd35e8366, 0xc0d9e941, 0x7a6074d7, 0x1335f836, 0x100d9b00, 0x66c10891, 0x1b36183, 0xd8a119b1, 0x44889684, 0x25ad3630, 0xd8e11a2, 0x4488a6e, 0xb241b364, 0xc2f4e0e9, 0x503688b6, 0x9ea01d36, 0x8cd9609, 0x678546ce, 0x29b40233, 0x108cf521, 0x3690546d, 0x129b4c23, 0xd406cf54, 0xa36a8546, 0xc0da22cb, 0x6d806cda])
set_option maxRecDepth 10000 in
def packedNum_266 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1b3d683a, 0x5e0e9b6c, 0xa88c0ccf, 0xa2f44686, 0xdb811223, 0x466dd088, 0x3da136f0, 0x4dbe1122, 0x4688f6b, 0x24136370, 0x88dc2112, 0x18466e20, 0x9ec02537, 0x94dc811, 0x728547b1, 0xda246b83, 0x8074dd00, 0x4490427b, 0x49224c27, 0xea06cfdc, 0x53dc83a6, 0x64aa1c89, 0x8948e10e, 0x1b44a364, 0x740e9bd8, 0xa6f706cf, 0x133dd83, 0xdf2119be, 0x46895684, 0x55ad37d0, 0xdf811a2, 0x8548966e, 0xbf82a37e, 0x88dfe151, 0x8447000, 0xa25c9238, 0x74e040d, 0x818367bc, 0x59ef41d3, 0x82d912e5, 0x38284689, 0x119ef825, 0x99484e0c, 0x744d0228, 0xe11a26c1, 0x7bf094e0, 0x21384046, 0x12152271, 0x270a08ce, 0x9344ea4, 0xe160da01, 0x5489e6d2, 0x7ca23860, 0x2e1a0da2, 0x8368a068, 0xf041d387, 0x74e200d9, 0xd6e7c20, 0x21292045, 0x8a31449c, 0x524618a3, 0x122953e4, 0x34e91489, 0xc3e9318a])
set_option maxRecDepth 10000 in
def packedNum_267 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x91a1fc98, 0xa64f914a, 0x3453a7c8, 0x211229d2, 0x8992d4e2, 0x22389046, 0x28111c4c, 0x6715068e, 0x1338b83, 0x151581c6, 0x2d8a86e9, 0xd496c3a1, 0x4e4a0da1, 0x367c507, 0xf181d393, 0x6ce4e099, 0x48267280, 0x22a41b39, 0x6ce5411, 0x4e16a72c, 0xc1cb8234, 0xf0891549, 0x39804472, 0xe9cc81b, 0x3306cf8e, 0x33e403a7, 0xa111cd01, 0x736088e6, 0x1b40d125, 0x56da5cdc, 0x47380a91, 0x41b45624, 0x15ad45ce, 0x468ae8bd, 0x149a39e0, 0xce7a11a2, 0x4473f08, 0xd04223a0, 0x88e84111, 0x7c707430, 0x1d102245, 0x8915ed9, 0xa3036745, 0xd9f241d3, 0xa074e8e0, 0x3a40447c, 0x11a274b5, 0xb04e0e92, 0xd3a50368, 0x2d85f2c1, 0x74b06d16, 0x223e603a, 0x9a0d9d30, 0x474e0a8e, 0xc1b458a6, 0x1655b9d3, 0x44750089, 0xcc923a88, 0x91684a22, 0x3708b527, 0x2d49a45b, 0xe116e8f2, 0xba348b86, 0x22e5b645])
set_option maxRecDepth 10000 in
def packedNum_268 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x269172d9, 0x5d93c8ba, 0xc22f09e4, 0xc26917ad, 0x45f23c8b, 0x8d22fdb8, 0xc06b917c, 0x9c603548, 0xc48df740, 0x8c14e0fb, 0xb8461340, 0xa40da1a1, 0xc7cd074e, 0x13046196, 0xd04d231, 0x348c1289, 0x189a462a, 0x8ea61523, 0x1448c748, 0x3273e464, 0x74ea80da, 0x21607cf0, 0x9d541346, 0x6cfa00a, 0x6583a8ca, 0x21d58224, 0x8088fa21, 0x3ac83675, 0x591f481d, 0xcc2cd186, 0xa4649348, 0xa511d682, 0x88b2e919, 0x3e44f16a, 0xbe48231b, 0x7e1ce8f, 0x92046297, 0xd09c233, 0x3a75b06d, 0x3cb03e98, 0x91a09b23, 0xb4475c0a, 0x34922468, 0x74eba0da, 0x7a607d50, 0x9d781346, 0x6cfac0a, 0x6a03a8d3, 0x21d7c224, 0x1088fae1, 0x3b103676, 0x991f601d, 0xd54cd1a0, 0x23b18548, 0x29923592, 0x8ab4b516, 0x38463970, 0xcc112345, 0x48a02d4e, 0x4223b404, 0xed6111da, 0x488ad4b4, 0x61b046bb, 0x91ae1323])
set_option maxRecDepth 10000 in
def packedNum_269 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x108d906, 0x36c1046d, 0xc11b8902, 0xf4608dd4, 0x23689b46, 0x26d1be94, 0x703608db, 0x1a384174, 0xf2611ba1, 0x47014a8d, 0x90238918, 0xe24951c6, 0x547201e8, 0x415a38d2, 0x8e54811b, 0xa846d856, 0xce0ba399, 0x8dc0ad1, 0x8ad47293, 0x1c416a39, 0x298e30b5, 0xa4a24741, 0x91d4d223, 0x5608eb2d, 0x3b6b4476, 0xd91dd182, 0x81448ef8, 0x23c4a447, 0x4611e250, 0x752408f1, 0x1e3c8a1c, 0x42971e65, 0x47a94f8f, 0x96a3d929, 0xf80291ee, 0x47b2408, 0x523dd2, 0x8f94811f, 0x2947d240, 0xf496a3e5, 0x8f80491, 0x12847d94, 0x1f89023f, 0x608fd25d, 0xfd1847f3, 0x11fe92a3, 0xa609004c, 0x3f80b480, 0xd92040ba, 0x19409010, 0x2410a048, 0x6a120019, 0x83258905, 0xa2419244, 0x746120cd, 0x483a4a90, 0x9823700a, 0x94d9210, 0x846e8149, 0x49724212, 0x8de02921, 0xa484340, 0x16492384, 0x890c2b92])
set_option maxRecDepth 10000 in
def packedNum_270 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8a2486d6, 0x21e8c243, 0x4090e4c1, 0x45204882, 0x522092a4, 0x1309114b, 0x44ca0489, 0x61228502, 0xb0349152, 0xa45d2048, 0x48122416, 0x8c250918, 0x42465a84, 0x902b2349, 0x48d92e91, 0x52468ae, 0x1c0491ce, 0x648e86c9, 0xe11247a3, 0x92046123, 0x1748fa50, 0x612a484, 0x49140b52, 0xd2849113, 0x2480ce48, 0x3b92506f, 0x9c1fc930, 0x525050a4, 0x2492929, 0x4a0a047c, 0x85252502, 0x204a8fb0, 0x24542d48, 0x2a925498, 0x95b4092a, 0x824b0364, 0xe6c125a5, 0x49686092, 0x1924b830, 0x2f069258, 0x4800649, 0x25b24c03, 0x9326c126, 0xb0498160, 0x625924c8, 0x49332692, 0xc2d49515, 0x25656a45, 0x4a905095, 0xd0224919, 0x926a1b24, 0x5493608, 0x4d83249a, 0xb526e52a, 0xc2489370, 0x24dc1e49, 0x4d272d0, 0x9cb4a93a, 0x6a4ec134, 0xa0b52725, 0x49db4a93, 0x9124f022, 0x3c46127a, 0x649c2489])
set_option maxRecDepth 10000 in
def packedNum_271 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcd524e01, 0x93e6a927, 0x3049f064, 0x7f1824fe, 0xc93f0992, 0x4b64a002, 0x28498250, 0x649422c1, 0xcb04a09, 0x12889b25, 0x2649434c, 0x364224a2, 0xa128a05a, 0xd0249466, 0xa51e3046, 0x7d1bc09, 0xa3120948, 0xea51c914, 0xa2a12924, 0x4a2a3694, 0x9a52e2c, 0x4d055298, 0x44710449, 0x8d2a4e42, 0x94d69529, 0x324a7124, 0x8a15a53d, 0xc9504812, 0x2d4a8b6, 0x29a56a53, 0x54952489, 0x50a24a9a, 0x92aa9225, 0x8449562d, 0x561224ab, 0xb12b256a, 0xd35494f2, 0x25692a4a, 0x69529659, 0xa9b4895b, 0x12569224, 0xc06d2a2d, 0x4ae83a95, 0xa255012, 0x560492b0, 0xc4748349, 0x60d24f41, 0x8f806d1d, 0x2247f844, 0xbc0d2400, 0x49070892, 0xa4af83, 0x22411252, 0x44960089, 0x582248a8, 0x922e1124, 0x84492208, 0x4a822491, 0x5525809a, 0x68369410, 0x25081d49, 0x6d25e11, 0xa183a930, 0xaa4c4134])
set_option maxRecDepth 10000 in
def packedNum_272 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30892880, 0x4b093093, 0xd42588a8, 0x646a12c6, 0x84b08209, 0x4082594a, 0x9652812c, 0x104b1810, 0xca8c2590, 0x696625d2, 0x8184b113, 0x2ce0ba59, 0x3096108d, 0xa00a4b38, 0x92d25125, 0xb5c96a0b, 0x5b0124b5, 0x612da0c2, 0x602496c2, 0x25b4124b, 0x492ca05, 0xb785496e, 0x625c0a64, 0xd2492e31, 0x4b913096, 0xd425cca8, 0x7402d2e8, 0x24ba82e9, 0xa04258c1, 0x9760512e, 0x1b4bb829, 0xf007a5cd, 0x97208d2, 0x4984bc94, 0x2f24825e, 0x40979041, 0xe8184bd0, 0x12f44825])
set_option maxRecDepth 10000 in
def packedNum_273 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_220, packedNum_221, packedNum_222, packedNum_223, packedNum_224, packedNum_225, packedNum_226, packedNum_227, packedNum_228, packedNum_229, packedNum_230, packedNum_231, packedNum_232, packedNum_233, packedNum_234, packedNum_235, packedNum_236, packedNum_237, packedNum_238, packedNum_239, packedNum_240, packedNum_241, packedNum_242, packedNum_243, packedNum_244, packedNum_245, packedNum_246, packedNum_247, packedNum_248, packedNum_249, packedNum_250, packedNum_251, packedNum_252, packedNum_253, packedNum_254, packedNum_255, packedNum_256, packedNum_257, packedNum_258, packedNum_259, packedNum_260, packedNum_261, packedNum_262, packedNum_263, packedNum_264, packedNum_265, packedNum_266, packedNum_267, packedNum_268, packedNum_269, packedNum_270, packedNum_271, packedNum_272])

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

def m_329 : Nat := 0xf0f0000
def s_329 : List Nat := [0x5050000, 0x3030000, 0xf0000]
def g_329 : Nat := 0x1070000
def bds_329 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_329 : KnownBin bds_329 := by intro b hb; simp [bds_329] at hb
theorem sub_329 : ∀ b ∈ bds_329, m_329 &&& b.1 = b.1 := by intro b hb; simp [bds_329] at hb
theorem gl_329 : ∀ b ∈ bds_329, canon b.1 g_329 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_329] at hb
set_option maxRecDepth 10000 in
def f_329 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_329 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_329 : dagCheckRootsF m_329 g_329 bds_329 (dagRefF 1 (dagTraceF m_329 s_329 3 f_329) l_329 0) s_329 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_329_0 : treeBlockF 0 1 (dagCheckNodeF m_329 g_329 bds_329 1 (dagTraceF m_329 s_329 3 f_329) l_329) = true := by decide +kernel
theorem nc_329 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_329 g_329 bds_329 1 (dagTraceF m_329 s_329 3 f_329) l_329) k = true := (fun _ h1 h2 => treeBlockF_at nb_329_0 h1 h2)
theorem lb_329 : LowerBin m_329 s_329 g_329 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_329 sub_329 gl_329 rc_329 nc_329
def m_306 : Nat := 0xf000f00
def s_306 : List Nat := [0x5000500, 0x3000300, 0xf00]
def g_306 : Nat := 0x1000700
def bds_306 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_306 : KnownBin bds_306 := by intro b hb; simp [bds_306] at hb
theorem sub_306 : ∀ b ∈ bds_306, m_306 &&& b.1 = b.1 := by intro b hb; simp [bds_306] at hb
theorem gl_306 : ∀ b ∈ bds_306, canon b.1 g_306 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_306] at hb
set_option maxRecDepth 10000 in
def f_306 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_306 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_306 : dagCheckRootsF m_306 g_306 bds_306 (dagRefF 1 (dagTraceF m_306 s_306 3 f_306) l_306 0) s_306 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_306_0 : treeBlockF 0 1 (dagCheckNodeF m_306 g_306 bds_306 1 (dagTraceF m_306 s_306 3 f_306) l_306) = true := by decide +kernel
theorem nc_306 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_306 g_306 bds_306 1 (dagTraceF m_306 s_306 3 f_306) l_306) k = true := (fun _ h1 h2 => treeBlockF_at nb_306_0 h1 h2)
theorem lb_306 : LowerBin m_306 s_306 g_306 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_306 sub_306 gl_306 rc_306 nc_306
def m_284 : Nat := 0xc0c0c0c
def s_284 : List Nat := [0x4040404, 0xc000c, 0xc0c]
def g_284 : Nat := 0x4040c
def bds_284 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_284 : KnownBin bds_284 := by intro b hb; simp [bds_284] at hb
theorem sub_284 : ∀ b ∈ bds_284, m_284 &&& b.1 = b.1 := by intro b hb; simp [bds_284] at hb
theorem gl_284 : ∀ b ∈ bds_284, canon b.1 g_284 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_284] at hb
set_option maxRecDepth 10000 in
def f_284 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_284 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_284 : dagCheckRootsF m_284 g_284 bds_284 (dagRefF 1 (dagTraceF m_284 s_284 3 f_284) l_284 0) s_284 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_284_0 : treeBlockF 0 1 (dagCheckNodeF m_284 g_284 bds_284 1 (dagTraceF m_284 s_284 3 f_284) l_284) = true := by decide +kernel
theorem nc_284 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_284 g_284 bds_284 1 (dagTraceF m_284 s_284 3 f_284) l_284) k = true := (fun _ h1 h2 => treeBlockF_at nb_284_0 h1 h2)
theorem lb_284 : LowerBin m_284 s_284 g_284 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_284 sub_284 gl_284 rc_284 nc_284
def m_277 : Nat := 0xa0a0a0a
def s_277 : List Nat := [0x2020202, 0xa000a, 0xa0a]
def g_277 : Nat := 0x2020a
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
def m_389 : Nat := 0xf0f0f0f
def s_389 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_389 : Nat := 0x107070f
def bds_389 : List (Nat × List Nat × Nat × Nat) := [(m_329, s_329, 4, g_329), (m_306, s_306, 4, g_306), (m_284, s_284, 4, g_284), (m_277, s_277, 4, g_277)]
theorem kn_389 : KnownBin bds_389 := by
  intro b hb; simp only [bds_389, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_329
  · exact lb_306
  · exact lb_284
  · exact lb_277
theorem sub_389 : ∀ b ∈ bds_389, m_389 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_389, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_389 : ∀ b ∈ bds_389, canon b.1 g_389 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_389, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_389 : Nat → Nat × Nat := unpackForestF packedNum_12 5 10
set_option maxRecDepth 10000 in
def l_389 : Nat → Nat → Option Nat := unpackLinksF packedNum_13 packedNum_14 11 4 10 6 5
set_option maxHeartbeats 0 in
theorem rc_389 : dagCheckRootsF m_389 g_389 bds_389 (dagRefF 43 (dagTraceF m_389 s_389 6 f_389) l_389 0) s_389 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_389_0 : treeBlockF 0 32 (dagCheckNodeF m_389 g_389 bds_389 43 (dagTraceF m_389 s_389 6 f_389) l_389) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_389_1 : treeBlockF 32 43 (dagCheckNodeF m_389 g_389 bds_389 43 (dagTraceF m_389 s_389 6 f_389) l_389) = true := by decide +kernel
theorem nj_389_1 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_389 g_389 bds_389 43 (dagTraceF m_389 s_389 6 f_389) l_389) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_389_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_389_1 h1 h2)
theorem nc_389 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_389 g_389 bds_389 43 (dagTraceF m_389 s_389 6 f_389) l_389) k = true := nj_389_1
theorem lb_389 : LowerBin m_389 s_389 g_389 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_389 sub_389 gl_389 rc_389 nc_389
def m_409 : Nat := 0xffffffff
def s_409 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_409 : Nat := 0x115737ff
def bds_409 : List (Nat × List Nat × Nat × Nat) := [(m_389, s_389, 7, g_389)]
theorem kn_409 : KnownBin bds_409 := by
  intro b hb; simp only [bds_409, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_389
theorem sub_409 : ∀ b ∈ bds_409, m_409 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_409, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_409 : ∀ b ∈ bds_409, canon b.1 g_409 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_409, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_409 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_409 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_409 : dagCheckRootsF m_409 g_409 bds_409 (dagRefF 0 (dagTraceF m_409 s_409 7 f_409) l_409 0) s_409 7 = true := by decide +kernel
theorem nc_409 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_409 g_409 bds_409 0 (dagTraceF m_409 s_409 7 f_409) l_409) k = true := by omega
theorem lb_409 : LowerBin m_409 s_409 g_409 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_409 sub_409 gl_409 rc_409 nc_409
def m_325 : Nat := packedNum_15
def s_325 : List Nat := [packedNum_16, packedNum_17, packedNum_18]
def g_325 : Nat := packedNum_19
def bds_325 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_325 : KnownBin bds_325 := by intro b hb; simp [bds_325] at hb
theorem sub_325 : ∀ b ∈ bds_325, m_325 &&& b.1 = b.1 := by intro b hb; simp [bds_325] at hb
theorem gl_325 : ∀ b ∈ bds_325, canon b.1 g_325 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_325] at hb
set_option maxRecDepth 10000 in
def f_325 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_325 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_325 : dagCheckRootsF m_325 g_325 bds_325 (dagRefF 1 (dagTraceF m_325 s_325 3 f_325) l_325 0) s_325 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_325_0 : treeBlockF 0 1 (dagCheckNodeF m_325 g_325 bds_325 1 (dagTraceF m_325 s_325 3 f_325) l_325) = true := by decide +kernel
theorem nc_325 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_325 g_325 bds_325 1 (dagTraceF m_325 s_325 3 f_325) l_325) k = true := (fun _ h1 h2 => treeBlockF_at nb_325_0 h1 h2)
theorem lb_325 : LowerBin m_325 s_325 g_325 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_325 sub_325 gl_325 rc_325 nc_325
def m_302 : Nat := packedNum_20
def s_302 : List Nat := [packedNum_21, packedNum_22, packedNum_23]
def g_302 : Nat := packedNum_24
def bds_302 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_302 : KnownBin bds_302 := by intro b hb; simp [bds_302] at hb
theorem sub_302 : ∀ b ∈ bds_302, m_302 &&& b.1 = b.1 := by intro b hb; simp [bds_302] at hb
theorem gl_302 : ∀ b ∈ bds_302, canon b.1 g_302 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_302] at hb
set_option maxRecDepth 10000 in
def f_302 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_302 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_302 : dagCheckRootsF m_302 g_302 bds_302 (dagRefF 1 (dagTraceF m_302 s_302 3 f_302) l_302 0) s_302 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_302_0 : treeBlockF 0 1 (dagCheckNodeF m_302 g_302 bds_302 1 (dagTraceF m_302 s_302 3 f_302) l_302) = true := by decide +kernel
theorem nc_302 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_302 g_302 bds_302 1 (dagTraceF m_302 s_302 3 f_302) l_302) k = true := (fun _ h1 h2 => treeBlockF_at nb_302_0 h1 h2)
theorem lb_302 : LowerBin m_302 s_302 g_302 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_302 sub_302 gl_302 rc_302 nc_302
def m_280 : Nat := packedNum_25
def s_280 : List Nat := [packedNum_26, packedNum_27, packedNum_28]
def g_280 : Nat := packedNum_29
def bds_280 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_280 : KnownBin bds_280 := by intro b hb; simp [bds_280] at hb
theorem sub_280 : ∀ b ∈ bds_280, m_280 &&& b.1 = b.1 := by intro b hb; simp [bds_280] at hb
theorem gl_280 : ∀ b ∈ bds_280, canon b.1 g_280 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_280] at hb
set_option maxRecDepth 10000 in
def f_280 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_280 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_280 : dagCheckRootsF m_280 g_280 bds_280 (dagRefF 1 (dagTraceF m_280 s_280 3 f_280) l_280 0) s_280 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_280_0 : treeBlockF 0 1 (dagCheckNodeF m_280 g_280 bds_280 1 (dagTraceF m_280 s_280 3 f_280) l_280) = true := by decide +kernel
theorem nc_280 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_280 g_280 bds_280 1 (dagTraceF m_280 s_280 3 f_280) l_280) k = true := (fun _ h1 h2 => treeBlockF_at nb_280_0 h1 h2)
theorem lb_280 : LowerBin m_280 s_280 g_280 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_280 sub_280 gl_280 rc_280 nc_280
def m_273 : Nat := packedNum_30
def s_273 : List Nat := [packedNum_31, packedNum_32, packedNum_33]
def g_273 : Nat := packedNum_34
def bds_273 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_273 : KnownBin bds_273 := by intro b hb; simp [bds_273] at hb
theorem sub_273 : ∀ b ∈ bds_273, m_273 &&& b.1 = b.1 := by intro b hb; simp [bds_273] at hb
theorem gl_273 : ∀ b ∈ bds_273, canon b.1 g_273 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_273] at hb
set_option maxRecDepth 10000 in
def f_273 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_273 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_273 : dagCheckRootsF m_273 g_273 bds_273 (dagRefF 1 (dagTraceF m_273 s_273 3 f_273) l_273 0) s_273 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_273_0 : treeBlockF 0 1 (dagCheckNodeF m_273 g_273 bds_273 1 (dagTraceF m_273 s_273 3 f_273) l_273) = true := by decide +kernel
theorem nc_273 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_273 g_273 bds_273 1 (dagTraceF m_273 s_273 3 f_273) l_273) k = true := (fun _ h1 h2 => treeBlockF_at nb_273_0 h1 h2)
theorem lb_273 : LowerBin m_273 s_273 g_273 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_273 sub_273 gl_273 rc_273 nc_273
def m_387 : Nat := packedNum_35
def s_387 : List Nat := [packedNum_36, packedNum_37, packedNum_38, packedNum_39]
def g_387 : Nat := packedNum_40
def bds_387 : List (Nat × List Nat × Nat × Nat) := [(m_325, s_325, 4, g_325), (m_302, s_302, 4, g_302), (m_280, s_280, 4, g_280), (m_273, s_273, 4, g_273)]
theorem kn_387 : KnownBin bds_387 := by
  intro b hb; simp only [bds_387, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_325
  · exact lb_302
  · exact lb_280
  · exact lb_273
theorem sub_387 : ∀ b ∈ bds_387, m_387 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_387, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_387 : ∀ b ∈ bds_387, canon b.1 g_387 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_387, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_387 : Nat → Nat × Nat := unpackForestF packedNum_12 5 10
set_option maxRecDepth 10000 in
def l_387 : Nat → Nat → Option Nat := unpackLinksF packedNum_13 packedNum_14 11 4 10 6 5
set_option maxHeartbeats 0 in
theorem rc_387 : dagCheckRootsF m_387 g_387 bds_387 (dagRefF 43 (dagTraceF m_387 s_387 6 f_387) l_387 0) s_387 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_387_0 : treeBlockF 0 32 (dagCheckNodeF m_387 g_387 bds_387 43 (dagTraceF m_387 s_387 6 f_387) l_387) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_387_1 : treeBlockF 32 43 (dagCheckNodeF m_387 g_387 bds_387 43 (dagTraceF m_387 s_387 6 f_387) l_387) = true := by decide +kernel
theorem nj_387_1 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_387 g_387 bds_387 43 (dagTraceF m_387 s_387 6 f_387) l_387) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_387_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_387_1 h1 h2)
theorem nc_387 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_387 g_387 bds_387 43 (dagTraceF m_387 s_387 6 f_387) l_387) k = true := nj_387_1
theorem lb_387 : LowerBin m_387 s_387 g_387 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_387 sub_387 gl_387 rc_387 nc_387
def m_408 : Nat := packedNum_5
def s_408 : List Nat := [packedNum_41, packedNum_42, packedNum_35, packedNum_43, packedNum_44]
def g_408 : Nat := packedNum_45
def bds_408 : List (Nat × List Nat × Nat × Nat) := [(m_387, s_387, 7, g_387)]
theorem kn_408 : KnownBin bds_408 := by
  intro b hb; simp only [bds_408, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_387
theorem sub_408 : ∀ b ∈ bds_408, m_408 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_408, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_408 : ∀ b ∈ bds_408, canon b.1 g_408 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_408, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_408 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_408 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_408 : dagCheckRootsF m_408 g_408 bds_408 (dagRefF 0 (dagTraceF m_408 s_408 7 f_408) l_408 0) s_408 7 = true := by decide +kernel
theorem nc_408 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_408 g_408 bds_408 0 (dagTraceF m_408 s_408 7 f_408) l_408) k = true := by omega
theorem lb_408 : LowerBin m_408 s_408 g_408 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_408 sub_408 gl_408 rc_408 nc_408
def m_403 : Nat := packedNum_8
def s_403 : List Nat := [packedNum_46, packedNum_47, packedNum_48, packedNum_49, 0xf0f0f0f]
def g_403 : Nat := packedNum_50
def bds_403 : List (Nat × List Nat × Nat × Nat) := [(m_389, s_389, 7, g_389)]
theorem kn_403 : KnownBin bds_403 := by
  intro b hb; simp only [bds_403, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_389
theorem sub_403 : ∀ b ∈ bds_403, m_403 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_403, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_403 : ∀ b ∈ bds_403, canon b.1 g_403 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_403, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_403 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_403 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_403 : dagCheckRootsF m_403 g_403 bds_403 (dagRefF 0 (dagTraceF m_403 s_403 6 f_403) l_403 0) s_403 6 = true := by decide +kernel
theorem nc_403 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_403 g_403 bds_403 0 (dagTraceF m_403 s_403 6 f_403) l_403) k = true := by omega
theorem lb_403 : LowerBin m_403 s_403 g_403 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_403 sub_403 gl_403 rc_403 nc_403
def m_380 : Nat := 0xaaaaaaaa
def s_380 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_380 : Nat := 0x222aa
def bds_380 : List (Nat × List Nat × Nat × Nat) := [(m_277, s_277, 4, g_277)]
theorem kn_380 : KnownBin bds_380 := by
  intro b hb; simp only [bds_380, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_277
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
def m_378 : Nat := packedNum_51
def s_378 : List Nat := [packedNum_52, packedNum_30, packedNum_53, packedNum_54]
def g_378 : Nat := packedNum_34
def bds_378 : List (Nat × List Nat × Nat × Nat) := [(m_273, s_273, 4, g_273)]
theorem kn_378 : KnownBin bds_378 := by
  intro b hb; simp only [bds_378, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_273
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
def m_344 : Nat := packedNum_55
def s_344 : List Nat := [packedNum_56, packedNum_57, packedNum_58, 0xa0a0a0a]
def g_344 : Nat := packedNum_59
def bds_344 : List (Nat × List Nat × Nat × Nat) := [(m_277, s_277, 4, g_277)]
theorem kn_344 : KnownBin bds_344 := by
  intro b hb; simp only [bds_344, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_277
theorem sub_344 : ∀ b ∈ bds_344, m_344 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_344, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_344 : ∀ b ∈ bds_344, canon b.1 g_344 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_344, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_344 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_344 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_344 : dagCheckRootsF m_344 g_344 bds_344 (dagRefF 0 (dagTraceF m_344 s_344 3 f_344) l_344 0) s_344 3 = true := by decide +kernel
theorem nc_344 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_344 g_344 bds_344 0 (dagTraceF m_344 s_344 3 f_344) l_344) k = true := by omega
theorem lb_344 : LowerBin m_344 s_344 g_344 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_344 sub_344 gl_344 rc_344 nc_344
def m_352 : Nat := packedNum_60
def s_352 : List Nat := [packedNum_61, packedNum_57, packedNum_62, 0xaa00aa]
def g_352 : Nat := packedNum_63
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
def m_341 : Nat := packedNum_64
def s_341 : List Nat := [packedNum_56, packedNum_61, packedNum_65, 0x22222222]
def g_341 : Nat := packedNum_66
def bds_341 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_341 : KnownBin bds_341 := by intro b hb; simp [bds_341] at hb
theorem sub_341 : ∀ b ∈ bds_341, m_341 &&& b.1 = b.1 := by intro b hb; simp [bds_341] at hb
theorem gl_341 : ∀ b ∈ bds_341, canon b.1 g_341 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_341] at hb
set_option maxRecDepth 10000 in
def f_341 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_341 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_341 : dagCheckRootsF m_341 g_341 bds_341 (dagRefF 1 (dagTraceF m_341 s_341 3 f_341) l_341 0) s_341 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_341_0 : treeBlockF 0 1 (dagCheckNodeF m_341 g_341 bds_341 1 (dagTraceF m_341 s_341 3 f_341) l_341) = true := by decide +kernel
theorem nc_341 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_341 g_341 bds_341 1 (dagTraceF m_341 s_341 3 f_341) l_341) k = true := (fun _ h1 h2 => treeBlockF_at nb_341_0 h1 h2)
theorem lb_341 : LowerBin m_341 s_341 g_341 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_341 sub_341 gl_341 rc_341 nc_341
def m_398 : Nat := packedNum_0
def s_398 : List Nat := [packedNum_64, packedNum_55, packedNum_60, packedNum_67, 0xaaaaaaaa]
def g_398 : Nat := packedNum_68
def bds_398 : List (Nat × List Nat × Nat × Nat) := [(m_380, s_380, 5, g_380), (m_378, s_378, 5, g_378), (m_344, s_344, 4, g_344), (m_352, s_352, 4, g_352), (m_341, s_341, 4, g_341), (m_273, s_273, 4, g_273)]
theorem kn_398 : KnownBin bds_398 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_380
  · exact lb_378
  · exact lb_344
  · exact lb_352
  · exact lb_341
  · exact lb_273
theorem sub_398 : ∀ b ∈ bds_398, m_398 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_398 : ∀ b ∈ bds_398, canon b.1 g_398 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_398 : Nat → Nat × Nat := unpackForestF packedNum_69 3 10
set_option maxRecDepth 10000 in
def l_398 : Nat → Nat → Option Nat := unpackLinksF packedNum_70 packedNum_71 7 3 10 3 4
set_option maxHeartbeats 0 in
theorem rc_398 : dagCheckRootsF m_398 g_398 bds_398 (dagRefF 8 (dagTraceF m_398 s_398 6 f_398) l_398 0) s_398 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_0 : treeBlockF 0 8 (dagCheckNodeF m_398 g_398 bds_398 8 (dagTraceF m_398 s_398 6 f_398) l_398) = true := by decide +kernel
theorem nc_398 : ∀ k, 0 ≤ k → k < 8 → (dagCheckNodeF m_398 g_398 bds_398 8 (dagTraceF m_398 s_398 6 f_398) l_398) k = true := (fun _ h1 h2 => treeBlockF_at nb_398_0 h1 h2)
theorem lb_398 : LowerBin m_398 s_398 g_398 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_398 sub_398 gl_398 rc_398 nc_398
def m_384 : Nat := 0xcccccccc
def s_384 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_384 : Nat := 0x4404cc
def bds_384 : List (Nat × List Nat × Nat × Nat) := [(m_284, s_284, 4, g_284)]
theorem kn_384 : KnownBin bds_384 := by
  intro b hb; simp only [bds_384, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_284
theorem sub_384 : ∀ b ∈ bds_384, m_384 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_384, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_384 : ∀ b ∈ bds_384, canon b.1 g_384 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_384, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_384 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_384 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_384 : dagCheckRootsF m_384 g_384 bds_384 (dagRefF 0 (dagTraceF m_384 s_384 4 f_384) l_384 0) s_384 4 = true := by decide +kernel
theorem nc_384 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_384 g_384 bds_384 0 (dagTraceF m_384 s_384 4 f_384) l_384) k = true := by omega
theorem lb_384 : LowerBin m_384 s_384 g_384 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_384 sub_384 gl_384 rc_384 nc_384
def m_382 : Nat := packedNum_72
def s_382 : List Nat := [packedNum_73, packedNum_25, packedNum_74, packedNum_75]
def g_382 : Nat := packedNum_29
def bds_382 : List (Nat × List Nat × Nat × Nat) := [(m_280, s_280, 4, g_280)]
theorem kn_382 : KnownBin bds_382 := by
  intro b hb; simp only [bds_382, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_280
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
def m_348 : Nat := packedNum_76
def s_348 : List Nat := [packedNum_77, packedNum_78, packedNum_79, 0xc0c0c0c]
def g_348 : Nat := packedNum_80
def bds_348 : List (Nat × List Nat × Nat × Nat) := [(m_284, s_284, 4, g_284)]
theorem kn_348 : KnownBin bds_348 := by
  intro b hb; simp only [bds_348, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_284
theorem sub_348 : ∀ b ∈ bds_348, m_348 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_348, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_348 : ∀ b ∈ bds_348, canon b.1 g_348 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_348, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_348 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_348 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_348 : dagCheckRootsF m_348 g_348 bds_348 (dagRefF 0 (dagTraceF m_348 s_348 3 f_348) l_348 0) s_348 3 = true := by decide +kernel
theorem nc_348 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_348 g_348 bds_348 0 (dagTraceF m_348 s_348 3 f_348) l_348) k = true := by omega
theorem lb_348 : LowerBin m_348 s_348 g_348 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_348 sub_348 gl_348 rc_348 nc_348
def m_368 : Nat := packedNum_81
def s_368 : List Nat := [packedNum_82, packedNum_79, packedNum_83, 0xcccc]
def g_368 : Nat := packedNum_84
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
def m_340 : Nat := packedNum_85
def s_340 : List Nat := [packedNum_77, packedNum_86, packedNum_82, 0x44444444]
def g_340 : Nat := packedNum_87
def bds_340 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_340 : KnownBin bds_340 := by intro b hb; simp [bds_340] at hb
theorem sub_340 : ∀ b ∈ bds_340, m_340 &&& b.1 = b.1 := by intro b hb; simp [bds_340] at hb
theorem gl_340 : ∀ b ∈ bds_340, canon b.1 g_340 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_340] at hb
set_option maxRecDepth 10000 in
def f_340 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_340 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_340 : dagCheckRootsF m_340 g_340 bds_340 (dagRefF 1 (dagTraceF m_340 s_340 3 f_340) l_340 0) s_340 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_340_0 : treeBlockF 0 1 (dagCheckNodeF m_340 g_340 bds_340 1 (dagTraceF m_340 s_340 3 f_340) l_340) = true := by decide +kernel
theorem nc_340 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_340 g_340 bds_340 1 (dagTraceF m_340 s_340 3 f_340) l_340) k = true := (fun _ h1 h2 => treeBlockF_at nb_340_0 h1 h2)
theorem lb_340 : LowerBin m_340 s_340 g_340 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_340 sub_340 gl_340 rc_340 nc_340
def m_400 : Nat := packedNum_1
def s_400 : List Nat := [packedNum_85, packedNum_76, packedNum_88, packedNum_81, 0xcccccccc]
def g_400 : Nat := packedNum_89
def bds_400 : List (Nat × List Nat × Nat × Nat) := [(m_384, s_384, 5, g_384), (m_382, s_382, 5, g_382), (m_348, s_348, 4, g_348), (m_368, s_368, 4, g_368), (m_340, s_340, 4, g_340), (m_280, s_280, 4, g_280)]
theorem kn_400 : KnownBin bds_400 := by
  intro b hb; simp only [bds_400, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_384
  · exact lb_382
  · exact lb_348
  · exact lb_368
  · exact lb_340
  · exact lb_280
theorem sub_400 : ∀ b ∈ bds_400, m_400 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_400, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_400 : ∀ b ∈ bds_400, canon b.1 g_400 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_400, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_400 : Nat → Nat × Nat := unpackForestF packedNum_90 3 10
set_option maxRecDepth 10000 in
def l_400 : Nat → Nat → Option Nat := unpackLinksF packedNum_91 packedNum_92 7 3 10 3 4
set_option maxHeartbeats 0 in
theorem rc_400 : dagCheckRootsF m_400 g_400 bds_400 (dagRefF 8 (dagTraceF m_400 s_400 6 f_400) l_400 0) s_400 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_400_0 : treeBlockF 0 8 (dagCheckNodeF m_400 g_400 bds_400 8 (dagTraceF m_400 s_400 6 f_400) l_400) = true := by decide +kernel
theorem nc_400 : ∀ k, 0 ≤ k → k < 8 → (dagCheckNodeF m_400 g_400 bds_400 8 (dagTraceF m_400 s_400 6 f_400) l_400) k = true := (fun _ h1 h2 => treeBlockF_at nb_400_0 h1 h2)
theorem lb_400 : LowerBin m_400 s_400 g_400 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_400 sub_400 gl_400 rc_400 nc_400
def m_396 : Nat := 0xffff0000
def s_396 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_396 : Nat := 0x11570000
def bds_396 : List (Nat × List Nat × Nat × Nat) := [(m_329, s_329, 4, g_329)]
theorem kn_396 : KnownBin bds_396 := by
  intro b hb; simp only [bds_396, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_329
theorem sub_396 : ∀ b ∈ bds_396, m_396 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_396, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_396 : ∀ b ∈ bds_396, canon b.1 g_396 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_396, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_396 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_396 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_396 : dagCheckRootsF m_396 g_396 bds_396 (dagRefF 0 (dagTraceF m_396 s_396 4 f_396) l_396 0) s_396 4 = true := by decide +kernel
theorem nc_396 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_396 g_396 bds_396 0 (dagTraceF m_396 s_396 4 f_396) l_396) k = true := by omega
theorem lb_396 : LowerBin m_396 s_396 g_396 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_396 sub_396 gl_396 rc_396 nc_396
def m_333 : Nat := packedNum_93
def s_333 : List Nat := [packedNum_94, packedNum_95, packedNum_18]
def g_333 : Nat := packedNum_96
def bds_333 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_333 : KnownBin bds_333 := by intro b hb; simp [bds_333] at hb
theorem sub_333 : ∀ b ∈ bds_333, m_333 &&& b.1 = b.1 := by intro b hb; simp [bds_333] at hb
theorem gl_333 : ∀ b ∈ bds_333, canon b.1 g_333 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_333] at hb
set_option maxRecDepth 10000 in
def f_333 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_333 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_333 : dagCheckRootsF m_333 g_333 bds_333 (dagRefF 1 (dagTraceF m_333 s_333 3 f_333) l_333 0) s_333 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_333_0 : treeBlockF 0 1 (dagCheckNodeF m_333 g_333 bds_333 1 (dagTraceF m_333 s_333 3 f_333) l_333) = true := by decide +kernel
theorem nc_333 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_333 g_333 bds_333 1 (dagTraceF m_333 s_333 3 f_333) l_333) k = true := (fun _ h1 h2 => treeBlockF_at nb_333_0 h1 h2)
theorem lb_333 : LowerBin m_333 s_333 g_333 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_333 sub_333 gl_333 rc_333 nc_333
def m_394 : Nat := packedNum_97
def s_394 : List Nat := [packedNum_98, packedNum_99, packedNum_15, packedNum_93]
def g_394 : Nat := packedNum_100
def bds_394 : List (Nat × List Nat × Nat × Nat) := [(m_333, s_333, 4, g_333)]
theorem kn_394 : KnownBin bds_394 := by
  intro b hb; simp only [bds_394, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_333
theorem sub_394 : ∀ b ∈ bds_394, m_394 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_394, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_394 : ∀ b ∈ bds_394, canon b.1 g_394 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_394, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_394 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_394 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_394 : dagCheckRootsF m_394 g_394 bds_394 (dagRefF 0 (dagTraceF m_394 s_394 4 f_394) l_394 0) s_394 4 = true := by decide +kernel
theorem nc_394 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_394 g_394 bds_394 0 (dagTraceF m_394 s_394 4 f_394) l_394) k = true := by omega
theorem lb_394 : LowerBin m_394 s_394 g_394 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_394 sub_394 gl_394 rc_394 nc_394
def m_375 : Nat := packedNum_101
def s_375 : List Nat := [packedNum_102, packedNum_103, packedNum_104, 0xff0000]
def g_375 : Nat := packedNum_105
def bds_375 : List (Nat × List Nat × Nat × Nat) := [(m_333, s_333, 4, g_333)]
theorem kn_375 : KnownBin bds_375 := by
  intro b hb; simp only [bds_375, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_333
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
def m_371 : Nat := packedNum_106
def s_371 : List Nat := [packedNum_107, packedNum_108, packedNum_104, 0xf0f0000]
def g_371 : Nat := packedNum_109
def bds_371 : List (Nat × List Nat × Nat × Nat) := [(m_329, s_329, 4, g_329)]
theorem kn_371 : KnownBin bds_371 := by
  intro b hb; simp only [bds_371, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_329
theorem sub_371 : ∀ b ∈ bds_371, m_371 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_371, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_371 : ∀ b ∈ bds_371, canon b.1 g_371 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_371, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_371 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_371 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_371 : dagCheckRootsF m_371 g_371 bds_371 (dagRefF 0 (dagTraceF m_371 s_371 3 f_371) l_371 0) s_371 3 = true := by decide +kernel
theorem nc_371 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_371 g_371 bds_371 0 (dagTraceF m_371 s_371 3 f_371) l_371) k = true := by omega
theorem lb_371 : LowerBin m_371 s_371 g_371 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_371 sub_371 gl_371 rc_371 nc_371
def m_406 : Nat := packedNum_4
def s_406 : List Nat := [packedNum_110, packedNum_111, packedNum_106, packedNum_101, 0xffff0000]
def g_406 : Nat := packedNum_112
def bds_406 : List (Nat × List Nat × Nat × Nat) := [(m_396, s_396, 5, g_396), (m_394, s_394, 5, g_394), (m_375, s_375, 5, g_375), (m_371, s_371, 4, g_371), (m_325, s_325, 4, g_325)]
theorem kn_406 : KnownBin bds_406 := by
  intro b hb; simp only [bds_406, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_396
  · exact lb_394
  · exact lb_375
  · exact lb_371
  · exact lb_325
theorem sub_406 : ∀ b ∈ bds_406, m_406 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_406, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_406 : ∀ b ∈ bds_406, canon b.1 g_406 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_406, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_406 : Nat → Nat × Nat := unpackForestF packedNum_113 2 10
set_option maxRecDepth 10000 in
def l_406 : Nat → Nat → Option Nat := unpackLinksF packedNum_114 packedNum_115 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_406 : dagCheckRootsF m_406 g_406 bds_406 (dagRefF 9 (dagTraceF m_406 s_406 6 f_406) l_406 0) s_406 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_406_0 : treeBlockF 0 9 (dagCheckNodeF m_406 g_406 bds_406 9 (dagTraceF m_406 s_406 6 f_406) l_406) = true := by decide +kernel
theorem nc_406 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_406 g_406 bds_406 9 (dagTraceF m_406 s_406 6 f_406) l_406) k = true := (fun _ h1 h2 => treeBlockF_at nb_406_0 h1 h2)
theorem lb_406 : LowerBin m_406 s_406 g_406 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_406 sub_406 gl_406 rc_406 nc_406
def m_392 : Nat := 0xff00ff00
def s_392 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_392 : Nat := 0x11003700
def bds_392 : List (Nat × List Nat × Nat × Nat) := [(m_306, s_306, 4, g_306)]
theorem kn_392 : KnownBin bds_392 := by
  intro b hb; simp only [bds_392, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_306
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
def m_334 : Nat := packedNum_116
def s_334 : List Nat := [packedNum_117, packedNum_118, packedNum_23]
def g_334 : Nat := packedNum_119
def bds_334 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_334 : KnownBin bds_334 := by intro b hb; simp [bds_334] at hb
theorem sub_334 : ∀ b ∈ bds_334, m_334 &&& b.1 = b.1 := by intro b hb; simp [bds_334] at hb
theorem gl_334 : ∀ b ∈ bds_334, canon b.1 g_334 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_334] at hb
set_option maxRecDepth 10000 in
def f_334 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_334 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_334 : dagCheckRootsF m_334 g_334 bds_334 (dagRefF 1 (dagTraceF m_334 s_334 3 f_334) l_334 0) s_334 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_334_0 : treeBlockF 0 1 (dagCheckNodeF m_334 g_334 bds_334 1 (dagTraceF m_334 s_334 3 f_334) l_334) = true := by decide +kernel
theorem nc_334 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_334 g_334 bds_334 1 (dagTraceF m_334 s_334 3 f_334) l_334) k = true := (fun _ h1 h2 => treeBlockF_at nb_334_0 h1 h2)
theorem lb_334 : LowerBin m_334 s_334 g_334 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_334 sub_334 gl_334 rc_334 nc_334
def m_390 : Nat := packedNum_120
def s_390 : List Nat := [packedNum_121, packedNum_122, packedNum_20, packedNum_116]
def g_390 : Nat := packedNum_123
def bds_390 : List (Nat × List Nat × Nat × Nat) := [(m_334, s_334, 4, g_334)]
theorem kn_390 : KnownBin bds_390 := by
  intro b hb; simp only [bds_390, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_334
theorem sub_390 : ∀ b ∈ bds_390, m_390 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_390, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_390 : ∀ b ∈ bds_390, canon b.1 g_390 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_390, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_390 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_390 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_390 : dagCheckRootsF m_390 g_390 bds_390 (dagRefF 0 (dagTraceF m_390 s_390 4 f_390) l_390 0) s_390 4 = true := by decide +kernel
theorem nc_390 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_390 g_390 bds_390 0 (dagTraceF m_390 s_390 4 f_390) l_390) k = true := by omega
theorem lb_390 : LowerBin m_390 s_390 g_390 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_390 sub_390 gl_390 rc_390 nc_390
def m_376 : Nat := packedNum_124
def s_376 : List Nat := [packedNum_125, packedNum_126, packedNum_127, 0xff00]
def g_376 : Nat := packedNum_128
def bds_376 : List (Nat × List Nat × Nat × Nat) := [(m_334, s_334, 4, g_334)]
theorem kn_376 : KnownBin bds_376 := by
  intro b hb; simp only [bds_376, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_334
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
def m_359 : Nat := packedNum_129
def s_359 : List Nat := [packedNum_130, packedNum_131, packedNum_127, 0xf000f00]
def g_359 : Nat := packedNum_132
def bds_359 : List (Nat × List Nat × Nat × Nat) := [(m_306, s_306, 4, g_306)]
theorem kn_359 : KnownBin bds_359 := by
  intro b hb; simp only [bds_359, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_306
theorem sub_359 : ∀ b ∈ bds_359, m_359 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_359, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_359 : ∀ b ∈ bds_359, canon b.1 g_359 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_359, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_359 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_359 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_359 : dagCheckRootsF m_359 g_359 bds_359 (dagRefF 0 (dagTraceF m_359 s_359 3 f_359) l_359 0) s_359 3 = true := by decide +kernel
theorem nc_359 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_359 g_359 bds_359 0 (dagTraceF m_359 s_359 3 f_359) l_359) k = true := by omega
theorem lb_359 : LowerBin m_359 s_359 g_359 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_359 sub_359 gl_359 rc_359 nc_359
def m_404 : Nat := packedNum_3
def s_404 : List Nat := [packedNum_133, packedNum_134, packedNum_129, packedNum_124, 0xff00ff00]
def g_404 : Nat := packedNum_135
def bds_404 : List (Nat × List Nat × Nat × Nat) := [(m_392, s_392, 5, g_392), (m_390, s_390, 5, g_390), (m_376, s_376, 5, g_376), (m_359, s_359, 4, g_359), (m_302, s_302, 4, g_302)]
theorem kn_404 : KnownBin bds_404 := by
  intro b hb; simp only [bds_404, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_392
  · exact lb_390
  · exact lb_376
  · exact lb_359
  · exact lb_302
theorem sub_404 : ∀ b ∈ bds_404, m_404 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_404, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_404 : ∀ b ∈ bds_404, canon b.1 g_404 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_404, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_404 : Nat → Nat × Nat := unpackForestF packedNum_113 2 10
set_option maxRecDepth 10000 in
def l_404 : Nat → Nat → Option Nat := unpackLinksF packedNum_114 packedNum_115 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_404 : dagCheckRootsF m_404 g_404 bds_404 (dagRefF 9 (dagTraceF m_404 s_404 6 f_404) l_404 0) s_404 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_404_0 : treeBlockF 0 9 (dagCheckNodeF m_404 g_404 bds_404 9 (dagTraceF m_404 s_404 6 f_404) l_404) = true := by decide +kernel
theorem nc_404 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_404 g_404 bds_404 9 (dagTraceF m_404 s_404 6 f_404) l_404) k = true := (fun _ h1 h2 => treeBlockF_at nb_404_0 h1 h2)
theorem lb_404 : LowerBin m_404 s_404 g_404 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_404 sub_404 gl_404 rc_404 nc_404
def m_391 : Nat := packedNum_43
def s_391 : List Nat := [packedNum_136, packedNum_137, packedNum_38, packedNum_138]
def g_391 : Nat := packedNum_139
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
def m_405 : Nat := packedNum_9
def s_405 : List Nat := [packedNum_140, packedNum_141, packedNum_48, packedNum_142, 0xff00ff]
def g_405 : Nat := packedNum_143
def bds_405 : List (Nat × List Nat × Nat × Nat) := [(m_391, s_391, 5, g_391)]
theorem kn_405 : KnownBin bds_405 := by
  intro b hb; simp only [bds_405, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_391
theorem sub_405 : ∀ b ∈ bds_405, m_405 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_405, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_405 : ∀ b ∈ bds_405, canon b.1 g_405 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_405, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_405 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_405 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_405 : dagCheckRootsF m_405 g_405 bds_405 (dagRefF 0 (dagTraceF m_405 s_405 5 f_405) l_405 0) s_405 5 = true := by decide +kernel
theorem nc_405 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_405 g_405 bds_405 0 (dagTraceF m_405 s_405 5 f_405) l_405) k = true := by omega
theorem lb_405 : LowerBin m_405 s_405 g_405 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_405 sub_405 gl_405 rc_405 nc_405
def m_395 : Nat := packedNum_44
def s_395 : List Nat := [packedNum_144, packedNum_145, packedNum_39, packedNum_138]
def g_395 : Nat := packedNum_146
def bds_395 : List (Nat × List Nat × Nat × Nat) := [(m_334, s_334, 4, g_334)]
theorem kn_395 : KnownBin bds_395 := by
  intro b hb; simp only [bds_395, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_334
theorem sub_395 : ∀ b ∈ bds_395, m_395 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_395, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_395 : ∀ b ∈ bds_395, canon b.1 g_395 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_395, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_395 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_395 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_395 : dagCheckRootsF m_395 g_395 bds_395 (dagRefF 0 (dagTraceF m_395 s_395 4 f_395) l_395 0) s_395 4 = true := by decide +kernel
theorem nc_395 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_395 g_395 bds_395 0 (dagTraceF m_395 s_395 4 f_395) l_395) k = true := by omega
theorem lb_395 : LowerBin m_395 s_395 g_395 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_395 sub_395 gl_395 rc_395 nc_395
def m_407 : Nat := packedNum_10
def s_407 : List Nat := [packedNum_147, packedNum_148, packedNum_49, packedNum_142, 0xffff]
def g_407 : Nat := packedNum_149
def bds_407 : List (Nat × List Nat × Nat × Nat) := [(m_395, s_395, 5, g_395)]
theorem kn_407 : KnownBin bds_407 := by
  intro b hb; simp only [bds_407, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_395
theorem sub_407 : ∀ b ∈ bds_407, m_407 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_407, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_407 : ∀ b ∈ bds_407, canon b.1 g_407 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_407, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_407 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_407 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_407 : dagCheckRootsF m_407 g_407 bds_407 (dagRefF 0 (dagTraceF m_407 s_407 5 f_407) l_407 0) s_407 5 = true := by decide +kernel
theorem nc_407 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_407 g_407 bds_407 0 (dagTraceF m_407 s_407 5 f_407) l_407) k = true := by omega
theorem lb_407 : LowerBin m_407 s_407 g_407 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_407 sub_407 gl_407 rc_407 nc_407
def m_372 : Nat := packedNum_150
def s_372 : List Nat := [packedNum_151, packedNum_152, packedNum_153, 0xf0f0]
def g_372 : Nat := packedNum_154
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
def m_402 : Nat := packedNum_2
def s_402 : List Nat := [packedNum_155, packedNum_156, packedNum_157, packedNum_150, 0xf0f0f0f0]
def g_402 : Nat := packedNum_158
def bds_402 : List (Nat × List Nat × Nat × Nat) := [(m_372, s_372, 4, g_372)]
theorem kn_402 : KnownBin bds_402 := by
  intro b hb; simp only [bds_402, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_372
theorem sub_402 : ∀ b ∈ bds_402, m_402 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_402, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_402 : ∀ b ∈ bds_402, canon b.1 g_402 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_402, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_402 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_402 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_402 : dagCheckRootsF m_402 g_402 bds_402 (dagRefF 0 (dagTraceF m_402 s_402 4 f_402) l_402 0) s_402 4 = true := by decide +kernel
theorem nc_402 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_402 g_402 bds_402 0 (dagTraceF m_402 s_402 4 f_402) l_402) k = true := by omega
theorem lb_402 : LowerBin m_402 s_402 g_402 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_402 sub_402 gl_402 rc_402 nc_402
def m_401 : Nat := packedNum_7
def s_401 : List Nat := [packedNum_159, packedNum_47, packedNum_141, packedNum_148, 0x33333333]
def g_401 : Nat := packedNum_160
def bds_401 : List (Nat × List Nat × Nat × Nat) := [(m_341, s_341, 4, g_341)]
theorem kn_401 : KnownBin bds_401 := by
  intro b hb; simp only [bds_401, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_341
theorem sub_401 : ∀ b ∈ bds_401, m_401 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_401, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_401 : ∀ b ∈ bds_401, canon b.1 g_401 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_401, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_401 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_401 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_401 : dagCheckRootsF m_401 g_401 bds_401 (dagRefF 0 (dagTraceF m_401 s_401 4 f_401) l_401 0) s_401 4 = true := by decide +kernel
theorem nc_401 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_401 g_401 bds_401 0 (dagTraceF m_401 s_401 4 f_401) l_401) k = true := by omega
theorem lb_401 : LowerBin m_401 s_401 g_401 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_401 sub_401 gl_401 rc_401 nc_401
def m_399 : Nat := packedNum_6
def s_399 : List Nat := [packedNum_159, packedNum_46, packedNum_140, packedNum_147, 0x55555555]
def g_399 : Nat := packedNum_161
def bds_399 : List (Nat × List Nat × Nat × Nat) := [(m_340, s_340, 4, g_340)]
theorem kn_399 : KnownBin bds_399 := by
  intro b hb; simp only [bds_399, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_340
theorem sub_399 : ∀ b ∈ bds_399, m_399 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_399, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_399 : ∀ b ∈ bds_399, canon b.1 g_399 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_399, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_399 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_399 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_399 : dagCheckRootsF m_399 g_399 bds_399 (dagRefF 0 (dagTraceF m_399 s_399 4 f_399) l_399 0) s_399 4 = true := by decide +kernel
theorem nc_399 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_399 g_399 bds_399 0 (dagTraceF m_399 s_399 4 f_399) l_399) k = true := by omega
theorem lb_399 : LowerBin m_399 s_399 g_399 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_399 sub_399 gl_399 rc_399 nc_399
def m_360 : Nat := packedNum_157
def s_360 : List Nat := [packedNum_162, packedNum_163, packedNum_153, 0xf000f0]
def g_360 : Nat := packedNum_164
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
def m_410 : Nat := packedNum_165
def s_410 : List Nat := [packedNum_6, packedNum_7, packedNum_8, packedNum_9, packedNum_10, 0xffffffff]
def g_410 : Nat := packedNum_166
def bds_410 : List (Nat × List Nat × Nat × Nat) := [(m_409, s_409, 8, g_409), (m_408, s_408, 8, g_408), (m_403, s_403, 7, g_403), (m_398, s_398, 7, g_398), (m_400, s_400, 7, g_400), (m_406, s_406, 7, g_406), (m_404, s_404, 7, g_404), (m_389, s_389, 7, g_389), (m_387, s_387, 7, g_387), (m_405, s_405, 6, g_405), (m_407, s_407, 6, g_407), (m_402, s_402, 5, g_402), (m_401, s_401, 5, g_401), (m_399, s_399, 5, g_399), (m_376, s_376, 5, g_376), (m_375, s_375, 5, g_375), (m_378, s_378, 5, g_378), (m_380, s_380, 5, g_380), (m_382, s_382, 5, g_382), (m_384, s_384, 5, g_384), (m_395, s_395, 5, g_395), (m_390, s_390, 5, g_390), (m_391, s_391, 5, g_391), (m_392, s_392, 5, g_392), (m_394, s_394, 5, g_394), (m_396, s_396, 5, g_396), (m_359, s_359, 4, g_359), (m_348, s_348, 4, g_348), (m_344, s_344, 4, g_344), (m_371, s_371, 4, g_371), (m_340, s_340, 4, g_340), (m_372, s_372, 4, g_372), (m_341, s_341, 4, g_341), (m_368, s_368, 4, g_368), (m_352, s_352, 4, g_352), (m_360, s_360, 4, g_360)]
theorem kn_410 : KnownBin bds_410 := by
  intro b hb; simp only [bds_410, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_409
  · exact lb_408
  · exact lb_403
  · exact lb_398
  · exact lb_400
  · exact lb_406
  · exact lb_404
  · exact lb_389
  · exact lb_387
  · exact lb_405
  · exact lb_407
  · exact lb_402
  · exact lb_401
  · exact lb_399
  · exact lb_376
  · exact lb_375
  · exact lb_378
  · exact lb_380
  · exact lb_382
  · exact lb_384
  · exact lb_395
  · exact lb_390
  · exact lb_391
  · exact lb_392
  · exact lb_394
  · exact lb_396
  · exact lb_359
  · exact lb_348
  · exact lb_344
  · exact lb_371
  · exact lb_340
  · exact lb_372
  · exact lb_341
  · exact lb_368
  · exact lb_352
  · exact lb_360
theorem sub_410 : ∀ b ∈ bds_410, m_410 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_410, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_410 : ∀ b ∈ bds_410, canon b.1 g_410 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_410, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_410 : Nat → Nat × Nat := unpackForestF packedNum_195 12 11
set_option maxRecDepth 10000 in
def l_410 : Nat → Nat → Option Nat := unpackLinksF packedNum_219 packedNum_273 19 6 11 12 7
set_option maxHeartbeats 0 in
theorem rc_410 : dagCheckRootsF m_410 g_410 bds_410 (dagRefF 2427 (dagTraceF m_410 s_410 10 f_410) l_410 0) s_410 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_0 : treeBlockF 0 32 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_1 : treeBlockF 32 64 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_2 : treeBlockF 64 96 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_3 : treeBlockF 96 128 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_4 : treeBlockF 128 160 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_5 : treeBlockF 160 192 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_6 : treeBlockF 192 224 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_7 : treeBlockF 224 256 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_8 : treeBlockF 256 288 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_9 : treeBlockF 288 320 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_10 : treeBlockF 320 352 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_11 : treeBlockF 352 384 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_12 : treeBlockF 384 416 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_13 : treeBlockF 416 448 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_14 : treeBlockF 448 480 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_15 : treeBlockF 480 512 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_16 : treeBlockF 512 544 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_17 : treeBlockF 544 576 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_18 : treeBlockF 576 608 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_19 : treeBlockF 608 640 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_20 : treeBlockF 640 672 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_21 : treeBlockF 672 704 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_22 : treeBlockF 704 736 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_23 : treeBlockF 736 768 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_24 : treeBlockF 768 800 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_25 : treeBlockF 800 832 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_26 : treeBlockF 832 864 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_27 : treeBlockF 864 896 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_28 : treeBlockF 896 928 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_29 : treeBlockF 928 960 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_30 : treeBlockF 960 992 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_31 : treeBlockF 992 1024 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_32 : treeBlockF 1024 1056 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_33 : treeBlockF 1056 1088 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_34 : treeBlockF 1088 1120 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_35 : treeBlockF 1120 1152 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_36 : treeBlockF 1152 1184 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_37 : treeBlockF 1184 1216 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_38 : treeBlockF 1216 1248 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_39 : treeBlockF 1248 1280 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_40 : treeBlockF 1280 1312 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_41 : treeBlockF 1312 1344 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_42 : treeBlockF 1344 1376 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_43 : treeBlockF 1376 1408 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_44 : treeBlockF 1408 1440 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_45 : treeBlockF 1440 1472 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_46 : treeBlockF 1472 1504 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_47 : treeBlockF 1504 1536 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_48 : treeBlockF 1536 1568 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_49 : treeBlockF 1568 1600 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_50 : treeBlockF 1600 1632 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_51 : treeBlockF 1632 1664 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_52 : treeBlockF 1664 1696 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_53 : treeBlockF 1696 1728 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_54 : treeBlockF 1728 1760 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_55 : treeBlockF 1760 1792 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_56 : treeBlockF 1792 1824 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_57 : treeBlockF 1824 1856 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_58 : treeBlockF 1856 1888 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_59 : treeBlockF 1888 1920 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_60 : treeBlockF 1920 1952 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_61 : treeBlockF 1952 1984 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_62 : treeBlockF 1984 2016 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_63 : treeBlockF 2016 2048 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_64 : treeBlockF 2048 2080 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_65 : treeBlockF 2080 2112 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_66 : treeBlockF 2112 2144 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_67 : treeBlockF 2144 2176 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_68 : treeBlockF 2176 2208 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_69 : treeBlockF 2208 2240 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_70 : treeBlockF 2240 2272 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_71 : treeBlockF 2272 2304 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_72 : treeBlockF 2304 2336 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_73 : treeBlockF 2336 2368 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_74 : treeBlockF 2368 2400 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_75 : treeBlockF 2400 2427 (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
theorem nj_410_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_410_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_410_1 h1 h2)
theorem nj_410_2 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_1 (fun _ h1 h2 => treeBlockF_at nb_410_2 h1 h2)
theorem nj_410_3 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_2 (fun _ h1 h2 => treeBlockF_at nb_410_3 h1 h2)
theorem nj_410_4 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_3 (fun _ h1 h2 => treeBlockF_at nb_410_4 h1 h2)
theorem nj_410_5 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_4 (fun _ h1 h2 => treeBlockF_at nb_410_5 h1 h2)
theorem nj_410_6 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_5 (fun _ h1 h2 => treeBlockF_at nb_410_6 h1 h2)
theorem nj_410_7 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_6 (fun _ h1 h2 => treeBlockF_at nb_410_7 h1 h2)
theorem nj_410_8 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_7 (fun _ h1 h2 => treeBlockF_at nb_410_8 h1 h2)
theorem nj_410_9 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_8 (fun _ h1 h2 => treeBlockF_at nb_410_9 h1 h2)
theorem nj_410_10 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_9 (fun _ h1 h2 => treeBlockF_at nb_410_10 h1 h2)
theorem nj_410_11 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_10 (fun _ h1 h2 => treeBlockF_at nb_410_11 h1 h2)
theorem nj_410_12 : ∀ k, 0 ≤ k → k < 416 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_11 (fun _ h1 h2 => treeBlockF_at nb_410_12 h1 h2)
theorem nj_410_13 : ∀ k, 0 ≤ k → k < 448 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_12 (fun _ h1 h2 => treeBlockF_at nb_410_13 h1 h2)
theorem nj_410_14 : ∀ k, 0 ≤ k → k < 480 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_13 (fun _ h1 h2 => treeBlockF_at nb_410_14 h1 h2)
theorem nj_410_15 : ∀ k, 0 ≤ k → k < 512 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_14 (fun _ h1 h2 => treeBlockF_at nb_410_15 h1 h2)
theorem nj_410_16 : ∀ k, 0 ≤ k → k < 544 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_15 (fun _ h1 h2 => treeBlockF_at nb_410_16 h1 h2)
theorem nj_410_17 : ∀ k, 0 ≤ k → k < 576 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_16 (fun _ h1 h2 => treeBlockF_at nb_410_17 h1 h2)
theorem nj_410_18 : ∀ k, 0 ≤ k → k < 608 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_17 (fun _ h1 h2 => treeBlockF_at nb_410_18 h1 h2)
theorem nj_410_19 : ∀ k, 0 ≤ k → k < 640 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_18 (fun _ h1 h2 => treeBlockF_at nb_410_19 h1 h2)
theorem nj_410_20 : ∀ k, 0 ≤ k → k < 672 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_19 (fun _ h1 h2 => treeBlockF_at nb_410_20 h1 h2)
theorem nj_410_21 : ∀ k, 0 ≤ k → k < 704 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_20 (fun _ h1 h2 => treeBlockF_at nb_410_21 h1 h2)
theorem nj_410_22 : ∀ k, 0 ≤ k → k < 736 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_21 (fun _ h1 h2 => treeBlockF_at nb_410_22 h1 h2)
theorem nj_410_23 : ∀ k, 0 ≤ k → k < 768 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_22 (fun _ h1 h2 => treeBlockF_at nb_410_23 h1 h2)
theorem nj_410_24 : ∀ k, 0 ≤ k → k < 800 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_23 (fun _ h1 h2 => treeBlockF_at nb_410_24 h1 h2)
theorem nj_410_25 : ∀ k, 0 ≤ k → k < 832 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_24 (fun _ h1 h2 => treeBlockF_at nb_410_25 h1 h2)
theorem nj_410_26 : ∀ k, 0 ≤ k → k < 864 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_25 (fun _ h1 h2 => treeBlockF_at nb_410_26 h1 h2)
theorem nj_410_27 : ∀ k, 0 ≤ k → k < 896 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_26 (fun _ h1 h2 => treeBlockF_at nb_410_27 h1 h2)
theorem nj_410_28 : ∀ k, 0 ≤ k → k < 928 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_27 (fun _ h1 h2 => treeBlockF_at nb_410_28 h1 h2)
theorem nj_410_29 : ∀ k, 0 ≤ k → k < 960 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_28 (fun _ h1 h2 => treeBlockF_at nb_410_29 h1 h2)
theorem nj_410_30 : ∀ k, 0 ≤ k → k < 992 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_29 (fun _ h1 h2 => treeBlockF_at nb_410_30 h1 h2)
theorem nj_410_31 : ∀ k, 0 ≤ k → k < 1024 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_30 (fun _ h1 h2 => treeBlockF_at nb_410_31 h1 h2)
theorem nj_410_32 : ∀ k, 0 ≤ k → k < 1056 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_31 (fun _ h1 h2 => treeBlockF_at nb_410_32 h1 h2)
theorem nj_410_33 : ∀ k, 0 ≤ k → k < 1088 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_32 (fun _ h1 h2 => treeBlockF_at nb_410_33 h1 h2)
theorem nj_410_34 : ∀ k, 0 ≤ k → k < 1120 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_33 (fun _ h1 h2 => treeBlockF_at nb_410_34 h1 h2)
theorem nj_410_35 : ∀ k, 0 ≤ k → k < 1152 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_34 (fun _ h1 h2 => treeBlockF_at nb_410_35 h1 h2)
theorem nj_410_36 : ∀ k, 0 ≤ k → k < 1184 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_35 (fun _ h1 h2 => treeBlockF_at nb_410_36 h1 h2)
theorem nj_410_37 : ∀ k, 0 ≤ k → k < 1216 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_36 (fun _ h1 h2 => treeBlockF_at nb_410_37 h1 h2)
theorem nj_410_38 : ∀ k, 0 ≤ k → k < 1248 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_37 (fun _ h1 h2 => treeBlockF_at nb_410_38 h1 h2)
theorem nj_410_39 : ∀ k, 0 ≤ k → k < 1280 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_38 (fun _ h1 h2 => treeBlockF_at nb_410_39 h1 h2)
theorem nj_410_40 : ∀ k, 0 ≤ k → k < 1312 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_39 (fun _ h1 h2 => treeBlockF_at nb_410_40 h1 h2)
theorem nj_410_41 : ∀ k, 0 ≤ k → k < 1344 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_40 (fun _ h1 h2 => treeBlockF_at nb_410_41 h1 h2)
theorem nj_410_42 : ∀ k, 0 ≤ k → k < 1376 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_41 (fun _ h1 h2 => treeBlockF_at nb_410_42 h1 h2)
theorem nj_410_43 : ∀ k, 0 ≤ k → k < 1408 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_42 (fun _ h1 h2 => treeBlockF_at nb_410_43 h1 h2)
theorem nj_410_44 : ∀ k, 0 ≤ k → k < 1440 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_43 (fun _ h1 h2 => treeBlockF_at nb_410_44 h1 h2)
theorem nj_410_45 : ∀ k, 0 ≤ k → k < 1472 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_44 (fun _ h1 h2 => treeBlockF_at nb_410_45 h1 h2)
theorem nj_410_46 : ∀ k, 0 ≤ k → k < 1504 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_45 (fun _ h1 h2 => treeBlockF_at nb_410_46 h1 h2)
theorem nj_410_47 : ∀ k, 0 ≤ k → k < 1536 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_46 (fun _ h1 h2 => treeBlockF_at nb_410_47 h1 h2)
theorem nj_410_48 : ∀ k, 0 ≤ k → k < 1568 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_47 (fun _ h1 h2 => treeBlockF_at nb_410_48 h1 h2)
theorem nj_410_49 : ∀ k, 0 ≤ k → k < 1600 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_48 (fun _ h1 h2 => treeBlockF_at nb_410_49 h1 h2)
theorem nj_410_50 : ∀ k, 0 ≤ k → k < 1632 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_49 (fun _ h1 h2 => treeBlockF_at nb_410_50 h1 h2)
theorem nj_410_51 : ∀ k, 0 ≤ k → k < 1664 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_50 (fun _ h1 h2 => treeBlockF_at nb_410_51 h1 h2)
theorem nj_410_52 : ∀ k, 0 ≤ k → k < 1696 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_51 (fun _ h1 h2 => treeBlockF_at nb_410_52 h1 h2)
theorem nj_410_53 : ∀ k, 0 ≤ k → k < 1728 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_52 (fun _ h1 h2 => treeBlockF_at nb_410_53 h1 h2)
theorem nj_410_54 : ∀ k, 0 ≤ k → k < 1760 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_53 (fun _ h1 h2 => treeBlockF_at nb_410_54 h1 h2)
theorem nj_410_55 : ∀ k, 0 ≤ k → k < 1792 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_54 (fun _ h1 h2 => treeBlockF_at nb_410_55 h1 h2)
theorem nj_410_56 : ∀ k, 0 ≤ k → k < 1824 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_55 (fun _ h1 h2 => treeBlockF_at nb_410_56 h1 h2)
theorem nj_410_57 : ∀ k, 0 ≤ k → k < 1856 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_56 (fun _ h1 h2 => treeBlockF_at nb_410_57 h1 h2)
theorem nj_410_58 : ∀ k, 0 ≤ k → k < 1888 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_57 (fun _ h1 h2 => treeBlockF_at nb_410_58 h1 h2)
theorem nj_410_59 : ∀ k, 0 ≤ k → k < 1920 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_58 (fun _ h1 h2 => treeBlockF_at nb_410_59 h1 h2)
theorem nj_410_60 : ∀ k, 0 ≤ k → k < 1952 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_59 (fun _ h1 h2 => treeBlockF_at nb_410_60 h1 h2)
theorem nj_410_61 : ∀ k, 0 ≤ k → k < 1984 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_60 (fun _ h1 h2 => treeBlockF_at nb_410_61 h1 h2)
theorem nj_410_62 : ∀ k, 0 ≤ k → k < 2016 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_61 (fun _ h1 h2 => treeBlockF_at nb_410_62 h1 h2)
theorem nj_410_63 : ∀ k, 0 ≤ k → k < 2048 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_62 (fun _ h1 h2 => treeBlockF_at nb_410_63 h1 h2)
theorem nj_410_64 : ∀ k, 0 ≤ k → k < 2080 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_63 (fun _ h1 h2 => treeBlockF_at nb_410_64 h1 h2)
theorem nj_410_65 : ∀ k, 0 ≤ k → k < 2112 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_64 (fun _ h1 h2 => treeBlockF_at nb_410_65 h1 h2)
theorem nj_410_66 : ∀ k, 0 ≤ k → k < 2144 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_65 (fun _ h1 h2 => treeBlockF_at nb_410_66 h1 h2)
theorem nj_410_67 : ∀ k, 0 ≤ k → k < 2176 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_66 (fun _ h1 h2 => treeBlockF_at nb_410_67 h1 h2)
theorem nj_410_68 : ∀ k, 0 ≤ k → k < 2208 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_67 (fun _ h1 h2 => treeBlockF_at nb_410_68 h1 h2)
theorem nj_410_69 : ∀ k, 0 ≤ k → k < 2240 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_68 (fun _ h1 h2 => treeBlockF_at nb_410_69 h1 h2)
theorem nj_410_70 : ∀ k, 0 ≤ k → k < 2272 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_69 (fun _ h1 h2 => treeBlockF_at nb_410_70 h1 h2)
theorem nj_410_71 : ∀ k, 0 ≤ k → k < 2304 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_70 (fun _ h1 h2 => treeBlockF_at nb_410_71 h1 h2)
theorem nj_410_72 : ∀ k, 0 ≤ k → k < 2336 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_71 (fun _ h1 h2 => treeBlockF_at nb_410_72 h1 h2)
theorem nj_410_73 : ∀ k, 0 ≤ k → k < 2368 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_72 (fun _ h1 h2 => treeBlockF_at nb_410_73 h1 h2)
theorem nj_410_74 : ∀ k, 0 ≤ k → k < 2400 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_73 (fun _ h1 h2 => treeBlockF_at nb_410_74 h1 h2)
theorem nj_410_75 : ∀ k, 0 ≤ k → k < 2427 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_74 (fun _ h1 h2 => treeBlockF_at nb_410_75 h1 h2)
theorem nc_410 : ∀ k, 0 ≤ k → k < 2427 → (dagCheckNodeF m_410 g_410 bds_410 2427 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := nj_410_75
theorem lb_410 : LowerBin m_410 s_410 g_410 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_410 sub_410 gl_410 rc_410 nc_410

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_410

def wg : List Gate := [⟨.or, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [11, 15]⟩, ⟨.or, [14, 16]⟩]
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

end PEqualNP.Outside.L_meta_92010

theorem PEqualNP.Outside.L_meta_92010 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241376 * 2 ^ 32 + 4004038656) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241376 * 2 ^ 32 + 4004038656) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_92010.solve _ (by decide +kernel)
