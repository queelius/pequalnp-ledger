import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88073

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
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xeac0a080, 0xeee0e8e0])
set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00, 0xcc00])
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4400, 0x4400])
set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc00, 0xc00])
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4c00, 0x400])
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c00, 0xc000c00])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4000400, 0x4000400])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4000c00, 0x400])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44004400, 0x44004400])
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4004400, 0x400])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc00, 0xcc00cc00])
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4004c00, 0x400])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc209800f, 0x30866108, 0xcc299852, 0x3e106418, 0x13842108, 0x94212642, 0x29085190, 0xc42185c, 0x23508627, 0x70f421c6, 0x8240f881, 0xc934124, 0xa9c5508a, 0xba116422, 0x327c6064, 0x4e149b41, 0xc409874a, 0x1918283, 0x408858d9, 0xd0360c4f, 0x1d])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1e00b001, 0xfc1781f0, 0x715f09e0, 0x20e05c03, 0xc5d0b917, 0x8bd0782e, 0x17c2f81e, 0x104200bf, 0x210c1182, 0xc408630c, 0x8c114620, 0x1c230c60, 0x384708e1, 0x708e11c2, 0xe11c2384, 0x8])
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0xc330823, 0x15331123, 0x1c321a33, 0x2442203e, 0x2d32284e, 0x36323142, 0x1c223a42, 0x40423c2e, 0x2d22444e, 0x4e314942, 0x24225342, 0x4032542e, 0x3122583e, 0x5e414932, 0x1c116341, 0x34216419, 0x69424c31, 0x72426d4e, 0x24117742, 0x38217819, 0x69325c41, 0x72327d3e, 0x40218341, 0x50318429, 0x69216041, 0x75318929, 0x8c4c8141, 0x9630903c, 0x95309a40, 0x9c2c9940, 0x9530a340, 0x9930a140, 0xa418a140, 0xaa40ab40, 0xaa40])
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15005f00, 0x11001700])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40c4c4c, 0xc040c])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2222, 0x2222])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa2a, 0x20a])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc209800f, 0xf0836105, 0x9c211841, 0x2f085610, 0xdc21984, 0x43f08761, 0x149c2918, 0x852f0a56, 0x614dc299, 0x9853f0a7, 0x7618dc31, 0x92063f0c, 0x9841104, 0xaa615442, 0x30586090, 0xc261844, 0x3a7874c, 0x10fa41f4, 0x2c6048a5, 0x4e1a9a30, 0x8187028d, 0xe531ca23, 0x3c3c7860, 0x8fd21fa0, 0xc5014948, 0x7150d280, 0x145824a8, 0x2516492c, 0xe265c40b, 0xba997502])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21038001, 0x23623413, 0x4643e43a, 0xe14e04e0, 0x25225014, 0x6245a456, 0xa16a06a0, 0x26e26c16, 0x7e476472, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x860])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0xc1b0817, 0x1423101f, 0x1c2b1827, 0x2433202f, 0x2c3b2837, 0x3523303f, 0x3d2b3927, 0x4533412f, 0x4d3b4937, 0x5633513f, 0x5e3b5a37, 0x6524623f, 0x68446410, 0x71446c4c, 0x7824754c, 0x80447c2c, 0x8930844c, 0x93408d3c, 0x99449748, 0x9c249830, 0xa534a02c, 0xac14a938, 0xb544b018, 0xbc30b94c, 0xc740c03c, 0xce44cb48, 0xd014cd30, 0xd834d418, 0xe024dc38, 0xe924e428, 0xf040ed28, 0xf940f44c, 0xfd4c])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1700])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x171f])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50, 0x50])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30, 0x30])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x70, 0x10])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55, 0x55])
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33, 0x33])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf, 0xf])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7f, 0x1f])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3300, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5f00, 0x1700])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5070, 0x1010])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4444, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c, 0xc0c])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc, 0xcc])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4c4c, 0x40c])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5f7f, 0x171f])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7209c01f, 0x4628dc83, 0x34a4d190, 0x5a4d68d5, 0x3458813])
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb788c581, 0x78f1c785, 0xf1e3c])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc413801f, 0x6346e40d, 0x295a3204, 0x35404ccd, 0x935522ba, 0x845706b0, 0x5162426a, 0x1])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2a0a2a, 0xa020a])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x153f0000, 0x111f0000])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1026001f, 0x40d8205c, 0x46081f0, 0x158209c1, 0x66082f04, 0xd820dc10, 0x6083f041, 0x8211c108, 0x84f0425, 0x249c1246, 0x92f04958, 0x4dc12660, 0x3f049d82, 0x1c128609, 0xf04a5825, 0xc1466094, 0x51d828d, 0x14860a3f, 0x5258291c, 0x6860a4f0, 0xa582d1c1, 0xa80b4f05, 0x80417020, 0x81a380d1, 0xc130608, 0x393c1c98, 0x40f0a068, 0xc582e281, 0xb0e0485, 0x5c3da81c, 0x6120287b, 0xc48a2240, 0x122a8914, 0x4c182457, 0x8028983c, 0xaa30061, 0x68c15c6, 0x1a320e19, 0x28ca3865, 0x834061a0, 0xd85c6c2, 0x36971b4a, 0xdb5c6da8, 0xc0a1e048, 0x84c7c203, 0x531f280f, 0x587e283e, 0xa24048fc, 0xc9122480, 0x25089224, 0x94a24a12, 0x60692948, 0x89a4c0e2, 0x46931389, 0x284c8e26, 0x1385c9c])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80d0001, 0xb4056129, 0x12d09680, 0x880c405e, 0x6613109, 0x509a80d4, 0xe406e13, 0xe13919c8, 0x20810407, 0x44820410, 0x490a2890, 0x81440963, 0xa63510a8, 0x2c81640, 0x644b2059, 0x1611ae89, 0x481a40ce, 0xd206903, 0x903481a4, 0x1a40d206, 0x20690348, 0x3481a40d, 0x40d20690, 0x6903481a, 0x81a40d20, 0xd2069034, 0x3481a40, 0xa40d2069, 0x6903481, 0x481a40d2, 0xd206903, 0x903481a4, 0x1a40d206, 0x20690348, 0x3481a40d, 0x40d20690, 0x6903481a, 0x81a40d20, 0xd2069034, 0x3481a40, 0xa40d2069, 0x6903481, 0x481a40d2, 0x3])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x204c001f, 0x6c10170, 0x8c201f06, 0xc30270a0, 0x402f0e0a, 0x37120cc, 0x3f160ec5, 0x71a10c60, 0x1e12c704, 0x248c804f, 0x4ac91272, 0xcca12f26, 0xcb1372a4, 0xc13f2e4e, 0x1473250c, 0x4f3652cd, 0x73a8cce1, 0x3e8ecf23, 0x290d023f, 0x92d12474, 0xd224f46, 0xd33474ad, 0x434f4ed2, 0x5c52151, 0x38568c15, 0xc5a11162, 0x5e4c1704, 0x20d1813c, 0x141903c6, 0x91a45867, 0x1b02c6a0, 0xc35c6ed4, 0x1872051, 0x4c76511d, 0xc7a551e1, 0x7e0c1f15, 0x2052003c, 0x55210188, 0xd2215c86, 0x230388a0, 0x42388e8d, 0x1892052, 0x5c961425, 0xc9a94260, 0x9ed42725, 0x2092835c, 0x1029028a, 0x2a04ca6, 0x2b14caa5, 0xc458af14, 0x28b2092, 0x4cb6912d, 0x8ba112e2, 0xbe512f04, 0x20d30148, 0x4d31038c, 0xd32138c6, 0x33238ca8, 0x405cce14, 0x3])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040404, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440044, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4044444, 0x40404])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15155555, 0x11151515])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500050, 0x500050])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300030, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300070, 0x100010])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10305070, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5000500])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3000300])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1000700])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10f070f])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50f0f0f, 0x10f070f])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3f007f, 0x1f001f])
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x111f171f])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020202, 0x2020202])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220022, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220222, 0x20202])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11331333, 0x11131313])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11001700])
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c, 0xc000c])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40c0c0c, 0xc040c])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11001100, 0x11001100])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000500, 0x5000500])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15005500, 0x11001500])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000300, 0x3000300])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000f00, 0x1000700])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x153f5f7f, 0x111f171f])
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x260003f, 0x80207c01, 0x82b00413, 0xc0106600, 0x41d8020d, 0xe0083f00, 0x212c0108, 0x70042980, 0x10b60085, 0x580217c0, 0x9330049, 0x2c012760, 0x4a98025, 0x6e0095b0, 0x28fc014, 0x5f0052b8, 0x168e00a, 0xa9802d2c, 0xb57005, 0xd7c016b6, 0x62b802, 0x6c00c5f, 0x411802, 0x5600827, 0xc020cc01, 0x8b380455, 0xe0134f00, 0x516c026c, 0x700a3580, 0x326c0156, 0x70065180, 0x195600ca, 0x1c032cc0, 0xda7806d, 0xae01b670, 0x716c038, 0x6b00e338, 0x3ace01c, 0x230080a4, 0x204a010, 0x58c04296, 0x10b5808, 0x68402266, 0x8d1804, 0x34e011a5, 0x8046cc02, 0x233808da, 0x40246f01, 0xa1180508, 0xe0142500, 0x50cc0284, 0x300a1a80, 0x294a014a, 0xac054c60, 0x15a700a9, 0x3c0301d0, 0xc0d8060, 0x4e018268, 0x60a8030, 0x2b00c154, 0x3057018, 0x174060b4, 0x183300c, 0xd403067])
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80c1bc06, 0x146018a2, 0xc062ae03, 0x8b780c59, 0x60325b01, 0xc9ac064c, 0xf01ab380, 0x70720356, 0xb00e0f80, 0x385a01c2, 0xcc072560, 0x1ca000e4, 0x86039420, 0xe538072, 0x6301cad8, 0x72d6039, 0x2600e908, 0x3a4d01d, 0x99c0749c, 0x1d3780e, 0x6d603b63, 0xf15807, 0xc6301e2d, 0x8078cc03, 0xe3580f1a, 0xe03d6701, 0x7807ad, 0x60201b01, 0x80ac0404, 0x30101680, 0x40670203, 0xbc080d40, 0x20a68101, 0xac0414e0, 0x1055c082, 0x67020ad0, 0x82de041, 0x218108ec, 0x425b021, 0x9ac084c6, 0x21b3810, 0x8c60436f, 0x8111ac08, 0x56f022b3, 0xc092b604, 0x4b581258, 0xc04a3502, 0x2d68096a, 0xa025b301, 0x9ace04b6, 0x48135bc0, 0x50630282, 0xa80a0cc0, 0x28358141, 0x76051330, 0x1454c0a2, 0x6b028b18, 0xa68a051, 0xa9814d44, 0x535d029, 0xd8c0a6be, 0x29b3814, 0x6de0536b, 0x1558c0a])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x56a02ab3, 0x80aad605, 0xc2701611, 0x40586602, 0x65980b0d, 0x302cb501, 0xb4c605a4, 0x18169ac0, 0x5c6b02e3, 0xd00c03c0, 0x301b0180, 0x9c060460, 0x181580c0, 0x4f030b28, 0xc8b6063, 0x9581a164, 0x6933034, 0x52c0d276, 0x34b181a, 0x47e06a37, 0x81a9b40d, 0xb4b035a3, 0xc0d6c206, 0x5b681ad8, 0xa06b6f03, 0xc0d80d8d, 0xe0382301, 0xe0ac0704, 0x681c1980, 0x723b038b, 0x6c0e4860, 0x39a781c9, 0x6e0745b0, 0x1e8fc0f4, 0x4703d2a8, 0xf69607b, 0xac81ed54, 0x7c5503d, 0x641002a, 0x40a3020, 0x2cc0814e, 0x82119c10, 0x8190440a, 0x81126c08, 0x4b302255, 0xe08c5704, 0x359c118c, 0x90480a82, 0x226c0901, 0x30245581, 0x9367048b, 0x5412ace0, 0x4c0c8260, 0x9c099460, 0x26598132, 0x6b04e338, 0x1402a09c, 0x9a028064, 0xa136050, 0x5381428c, 0x50ab028, 0x69e0a347, 0x82915c14, 0xb470522d])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc1569e0a, 0x62d82b15, 0xa0b04105, 0xc8f81609, 0x605a3182, 0x68d40b46, 0xa82d1ac1, 0xb83905c1, 0x98174cc0, 0x5db502ed, 0xc60c0610, 0x301b4180, 0x55060378, 0x186ba0c3, 0xb6830d84, 0xc855061, 0xd54190b2, 0x65ac832, 0xa20cb65, 0x8341741a, 0x25c068a9, 0x41a4bc0d, 0x9b1834d2, 0x40d36606, 0x4dac1a6d, 0x606ab183, 0xaad40d56, 0xa8355ac1, 0xd83906c1, 0xa81b6cc0, 0x6e33036d, 0x6a0dc6a0, 0x380e41c0, 0x4e0711a8, 0x1c6ac0e3, 0x30839194, 0xe86d074, 0x5881d2c0, 0x74b183a, 0x4da0e96e, 0x83ad641d, 0x3507636, 0x41e06e0f, 0x81d83c0e, 0xc0f23507, 0xcd981e6a, 0x507a3683, 0xf0b20f85, 0xa83e9501, 0xfc5507d2, 0x8c200c20, 0x80368401, 0xc61006f0, 0x40d84202, 0x6d081b18, 0x206de103, 0x2c842154, 0x10b55084, 0xda8216b2, 0x92b3846, 0x6d612b53, 0x4b19825, 0xc7609f3d, 0x2a0f814])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe3b0545f, 0x8160440a, 0x91982c28, 0xe0b43e05, 0xd2e41687, 0xf05a5f02, 0x83560b4b, 0x9c30ace1, 0xc5b5862d, 0xec19d7a0, 0x6b194348, 0x7a0d9b60, 0x36cf41b4, 0xbb06f1d8, 0x1c57d0de, 0x1c8398cc, 0xe8bf074, 0x2c61e06b, 0x7a5ac3d, 0xc5a0fa3d, 0x408b41f, 0xd2608495, 0x82417010, 0x658c4a0a, 0xe12cb589, 0xf0a82723, 0x58a058c4, 0xa854140b, 0x1c5a06c2, 0x682b8b41, 0x862d05f1, 0xb452c5a2, 0x5b168a98, 0x5a8a62d1, 0x2d8b515c, 0x2d45f16a, 0x1b85b0cc, 0x16eb18b6, 0xad62dd67, 0x8b75bc5b, 0x153170a4, 0x85c2d62e, 0x2370b919, 0xc2e87617, 0xb5f85dae, 0xa1773b0b, 0xe0a82ee7, 0xe8be1b85, 0x1054186b, 0x3063aca3, 0x94260c81, 0xf83367a1, 0xd0190670, 0x241a53b0, 0x6a4cc350, 0x3e0d81c8, 0x3607d1b0, 0x5c86c0fc, 0x1b0be0d8, 0xca3617e, 0x8e01ac6d, 0x96b1c4b1, 0x8722ec38, 0xebd0e65d])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe3a2571c, 0x8d4c744b, 0x71d1ad8e, 0x48be3a45, 0xea59c7, 0xaa4c1d52, 0xa8758c43, 0xd8bb0eb1, 0xb83b3501, 0xed5e8766, 0x4c1dca00, 0x778d43b9, 0xae0f05d8, 0x3c9341e1, 0x57079298, 0x1e4b30f2, 0x6a43cb5c, 0xf4d707a, 0x5661e9af, 0x87aad43d, 0x22b8f718, 0x43e45f1f, 0xd1a87e8c, 0xc1fe380f, 0x26b840b5, 0x41069708, 0x256e20eb, 0xb0864d84, 0x263810d1, 0xac44c722, 0x1759c8b0, 0x6b22eb79, 0x8e2d6469, 0x2f11e0d0, 0x4b153258, 0x5ac962c6, 0x25ab192c, 0xd84b56b, 0x12f9e897, 0x2426d3b, 0x89c4ec4e, 0x81213a9d, 0x84f12427, 0xc9989e48, 0xc2803e13, 0x40fc5207, 0x314c5d8a, 0x446629cb, 0xf8ae0e45, 0xc41a15cd, 0x6a5902b2, 0x66178b24, 0x532cc999, 0xb36a6599, 0xc1681b0, 0x5a9542d4, 0x9e8b52d8, 0x2d8b716b, 0xcf45b676, 0x96f154b6, 0xc6d2de30, 0xb7cf45b, 0x9a17006, 0x85c1542e])
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11b4b82d, 0x52e33c17, 0x98da5cc5, 0x5174d08b, 0xe6722e9b, 0xc8bccf45, 0xfb3d17d9, 0xa85f8382, 0x7edb0bf6, 0x702ff3c1, 0xc0ae0601, 0x1c1815c4, 0x60b54304, 0x1a0c16d8, 0x30932184, 0x48861568, 0x98e58cc3, 0x93331cb5, 0xcb26664, 0x92f19c91, 0x86bb5333, 0xa060d80d, 0x63749b1b, 0xd2f86e95, 0xb1bb5f4d, 0xf1563789, 0xf4de2fc6, 0x7ebe1bd5, 0xfa704713, 0xc31c0e08, 0x703912e1, 0xe5af8725, 0x261ccd58, 0x771333b1, 0x90f14bc, 0x3c8921e4, 0x4cc79246, 0x1e6978f2, 0x4683d820, 0xf90a07b, 0x5b41f297, 0xc7cd683e, 0xd19cfc6a, 0x74142b1f, 0x70a682d6, 0x320e17d0, 0x4e7a41e3, 0xf90b2f88, 0x342b2165, 0xfa86d674, 0x241f5110, 0x67448bf2, 0x198c889c, 0x11a36159, 0x8e02f470, 0xd1d1c496, 0x47dab238, 0xa68fc56, 0xa4017d20, 0x353481a2, 0x1206be90, 0xcb624257, 0x91b6c48, 0xa17523cf])
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd49822a4, 0x76d89386, 0x2a4edb92, 0x5c6a4a02, 0xb12d0c09, 0xb63625a1, 0xd8982664, 0x891e9446, 0x6a5133d2, 0x46ac4a32, 0xaf28d5a9, 0xa5b6c529, 0x1b14d0c0, 0x5353629a, 0xa6ab856, 0x2b417d5a, 0x5656db6, 0x9670acae, 0xc272dc15, 0x2b9a715c, 0xa5c5738e, 0xd5d5b4ae, 0x6032bab7, 0x8aec5397, 0xb47d5da3, 0xa578072b, 0x9b62f41, 0xf8c287c6, 0x6314d926, 0x5b6c62bb, 0xb18bed8c, 0x2bb6514d, 0xd945b6ca, 0x185b28be, 0x6d8b3369, 0x290dcd69, 0x3761b1ba, 0x4516ecb0, 0x5be8b2df, 0x12c37d18, 0xe087c70, 0x6191c14e, 0xc7303e38, 0x4268ed06, 0xe3c8531e, 0x3470790a, 0x31ef480f, 0xbe303de9, 0xe0f7c687, 0xe8931ef8, 0x407ed263, 0x498fea, 0x28c01182, 0xe562870, 0x5521e269, 0x878b643c, 0x8c110244, 0xc6e14636, 0x16c8dd28, 0xa3cad51c, 0x128c9008, 0x12435d92, 0x2d3648ad, 0x494d2249])
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x32993193, 0xe4c65726, 0x383e998b, 0xb66727d3, 0xb1b84d71, 0xe136d709, 0x2a1f28b2, 0x70a54be5, 0x9f4a14c9, 0x1c54a0d2, 0x65818a94, 0x1a2cc8f9, 0xb3e3e59a, 0x2c16b948, 0x5b6122d8, 0x60b6da4, 0x2dc6c16e, 0x5dc90])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_144, packedNum_145, packedNum_146, packedNum_147, packedNum_148, packedNum_149, packedNum_150, packedNum_151, packedNum_152])
set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc00001, 0x5a682130, 0x51a0e900, 0x73057702, 0xa626620e, 0x88ce7c5d, 0x83f8a1da, 0x12450843, 0x510a2706, 0x5c28a71c, 0xcd32cc69, 0x23cc3185, 0xd3342919, 0x60e30e6c, 0xb3ca91cd, 0x101347dc, 0x468521c6, 0x29908f95, 0xb60a5b01, 0xe8697014, 0xa60012, 0x8298404c, 0xa620930, 0xe99454c8, 0x27101350, 0x9c424e20, 0x75013984, 0xd814ea0a, 0x80d3b829, 0x444f6127, 0xd40869f, 0x150e0284, 0x54404a1c, 0x516128a0, 0x4800a343, 0x220a9005, 0xa00a4825, 0x80a94014, 0xa54152, 0x1a96054b, 0xa68052e, 0xa9a054d0, 0xa7025360, 0x9e094f00, 0x88254012, 0x5015202a, 0x4054a02a, 0x355280a9, 0x65643aa5, 0x55f8aae4, 0x58a12c40, 0x6388b1c0, 0x981acb05, 0x804b3c15, 0x812d2096, 0x4b5825a, 0x12da0d6c, 0x6b7ca5ba, 0x2ec01748, 0xbb015d80, 0xef057684, 0xc865e012, 0xd117c0ab, 0x26021af])
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x25830ec1, 0x562c330d, 0x99080c70, 0x64e13211, 0x9504ca41, 0x5c1b2c09, 0x986cc426, 0xb36099, 0x88ce4467, 0x23410d9e, 0x4d200688, 0xb4a05a40, 0xd3006960, 0x4c01a600, 0x30169803, 0xe19a682d, 0x806a8134, 0x5ab02d5, 0x26b00b57, 0x9ad82d64, 0x6c4235c1, 0xb380d981, 0xd00b6705, 0x602da436, 0xc0b6d05b, 0x80dbc26d, 0x37105b8, 0xdc806e4, 0xb720db90, 0xdd806ea0, 0x7709bb02, 0xf416f223, 0x311bf0ad, 0x4770e338, 0x1dca0ae3, 0x67400b99, 0xdd384e84, 0x75823a90, 0xd988ec03, 0x7423b70d, 0xf8eef817, 0x413c611d, 0x2f30079, 0xbcd01e6, 0x4f38079a, 0x3d011e70, 0xf5807a81, 0xd601eb00, 0x5c07ac0b, 0x701eb80f, 0x17ae0bd, 0x1ec80f6, 0x7b203d9, 0x9ec8cf64, 0x7ca0bdf1, 0xf402f982, 0xd203e901, 0x602fa437, 0xc0bed05f, 0x82fbc07d, 0x3f011f7, 0xfd017e8, 0x3f505fa8, 0xfd817ec0])
set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf819fb82, 0xfc07fc0b, 0xf09ff80f, 0x4080203f, 0x2008900, 0x280a0405, 0x60381014, 0x81004070, 0x4030200, 0x160c090a, 0x68903018, 0x634110a0, 0x83064282, 0x241c020d, 0x50800838, 0xc2206100, 0x9008460, 0x25121203, 0xa808520c, 0xa0615010, 0xc1856242, 0x618030b, 0x88641431, 0x21e010d0, 0x878243c0, 0x2503100a, 0x96344b02, 0x88314408, 0x62c52062, 0x8316018a, 0xc5a062c, 0x717008b6, 0xc5f0a2e0, 0x18838c20, 0x65063281, 0xa008cc14, 0x80234011, 0x808d0146, 0x235031a, 0x8d6046b, 0x235811ac, 0x8d6046b0, 0x35811ac0, 0xda0c6b0a, 0x88b1b838, 0x60476163, 0x811ec08f, 0xc7b163d, 0x72041900, 0x4850e410, 0x22819101, 0x8b0a4581, 0x34191a04, 0xe0247012, 0x91c148, 0xe480124, 0x19260c90, 0xa4a81250, 0x92e04950, 0x4b8125c0, 0x2e049702, 0xc0325c19, 0x21499024, 0x8126c093])
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x49b124d, 0x127c193e, 0xca00a500, 0x28c09440, 0xa3025181, 0xac394644, 0x31a570b2, 0x4497204b, 0xe5e812e, 0x98004bd, 0x26001300, 0x98004c00, 0x60013000, 0x8204c006, 0x8330409, 0x404c2026, 0x1308098, 0x4c20261, 0x13080984, 0x4c202610, 0x30809840, 0xc2066101, 0xc098604, 0x30261813, 0xc098604c, 0x2618130, 0x98604c3, 0x2618130c, 0x98604c30, 0x618130c0, 0x8604c302, 0x18130c09, 0x604c3026, 0x8130c098, 0x4c30261, 0x130c0986, 0x4c302618, 0x30c09860, 0xc7126189, 0x2c199604, 0xc0666013, 0x4099a04c, 0xe668333, 0x39a224ce, 0xe6c05354, 0x9ba04da0, 0x70873744, 0xcc14e40a, 0x4013a009, 0xce8027, 0x813a409d, 0xce90674, 0x13ac19d4, 0x4ec02760, 0x3b009d80, 0xec027601, 0xb009d804, 0xc0276013, 0x9d804e, 0x676013b, 0x9da0cec, 0x277033b8, 0x9de04ef0, 0x78013bc1])
set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe204f006, 0xa013c439, 0xa04f4067, 0x813d409e, 0x4f5027a, 0x13d409ea, 0xcf5027a8, 0x3e819ea2, 0xfc0a7d83, 0xfc19fc0c, 0x680013, 0x40a02050, 0x2808140, 0x1a020d01, 0x68185408, 0xa0c0d050, 0x848341c2, 0x14050a02, 0x5014280a, 0x4050a028, 0x14280a1, 0x50a0285, 0x14280a14, 0x50a02850, 0x4280a140, 0xa028501, 0x280a1405, 0xa0285014, 0xc0a140d0, 0x2858142, 0x2a16050b, 0xe868342c, 0xa22050e0, 0x89814442, 0x26051302, 0x98144c0a, 0x60513028, 0x8144c0a2, 0xd130689, 0x14540a28, 0x515028a8, 0x4540a2a0, 0x15028a81, 0x540a2a05, 0x5068a814, 0x1a2c151, 0x68c8346, 0x1a36051a, 0x68e0146c, 0xa3a0d1c0, 0x8f014780, 0x3c051e02, 0xf014780a, 0xc051e028, 0x854785a3, 0x15250691, 0x14a01a4c, 0x52902948, 0x4a40a520, 0x29029481, 0xa80a520d, 0xa0295014, 0x80a54052, 0x295014a])
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa54052a, 0x295014a8, 0xa54052a0, 0x95014a80, 0x581d2a0a, 0x7814bc0a, 0x252f069, 0x14d02a6, 0xd36029b, 0x34dc1a6c, 0xd39069c0, 0x4ec0a740, 0x3b029d81, 0xec0a7605, 0xb029d814, 0xc0a76053, 0x29d834e, 0xa78053c, 0x29e014f0, 0xa78053c0, 0x9e014f00, 0x78053c02, 0xe014f00a, 0x8053c029, 0x14f00a7, 0xd3c029e, 0x14f40a78, 0x53d029e8, 0x4f40a7a0, 0x3d029e81, 0xf40a7a05, 0xf029e854, 0xa7e0d3, 0x2a00350, 0x1a820541, 0x2a103504, 0xa860d430, 0xa2015100, 0x88054402, 0x2055100a, 0xc054602a, 0x15180a8, 0x54602a3, 0x15180a8c, 0x54602a30, 0x5180a8c0, 0x4602a301, 0x180a8c05, 0x602a3015, 0x80a8c054, 0x2a30151, 0xa8c0546, 0x2a301518, 0xa8c05460, 0xa3015180, 0x8c054602, 0x3015180a, 0xc054602a, 0x15180a8, 0xd4602a3, 0x751c2a8c, 0xd4c06a48, 0x5380a9a0, 0x4f02a703])
set_option maxRecDepth 10000 in
def packedNum_160 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440a9e15, 0x102a8815, 0x81aa20d5, 0x2a98154, 0x2aa61553, 0x2ab81554, 0xaae05570, 0xab8155c0, 0xb205570a, 0xd815642a, 0x6055b02a, 0x156c1ab, 0x55c06ae, 0x15740aba, 0x55d06ae8, 0x5780abc0, 0x5e02af01, 0x780abc05, 0xe02af015, 0x80abc055, 0x2af0357, 0xabe055f, 0x2af8157c, 0xabe055f0, 0xaf8157c0, 0xbe055f02, 0xf8157c0a, 0xe055f02a, 0x8157c0ab, 0x55f02af, 0x157c0abe, 0x55f02af8, 0x57c0abe0, 0x5f02af81, 0x7c0abe05, 0xf02af815, 0xc0abe055, 0x2af8157, 0xabe055f, 0x2af8157c, 0xabe055f0, 0xaf8157c0, 0xbe055f02, 0xf8157c0a, 0xe055f02a, 0xab])
set_option maxRecDepth 10000 in
def packedNum_161 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_154, packedNum_155, packedNum_156, packedNum_157, packedNum_158, packedNum_159, packedNum_160])
set_option maxRecDepth 10000 in
def packedNum_162 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x260003f, 0x80407c01, 0x2b00c13, 0xc0506602, 0xc1d80c0d, 0xe0403f01, 0x412c0908, 0x702c2981, 0xd0b60605, 0x581c17c0, 0x813303c9, 0x2c112760, 0x4ca98245, 0x6e0a15b0, 0x2c8fc154, 0x5f05d2b8, 0x1968e0c2, 0xa9834d2c, 0xe35706d, 0xd7c1d6b6, 0x7e2b83c, 0x6c1045f, 0x4411821, 0x5608c27, 0xc250cc12, 0xcb384c55, 0xe1434f09, 0x516c296c, 0x70ae3585, 0xd26c1656, 0x705c5182, 0x81560bca, 0x1c312cc1, 0xcda7864d, 0xae1a3670, 0x6d16c358, 0x6b0de338, 0x39ace1c4, 0x230740a4, 0x1e04a0ec, 0x58c3d296, 0xfcb587c, 0x4cc1d23e, 0x82d0840, 0xb4a109a3, 0x84469c21, 0x9b508ad9, 0xe23c6711, 0x40d4488d, 0x61242107, 0xb0942504, 0x30981384, 0x706a1343, 0x183a26a2, 0x40a509e5, 0xd628a631, 0xa6d38524, 0x1e1500e8, 0x5606c2a8, 0x268920e8, 0x2c04e15c, 0x154590a8, 0x16c2b0b4, 0xb42e057])
set_option maxRecDepth 10000 in
def packedNum_163 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xbc1745d, 0x6717c33, 0xc610d430, 0xca28c41b, 0x43214618, 0xe5345429, 0x7194ab8a, 0x72de3316, 0x18d096c6, 0x526b1a53, 0xbc6bace3, 0xec130d95, 0x622782a0, 0xc80c8630, 0x3e1b41c8, 0x5809a370, 0x2b0dc138, 0x3805a1bc, 0x4cc71256, 0x1cca00e4, 0x2863a142, 0x8ec53875, 0x1631dcad, 0x8792d63c, 0x9228f490, 0xa3da4c10, 0xa9387c49, 0xf1f9338f, 0x569a3fa6, 0x18dad385, 0xb6b201b, 0x68828ac4, 0x12319071, 0xd442c662, 0xf1ac868, 0x6f222b39, 0x5403a44d, 0x1b114078, 0x2583a22c, 0x1186d08a, 0x2342b118, 0xcc4705a, 0x12019c8f, 0x6f24435, 0x83c26c49, 0xa10a04e, 0xa3694515, 0x85389329, 0x7254ab12, 0x72b44b15, 0x793059c9, 0xd23b264b, 0x6c9b4864, 0x75319389, 0xce4f26b2, 0x40dbc9f6, 0x6b286319, 0xa3ace514, 0x1a9495bc, 0x37036230, 0x11857082, 0x24c248dc, 0x2b64a04a, 0x94c58ca5])
set_option maxRecDepth 10000 in
def packedNum_164 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x23529cb5, 0x44447a54, 0x9a70aed3, 0x454b5622, 0x6d98aa6b, 0x72b1b515, 0xeade56d6, 0x984c04ca, 0x78361941, 0xec950743, 0xbc2492c0, 0xcc580632, 0x641a8b10, 0x332cc359, 0xb52765a1, 0xb196c54c, 0x5c16b2dc, 0xd44b968a, 0x2eda9974, 0x6b241355, 0x978d74aa, 0x3632f5af, 0xcbf6ce5f, 0x5b7980da, 0x657c5e30, 0x7598c2ac, 0xb312b518, 0xd08462d6, 0x518c1185, 0x384e2382, 0x98af0aa6, 0x24351901, 0x94381463, 0x5e554972, 0x6a328b31, 0xcc486659, 0x3599a98c, 0x67c63339, 0x78d08d6, 0x3481a1a2, 0x8c69836, 0x1aa138d4, 0x1573582b, 0xcd72ca58, 0x62d9b0d3, 0x61381336, 0xec6606, 0xa2c42313, 0x70a26504, 0x59b4164d, 0xe13336c9, 0x2cdd2766, 0x7cb19bc5, 0x7e702373, 0x8a994e14, 0x47389368, 0xe469671b, 0xb19cad84, 0x42b65399, 0xdb4ac6d2, 0x3a1b79ce, 0x8da61c65, 0x1a35b4e9, 0x3636ab7])
set_option maxRecDepth 10000 in
def packedNum_165 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x84e07475, 0xc230c210, 0xc4884a3a, 0xa158ec09, 0x53242d1d, 0xe0cc6d06, 0xb964558e, 0x595a2cca, 0xb4da2ca6, 0xc11d9de5, 0xb678a433, 0xe6d3cf24, 0x333d22d9, 0x99076338, 0x349dc154, 0x7aa373bc, 0x954f647e, 0x3e1a39ee, 0x6aa7cb4b, 0x9f6d64fa, 0x8153f22a, 0xcfe0327e, 0x8258e211, 0x66d86726, 0xe518f00d, 0x6400a71f, 0x28ce8096, 0xca060550, 0x90474100, 0x5c9b0963, 0x302d9681, 0xd66e0673, 0xa4d8f10, 0x66418ab2, 0x88ae839, 0xb3a1319d, 0x8581542a, 0xdd0c032, 0x2d42b87a, 0x26c6e867, 0x21c5590d, 0x36743cb3, 0x511ace88, 0xc0ca2405, 0xe3404344, 0x812c7708, 0x72942793, 0x20d66f06, 0x7228518f, 0xb166454a, 0xad178ce8, 0x640aa311, 0x6e8d0194, 0xa20ec3e0, 0x471a4218, 0x9d0963c0, 0x2b94c13c, 0x6685b2dc, 0x4d91b268, 0x474a3238, 0x2ac8f14e, 0xa40d1d1f, 0x457485a7, 0xd238b691])
set_option maxRecDepth 10000 in
def packedNum_166 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x81d87e0d, 0xe3504314, 0xc12c7908, 0x729c2793, 0xe0b65c05, 0x7a48d1cc, 0x3457495a, 0x7d278b69, 0xa0208640, 0x92210454, 0x521344b0, 0x6f38033a, 0x202c67a8, 0x1f2485ad, 0x9524e4a9, 0x1992b8c6, 0x4b635259, 0x269746b, 0x86607c28, 0x83114c14, 0x52f06a24, 0x1ea600e, 0xe6c06311, 0x61ace10c, 0x33d8379e, 0x52d69096, 0x32548d92, 0x8a664a92, 0xa9326cc9, 0xa409a66d, 0x4a1a01f0, 0xfc0dc400, 0x6127c1d8, 0x350c69a0, 0x3488a195, 0x9b06d138, 0x4ed370de, 0x4c51f220, 0x6ba9c355, 0xa74d8539, 0xb694b1b2, 0xd3b6da99, 0x1d8fe0d, 0x29e05528, 0xcd553d0b, 0x54fdaca7, 0x503ea036, 0x89721143, 0x10555042, 0x748e0b24, 0x8c33a841, 0x667c06f3, 0x8654d082, 0x6b488b1a, 0x444b8931, 0xa4a8a979, 0xa3b63519, 0xda9486cc, 0x529b5a92, 0xac6a345e, 0x2995994b, 0x56b536b5, 0xc2a026a7, 0x41886c07])
set_option maxRecDepth 10000 in
def packedNum_167 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2a783517, 0x40f55007, 0x73643195, 0x40d67206, 0x19f21bcf, 0x396b48cb, 0x99466aa9, 0x49b52a2d, 0xcca34555, 0xa91a9538, 0x395541aa, 0x8008eab0, 0x2b94212c, 0x6785b2f8, 0xd395746a, 0x565ab2b0, 0x8caa3c57, 0x86e07d5a, 0x84711c13, 0x55b0c25f, 0x43490a19, 0x6ae06d24, 0x24cd0225, 0x45ca5a1, 0xe2c4ae96, 0x72be58d5, 0xc255580b, 0x95404ba9, 0x8536a589, 0x94a43465, 0xb4d45536, 0x65589aca, 0x638daa64, 0xb72b15b5, 0x1581358a, 0xc43803e, 0x5901a8c2, 0x72b2837, 0xace0ed66, 0x8472b01e, 0xca209640, 0x2d98015, 0xa8c15b34, 0x68f56846, 0xa5a5ab26, 0x26caa935, 0xb2d4d996, 0x54575262, 0x95548b4a, 0xae36ac51, 0x8e240275, 0xd8154c10, 0x545b42ca, 0x6f4aab72, 0xaaa72995, 0xb5b695a9, 0x4d708aa, 0xe40f858, 0x6e35833, 0x9460ec88, 0x8612b41f, 0x5720c6b8, 0x43498619, 0xeb986d32])
set_option maxRecDepth 10000 in
def packedNum_168 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44cd740d, 0x34449da1, 0x66c2ba96, 0x2aeed8d7, 0x9369531b, 0xbd786daa, 0xb019af2d, 0x76448371, 0x5c0fca40, 0x595e82a9, 0x7c6aabd8, 0xb52fad65, 0xbfd675f9, 0xdad806a6, 0x60a33302, 0x8ecc1e7a, 0x30a1f184, 0xc76618be, 0x188088c3, 0x4332fc15, 0xcc494460, 0xe1398a8c, 0xc6082a2f, 0xc0fcc587, 0xe31a5c98, 0x797e638b, 0x9d906acc, 0x49b3b235, 0xf4c9b6b6, 0x2b1d994a, 0x6c65a32b, 0x988f4cbb, 0x3b3339e9, 0xcdd7666a, 0xd95922ac, 0x66e2d32c, 0x2ccce57d, 0x33b19993, 0x72662b3, 0x99129ccf, 0x35b3e5f, 0x6d096368, 0x71e9a22d, 0xa6842d34, 0xacd245, 0xd344169a, 0x32546962, 0x8da7498d, 0x94b5b485, 0xe0d194b6, 0x52151a82, 0x6b6a8b1b, 0xa7498d59, 0x2a3588f9, 0xd71636b4, 0x159af2d6, 0x6b8ab354, 0x2acd5856, 0x34e0d1af, 0x546b033, 0x9b106cd8, 0x823b600e, 0xed98576c, 0xa50db40b])
set_option maxRecDepth 10000 in
def packedNum_169 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x36d8a5b6, 0x82b6db95, 0xbb7314db, 0xdc5b6ea2, 0x71bc8bed, 0xf4333600, 0xc6df06e6, 0x8159dbfa, 0x6f706b5b, 0xb208ae15, 0xa9b86525, 0xe296b710, 0x1b9c68cc, 0x7203b38f, 0xafce4d76, 0x3979d9ca, 0x8547333d, 0x9cd0a8e6, 0x42a39c1b, 0xae40566f, 0xf5f5cbae, 0x47402a39, 0xe0b8df05, 0x63a3595c, 0x984c7482, 0x51b10a8e, 0x533d3641, 0xf8d98547, 0x68151d50, 0x64758323, 0xd74ece18, 0x323b0091, 0xeca666dc, 0x199b80c8, 0x7182a38a, 0xe4e4855, 0x3961d5da, 0x7d76c3e, 0x9dd0fcee, 0xcbe3bc5c, 0x8f017e77, 0x4155c70a, 0xb78432b9, 0x32c6f106, 0xb3c85ade, 0x3176794b, 0x5de7af4f, 0xa52fbd09, 0xb6f53537, 0xd915deb6, 0x677b62fb, 0xef480f71, 0x313e0931, 0xf946a7c6, 0xd41f32ec, 0x7d5ae3e8, 0x280fb57a, 0x3f0531f7, 0x1767e635, 0x9fb6b8fd, 0xc3535c0e, 0x8fe13478, 0xc571fd29, 0xc7fcb33f])
set_option maxRecDepth 10000 in
def packedNum_170 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6d0035, 0x335e0e9a, 0x206a7883, 0x72016a4f, 0xdaf404d, 0xd5025668, 0xde50205a, 0x4c7d0a0b, 0x12d6fb9, 0x3134e932, 0xfd94b81a, 0x56e002a6, 0x81e2bc04, 0x2810445f, 0x3ea505f0, 0x96b7e0a6, 0xa098c501, 0xa04151a, 0x105c707a, 0x4541e928, 0x831ae3d, 0xd6b8f595, 0xe4085ae0, 0x7d688392, 0xba052d70, 0xc4a84215, 0xb9032507, 0x229b2094, 0x4384a364, 0xf22a0f39, 0xae3ec545, 0x525c7e4, 0x931ec281, 0x84e3840e, 0x2810a472, 0x410931ed, 0x8548422c, 0xe150ace6, 0xeb7c2d59, 0x90c16b85, 0x25ada749, 0x48681a43, 0x3068e904, 0x9c36179d, 0xe963870a, 0x8e1e2d70, 0x82b5c3f5, 0xf51086c8, 0xac1f222c, 0x76754323, 0x2404911a, 0x3b44a9da, 0x13824899, 0x51a28249, 0x874b3342, 0x4cd14a44, 0x43015a2a, 0x14686433, 0x21e2ccd1, 0x4224561f, 0xd0604483, 0x81f21603, 0xe8b43f45, 0xe2ed0b81])
set_option maxRecDepth 10000 in
def packedNum_171 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2c5e59a2, 0x84668602, 0xca302d71, 0x59a74621, 0x9d1937e8, 0x660d2176, 0x358d015c, 0x360bd1aa, 0xa9c6e4ce, 0x1cb538e0, 0x623a0d9, 0x8dc3d476, 0x2d91e154, 0x47d9ea3d, 0x96e8d03b, 0xa40ced1f, 0x254839e, 0xb1c07a87, 0x7186428a, 0xa91236c8, 0x603122e7, 0xa43a12a4, 0x415491c9, 0xb6492d92, 0x2f3c4951, 0x94f10469, 0x991561e0, 0x6d81232c, 0x350cd26c, 0xb5c8450e, 0x27342930, 0x1424f6d5, 0x6ca28b9b, 0xf4e6b54, 0x48658639, 0x4546c9aa, 0xa50ce527, 0x8b1ca39e, 0x32696b92, 0x59ca442c, 0x894f3d4a, 0x56a92a03, 0xc4acdb25, 0xc17095f3, 0xc659ae12, 0x6c1c4b55, 0xd92e3549, 0x9f1525d6, 0x64978344, 0x60ad12fa, 0x2243e0ea, 0x28361985, 0x4ee526db, 0x60c09c80, 0x76ea033, 0xc7c4ce22, 0x9619049d, 0xa576c325, 0x4b0c400e, 0xb28b6191, 0x458e536d, 0x398cb5cc, 0x52673213, 0xb4c81da6])
set_option maxRecDepth 10000 in
def packedNum_172 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1056994b, 0x11e32ad3, 0x9d2f4cc9, 0xad318569, 0x6611de42, 0x6c9a1a9c, 0x6a031348, 0x9b4ca16a, 0x361569ac, 0x5f66d2f9, 0x8d02b4dd, 0x2ad37936, 0xce25fa70, 0x57d902ba, 0x673af939, 0x63ece91c, 0x93b4709d, 0xe9723508, 0xc9e2b84e, 0xa6ad3cd7, 0x8ce85c67, 0x71339d4b, 0x26722773, 0xe5a4ce65, 0x673da4c9, 0xd21927c2, 0x249f52f4, 0x7c0cd3f0, 0xb34fe492, 0x402468dc, 0x97a814cd, 0xa0c20504, 0xa142468, 0x50c97285, 0x568a1db4, 0xa896ad44, 0xa33d0f15, 0xf3e86ba2, 0x60ede506, 0xaa280ac4, 0xb0ad3f86, 0x347655a8, 0x65679a8b, 0xae6b0cf4, 0xf022d001, 0xbf468538, 0xd819e8e0, 0x66a0435c, 0xe606f47c, 0x3d44a0ed, 0x46019a43, 0x5f28f2a9, 0xa48bf522, 0xacf49856, 0xcde19e94, 0x87d9c033, 0x6940334a, 0x83ec801d, 0xf4b97ea5, 0x41ae988c, 0x775c19d0, 0x6076fd03, 0xac5c0fe2, 0xcc64a600])
set_option maxRecDepth 10000 in
def packedNum_173 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5a280954, 0x18ab5341, 0x5f4d8239, 0xf80de9c0, 0x478a41db, 0x66097238, 0xa3d3a92e, 0xfe845a79, 0xd5a670b6, 0xa822b53e, 0x6eec833, 0xc540edff, 0x458bc1f, 0xea10a724, 0xda2d4417, 0xf52353a8, 0xc572a56b, 0xca789a54, 0x32a95014, 0x654e5b2a, 0x4e78aa1b, 0x16aa0bb5, 0x302ad561, 0xdb020659, 0x5adb2ac0, 0x45ab9b75, 0x832dd578, 0x355545ae, 0x58860ac2, 0x1b2b20d9, 0x6500fd67, 0x4b95824e, 0x5565aeb0, 0x26669d1e, 0xeb404b5a, 0x40fb0804, 0x6c301265, 0xc07e9527, 0xe7342a32, 0xc2d74296, 0xd56adb2a, 0xbe7aada3, 0x5d9703f5, 0x182fcee1, 0xb754153a, 0x6a546ad2, 0x6aab8b5d, 0xb9ac55c2, 0xfd755aa, 0x27845660, 0x97ab62a7, 0xaedaf570, 0x4d95e36c, 0x57a182b9, 0xa6caf836, 0xd9903f5f, 0x4b0d204c, 0x95b961aa, 0xe5aeba4d, 0xf61c09d5, 0xb03ecd01, 0xb5801599, 0xa845950a, 0x7ec10a72])
set_option maxRecDepth 10000 in
def packedNum_174 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xdb65841, 0x4f62056b, 0xb011da80, 0x126700fc, 0xc50acc48, 0x9cb655a, 0xce81f628, 0x5265c08a, 0xb0db2532, 0x2ad63056, 0x4be0de5e, 0x84e76821, 0x98d24563, 0x8a133c4b, 0x31894e77, 0x31c6c84e, 0x26380959, 0x6276ef83, 0x931e04a9, 0x51717801, 0xf6cb6d36, 0x340cd98d, 0xfb64071b, 0x9c53aca0, 0x7db3e38d, 0xda063684, 0x38da20e5, 0x67971b24, 0x1f6d20d3, 0xb40b8d98, 0xf969b6c, 0xdaadf2d4, 0xc57b5a29, 0xed88b76b, 0xa29db317, 0x76dc57b6, 0xb17edc8b, 0x6b7a30db, 0xad36f96, 0xd5b40dae, 0x948b581, 0xeadb06d7, 0x88365ae0, 0x6d71960b, 0xb00eadc0, 0x36b80b4d, 0xd90756e8, 0x2cdc9146, 0x73461b96, 0x152d6039, 0xb903a5cc, 0x3973a58, 0x5d01f2d7, 0x1cba538, 0x2e50e96c, 0x8325b207, 0x97106cba, 0x4192e80f, 0xcbac3e5d, 0xb0f97606, 0x25d0152e, 0x5054b882, 0x32ed2697, 0xbcae5dc5])
set_option maxRecDepth 10000 in
def packedNum_175 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8178470b, 0xe4932f14, 0x68bce305, 0xf58e17a4, 0xabde255e, 0x7a935bc8, 0x596f32cb, 0xbd9265e8, 0x4997b166, 0x5ee59af7, 0x240bb42d, 0xaee0b57c, 0x5265de16, 0xd7d460be, 0x61f2f92a, 0x2bec28dd, 0xb0d97e56, 0xa5fa4d2f, 0xf96cbf8a, 0x12fc0d97, 0xf4ab6009, 0xc17f154b, 0x4147018, 0x6cc0d28e, 0x20d9821, 0xb56061b3, 0x8206ac16, 0x8b05031, 0xbf41d60c, 0x6bb83a51, 0x6135a308, 0x34dbf81d, 0x2ff07585, 0x8b26104d, 0x984934c2, 0xab0b48, 0x4c2d2ee0, 0xd2998613, 0xe61c5730, 0x803ec3cb, 0xfb0c08d8, 0xb4a36224, 0xa986854b, 0x251b6ee2, 0x70c4db86, 0xf0958a5, 0x2a624063, 0x8a970c04, 0x5f3160f9, 0xc5c0c62e, 0x2ad8c170, 0x62216b06, 0x34c6528, 0x31b0718d, 0xdbe63806, 0x18ec7cba, 0xade31e0d, 0xcbaf3a63, 0xf8f98e17, 0xe63e5331, 0xf17cbac3, 0x83202918, 0x88246425, 0xc191b48c])
set_option maxRecDepth 10000 in
def packedNum_176 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4ad83240, 0x3ac881b6, 0x2406d900, 0xe6420eb, 0x9081cc80, 0x12b26481, 0x64c])
set_option maxRecDepth 10000 in
def packedNum_177 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_162, packedNum_163, packedNum_164, packedNum_165, packedNum_166, packedNum_167, packedNum_168, packedNum_169, packedNum_170, packedNum_171, packedNum_172, packedNum_173, packedNum_174, packedNum_175, packedNum_176])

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
  Nat.testBit (4007717088 * 2 ^ 32 + 3938492544) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxHeartbeats 0 in
theorem targetFn_eq : ∀ x : Fin 6 → Bool, targetFn x =
    Nat.testBit targetTable (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by
  decide +kernel

def m_289 : Nat := 0xcc00cc00
def s_289 : List Nat := [0x44004400, 0xc000c00, 0xcc00]
def g_289 : Nat := 0x4004c00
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
def m_248 : Nat := packedNum_12
def s_248 : List Nat := [packedNum_13, packedNum_14, 0xcc00]
def g_248 : Nat := packedNum_15
def bds_248 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_248 : KnownBin bds_248 := by intro b hb; simp [bds_248] at hb
theorem sub_248 : ∀ b ∈ bds_248, m_248 &&& b.1 = b.1 := by intro b hb; simp [bds_248] at hb
theorem gl_248 : ∀ b ∈ bds_248, canon b.1 g_248 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_248] at hb
set_option maxRecDepth 10000 in
def f_248 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_248 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_248 : dagCheckRootsF m_248 g_248 bds_248 (dagRefF 1 (dagTraceF m_248 s_248 3 f_248) l_248 0) s_248 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_248_0 : treeBlockF 0 1 (dagCheckNodeF m_248 g_248 bds_248 1 (dagTraceF m_248 s_248 3 f_248) l_248) = true := by decide +kernel
theorem nc_248 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_248 g_248 bds_248 1 (dagTraceF m_248 s_248 3 f_248) l_248) k = true := (fun _ h1 h2 => treeBlockF_at nb_248_0 h1 h2)
theorem lb_248 : LowerBin m_248 s_248 g_248 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_248 sub_248 gl_248 rc_248 nc_248
def m_214 : Nat := packedNum_16
def s_214 : List Nat := [packedNum_17, packedNum_14, 0xc000c00]
def g_214 : Nat := packedNum_18
def bds_214 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_214 : KnownBin bds_214 := by intro b hb; simp [bds_214] at hb
theorem sub_214 : ∀ b ∈ bds_214, m_214 &&& b.1 = b.1 := by intro b hb; simp [bds_214] at hb
theorem gl_214 : ∀ b ∈ bds_214, canon b.1 g_214 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_214] at hb
set_option maxRecDepth 10000 in
def f_214 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_214 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_214 : dagCheckRootsF m_214 g_214 bds_214 (dagRefF 1 (dagTraceF m_214 s_214 3 f_214) l_214 0) s_214 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_214_0 : treeBlockF 0 1 (dagCheckNodeF m_214 g_214 bds_214 1 (dagTraceF m_214 s_214 3 f_214) l_214) = true := by decide +kernel
theorem nc_214 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_214 g_214 bds_214 1 (dagTraceF m_214 s_214 3 f_214) l_214) k = true := (fun _ h1 h2 => treeBlockF_at nb_214_0 h1 h2)
theorem lb_214 : LowerBin m_214 s_214 g_214 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_214 sub_214 gl_214 rc_214 nc_214
def m_202 : Nat := packedNum_19
def s_202 : List Nat := [packedNum_17, packedNum_13, 0x44004400]
def g_202 : Nat := packedNum_20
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
def m_343 : Nat := packedNum_21
def s_343 : List Nat := [packedNum_19, packedNum_16, packedNum_12, 0xcc00cc00]
def g_343 : Nat := packedNum_22
def bds_343 : List (Nat × List Nat × Nat × Nat) := [(m_289, s_289, 4, g_289), (m_248, s_248, 4, g_248), (m_214, s_214, 4, g_214), (m_202, s_202, 4, g_202)]
theorem kn_343 : KnownBin bds_343 := by
  intro b hb; simp only [bds_343, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_289
  · exact lb_248
  · exact lb_214
  · exact lb_202
theorem sub_343 : ∀ b ∈ bds_343, m_343 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_343, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_343 : ∀ b ∈ bds_343, canon b.1 g_343 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_343, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_343 : Nat → Nat × Nat := unpackForestF packedNum_23 5 10
set_option maxRecDepth 10000 in
def l_343 : Nat → Nat → Option Nat := unpackLinksF packedNum_24 packedNum_25 11 4 10 6 5
set_option maxHeartbeats 0 in
theorem rc_343 : dagCheckRootsF m_343 g_343 bds_343 (dagRefF 43 (dagTraceF m_343 s_343 6 f_343) l_343 0) s_343 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_343_0 : treeBlockF 0 32 (dagCheckNodeF m_343 g_343 bds_343 43 (dagTraceF m_343 s_343 6 f_343) l_343) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_343_1 : treeBlockF 32 43 (dagCheckNodeF m_343 g_343 bds_343 43 (dagTraceF m_343 s_343 6 f_343) l_343) = true := by decide +kernel
theorem nj_343_1 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_343 g_343 bds_343 43 (dagTraceF m_343 s_343 6 f_343) l_343) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_343_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_343_1 h1 h2)
theorem nc_343 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_343 g_343 bds_343 43 (dagTraceF m_343 s_343 6 f_343) l_343) k = true := nj_343_1
theorem lb_343 : LowerBin m_343 s_343 g_343 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_343 sub_343 gl_343 rc_343 nc_343
def m_392 : Nat := packedNum_3
def s_392 : List Nat := [packedNum_26, packedNum_27, packedNum_28, packedNum_29, 0xff00ff00]
def g_392 : Nat := packedNum_30
def bds_392 : List (Nat × List Nat × Nat × Nat) := [(m_343, s_343, 7, g_343)]
theorem kn_392 : KnownBin bds_392 := by
  intro b hb; simp only [bds_392, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_343
theorem sub_392 : ∀ b ∈ bds_392, m_392 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_392, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_392 : ∀ b ∈ bds_392, canon b.1 g_392 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_392, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_392 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_392 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_392 : dagCheckRootsF m_392 g_392 bds_392 (dagRefF 0 (dagTraceF m_392 s_392 7 f_392) l_392 0) s_392 7 = true := by decide +kernel
theorem nc_392 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_392 g_392 bds_392 0 (dagTraceF m_392 s_392 7 f_392) l_392) k = true := by omega
theorem lb_392 : LowerBin m_392 s_392 g_392 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_392 sub_392 gl_392 rc_392 nc_392
def m_388 : Nat := packedNum_1
def s_388 : List Nat := [packedNum_31, packedNum_32, packedNum_33, packedNum_34, 0xcccccccc]
def g_388 : Nat := packedNum_35
def bds_388 : List (Nat × List Nat × Nat × Nat) := [(m_343, s_343, 7, g_343)]
theorem kn_388 : KnownBin bds_388 := by
  intro b hb; simp only [bds_388, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_343
theorem sub_388 : ∀ b ∈ bds_388, m_388 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_388, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_388 : ∀ b ∈ bds_388, canon b.1 g_388 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_388, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_388 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_388 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_388 : dagCheckRootsF m_388 g_388 bds_388 (dagRefF 0 (dagTraceF m_388 s_388 7 f_388) l_388 0) s_388 7 = true := by decide +kernel
theorem nc_388 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_388 g_388 bds_388 0 (dagTraceF m_388 s_388 7 f_388) l_388) k = true := by omega
theorem lb_388 : LowerBin m_388 s_388 g_388 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_388 sub_388 gl_388 rc_388 nc_388
def m_352 : Nat := packedNum_36
def s_352 : List Nat := [packedNum_37, packedNum_38, packedNum_39, 0xaaaa]
def g_352 : Nat := packedNum_40
def bds_352 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_352 : KnownBin bds_352 := by intro b hb; simp [bds_352] at hb
theorem sub_352 : ∀ b ∈ bds_352, m_352 &&& b.1 = b.1 := by intro b hb; simp [bds_352] at hb
theorem gl_352 : ∀ b ∈ bds_352, canon b.1 g_352 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_352] at hb
set_option maxRecDepth 10000 in
def f_352 : Nat → Nat × Nat := unpackForestF packedNum_41 5 10
set_option maxRecDepth 10000 in
def l_352 : Nat → Nat → Option Nat := unpackLinksF packedNum_42 packedNum_43 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_352 : dagCheckRootsF m_352 g_352 bds_352 (dagRefF 64 (dagTraceF m_352 s_352 5 f_352) l_352 0) s_352 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_352_0 : treeBlockF 0 32 (dagCheckNodeF m_352 g_352 bds_352 64 (dagTraceF m_352 s_352 5 f_352) l_352) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_352_1 : treeBlockF 32 64 (dagCheckNodeF m_352 g_352 bds_352 64 (dagTraceF m_352 s_352 5 f_352) l_352) = true := by decide +kernel
theorem nj_352_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_352 g_352 bds_352 64 (dagTraceF m_352 s_352 5 f_352) l_352) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_352_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_352_1 h1 h2)
theorem nc_352 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_352 g_352 bds_352 64 (dagTraceF m_352 s_352 5 f_352) l_352) k = true := nj_352_1
theorem lb_352 : LowerBin m_352 s_352 g_352 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_352 sub_352 gl_352 rc_352 nc_352
def m_322 : Nat := packedNum_44
def s_322 : List Nat := [packedNum_45, packedNum_46, packedNum_47]
def g_322 : Nat := packedNum_48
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
def m_383 : Nat := packedNum_49
def s_383 : List Nat := [packedNum_50, packedNum_51, packedNum_52, packedNum_53]
def g_383 : Nat := packedNum_54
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
def m_257 : Nat := packedNum_55
def s_257 : List Nat := [packedNum_56, packedNum_57, 0xf0]
def g_257 : Nat := packedNum_58
def bds_257 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_257 : KnownBin bds_257 := by intro b hb; simp [bds_257] at hb
theorem sub_257 : ∀ b ∈ bds_257, m_257 &&& b.1 = b.1 := by intro b hb; simp [bds_257] at hb
theorem gl_257 : ∀ b ∈ bds_257, canon b.1 g_257 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_257] at hb
set_option maxRecDepth 10000 in
def f_257 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_257 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_257 : dagCheckRootsF m_257 g_257 bds_257 (dagRefF 1 (dagTraceF m_257 s_257 3 f_257) l_257 0) s_257 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_257_0 : treeBlockF 0 1 (dagCheckNodeF m_257 g_257 bds_257 1 (dagTraceF m_257 s_257 3 f_257) l_257) = true := by decide +kernel
theorem nc_257 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_257 g_257 bds_257 1 (dagTraceF m_257 s_257 3 f_257) l_257) k = true := (fun _ h1 h2 => treeBlockF_at nb_257_0 h1 h2)
theorem lb_257 : LowerBin m_257 s_257 g_257 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_257 sub_257 gl_257 rc_257 nc_257
def m_365 : Nat := packedNum_59
def s_365 : List Nat := [packedNum_60, packedNum_61, packedNum_62, 0xff]
def g_365 : Nat := packedNum_63
def bds_365 : List (Nat × List Nat × Nat × Nat) := [(m_257, s_257, 4, g_257)]
theorem kn_365 : KnownBin bds_365 := by
  intro b hb; simp only [bds_365, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_257
theorem sub_365 : ∀ b ∈ bds_365, m_365 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_365, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_365 : ∀ b ∈ bds_365, canon b.1 g_365 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_365, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_365 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_365 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_365 : dagCheckRootsF m_365 g_365 bds_365 (dagRefF 0 (dagTraceF m_365 s_365 4 f_365) l_365 0) s_365 4 = true := by decide +kernel
theorem nc_365 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_365 g_365 bds_365 0 (dagTraceF m_365 s_365 4 f_365) l_365) k = true := by omega
theorem lb_365 : LowerBin m_365 s_365 g_365 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_365 sub_365 gl_365 rc_365 nc_365
def m_364 : Nat := packedNum_29
def s_364 : List Nat := [packedNum_64, packedNum_65, packedNum_66, 0xff00]
def g_364 : Nat := packedNum_67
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
def m_360 : Nat := packedNum_68
def s_360 : List Nat := [packedNum_69, packedNum_70, packedNum_55, 0xf0f0]
def g_360 : Nat := packedNum_71
def bds_360 : List (Nat × List Nat × Nat × Nat) := [(m_257, s_257, 4, g_257)]
theorem kn_360 : KnownBin bds_360 := by
  intro b hb; simp only [bds_360, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_257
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
def m_356 : Nat := packedNum_34
def s_356 : List Nat := [packedNum_72, packedNum_73, packedNum_74, 0xcccc]
def g_356 : Nat := packedNum_75
def bds_356 : List (Nat × List Nat × Nat × Nat) := [(m_248, s_248, 4, g_248)]
theorem kn_356 : KnownBin bds_356 := by
  intro b hb; simp only [bds_356, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_248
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
def m_395 : Nat := packedNum_10
def s_395 : List Nat := [packedNum_76, packedNum_77, packedNum_78, packedNum_59, 0xffff]
def g_395 : Nat := packedNum_79
def bds_395 : List (Nat × List Nat × Nat × Nat) := [(m_352, s_352, 6, g_352), (m_383, s_383, 5, g_383), (m_365, s_365, 5, g_365), (m_364, s_364, 5, g_364), (m_360, s_360, 5, g_360), (m_356, s_356, 5, g_356), (m_257, s_257, 4, g_257), (m_322, s_322, 4, g_322), (m_248, s_248, 4, g_248)]
theorem kn_395 : KnownBin bds_395 := by
  intro b hb; simp only [bds_395, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_352
  · exact lb_383
  · exact lb_365
  · exact lb_364
  · exact lb_360
  · exact lb_356
  · exact lb_257
  · exact lb_322
  · exact lb_248
theorem sub_395 : ∀ b ∈ bds_395, m_395 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_395, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_395 : ∀ b ∈ bds_395, canon b.1 g_395 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_395, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_395 : Nat → Nat × Nat := unpackForestF packedNum_80 3 11
set_option maxRecDepth 10000 in
def l_395 : Nat → Nat → Option Nat := unpackLinksF packedNum_81 packedNum_82 7 3 11 4 4
set_option maxHeartbeats 0 in
theorem rc_395 : dagCheckRootsF m_395 g_395 bds_395 (dagRefF 11 (dagTraceF m_395 s_395 7 f_395) l_395 0) s_395 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_395_0 : treeBlockF 0 11 (dagCheckNodeF m_395 g_395 bds_395 11 (dagTraceF m_395 s_395 7 f_395) l_395) = true := by decide +kernel
theorem nc_395 : ∀ k, 0 ≤ k → k < 11 → (dagCheckNodeF m_395 g_395 bds_395 11 (dagTraceF m_395 s_395 7 f_395) l_395) k = true := (fun _ h1 h2 => treeBlockF_at nb_395_0 h1 h2)
theorem lb_395 : LowerBin m_395 s_395 g_395 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_395 sub_395 gl_395 rc_395 nc_395
def m_386 : Nat := packedNum_0
def s_386 : List Nat := [packedNum_83, packedNum_84, packedNum_85, packedNum_36, 0xaaaaaaaa]
def g_386 : Nat := packedNum_86
def bds_386 : List (Nat × List Nat × Nat × Nat) := [(m_352, s_352, 6, g_352)]
theorem kn_386 : KnownBin bds_386 := by
  intro b hb; simp only [bds_386, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_352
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
def m_394 : Nat := packedNum_4
def s_394 : List Nat := [packedNum_87, packedNum_88, packedNum_89, packedNum_90, 0xffff0000]
def g_394 : Nat := packedNum_91
def bds_394 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_394 : KnownBin bds_394 := by intro b hb; simp [bds_394] at hb
theorem sub_394 : ∀ b ∈ bds_394, m_394 &&& b.1 = b.1 := by intro b hb; simp [bds_394] at hb
theorem gl_394 : ∀ b ∈ bds_394, canon b.1 g_394 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_394] at hb
set_option maxRecDepth 10000 in
def f_394 : Nat → Nat × Nat := unpackForestF packedNum_92 6 11
set_option maxRecDepth 10000 in
def l_394 : Nat → Nat → Option Nat := unpackLinksF packedNum_93 packedNum_94 13 6 11 7 7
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
def m_372 : Nat := 0xcccccccc
def s_372 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_372 : Nat := 0x40c4c4c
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
def m_397 : Nat := 0xffffffff
def s_397 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_397 : Nat := 0x153f5f7f
def bds_397 : List (Nat × List Nat × Nat × Nat) := [(m_372, s_372, 5, g_372)]
theorem kn_397 : KnownBin bds_397 := by
  intro b hb; simp only [bds_397, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_372
theorem sub_397 : ∀ b ∈ bds_397, m_397 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_397, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_397 : ∀ b ∈ bds_397, canon b.1 g_397 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_397, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_397 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_397 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_397 : dagCheckRootsF m_397 g_397 bds_397 (dagRefF 0 (dagTraceF m_397 s_397 5 f_397) l_397 0) s_397 5 = true := by decide +kernel
theorem nc_397 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_397 g_397 bds_397 0 (dagTraceF m_397 s_397 5 f_397) l_397) k = true := by omega
theorem lb_397 : LowerBin m_397 s_397 g_397 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_397 sub_397 gl_397 rc_397 nc_397
def m_329 : Nat := packedNum_31
def s_329 : List Nat := [packedNum_95, packedNum_96, packedNum_72, 0x44444444]
def g_329 : Nat := packedNum_97
def bds_329 : List (Nat × List Nat × Nat × Nat) := [(m_202, s_202, 4, g_202)]
theorem kn_329 : KnownBin bds_329 := by
  intro b hb; simp only [bds_329, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_202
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
def m_387 : Nat := packedNum_6
def s_387 : List Nat := [packedNum_98, packedNum_99, packedNum_100, packedNum_76, 0x55555555]
def g_387 : Nat := packedNum_101
def bds_387 : List (Nat × List Nat × Nat × Nat) := [(m_329, s_329, 5, g_329)]
theorem kn_387 : KnownBin bds_387 := by
  intro b hb; simp only [bds_387, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_329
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
def m_349 : Nat := packedNum_102
def s_349 : List Nat := [packedNum_103, packedNum_104, packedNum_55, 0xf000f0]
def g_349 : Nat := packedNum_105
def bds_349 : List (Nat × List Nat × Nat × Nat) := [(m_257, s_257, 4, g_257)]
theorem kn_349 : KnownBin bds_349 := by
  intro b hb; simp only [bds_349, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_257
theorem sub_349 : ∀ b ∈ bds_349, m_349 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_349, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_349 : ∀ b ∈ bds_349, canon b.1 g_349 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_349, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_349 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_349 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_349 : dagCheckRootsF m_349 g_349 bds_349 (dagRefF 0 (dagTraceF m_349 s_349 4 f_349) l_349 0) s_349 4 = true := by decide +kernel
theorem nc_349 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_349 g_349 bds_349 0 (dagTraceF m_349 s_349 4 f_349) l_349) k = true := by omega
theorem lb_349 : LowerBin m_349 s_349 g_349 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_349 sub_349 gl_349 rc_349 nc_349
def m_390 : Nat := packedNum_2
def s_390 : List Nat := [packedNum_106, packedNum_107, packedNum_102, packedNum_68, 0xf0f0f0f0]
def g_390 : Nat := packedNum_108
def bds_390 : List (Nat × List Nat × Nat × Nat) := [(m_349, s_349, 5, g_349)]
theorem kn_390 : KnownBin bds_390 := by
  intro b hb; simp only [bds_390, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_349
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
def m_293 : Nat := packedNum_109
def s_293 : List Nat := [packedNum_110, packedNum_111, packedNum_47]
def g_293 : Nat := packedNum_112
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
def m_375 : Nat := packedNum_113
def s_375 : List Nat := [packedNum_114, packedNum_115, packedNum_116, packedNum_52]
def g_375 : Nat := packedNum_117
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
def m_391 : Nat := packedNum_8
def s_391 : List Nat := [packedNum_99, packedNum_118, packedNum_119, packedNum_78, 0xf0f0f0f]
def g_391 : Nat := packedNum_120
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
def m_393 : Nat := packedNum_9
def s_393 : List Nat := [packedNum_100, packedNum_121, packedNum_119, packedNum_59, 0xff00ff]
def g_393 : Nat := packedNum_122
def bds_393 : List (Nat × List Nat × Nat × Nat) := [(m_365, s_365, 5, g_365)]
theorem kn_393 : KnownBin bds_393 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_365
theorem sub_393 : ∀ b ∈ bds_393, m_393 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_393 : ∀ b ∈ bds_393, canon b.1 g_393 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_393 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_393 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_393 : dagCheckRootsF m_393 g_393 bds_393 (dagRefF 0 (dagTraceF m_393 s_393 5 f_393) l_393 0) s_393 5 = true := by decide +kernel
theorem nc_393 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_393 g_393 bds_393 0 (dagTraceF m_393 s_393 5 f_393) l_393) k = true := by omega
theorem lb_393 : LowerBin m_393 s_393 g_393 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_393 sub_393 gl_393 rc_393 nc_393
def m_396 : Nat := packedNum_5
def s_396 : List Nat := [packedNum_123, packedNum_124, packedNum_113, packedNum_125, packedNum_49]
def g_396 : Nat := packedNum_126
def bds_396 : List (Nat × List Nat × Nat × Nat) := [(m_383, s_383, 5, g_383)]
theorem kn_396 : KnownBin bds_396 := by
  intro b hb; simp only [bds_396, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_383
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
def m_330 : Nat := packedNum_83
def s_330 : List Nat := [packedNum_127, packedNum_128, packedNum_37, 0x22222222]
def g_330 : Nat := packedNum_129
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
def s_389 : List Nat := [packedNum_98, packedNum_118, packedNum_121, packedNum_77, 0x33333333]
def g_389 : Nat := packedNum_130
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
def m_380 : Nat := 0xff00ff00
def s_380 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_380 : Nat := 0x15005f00
def bds_380 : List (Nat × List Nat × Nat × Nat) := [(m_289, s_289, 4, g_289)]
theorem kn_380 : KnownBin bds_380 := by
  intro b hb; simp only [bds_380, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_289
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
def m_378 : Nat := packedNum_131
def s_378 : List Nat := [packedNum_132, packedNum_133, packedNum_109, packedNum_44]
def g_378 : Nat := packedNum_134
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
def m_337 : Nat := packedNum_32
def s_337 : List Nat := [packedNum_95, packedNum_135, packedNum_73, 0xc0c0c0c]
def g_337 : Nat := packedNum_136
def bds_337 : List (Nat × List Nat × Nat × Nat) := [(m_214, s_214, 4, g_214)]
theorem kn_337 : KnownBin bds_337 := by
  intro b hb; simp only [bds_337, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_214
theorem sub_337 : ∀ b ∈ bds_337, m_337 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_337, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_337 : ∀ b ∈ bds_337, canon b.1 g_337 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_337, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_337 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_337 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_337 : dagCheckRootsF m_337 g_337 bds_337 (dagRefF 0 (dagTraceF m_337 s_337 4 f_337) l_337 0) s_337 4 = true := by decide +kernel
theorem nc_337 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_337 g_337 bds_337 0 (dagTraceF m_337 s_337 4 f_337) l_337) k = true := by omega
theorem lb_337 : LowerBin m_337 s_337 g_337 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_337 sub_337 gl_337 rc_337 nc_337
def m_340 : Nat := packedNum_26
def s_340 : List Nat := [packedNum_137, packedNum_138, packedNum_64, 0x55005500]
def g_340 : Nat := packedNum_139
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
def m_348 : Nat := packedNum_28
def s_348 : List Nat := [packedNum_138, packedNum_140, packedNum_66, 0xf000f00]
def g_348 : Nat := packedNum_141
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
def m_368 : Nat := 0xaaaaaaaa
def s_368 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_368 : Nat := 0x2a0a2a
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
def m_376 : Nat := 0xf0f0f0f0
def s_376 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_376 : Nat := 0x10305070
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
def m_398 : Nat := packedNum_142
def s_398 : List Nat := [packedNum_6, packedNum_7, packedNum_8, packedNum_9, packedNum_10, 0xffffffff]
def g_398 : Nat := packedNum_143
def bds_398 : List (Nat × List Nat × Nat × Nat) := [(m_392, s_392, 8, g_392), (m_388, s_388, 8, g_388), (m_395, s_395, 8, g_395), (m_386, s_386, 7, g_386), (m_394, s_394, 7, g_394), (m_343, s_343, 7, g_343), (m_397, s_397, 6, g_397), (m_387, s_387, 6, g_387), (m_390, s_390, 6, g_390), (m_391, s_391, 6, g_391), (m_393, s_393, 6, g_393), (m_396, s_396, 6, g_396), (m_352, s_352, 6, g_352), (m_389, s_389, 5, g_389), (m_383, s_383, 5, g_383), (m_380, s_380, 5, g_380), (m_329, s_329, 5, g_329), (m_378, s_378, 5, g_378), (m_375, s_375, 5, g_375), (m_372, s_372, 5, g_372), (m_365, s_365, 5, g_365), (m_364, s_364, 5, g_364), (m_360, s_360, 5, g_360), (m_356, s_356, 5, g_356), (m_337, s_337, 5, g_337), (m_340, s_340, 5, g_340), (m_349, s_349, 5, g_349), (m_348, s_348, 5, g_348), (m_330, s_330, 4, g_330), (m_368, s_368, 4, g_368), (m_376, s_376, 4, g_376)]
theorem kn_398 : KnownBin bds_398 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_392
  · exact lb_388
  · exact lb_395
  · exact lb_386
  · exact lb_394
  · exact lb_343
  · exact lb_397
  · exact lb_387
  · exact lb_390
  · exact lb_391
  · exact lb_393
  · exact lb_396
  · exact lb_352
  · exact lb_389
  · exact lb_383
  · exact lb_380
  · exact lb_329
  · exact lb_378
  · exact lb_375
  · exact lb_372
  · exact lb_365
  · exact lb_364
  · exact lb_360
  · exact lb_356
  · exact lb_337
  · exact lb_340
  · exact lb_349
  · exact lb_348
  · exact lb_330
  · exact lb_368
  · exact lb_376
theorem sub_398 : ∀ b ∈ bds_398, m_398 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_398 : ∀ b ∈ bds_398, canon b.1 g_398 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_398 : Nat → Nat × Nat := unpackForestF packedNum_153 10 11
set_option maxRecDepth 10000 in
def l_398 : Nat → Nat → Option Nat := unpackLinksF packedNum_161 packedNum_177 17 6 11 10 7
set_option maxHeartbeats 0 in
theorem rc_398 : dagCheckRootsF m_398 g_398 bds_398 (dagRefF 807 (dagTraceF m_398 s_398 10 f_398) l_398 0) s_398 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_0 : treeBlockF 0 32 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_1 : treeBlockF 32 64 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_2 : treeBlockF 64 96 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_3 : treeBlockF 96 128 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_4 : treeBlockF 128 160 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_5 : treeBlockF 160 192 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_6 : treeBlockF 192 224 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_7 : treeBlockF 224 256 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_8 : treeBlockF 256 288 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_9 : treeBlockF 288 320 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_10 : treeBlockF 320 352 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_11 : treeBlockF 352 384 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_12 : treeBlockF 384 416 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_13 : treeBlockF 416 448 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_14 : treeBlockF 448 480 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_15 : treeBlockF 480 512 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_16 : treeBlockF 512 544 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_17 : treeBlockF 544 576 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_18 : treeBlockF 576 608 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_19 : treeBlockF 608 640 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_20 : treeBlockF 640 672 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_21 : treeBlockF 672 704 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_22 : treeBlockF 704 736 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_23 : treeBlockF 736 768 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_24 : treeBlockF 768 800 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_398_25 : treeBlockF 800 807 (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) = true := by decide +kernel
theorem nj_398_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_398_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_398_1 h1 h2)
theorem nj_398_2 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_1 (fun _ h1 h2 => treeBlockF_at nb_398_2 h1 h2)
theorem nj_398_3 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_2 (fun _ h1 h2 => treeBlockF_at nb_398_3 h1 h2)
theorem nj_398_4 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_3 (fun _ h1 h2 => treeBlockF_at nb_398_4 h1 h2)
theorem nj_398_5 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_4 (fun _ h1 h2 => treeBlockF_at nb_398_5 h1 h2)
theorem nj_398_6 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_5 (fun _ h1 h2 => treeBlockF_at nb_398_6 h1 h2)
theorem nj_398_7 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_6 (fun _ h1 h2 => treeBlockF_at nb_398_7 h1 h2)
theorem nj_398_8 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_7 (fun _ h1 h2 => treeBlockF_at nb_398_8 h1 h2)
theorem nj_398_9 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_8 (fun _ h1 h2 => treeBlockF_at nb_398_9 h1 h2)
theorem nj_398_10 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_9 (fun _ h1 h2 => treeBlockF_at nb_398_10 h1 h2)
theorem nj_398_11 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_10 (fun _ h1 h2 => treeBlockF_at nb_398_11 h1 h2)
theorem nj_398_12 : ∀ k, 0 ≤ k → k < 416 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_11 (fun _ h1 h2 => treeBlockF_at nb_398_12 h1 h2)
theorem nj_398_13 : ∀ k, 0 ≤ k → k < 448 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_12 (fun _ h1 h2 => treeBlockF_at nb_398_13 h1 h2)
theorem nj_398_14 : ∀ k, 0 ≤ k → k < 480 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_13 (fun _ h1 h2 => treeBlockF_at nb_398_14 h1 h2)
theorem nj_398_15 : ∀ k, 0 ≤ k → k < 512 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_14 (fun _ h1 h2 => treeBlockF_at nb_398_15 h1 h2)
theorem nj_398_16 : ∀ k, 0 ≤ k → k < 544 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_15 (fun _ h1 h2 => treeBlockF_at nb_398_16 h1 h2)
theorem nj_398_17 : ∀ k, 0 ≤ k → k < 576 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_16 (fun _ h1 h2 => treeBlockF_at nb_398_17 h1 h2)
theorem nj_398_18 : ∀ k, 0 ≤ k → k < 608 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_17 (fun _ h1 h2 => treeBlockF_at nb_398_18 h1 h2)
theorem nj_398_19 : ∀ k, 0 ≤ k → k < 640 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_18 (fun _ h1 h2 => treeBlockF_at nb_398_19 h1 h2)
theorem nj_398_20 : ∀ k, 0 ≤ k → k < 672 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_19 (fun _ h1 h2 => treeBlockF_at nb_398_20 h1 h2)
theorem nj_398_21 : ∀ k, 0 ≤ k → k < 704 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_20 (fun _ h1 h2 => treeBlockF_at nb_398_21 h1 h2)
theorem nj_398_22 : ∀ k, 0 ≤ k → k < 736 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_21 (fun _ h1 h2 => treeBlockF_at nb_398_22 h1 h2)
theorem nj_398_23 : ∀ k, 0 ≤ k → k < 768 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_22 (fun _ h1 h2 => treeBlockF_at nb_398_23 h1 h2)
theorem nj_398_24 : ∀ k, 0 ≤ k → k < 800 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_23 (fun _ h1 h2 => treeBlockF_at nb_398_24 h1 h2)
theorem nj_398_25 : ∀ k, 0 ≤ k → k < 807 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := block_join nj_398_24 (fun _ h1 h2 => treeBlockF_at nb_398_25 h1 h2)
theorem nc_398 : ∀ k, 0 ≤ k → k < 807 → (dagCheckNodeF m_398 g_398 bds_398 807 (dagTraceF m_398 s_398 10 f_398) l_398) k = true := nj_398_25
theorem lb_398 : LowerBin m_398 s_398 g_398 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_398 sub_398 gl_398 rc_398 nc_398

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_398

def wg : List Gate := [⟨.or, [0, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [10, 16]⟩]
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

end PEqualNP.Outside.L_meta_88073

theorem PEqualNP.Outside.L_meta_88073 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717088 * 2 ^ 32 + 3938492544) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717088 * 2 ^ 32 + 3938492544) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88073.solve
