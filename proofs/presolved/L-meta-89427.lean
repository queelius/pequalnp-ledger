import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_89427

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
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa8808000, 0xe888a000])
set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc20b800f, 0x7086e109, 0xdc29b852, 0x46106c18, 0x51849b08, 0xa3a146c2, 0x29285230, 0x8d25188c, 0xc391869e, 0xa8f4a1e8, 0x6a453489, 0x1e924d24, 0xc8c5518a, 0xba517462, 0x346a6134, 0x4e269a4d, 0x44048753, 0x319a4243, 0x4c8268e9, 0x13369a51, 0x1d])
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1e00b001, 0xfc1781f0, 0x715f09e0, 0x42e45c0b, 0x5e03b17, 0xbd17a0f, 0x17e2fc1f, 0x10460840, 0x21842184, 0xc418630c, 0x8c118228, 0x1c238461, 0x384708e1, 0x708e11c2, 0xe11c2384, 0x8])
set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x417000f, 0xc370827, 0x15371127, 0x1c361a37, 0x25362046, 0x2e362946, 0x3646323a, 0x1c163a4a, 0x41253c46, 0x453d2d35, 0x4f464a46, 0x2016534a, 0x55353c26, 0x594d3545, 0x4e455e35, 0x2415624d, 0x2c354025, 0x6946643d, 0x73466e46, 0x2815774a, 0x34455435, 0x6926784d, 0x72457e35, 0x4825824d, 0x4c455c35, 0x6d25844d, 0x71457d35, 0x8c24894d, 0x8c249034, 0x97489034, 0x9d349a4c, 0x9c348c14, 0x9014a14c, 0xa5349c24, 0xa84ca534, 0xa524])
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22a2aaa, 0x2220aaa])
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc0000, 0xcccc0000])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44440000, 0x44440000])
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0000, 0xc0c0000])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc0000, 0xcc0000])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x444c0000, 0x4440000])
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc209800f, 0xf0836105, 0x9c211841, 0x2f085610, 0xdc21984, 0x43f08761, 0x149c2918, 0x852f0a56, 0x614dc299, 0x9853f0a7, 0x7618dc31, 0x92063f0c, 0x7840d04, 0xa9e15342, 0x404864d0, 0x1292202c, 0xc504894a, 0xf141a282, 0x4c5a80a0, 0x9317202d, 0x147468b, 0x109200c4, 0x48148851, 0x924d240c, 0x64c40927, 0x99390262, 0x1458249c, 0x2516492c, 0xe265c40b, 0xba997502])
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21038001, 0x23623413, 0x4013e13a, 0xa4462422, 0x5a05244, 0x5c15a15a, 0x646225e2, 0x7606e46, 0x7e476476, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x860])
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0xc1b0817, 0x1423101f, 0x1c2b1827, 0x2433202f, 0x2c3b2837, 0x3523303f, 0x3d2b3927, 0x4533412f, 0x4d3b4937, 0x5633513f, 0x5e3b5a37, 0x6524623f, 0x68346410, 0x71346c3c, 0x7934753c, 0x7c247820, 0x8524802c, 0x8c248928, 0x9434902c, 0x9d40983c, 0xa640a14c, 0xae34aa4c, 0xb014ad20, 0xb824b418, 0xc014bc28, 0xc934c418, 0xd040cd3c, 0xda40d44c, 0xe024de4c, 0xe924e428, 0xf040ed28, 0xf940f44c, 0xfd4c])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff000000])
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55000000])
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33000000])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000000])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x17000000])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff0000])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x17770000])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff000000, 0xff000000])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55000000, 0x55000000])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33000000, 0x33000000])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000000, 0xf000000])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x57000000, 0x17000000])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f00000])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x50500000])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x30300000])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf00000])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10700000])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f00000, 0xf0f00000])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50500000, 0x50500000])
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30300000, 0x30300000])
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00000, 0xf00000])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50700000, 0x10700000])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa0000, 0xaaaa0000])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22220000, 0x22220000])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0000, 0xa0a0000])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa0000, 0xaa0000])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22a0000, 0x2220000])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x577f0000, 0x17770000])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1ca4e01f, 0x95632395, 0xd2d594ac, 0x2bae5d5a, 0x7d72])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb8690581, 0x78e3c385, 0xf1e3c])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7149c01f, 0x56391c94, 0xb5659591, 0x51267d69, 0x9625d695, 0x57595554, 0x2b5c9])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f000, 0xf000f000])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005000, 0x50005000])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003000, 0x30003000])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000, 0xf000])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50007000, 0x10005000])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x17005f00])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcc00cc00])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x44004400])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc000c00])
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcc00])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4004c00])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc00, 0xcc00cc00])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44004400, 0x44004400])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c00, 0xc000c00])
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00, 0xcc00])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44004c00, 0x4004c00])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa00, 0xaa00aa00])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22002200, 0x22002200])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a00, 0xa000a00])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00, 0xaa00])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2002a00, 0x2000a00])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x57007f00, 0x17005f00])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x724dc01f, 0x562d1c94, 0x4564d591, 0x5b5d5169, 0x3a5c857])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc49b801f, 0x6368e451, 0x595ab215, 0x3678b4d1, 0xd759aaa1, 0x155526b0, 0x49724aeb, 0x1])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x107050f0])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc0c0c0c0])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x40404040])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc000c0])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc0c0])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4040c0])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c0, 0xc0c0c0c0])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40404040, 0x40404040])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c0, 0xc000c0])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0, 0xc0c0])
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x404040c0, 0x4040c0])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a0, 0xa0a0a0a0])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20202020, 0x20202020])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a0, 0xa000a0])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0, 0xa0a0])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020a0, 0x2000a0])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x507070f0, 0x107050f0])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcccccccc])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4444ccc])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x88888888, 0x88888888])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8080808, 0x8080808])
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x880088, 0x880088])
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8888, 0x8888])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x80888, 0x888])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x444c4ccc, 0x4444ccc])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x728dc01f, 0x562d1ca4, 0x4564d592, 0x5b5d5169, 0x395c897])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc51b801f, 0x6368e491, 0x595ab225, 0x3678b4d1, 0xd759aaa2, 0x255546b0, 0x457252eb, 0x1])
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x17775fff])
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x577f7fff, 0x17775fff])
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6c0003f, 0x82b002, 0x4b0020ec, 0x249c008, 0x1c009370, 0x9570025, 0x70028dc0, 0x295c00a4, 0xc00b4700, 0xc57002d5, 0x40d800, 0x1180103a, 0x104a004, 0x5a004158, 0x44e8010, 0x580114a0, 0x13470049, 0x7004d5c0, 0x60980145, 0x80184600, 0x85600612, 0x616801, 0x91c0195a, 0x1a57006, 0x57006d18, 0x809801c, 0x58020360, 0x205a0081, 0x70085680, 0x895c0223, 0xc0234500, 0x826008d5, 0xa0d802, 0x8dc02846, 0x2a4700a, 0x4700a954, 0xc0c402b, 0x580303b0, 0x316600c5, 0x600c9180, 0xcd180326, 0x80334700, 0x35600cd2, 0xcd5c03, 0xd980335a, 0x336700c, 0x5700cda8, 0xd19c034, 0x4035670, 0x384b00e1, 0x600e5580, 0xe8d40396, 0x403a4700, 0xa5700e93, 0xe99c03, 0x15803b66, 0x3c5700f, 0x6600f168, 0xf19c03c, 0x9c03c6a0, 0x416600f5, 0x50108dc0, 0x99c0424, 0xc0434501])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x466010d9, 0x1159804, 0x91c04a37, 0x4a55012, 0x6d01299c, 0x12d1c04a, 0x9c04b550, 0x4b6d012d, 0xd01319c0, 0x495804c6, 0x80526601, 0x366014d5, 0x1515805, 0x59c05466, 0x5851015, 0x5701616c, 0x16574059, 0x5c05a660, 0x5b5d016d, 0x6016d9c0, 0x759805c6, 0x805d6701, 0x1670175a, 0x185b406, 0xd9c06347, 0x636d018, 0x67019154, 0x191b4064, 0x6c068510, 0x695701a1, 0x701a5740, 0xa97406a5, 0x806b6601, 0xd6601b19, 0x1b59c06, 0x59c06d6a, 0x716d01c, 0x6d01c99c, 0x1d154072, 0xb4074670, 0x796701d1, 0x701e5b40, 0xe9b407a6, 0x407b6701, 0x15601edb, 0x2115c08, 0x95c09156, 0xa237024, 0x450308dc, 0x30d140c2, 0x980cb660, 0xcd660331, 0xd0341980, 0x61980d46, 0x80db6d03, 0x457038d1, 0x3a55c0e, 0x8d80f937, 0x1105603e, 0x44044998, 0x45598113, 0x181156a0, 0x1c55046d, 0x6048d581])
set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa9b41286, 0xc1334504, 0x95704cd5, 0x5049c13, 0x11814235, 0x15a66056, 0x66056d50, 0x571a815c, 0x54163450, 0x6b56058d, 0xd05c1981, 0xed1c1726, 0x41814705, 0x92706055, 0x6255418, 0x99019046, 0x19356064, 0x5a065158, 0x66158194, 0x1419a640, 0x9b5d066d, 0x6068d1c1, 0xe1981b85, 0x81ba6606, 0xc5606ed5, 0x6f1981b, 0x5981c136, 0x1c236070, 0x3a0708dc, 0x709981c2, 0xa81c2670, 0xc3450709, 0x6070d9c1, 0x15981c46, 0x1c93607, 0xa3607255, 0x728dc1c, 0x9181ca3a, 0x1ca47072, 0x47072928, 0x72d541cb, 0x9c1cb670, 0xcc6d0731, 0x70749581, 0x49681d25, 0xc1d26607, 0x26a07499, 0x74d581d, 0x1981d366, 0x1d567075, 0x370768d8, 0x768e81da, 0x1c1da460, 0xda4a0769, 0x7076d1c1, 0x6db41db6, 0xc1dc5507, 0x4307719, 0x7812c1e, 0x1581e366, 0x1e457079, 0x5b079168, 0x791981e4, 0xa81e4670])
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe46b0791, 0x607959c1, 0xadd81eb6, 0x81ec7607, 0xd6a07b59, 0x7b5d81e, 0x9581ed7a, 0x1f26607c, 0x5307d59c, 0x7e16c1f8, 0x741fb570, 0xfb5f07ed, 0x607ed9c1, 0xf5981fc6, 0x81fd6707, 0xd6b07f5a, 0x80dd81f, 0x5d82046d, 0x20676081, 0x460819e8, 0x8299820a, 0x8020c670, 0x10620841, 0x7084d1c2, 0x4db42136, 0xc2136f08, 0x46d08519, 0x851bc21, 0x1c821870, 0x21c7d086, 0x460875f4, 0x88958222, 0x98224570, 0x2b6a08ad, 0x608adb42, 0xb5d822c7, 0x822e7608, 0x27608b9e, 0x8cdd823, 0xdf42337a, 0x2356508c, 0x7608d5f4, 0x8edd8239, 0xf423b7a0, 0x3c7d08ed, 0x60920d82, 0x29982486, 0x424b4509, 0xd66092d5, 0x9449424, 0x4f425137, 0x25145094, 0x6609459c, 0x94d98252, 0xa8253670, 0x5466094d, 0x50955982, 0x64dc2592, 0xc2593d09, 0x95509651, 0x9659c25, 0xd1825a54, 0x25b47096, 0x67096d28])
set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x971b425c, 0x98262560, 0x63560989, 0xa098d5c2, 0x8d982635, 0x82636709, 0x466098da, 0x9959c26, 0xdd826a76, 0x26c6609a, 0x6609b1d8, 0x9b5a826d, 0xe826d760, 0x735609b5, 0x609cd982, 0xd59c2746, 0x827a7609, 0xc6609edd, 0x9f1a827, 0x1d827c6d, 0x27c7a09f, 0x7609f5d8, 0x9f9e827e, 0x58283760, 0x845a0a11, 0xa0a11d82, 0x11f42847, 0x4285650a, 0xa670a15f, 0xa29b428, 0xd1c28b46, 0x28b4a0a2, 0x670a3154, 0xa414c28c, 0x5c2905b0, 0x925d0a49, 0x60a497c2, 0x55982946, 0x8295670a, 0x56b0a55a, 0xa69b429, 0x5d829c76, 0x29e760a7, 0x350a79e8, 0xa8d982a2, 0x882a8600, 0xaa670aa1, 0xf0aa9b42, 0xb19c2aa6, 0xc2ac6d0a, 0x700ab1b, 0xac1c82b, 0x5f42b27d, 0x2ba350ad, 0x760aed58, 0xb09f42c1, 0xe82c4760, 0xc47d0b11, 0x50b249c2, 0x25542c93, 0x42c9670b, 0xa350b25b, 0xb29542c, 0x9b42ca67])
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2d2540b2, 0x540b49d8, 0xb4dd82d3, 0xd82d4540, 0xd5760b51, 0xb0b59d82, 0x69982d85, 0x42db570b, 0xb670b6d7, 0xb71982d, 0x59c2dd66, 0x2dd6a0b7, 0x450b85d8, 0xb8df42e3, 0xd82e4640, 0xe5640b91, 0xb0b95d82, 0xa95c2e85, 0x82ea5d0b, 0xc660bad9, 0xbb5982e, 0x5a82ed67, 0x2f1760bb, 0x640bc9f4, 0xbd1d82f4, 0xd82f5640, 0xfa670bd5, 0x70be9b42, 0xedb42fb6, 0x4302670b, 0x26f0c09b, 0xc0d9c30, 0xdbc3036d, 0x30a560c0, 0x760c2990, 0xc2d5830a, 0xd830b640, 0xc560c2d, 0x60c31903, 0x35f430c7, 0x311560c, 0x35d0c499, 0xc4d9431, 0x1d83137d, 0x315750c5, 0x7a0c55d8, 0xc55f4315, 0x5c31b470, 0x1b670c6d, 0x70c6db43, 0x717431c5, 0x31c670c, 0x720c81c, 0xc8d5432, 0xdf432365, 0x324650c8, 0x470c91f4, 0xcad5432b, 0x5832c550, 0x325d0cc5, 0x60ccd903, 0xd5d43347, 0x8335760c, 0x57d0cd5e])
set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xce99c33, 0x15c33a6d, 0x33c5d0cf, 0x700cf19c, 0xd01c8340, 0x943427d0, 0x447d0d11, 0x50d29543, 0x49f434c5, 0x43537d0d, 0xb550d695, 0xd816c35, 0x57436157, 0x362660d8, 0x660d8d98, 0xd9598364, 0xa8365670, 0x69670d95, 0x60da5b43, 0xad1836a4, 0xc36c550d, 0xc6d0db19, 0xdc16c36, 0x57437157, 0x373660dc, 0x660dd198, 0xdd59c375, 0x9c3756a0, 0x796d0de5, 0x50ded183, 0xf19c37c5, 0xc37c6d0d, 0x5b0e014, 0xe055c38, 0x57c3815d, 0x384660e0, 0x670e1598, 0xe15a8385, 0x9c3856b0, 0x896d0e25, 0x50e25bc3, 0x319c38c5, 0xc38c6d0e, 0x17d0e31b, 0xe49d839, 0x1d839376, 0x3a0260e5, 0x650e8118, 0xe91943a2, 0x543aa760, 0xab6d0ead, 0x60eb1d83, 0xb9e83ad7, 0x43b2660e, 0x3670ecd5, 0xed1983b, 0x59c3b566, 0x3ba470ee, 0x670ee934, 0xee9b43ba, 0xb43bb540, 0xc3760f05, 0x60f11d83, 0x19d83c57])
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x43c67a0f, 0xc660f251, 0xf35983c, 0x9d83d17d, 0x3d4640f4, 0x7a0f55d8, 0xf55f43d5, 0xb43d9670, 0xdb670f65, 0x20f81803, 0x859c3e06, 0xc3e16d0f, 0x3670f85b, 0xf8db43e, 0x1c03e36f, 0x3e8720fa, 0x7d0fa5f4, 0xfc5143eb, 0xc03f3450, 0xf8720fe1, 0xd0fed943, 0xf1543fb7, 0x43fc650f, 0x3470ff1f, 0x100d9440, 0x57440465, 0x40a56102, 0x64102dd8, 0x35d440c, 0xe840d761, 0xd7d1035, 0x51045f44, 0x51944145, 0x44147d10, 0xc5510655, 0x10719441, 0x5b442167, 0x42367108, 0x7210a1c0, 0xa5f4428, 0x5442b7d1, 0x335510c5, 0x61100984, 0x9944403, 0x44436511, 0xa6d11295, 0x112dd844, 0x5d844c76, 0x44e7a113, 0x66114954, 0x15198453, 0xb4455661, 0x5b761165, 0x61171d84, 0x79e845d7, 0x84615511, 0x466118d9, 0x11959846, 0x99c46967, 0x46a6d11a, 0x6711ad50, 0x1c5b4471, 0x80472671, 0x786211e1])
set_option maxRecDepth 10000 in
def packedNum_160 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd11e59c4, 0xe5bc4796, 0x447a6711, 0xa6f11e9b, 0x1201c047, 0x5f448072, 0x4827d120, 0x45122514, 0x241c048a, 0x94490721, 0x927d1249, 0x51251544, 0x51f44946, 0x449a6512, 0x17d12719, 0x1291544a, 0x1f44a465, 0x4a965129, 0x6512b154, 0x2c59c4ac, 0x9c4b16d1, 0xb87012c9, 0xd12e1c84, 0xe9f44b97, 0x44c15512, 0xa6513095, 0x1329f44c, 0xdf44cb65, 0x4d265132, 0x70134d94, 0x361c84d8, 0x944d97d1, 0xdb7d136d, 0x51385944, 0xa1c04e36, 0x44e87213, 0xa7d13a5f, 0x13c5944e, 0xd144f265, 0x5026c13e, 0x6c142514, 0x48950513, 0x50523541, 0x2b5d1491, 0x614c9745, 0xe5b05735, 0x58a3415, 0x23416316, 0x16ad585a, 0xd505ab5a, 0x5d25d170, 0x6c17ad58, 0x809105f1, 0x10603581, 0x23561869, 0x4188d686, 0x297463b5, 0x6696419, 0x96419a97, 0x19ed2067, 0xd1869246, 0x6934a1a4, 0x4d1ae8d4, 0xb69106ba])
set_option maxRecDepth 10000 in
def packedNum_161 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x506db441, 0xe3541b85, 0xa1c25986, 0x29107096, 0x870a661c, 0xc661c2d9, 0x1c359870, 0x4a871126, 0x712351c4, 0x541c49b4, 0xc4d98713, 0x98714541, 0x1b491c69, 0xa1c6d987, 0x719871b6, 0x71d661c, 0x9661c916, 0x1cb19872, 0x18872d66, 0x732351cc, 0x6e1cc9b4, 0xce1c0733, 0xd873c7c1, 0x43451d04, 0x61d2d987, 0x359874c6, 0x74d6a1d, 0x5641d519, 0x1d6db475, 0x5187616e, 0x7694a1da, 0x541da918, 0xda99876a, 0xb476b541, 0x71261db1, 0xa1dc49c7, 0xc4d87712, 0x8771371d, 0x2371dc4e, 0x1dc91c77, 0x97477257, 0x773471dc, 0x571dcd34, 0xde950773, 0x2877b461, 0x7b591ded, 0x41df1b47, 0x11a07836, 0x4789461e, 0x24d1e31b, 0x1e495479, 0x5a079459, 0x7a1361e7, 0x641e8d54, 0xec5987ab, 0xc07b45d1, 0xb97c1ee1, 0xe1f05f07, 0x49987d25, 0x87d3661f, 0x5661f519, 0x1f55a87d, 0x9987db6c, 0x7e3661f8])
set_option maxRecDepth 10000 in
def packedNum_162 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x621f9198, 0xfa9187e8, 0xb47ea6e1, 0xf0701fb1, 0x61fcdf07, 0xed587fa5, 0x8803661f, 0x56620119, 0x2015a880, 0x1b480c55, 0x8116e203, 0x46205154, 0x8d28823, 0x54823592, 0x2c682091, 0x520c9188, 0xe9348345, 0x83a6d20, 0xc5920ed5, 0x21119083, 0x8d884568, 0x84b6d212, 0x7c215190, 0x19194859, 0xc0869662, 0x717c21c1, 0x42200908, 0x1908803, 0x888b4622, 0xb59222d2, 0x22315488, 0x9788915e, 0x8935e224, 0x66225178, 0x25598894, 0xb08956a2, 0x9a6c2265, 0x6226db08, 0x8da88a36, 0x88b06222, 0x26e22c5b, 0x22cdb88b, 0x1b08b462, 0x8b46d22d, 0x6e22d1b8, 0x2e1c08b5, 0xf08b97c2, 0xbb7c22e9, 0x622f5f08, 0x71608c35, 0x8e07023, 0x16c2391a, 0x23c9b08f, 0x9f09017c, 0x9057c240, 0x66245198, 0x455a8915, 0xf091c6d2, 0x30242491, 0x424c0d09, 0xe5b09304, 0x893a6c24, 0x46a25119, 0x25159894])
set_option maxRecDepth 10000 in
def packedNum_163 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x16495464, 0x96062257, 0x6e2585b8, 0x58d88962, 0xb49636c2, 0x636e258d, 0xe2591b89, 0xa1c09656, 0x9697c25, 0xb7c25a9f, 0x25b1f096, 0x1c097345, 0x98568260, 0x7c2665f0, 0x671f099a, 0x989ab662, 0xac6a26b1, 0xc26cdb49, 0x2d949bd7, 0x49cb6d27, 0xc6d27319, 0x2755f09c, 0x5f09d870, 0x9da7c276, 0x552771f0, 0x7c1c09e4, 0xf09f17c2, 0xf37c27c9, 0x627ed549, 0xb168a2c5, 0xa335d28, 0x46c290db, 0x292910a4, 0x990a4a54, 0xa5164292, 0x64294990, 0x9adf0a5c, 0xf0a73542, 0x847c2a0d, 0x42a15f0a, 0x2990a8a4, 0xa8a742a, 0x2742a45d, 0x2a8990a9, 0xdf0aa364, 0xab47c2ac, 0x542ad5f0, 0xae990aba, 0xd0aba742, 0xc2742b05, 0x42b25d0a, 0x4910acb7, 0xad9542b, 0x1442b715, 0x2c0598b0, 0x9a8b0266, 0xb03662c0, 0x662c1198, 0xc3160b05, 0x98b12662, 0x14662c4d, 0x62c5598b, 0x6998b196, 0x8b1b662c])
set_option maxRecDepth 10000 in
def packedNum_164 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc662c6da, 0x2c7598b1, 0x190b1d6a, 0xb25642c9, 0x542ca5b4, 0xcad98b2b, 0x88b2c542, 0x316d2cc1, 0x2ccdb8b, 0xf1f0b387, 0x4b41252c, 0x26e2d25b, 0x2d6518b5, 0x598b5954, 0xb5a462d6, 0x542d6928, 0xd71b4b5b, 0x90b61642, 0x64682d89, 0x42da918b, 0xb1b4b6b5, 0xb71642d, 0xa662dc99, 0x2ded18b7, 0x174b7b4a, 0xb80702df, 0x7c2e0950, 0xe255cb82, 0xd8b895d2, 0x8a372e28, 0x72e28e8b, 0x2d34b8b4, 0x4b8b572e, 0x4592e453, 0x2e75a0b9, 0x9f0ba125, 0xbba662ea, 0x662ee9a8, 0xef198bbb, 0xa8bbd662, 0xc2462ef5, 0x52f0928b, 0x11b4bc45, 0x8bca5e2f, 0xc662f2d9, 0x2f3598bc, 0x9b0bcd6a, 0xbdb662f4, 0x622f7198, 0xf89b8be0, 0xc0be46d2, 0xea7c2fa1, 0xe2fcd58b, 0xf154bf96, 0xc14682f, 0x7030716, 0x3091a0c2, 0xdb0c296c, 0xc397c30a, 0x7c30edf0, 0x12d98c3d, 0x98c4c663, 0x4d6a3135, 0x53151b4c])
set_option maxRecDepth 10000 in
def packedNum_165 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x89f0c5c5, 0xc6c6431, 0xa6c31d19, 0x31f1b0c7, 0xd50c8234, 0xc8954320, 0x7c322d50, 0x26d90c95, 0x50cac7c3, 0xc46432d1, 0x43315e0c, 0x2dd0cca3, 0xccd7c33, 0x47c3349f, 0x3355f0cd, 0xd90cda34, 0xce164336, 0x64338d90, 0x3d190cf3, 0x18cf97c3, 0x34a340d, 0xd341154d, 0x2d50d0a4, 0xd0c5934, 0x56834519, 0x3468d4d1, 0x1c0d2166, 0xd297c34a, 0x3434e090, 0x4e110d38, 0xb0d416c3, 0x4c66350d, 0x9353598d, 0x8188d5c5, 0x8d616e35, 0x26c35898, 0x3589b4d6, 0xdb8d626e, 0xd646e358, 0x703595b8, 0x5a5f0d68, 0xf0d6a7c3, 0x6c7c35ad, 0x35c914d, 0x35a0d887, 0xd997c36, 0xb7c3669f, 0x36ada8d9, 0x994db26d, 0xdc26d370, 0x6d371194, 0x721c0dc4, 0xf0dc97c3, 0xcc7c372d, 0x375194d, 0x85f0de07, 0xde27c37, 0xa55378df, 0x386d68de, 0x5d0e225d, 0xe347438c, 0x7c38e9f0, 0x8f5f0e3c, 0x90e43543])
set_option maxRecDepth 10000 in
def packedNum_166 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4374390d, 0x43925d0e, 0x4510e4b7, 0xe516439, 0x26439491, 0x394d10e5, 0x550e5364, 0xe5a4d396, 0x6d396954, 0x988d4e5a, 0x98e626d3, 0x6870398d, 0x539adf0e, 0xc954e723, 0xe794d39, 0x16d39e95, 0x3a0d98e8, 0xdf0e8870, 0xe91553a2, 0x663a6998, 0xa7198e9b, 0xa8e9d663, 0xa2443a75, 0x43a8d10e, 0x9590ea46, 0x8eab663a, 0xd663ab19, 0x3ab5a8ea, 0x190eb344, 0xeb5643ad, 0x663ae578, 0xaf598ebc, 0x90ebd6a3, 0xc5643b11, 0xc3b15f0e, 0x6090ed47, 0x4ee1663b, 0x26d3b893, 0x3b8d50ee, 0x198ee96c, 0xef5663bd, 0x6e3bf190, 0xc2188f02, 0xb4f096e3, 0x10703c2d, 0x53c45f0f, 0x81c0f1b4, 0xf23543c, 0xc643c8d9, 0x3cc590f2, 0x1d0f3464, 0xf35643cd, 0x703cd5d0, 0xd29b8f40, 0xf0f527c3, 0x557c3d4d, 0xc3d6090f, 0xad98f616, 0x8f6c663d, 0x1663db59, 0x3dc9b4f7, 0xdb8f7354, 0xf80623de, 0x6d3e05b8])
set_option maxRecDepth 10000 in
def packedNum_167 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe21c0f82, 0x14f897c3, 0x98703e49, 0x43e6d50f, 0x85d0f9b6, 0xfa4643e, 0x5643e91d, 0x3e95d0fa, 0xdb8fb070, 0xfc27c3ee, 0x7c3f0df0, 0xf21c0fc5, 0x94fc97c3, 0xd8703f4d, 0x53f65f0f, 0xa1c0fe26, 0xfe97c3f, 0xc7c3fadf, 0x3fb5f0fe, 0x1c0ff365, 0x17c400, 0x7c4009f1, 0x15f1004, 0x9100a654, 0x1b644069, 0x64089190, 0x8d190225, 0x10245d40, 0xa5440a1c, 0x40a99102, 0xd1903364, 0x3c5d40e, 0x784101c1, 0x145b904d, 0xf10545d4, 0x5c7c4165, 0x44175f10, 0x8d910626, 0x10646441, 0x24d41a59, 0x41c9b507, 0x51107356, 0x7b7c41e, 0x6441f1d1, 0x2359108c, 0xf109a7c4, 0x9c7c426d, 0xc4285f10, 0x95f10a37, 0x10a94442, 0x26442b19, 0x42d1910b, 0x9f10c070, 0xc97c430, 0x7c4351b5, 0x3a1c10da, 0x550e97c4, 0xf36543cd, 0xc43d1950, 0x21c11036, 0x112a5c44, 0xd6444b19, 0x44c18912, 0xdb51346d])
set_option maxRecDepth 10000 in
def packedNum_168 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1426444e, 0x64452551, 0x535d114b, 0x591526d4, 0x627c454d, 0xc458df11, 0xa5f11647, 0x116a7c45, 0x14445b5f, 0x45d19117, 0x19117b64, 0x1817c45f, 0x7c463175, 0x681c1193, 0x951a17c4, 0xd05246b1, 0xd4751751, 0xcd751da6, 0x11fa5d47, 0xa6c4800d, 0x48499920, 0x19921366, 0x21566485, 0x544865b5, 0x88d5121b, 0xb52236e4, 0x2a6648a5, 0xd48c1892, 0xc9b92316, 0x12387048, 0x14548e9f, 0x4921c124, 0x91924a7c, 0x25465494, 0x54496535, 0x9853525b, 0x65263544, 0x696d4991, 0x49a9992, 0xc9f12707, 0x12795549, 0xa6c4a00d, 0x4a4d9928, 0x59929466, 0x29b544a5, 0x6d4a6db9, 0xa89992a1, 0xb52a8624, 0xaa6e4aa5, 0xc4ac1c12, 0xe5152b27, 0x12c0704a, 0xc654b09f, 0x4b45352c, 0x1652d354, 0x2d96d4b5, 0x704b6999, 0xb89f12e0, 0x912e9554, 0xf8344be0, 0x44be1112, 0x9b12f85, 0x13036c4c, 0xc664c11b])
set_option maxRecDepth 10000 in
def packedNum_169 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4c359930, 0x1653196d, 0x320624c7, 0x6c4c8589, 0xc85b5321, 0xb93216e4, 0x236e4c89, 0xe4c91b93, 0xa1c13256, 0x13297c4c, 0xb7c4ca9f, 0x4cb1f132, 0x1c133145, 0x3427c4d0, 0x7c4d0df1, 0xd15f1344, 0xb534c654, 0x5c5e4d65, 0xc4d81c13, 0x89f13617, 0x13637c4d, 0x9554d95f, 0x4de9d136, 0x1d137b74, 0x380704df, 0x704e0991, 0xe45f1388, 0xf13947c4, 0xbb644e55, 0x84ef5a13, 0x61c13d56, 0x53dd684f, 0xa6d4fa91, 0x4fad513e, 0x1993f366, 0x3f5664fd, 0x7c4fd5a9, 0xff1913f9, 0xc140b6d4, 0x13545041, 0x4504df14, 0x75a141b6, 0x14213550, 0xb5450915, 0x50adf142, 0x55d43364, 0x4395d50e, 0x6450e95d, 0x155a144b, 0xa1458705, 0x617c5175, 0xc5189f14, 0xd1a94647, 0x54756651, 0x16d51e5b, 0x5229d148, 0xd5148d74, 0x4996d524, 0x7c5285f1, 0x295f14a3, 0x914ab445, 0xac7452b1, 0x452c9914, 0xe9f14b46])
set_option maxRecDepth 10000 in
def packedNum_170 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x14c87052, 0x9655329f, 0x5365b54d, 0xdb54db65, 0x4e070536, 0x7c5389f1, 0x391f14e3, 0xc14eb655, 0xf97c53e1, 0xc53e9f14, 0x5954fc7, 0x55334d54, 0x36554e53, 0x55115554, 0x1b154465, 0x56870559, 0x7455e571, 0x5f5d157b, 0x895846d5, 0x8b6d5621, 0x45649515, 0x55d15946, 0x159b6456, 0x96d568d5, 0x56c5f15a, 0x1f15b37c, 0x5b97c56d, 0x7c56e9f1, 0x709115bd, 0x915c4645, 0xcc64572d, 0x5771b15, 0xd1755e07, 0x55f96d57, 0xa7c5805b, 0x5861c160, 0x14961a7c, 0x6435d590, 0x64592575, 0xa15a1683, 0xc168d685, 0x95685a41, 0x65a8d996, 0x95a96a46, 0x16aa6d5a, 0xa6d5aad5, 0x5b2d916b, 0x5a16cd68, 0x6d8705b5, 0x665b75a1, 0xbb1996eb, 0x516ed6a5, 0xf96d5bcd, 0x5c05b56, 0x2d517087, 0x170b7c5c, 0x37c5c4d5, 0x5c6d5171, 0x57572157, 0x722575c8, 0x705cadf1, 0xcedf1738, 0xb5749655, 0x4a655d25])
set_option maxRecDepth 10000 in
def packedNum_171 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5d29b57, 0x49f17507, 0x17537c5d, 0xa655d51f, 0x5da1c175, 0xdf17697c, 0x76c7c5da, 0x4d5dc595, 0xea5357a2, 0x557b2655, 0xb4655ed1, 0x5f51b17, 0xb1b57d87, 0x57f0625f, 0x46c5fc9b, 0x6021c180, 0x5b581c6d, 0x8296d608, 0x7060cdf1, 0x10df1840, 0x75868526, 0x715d61a9, 0x61e1c18, 0x6db58887, 0x58a26d62, 0x7062ad9, 0x634db58c, 0x5b58d862, 0x9026d636, 0x6d642189, 0x44571909, 0x719225c6, 0x6a486565, 0x86685719, 0xa5319b24, 0x19fa3867, 0xa446944d, 0x698959a5, 0x159a6356, 0xa645a699, 0x5469ad51, 0x9cd51a6c, 0x51a74546, 0x8c546a2d, 0x46a4d51a, 0x6d51a945, 0x1aa3646a, 0x606a919, 0x6b0d51ab, 0xdb1ac454, 0xb136c6c0, 0x546d4d51, 0xe4951b91, 0x51b9a546, 0xa2546e6d, 0x6ead35b, 0xed35bb06, 0x9bca366e, 0xb4d6f28e, 0x6f64d9bc, 0x4f5bdb4d, 0xbe15d6f8, 0x5d6fc499, 0x181bf2])
set_option maxRecDepth 10000 in
def packedNum_172 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x81c135d7, 0x323670a1, 0xd70c8e9c, 0x6951c334, 0x1ce35472, 0xc6c73ad5, 0x74a9b1d1, 0xd51d6b54, 0xdd35476a, 0x64779151, 0x9ad51deb, 0xb1eb16c7, 0xb36c7ac9, 0xc7ad1b1e, 0xb1b1ee96, 0x1ef3607b, 0x3607bed8, 0x8069b1f0, 0x98201b6c, 0x2a60808, 0x6c80d1b2, 0x391b20e1, 0xb20f26c8, 0x795683cd, 0x689e56a2, 0xed5a27a5, 0xa27c5689, 0x35489f16, 0x8a115228, 0x15229b54, 0x2c3548a7, 0x6c8b1152, 0xb6d522c9, 0x522e3548, 0x24548c8d, 0xc8cc1823, 0x9523436, 0xa389368e, 0xb4d8e24e, 0x8e418238, 0xd5239a54, 0x3ab4d8e8, 0x4d8f4952, 0x24923db, 0xda41a549, 0x3a3a90e8, 0xd90ed364, 0x44964413, 0x24686091, 0xb5492ad5, 0x9351b24c, 0x9b24f354, 0x5b35494a, 0x549b0d52, 0xd89b26db, 0x827636c9, 0x736c9da5, 0xc9dd1b27, 0x51b28116, 0x28226ca0, 0x154a08db, 0xa389528e, 0x8d28e934, 0x8f254a3a])
set_option maxRecDepth 10000 in
def packedNum_173 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3da3e8d2, 0x44576911, 0x8291a6ca, 0x594ca501, 0xda5a9529, 0x1829715, 0x29a354a6, 0xb54a6ad5, 0xa74d529c, 0xd529eb54, 0xa6860a82, 0x64a9d152, 0xac5b2a7b, 0x92ae354a, 0xf060ab8d, 0xad8d52a, 0xd52b786, 0x2b996cae, 0xb64af2d5, 0xaf6182bc, 0x952cd860, 0xcf264b3c, 0x34b40182, 0xa8952d79, 0x52f816cb, 0x8b54be0d, 0xdbea576f, 0x2182fb15, 0x2fd26cbf, 0x354c0453, 0xc0a57702, 0x57703354, 0x5060c0e, 0x5dc20d53, 0x2c183099, 0x530ba6cc, 0x95dc40d, 0xcc481831, 0x71b31996, 0x31a26cc6, 0x46cc68db, 0xca69931a, 0xd532a060, 0x2fb64cbc, 0x54cc2d53, 0xdb153343, 0x773715dc, 0xa060ce25, 0xcd1e9b33, 0x25b347b6, 0x348c6cd2, 0x354d54d5, 0xd9ad5365, 0x5776ab54, 0x6db54db0, 0x60dc0577, 0xce9b3718, 0xb373b6cd, 0x4c6cdd25, 0x4e409137, 0x3b5a4])
set_option maxRecDepth 10000 in
def packedNum_174 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_152, packedNum_153, packedNum_154, packedNum_155, packedNum_156, packedNum_157, packedNum_158, packedNum_159, packedNum_160, packedNum_161, packedNum_162, packedNum_163, packedNum_164, packedNum_165, packedNum_166, packedNum_167, packedNum_168, packedNum_169, packedNum_170, packedNum_171, packedNum_172, packedNum_173])
set_option maxRecDepth 10000 in
def packedNum_175 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb80001, 0xdb001ec0, 0xb004ec00, 0x407f5019, 0xd3102a5, 0x17103d44, 0x3104e541, 0x10615416, 0x74441af, 0x7d801f22, 0xe801f620, 0x1fa107, 0x1fc007f, 0x1fc507f0, 0x10608194, 0x82087182, 0x8b0422, 0x8b8822e, 0x8c802320, 0xf9423260, 0x98248508, 0x425e2094, 0x26420988, 0x68009a00, 0x4509a182, 0x609f9427, 0xa504288, 0xa6882962, 0xa9829e60, 0x142b650a, 0x82ca00b0, 0x2d6f0b29, 0x10f0bd38, 0xb00cbb83, 0x70daac34, 0xe3c0380, 0xf11c3aeb, 0xb283d2d0, 0xbc40050f, 0x84292102, 0x47001134, 0x7cf11c18, 0x6f126b84, 0x71352c4b, 0x13e3c4ea, 0x4eb85172, 0xdac55701, 0xb458c715, 0x45b4a166, 0x5d321721, 0x11317db4, 0x5218dbc6, 0x219e3c65, 0x1aeb4697, 0xbcc86d4f, 0xeb871721, 0x90756c1c, 0x877721db, 0x7b6c1e6b, 0xd6c1f390, 0xcf1fb9c7, 0xf206b47f, 0x214b4834, 0x233c86d0])
set_option maxRecDepth 10000 in
def packedNum_176 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3808ab22, 0xac8ce623, 0x88f07236, 0x91ab23fb, 0x3f224c1c, 0xed258b89, 0x52662897, 0x26db09ac, 0x75c89ce4, 0x49c9fac2, 0x30a20e28, 0xa54428f, 0xa5c62970, 0x7e729a2c, 0x272a32ca, 0xe2ac38aa, 0x2ba34acc, 0xc594b02a, 0xe10b20c2, 0x1cb40c2c, 0xb66e2d6, 0xb9a42e0b, 0xba72e8b0, 0x42f230b, 0x42fa30be, 0x30204c00, 0x384c0a2, 0x500c1023, 0x90c14330, 0x4c224306, 0xc2c130a8, 0x30030b84, 0x4030c08c, 0x130d08c3, 0x30e88c38, 0xf88c3e0, 0x100c4213, 0x90c44131, 0x8c4e1311, 0xc5433140, 0x5c431684, 0x4231900c, 0x231a04c6, 0x31b80c6a, 0x1c84c6e2, 0xd04c7403, 0x84c76431, 0xcc80231f, 0xc8a13210, 0x94032310, 0x8032508c, 0x132608c9, 0x32788c9c, 0x2900ca21, 0xb04ca443, 0x8cae132, 0xcb4032c, 0xcbc132d1, 0xc2332f88, 0xc233208c, 0x133404cc, 0x33504cd2, 0x3624cd61, 0xea0cea83])
set_option maxRecDepth 10000 in
def packedNum_177 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x14d0a133, 0x8d166343, 0xd2633488, 0x3c834b20, 0xa73531cd, 0xf35a20d5, 0x3659cd78, 0x6a90da43, 0xf88db263, 0x94dc2436, 0xdd4a372, 0xdf0237a1, 0xfe837d14, 0x538384d, 0x238698e1, 0x38a8ce26, 0x901ce308, 0x720e4e73, 0x8e6c639, 0xce7c439e, 0xe9233a11, 0xa053a610, 0xe53aa88e, 0x43ae28ea, 0x3b500ecc, 0xb718ed44, 0xf10ee8a3, 0x8f0463b, 0x8f14b3c4, 0xf3643ca9, 0x4673cf90, 0x833d508f, 0x23d784f5, 0x3d908f60, 0xdb8cf683, 0xf8cf7453, 0xf8463d, 0xf9043e4, 0xfa063e61, 0xb073eb08, 0xab3ef98f, 0x43f818fc, 0x3fd10fec, 0x88ffc3, 0x20d00614, 0x1500e340, 0x901e3405, 0x3004091, 0x3c440c19, 0x244111d0, 0x74168d05, 0x41b91060, 0x1f110763, 0x10908404, 0xd088242, 0xd0923423, 0x9e24260, 0xa834288d, 0x8542b950, 0x3430910b, 0x434050ca, 0x360d0d23, 0x91d0de34, 0x850f2443])
set_option maxRecDepth 10000 in
def packedNum_178 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd0fc343e, 0x10834408, 0x16244391, 0xe1446891, 0x14480511, 0x44905122, 0x4e051269, 0x12113a54, 0x21154845, 0x91746459, 0x18434600, 0x9874629d, 0x63469a11, 0x546f111b, 0x473a91c4, 0x7abd1e24, 0x50920864, 0x9218448, 0x12245488, 0x23e748ba, 0x5c149321, 0x86497952, 0x349d0926, 0x49f9d278, 0xa70528c8, 0x88929e24, 0x92a634a, 0xd2b024ab, 0x2ba34ad0, 0xca34b015, 0x864b4112, 0x54b9152d, 0x4be092ee, 0xc08d2fc3, 0x40d30844, 0x1131654c, 0x532834c8, 0x33074cb8, 0x4a34cf99, 0x634d40d3, 0x44d71d35, 0x4dc8936a, 0xe01d3765, 0x51138e34, 0x1139ca4e, 0x13b804ec, 0x3c044ee1, 0xd424f219, 0x4b4f6193, 0x44fe993e, 0x50391406, 0x68d4162, 0x88d42015, 0x95428350, 0x1438350b, 0x43e650f8, 0x5845129d, 0x675180d4, 0x351d1146, 0x5209147c, 0x228948a0, 0x48d48e25, 0x85498352, 0xd4a04527])
set_option maxRecDepth 10000 in
def packedNum_179 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4ae352a0, 0xbac52d0d, 0x85349d4, 0x253c094e, 0x53e1d4f4, 0x45895068, 0x7a551a25, 0x25530c54, 0x155ac552, 0x582d55ca, 0xb4d56731, 0x8573855, 0x5578055d, 0x57b215e2, 0x82995fc7, 0x68d61625, 0x21620458, 0x1638958a, 0x65a4592a, 0x723598a1, 0xa159e056, 0x859f1567, 0x5a59d686, 0xac096a46, 0xe916b435, 0x216c295a, 0x16e445b5, 0x6fc35bb2, 0x625c089, 0xe25c2897, 0x35c49970, 0x5c91171e, 0xce0d72c6, 0x1a173e45, 0x9175685d, 0x176e85d9, 0x78e45dfa, 0xa485e59d, 0xa95ed0d7, 0xa5f3057b, 0x5f8997ce, 0xff117ee7, 0x18d80415, 0x8d80c360, 0xd8183604, 0x82c46079, 0x3a560d0d, 0xa56110d8, 0x66151184, 0x61a0185c, 0x1c158684, 0xd87a36, 0x91886262, 0xd8924622, 0x8a016268, 0xaea62899, 0x43630858, 0x36328d8c, 0x6358d8d0, 0x38958dc3, 0xc958ec36, 0x198fc463, 0xd9100641, 0x91636440])
set_option maxRecDepth 10000 in
def packedNum_180 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20464709, 0xe364a0d9, 0x364d0d92, 0x6500d93a, 0x52059461, 0x51d94a56, 0x21962765, 0x9980665c, 0x99036630, 0x9a266589, 0xc66679d9, 0x266e219a, 0x673099c8, 0x74859d01, 0x79d9d456, 0x199ec867, 0xda08267f, 0xa1226830, 0x1a668589, 0x62689a1a, 0x68e89a3, 0x68f91a3e, 0x9399a464, 0x79da5a26, 0x99a6cb69, 0x1a8e46a0, 0xa9e66a59, 0xb046aa8d, 0x866ae21a, 0x46b50dac, 0x6b8a5ada, 0xbf11af44, 0x289b0436, 0x85b0e26c, 0xdb1416c4, 0xb1c26c58, 0x2426c809, 0xe36ca0db, 0x56cd11b2, 0x6d199b3c, 0xd68db524, 0xa09b6046, 0x9b6c46d, 0xdb7856dd, 0xba026e0b, 0xa636e905, 0x236eb0db, 0x56ee0dbb, 0x6f20dbbe, 0xf591bce4, 0x829bde16, 0x8dbf436f, 0x9c0036fe, 0xc0a57018, 0x1c070511, 0x8770719c, 0x370d91c2, 0x7111dc3e, 0x168dc524, 0xa01c6047, 0x9c68271, 0xdc70371b, 0xc7c671d8, 0x88372201])
set_option maxRecDepth 10000 in
def packedNum_181 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2472389c, 0x372695c9, 0x72a91ca4, 0x2e11cb23, 0x305cc067, 0x29cce173, 0xdce43734, 0xcf0373a8, 0xfc373d8d, 0x837408dc, 0x37438dd0, 0x7468dd14, 0x4a8dd205, 0xe91d3057, 0x81d42674, 0x9d4e3753, 0xd5847550, 0x6627580d, 0xe175a89d, 0x275c05d6, 0x75d89d72, 0x6009d7a3, 0x28dd8437, 0x91d90576, 0xdda24766, 0xdb0276a8, 0xb8376d09, 0x4376f8dd, 0x477295dc, 0x77711dd4, 0x7a91de43, 0xd95df227, 0x89e00f77, 0x1e225787, 0xe34078b1, 0x40778d19, 0x6379391e, 0x47971de5, 0x79c8de6a, 0xa001e784, 0x109e8027, 0x8de8837a, 0x1e9467a3, 0xea037a80, 0xaa47a989, 0xc37ac95e, 0x47b08deb, 0x7b40dec8, 0xb70ded63, 0xa0dee237, 0xdeee57b, 0x5efe37be, 0xf0e47c11, 0x2207c599, 0x827c88df, 0x37cb11f2, 0x7ce8df34, 0xd18df403, 0x48df4c37, 0x99f5837d, 0x9f6a07d7, 0xf6e57da8, 0x7e37de0d, 0xc67e111f])
set_option maxRecDepth 10000 in
def packedNum_182 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x27e601f8, 0x7e70df98, 0xea11fa23, 0xc85fb017, 0x85fb417e, 0x1fb807ed, 0xfb807ee0, 0xba17ee05, 0xe17ef05f, 0x17f005fb, 0x7f101fc2, 0xf105fc40, 0x185fc607, 0x85fc817f, 0x5fcc17f2, 0xfd007f38, 0xd017f401, 0x217f481f, 0x17f505fd, 0x7f605fd6, 0xf701fda1, 0x705fdc07, 0x85fde07f, 0x1fe007f7, 0xfe007f80, 0xe017f801, 0x467f885f, 0x37fc0dfe, 0x7ff0dff6, 0x20a0023, 0x40a00c28, 0x12014280, 0x60201806, 0x2c28089, 0x30080c02, 0x280c020, 0x80d0a03, 0x80e02038, 0xf060382, 0x603e18, 0x86042081, 0x20440810, 0x4408110, 0x46281106, 0x18128e0, 0x38148605, 0x81692054, 0x19020621, 0xa0a06428, 0x1206c281, 0x6078181c, 0x84281e9, 0x90082212, 0x648240e0, 0x38278209, 0x8290e09e, 0x2b020aa1, 0xd020ac48, 0x60b4482, 0xa0be482f, 0xca28318, 0xce283382, 0x20834820, 0x1834860d])
set_option maxRecDepth 10000 in
def packedNum_183 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x835860d4, 0x37820d83, 0x78a0de08, 0xe0e2383, 0xe0ee083a, 0xf4283b8, 0xf8083e02, 0x8283e020, 0x283f0a0f, 0x84102100, 0x41021040, 0x10a10408, 0x86108184, 0x610c1842, 0x11008438, 0x10084402, 0x1844021, 0x28448e11, 0x84706118, 0x480e11e1, 0xa0212618, 0xa128484, 0x2134184c, 0x136384d8, 0x3c284f02, 0x628500e1, 0x48528a14, 0x8558214e, 0x55821560, 0x60615618, 0x215a385, 0x21603858, 0x16628598, 0x6a085a82, 0xa085a821, 0x185a8a16, 0x85c0216e, 0x5d821703, 0xd8217608, 0x8a176085, 0x217a485d, 0x18208608, 0x82086082, 0x20860821, 0x28608a18, 0x86286186, 0x639218c1, 0x58219608, 0x2196186, 0x21980866, 0x19808660, 0x98086602, 0x80866021, 0x8660219, 0x86602198, 0x66021980, 0x60219808, 0x86198186, 0x219c0866, 0x19c28670, 0xa0086802, 0x868021, 0x868021a, 0x868021a0])
set_option maxRecDepth 10000 in
def packedNum_184 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x688e1a01, 0xa0a1a808, 0x8a1ac186, 0x21b2486b, 0x1ba086e8, 0xbc186e86, 0xe086f821, 0x86f821b, 0x86f821be, 0x6f821be0, 0xf821be08, 0x821be086, 0x61be086f, 0x1c0186f8, 0xc2087082, 0x628708a1, 0x2872861c, 0x874061cc, 0x74821d20, 0x5021d218, 0x821d4187, 0x21d60875, 0x1d618758, 0xda087606, 0xa0876821, 0x876821d, 0x876821da, 0x76821da0, 0x6821da08, 0x8e1da087, 0x21e00876, 0x1e008780, 0xe0087802, 0x878021, 0x878061e, 0x878821e2, 0x78861e20, 0x9021e408, 0x21e4087, 0x61e40879, 0x1e608790, 0xe6087982, 0x80879861, 0x87a021e, 0x87a1a1e8, 0x7e861f43, 0xf8e1fc18, 0x8e204387, 0x22100882, 0x21028840, 0x1818850a, 0xe28868a2, 0x18888621, 0x8898e224, 0x8b8622c1, 0xd9223038, 0x9223e288, 0x624a1890, 0x25618931, 0x58189602, 0xa0896822, 0x18968225, 0x8970225a, 0x981225c2])
set_option maxRecDepth 10000 in
def packedNum_185 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa8a26818, 0x9626e289, 0x227c289c, 0x28008a00, 0x8018a002, 0x818a08e2, 0x38a28e28, 0x8a582290, 0xa70e2963, 0xa0a2a238, 0x822ac18a, 0x22ae08ab, 0x2b648ab9, 0xbe38af82, 0x448b1022, 0x18b3062c, 0x8b4022ce, 0xb40a2d00, 0x5062d408, 0xe2d618b, 0x62de28b6, 0x2e418b88, 0xea28b98a, 0x418bb8e2, 0x28bd822f, 0x8be8a2f6, 0xbf822fe0, 0xf822fe08, 0x62fe18b, 0x230218c0, 0x30408c10, 0x408c102, 0x448c1023, 0x8c30230, 0x8c30230c, 0xc30230c0, 0x30230c08, 0x230c08c, 0x630c28c3, 0x31218c40, 0x1408c502, 0xa28c50e3, 0x38c78e31, 0x8ca82324, 0xca8232a0, 0xa8232a08, 0x8232a08c, 0x232a08ca, 0x32a08ca8, 0x3008ca8e, 0x218cc063, 0x8cd0a33, 0x8ce02338, 0xce023380, 0xe0233808, 0x233808c, 0x233818ce, 0x33a28ce8, 0x4038cf86, 0xa48d18a3, 0x8d48234, 0x8d482352, 0xd5023521, 0x60235428])
set_option maxRecDepth 10000 in
def packedNum_186 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x235808d, 0x235808d6, 0x35808d60, 0x5a08d606, 0xa28d6823, 0x48d78635, 0x8da02360, 0xda063680, 0xb8636a28, 0x237008d, 0x237008dc, 0x37008dc0, 0x7008dc02, 0x8dc023, 0x8dc0237, 0x8dc02370, 0xdc023700, 0xd0637028, 0x8637628d, 0x637c08de, 0x37e08df0, 0x8008df86, 0x8e0023, 0x18e00638, 0x8e102382, 0xe1023840, 0x10638408, 0x8238608e, 0x238608e1, 0x38608e18, 0x8808e186, 0x838e2023, 0x38e39238, 0x8e712396, 0xea123a42, 0xe0a3b048, 0x863bc38e, 0xa3c438f0, 0x3ce18f28, 0xd008f402, 0x208f4063, 0x48f48a3d, 0x8f78a3d6, 0xf9023e21, 0x9023e408, 0x8e3e438f, 0x63f038fa, 0x3f818fd8, 0x28fe8e, 0xc4901124, 0x39050e40, 0x9080641a, 0x90a4221, 0xc1242849, 0xa438090, 0x243c090e, 0x43c490f0, 0x4c091112, 0xc0913024, 0x29130644, 0x9148a44e, 0x18024565, 0x80646009, 0x82462491])
set_option maxRecDepth 10000 in
def packedNum_187 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x646a191a, 0x46e091b0, 0x6e091b82, 0xe391b824, 0x291d0646, 0x91e92476, 0x20824820, 0x18248229, 0x8e486292, 0x24900922, 0x49009240, 0x90092402, 0x2924024, 0x9250649, 0x92586496, 0x27164982, 0x9864a609, 0x824a8192, 0x24aa092a, 0x4aa092a8, 0xb0192a8e, 0x6092c8a4, 0x92d8a4b, 0x92e8a4ba, 0x2f8e4be0, 0x1024c409, 0x24c4093, 0x24c40931, 0x4c409310, 0xc4093102, 0x41931024, 0x931824c, 0x931824c6, 0x31824c60, 0x2024c619, 0x24c8093, 0x24c80932, 0x4c839320, 0xd6393392, 0xe3937064, 0x39390a4d, 0x93b864e8, 0x3d124f02, 0x8a4fc39, 0x2506394, 0xa50c0943, 0x51009430, 0x10094402, 0x944025, 0x9440251, 0x9440e510, 0x47025163, 0x78a51c19, 0x2522194, 0x25241949, 0x52609498, 0x26094982, 0x60949825, 0x9498252, 0x94982526, 0x498a5260, 0xa8252a09, 0x252a194, 0x252c294b])
set_option maxRecDepth 10000 in
def packedNum_188 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x530294c0, 0x36194d06, 0x8194e025, 0x94e8a53, 0x94f8653e, 0x50025400, 0x254009, 0x8e540195, 0xe5481950, 0x55009528, 0x50095402, 0x954025, 0x9540255, 0x95402550, 0x54025500, 0x40255009, 0x82550195, 0x25522954, 0x55619558, 0x58095602, 0x80956025, 0x9560255, 0x95602558, 0x57065582, 0x88255e29, 0x12562195, 0x256c5959, 0x576295d8, 0x7c195e86, 0xe195f825, 0x9600257, 0x96002580, 0x60025800, 0x8258019, 0x92582296, 0x258e1961, 0x59809641, 0x9c19660a, 0xe0967825, 0x9678259, 0x9678259e, 0x680a59e1, 0x9165a409, 0x8a5ae096, 0x65b2196b, 0x5b6096d0, 0xb8096d86, 0x8096e025, 0x96e025b, 0x96e025b8, 0x6e925b81, 0x8a5c209, 0x25c6197, 0x25c80972, 0x5c809720, 0xc8097202, 0x80972025, 0x972025c, 0x9720a5c8, 0x730a5cc0, 0x40a5d009, 0x25d4497, 0x65dc0977, 0x5de19770])
set_option maxRecDepth 10000 in
def packedNum_189 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe2297806, 0x60979825, 0x979825e, 0x979825e6, 0x79825e60, 0xa025e619, 0x25e8097, 0x25e8097a, 0x5e8297a0, 0xec197b02, 0xe097b825, 0x97b825e, 0x97b825ee, 0x7b825ee0, 0xb8e5ee09, 0xe5f4297, 0x25fe097e, 0x5fe097f8, 0xfe097f82, 0xe097f825, 0x197f825f, 0x980065fe, 0x82066023, 0x38660a29, 0xa610098, 0x26143984, 0x61a29868, 0x20098786, 0x988026, 0x39880a62, 0x98a82624, 0x8a9262a0, 0xc9263209, 0x263a198, 0x263c098f, 0x63c098f0, 0x3c098f02, 0xc098f026, 0x98f0663, 0x98f8663e, 0x90066400, 0x8e64209, 0x2648099, 0x26480992, 0x64809920, 0x4a099206, 0xa0992826, 0x9928a64, 0x9938a64e, 0x950a6521, 0x68265819, 0x665a199, 0x265e0997, 0x65e09978, 0x60099786, 0x20998066, 0x9988266, 0x99886662, 0x9a066642, 0xa8666a09, 0x266c299, 0x2670199c, 0x672099c8, 0x72199c82])
set_option maxRecDepth 10000 in
def packedNum_190 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa199d0e6, 0x99f0267, 0x99f0e67c, 0xa0826820, 0x8268209, 0x8268209a, 0x268209a0, 0x68209a08, 0x8209a082, 0x409a0866, 0x19a10268, 0x9a182684, 0xa2826862, 0x28268a09, 0x8268a09a, 0x268a09a2, 0x68a09a28, 0x8a19a282, 0x9a30a6, 0x39a40669, 0x9a602692, 0xa6026980, 0x60269809, 0xa69809a, 0x269c19a6, 0x69e39a78, 0xa609a906, 0xa19a98a6, 0x9ab026a, 0x9ab026ac, 0xad026ac4, 0xf066b449, 0x8a6be09a, 0xa6c209af, 0x6c619b08, 0xcc19b20a, 0xe19b3826, 0x9b4066c, 0x9b4826d2, 0xb4866d20, 0x5066d409, 0x826d609b, 0x66d609b5, 0x6d829b58, 0xde09b706, 0x9b7866, 0x9b8026e, 0x9b8026e0, 0xb8826e01, 0x9026e219, 0xa6e409b, 0x26e809b9, 0x6e809ba0, 0xe819ba02, 0xc09ba866, 0x19bb026e, 0x9bb866ec, 0xbc026f00, 0xc026f009, 0x26f009b, 0x26f009bc, 0x6f009bc0, 0xf009bc02, 0x9bc026])
set_option maxRecDepth 10000 in
def packedNum_191 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9bc026f, 0x9bc026f0, 0xbc866f01, 0xd026f409, 0x26f409b, 0x66f409bd, 0x6f609bd0, 0xf609bd82, 0x619bd826, 0x9be026f, 0x9be026f8, 0xbe026f80, 0xe026f809, 0x826f819b, 0x26fa09be, 0x6fa09be8, 0xfc09be86, 0xc09bf026, 0x9bf026f, 0x9bf026fc, 0xbf026fc0, 0xf026fc09, 0x26fc09b, 0x26fc09bf, 0x6fc09bf0, 0xfc09bf02, 0xc09bf026, 0x9bf026f, 0x9bf026fc, 0xbf066fc0, 0xf826fe09, 0x826fe09b, 0x26fe09bf, 0x6fe09bf8, 0xfe09bf82, 0xe09bf826, 0x9bf826f, 0x9bf826fe, 0xbf826fe0, 0xf826fe09, 0x826fe09b, 0x26fe09bf, 0x6fe09bf8, 0xfe09bf82, 0x19bf866, 0x9c08270, 0x9c082702, 0xc0827020, 0x10270219, 0x270409c, 0x670419c1, 0x70809c18, 0x809c202, 0x819c2027, 0x9c28270, 0x9c28270a, 0xc28270a0, 0x28270a09, 0x8270a09c, 0x270a09c2, 0x70a09c28, 0xa09c282, 0xa09c2827, 0x19c28270])
set_option maxRecDepth 10000 in
def packedNum_192 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9c30270a, 0xc30270c0, 0x30270c09, 0x270c09c, 0x270c09c3, 0x70c09c30, 0xc09c302, 0xc09c3027, 0x9c30270, 0x9c30270c, 0xc30270c0, 0x30270c09, 0x270c09c, 0x270c09c3, 0x70c09c30, 0xc09c302, 0xc09c3027, 0x19c30270, 0x9c38270c, 0xc38670e0, 0x40271009, 0x271009c, 0x271009c4, 0x71009c40, 0x1009c402, 0x9c4027, 0x9c40271, 0x9c402710, 0xc4027100, 0x40271009, 0x271009c, 0x271009c4, 0x71009c40, 0x1009c402, 0x9c4027, 0x9c40271, 0x9c402710, 0xc4027100, 0x40271009, 0x271009c, 0x271009c4, 0x71009c40, 0x1009c402, 0x9c4027, 0x9c40271, 0x9c402710, 0xc4027100, 0x40271009, 0x271009c, 0x271009c4, 0x71009c40, 0x1009c402, 0x9c4027, 0x9c40271, 0x9c402710, 0xc4027100, 0x40271009, 0x271009c, 0x271009c4, 0x71009c40, 0x1009c402, 0x9c4027])
set_option maxRecDepth 10000 in
def packedNum_193 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_175, packedNum_176, packedNum_177, packedNum_178, packedNum_179, packedNum_180, packedNum_181, packedNum_182, packedNum_183, packedNum_184, packedNum_185, packedNum_186, packedNum_187, packedNum_188, packedNum_189, packedNum_190, packedNum_191, packedNum_192])
set_option maxRecDepth 10000 in
def packedNum_194 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6c0003f, 0x102b002, 0x4b0060ec, 0xa49c020, 0x1c031370, 0x415700e5, 0x70128dc0, 0x695c0524, 0xc0634701, 0x45701ad5, 0x1e0d807, 0x1180803a, 0x904a022, 0x5a026158, 0x2a4e80a0, 0x580b14a0, 0xc34702e9, 0x7032d5c0, 0x60980d45, 0x80802a03, 0x84a03811, 0x3c1580e, 0x4a80f85a, 0x1015a02a, 0x5704291c, 0x46d18112, 0x98124570, 0x902a04a0, 0xa04c0d80, 0xe1580e83, 0x81405a04, 0x95a02c4a, 0x548dc14, 0xd1415a57, 0x16b57058, 0x2a05c098, 0x5e0d80a0, 0x180f83a0, 0x404a0601, 0xa0404e81, 0x28dc1494, 0x41924706, 0x34706695, 0x6a0c41a, 0xec08039, 0x1504b06c, 0x5606216c, 0x705981b9, 0x981ca460, 0xdb460749, 0xa078d1c1, 0xcd581eb4, 0x81fb5707, 0xb66080d6, 0x84d9c20, 0x15c21b6a, 0x22c67089, 0x2b08d59c, 0x8e104108, 0x2c090490, 0x905b0901, 0x60925581, 0x68d42516, 0xc1da4509])
set_option maxRecDepth 10000 in
def packedNum_195 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa4d09891, 0x9c95c26, 0xd9827a67, 0x28c560a0, 0x5a0a515c, 0xa919829c, 0xa82ac670, 0xbd670ad1, 0xb02e0642, 0x60ec1102, 0x41984905, 0x92602816, 0x924d81b, 0x8dc2c166, 0x2d2450b2, 0x6707c954, 0xb8d142da, 0x9c28b550, 0xf4660bad, 0x60bf5982, 0x44d81c12, 0xc2c14609, 0xa470c08d, 0xc495430, 0x99c20a65, 0x3226d0c6, 0x550cad1c, 0xa8d94333, 0xb433b670, 0xfc650d0d, 0xd0d319c2, 0x6c3546, 0x41182903, 0x8490580e, 0x6816c0e, 0x4d41c925, 0x1d945096, 0x670b255c, 0xd6958301, 0x58362660, 0x73660dad, 0x60df1583, 0x359c3846, 0xc0c81b0e, 0x5105a0e, 0x3e16439, 0x4dc3985b, 0x2d14509c, 0x5707c554, 0xea5743a1, 0xd8309670, 0xb2660d68, 0x70ded543, 0xd743bb5, 0x83cb670f, 0xd660f519, 0xf959c3d, 0x4943ed6a, 0x27937074, 0x550b651c, 0x82594311, 0xb43f1670, 0x62360fe5, 0x70ec9183])
set_option maxRecDepth 10000 in
def packedNum_196 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd944034, 0x440b670e, 0xc55104db, 0xf719441, 0x1b442467, 0xd01b10b, 0x510480ac, 0x50164430, 0x9c4385b0, 0xe1450884, 0x70a25542, 0x25744415, 0x43296711, 0xa550da8d, 0x11495c37, 0x99c45a5d, 0x46366100, 0x6611b198, 0x1f59c475, 0x9c4856a1, 0x813508a4, 0x50ba51c2, 0x85943315, 0x4489670a, 0x2351245b, 0xf291c37, 0x99c38265, 0x4a26d126, 0x55118d18, 0x1d1944ac, 0xb44b4671, 0x312712f1, 0x50ae4dc2, 0xe5942f14, 0x44c1670b, 0xa371325b, 0xf491438, 0x99441a55, 0x4d2670f6, 0x451369b4, 0x2ad5446b, 0x9c473651, 0xeb6d138d, 0x713c5584, 0x5584fc5, 0xc50a5714, 0x261448d, 0x1400d84f, 0x91451a37, 0x52b45148, 0x66144198, 0x4cd9851a, 0x9853c661, 0x8461515, 0x41521985, 0xcd185225, 0x45446514, 0x8361551b, 0x1561984f, 0xd1452a54, 0x5436514e, 0x46158db4, 0x5d15c56b, 0xdc579571])
set_option maxRecDepth 10000 in
def packedNum_197 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8a361604, 0x61641585, 0x69985806, 0x85a34416, 0x56a16b59, 0x15e1185b, 0xd1859a46, 0x5c45516e, 0x2616b194, 0x62158568, 0x5c5a2351, 0xcb5616e9, 0x615c0985, 0x9545d06, 0x45aa6517, 0xb441769b, 0x178d145c, 0x55c5eb57, 0x5f92717c, 0x461808d4, 0x7e198608, 0x50612661, 0x2466186d, 0x618b1a86, 0x48d85f03, 0x46334518, 0x36518ed5, 0x17809862, 0x8d460056, 0x63257186, 0x26190d58, 0x921985e8, 0x9463a551, 0x526d1889, 0x7190d106, 0x851c65b4, 0xc6695519, 0x95519c49, 0x1a011867, 0x99067056, 0x693561a2, 0x5a1a7158, 0x980d86a4, 0x906a8561, 0xbb451ac9, 0xd1a6d546, 0xa0d86c35, 0x86784619, 0x2461a28d, 0x1b2d1c6b, 0x8d465826, 0x6ba451a4, 0x651a6954, 0xb41586ca, 0x986d8661, 0xeb561b89, 0x61bd1586, 0x80ac6fc6, 0x46103b1b, 0x1361a212, 0x1c259870, 0x8dc71236, 0x7223a1c6, 0x671ca998])
set_option maxRecDepth 10000 in
def packedNum_198 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xce9a8732, 0x9c743451, 0x54661d2d, 0x61d75987, 0xa5507613, 0xc772361d, 0x23a1de8d, 0x1e291878, 0x92879247, 0x7a3471e6, 0x671ead54, 0xd71947b3, 0xb47bc671, 0xe82b1f11, 0xb1860e46, 0x5586905, 0x8761661c, 0x2571f295, 0x1f69687d, 0x99c7e266, 0x7f26a1fa, 0x661fed58, 0x3198803, 0x18815672, 0x69541c25, 0x72068d87, 0xa8e88223, 0xc8324620, 0x24a20e91, 0x212d1c84, 0xd9c80b65, 0x85b6d214, 0x67219154, 0x1c10c86c, 0x6c8784b2, 0x11561a61, 0x61dc5987, 0xd9881a6, 0xc88c5622, 0xc5a22515, 0x22916c89, 0x19c8ac66, 0x8bc6a22d, 0x672311ac, 0xbc0e48cd, 0xd8719661, 0x22761de5, 0x6234d988, 0x91d88db7, 0x88ed6623, 0xd7623d5a, 0x2415e88f, 0x5586a05b, 0x781661c8, 0x66242958, 0xad98912, 0xec91d672, 0x20531880, 0x624a16c9, 0x28d87896, 0x4832661f, 0x357222d5, 0x24ed7493, 0xd9c9435f])
set_option maxRecDepth 10000 in
def packedNum_199 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x95466252, 0x67257598, 0x5b5a8965, 0xe49756b2, 0x91761be0, 0x61f49187, 0x4d1883a7, 0x497b7623, 0x46d23b19, 0x2635d898, 0x9e899676, 0x6284b267, 0x461e6598, 0x6a9989a2, 0x987db462, 0xb467210d, 0x226e1809, 0xa5189c06, 0xc7e2361c, 0xb65272d1, 0x274d9c8a, 0xdbc9db6d, 0x95c65278, 0x6d27b19c, 0x7f1bc9f4, 0xc8a00702, 0x31562821, 0x61fa9187, 0xed588db4, 0x48fc7525, 0x5752851f, 0x2875f499, 0x91873956, 0xa2a56288, 0x571fcd18, 0xd0550a34, 0x107a1761, 0x4a761fe9, 0x5222d908, 0xed988eb6, 0x4a436a28, 0xb76292db, 0x28cde89c, 0x5d8a5476, 0xa6676297, 0x5629b9e8, 0xea590749, 0xd0802441, 0x72762029, 0x5220d10a, 0x2d588e34, 0x9b35a25, 0xb7522add, 0x29edd88f, 0xdf4a837a, 0xa54562a2, 0x752a5594, 0xa75f4a65, 0xd0751542, 0xa1761d65, 0x4204918a, 0x2d188626, 0x91b4a23, 0xb55254d5])
set_option maxRecDepth 10000 in
def packedNum_200 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x256dd098, 0xdd899375, 0xab37a2aa, 0x552aedf4, 0xa5194a5c, 0xf4a64752, 0xc8362b11, 0x62b4198a, 0x8d14ada6, 0x8aeb552b, 0x81b2bd59, 0x2b60ec59, 0x4946b049, 0x711352be, 0x3d2c04dc, 0xc4514b09, 0x98b19672, 0x2b662c89, 0xa2ccd9cb, 0x1198b3b6, 0x4b4d662d, 0x1352d449, 0x2d64dc77, 0x51cb613d, 0xb71552da, 0x542de59c, 0xe2d18b82, 0x28b93472, 0x4c652e6d, 0xd2e919cb, 0x80a4bac6, 0xcae03b16, 0x9561ae16, 0x2d4598af, 0x998bb256, 0xbc3562ee, 0x5a2f2d5c, 0xf6d98bd3, 0xa8be3672, 0xf4662fad, 0x92ff59cb, 0x598ae84, 0x8b59762c, 0xb763009d, 0x305198c0, 0x598c1c76, 0xc2d6a309, 0x7a30d5d8, 0xb016cc3d, 0x98b09561, 0x43562d85, 0x6312d98c, 0x759cc546, 0x8b115431, 0x2342da5d, 0x3189d8bb, 0x190c6b76, 0xc2465223, 0x6a31d198, 0x211b4c7c, 0xe8c8c763, 0x9d763251, 0xa3299d8c, 0x6558cae7])
set_option maxRecDepth 10000 in
def packedNum_201 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb71642c, 0xa442ee8d, 0x30091881, 0xdd0c6256, 0xcb3762fc, 0x5a32f158, 0x2b1d0cc4, 0xd8c34752, 0xd47a3331, 0x53371f4c, 0x95d4ce56, 0x8ced7d32, 0x1542c851, 0x2208d4b8, 0x8f4c0a37, 0xc6a47314, 0x672fc994, 0x3e9b4cf2, 0x1cd03463, 0x134a342d, 0x7347154d, 0xa0acd246, 0xcd285316, 0x96634c16, 0x2f08d4b8, 0x95c88a55, 0xd425d34e, 0x6735297c, 0x40d98cba, 0x98d54663, 0x65673575, 0xb35b5a8d, 0xc124d756, 0x4b91762b, 0x2452f28d, 0x308994c1, 0xdd8d7a6d, 0xd8476342, 0x763635d8, 0x679e8d96, 0x985b02b3, 0xa2352e65, 0x72f4914d, 0xad98cc26, 0xd146636, 0x86236c18, 0x2ca518db, 0x91cbda35, 0x8aa65322, 0x6d37099c, 0x749bcdca, 0x9cd5c653, 0xe46d3771, 0x37b1bcd, 0xe1c8df07, 0x4b315637, 0xa452f88d, 0x30c9d4c1, 0x158e027d, 0xd9575361, 0x563835f4, 0x848d4b39, 0x5cbea453, 0x1b563249])
set_option maxRecDepth 10000 in
def packedNum_202 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x42d0550e, 0x85d8b497, 0x4bfa3538, 0xa4d23291, 0x326954c5, 0x9d4ce265, 0xe2a7d328, 0x54346d90, 0x63154d54, 0xd4d5c743, 0x34763651, 0xd38f1e8e, 0x249ce447, 0x4e513539, 0x9551e251, 0x1ca594e5, 0x5b4e6167, 0xe723539a, 0x552e2914, 0xca994e7a, 0xb4e82672, 0x18193a29, 0x916e0a45, 0x21646303, 0x701241b, 0x1442be4d, 0x3925d871, 0x990e9254, 0xe9a761f2, 0x643a8d50, 0xaadd8bc3, 0x90eb4543, 0xbc762231, 0x63b15d8e, 0x8064ece7, 0xc6383b14, 0x1363b416, 0x394598b1, 0x998e9236, 0xeb3553b6, 0x5d3b8d5c, 0xbcd9ceeb, 0x98efc663, 0xd673c15, 0x43c55a8f, 0x64d87092, 0xe59642c, 0x9761ca5d, 0x3a68d8f1, 0x950eda44, 0xf234520c, 0x7532ed54, 0xcadf4ebb, 0xd0f34643, 0x3c763c11, 0x43d1590f, 0x35d895d7, 0xc528193d, 0x5b1700a, 0x1d0498f5, 0x8d4e7166, 0xeb2553a8, 0x5d3d695c, 0xc899cf62])
set_option maxRecDepth 10000 in
def packedNum_203 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x98f6b663, 0x7d663dd1, 0xa3e159cf, 0x2498f8d6, 0xb21341d, 0x97439e59, 0x3e45d8b2, 0x914eaa35, 0x94a553bc, 0x7d3ae9d4, 0xdad10f9a, 0x90d03543, 0x7c743e91, 0x43eb1d8f, 0x75d0fb56, 0x8fbd7635, 0x1361d449, 0x3b08dcb4, 0x95495245, 0xf02653cc, 0x6d3f099c, 0x54d14fca, 0x94fa3553, 0xd3673ded, 0x63f6db4f, 0x24d87592, 0x4eca372d, 0x2553be91, 0x256994f4, 0x9b4fe267, 0xff26f3fa, 0x553dcd14, 0x56d94fb3, 0xb4ffb673, 0xb6f400d, 0x41d84910, 0xc510b513, 0x8e49561d, 0xa6440495, 0x1f89d101, 0xd5902276, 0x336440a, 0x762f6dd1, 0x1115903b, 0xd104c644, 0x547622b1, 0xd3b35d50, 0xa4d905d7, 0xe51442d, 0x1561e255, 0x4048d906, 0xd5506a64, 0x735d410, 0x7541ed95, 0x20df4c8b, 0xd8efc744, 0x5d744231, 0x64255d49, 0x95e909d7, 0x10ad7d42, 0x1361da49, 0x396518b7, 0x91901a36, 0xb34741a])
set_option maxRecDepth 10000 in
def packedNum_204 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6542ed5d, 0x30d9d04b, 0x550cb6d4, 0xd4573d11, 0x74371750, 0xa1c10e46, 0x90f07243, 0x1462de4d, 0x4088d8e6, 0xd950fb55, 0x5375440, 0x65442df5, 0x271d5114, 0x1911c7d4, 0x234739a5, 0x544ad551, 0x84991345, 0xe71441e, 0x9562e255, 0x40a8d513, 0x97504255, 0xb265450, 0x7d2729d5, 0x52d91122, 0xd8f74744, 0x5d744551, 0x64575d4d, 0xb5e91657, 0x91757d45, 0x1341ea49, 0x39e518b8, 0x91d03235, 0xfa5741e, 0x67412995, 0x609b517a, 0x5514b464, 0x8c573ed1, 0x74651751, 0x81c119c6, 0x91a87246, 0x1461ec49, 0x40e8d4e8, 0x9950ba55, 0x5275440, 0x6546c9f5, 0x591d51bc, 0x191c47d4, 0x82473a25, 0x54729550, 0xe4991d45, 0x4ba1361e, 0x25542291, 0x4449950d, 0x9f509a75, 0x15345476, 0x65462d55, 0x58dd51bb, 0x991e37d4, 0xa9361f04, 0x54168dcb, 0x69951ea5, 0x51f35543, 0x1b464d9, 0x1900a453])
set_option maxRecDepth 10000 in
def packedNum_205 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4951f85b, 0xe91452ec, 0x571f2554, 0x82575201, 0x99011674, 0x1b664849, 0x64891992, 0xd59d22d6, 0x523d6a48, 0x9352ee49, 0x3a651c81, 0x59501955, 0x241671f8, 0x464925b5, 0x96d19252, 0x95264554, 0x6c6748b1, 0xb49d1b52, 0x20a45381, 0x52785b17, 0x1451fe49, 0x2f0554ea, 0x57528157, 0x29674a2, 0x66494999, 0xa7199293, 0x9d2a5664, 0xb56a4ab5, 0x52004952, 0xa51c8813, 0x5031553a, 0x9672f659, 0x4b05b52b, 0xd1921246, 0x2d4554b2, 0x674a9195, 0xb91b52dc, 0x4c5401b4, 0xf05b4ba1, 0x53ac5152, 0xe55c8895, 0xd3015d4b, 0x1674c257, 0x49699904, 0x1992cb66, 0x31d664c5, 0x6a4c959d, 0xcd5ad32d, 0xd4809254, 0xb9472fc4, 0x5412554e, 0xe59c8a96, 0xd3416d4c, 0xa464d25b, 0x4a4d1921, 0x19535455, 0x35c674c7, 0x6f4d91b5, 0x449536c, 0x14bf9352, 0xc1552325, 0xd3b25d4e, 0x89513717, 0x12626448])
set_option maxRecDepth 10000 in
def packedNum_206 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa7648a9d, 0x4a6d5137, 0xdd12d364, 0x383764a8, 0x644c5151, 0xc71d1354, 0x9938c764, 0x98464e40, 0x53b49553, 0xed193a26, 0x53ac6547, 0x1764e816, 0x4808d906, 0xd553b276, 0xc73654ee, 0x764f0db4, 0xf55d93cc, 0xe9096764, 0x503b4f79, 0x64828d86, 0xad553e26, 0x93f3674f, 0x5664ff19, 0x31849d40, 0x514ed935, 0x3b14720c, 0x554f8535, 0x259d069, 0x1d25a455, 0x1a4d5049, 0x74869954, 0xa9b54226, 0x54335450, 0x1454ea16, 0x4ee554ee, 0x5b4c7165, 0x4127650e, 0x76510dd9, 0x155d944c, 0xe945e765, 0x501b5199, 0x551a5145, 0xc59cee95, 0x941a6641, 0xd6651d19, 0x31a4d547, 0x554ef145, 0x3f15d252, 0x7541e595, 0x205f4c89, 0xd1212345, 0x8a764869, 0x64b2d514, 0x51914435, 0x531d7452, 0xd765175d, 0x5295e949, 0x4dd4ad7d, 0x95145326, 0x4d4f251c, 0xbe5953f9, 0xb54b1673, 0x223652e5, 0x550c9512])
set_option maxRecDepth 10000 in
def packedNum_207 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2d1d3134, 0x547b4d51, 0x367524d5, 0x5321814c, 0x4dd4d062, 0xf0145328, 0x67256594, 0x385b54d9, 0xd94e96f5, 0x1b6548a8, 0xd53cd9d3, 0xdbd4fb6, 0x95087054, 0x9455441c, 0x4f4554f0, 0x5f509175, 0x23236546, 0x75514d55, 0x48df545b, 0x14ca9375, 0x115554a5, 0x548e8d8f, 0xe1c15334, 0x95407254, 0x2363c651, 0x50291924, 0xdd554b65, 0x5537d332, 0x65557155, 0xd31d5564, 0xd956c7d3, 0x73474928, 0x555ed955, 0x24955846, 0x4f214521, 0x95d32e55, 0x42c59558, 0x5f49c975, 0x2523455c, 0x56496951, 0xa4dd1592, 0x9159b764, 0x1d745691, 0x656b5d53, 0xf5e95b57, 0x55c57d56, 0x13521449, 0x430554cb, 0x5d554965, 0x5c97d332, 0x46508919, 0x7515559b, 0xd55dc655, 0xe47d56d1, 0x72164955, 0xa554f294, 0x90c96557, 0x45550a91, 0x57f1955f, 0x4dc86125, 0xf3145338, 0x6555655c, 0x8059cf41, 0xd96096d5])
set_option maxRecDepth 10000 in
def packedNum_208 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x32444988, 0x5568d154, 0x4d5d3535, 0xd5fb5d57, 0x870584d9, 0x5881c961, 0x51486925, 0xe1553ce, 0x75558595, 0x8a5f4f49, 0x9526a365, 0xb375576d, 0x758cdf55, 0xe554ce93, 0x52723658, 0x826590d5, 0x5940d964, 0x994f5255, 0x27b45596, 0x59598d95, 0x4e5d9658, 0x55282354, 0x3a6559a9, 0x659c9b4a, 0x11d967b7, 0x968d765a, 0x67a4579d, 0x1760ad69, 0x95528a35, 0x58a675a6, 0x665a8d99, 0xad5996ac, 0x15660595, 0x69553d65, 0xd28e5956, 0x49d96b96, 0x96c37656, 0x5765b31d, 0x56b9d96d, 0x6d6de7a, 0xf6145158, 0x675b8554, 0xbad99141, 0x996f4665, 0x51275bf5, 0x53da4d4a, 0xe51cd014, 0x56a14d59, 0x16745255, 0x4b291570, 0x9356c247, 0x292655ba, 0x6d5c299d, 0xc6d51712, 0x14a59275, 0x81473545, 0x55aa5356, 0x859cf716, 0x57296d5c, 0x2454a68d, 0x5b291d31, 0x9556f24d, 0x73267568, 0x605c6d51])
set_option maxRecDepth 10000 in
def packedNum_209 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd0189738, 0x14a61275, 0x59653de5, 0xd5d259cd, 0x65bd7516, 0x52a2355d, 0x2674c699, 0x5da9b576, 0x1c17726f, 0x780725de, 0x553e0515, 0x565d5689, 0xd57897d4, 0xd2554aa8, 0xd56a9d56, 0xa49d7927, 0x57994529, 0x2353e255, 0x5e89152b, 0x1c97a870, 0xf91465ec, 0x654ae8d4, 0x9e9d57ba, 0x197c27d2, 0xcc555c0d, 0x55f51957, 0x71f4fbc7, 0xd2c2355f, 0x26552091, 0x5fb1957e, 0x4d4a7125, 0x1795533c, 0x755ee595, 0xfc5f4a79, 0x1948a465, 0xfc555c2d, 0x56011957, 0x31f549c7, 0xccf93560, 0x1553e651, 0x60459518, 0x15571346, 0x82465607, 0x352a449d, 0xe8514d19, 0x957c9573, 0x29673ec5, 0x560c5b58, 0x49152d23, 0xd3525552, 0xa5d5fe95, 0x60e99d81, 0x1c171b44, 0x84872610, 0x453484d5, 0x66554fa9, 0xd57d1654, 0x517d3ee5, 0x54b68d58, 0x69d58026, 0xd85a7d52, 0x1552a649, 0x4b88d586, 0x49986a55])
set_option maxRecDepth 10000 in
def packedNum_210 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe21362a8, 0x5552c914, 0x1c995602, 0xf4aaa756, 0x234561e9, 0x560ad557, 0xcdd58836, 0xd88b7d38, 0xa454dc8d, 0x5829554b, 0xd1589265, 0x833555ca, 0x70626d95, 0x2a1c98a0, 0x94fc1456, 0xa97561c5, 0x662c5f4a, 0xcd1537a3, 0x583b555c, 0xb7562ed9, 0x630df538, 0x514e2937, 0x8c9653f2, 0x70634d95, 0x381c98d8, 0x94fd1456, 0x31756205, 0x563a5f4e, 0x9153823, 0x56125553, 0xa7562e99, 0x63c9f538, 0x514ac127, 0x8f9653f6, 0x45640995, 0x4255190b, 0x159126c6, 0x19546465, 0x4648db19, 0xcd5192a5, 0x993c5464, 0xa366460d, 0x64ed5592, 0x999435d, 0x93235642, 0x5d64e955, 0x4a95194a, 0x51932546, 0x204464e9, 0x46509919, 0x29519103, 0x19535665, 0x3446565b, 0x6588d195, 0x49596c58, 0x97234658, 0x56658159, 0x5ed59972, 0x119835a6, 0x686465ed, 0x4660d519, 0x2d519723, 0x197b6466, 0x26662d1])
set_option maxRecDepth 10000 in
def packedNum_211 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x66291595, 0x97597a55, 0x95824664, 0x56664d11, 0x685b199b, 0x1199b446, 0xb35866a9, 0x466a4959, 0xa1599ba4, 0x99ba5666, 0xb5a670d5, 0x670d119c, 0x1519b064, 0x9ba34673, 0x64674d51, 0x74d119c3, 0x15998266, 0xc2556749, 0x46769759, 0x6d119a02, 0x19e16467, 0x14667a97, 0x67c5919e, 0x4999fb48, 0x9f04667c, 0x46680919, 0x84d29a0b, 0x91a02646, 0xf8546829, 0x66849919, 0x68d59e02, 0x5a0a4568, 0xa6468893, 0x67a0d1a1, 0x8d1a2264, 0xa1a44680, 0x44682951, 0x8cd11a2a, 0x51a39546, 0x3854690d, 0x468a111a, 0x151a304, 0x59b82969, 0x96668012, 0x6945a9a4, 0x999a5a44, 0xa6b66698, 0x6669d199, 0xa0499a7d, 0xd5a892a6, 0x6a656a48, 0x46a69b5a, 0xad99aa35, 0x5ab4546a, 0x16668212, 0x6ae999a8, 0xd99ac349, 0xad36a6b2, 0x666b7199, 0xbb161ae5, 0x99a10496, 0x8a666bc5, 0x66bf199a, 0x2189b056])
set_option maxRecDepth 10000 in
def packedNum_212 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5a49266c, 0xa656c48d, 0x6c69b5ac, 0x1c1b236e, 0xb347c6ca, 0x366ce4d9, 0xd0d15a52, 0x99a59346, 0x12666a45, 0x66d09a9b, 0x5199b4b6, 0x9b5d666d, 0x1346d95a, 0x69a5d1a6, 0x9d1aba34, 0xb4b446b2, 0x746db191, 0xdd591b5c, 0x51a71366, 0xda366a85, 0x56be8e9a, 0x6d95b6b5, 0x9b7b6d6d, 0x15469e4d, 0x6e05b9ab, 0x8e9ae236, 0xb53456c0, 0x466dcd55, 0xe4529b89, 0x51b9a466, 0xaa666e89, 0x56ecd51b, 0xf1b5a7c6, 0xdbc1266e, 0x12a6f249, 0x6f64d9bd, 0x4e9be137, 0xbf2376fa, 0x556fe91d, 0x95dbb2, 0x15c0a5d7, 0x13476acd, 0x7706d35c, 0x551c235, 0x9c2a546f, 0xb4a70cd1, 0x710d65c3, 0x1b5ae465, 0xbc964713, 0x68714d91, 0x18519c5c, 0x95bd2547, 0x6c6d6c11, 0x46e2499c, 0xc915bd95, 0x5c724d70, 0x45971e95, 0x6f8591c8, 0x4d9c8d68, 0xb9236724, 0x556fa951, 0xe64d1c9b, 0x51bf1646, 0xa36470c9])
set_option maxRecDepth 10000 in
def packedNum_213 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x46d51d1c, 0xc591ba13, 0x1ca9666e, 0x23570a8d, 0x71e919c5, 0xd19c9a4a, 0xb7455728, 0x7072d175, 0xea4d1cb8, 0xf1bf9546, 0x11547305, 0x67325f1c, 0x6591bb93, 0x9c4a3670, 0x36571a8e, 0x6700a5cb, 0x979b8966, 0xcda66734, 0x66738d99, 0x3d599cec, 0xb1cfd6a7, 0xc839740d, 0x66e45999, 0x4d99d0a6, 0x9d1c6674, 0x94674818, 0x74a919a4, 0x195d326e, 0xd3c6d73d, 0x7c7501c1, 0x94559d4b, 0x59d52566, 0x5944756d, 0x66e6599a, 0x69a9d2a6, 0x9d636675, 0x56675b19, 0x75f5a9d7, 0x551a6146, 0xcda466e8, 0x55744929, 0x5d195d84, 0x19d8c6d7, 0xb15469a5, 0x67645b9b, 0x6929ce24, 0x5d634674, 0x15476715, 0x69e5d1a7, 0x9d1cea54, 0xd6b5473c, 0x74760d91, 0x67191d73, 0x51a81467, 0xa3466f05, 0x976ad29d, 0xf155db35, 0x1bc96476, 0x9467711a, 0x6f4551a8, 0x155dca46, 0xbd954775, 0x4d768915, 0x38995dda])
set_option maxRecDepth 10000 in
def packedNum_214 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x51de26d7, 0xf45977ad, 0x46f8591d, 0x15a1dfc6, 0x9be95478, 0xb657828d, 0x784db5d1, 0x591a9144, 0xda2546fc, 0x64758dd1, 0x551e1c, 0x19e217c7, 0x9646a65, 0xa778919c, 0xb195e124, 0x1aa14478, 0x1666ac59, 0x76e8d9e3, 0x911dd23a, 0xdfa4577a, 0x55786d15, 0x8ad75d9b, 0x11e38707, 0x21546aa5, 0x47905f1c, 0x40d1e482, 0x1a304479, 0x94679619, 0x70a551ab, 0xd29e6346, 0xe735979a, 0x5e79f155, 0xc599e81, 0x99e8a5e7, 0x935e7689, 0xe798d99e, 0x9199e9c5, 0x9ead667a, 0x96c7ad5a, 0x7b09b1eb, 0x161ecb6c, 0xc39667a7, 0x5576a999, 0xb4d99e9b, 0x99edb6a7, 0xc16479b1, 0x27a7591a, 0x2519ee06, 0x9ee96e6b, 0xb6e7bc9b, 0x7c1189ef, 0x1b1eac65, 0xf146d7c3, 0x6e7c71b9, 0xca1c1f25, 0xf1f317c7, 0x437c7ce9, 0xc7c91a1f, 0x4559f4d7, 0x9f53566b, 0x3657b6d6, 0x7105d1f2, 0x1d1db274, 0xf257479d])
set_option maxRecDepth 10000 in
def packedNum_215 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x746b6551, 0x6e991ae1, 0x51e7b647, 0xac747a91, 0xc7b71e1e, 0x7161ecb6, 0x1f60707d, 0xc687d0df, 0x714591f6, 0x9b1f716c, 0xae9647de, 0x7c7d6d91, 0xe29f1f81, 0xd1f957c7, 0xc2747165, 0x67dadd1d, 0x2999c616, 0x9f9c6677, 0xd6a7e959, 0x6bc519fa, 0x1b5fa465, 0xaf9547ed, 0x546c05d1, 0xe89d1f9a, 0xf1dd3647, 0xc0247ef1, 0x47f20d1f, 0x151fd04, 0x1fd96c69, 0x35c7f89b, 0x7d71b1e9, 0x999c7166, 0xe9346776, 0x6a7fb199, 0xff599ff4, 0x91cd2347, 0x79647a4d, 0x47368d1c, 0x8d51ce27, 0x20046479, 0x5787ab5d, 0x73a8d9ff, 0xd15dea54, 0xffb4d7a8, 0x59800d55, 0x418a00c, 0xda0196e8, 0x226e73c8, 0x580ad8a0, 0xcdb1eab6, 0xa03b6d80, 0xc6e810db, 0x8155ba04, 0x5f205870, 0x6a7c818, 0x7c81cdf2, 0x155a207c, 0x15cfa368, 0xf34d820d, 0x4815195f, 0xc9d1c817, 0x200d7477, 0x8708159d, 0x81f1f208])
set_option maxRecDepth 10000 in
def packedNum_216 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x91209568, 0xecb44740, 0x7c77e991, 0x289f2099, 0xd20ac7c8, 0x2747225, 0x6824dd1e, 0x2999c916, 0xa0b36678, 0x46a82f19, 0x7428da0c, 0xdb60bb65, 0xc9964832, 0x7482c911, 0x44d120ba, 0xf1d1b747, 0x9468355, 0x57488d9b, 0x8db60db6, 0x60ec6583, 0x14483d1b, 0x74a8d1b1, 0x5f1ead74, 0xd86083f, 0x7c8401c2, 0x449f2109, 0xf1efb6c8, 0x6d7c8471, 0x66c6519f, 0x9155efb5, 0x20fc5d84, 0x2348381c, 0x7bedd1d3, 0x1c20e860, 0x1317c84a, 0x7c84e9f2, 0x131b2143, 0xda0957c8, 0x4b5574e8, 0x683ed761, 0xc1c204c5, 0x1b214483, 0x9568131d, 0x750919b2, 0xd59f6346, 0xd4a44822, 0x547d0d11, 0x1ed51b31, 0x59b39568, 0x5c5a8551, 0x57548da1, 0x8d761535, 0x1b415485, 0xb4485499, 0x85adb1d5, 0x9121746c, 0x1825485e, 0x64862992, 0x66992191, 0x1218b648, 0xa1646d25, 0x47589d1c, 0x9191e635, 0x1b517486])
set_option maxRecDepth 10000 in
def packedNum_217 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa6475a91, 0x7a8d51e1, 0x5521a464, 0xd72446d6, 0x7c7aadd1, 0xd85921ab, 0x51d7a446, 0xa95486cd, 0xc86edf1c, 0x35f21c47, 0x21d24487, 0x27487699, 0x87a5d21e, 0xdd21f274, 0xb6954878, 0x446dc5d1, 0x66991d82, 0x51e7b447, 0xa454800d, 0x47629121, 0x4d621fa6, 0x22036483, 0xb7c78c55, 0x8851f220, 0x95221d7c, 0x22a64888, 0x7488c9d2, 0x909d2239, 0x52233748, 0x49746de5, 0x47eed222, 0x69122537, 0x1e525489, 0xc5489855, 0x89815226, 0xd225834, 0x26854794, 0x4965c066, 0x9c511a18, 0x9a279668, 0x8a6a8a09, 0x68a4d9a2, 0x959a29c6, 0x62ac588a, 0x26668812, 0x8aed9a2b, 0x59a2c466, 0x271248b3, 0x668b459a, 0xb8d9a2da, 0x9a2eb6a8, 0xfd668bd1, 0x48c15aa2, 0x4d22792, 0x22d1446a, 0xb748a49d, 0x8c3191ac, 0x5922fc74, 0xab9258c5, 0x358ae4b5, 0xa45962d9, 0x523196d8, 0x2b668c8d, 0x28cd1523])
set_option maxRecDepth 10000 in
def packedNum_218 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4963386, 0x62e1358a, 0x16d6b259, 0x8d2dba34, 0x1f235070, 0x361258d7, 0x458a24d6, 0xa64962e9, 0xf5ad9358, 0x9558b04, 0xd8be5963, 0x89523696, 0x62a1258c, 0x93d6b84d, 0x8bc5162c, 0x95231155, 0x3726e8cc, 0x548de51a, 0xe259a381, 0x2a392468, 0xa3548e69, 0xd8a91963, 0xc5923ac6, 0x23ba648e, 0xa468f11a, 0x8f4d523c, 0x1b62cc65, 0x379248f7, 0x648f8592, 0xcd523ea, 0x922f4747, 0xc1348e04, 0x68ec4d9b, 0x89923e14, 0xa3f2668e, 0x34a8fed1, 0x8c515640, 0x1c240c5d, 0x38924904, 0x7c906952, 0xa496422, 0xb63b9277, 0xe9378f44, 0x590651e3, 0xa55e3a15, 0xa4315d90, 0x23790e8d, 0x9128ea44, 0xd1e33345, 0x45b4d914, 0x25918d5e, 0xc516391, 0x564694d7, 0x3a548fe5, 0x491d1664, 0xf5a24426, 0x64812591, 0x1558e64d, 0x912d5240, 0x9f245254, 0x3a925922, 0x3d7124d6, 0x25963d9, 0x1245a649])
set_option maxRecDepth 10000 in
def packedNum_219 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x796689c5, 0xa92499a3, 0x8d9a49a6, 0xa4ac6692, 0xd6a92d59, 0x89e51a4b, 0x91a38154, 0x4ca4a930, 0x65935156, 0x371b64b4, 0x99978299, 0xe25e8e45, 0x693099a4, 0xd19a4eb6, 0xa4fd6693, 0xa6c9415a, 0x6600a650, 0x99a39966, 0x51366932, 0x6294719a, 0xa051a520, 0xba492468, 0xfc6594a9, 0x94d1b64, 0x9f25387, 0xa2895695, 0xb5692695, 0x8a451a54, 0x5ba3a154, 0x4a246954, 0x4a93ad1a, 0x5715651b, 0xd2299549, 0xaa548a85, 0x49349924, 0xcd524b27, 0x24fb7493, 0x16495719, 0x8ee5923b, 0x9b256468, 0x56c587b0, 0x7c95c1c2, 0x5f1a1f3a, 0xb25816c9, 0xa964962d, 0xc95b5922, 0x6df25917, 0x25a57c96, 0x4748f05d, 0x95f5d256, 0xd9a3c966, 0x5b46696a, 0x6a96f59a, 0xac51a5c5, 0xb65bc658, 0xb9469731, 0x68f45522, 0x51565ab4, 0x22c15497, 0xa7c8b25d, 0x96cd525d, 0x1925bb74, 0x2d144975, 0x748f8592])
set_option maxRecDepth 10000 in
def packedNum_220 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x68d524a2, 0x125e4647, 0xe9648b65, 0x49289d23, 0xb191e635, 0x25f26c97, 0x23497f1b, 0x982d5260, 0x55218b64, 0x61b54984, 0x44863152, 0x248d22e1, 0xf1ead749, 0xe9549895, 0x49269122, 0xc5d262b6, 0x24aa348b, 0xb6497899, 0x7a91525e, 0x8d22f954, 0xeac7492c, 0x6498d1f1, 0x2e8d2301, 0x5263c549, 0xf9648fc5, 0x49308d23, 0xadd1da25, 0x26446493, 0xd787ab5d, 0x90059264, 0x91265234, 0x65b74932, 0x7c9471d2, 0x9a9f2665, 0xf26747c9, 0x823499f5, 0x49a2d926, 0x45921e37, 0x269b649a, 0x95487919, 0x8c45d230, 0x9124d234, 0x5e25476e, 0x54956d92, 0x368d2644, 0x626a3649, 0xac649991, 0xc90a5526, 0x651a6b17, 0xa431548c, 0x34a9aed1, 0x9b31566c, 0x91643954, 0x6d24d798, 0x6d93a996, 0xb6d526ba, 0x926e4599, 0xec649105, 0x49bd5a26, 0xe8d64495, 0x651a659b, 0x1449b09b, 0x8cc59232, 0x8d670166])
set_option maxRecDepth 10000 in
def packedNum_221 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5d23d79e, 0x5597a916, 0xb297655a, 0x166db449, 0x8709bad, 0x48ca5127, 0x45f24615, 0x2718249c, 0x8449c80d, 0x89a15272, 0x9727316c, 0x73b6c7a2, 0x6695b1b2, 0xa295a469, 0x9a6d3667, 0x4d669d11, 0x49935aa7, 0x29924e23, 0x64f2357a, 0x24d7a891, 0x99095674, 0x1666db54, 0x758629d5, 0x359d85ba, 0xda98a4fa, 0xb1eaa659, 0x7a6d9dc9, 0xe9e09ba7, 0x51ba78b6, 0x279d6e9e, 0x97c9e81c, 0x9ec9f27a, 0x1f27bb7c, 0x79d689f1, 0x459408d6, 0x929367ca, 0xd279c659, 0xe37491c5, 0x49d55d26, 0x28d279e7, 0x1ec24494, 0x47c9f41c, 0x9f75a27c, 0x5f26eb64, 0x7ea7c9f8, 0x749fcdf2, 0xbcdd2479, 0x9a7dc749, 0x52669205, 0xa996d9a6, 0xf19a7fb6, 0x6512359b, 0x26d99699, 0x8ce51a80, 0x99652235, 0x8126da02, 0x6da07196, 0x2182824, 0xf282870a, 0xf26ca0c5, 0xca0edf1e, 0xf5f28447, 0xa3414695, 0xc657bc99])
set_option maxRecDepth 10000 in
def packedNum_222 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9891b684, 0x8d281070, 0xef27494a, 0x70a06181, 0x165f2850, 0xf28627ca, 0x946ca1ad, 0x59f75f27, 0xc9565323, 0xa6225da1, 0x709e515, 0x8d251282, 0x55a79474, 0x53a358d4, 0x5695c916, 0x508d27d4, 0x51f3a449, 0xc4548d65, 0x68d855a7, 0xed6a62b5, 0x654a35a1, 0x25d98a95, 0x9c095288, 0x5d236954, 0x5da4ca22, 0x7ca251d2, 0x291f289a, 0x528ad7ca, 0xbb64a2cd, 0x4a30dd28, 0x4dd28c97, 0x28c474a3, 0x954a3651, 0xa38591b8, 0x911a4974, 0x39254a3a, 0x74a3c992, 0x3ed12282, 0x91c3354a, 0xcb74a40d, 0x4a36499a, 0xe9169095, 0x69124da3, 0x265a4695, 0xa489b62e, 0x4d28e126, 0xbd944a42, 0x45a4a8d5, 0x409963fa, 0x9a9326da, 0x4070a4ed, 0x5a52df29, 0x69569523, 0x68e925a5, 0x14da3e51, 0xa4a55696, 0x5b5b1165, 0x96a54a54, 0x35a3c496, 0x1e516919, 0xb6901657, 0x6a34a5c5, 0x690e9129, 0x1c297b6])
set_option maxRecDepth 10000 in
def packedNum_223 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x698b7ca6, 0x155a484d, 0x64a06699, 0x4919d029, 0x8d96689c, 0x66a6699a, 0x6b19a9a3, 0xaa9b566a, 0x7924a6f5, 0x46a04d22, 0x25d28e16, 0x29c24469, 0xb4493095, 0x768d529c, 0x1d29d464, 0x9dd64a6d, 0x1973d5d2, 0x620a5930, 0x99a59246, 0xc266a3a5, 0x6a78d9a9, 0xd59a9ec6, 0x29fd6aa7, 0x93469849, 0xa3c591ab, 0x91228174, 0xcda54a66, 0x54a80d11, 0x83191e63, 0x929f474a, 0xfd74a855, 0xe64e0664, 0xe59aa195, 0xa9ca66a3, 0x466a80d9, 0xa8b59aa2, 0x492a356a, 0x2913469a, 0x74a40592, 0x68911ac9, 0x11ce254a, 0xeb54a78d, 0x4a8f1924, 0x1592a2c7, 0x1ead74a9, 0x124a935f, 0x8a64d1a7, 0x951ad944, 0x9d26473a, 0x54a6c9d2, 0x82d924f3, 0x529f374a, 0x3c647a91, 0x4a8b1d2a, 0x84d1a792, 0x1ae1448a, 0xa64a6a95, 0x73c9d29d, 0xd929eb54, 0x4fb74a84, 0x64a89152, 0xab1d2a44, 0x92a547c7, 0xd126a960])
set_option maxRecDepth 10000 in
def packedNum_224 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6a425522, 0x2916a616, 0x6a6a4da7, 0x26da6899, 0xa9ed52a7, 0x66a816c, 0x91166650, 0x66a9a99a, 0xa559aa8c, 0x922d934a, 0xe174a465, 0x4a668d22, 0xd529a27, 0x2a9c64a8, 0x136a8b5d, 0xa6a8da2f, 0x9baa7a54, 0xa2345aa8, 0x55aa4d36, 0xaa18aa9b, 0xba2f936a, 0xb236aac5, 0xda8ad969, 0x1c2abb6, 0xaac97cab, 0xa368c04d, 0xab4d169b, 0x4d2ad870, 0xae354a98, 0x24abad92, 0x4a591a91, 0xd1b1174a, 0xca54a708, 0x4a78dd29, 0xb5d2af46, 0x1a9924a8, 0x174abe59, 0xa9c91293, 0x191de254, 0xb0c74ac1, 0x74ac5592, 0xa8492b1d, 0x5a309366, 0xd236ab85, 0x577a9129, 0xed566434, 0x2b0b5da8, 0x924ac81c, 0xa4e551aa, 0x492ae964, 0x311366ac, 0x44a768da, 0xca9baa7a, 0x56af345a, 0x1b5da90d, 0xcacc9f2b, 0x15f2b3b7, 0x2b4824ad, 0x819ad45b, 0xa5859994, 0x19ab5b66, 0xb6d66ad9, 0x546d249a, 0xdc59a969])
set_option maxRecDepth 10000 in
def packedNum_225 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x36a0245a, 0xe265ad69, 0x4ade9b69, 0x449ab835, 0x69ea356d, 0x24da8891, 0xabc956b6, 0xdbab8354, 0xb9062ae2, 0x6e6d649a, 0x7c8d6b99, 0xb6a2a65a, 0xa870ae89, 0x6aec5f2b, 0xe8d5b612, 0x2bba45a7, 0x234af01c, 0xaf2d52b7, 0x4d2bd364, 0x971648c6, 0x44af65d2, 0xaed52b7b, 0xd2be4649, 0xf564afb1, 0x6aff5d2b, 0x84d1b692, 0x6bc9568c, 0x245a828d, 0xa8e95600, 0xd12be25d, 0xc00709b6, 0x548ca4d2, 0xf4592979, 0xd1b7126a, 0x12358cc4, 0x5aa6916a, 0xc976a425, 0xab8344af, 0x27cb02db, 0xb06df2c1, 0x1c2c257c, 0xc317cb0a, 0x658da4da, 0x101c2c3b, 0x9ac497cb, 0x52656de4, 0xcb161c2c, 0x89b2c617, 0x2c6b7c80, 0xd7cb1d1f, 0x80899ac7, 0xdb6c8365, 0xb8124a94, 0x54aa8911, 0x89d2b2a, 0xf2c88708, 0x9a7cb245, 0xc9e2db2c, 0xb5f2ca47, 0x6cb265b2, 0xb66a949b, 0x8dc4d278, 0xd52b8b44, 0x78b74b02])
set_option maxRecDepth 10000 in
def packedNum_226 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x448de492, 0xe25528d9, 0xd2cba646, 0xc3649249, 0x4a6b1d2c, 0x491cf57, 0x9bc1348e, 0xa46a3851, 0xb3495acc, 0x156cdb46, 0xce45da77, 0x24b3a1c2, 0x3c952389, 0x92cfa64b, 0xe9446e64, 0x48e45528, 0xa9d2cca6, 0x2d036474, 0xd74a7b1d, 0x6e84924f, 0x519c2934, 0xcba46a3c, 0x46b3c95a, 0x85156d0b, 0xc2d145da, 0xa924b461, 0x4b34951b, 0xe512cfa6, 0x1c3154a3, 0xb64b3699, 0xa891d2d0, 0x5e1ead74, 0xbb124b49, 0x468e84d1, 0x4a5ba901, 0x1acc246b, 0x4455b40d, 0xcb4d176a, 0x11f2d397, 0x2d4d7cb5, 0x9346ee49, 0x7125123a, 0x9d2d5264, 0xd5b64b38, 0x64b44dd2, 0x4d1d2d64, 0x9ad6964b, 0x9348f84, 0x66f65129, 0x6916d694, 0x6d724db3, 0xa6db3099, 0xa9ed52d7, 0x512d8356, 0x91154b62, 0x7cb5c992, 0x671d2d93, 0xd2a9574b, 0x19448fa4, 0x471e5529, 0x9d2cba3, 0x2d0b54b3, 0x144aa719, 0xb64d7292])
set_option maxRecDepth 10000 in
def packedNum_227 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x592da464, 0xd8254b6b, 0x7cb6c9f2, 0x711f2dbb, 0xf2dc97cb, 0xdd7cb74d, 0x4b78512d, 0xd1d2dec6, 0x2df26488, 0x564b7f19, 0x6fc49223, 0x55292944, 0xcca348fe, 0x74b36952, 0xbd192d03, 0x92e0070a, 0xd2346fe4, 0x4b829f2c, 0xc4d1c012, 0x2e117c8f, 0x14670249, 0xb5e91a93, 0x1b6b1c65, 0xc1124b87, 0x7cb60911, 0x6492e22, 0xda409367, 0x3365b388, 0xb86db6d, 0x8492e287, 0x29394470, 0x136b8c5f, 0xa5051a41, 0xd56cea36, 0xe4365b8e, 0x60b93196, 0x64d2e38, 0xb2cf2349, 0x4060b94d, 0x4b961c2e, 0x49f2cfa3, 0x283b6c84, 0x3649084d, 0xa0edd2e5, 0x9f2e4860, 0xc746c84e, 0x74a52512, 0x54512c74, 0x92e625ca, 0x7564b9b1, 0x6b9e18ae, 0xd1969594, 0x6e846db9, 0x365b9ad1, 0xba2db6e7, 0x512e9264, 0xe9954a58, 0x64b989f2, 0xd91d2ea3, 0x9aead74a, 0x69347284, 0x690e5129, 0x2916e914, 0x6ea24db4])
set_option maxRecDepth 10000 in
def packedNum_228 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x26db4099, 0xae0d52eb, 0xd52ebb56, 0xec27cbae, 0x7cbb2df2, 0xb65f2ed4, 0xf2ee27cb, 0xf144bbb5, 0x4bbf192e, 0xd928c47, 0x2f0c64bc, 0x924a3159, 0x90a4d1ca, 0x4d2f117c, 0x9714690c, 0x55bacd1a, 0xc7176bf4, 0x1245134b, 0x237cbaed, 0x472c49af, 0x48d64593, 0x6d3265b4, 0x870bc69b, 0x9184d2f2, 0x5f297944, 0xcb926bcc, 0x35a60519, 0x80956d1a, 0x96e5a65b, 0xc124bcf1, 0x4b82951c, 0xe1821126, 0x286b7cbc, 0x944b291b, 0xb291d298, 0x51af4052, 0xdac55a64, 0x45bd3176, 0x6a996da2, 0x92f526db, 0x22547324, 0x484e992e, 0x8d524893, 0xa86b64bc, 0x355b548d, 0xbd6d76d6, 0x956d5a35, 0xf625db58, 0x6cbda0d2, 0x760a6f72, 0x9af7a666, 0x8c66be0d, 0x5be559af, 0x65169993, 0x6f794d73, 0x165b2e55, 0xbe65b649, 0x496fa354, 0x9a135928, 0x4d738516, 0x30556f81, 0xbafab54b, 0xa925becd, 0xd73a5164])
set_option maxRecDepth 10000 in
def packedNum_229 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa596f894, 0x2fb96da6, 0x266be895, 0xbead52fc, 0x496fc862, 0x9b14592c, 0x6d73c596, 0xf69bafd1, 0xf2fe070b, 0xb925bfa9, 0x5bfc5164, 0xe1c29b95, 0xb0027cbf, 0x465c0291, 0xa704d701, 0x5364c145, 0xcc955c06, 0x6d74a596, 0x8d53009, 0x169c935c, 0x294d7685, 0x4b365570, 0xf1670335, 0x64d125c0, 0x14576e4d, 0xa765969d, 0x9130416d, 0x4a66c08, 0x70c0cd13, 0x169f3050, 0x564d925c, 0x6834c185, 0x9c1c9b30, 0x69999902, 0xb07b66c0, 0xd66c2119, 0x75849708, 0x5169e135, 0x794d93a, 0x54b40557, 0x26dbb093, 0x15d6925c, 0x814d93c5, 0xda7a5970, 0x89530a16, 0x30aa66c0, 0x62c24d5, 0x75c4970b, 0x5969f145, 0xb96d93e, 0x70c309bb, 0x349f30c8, 0x15d7925c, 0xf955c365, 0xcc381c29, 0x691b0ea7, 0x70f465be, 0x145a804d, 0xc3e535e6, 0xd52d0955, 0x10c59c40, 0x35760497, 0x82515e79, 0xb6a1165a])
set_option maxRecDepth 10000 in
def packedNum_230 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa244c445, 0x4c4699af, 0x81c31034, 0x712a7cc4, 0x15576249, 0xc4e09313, 0x11314034, 0x15054c52, 0x6c7a0573, 0x58db315a, 0x5b16c6cc, 0x2a667a05, 0x6c3ed9b0, 0xf59b1746, 0x2d256ac5, 0x164a8651, 0x7a8515e8, 0x5971714d, 0x1816da88, 0x54c0c953, 0x63167103, 0x1719062c, 0x9962a8a5, 0xc7aa5971, 0xa5b71a16, 0xb1b16ec6, 0x36ec6e9b, 0xc731bb1c, 0x1c31d56e, 0x1e17cc76, 0x7cc7a9f3, 0x7f1f31f3, 0x171d568c, 0x214dc805, 0x5a8c556d, 0xe9d31d46, 0x310b74c0, 0x674c635d, 0xc821c31d, 0x9f1ee96c, 0x21b7cc84, 0x7cc891f3, 0xba59b22d, 0xb7234657, 0x9124a931, 0x49544d1d, 0xa5d2d295, 0x5d99257b, 0x9459564d, 0xa90596a3, 0x9132396d, 0x9344bea, 0x70c9117b, 0x945f3248, 0xf325a7cc, 0xcc6cc98d, 0x5c9b5f31, 0x25772715, 0x31cc56a9, 0xb44bec91, 0xc9119309, 0x9531cc74, 0x4264bee, 0x54c9e9d3])
set_option maxRecDepth 10000 in
def packedNum_231 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44d930a3, 0x5328374c, 0x3c64c611, 0xca31d32, 0xa9132907, 0x311a54c2, 0x70ca699, 0xbf09132a, 0x99304a54, 0x2a97cca6, 0x7ccad1f3, 0x965532bd, 0xd1fc164a, 0x4b64bda8, 0x47f00931, 0xa5931484, 0x32c364b5, 0x96ccb35a, 0xc58d71fd, 0xd92f7234, 0x2c264c58, 0x70cb55a3, 0x185f32d8, 0xd32e5688, 0xd574cb29, 0x5cb99d32, 0x9972ea4, 0x32f26dbe, 0xa66cbed5, 0xcc0d9b2e, 0x59b30c66, 0x31d6acc5, 0x34cc85f3, 0xe09d2f7a, 0x9330354b, 0x1574ccb1, 0x4be28db3, 0x2d172fa5, 0xb32b55cc, 0x365be48d, 0xcccdb731, 0x4d333870, 0x34354a98, 0x64cd2df3, 0xd75a3353, 0x1736135c, 0x7155a9a5, 0x4cdb152d, 0xedf33735, 0x6a7135cd, 0x14d77851, 0xb5e5972f, 0x49f38364, 0xde935978, 0x3dcb04dd, 0xd051f2f9, 0x5ea7955c, 0x915dce25, 0x7c0c8d73, 0xa8f73523, 0xefaa45cd, 0x24dcdc91, 0xce695f38, 0x552a8144])
set_option maxRecDepth 10000 in
def packedNum_232 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3a3647f6, 0x64cd4993, 0xeb5a33a3, 0xf33b070c, 0xbd68c7cd, 0xccf05f33, 0x51f33ca7, 0x335a74cf, 0xe74ceb5d, 0xb6259b3b, 0x19b36266, 0x3dc6ab67, 0x45cf959b, 0x66596a89, 0x173e96db, 0x9165cf85, 0x4cfc5b6a, 0x857336a5, 0x2f9a34cc, 0x574cfe9d, 0xd02d5340, 0x5165e935, 0x3294d800, 0x6daa6597, 0xe88d3411, 0x5afaa54b, 0x344d029, 0xcce8d1b1, 0x8df34197, 0x342d7cd0, 0xc64d0cd1, 0xd111d343, 0x19344a64, 0x44564d15, 0x7cce2953, 0xee8db45a, 0x1739254b, 0xf34dc60d, 0xd04d573, 0x8d34607, 0x339a54bf, 0x945d1a9f, 0xd1c596aa, 0x8db4796d, 0x48365bf2, 0x60d22db7, 0x241c3470, 0xf20196cd, 0xa37cd269, 0xcd2b1f34, 0x659b2e57, 0x6fd23680, 0x36dd2cd9, 0xd1e1c263, 0x5d2ab144, 0x48060806, 0x7cd2e1c3, 0x329f34c1, 0xf31c36cd, 0xbd7cd351, 0x5aae5173, 0xc5b74d96, 0x31c36698, 0xa34d221c])
set_option maxRecDepth 10000 in
def packedNum_233 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc70dd2fd, 0x556ac145, 0xfe236cb6, 0x44cecd56, 0x18552ac9, 0x52fea348, 0xf236c7cd, 0xd98ed16f, 0xe5174e34, 0x74e94d98, 0x946ab455, 0xbfe8daad, 0xd9733a46, 0x4fc55d3c, 0x60d41197, 0x425f34f0, 0xd321b6c8, 0x1b74c008, 0x4d3e1832, 0x912ae14, 0x350c6ccd, 0x70d4018, 0xaba51351, 0x1b21317c, 0x34a44d2b, 0x74d43193, 0x465734ac, 0xd300a34d, 0x2d74d48d, 0x5d48d1b5, 0xd1b752c6, 0xb53862d4, 0xb65c048d, 0xd50db752, 0x8d35197c, 0x54a54c06, 0x64c1edd3, 0x575d3554, 0x5356364d, 0x1925d5ad, 0xd990515e, 0xc5975514, 0x35716dab, 0x244c088d, 0xd5891b03, 0xd5b09354, 0x5797cd5a, 0x7cd60df3, 0x645f358c, 0xf359a7cd, 0xaa44d695, 0x4d6d1935, 0xed934447, 0x35c464d6, 0x124d1159, 0xb84551e2, 0x91210964, 0x56b44cdc, 0x70d731b3, 0x98df35d0, 0x134d46cc, 0xcc64cde9, 0x6d351d35, 0x5156af94])
set_option maxRecDepth 10000 in
def packedNum_234 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x75dc5dac, 0x165ac051, 0xd785b6b1, 0x515e2925, 0xb1965ac2, 0x44d7a5b6, 0x8c493382, 0xf338a447, 0x4236d7c9, 0x5ce49130, 0xed575734, 0x35eb5dc8, 0xa34d7e1c, 0xce691304, 0x4976027c, 0xb214578e, 0x65b8a556, 0x148db511, 0x935d365c, 0x31547904, 0x484c592e, 0x8d9305a3, 0xb60852c9, 0xb55c188d, 0xd84d766a, 0x5566a135, 0x6195d9aa, 0x64ad2553, 0x1a912719, 0x9314264c, 0x40349c60, 0xc9cc5b31, 0xc8d315a5, 0x315a64c1, 0x364ba459, 0xd8b5a362, 0x5a362364, 0x63870d8d, 0x689ea5f3, 0x8add3645, 0xd363574d, 0x4a66d919, 0x6d92d9b5, 0x759b6546, 0x765d6ad5, 0xa65d9291, 0xd989b707, 0x8d766b54, 0x65245c20, 0x54d54957, 0x228d766b, 0xb755a65c, 0x5144d9c9, 0x49cc552b, 0x15a367b6, 0x356264da, 0xd68d9ed9, 0xda41c368, 0x5a31ea7c, 0x68374da7, 0x74da35d3, 0xa659b69e, 0x9b6a366b, 0xad66dab1])
set_option maxRecDepth 10000 in
def packedNum_235 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5dad5aae, 0x8516b593, 0x2ea155da, 0x945daed5, 0xad85976a, 0xd536c16d, 0xb6945dae, 0x6dbaa596, 0xb41c36c9, 0x52b7134d, 0xe37cdb6d, 0xcdbad536, 0xe4d76f37, 0x66b945ad, 0x155d9853, 0xdbed52eb, 0x4d61a127, 0x621379b6, 0x47d9a4f7, 0xe05576d9, 0x7770157a, 0x235dc25, 0xdd9e8df1, 0x49176ba3, 0x76ea47c2, 0x257dbe93, 0xdc0d5371, 0x8d771b7c, 0x18245c28, 0x55db0937, 0xc2d53572, 0xd372070d, 0x1354c2a8, 0x5dcadf37, 0xc596b914, 0x77396ddc, 0x265c2c8d, 0xdd29b774, 0x1c373060, 0x7616cdd4, 0x7cdd69f2, 0xdb1f3763, 0x9b6457cd, 0xba359d85, 0xdddc9970, 0xe1c21aa6, 0x2b9944dc, 0x609d85d, 0xdde1c374, 0x9b37817c, 0x78b7cc6e, 0x7cde51f3, 0xe851769d, 0xb779965a, 0xba6686a5, 0x4dd21c31, 0xe9d30c23, 0x6ba945c6, 0xa35d8e55, 0xda49570c, 0x552bb144, 0xd2349ea, 0x35c7a953, 0x6c9170da])
set_option maxRecDepth 10000 in
def packedNum_236 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x177a24d8, 0xa94d86c5, 0x6aee5577, 0x88d6bc14, 0xb7b265c3, 0xc55db4d1, 0xdf11977b, 0x5f37b060, 0x2126ca0c, 0x74c3a8d3, 0xee183212, 0x12bc944d, 0xcc6cdb6d, 0xdf01837, 0x45137d07, 0x28597caf, 0x344ddb1b, 0xdf31936e, 0x91b76c74, 0x40465cfe, 0x62df71b7, 0x3c8d77e0, 0xb740265c, 0xb134dfa9, 0x4bc45526, 0x29128316, 0x36eb44d0, 0x870dfd1b, 0xc969f37f, 0xd137946c, 0x7f464dbc, 0x46de51d3, 0xff196bd9, 0xd78046da, 0xe1459b24, 0xdafc596b, 0xed138096, 0x6be945db, 0x16dafe59, 0x9c04d381, 0xdf370344, 0x11235e06, 0x55d04917, 0x297723a, 0xc370b44e, 0x1a34e081, 0xcdc4d131, 0x24d782b7, 0x6c01459c, 0x165bca55, 0xc488d77d, 0x4d37fa65, 0xf31549c4, 0x34a16592, 0x9699312a, 0xd783052c, 0x255c4c8, 0x5e0e9762, 0x5561f92, 0x38415d88, 0x17ce121c, 0xd269b2c6, 0x95345a44, 0x49a74d7c])
set_option maxRecDepth 10000 in
def packedNum_237 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7ce141c3, 0xd8db2c91, 0x5371b44d, 0x6374e06d, 0x5c9e8db7, 0x6db728b6, 0x728235e1, 0x26dca299, 0xb0a51786, 0x8db84965, 0x72345ca4, 0x65e08d57, 0xc51386b, 0x82c6164b, 0x7070e1a1, 0xcca68d38, 0x2db34ca7, 0x372b44de, 0xb74e0ad5, 0xa224db78, 0xdb689365, 0x88062e1e, 0x65b0e517, 0x225b6891, 0x96c4145e, 0xa235e145, 0x5d189172, 0xc9975fa5, 0x2c4944e1, 0xa44b2459, 0xd8095346, 0x49b4ca64, 0x25265892, 0x62e249b6, 0x14517898, 0xb625165b, 0xa95ce285, 0xce2a5138, 0xc5538b25, 0x38b034e2, 0x95ce2a09, 0xe2e8d38b, 0x9138c248, 0x8c054e30, 0x5ce2e093, 0x328d38c9, 0x138d248e, 0xd054e34d, 0xce320938, 0x65538d94, 0x38e238e3, 0x44e3855, 0xe360938e, 0x9138e934, 0x8e956e3c, 0x56e3c56b, 0x40d5b8fa, 0x6b90c56e, 0x1b54e451, 0x4e42d939, 0xe8d39245, 0x392b54e3, 0xa54e4d15, 0xe4299391])
set_option maxRecDepth 10000 in
def packedNum_238 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x91392b54, 0x92254e40, 0x54e4cd53, 0x5115393b, 0x5394b54e, 0xfa64e551, 0x4e56d538, 0xb1939636, 0xb93926e5, 0xa45e524a, 0xe5893792, 0x49b97060, 0x9512ae50, 0x45e568d7, 0x5a937932, 0x5397b54e, 0x3954e611, 0x4e5e9539, 0x9539415, 0x394a54e6, 0x254e62db, 0xe64db395, 0x1838e924, 0x8f234e64, 0x54e3e593, 0x404d399b, 0x5395954e, 0x934e66d, 0x4e444d39, 0xa5539193, 0x397a34e4, 0x154e484d, 0xe608d393, 0x8e399b44, 0x9a154e62, 0x54e6a953, 0x6ed539b2, 0x939c254e, 0xa136e40d, 0x5e6c4eb9, 0x2d379234, 0xb9d060e7, 0x93ae6a4d, 0xe708db9b, 0xd3793345, 0x9ca64e76, 0x36e76d93, 0x7a8eb9e2, 0x3794345e, 0xf936e7cd, 0xde54d179, 0x84d7a034, 0x7a093de7, 0x15de6a55, 0xe8649ba1, 0x9779ba55, 0x9e144e88, 0x54e70993, 0x8a18395b, 0xeba1136e, 0x6b55e884, 0x6e8cd779, 0x4ab9f12, 0x79da55e8])
set_option maxRecDepth 10000 in
def packedNum_239 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x860e8c97, 0xe908dba3, 0xd17a4a3a, 0xa534de60, 0x54e78553, 0x7a553a42, 0x93a4b54e, 0x5264e7c5, 0x4e7e553a, 0x2553a026, 0x39a124e8, 0x244e6a59, 0xe86553a4, 0x4d3a5a54, 0x9b234e96, 0x64e6e993, 0x909139c1, 0xd399b54e, 0xd964e724, 0x4e948d39, 0xa5539d13, 0x39a154e8, 0x954e98d5, 0xe9ad539a, 0xd53a6254, 0x9b154e9a, 0x54e9d1b3, 0x9e9b39b9, 0x838e934e, 0xf144e9e1, 0x4e3e4d38, 0xd539c15, 0x390164ea, 0x944ea0d5, 0xe4455390, 0x59391944, 0xa6244e48, 0x44e9c923, 0x4c593929, 0x13a6a44e, 0xe154ea0d, 0x4ea2d539, 0xe5139e95, 0x394164e4, 0x954ea2d1, 0xea4d539f, 0x59394944, 0xa9244e54, 0x54e82553, 0x84593a9c, 0xd7aa364e, 0x9a3dea28, 0xde9a917a, 0x6553aa24, 0x3a2164e8, 0xa44e5659, 0xea0d53a8, 0x59396144, 0xaa244e5a, 0x54e5c513, 0x90553a39, 0x53aab54e, 0x7944e925, 0x4e605939])
set_option maxRecDepth 10000 in
def packedNum_240 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2953aab4, 0x3aab54ea, 0xa6ceac5b, 0xeb0db3ab, 0x5b3acc6c, 0xadc6ceb4, 0x60eb4183, 0xbad83ae3, 0xb3af360e, 0xea6ceb85, 0xcebcdb3a, 0x6183acc6, 0x3a9254eb, 0x944eb0db, 0xeb099398, 0x8d3a9a54, 0xa6a54e98, 0x6ceaad13, 0xc0db3afa, 0x83b0a60e, 0x1260ebe1, 0xcec25b3b, 0xdb3b126, 0x3b1c6ceb, 0xb60ec018, 0xe96553b1, 0x953acc6c, 0xa7344eb2, 0x6cec85b3, 0x9e8d3b2c, 0xb3b326ce, 0x9144eced, 0xec81439, 0xc143b286, 0x3b3850ec, 0x254e6659, 0xeaad13a8, 0x173acc6c, 0xac36ceb3, 0x56eb0db3, 0xd256bb41, 0x5bb5256e, 0x6456ed6d, 0x4edb16bb, 0x8d93b735, 0x3b7c54ed, 0x944ed04d, 0xed44d3b4, 0x153b8354, 0xb7154ee3, 0x54ed8593, 0xd6513b83, 0x53b7954e, 0x9354ee2d, 0xcee7153b, 0x4d53ba16, 0x3b9b54ee, 0xb54ed459, 0xed4593ba, 0x493bb354, 0xb4934ed0, 0x54ed6493, 0xec953ba9, 0x93b6124e])
set_option maxRecDepth 10000 in
def packedNum_241 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7124eda4, 0x4e4e4d3b, 0xe493b825, 0x394134ed, 0xa54eea51, 0xeeed53b8, 0x497bc454, 0xb912de5e, 0x4dee0517, 0xf2183bb9, 0xb798125e, 0xb135ee64, 0xdee2517b, 0x4db3bc14, 0x3bd060ef, 0xa54ee84f, 0xed6d93bd, 0x4ebbe136, 0xb7b45efa, 0x60efcd37, 0xf8553bf8, 0x53c0254e, 0xb54efa5, 0x6ef64dbc, 0x28ebc023, 0x7b8b45f0, 0x164f04d3, 0xf04d93bf, 0x8dbc1a54, 0xb9b45f06, 0x64f08d37, 0xf6593c23, 0x539e244e, 0xd964eead, 0x4e90913b, 0x8493bb35, 0x39e144ef, 0x924f0099, 0xefa4d3c2, 0x493c0b64, 0x9f134efc, 0x24f04993, 0xc953bf9, 0xdbc3050f, 0x423af0e8, 0xdef0d17c, 0x4d7c4b4, 0x7c513de9, 0x95df0055, 0xf16497c3, 0x577c0955, 0xa5125f10, 0x55f084b7, 0x12577c11, 0x53c6060f, 0x2954f149, 0x4f16d53c, 0x2513b413, 0x3b5134ed, 0xb54ef655, 0xed6593c6, 0x513c6b54, 0xb6954ed8, 0x54ef8553])
set_option maxRecDepth 10000 in
def packedNum_242 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xfa553c73, 0x13c7c6ce, 0x7964edc5, 0x8f1c913b, 0x553c7a4, 0x3c8354f0, 0x354f1c95, 0xf02553c8, 0x183c8a6c, 0xb8144f22, 0x44ee2593, 0x20d13c6a, 0x53c1954f, 0x9354f24d, 0x4eae9b3c, 0x6593b914, 0x3c9344ee, 0xa64ee851, 0xeea593ab, 0xd13c6a54, 0xbb164ea2, 0x44f1a953, 0x1c8d3aab, 0x53a8a44f, 0x2954f20d, 0x4eb31b3c, 0x2d53c7a4, 0x3acc5ceb, 0xb54f0e55, 0xf10553c9, 0x593bb944, 0xc9b44ef0, 0x54f14553, 0xaa8d7ca3, 0x17ca23de, 0x9a4df209, 0x4f16553c, 0x8553bc94, 0x3ca354f1, 0x36cf2a9b, 0xf2e583cb, 0x9b3cb96c, 0xcc36ceae, 0x60f331b3, 0x2c183ca8, 0x83cc260f, 0xd16cf329, 0x4f371b3c, 0x89b3c8a3, 0x3ceb6cf3, 0x50ef451, 0xf36183cd, 0x143ce050, 0xaba6cf3a, 0x54eae9b3, 0xd0593cf1, 0xd3cfa54e, 0xe144f404, 0x4f428d3b, 0x5539e24, 0x38e964f4, 0x134f4495, 0xe68513cf, 0x913d1a34])
set_option maxRecDepth 10000 in
def packedNum_243 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd0954e90, 0x34f46953, 0x6a513cf9, 0x13d1234e, 0x935f009, 0x5f484f7d, 0xa577cf95, 0x3d2154f4, 0x124f4c9b, 0xf3e593cf, 0x933d1a44, 0xd0124f4c, 0x64f42513, 0x4a4d3d12, 0x83a1144f, 0x414cf4e1, 0x4f505b3d, 0x64d7d4a5, 0x7d493df4, 0x15df4455, 0xf548d3d5, 0x183c3a44, 0xcf154f56, 0x54ed0593, 0xd4493d63, 0x53cf954e, 0x5924f5ad, 0x4f58953b, 0x8493d6b5, 0x3b6924ed, 0x964f4055, 0xf5cd538e, 0xd53d0954, 0xb7124f5e, 0x44e4e4d3, 0xa2d13c72, 0xd3b7924e, 0x7244e504, 0x4f5ed13d, 0x45538f92, 0x3d8354f4, 0x254e4049, 0xf60d53d7, 0x49390924, 0xd1954e44, 0x24f62d53, 0x5e4d3919, 0x13a6244e, 0x2124eaad, 0x4e604d39, 0x2d13d624, 0x3d7a54f6, 0x924f62d5, 0xee04d392, 0xd13a6a44, 0x93124f20, 0x44ee24d3, 0x60d13d6a, 0x53d9060f, 0x9c54f485, 0x4f4a593d, 0xa49bda36, 0x7d7a35ee, 0xa45f668f])
set_option maxRecDepth 10000 in
def packedNum_244 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf68937d6, 0x4d3d9a54, 0xd6234eec, 0x44f5a953, 0x6a5b3d8b, 0xd3da860f, 0xb354f644, 0xf6ed93d, 0xe143db05, 0x3dc060f6, 0x234e5649, 0xf5e913d7, 0x493d8354, 0xaa244e58, 0x44e5a493, 0x5c493da2, 0x93d3954e, 0x4954f705, 0x4f72d53d, 0x4183dcb5, 0x3d5154f7, 0x926f76d5, 0xf628d799, 0x917dca3d, 0xdda4df60, 0x60f785b3, 0x748d3de0, 0x93deb54f, 0xe850f7cd, 0xf7c143d, 0xe4d3df86, 0x3c9b44ee, 0xb44ef04d, 0xef24d3dd, 0x593d5954, 0xafa6cf7e, 0x34f2cdb3, 0x68513cf1, 0x93d6354e, 0xf934ef64, 0x4e6a513c, 0x4d3d6b5, 0x3be144f4, 0x60f5cd5, 0xf424d3e0, 0xd539e144, 0xbf124f5e, 0x24e7c4d3, 0x82953bf9, 0x43e1264f, 0x1050f821, 0x4f86183e, 0x44d39c12, 0x3c0144f4, 0x934f60d5, 0xe90513d1, 0x493d8b54, 0xa5134e72, 0x54e74493, 0x86993e02, 0xd39d924f, 0x2134f044, 0x4f48513e, 0xa4d3d9c5])
set_option maxRecDepth 10000 in
def packedNum_245 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3a1144f4, 0x154f68d9, 0xf4c513e2, 0xdb3ac354, 0xac36ceb0, 0x34e8a493, 0x8c493e02, 0x13a3924e, 0x3134f4e5, 0x4f828d3c, 0xc9b3e123, 0x3e1a34ec, 0xc54f504d, 0xeae9b3ab, 0x4d3e2a54, 0xe2944f52, 0x6cf72d53, 0x544d3aba, 0x53c3944f, 0x4934f76d, 0x4f184d3c, 0xadb3d594, 0x3e316cf3, 0x354f8ed5, 0xf8e953e4, 0x533e4354, 0xa6135f8c, 0x55f8e4f7, 0x92577d61, 0xd7c6925f, 0x413de9a4, 0xdf5a557e, 0x2953e515, 0x3e5354f9, 0x26cf9618, 0xf98183e6, 0x5b3e694c, 0xe7354f9a, 0x3df1c4d7, 0x5c557e71, 0x53e795df, 0x8935fa0d, 0x5fa04f7a, 0x2577d795, 0x3e7a44fa, 0x60fa2d1, 0xfa6d53e9, 0xd53e7254, 0xa8125fa6, 0x3df204d7, 0x60557e99, 0x53ea15df, 0xa354f9e9, 0xcfaa183e, 0xc183eb26, 0x7ebb54fa, 0x93deaa4d, 0xf62557eb, 0x913ec15d, 0xec344f92, 0x54fb2183, 0xaed53e82, 0x53e8a54f, 0xd16cfb0d])
set_option maxRecDepth 10000 in
def packedNum_246 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcfb71b3e, 0x89b3ab16, 0x3eeb6cfb, 0x60fbd1b, 0xfb8583ed, 0x183ee960, 0xef160fb6, 0x44eb45b3, 0xa8d13e52, 0x13edc6cf, 0xca54faa9, 0xfbe993e, 0x183ef85, 0x3e5a44fc, 0x264fa495, 0xfc2d53f0, 0x8d7f1364, 0xe4245fc2, 0x54fc4937, 0xc2953f1b, 0xb3f1b54f, 0x3124eac5, 0x4ead193e, 0x953e3a3, 0x3f1b44f9, 0x354f644d, 0xfc8143f2, 0x153e2154, 0xf2935fcb, 0x5df66557, 0xa84d7f31, 0x57f113de, 0x395df685, 0xdfa28d7f, 0x4917f323, 0x3f3a4df9, 0xa54fd018, 0xfcc953f2, 0x8d3ab16c, 0xe5254f92, 0x6cfb0d13, 0x968d3ab1, 0xb3f4254f, 0x536cfd29, 0xcf6a513f, 0x91b3f596, 0x3e6234fd, 0x60fd218, 0xfd6143f5, 0x5b3f6060, 0xdb144ec8, 0x44fc8913, 0x70513db9, 0x93e6924f, 0xb16cead1, 0x4fdad53a, 0xa913e723, 0x3e9b54fd, 0xa34eac5b, 0xfa2913e7, 0x1b3ea354, 0xf3a44fd9, 0x44fa48d3, 0xdcd53f42])
set_option maxRecDepth 10000 in
def packedNum_247 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x53f6a54f, 0x7b54fdcd, 0x5fdc8d7f, 0xe937e9a4, 0x3e2954fd, 0x354fe0d5, 0xfe04d7f8, 0x577dc955, 0xf8b54fe2, 0x54f744d3, 0xe4143f93, 0xf7c9935f, 0xd955fde4, 0x5fe6577d, 0x28f7ec23, 0x7ea245fe, 0x60fe693, 0xfaa8d3fa, 0x9b3fa354, 0xfb36cfea, 0x6cf78513, 0xf11b3fb9, 0x83eb234f, 0xb060fea1, 0xfee143f, 0x45b3fc06, 0x3de944f3, 0x144fe4d1, 0xf7e513df, 0xd13fc46c, 0xeca34fe6, 0x6cfe8d13, 0xecdb3f4a, 0xd3efa34f, 0xca44fc08, 0x4ff2913f, 0x2913fca3, 0x3fc944ff, 0x954ff291, 0xff4913fc, 0x4d3fd244, 0xfd144ff4, 0x44ff4513, 0xf4553fd2, 0x93fd124f, 0xff24])
set_option maxRecDepth 10000 in
def packedNum_248 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_194, packedNum_195, packedNum_196, packedNum_197, packedNum_198, packedNum_199, packedNum_200, packedNum_201, packedNum_202, packedNum_203, packedNum_204, packedNum_205, packedNum_206, packedNum_207, packedNum_208, packedNum_209, packedNum_210, packedNum_211, packedNum_212, packedNum_213, packedNum_214, packedNum_215, packedNum_216, packedNum_217, packedNum_218, packedNum_219, packedNum_220, packedNum_221, packedNum_222, packedNum_223, packedNum_224, packedNum_225, packedNum_226, packedNum_227, packedNum_228, packedNum_229, packedNum_230, packedNum_231, packedNum_232, packedNum_233, packedNum_234, packedNum_235, packedNum_236, packedNum_237, packedNum_238, packedNum_239, packedNum_240, packedNum_241, packedNum_242, packedNum_243, packedNum_244, packedNum_245, packedNum_246, packedNum_247])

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

def m_230 : Nat := 0xaaaa0000
def s_230 : List Nat := [0x22220000, 0xa0a0000, 0xaa0000]
def g_230 : Nat := 0x22a0000
def bds_230 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_230 : KnownBin bds_230 := by intro b hb; simp [bds_230] at hb
theorem sub_230 : ∀ b ∈ bds_230, m_230 &&& b.1 = b.1 := by intro b hb; simp [bds_230] at hb
theorem gl_230 : ∀ b ∈ bds_230, canon b.1 g_230 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_230] at hb
set_option maxRecDepth 10000 in
def f_230 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_230 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_230 : dagCheckRootsF m_230 g_230 bds_230 (dagRefF 1 (dagTraceF m_230 s_230 3 f_230) l_230 0) s_230 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_230_0 : treeBlockF 0 1 (dagCheckNodeF m_230 g_230 bds_230 1 (dagTraceF m_230 s_230 3 f_230) l_230) = true := by decide +kernel
theorem nc_230 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_230 g_230 bds_230 1 (dagTraceF m_230 s_230 3 f_230) l_230) k = true := (fun _ h1 h2 => treeBlockF_at nb_230_0 h1 h2)
theorem lb_230 : LowerBin m_230 s_230 g_230 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_230 sub_230 gl_230 rc_230 nc_230
def m_212 : Nat := 0xaa00aa00
def s_212 : List Nat := [0x22002200, 0xa000a00, 0xaa00]
def g_212 : Nat := 0x2002a00
def bds_212 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_212 : KnownBin bds_212 := by intro b hb; simp [bds_212] at hb
theorem sub_212 : ∀ b ∈ bds_212, m_212 &&& b.1 = b.1 := by intro b hb; simp [bds_212] at hb
theorem gl_212 : ∀ b ∈ bds_212, canon b.1 g_212 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_212] at hb
set_option maxRecDepth 10000 in
def f_212 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_212 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_212 : dagCheckRootsF m_212 g_212 bds_212 (dagRefF 1 (dagTraceF m_212 s_212 3 f_212) l_212 0) s_212 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_212_0 : treeBlockF 0 1 (dagCheckNodeF m_212 g_212 bds_212 1 (dagTraceF m_212 s_212 3 f_212) l_212) = true := by decide +kernel
theorem nc_212 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_212 g_212 bds_212 1 (dagTraceF m_212 s_212 3 f_212) l_212) k = true := (fun _ h1 h2 => treeBlockF_at nb_212_0 h1 h2)
theorem lb_212 : LowerBin m_212 s_212 g_212 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_212 sub_212 gl_212 rc_212 nc_212
def m_201 : Nat := 0xa0a0a0a0
def s_201 : List Nat := [0x20202020, 0xa000a0, 0xa0a0]
def g_201 : Nat := 0x2020a0
def bds_201 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_201 : KnownBin bds_201 := by intro b hb; simp [bds_201] at hb
theorem sub_201 : ∀ b ∈ bds_201, m_201 &&& b.1 = b.1 := by intro b hb; simp [bds_201] at hb
theorem gl_201 : ∀ b ∈ bds_201, canon b.1 g_201 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_201] at hb
set_option maxRecDepth 10000 in
def f_201 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_201 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_201 : dagCheckRootsF m_201 g_201 bds_201 (dagRefF 1 (dagTraceF m_201 s_201 3 f_201) l_201 0) s_201 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_201_0 : treeBlockF 0 1 (dagCheckNodeF m_201 g_201 bds_201 1 (dagTraceF m_201 s_201 3 f_201) l_201) = true := by decide +kernel
theorem nc_201 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_201 g_201 bds_201 1 (dagTraceF m_201 s_201 3 f_201) l_201) k = true := (fun _ h1 h2 => treeBlockF_at nb_201_0 h1 h2)
theorem lb_201 : LowerBin m_201 s_201 g_201 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_201 sub_201 gl_201 rc_201 nc_201
def m_196 : Nat := 0x88888888
def s_196 : List Nat := [0x8080808, 0x880088, 0x8888]
def g_196 : Nat := 0x80888
def bds_196 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_196 : KnownBin bds_196 := by intro b hb; simp [bds_196] at hb
theorem sub_196 : ∀ b ∈ bds_196, m_196 &&& b.1 = b.1 := by intro b hb; simp [bds_196] at hb
theorem gl_196 : ∀ b ∈ bds_196, canon b.1 g_196 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_196] at hb
set_option maxRecDepth 10000 in
def f_196 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_196 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_196 : dagCheckRootsF m_196 g_196 bds_196 (dagRefF 1 (dagTraceF m_196 s_196 3 f_196) l_196 0) s_196 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_196_0 : treeBlockF 0 1 (dagCheckNodeF m_196 g_196 bds_196 1 (dagTraceF m_196 s_196 3 f_196) l_196) = true := by decide +kernel
theorem nc_196 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_196 g_196 bds_196 1 (dagTraceF m_196 s_196 3 f_196) l_196) k = true := (fun _ h1 h2 => treeBlockF_at nb_196_0 h1 h2)
theorem lb_196 : LowerBin m_196 s_196 g_196 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_196 sub_196 gl_196 rc_196 nc_196
def m_285 : Nat := 0xaaaaaaaa
def s_285 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_285 : Nat := 0x22a2aaa
def bds_285 : List (Nat × List Nat × Nat × Nat) := [(m_230, s_230, 4, g_230), (m_212, s_212, 4, g_212), (m_201, s_201, 4, g_201), (m_196, s_196, 4, g_196)]
theorem kn_285 : KnownBin bds_285 := by
  intro b hb; simp only [bds_285, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_230
  · exact lb_212
  · exact lb_201
  · exact lb_196
theorem sub_285 : ∀ b ∈ bds_285, m_285 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_285, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_285 : ∀ b ∈ bds_285, canon b.1 g_285 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_285, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_285 : Nat → Nat × Nat := unpackForestF packedNum_12 5 10
set_option maxRecDepth 10000 in
def l_285 : Nat → Nat → Option Nat := unpackLinksF packedNum_13 packedNum_14 11 4 10 6 5
set_option maxHeartbeats 0 in
theorem rc_285 : dagCheckRootsF m_285 g_285 bds_285 (dagRefF 43 (dagTraceF m_285 s_285 6 f_285) l_285 0) s_285 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_285_0 : treeBlockF 0 32 (dagCheckNodeF m_285 g_285 bds_285 43 (dagTraceF m_285 s_285 6 f_285) l_285) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_285_1 : treeBlockF 32 43 (dagCheckNodeF m_285 g_285 bds_285 43 (dagTraceF m_285 s_285 6 f_285) l_285) = true := by decide +kernel
theorem nj_285_1 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_285 g_285 bds_285 43 (dagTraceF m_285 s_285 6 f_285) l_285) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_285_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_285_1 h1 h2)
theorem nc_285 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_285 g_285 bds_285 43 (dagTraceF m_285 s_285 6 f_285) l_285) k = true := nj_285_1
theorem lb_285 : LowerBin m_285 s_285 g_285 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_285 sub_285 gl_285 rc_285 nc_285
def m_313 : Nat := 0xffffffff
def s_313 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_313 : Nat := 0x577f7fff
def bds_313 : List (Nat × List Nat × Nat × Nat) := [(m_285, s_285, 7, g_285)]
theorem kn_313 : KnownBin bds_313 := by
  intro b hb; simp only [bds_313, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_285
theorem sub_313 : ∀ b ∈ bds_313, m_313 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_313, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_313 : ∀ b ∈ bds_313, canon b.1 g_313 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_313, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_313 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_313 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_313 : dagCheckRootsF m_313 g_313 bds_313 (dagRefF 0 (dagTraceF m_313 s_313 7 f_313) l_313 0) s_313 7 = true := by decide +kernel
theorem nc_313 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_313 g_313 bds_313 0 (dagTraceF m_313 s_313 7 f_313) l_313) k = true := by omega
theorem lb_313 : LowerBin m_313 s_313 g_313 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_313 sub_313 gl_313 rc_313 nc_313
def m_302 : Nat := packedNum_0
def s_302 : List Nat := [packedNum_15, packedNum_16, packedNum_17, packedNum_18, 0xaaaaaaaa]
def g_302 : Nat := packedNum_19
def bds_302 : List (Nat × List Nat × Nat × Nat) := [(m_285, s_285, 7, g_285)]
theorem kn_302 : KnownBin bds_302 := by
  intro b hb; simp only [bds_302, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_285
theorem sub_302 : ∀ b ∈ bds_302, m_302 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_302, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_302 : ∀ b ∈ bds_302, canon b.1 g_302 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_302, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_302 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_302 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_302 : dagCheckRootsF m_302 g_302 bds_302 (dagRefF 0 (dagTraceF m_302 s_302 7 f_302) l_302 0) s_302 7 = true := by decide +kernel
theorem nc_302 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_302 g_302 bds_302 0 (dagTraceF m_302 s_302 7 f_302) l_302) k = true := by omega
theorem lb_302 : LowerBin m_302 s_302 g_302 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_302 sub_302 gl_302 rc_302 nc_302
def m_273 : Nat := packedNum_20
def s_273 : List Nat := [packedNum_21, packedNum_22, packedNum_23, 0xcccc0000]
def g_273 : Nat := packedNum_24
def bds_273 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_273 : KnownBin bds_273 := by intro b hb; simp [bds_273] at hb
theorem sub_273 : ∀ b ∈ bds_273, m_273 &&& b.1 = b.1 := by intro b hb; simp [bds_273] at hb
theorem gl_273 : ∀ b ∈ bds_273, canon b.1 g_273 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_273] at hb
set_option maxRecDepth 10000 in
def f_273 : Nat → Nat × Nat := unpackForestF packedNum_25 5 10
set_option maxRecDepth 10000 in
def l_273 : Nat → Nat → Option Nat := unpackLinksF packedNum_26 packedNum_27 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_273 : dagCheckRootsF m_273 g_273 bds_273 (dagRefF 64 (dagTraceF m_273 s_273 5 f_273) l_273 0) s_273 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_273_0 : treeBlockF 0 32 (dagCheckNodeF m_273 g_273 bds_273 64 (dagTraceF m_273 s_273 5 f_273) l_273) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_273_1 : treeBlockF 32 64 (dagCheckNodeF m_273 g_273 bds_273 64 (dagTraceF m_273 s_273 5 f_273) l_273) = true := by decide +kernel
theorem nj_273_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_273 g_273 bds_273 64 (dagTraceF m_273 s_273 5 f_273) l_273) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_273_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_273_1 h1 h2)
theorem nc_273 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_273 g_273 bds_273 64 (dagTraceF m_273 s_273 5 f_273) l_273) k = true := nj_273_1
theorem lb_273 : LowerBin m_273 s_273 g_273 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_273 sub_273 gl_273 rc_273 nc_273
def m_300 : Nat := 0xffff0000
def s_300 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_300 : Nat := 0x577f0000
def bds_300 : List (Nat × List Nat × Nat × Nat) := [(m_230, s_230, 4, g_230)]
theorem kn_300 : KnownBin bds_300 := by
  intro b hb; simp only [bds_300, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_230
theorem sub_300 : ∀ b ∈ bds_300, m_300 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_300, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_300 : ∀ b ∈ bds_300, canon b.1 g_300 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_300, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_300 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_300 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_300 : dagCheckRootsF m_300 g_300 bds_300 (dagRefF 0 (dagTraceF m_300 s_300 4 f_300) l_300 0) s_300 4 = true := by decide +kernel
theorem nc_300 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_300 g_300 bds_300 0 (dagTraceF m_300 s_300 4 f_300) l_300) k = true := by omega
theorem lb_300 : LowerBin m_300 s_300 g_300 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_300 sub_300 gl_300 rc_300 nc_300
def m_245 : Nat := packedNum_28
def s_245 : List Nat := [packedNum_29, packedNum_30, packedNum_31]
def g_245 : Nat := packedNum_32
def bds_245 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_245 : KnownBin bds_245 := by intro b hb; simp [bds_245] at hb
theorem sub_245 : ∀ b ∈ bds_245, m_245 &&& b.1 = b.1 := by intro b hb; simp [bds_245] at hb
theorem gl_245 : ∀ b ∈ bds_245, canon b.1 g_245 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_245] at hb
set_option maxRecDepth 10000 in
def f_245 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_245 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_245 : dagCheckRootsF m_245 g_245 bds_245 (dagRefF 1 (dagTraceF m_245 s_245 3 f_245) l_245 0) s_245 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_245_0 : treeBlockF 0 1 (dagCheckNodeF m_245 g_245 bds_245 1 (dagTraceF m_245 s_245 3 f_245) l_245) = true := by decide +kernel
theorem nc_245 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_245 g_245 bds_245 1 (dagTraceF m_245 s_245 3 f_245) l_245) k = true := (fun _ h1 h2 => treeBlockF_at nb_245_0 h1 h2)
theorem lb_245 : LowerBin m_245 s_245 g_245 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_245 sub_245 gl_245 rc_245 nc_245
def m_298 : Nat := packedNum_33
def s_298 : List Nat := [packedNum_34, packedNum_35, packedNum_36, packedNum_37]
def g_298 : Nat := packedNum_38
def bds_298 : List (Nat × List Nat × Nat × Nat) := [(m_245, s_245, 4, g_245)]
theorem kn_298 : KnownBin bds_298 := by
  intro b hb; simp only [bds_298, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_245
theorem sub_298 : ∀ b ∈ bds_298, m_298 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_298, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_298 : ∀ b ∈ bds_298, canon b.1 g_298 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_298, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_298 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_298 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_298 : dagCheckRootsF m_298 g_298 bds_298 (dagRefF 0 (dagTraceF m_298 s_298 4 f_298) l_298 0) s_298 4 = true := by decide +kernel
theorem nc_298 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_298 g_298 bds_298 0 (dagTraceF m_298 s_298 4 f_298) l_298) k = true := by omega
theorem lb_298 : LowerBin m_298 s_298 g_298 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_298 sub_298 gl_298 rc_298 nc_298
def m_280 : Nat := packedNum_39
def s_280 : List Nat := [packedNum_40, packedNum_41, packedNum_42, 0xff000000]
def g_280 : Nat := packedNum_43
def bds_280 : List (Nat × List Nat × Nat × Nat) := [(m_245, s_245, 4, g_245)]
theorem kn_280 : KnownBin bds_280 := by
  intro b hb; simp only [bds_280, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_245
theorem sub_280 : ∀ b ∈ bds_280, m_280 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_280, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_280 : ∀ b ∈ bds_280, canon b.1 g_280 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_280, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_280 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_280 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_280 : dagCheckRootsF m_280 g_280 bds_280 (dagRefF 0 (dagTraceF m_280 s_280 4 f_280) l_280 0) s_280 4 = true := by decide +kernel
theorem nc_280 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_280 g_280 bds_280 0 (dagTraceF m_280 s_280 4 f_280) l_280) k = true := by omega
theorem lb_280 : LowerBin m_280 s_280 g_280 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_280 sub_280 gl_280 rc_280 nc_280
def m_239 : Nat := packedNum_44
def s_239 : List Nat := [packedNum_45, packedNum_46, packedNum_47]
def g_239 : Nat := packedNum_48
def bds_239 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_239 : KnownBin bds_239 := by intro b hb; simp [bds_239] at hb
theorem sub_239 : ∀ b ∈ bds_239, m_239 &&& b.1 = b.1 := by intro b hb; simp [bds_239] at hb
theorem gl_239 : ∀ b ∈ bds_239, canon b.1 g_239 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_239] at hb
set_option maxRecDepth 10000 in
def f_239 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_239 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_239 : dagCheckRootsF m_239 g_239 bds_239 (dagRefF 1 (dagTraceF m_239 s_239 3 f_239) l_239 0) s_239 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_239_0 : treeBlockF 0 1 (dagCheckNodeF m_239 g_239 bds_239 1 (dagTraceF m_239 s_239 3 f_239) l_239) = true := by decide +kernel
theorem nc_239 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_239 g_239 bds_239 1 (dagTraceF m_239 s_239 3 f_239) l_239) k = true := (fun _ h1 h2 => treeBlockF_at nb_239_0 h1 h2)
theorem lb_239 : LowerBin m_239 s_239 g_239 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_239 sub_239 gl_239 rc_239 nc_239
def m_277 : Nat := packedNum_49
def s_277 : List Nat := [packedNum_50, packedNum_51, packedNum_52, 0xf0f00000]
def g_277 : Nat := packedNum_53
def bds_277 : List (Nat × List Nat × Nat × Nat) := [(m_239, s_239, 4, g_239)]
theorem kn_277 : KnownBin bds_277 := by
  intro b hb; simp only [bds_277, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_239
theorem sub_277 : ∀ b ∈ bds_277, m_277 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_277, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_277 : ∀ b ∈ bds_277, canon b.1 g_277 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_277, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_277 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_277 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_277 : dagCheckRootsF m_277 g_277 bds_277 (dagRefF 0 (dagTraceF m_277 s_277 4 f_277) l_277 0) s_277 4 = true := by decide +kernel
theorem nc_277 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_277 g_277 bds_277 0 (dagTraceF m_277 s_277 4 f_277) l_277) k = true := by omega
theorem lb_277 : LowerBin m_277 s_277 g_277 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_277 sub_277 gl_277 rc_277 nc_277
def m_270 : Nat := packedNum_54
def s_270 : List Nat := [packedNum_55, packedNum_56, packedNum_57, 0xaaaa0000]
def g_270 : Nat := packedNum_58
def bds_270 : List (Nat × List Nat × Nat × Nat) := [(m_230, s_230, 4, g_230)]
theorem kn_270 : KnownBin bds_270 := by
  intro b hb; simp only [bds_270, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_230
theorem sub_270 : ∀ b ∈ bds_270, m_270 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_270, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_270 : ∀ b ∈ bds_270, canon b.1 g_270 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_270, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_270 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_270 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_270 : dagCheckRootsF m_270 g_270 bds_270 (dagRefF 0 (dagTraceF m_270 s_270 4 f_270) l_270 0) s_270 4 = true := by decide +kernel
theorem nc_270 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_270 g_270 bds_270 0 (dagTraceF m_270 s_270 4 f_270) l_270) k = true := by omega
theorem lb_270 : LowerBin m_270 s_270 g_270 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_270 sub_270 gl_270 rc_270 nc_270
def m_310 : Nat := packedNum_4
def s_310 : List Nat := [packedNum_59, packedNum_60, packedNum_61, packedNum_62, 0xffff0000]
def g_310 : Nat := packedNum_63
def bds_310 : List (Nat × List Nat × Nat × Nat) := [(m_273, s_273, 6, g_273), (m_300, s_300, 5, g_300), (m_298, s_298, 5, g_298), (m_280, s_280, 5, g_280), (m_277, s_277, 5, g_277), (m_270, s_270, 5, g_270), (m_239, s_239, 4, g_239), (m_230, s_230, 4, g_230), (m_245, s_245, 4, g_245)]
theorem kn_310 : KnownBin bds_310 := by
  intro b hb; simp only [bds_310, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_273
  · exact lb_300
  · exact lb_298
  · exact lb_280
  · exact lb_277
  · exact lb_270
  · exact lb_239
  · exact lb_230
  · exact lb_245
theorem sub_310 : ∀ b ∈ bds_310, m_310 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_310, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_310 : ∀ b ∈ bds_310, canon b.1 g_310 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_310, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_310 : Nat → Nat × Nat := unpackForestF packedNum_64 3 10
set_option maxRecDepth 10000 in
def l_310 : Nat → Nat → Option Nat := unpackLinksF packedNum_65 packedNum_66 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_310 : dagCheckRootsF m_310 g_310 bds_310 (dagRefF 11 (dagTraceF m_310 s_310 7 f_310) l_310 0) s_310 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_310_0 : treeBlockF 0 11 (dagCheckNodeF m_310 g_310 bds_310 11 (dagTraceF m_310 s_310 7 f_310) l_310) = true := by decide +kernel
theorem nc_310 : ∀ k, 0 ≤ k → k < 11 → (dagCheckNodeF m_310 g_310 bds_310 11 (dagTraceF m_310 s_310 7 f_310) l_310) k = true := (fun _ h1 h2 => treeBlockF_at nb_310_0 h1 h2)
theorem lb_310 : LowerBin m_310 s_310 g_310 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_310 sub_310 gl_310 rc_310 nc_310
def m_266 : Nat := packedNum_67
def s_266 : List Nat := [packedNum_68, packedNum_69, packedNum_70, 0xf000f000]
def g_266 : Nat := packedNum_71
def bds_266 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_266 : KnownBin bds_266 := by intro b hb; simp [bds_266] at hb
theorem sub_266 : ∀ b ∈ bds_266, m_266 &&& b.1 = b.1 := by intro b hb; simp [bds_266] at hb
theorem gl_266 : ∀ b ∈ bds_266, canon b.1 g_266 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_266] at hb
set_option maxRecDepth 10000 in
def f_266 : Nat → Nat × Nat := unpackForestF packedNum_25 5 10
set_option maxRecDepth 10000 in
def l_266 : Nat → Nat → Option Nat := unpackLinksF packedNum_26 packedNum_27 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_266 : dagCheckRootsF m_266 g_266 bds_266 (dagRefF 64 (dagTraceF m_266 s_266 5 f_266) l_266 0) s_266 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_266_0 : treeBlockF 0 32 (dagCheckNodeF m_266 g_266 bds_266 64 (dagTraceF m_266 s_266 5 f_266) l_266) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_266_1 : treeBlockF 32 64 (dagCheckNodeF m_266 g_266 bds_266 64 (dagTraceF m_266 s_266 5 f_266) l_266) = true := by decide +kernel
theorem nj_266_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_266 g_266 bds_266 64 (dagTraceF m_266 s_266 5 f_266) l_266) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_266_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_266_1 h1 h2)
theorem nc_266 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_266 g_266 bds_266 64 (dagTraceF m_266 s_266 5 f_266) l_266) k = true := nj_266_1
theorem lb_266 : LowerBin m_266 s_266 g_266 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_266 sub_266 gl_266 rc_266 nc_266
def m_296 : Nat := 0xff00ff00
def s_296 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_296 : Nat := 0x57007f00
def bds_296 : List (Nat × List Nat × Nat × Nat) := [(m_212, s_212, 4, g_212)]
theorem kn_296 : KnownBin bds_296 := by
  intro b hb; simp only [bds_296, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_212
theorem sub_296 : ∀ b ∈ bds_296, m_296 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_296, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_296 : ∀ b ∈ bds_296, canon b.1 g_296 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_296, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_296 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_296 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_296 : dagCheckRootsF m_296 g_296 bds_296 (dagRefF 0 (dagTraceF m_296 s_296 4 f_296) l_296 0) s_296 4 = true := by decide +kernel
theorem nc_296 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_296 g_296 bds_296 0 (dagTraceF m_296 s_296 4 f_296) l_296) k = true := by omega
theorem lb_296 : LowerBin m_296 s_296 g_296 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_296 sub_296 gl_296 rc_296 nc_296
def m_294 : Nat := packedNum_72
def s_294 : List Nat := [packedNum_73, packedNum_74, packedNum_75, packedNum_76]
def g_294 : Nat := packedNum_77
def bds_294 : List (Nat × List Nat × Nat × Nat) := [(m_245, s_245, 4, g_245)]
theorem kn_294 : KnownBin bds_294 := by
  intro b hb; simp only [bds_294, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_245
theorem sub_294 : ∀ b ∈ bds_294, m_294 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_294, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_294 : ∀ b ∈ bds_294, canon b.1 g_294 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_294, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_294 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_294 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_294 : dagCheckRootsF m_294 g_294 bds_294 (dagRefF 0 (dagTraceF m_294 s_294 4 f_294) l_294 0) s_294 4 = true := by decide +kernel
theorem nc_294 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_294 g_294 bds_294 0 (dagTraceF m_294 s_294 4 f_294) l_294) k = true := by omega
theorem lb_294 : LowerBin m_294 s_294 g_294 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_294 sub_294 gl_294 rc_294 nc_294
def m_214 : Nat := packedNum_78
def s_214 : List Nat := [packedNum_79, packedNum_80, packedNum_81]
def g_214 : Nat := packedNum_82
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
def m_263 : Nat := packedNum_83
def s_263 : List Nat := [packedNum_84, packedNum_85, packedNum_86, 0xcc00cc00]
def g_263 : Nat := packedNum_87
def bds_263 : List (Nat × List Nat × Nat × Nat) := [(m_214, s_214, 4, g_214)]
theorem kn_263 : KnownBin bds_263 := by
  intro b hb; simp only [bds_263, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_214
theorem sub_263 : ∀ b ∈ bds_263, m_263 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_263, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_263 : ∀ b ∈ bds_263, canon b.1 g_263 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_263, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_263 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_263 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_263 : dagCheckRootsF m_263 g_263 bds_263 (dagRefF 0 (dagTraceF m_263 s_263 4 f_263) l_263 0) s_263 4 = true := by decide +kernel
theorem nc_263 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_263 g_263 bds_263 0 (dagTraceF m_263 s_263 4 f_263) l_263) k = true := by omega
theorem lb_263 : LowerBin m_263 s_263 g_263 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_263 sub_263 gl_263 rc_263 nc_263
def m_260 : Nat := packedNum_88
def s_260 : List Nat := [packedNum_89, packedNum_90, packedNum_91, 0xaa00aa00]
def g_260 : Nat := packedNum_92
def bds_260 : List (Nat × List Nat × Nat × Nat) := [(m_212, s_212, 4, g_212)]
theorem kn_260 : KnownBin bds_260 := by
  intro b hb; simp only [bds_260, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_212
theorem sub_260 : ∀ b ∈ bds_260, m_260 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_260, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_260 : ∀ b ∈ bds_260, canon b.1 g_260 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_260, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_260 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_260 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_260 : dagCheckRootsF m_260 g_260 bds_260 (dagRefF 0 (dagTraceF m_260 s_260 4 f_260) l_260 0) s_260 4 = true := by decide +kernel
theorem nc_260 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_260 g_260 bds_260 0 (dagTraceF m_260 s_260 4 f_260) l_260) k = true := by omega
theorem lb_260 : LowerBin m_260 s_260 g_260 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_260 sub_260 gl_260 rc_260 nc_260
def m_308 : Nat := packedNum_3
def s_308 : List Nat := [packedNum_93, packedNum_94, packedNum_95, packedNum_96, 0xff00ff00]
def g_308 : Nat := packedNum_97
def bds_308 : List (Nat × List Nat × Nat × Nat) := [(m_266, s_266, 6, g_266), (m_296, s_296, 5, g_296), (m_294, s_294, 5, g_294), (m_280, s_280, 5, g_280), (m_263, s_263, 5, g_263), (m_260, s_260, 5, g_260), (m_245, s_245, 4, g_245), (m_214, s_214, 4, g_214), (m_212, s_212, 4, g_212)]
theorem kn_308 : KnownBin bds_308 := by
  intro b hb; simp only [bds_308, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_266
  · exact lb_296
  · exact lb_294
  · exact lb_280
  · exact lb_263
  · exact lb_260
  · exact lb_245
  · exact lb_214
  · exact lb_212
theorem sub_308 : ∀ b ∈ bds_308, m_308 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_308, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_308 : ∀ b ∈ bds_308, canon b.1 g_308 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_308, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_308 : Nat → Nat × Nat := unpackForestF packedNum_98 3 11
set_option maxRecDepth 10000 in
def l_308 : Nat → Nat → Option Nat := unpackLinksF packedNum_65 packedNum_99 7 3 11 4 4
set_option maxHeartbeats 0 in
theorem rc_308 : dagCheckRootsF m_308 g_308 bds_308 (dagRefF 11 (dagTraceF m_308 s_308 7 f_308) l_308 0) s_308 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_308_0 : treeBlockF 0 11 (dagCheckNodeF m_308 g_308 bds_308 11 (dagTraceF m_308 s_308 7 f_308) l_308) = true := by decide +kernel
theorem nc_308 : ∀ k, 0 ≤ k → k < 11 → (dagCheckNodeF m_308 g_308 bds_308 11 (dagTraceF m_308 s_308 7 f_308) l_308) k = true := (fun _ h1 h2 => treeBlockF_at nb_308_0 h1 h2)
theorem lb_308 : LowerBin m_308 s_308 g_308 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_308 sub_308 gl_308 rc_308 nc_308
def m_292 : Nat := 0xf0f0f0f0
def s_292 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_292 : Nat := 0x507070f0
def bds_292 : List (Nat × List Nat × Nat × Nat) := [(m_201, s_201, 4, g_201)]
theorem kn_292 : KnownBin bds_292 := by
  intro b hb; simp only [bds_292, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_201
theorem sub_292 : ∀ b ∈ bds_292, m_292 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_292, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_292 : ∀ b ∈ bds_292, canon b.1 g_292 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_292, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_292 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_292 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_292 : dagCheckRootsF m_292 g_292 bds_292 (dagRefF 0 (dagTraceF m_292 s_292 4 f_292) l_292 0) s_292 4 = true := by decide +kernel
theorem nc_292 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_292 g_292 bds_292 0 (dagTraceF m_292 s_292 4 f_292) l_292) k = true := by omega
theorem lb_292 : LowerBin m_292 s_292 g_292 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_292 sub_292 gl_292 rc_292 nc_292
def m_290 : Nat := packedNum_100
def s_290 : List Nat := [packedNum_101, packedNum_102, packedNum_103, packedNum_104]
def g_290 : Nat := packedNum_105
def bds_290 : List (Nat × List Nat × Nat × Nat) := [(m_239, s_239, 4, g_239)]
theorem kn_290 : KnownBin bds_290 := by
  intro b hb; simp only [bds_290, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_239
theorem sub_290 : ∀ b ∈ bds_290, m_290 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_290, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_290 : ∀ b ∈ bds_290, canon b.1 g_290 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_290, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_290 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_290 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_290 : dagCheckRootsF m_290 g_290 bds_290 (dagRefF 0 (dagTraceF m_290 s_290 4 f_290) l_290 0) s_290 4 = true := by decide +kernel
theorem nc_290 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_290 g_290 bds_290 0 (dagTraceF m_290 s_290 4 f_290) l_290) k = true := by omega
theorem lb_290 : LowerBin m_290 s_290 g_290 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_290 sub_290 gl_290 rc_290 nc_290
def m_203 : Nat := packedNum_106
def s_203 : List Nat := [packedNum_107, packedNum_108, packedNum_109]
def g_203 : Nat := packedNum_110
def bds_203 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_203 : KnownBin bds_203 := by intro b hb; simp [bds_203] at hb
theorem sub_203 : ∀ b ∈ bds_203, m_203 &&& b.1 = b.1 := by intro b hb; simp [bds_203] at hb
theorem gl_203 : ∀ b ∈ bds_203, canon b.1 g_203 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_203] at hb
set_option maxRecDepth 10000 in
def f_203 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_203 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_203 : dagCheckRootsF m_203 g_203 bds_203 (dagRefF 1 (dagTraceF m_203 s_203 3 f_203) l_203 0) s_203 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_203_0 : treeBlockF 0 1 (dagCheckNodeF m_203 g_203 bds_203 1 (dagTraceF m_203 s_203 3 f_203) l_203) = true := by decide +kernel
theorem nc_203 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_203 g_203 bds_203 1 (dagTraceF m_203 s_203 3 f_203) l_203) k = true := (fun _ h1 h2 => treeBlockF_at nb_203_0 h1 h2)
theorem lb_203 : LowerBin m_203 s_203 g_203 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_203 sub_203 gl_203 rc_203 nc_203
def m_257 : Nat := packedNum_111
def s_257 : List Nat := [packedNum_112, packedNum_113, packedNum_114, 0xc0c0c0c0]
def g_257 : Nat := packedNum_115
def bds_257 : List (Nat × List Nat × Nat × Nat) := [(m_203, s_203, 4, g_203)]
theorem kn_257 : KnownBin bds_257 := by
  intro b hb; simp only [bds_257, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_203
theorem sub_257 : ∀ b ∈ bds_257, m_257 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_257, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_257 : ∀ b ∈ bds_257, canon b.1 g_257 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_257, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_257 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_257 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_257 : dagCheckRootsF m_257 g_257 bds_257 (dagRefF 0 (dagTraceF m_257 s_257 4 f_257) l_257 0) s_257 4 = true := by decide +kernel
theorem nc_257 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_257 g_257 bds_257 0 (dagTraceF m_257 s_257 4 f_257) l_257) k = true := by omega
theorem lb_257 : LowerBin m_257 s_257 g_257 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_257 sub_257 gl_257 rc_257 nc_257
def m_254 : Nat := packedNum_116
def s_254 : List Nat := [packedNum_117, packedNum_118, packedNum_119, 0xa0a0a0a0]
def g_254 : Nat := packedNum_120
def bds_254 : List (Nat × List Nat × Nat × Nat) := [(m_201, s_201, 4, g_201)]
theorem kn_254 : KnownBin bds_254 := by
  intro b hb; simp only [bds_254, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_201
theorem sub_254 : ∀ b ∈ bds_254, m_254 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_254, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_254 : ∀ b ∈ bds_254, canon b.1 g_254 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_254, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_254 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_254 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_254 : dagCheckRootsF m_254 g_254 bds_254 (dagRefF 0 (dagTraceF m_254 s_254 4 f_254) l_254 0) s_254 4 = true := by decide +kernel
theorem nc_254 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_254 g_254 bds_254 0 (dagTraceF m_254 s_254 4 f_254) l_254) k = true := by omega
theorem lb_254 : LowerBin m_254 s_254 g_254 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_254 sub_254 gl_254 rc_254 nc_254
def m_306 : Nat := packedNum_2
def s_306 : List Nat := [packedNum_121, packedNum_122, packedNum_123, packedNum_124, 0xf0f0f0f0]
def g_306 : Nat := packedNum_125
def bds_306 : List (Nat × List Nat × Nat × Nat) := [(m_266, s_266, 6, g_266), (m_292, s_292, 5, g_292), (m_290, s_290, 5, g_290), (m_277, s_277, 5, g_277), (m_257, s_257, 5, g_257), (m_254, s_254, 5, g_254), (m_239, s_239, 4, g_239), (m_203, s_203, 4, g_203), (m_201, s_201, 4, g_201)]
theorem kn_306 : KnownBin bds_306 := by
  intro b hb; simp only [bds_306, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_266
  · exact lb_292
  · exact lb_290
  · exact lb_277
  · exact lb_257
  · exact lb_254
  · exact lb_239
  · exact lb_203
  · exact lb_201
theorem sub_306 : ∀ b ∈ bds_306, m_306 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_306, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_306 : ∀ b ∈ bds_306, canon b.1 g_306 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_306, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_306 : Nat → Nat × Nat := unpackForestF packedNum_98 3 11
set_option maxRecDepth 10000 in
def l_306 : Nat → Nat → Option Nat := unpackLinksF packedNum_65 packedNum_99 7 3 11 4 4
set_option maxHeartbeats 0 in
theorem rc_306 : dagCheckRootsF m_306 g_306 bds_306 (dagRefF 11 (dagTraceF m_306 s_306 7 f_306) l_306 0) s_306 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_306_0 : treeBlockF 0 11 (dagCheckNodeF m_306 g_306 bds_306 11 (dagTraceF m_306 s_306 7 f_306) l_306) = true := by decide +kernel
theorem nc_306 : ∀ k, 0 ≤ k → k < 11 → (dagCheckNodeF m_306 g_306 bds_306 11 (dagTraceF m_306 s_306 7 f_306) l_306) k = true := (fun _ h1 h2 => treeBlockF_at nb_306_0 h1 h2)
theorem lb_306 : LowerBin m_306 s_306 g_306 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_306 sub_306 gl_306 rc_306 nc_306
def m_288 : Nat := 0xcccccccc
def s_288 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_288 : Nat := 0x444c4ccc
def bds_288 : List (Nat × List Nat × Nat × Nat) := [(m_196, s_196, 4, g_196)]
theorem kn_288 : KnownBin bds_288 := by
  intro b hb; simp only [bds_288, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_196
theorem sub_288 : ∀ b ∈ bds_288, m_288 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_288, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_288 : ∀ b ∈ bds_288, canon b.1 g_288 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_288, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_288 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_288 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_288 : dagCheckRootsF m_288 g_288 bds_288 (dagRefF 0 (dagTraceF m_288 s_288 4 f_288) l_288 0) s_288 4 = true := by decide +kernel
theorem nc_288 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_288 g_288 bds_288 0 (dagTraceF m_288 s_288 4 f_288) l_288) k = true := by omega
theorem lb_288 : LowerBin m_288 s_288 g_288 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_288 sub_288 gl_288 rc_288 nc_288
def m_286 : Nat := packedNum_126
def s_286 : List Nat := [packedNum_127, packedNum_128, packedNum_129, packedNum_130]
def g_286 : Nat := packedNum_131
def bds_286 : List (Nat × List Nat × Nat × Nat) := [(m_214, s_214, 4, g_214)]
theorem kn_286 : KnownBin bds_286 := by
  intro b hb; simp only [bds_286, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_214
theorem sub_286 : ∀ b ∈ bds_286, m_286 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_286, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_286 : ∀ b ∈ bds_286, canon b.1 g_286 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_286, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_286 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_286 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_286 : dagCheckRootsF m_286 g_286 bds_286 (dagRefF 0 (dagTraceF m_286 s_286 4 f_286) l_286 0) s_286 4 = true := by decide +kernel
theorem nc_286 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_286 g_286 bds_286 0 (dagTraceF m_286 s_286 4 f_286) l_286) k = true := by omega
theorem lb_286 : LowerBin m_286 s_286 g_286 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_286 sub_286 gl_286 rc_286 nc_286
def m_251 : Nat := packedNum_132
def s_251 : List Nat := [packedNum_133, packedNum_134, packedNum_135, 0x88888888]
def g_251 : Nat := packedNum_136
def bds_251 : List (Nat × List Nat × Nat × Nat) := [(m_196, s_196, 4, g_196)]
theorem kn_251 : KnownBin bds_251 := by
  intro b hb; simp only [bds_251, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_196
theorem sub_251 : ∀ b ∈ bds_251, m_251 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_251, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_251 : ∀ b ∈ bds_251, canon b.1 g_251 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_251, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_251 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_251 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_251 : dagCheckRootsF m_251 g_251 bds_251 (dagRefF 0 (dagTraceF m_251 s_251 4 f_251) l_251 0) s_251 4 = true := by decide +kernel
theorem nc_251 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_251 g_251 bds_251 0 (dagTraceF m_251 s_251 4 f_251) l_251) k = true := by omega
theorem lb_251 : LowerBin m_251 s_251 g_251 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_251 sub_251 gl_251 rc_251 nc_251
def m_304 : Nat := packedNum_1
def s_304 : List Nat := [packedNum_137, packedNum_138, packedNum_139, packedNum_140, 0xcccccccc]
def g_304 : Nat := packedNum_141
def bds_304 : List (Nat × List Nat × Nat × Nat) := [(m_273, s_273, 6, g_273), (m_288, s_288, 5, g_288), (m_286, s_286, 5, g_286), (m_263, s_263, 5, g_263), (m_251, s_251, 5, g_251), (m_257, s_257, 5, g_257), (m_214, s_214, 4, g_214), (m_196, s_196, 4, g_196), (m_203, s_203, 4, g_203)]
theorem kn_304 : KnownBin bds_304 := by
  intro b hb; simp only [bds_304, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_273
  · exact lb_288
  · exact lb_286
  · exact lb_263
  · exact lb_251
  · exact lb_257
  · exact lb_214
  · exact lb_196
  · exact lb_203
theorem sub_304 : ∀ b ∈ bds_304, m_304 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_304, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_304 : ∀ b ∈ bds_304, canon b.1 g_304 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_304, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_304 : Nat → Nat × Nat := unpackForestF packedNum_142 3 11
set_option maxRecDepth 10000 in
def l_304 : Nat → Nat → Option Nat := unpackLinksF packedNum_65 packedNum_143 7 3 11 4 4
set_option maxHeartbeats 0 in
theorem rc_304 : dagCheckRootsF m_304 g_304 bds_304 (dagRefF 11 (dagTraceF m_304 s_304 7 f_304) l_304 0) s_304 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_304_0 : treeBlockF 0 11 (dagCheckNodeF m_304 g_304 bds_304 11 (dagTraceF m_304 s_304 7 f_304) l_304) = true := by decide +kernel
theorem nc_304 : ∀ k, 0 ≤ k → k < 11 → (dagCheckNodeF m_304 g_304 bds_304 11 (dagTraceF m_304 s_304 7 f_304) l_304) k = true := (fun _ h1 h2 => treeBlockF_at nb_304_0 h1 h2)
theorem lb_304 : LowerBin m_304 s_304 g_304 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_304 sub_304 gl_304 rc_304 nc_304
def m_312 : Nat := packedNum_5
def s_312 : List Nat := [packedNum_144, packedNum_145, packedNum_146, packedNum_147, packedNum_148]
def g_312 : Nat := packedNum_149
def bds_312 : List (Nat × List Nat × Nat × Nat) := [(m_298, s_298, 5, g_298)]
theorem kn_312 : KnownBin bds_312 := by
  intro b hb; simp only [bds_312, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_298
theorem sub_312 : ∀ b ∈ bds_312, m_312 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_312, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_312 : ∀ b ∈ bds_312, canon b.1 g_312 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_312, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_312 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_312 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_312 : dagCheckRootsF m_312 g_312 bds_312 (dagRefF 0 (dagTraceF m_312 s_312 5 f_312) l_312 0) s_312 5 = true := by decide +kernel
theorem nc_312 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_312 g_312 bds_312 0 (dagTraceF m_312 s_312 5 f_312) l_312) k = true := by omega
theorem lb_312 : LowerBin m_312 s_312 g_312 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_312 sub_312 gl_312 rc_312 nc_312
def m_314 : Nat := packedNum_150
def s_314 : List Nat := [packedNum_6, packedNum_7, packedNum_8, packedNum_9, packedNum_10, 0xffffffff]
def g_314 : Nat := packedNum_151
def bds_314 : List (Nat × List Nat × Nat × Nat) := [(m_313, s_313, 8, g_313), (m_302, s_302, 8, g_302), (m_310, s_310, 8, g_310), (m_308, s_308, 8, g_308), (m_306, s_306, 8, g_306), (m_304, s_304, 8, g_304), (m_285, s_285, 7, g_285), (m_312, s_312, 6, g_312), (m_273, s_273, 6, g_273), (m_266, s_266, 6, g_266), (m_298, s_298, 5, g_298), (m_286, s_286, 5, g_286), (m_296, s_296, 5, g_296), (m_294, s_294, 5, g_294), (m_277, s_277, 5, g_277), (m_292, s_292, 5, g_292), (m_280, s_280, 5, g_280), (m_290, s_290, 5, g_290), (m_251, s_251, 5, g_251), (m_288, s_288, 5, g_288), (m_300, s_300, 5, g_300), (m_270, s_270, 5, g_270), (m_263, s_263, 5, g_263), (m_260, s_260, 5, g_260), (m_257, s_257, 5, g_257), (m_254, s_254, 5, g_254)]
theorem kn_314 : KnownBin bds_314 := by
  intro b hb; simp only [bds_314, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_313
  · exact lb_302
  · exact lb_310
  · exact lb_308
  · exact lb_306
  · exact lb_304
  · exact lb_285
  · exact lb_312
  · exact lb_273
  · exact lb_266
  · exact lb_298
  · exact lb_286
  · exact lb_296
  · exact lb_294
  · exact lb_277
  · exact lb_292
  · exact lb_280
  · exact lb_290
  · exact lb_251
  · exact lb_288
  · exact lb_300
  · exact lb_270
  · exact lb_263
  · exact lb_260
  · exact lb_257
  · exact lb_254
theorem sub_314 : ∀ b ∈ bds_314, m_314 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_314, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_314 : ∀ b ∈ bds_314, canon b.1 g_314 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_314, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_314 : Nat → Nat × Nat := unpackForestF packedNum_174 11 11
set_option maxRecDepth 10000 in
def l_314 : Nat → Nat → Option Nat := unpackLinksF packedNum_193 packedNum_248 18 5 11 11 6
set_option maxHeartbeats 0 in
theorem rc_314 : dagCheckRootsF m_314 g_314 bds_314 (dagRefF 2043 (dagTraceF m_314 s_314 10 f_314) l_314 0) s_314 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_0 : treeBlockF 0 32 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_1 : treeBlockF 32 64 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_2 : treeBlockF 64 96 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_3 : treeBlockF 96 128 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_4 : treeBlockF 128 160 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_5 : treeBlockF 160 192 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_6 : treeBlockF 192 224 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_7 : treeBlockF 224 256 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_8 : treeBlockF 256 288 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_9 : treeBlockF 288 320 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_10 : treeBlockF 320 352 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_11 : treeBlockF 352 384 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_12 : treeBlockF 384 416 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_13 : treeBlockF 416 448 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_14 : treeBlockF 448 480 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_15 : treeBlockF 480 512 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_16 : treeBlockF 512 544 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_17 : treeBlockF 544 576 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_18 : treeBlockF 576 608 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_19 : treeBlockF 608 640 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_20 : treeBlockF 640 672 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_21 : treeBlockF 672 704 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_22 : treeBlockF 704 736 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_23 : treeBlockF 736 768 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_24 : treeBlockF 768 800 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_25 : treeBlockF 800 832 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_26 : treeBlockF 832 864 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_27 : treeBlockF 864 896 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_28 : treeBlockF 896 928 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_29 : treeBlockF 928 960 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_30 : treeBlockF 960 992 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_31 : treeBlockF 992 1024 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_32 : treeBlockF 1024 1056 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_33 : treeBlockF 1056 1088 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_34 : treeBlockF 1088 1120 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_35 : treeBlockF 1120 1152 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_36 : treeBlockF 1152 1184 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_37 : treeBlockF 1184 1216 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_38 : treeBlockF 1216 1248 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_39 : treeBlockF 1248 1280 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_40 : treeBlockF 1280 1312 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_41 : treeBlockF 1312 1344 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_42 : treeBlockF 1344 1376 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_43 : treeBlockF 1376 1408 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_44 : treeBlockF 1408 1440 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_45 : treeBlockF 1440 1472 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_46 : treeBlockF 1472 1504 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_47 : treeBlockF 1504 1536 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_48 : treeBlockF 1536 1568 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_49 : treeBlockF 1568 1600 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_50 : treeBlockF 1600 1632 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_51 : treeBlockF 1632 1664 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_52 : treeBlockF 1664 1696 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_53 : treeBlockF 1696 1728 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_54 : treeBlockF 1728 1760 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_55 : treeBlockF 1760 1792 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_56 : treeBlockF 1792 1824 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_57 : treeBlockF 1824 1856 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_58 : treeBlockF 1856 1888 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_59 : treeBlockF 1888 1920 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_60 : treeBlockF 1920 1952 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_61 : treeBlockF 1952 1984 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_62 : treeBlockF 1984 2016 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_314_63 : treeBlockF 2016 2043 (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) = true := by decide +kernel
theorem nj_314_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_314_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_314_1 h1 h2)
theorem nj_314_2 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_1 (fun _ h1 h2 => treeBlockF_at nb_314_2 h1 h2)
theorem nj_314_3 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_2 (fun _ h1 h2 => treeBlockF_at nb_314_3 h1 h2)
theorem nj_314_4 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_3 (fun _ h1 h2 => treeBlockF_at nb_314_4 h1 h2)
theorem nj_314_5 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_4 (fun _ h1 h2 => treeBlockF_at nb_314_5 h1 h2)
theorem nj_314_6 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_5 (fun _ h1 h2 => treeBlockF_at nb_314_6 h1 h2)
theorem nj_314_7 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_6 (fun _ h1 h2 => treeBlockF_at nb_314_7 h1 h2)
theorem nj_314_8 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_7 (fun _ h1 h2 => treeBlockF_at nb_314_8 h1 h2)
theorem nj_314_9 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_8 (fun _ h1 h2 => treeBlockF_at nb_314_9 h1 h2)
theorem nj_314_10 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_9 (fun _ h1 h2 => treeBlockF_at nb_314_10 h1 h2)
theorem nj_314_11 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_10 (fun _ h1 h2 => treeBlockF_at nb_314_11 h1 h2)
theorem nj_314_12 : ∀ k, 0 ≤ k → k < 416 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_11 (fun _ h1 h2 => treeBlockF_at nb_314_12 h1 h2)
theorem nj_314_13 : ∀ k, 0 ≤ k → k < 448 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_12 (fun _ h1 h2 => treeBlockF_at nb_314_13 h1 h2)
theorem nj_314_14 : ∀ k, 0 ≤ k → k < 480 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_13 (fun _ h1 h2 => treeBlockF_at nb_314_14 h1 h2)
theorem nj_314_15 : ∀ k, 0 ≤ k → k < 512 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_14 (fun _ h1 h2 => treeBlockF_at nb_314_15 h1 h2)
theorem nj_314_16 : ∀ k, 0 ≤ k → k < 544 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_15 (fun _ h1 h2 => treeBlockF_at nb_314_16 h1 h2)
theorem nj_314_17 : ∀ k, 0 ≤ k → k < 576 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_16 (fun _ h1 h2 => treeBlockF_at nb_314_17 h1 h2)
theorem nj_314_18 : ∀ k, 0 ≤ k → k < 608 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_17 (fun _ h1 h2 => treeBlockF_at nb_314_18 h1 h2)
theorem nj_314_19 : ∀ k, 0 ≤ k → k < 640 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_18 (fun _ h1 h2 => treeBlockF_at nb_314_19 h1 h2)
theorem nj_314_20 : ∀ k, 0 ≤ k → k < 672 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_19 (fun _ h1 h2 => treeBlockF_at nb_314_20 h1 h2)
theorem nj_314_21 : ∀ k, 0 ≤ k → k < 704 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_20 (fun _ h1 h2 => treeBlockF_at nb_314_21 h1 h2)
theorem nj_314_22 : ∀ k, 0 ≤ k → k < 736 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_21 (fun _ h1 h2 => treeBlockF_at nb_314_22 h1 h2)
theorem nj_314_23 : ∀ k, 0 ≤ k → k < 768 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_22 (fun _ h1 h2 => treeBlockF_at nb_314_23 h1 h2)
theorem nj_314_24 : ∀ k, 0 ≤ k → k < 800 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_23 (fun _ h1 h2 => treeBlockF_at nb_314_24 h1 h2)
theorem nj_314_25 : ∀ k, 0 ≤ k → k < 832 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_24 (fun _ h1 h2 => treeBlockF_at nb_314_25 h1 h2)
theorem nj_314_26 : ∀ k, 0 ≤ k → k < 864 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_25 (fun _ h1 h2 => treeBlockF_at nb_314_26 h1 h2)
theorem nj_314_27 : ∀ k, 0 ≤ k → k < 896 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_26 (fun _ h1 h2 => treeBlockF_at nb_314_27 h1 h2)
theorem nj_314_28 : ∀ k, 0 ≤ k → k < 928 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_27 (fun _ h1 h2 => treeBlockF_at nb_314_28 h1 h2)
theorem nj_314_29 : ∀ k, 0 ≤ k → k < 960 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_28 (fun _ h1 h2 => treeBlockF_at nb_314_29 h1 h2)
theorem nj_314_30 : ∀ k, 0 ≤ k → k < 992 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_29 (fun _ h1 h2 => treeBlockF_at nb_314_30 h1 h2)
theorem nj_314_31 : ∀ k, 0 ≤ k → k < 1024 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_30 (fun _ h1 h2 => treeBlockF_at nb_314_31 h1 h2)
theorem nj_314_32 : ∀ k, 0 ≤ k → k < 1056 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_31 (fun _ h1 h2 => treeBlockF_at nb_314_32 h1 h2)
theorem nj_314_33 : ∀ k, 0 ≤ k → k < 1088 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_32 (fun _ h1 h2 => treeBlockF_at nb_314_33 h1 h2)
theorem nj_314_34 : ∀ k, 0 ≤ k → k < 1120 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_33 (fun _ h1 h2 => treeBlockF_at nb_314_34 h1 h2)
theorem nj_314_35 : ∀ k, 0 ≤ k → k < 1152 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_34 (fun _ h1 h2 => treeBlockF_at nb_314_35 h1 h2)
theorem nj_314_36 : ∀ k, 0 ≤ k → k < 1184 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_35 (fun _ h1 h2 => treeBlockF_at nb_314_36 h1 h2)
theorem nj_314_37 : ∀ k, 0 ≤ k → k < 1216 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_36 (fun _ h1 h2 => treeBlockF_at nb_314_37 h1 h2)
theorem nj_314_38 : ∀ k, 0 ≤ k → k < 1248 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_37 (fun _ h1 h2 => treeBlockF_at nb_314_38 h1 h2)
theorem nj_314_39 : ∀ k, 0 ≤ k → k < 1280 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_38 (fun _ h1 h2 => treeBlockF_at nb_314_39 h1 h2)
theorem nj_314_40 : ∀ k, 0 ≤ k → k < 1312 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_39 (fun _ h1 h2 => treeBlockF_at nb_314_40 h1 h2)
theorem nj_314_41 : ∀ k, 0 ≤ k → k < 1344 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_40 (fun _ h1 h2 => treeBlockF_at nb_314_41 h1 h2)
theorem nj_314_42 : ∀ k, 0 ≤ k → k < 1376 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_41 (fun _ h1 h2 => treeBlockF_at nb_314_42 h1 h2)
theorem nj_314_43 : ∀ k, 0 ≤ k → k < 1408 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_42 (fun _ h1 h2 => treeBlockF_at nb_314_43 h1 h2)
theorem nj_314_44 : ∀ k, 0 ≤ k → k < 1440 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_43 (fun _ h1 h2 => treeBlockF_at nb_314_44 h1 h2)
theorem nj_314_45 : ∀ k, 0 ≤ k → k < 1472 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_44 (fun _ h1 h2 => treeBlockF_at nb_314_45 h1 h2)
theorem nj_314_46 : ∀ k, 0 ≤ k → k < 1504 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_45 (fun _ h1 h2 => treeBlockF_at nb_314_46 h1 h2)
theorem nj_314_47 : ∀ k, 0 ≤ k → k < 1536 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_46 (fun _ h1 h2 => treeBlockF_at nb_314_47 h1 h2)
theorem nj_314_48 : ∀ k, 0 ≤ k → k < 1568 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_47 (fun _ h1 h2 => treeBlockF_at nb_314_48 h1 h2)
theorem nj_314_49 : ∀ k, 0 ≤ k → k < 1600 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_48 (fun _ h1 h2 => treeBlockF_at nb_314_49 h1 h2)
theorem nj_314_50 : ∀ k, 0 ≤ k → k < 1632 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_49 (fun _ h1 h2 => treeBlockF_at nb_314_50 h1 h2)
theorem nj_314_51 : ∀ k, 0 ≤ k → k < 1664 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_50 (fun _ h1 h2 => treeBlockF_at nb_314_51 h1 h2)
theorem nj_314_52 : ∀ k, 0 ≤ k → k < 1696 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_51 (fun _ h1 h2 => treeBlockF_at nb_314_52 h1 h2)
theorem nj_314_53 : ∀ k, 0 ≤ k → k < 1728 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_52 (fun _ h1 h2 => treeBlockF_at nb_314_53 h1 h2)
theorem nj_314_54 : ∀ k, 0 ≤ k → k < 1760 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_53 (fun _ h1 h2 => treeBlockF_at nb_314_54 h1 h2)
theorem nj_314_55 : ∀ k, 0 ≤ k → k < 1792 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_54 (fun _ h1 h2 => treeBlockF_at nb_314_55 h1 h2)
theorem nj_314_56 : ∀ k, 0 ≤ k → k < 1824 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_55 (fun _ h1 h2 => treeBlockF_at nb_314_56 h1 h2)
theorem nj_314_57 : ∀ k, 0 ≤ k → k < 1856 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_56 (fun _ h1 h2 => treeBlockF_at nb_314_57 h1 h2)
theorem nj_314_58 : ∀ k, 0 ≤ k → k < 1888 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_57 (fun _ h1 h2 => treeBlockF_at nb_314_58 h1 h2)
theorem nj_314_59 : ∀ k, 0 ≤ k → k < 1920 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_58 (fun _ h1 h2 => treeBlockF_at nb_314_59 h1 h2)
theorem nj_314_60 : ∀ k, 0 ≤ k → k < 1952 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_59 (fun _ h1 h2 => treeBlockF_at nb_314_60 h1 h2)
theorem nj_314_61 : ∀ k, 0 ≤ k → k < 1984 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_60 (fun _ h1 h2 => treeBlockF_at nb_314_61 h1 h2)
theorem nj_314_62 : ∀ k, 0 ≤ k → k < 2016 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_61 (fun _ h1 h2 => treeBlockF_at nb_314_62 h1 h2)
theorem nj_314_63 : ∀ k, 0 ≤ k → k < 2043 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := block_join nj_314_62 (fun _ h1 h2 => treeBlockF_at nb_314_63 h1 h2)
theorem nc_314 : ∀ k, 0 ≤ k → k < 2043 → (dagCheckNodeF m_314 g_314 bds_314 2043 (dagTraceF m_314 s_314 10 f_314) l_314) k = true := nj_314_63
theorem lb_314 : LowerBin m_314 s_314 g_314 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_314 sub_314 gl_314 rc_314 nc_314

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_314

def wg : List Gate := [⟨.and, [2, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [5, 14]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [15, 16]⟩]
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

end PEqualNP.Outside.L_meta_89427

theorem PEqualNP.Outside.L_meta_89427 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3901267968 * 2 ^ 32 + 2826993664) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3901267968 * 2 ^ 32 + 2826993664) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_89427.solve _ (by decide +kernel)
