import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_97230__k12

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
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x577f777f, 0x133f577f, 0x575f777f, 0x131f575f])
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f000, 0xf000f000])
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50005000, 0x50005000])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003000, 0x30003000])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000, 0xf000])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50007000, 0x10005000])
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc209800f, 0xf0836105, 0x9c211841, 0x2f085610, 0xdc21984, 0x43f08761, 0x149c2918, 0x852f0a56, 0x614dc299, 0x9853f0a7, 0x7618dc31, 0x92063f0c, 0x7840d04, 0xa9e15342, 0x404864d0, 0x1292202c, 0xc504894a, 0xf141a282, 0x4c5a80a0, 0x9317202d, 0x147468b, 0x109200c4, 0x48148851, 0x924d240c, 0x64c40927, 0x99390262, 0x1458249c, 0x2516492c, 0xe265c40b, 0xba997502])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21038001, 0x23623413, 0x4013e13a, 0xa4462422, 0x5a05244, 0x5c15a15a, 0x646225e2, 0x7606e46, 0x7e476476, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x860])
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0xc1b0817, 0x1423101f, 0x1c2b1827, 0x2433202f, 0x2c3b2837, 0x3523303f, 0x3d2b3927, 0x4533412f, 0x4d3b4937, 0x5633513f, 0x5e3b5a37, 0x6524623f, 0x68346410, 0x71346c3c, 0x7934753c, 0x7c247820, 0x8524802c, 0x8c248928, 0x9434902c, 0x9d40983c, 0xa640a14c, 0xae34aa4c, 0xb014ad20, 0xb824b418, 0xc014bc28, 0xc934c418, 0xd040cd3c, 0xda40d44c, 0xe024de4c, 0xe924e428, 0xf040ed28, 0xf940f44c, 0xfd4c])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff00, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x57007700, 0x13005700])
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50707070, 0x10305070])
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x2222])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x22a])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x577f])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaaaa0000])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x22220000])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a0000])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaa0000])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x22a0000])
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff0000])
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x133f0000])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaaaaaaaa])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x22a022a])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff00])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x13005700])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f0])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x10305070])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x133f577f])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xdca4e01f, 0x63729f94, 0x63930c7e, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x862c0681, 0x408101cb])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xdca4e01f, 0x23769fa4, 0x66932c7f, 0xea])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa0000, 0xaaaa0000])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22220000, 0x22220000])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0000, 0xa0a0000])
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa0000, 0xaa0000])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22a0000, 0x22a0000])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff000000, 0xff000000])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55000000, 0x55000000])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33000000, 0x33000000])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000000, 0xf000000])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x57000000, 0x13000000])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f00000, 0xf0f00000])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50500000, 0x50500000])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30300000, 0x30300000])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00000, 0xf00000])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50700000, 0x10300000])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff0000, 0xffff0000])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x577f0000, 0x133f0000])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffff, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x777f, 0x577f])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaaaaaa, 0xaaaaaaaa])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22a222a, 0x22a022a])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2222, 0x2222])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x222a, 0x22a])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55555555, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33333333, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0f0f, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00ff, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x577f777f, 0x133f577f])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2e0003f, 0x80209c01, 0x8470041b, 0xc0109e00, 0x42f80215, 0xe0092700, 0x251c0126, 0x7004a780, 0x12be0095, 0x780291c0, 0xa570052, 0x1c014be0, 0x5a7802d, 0xbe00b570, 0x314c016, 0x5b0062b8, 0x18be00c, 0xaf804d5c, 0x1457009, 0xd48028be, 0xdad006, 0x8b402452, 0x80a91c04, 0xa5d01527, 0xc0568e02, 0x5ae80ad3, 0xa0314401, 0xc95c0648, 0x50192f80, 0x66ae0334, 0x600cd7c0, 0x3a4701cb, 0xb40749e0, 0x1da380e9, 0xda03b4f0, 0xf184076, 0x4701e368, 0x849e042, 0xa3810954, 0x434f021, 0x154086aa, 0x222c811, 0x6b404b52, 0x1514809, 0xa4702a2d, 0x40b49e05, 0xda381697, 0xa05b4f02, 0x81100b6b, 0x70312281, 0xc4be0625, 0xb818d140, 0x635f031a, 0x1c0d0d80, 0x352781a9, 0x8e06a6d0, 0x1ad3c0d6, 0x61035b68, 0xd8da06c, 0x2781c91c, 0x7255039, 0xd3c0e68e, 0x39aa81c, 0x8b207455])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x81e15c0e, 0x95703c2f, 0x80f2be07, 0xd3301e93, 0xc07b5c03, 0xf18c0f6b, 0xb03e3381, 0xf8de07c6, 0x301f58c0, 0x7d6703eb, 0xac0fad40, 0x3eb781f5, 0x9e080470, 0x2051c100, 0x63040a78, 0x108cc084, 0x3502119c, 0x846b042, 0x58c108de, 0x42b3821, 0xade0856b, 0x82315410, 0xc5b0462b, 0x4118ba08, 0x63182318, 0x608c6704, 0x31b4118d, 0x40463782, 0x28aa0935, 0x28251641, 0x985704a3, 0x5c130be0, 0x4caf8265, 0xbc09a5c0, 0x26d38134, 0x6304db30, 0x138ce09c, 0x378271ac, 0x9d6304e, 0x59c13acc, 0x4eb5027, 0xade09d6b, 0x82811c13, 0x14705027, 0xc1429e0a, 0x23302918, 0x40a46705, 0x91ac148d, 0x30523782, 0x4ace0a56, 0x78295ac1, 0xac55052b, 0x6c158ae0, 0x562e82b1, 0xc60ac610, 0x2b19c158, 0x6d056358, 0x158de0ac, 0x2a82c950, 0xb45905a, 0x110168ca, 0x5ca202e, 0x48a0ba44, 0x82ed1017])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc5e05da2, 0x817aca0b, 0x3603018, 0x40c06e06, 0x5b0182c, 0x7060b703, 0x84da0c26, 0x38309bc1, 0xc36d061b, 0x64186de0, 0x622d8311, 0x8e0ca450, 0x3293c194, 0x47065a28, 0x1969e0cb, 0xb6833198, 0xd255066, 0x1b01a6aa, 0x75b6037, 0x6d811a5c, 0x4c9b023, 0x937099ae, 0xc2927e14, 0x51f8528d, 0x81524e0a, 0xad382b6d, 0x70b93605, 0x27e1813, 0xf8608dc3, 0x8b5c0c11, 0x64338aa1, 0xd12e0671, 0xb21b4550, 0x6e914368, 0x550dda28, 0x386aa1c2, 0xae072990, 0x1cd640e5, 0x19039ad0, 0xea34075, 0x8da1dc61, 0x789703b, 0x5640f1b2, 0x3cad01e, 0x63407b19, 0xa1f4610f, 0xe9b43e8d, 0x50fdb687, 0x68a2024, 0x608a9704, 0x426c115b, 0x1c486b82, 0x2ca78965, 0x9e25a471, 0x989384b4, 0x4e135b60, 0x504d827b, 0x9f8a44dc, 0x29237148, 0xd705247e, 0x1562a8a6, 0x4b82ac59, 0x8b115456, 0xa451622c])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x45968a2c, 0x9aa8b495, 0x82da6416, 0x75905b6b, 0x416eb40b, 0xc8d02e46, 0x68bb1845, 0xf25c1763, 0x905e6c82, 0x7ab40bd5, 0xd02fc641, 0xc11845f8, 0x6d182368, 0x616da30a, 0xa28c4914, 0x31b5c189, 0xdb0636d8, 0x195ae0c8, 0x6d832b6c, 0xce97866, 0xb6a19db3, 0x46849c33, 0x1ae8d0d5, 0x4343611a, 0xdb8686c, 0x91a2288d, 0x88c23445, 0xf8d20dc6, 0x49371a41, 0x4c6927e3, 0xa5ab8d2d, 0xbe34b5b1, 0xd314c696, 0x5b1a62b8, 0x698be34c, 0xb10d48f8, 0x355661aa, 0x5b86aad4, 0x1ac220d5, 0x68835944, 0xd71b06b, 0x17c1b03e, 0x6c4f836, 0x6360d95a, 0x8372641b, 0xd5e06eac, 0x41be360d, 0xc437e7, 0x10e01b87, 0x816e1c0b, 0xb0704dc3, 0xc1b70e0d, 0xdc3846d1, 0xe15b8708, 0x7c1c43e0, 0x716f8389, 0x3e0e31f0, 0x3a3641cf, 0x510748c8, 0x1e0220ec, 0x2883c844, 0xf291079, 0xc5c1e5a2, 0x798d83c])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8310f35d, 0x43d06e1e, 0x45b87a2c, 0x91ea288f, 0xaadc3d45, 0xe0f61f07, 0xe2461ecb, 0x787c8ba3, 0xf2330f91, 0xda3e5651, 0xfa9107ca, 0x7c1f6360, 0x7f0883ed, 0xa20fe510, 0x4007c1fd, 0x1f0802f8, 0x20a32101, 0xdc41862, 0x10658883, 0xa6e20cb7, 0x8838a241, 0xe2f10714, 0x4227c20, 0x91b0848c, 0x42152210, 0x5ae042c6, 0x90b5f08, 0x356e21a3, 0x288708c4, 0x1ca310e1, 0x8c4394a2, 0xed10874, 0x4421da31, 0x88ae8443, 0xbe112df0, 0x45464226, 0xd148aaf8, 0x235a991a, 0x6b646b57, 0x91ad7c8d, 0x6223e32, 0x8902c448, 0x52e1215b, 0x848a6c24, 0x6970924d, 0xc24d3612, 0x508e4a26, 0x392a13c9, 0xa94f254a, 0x5c956a64, 0x55ad92ad, 0xa64ab5f2, 0x2b15c958, 0x5f2562d9, 0x9647c4ac, 0x3312c938, 0x4b562259, 0x5a896acc, 0x25ab712d, 0x6d44bb66, 0x930d5497, 0x361261ae, 0x8986c44c, 0x228930db])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x24c45926, 0x2110988c, 0x4264a213, 0x98d84ca4, 0xe1341f09, 0xd37c268b, 0xb09aad04, 0x71b21371, 0xf04e5642, 0x3b1b09ca, 0x622773a1, 0x9e0dc4f0, 0xb713c588, 0x4f26c278, 0xdb89e4dc, 0x27a3693c, 0xadc4f46e, 0x13e1f09e, 0xa7c27cbe, 0x9f8f84f, 0x9321439f, 0x85146428, 0xc110a428, 0x429c2214, 0x74885394, 0xe14ed10a, 0x3c6c29e2, 0x88a7ae85, 0xa0371501, 0xdc541622, 0x51144a82, 0x6e2a22c9, 0xa90f8545, 0xa31525f0, 0x5545d2a9, 0x198aa8bc, 0x2aab2955, 0x6885556d, 0x1571b0ab, 0x8442aebe, 0xad28856, 0x83e15a91, 0x85717c2b, 0x1190ae8f, 0xe2c43116, 0x12c45886, 0x71625b8b, 0x8c512c5b, 0x78b18a45, 0xc9be1631, 0xd8594602, 0x66d10b28, 0x702ce321, 0xb3af859d, 0xb7169184, 0x5a8462d2, 0x518b5094, 0x2d4a516a, 0x48c5aa44, 0x16ad18b5, 0x5742d922, 0xb74f85b, 0x23216f5f, 0x65c57c2e])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6d1cbb68, 0xf2eda597, 0xb6aa5db4, 0x117b194b, 0xf1622f83, 0xdcbeadc5, 0x51f9828, 0xaa60b4f3, 0x85594c18, 0x3f30d1b9, 0xc369e61a, 0xb2987154, 0x62a45312, 0x194c568a, 0x3183118b, 0x8d863162, 0x18d1b8c6, 0x96e31cb1, 0x4c74ca63, 0xdb298e9b, 0x263b6d31, 0xf5b4c78b, 0xc3243118, 0x90dc6486, 0x6992594c, 0x4a65324b, 0x24c94da6, 0x2932992d, 0xca6526d3, 0x94db4ca6, 0x6d32a2c9, 0xcc2ca655, 0x329985b4, 0x6626d331, 0xdf0cc692, 0x3413e19a, 0x68a69a45, 0x1aad30d3, 0xd6d355a7, 0xd66b86a, 0x1271b093, 0x86c56d36, 0x6188d94b, 0xd36cb11b, 0xb6da6da6, 0xe1b9194d, 0x395c3952, 0x30ed4987, 0xf5b61de5, 0xd880b443, 0x12911054, 0x4c435a62, 0x134b8872, 0x2622a571, 0x8e94c46d, 0xd112b6d8, 0x4cd3625e, 0x6989ba44, 0x2789313b, 0xa3451a30, 0x1496b8a4, 0xd1a2948d, 0x8aa06c54, 0xe0d1542d])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc55c9a2a, 0x80d8abb4, 0x62b05b15, 0xe96c5743, 0x515d6d8a, 0xa9b62bed, 0xd8b6c6c5, 0xde1b16e6, 0x6c5bd362, 0x714d8b83, 0x32307191, 0xc3c6c612, 0xd11890d8, 0x63236318, 0x688c9b44, 0x34cd1198, 0x346c1a2, 0x1b2468d9, 0x11a366d1, 0x8dab446d, 0xe8f9b646, 0x26ea3636, 0xf2a4df85, 0x63808d1b, 0x13547053, 0xd1d2068e, 0x491a3a44, 0xd8e935c7, 0xa65b1d30, 0x6c7591a3, 0xd72d8eb8, 0xb63bc1b1, 0xef46c778, 0x8d1e08a8, 0x795ae3ca, 0x4d8f3234, 0x3f11b1f5, 0x6c7e536, 0x1fa2d8fd, 0xb63f69b, 0x9074647f, 0x51b20f8c, 0x48503642, 0x78d90ba4, 0x243c9121, 0x8a4488d2, 0xd23b4891, 0xf49a47a0, 0x691f2448, 0x809123f2, 0x349051f4, 0x458d9212, 0x364948d2, 0x2636492d, 0x54a4e0a5, 0x9582949c, 0xa52b152, 0x4b654a5b, 0x24c975a6, 0x2608d92f, 0x8294c31b, 0x93115298, 0xc1b264ad, 0xc999b64c])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x84d93406, 0x64de9b26, 0xa16c9c4b, 0xb2746d93, 0xd9364ec5, 0xd93d26c9, 0x2d327c2, 0x5da09265, 0x878bb41c, 0x2])
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_125, packedNum_126, packedNum_127, packedNum_128, packedNum_129, packedNum_130, packedNum_131, packedNum_132, packedNum_133])
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x390001, 0x3c20344, 0x4460402, 0x5e90507, 0x8020708, 0x8860842, 0xa290947, 0xc5c0b48, 0x12ed0fd9, 0x151c1484, 0x1bad1899, 0x1dcc1d44, 0x23141f5e, 0x26c1258a, 0x26e126e0, 0x27002700, 0x27002700, 0x27022700, 0x27412740, 0x27a02762, 0x27c427a1, 0x28622841, 0x28e128a2, 0x29422902, 0x2a022984, 0x2a622a41, 0x2ae12aa2, 0x2b422b02, 0x2bc42b82, 0x2c852c42, 0x2da22d24, 0x2e842de5, 0x2f802f04, 0x2f802f80, 0x2f822f80, 0x2fc12fc0, 0x30202fe2, 0x30443021, 0x30e230c1, 0x31613122, 0x31c23182, 0x32823204, 0x32e232c1, 0x33613322, 0x33c23382, 0x34443402, 0x350534c2, 0x362235a4, 0x37043665, 0x38033784, 0x38833861, 0x390338e1, 0x3ad5396b, 0x3ee63d6c, 0x40633fa6, 0x416540c5, 0x4368420b, 0x44e54464, 0x46404586, 0x46804642, 0x46c74682, 0x48c547a9, 0x4a654968, 0x4b464b02])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4c824c04, 0x4d0b4cc2, 0x4ee54e64, 0x502f4f85, 0x52c65206, 0x54245385, 0x554554a5, 0x55e255e0, 0x56c35625, 0x57435721, 0x57d557a1, 0x5be35a6c, 0x5da65c4b, 0x5f235e66, 0x60255f85, 0x622860cb, 0x63a56324, 0x65006446, 0x65406502, 0x65876542, 0x67856669, 0x69256828, 0x6a0669c2, 0x6b426ac4, 0x6bcb6b82, 0x6da56d24, 0x6eef6e45, 0x718670c6, 0x72e47245, 0x74057365, 0x74a274a0, 0x758474e5, 0x76887604, 0x78087784, 0x79867904, 0x7b6e7a49, 0x7dab7d24, 0x80c47f0e, 0x82a8814b, 0x842783a4, 0x86048508, 0x87688687, 0x88688860, 0x89c48963, 0x8b438a48, 0x8c2a8ba4, 0x8e428d67, 0x8ec08e82, 0x8ec08ec0, 0x8ec08ec0, 0x8ec18ec0, 0x8ee18ee0, 0x8f008f00, 0x8f208f01, 0x8f418f21, 0x8f618f60, 0x8f818f80, 0x8fa08fa0, 0x8fc08fa1, 0x8fc08fc0, 0x8fc08fc0, 0x8fc08fc0, 0x8fc18fc0, 0x8fe08fe0])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8fe18fe0, 0x90009000, 0x90019000, 0x90209020, 0x90219020, 0x90409040, 0x90419040, 0x90809061, 0x90809080, 0x90819080, 0x90a190a0, 0x90c090c0, 0x90e090c1, 0x910190e1, 0x91219120, 0x91419140, 0x91609160, 0x91809161, 0x91809180, 0x91809180, 0x91809180, 0x91819180, 0x91a091a0, 0x91a191a0, 0x91c091c0, 0x91c191c0, 0x91e091e0, 0x91e191e0, 0x92009200, 0x92019200, 0x92409221, 0x92409240, 0x92409240, 0x92409240, 0x92409240, 0x92609241, 0x92629260, 0x92c092a1, 0x92c092c0, 0x92e092c1, 0x92e092e0, 0x92e192e0, 0x93409302, 0x93449340, 0x940093c2, 0x94009400, 0x94239401, 0x94819480, 0x94c194a1, 0x950194e1, 0x95419521, 0x95609560, 0x95609560, 0x95809561, 0x95819580, 0x95c295a1, 0x96229601, 0x96609660, 0x96e09664, 0x96e096e0, 0x970196e1, 0x97209720, 0x97409721, 0x97409740])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x97409740, 0x97419740, 0x97809761, 0x97839780, 0x97e197e0, 0x98019800, 0x98809823, 0x98809880, 0x98809880, 0x98819880, 0x98a098a0, 0x98c098a1, 0x98e198c1, 0x99009900, 0x99209901, 0x99209920, 0x99209920, 0x99209920, 0x99209920, 0x99609922, 0x99609960, 0x99609960, 0x99609960, 0x99609960, 0x99809961, 0x99c19982, 0x9a2199e2, 0x9a649a41, 0x9ba19ae6, 0x9be09bc1, 0x9be09be0, 0x9c029be1, 0x9c619c41, 0x9ca09c81, 0x9ca19ca0, 0x9ce09cc1, 0x9ce09ce0, 0x9ce09ce0, 0x9ce09ce0, 0x9ce09ce0, 0x9ce09ce0, 0x9d629ce4, 0x9da09da0, 0x9dc29da1, 0x9e009e00, 0x9e009e00, 0x9e219e01, 0x9ea09e43, 0x9ec09ea1, 0x9ec09ec0, 0x9ec29ec0, 0x9f209f01, 0x9f209f20, 0x9f419f21, 0x9f819f61, 0x9fc19fa1, 0xa0009fe1, 0xa000a000, 0xa001a000, 0xa020a020, 0xa041a021, 0xa0a1a062, 0xa100a0c2, 0xa180a104])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa180a180, 0xa181a180, 0xa1c0a1a1, 0xa1c1a1c0, 0xa1e0a1e0, 0xa1e0a1e0, 0xa1e0a1e0, 0xa201a1e1, 0xa220a220, 0xa280a223, 0xa2a0a281, 0xa2c3a2a1, 0xa320a320, 0xa320a320, 0xa320a320, 0xa340a321, 0xa341a340, 0xa361a360, 0xa3a0a381, 0xa3a1a3a0, 0xa3c0a3c0, 0xa3c0a3c0, 0xa3c0a3c0, 0xa3c0a3c0, 0xa3c2a3c0, 0xa400a400, 0xa400a400, 0xa400a400, 0xa400a400, 0xa401a400, 0xa422a420, 0xa482a461, 0xa4e4a4c1, 0xa621a566, 0xa661a641, 0xa680a680, 0xa681a680, 0xa6c1a6a1, 0xa700a6e1, 0xa740a702, 0xa761a741, 0xa780a780, 0xa781a780, 0xa7e0a7a2, 0xa7e0a7e0, 0xa802a7e1, 0xa841a840, 0xa880a861, 0xa8e3a883, 0xa982a942, 0xa9e0a9c1, 0xaa20a9e2, 0xaa60aa22, 0xaa60aa60, 0xaa60aa60, 0xaa61aa60, 0xaa81aa80, 0xaaa0aaa0, 0xaae0aaa2, 0xab20aae2, 0xab20ab20, 0xab40ab21, 0xab60ab41, 0xab64ab60])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xac61abe4, 0xaca2ac81, 0xace1ace0, 0xad22ad01, 0xad61ad60, 0xada0ad81, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0ada0, 0xada0])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_135, packedNum_136, packedNum_137, packedNum_138, packedNum_139, packedNum_140, packedNum_141])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2e0003f, 0x80409c01, 0x4700c1b, 0xc0509e02, 0xc2f80c15, 0xe0412701, 0x451c0926, 0x702ca781, 0xd2be0615, 0x781c91c0, 0x825703d2, 0x1c114be0, 0x4da7824d, 0xbe0a3570, 0x2d14c156, 0x5b05e2b8, 0x198be0c4, 0xaf834d5c, 0xe45706d, 0xd481d8be, 0x7dad03c, 0x8b410452, 0x84491c21, 0x25d08d27, 0xc2568e12, 0xdae84cd3, 0xa1414409, 0x495c2948, 0x50ad2f85, 0xd6ae1634, 0x605cd7c2, 0x82470bcb, 0xb43149e1, 0xcda38649, 0xda1a34f0, 0x6d184356, 0x470de368, 0x3949e1c2, 0xa3874954, 0x1e34f0ed, 0x1543d6aa, 0xfe2c87d, 0x6b420352, 0x8514841, 0x24710e2d, 0x44549e22, 0xda388c97, 0xa2434f11, 0x4110496b, 0x712d2289, 0xd4be2625, 0xb89cd144, 0x835f13da, 0x1c510d82, 0x4d278a49, 0x8e2a26d1, 0xacd3c556, 0x6115db68, 0x598da2c4, 0x278b491c, 0x2e25516d, 0xd3c5d68e, 0x17daa8bc, 0x8b230455])
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x83405c61, 0x4f08823, 0xc620ae15, 0x338c617, 0xe1c06f0c, 0x853c4428, 0xf190ab89, 0x22ce3295, 0x70b45bc5, 0x325e1992, 0x70674cc3, 0xa5af0d0d, 0xce354631, 0xd91ac6b8, 0x631b6378, 0x6facc375, 0xb50e159c, 0x3956b1c6, 0x5c73ade, 0x1d023836, 0xae3a84f, 0x85617c23, 0x86f0c433, 0xc7628e1c, 0x4ab8ee53, 0xe2695f11, 0x65bc532c, 0x6199230b, 0x88c63325, 0x38f31987, 0xdc6a1ea3, 0xbc7c8d63, 0xfab18fb1, 0xd63fd671, 0x35bc80a, 0x5519d231, 0x838ae414, 0x2e90916c, 0x43461216, 0x194878c6, 0x222338df, 0x8d63dc69, 0x9151b489, 0x35422e37, 0x48d8aa46, 0xe3291d16, 0xe0e01723, 0xa13c2508, 0xf2402b85, 0x30ce4885, 0x38761bc3, 0x794f11ca, 0x7c922ae2, 0x54b39265, 0xb82e96f1, 0x2a978944, 0x5e259a71, 0x976cc4b3, 0x3393118c, 0x4d46b266, 0x58c9b8de, 0x276b3139, 0xad44f567, 0x9415ac9f])
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x817286b7, 0xca208e0e, 0x82b94613, 0xe1705f09, 0x81bc340c, 0xf290a387, 0x82ae5294, 0x38a057c4, 0xf16f158b, 0x589668c2, 0x9a3192cd, 0xce53c662, 0x531a8a88, 0x6f2aa359, 0xacac655c, 0xb595b59c, 0x57d6f2ba, 0x1549768c, 0x2c62b961, 0x8ba5945b, 0x969184b3, 0xc652d631, 0x4b68ce4e, 0xe359531a, 0xe5c46d2d, 0x4950b98d, 0x92ee2a97, 0xd8ca5e45, 0x217c110b, 0x2442fca, 0x5cc148a6, 0xf92f8d49, 0x8a613441, 0x30d5cc36, 0x5e2b1af9, 0xc5aca624, 0x3618c188, 0x6406e31c, 0x5b0c92c4, 0x32cb7194, 0x49e35a47, 0x9049547f, 0xa5d20d2b, 0xc6f4ca47, 0x53699899, 0xe6726f33, 0xad3c9968, 0x72c1aa95, 0xd6ba58b5, 0x393ad94b, 0x836d33db, 0x44d16de6, 0x4a2c98b1, 0xda69c5b3, 0xa55b8c4a, 0x4534eb79, 0xd548e6a2, 0x278f6934, 0x36257359, 0x99c804be, 0x35da2908, 0x69a6c347, 0x9b2d3ca9, 0x35f269ab])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4b26ce57, 0xa331a519, 0xa69c6736, 0x759cd2ac, 0x736eb69a, 0x149e36a4, 0x29b89548, 0xdb472153, 0x54af69e4, 0xcdb29bad, 0xd26d4552, 0xbd1b0db8, 0x5c37db61, 0xe16d8702, 0x361c0958, 0x71b5c389, 0x4dce36ac, 0x3949f9c8, 0x47e73237, 0x1d0938e7, 0xb6c390a2, 0xe52a874, 0x9a71d095, 0x8731443a, 0xe550eb4d, 0x73a9aa1c, 0xd27e7613, 0xf9dc8dce, 0x617c3bd1, 0xf0f06b87, 0xc62a9da5, 0xf8794593, 0xe6970ee2, 0x553bcbe1, 0xf58b27a4, 0xa29ec914, 0x7c2553dd, 0x990f96aa, 0x3edae1f4, 0xad07e564, 0x1fd190fd, 0x2463fe34, 0x5008c27d, 0xe349f919, 0x880c6d3f, 0x6d91024b, 0x8412b220, 0x68c882d6, 0x320f1a10, 0x446140da, 0xa5048ca8, 0x2636a0f1, 0xda7e2654, 0x8d950a4, 0x4542db6a, 0xff49a862, 0xa6a1ad14, 0x8725c41d, 0x9590f6d8, 0x4413621c, 0x6ac88b5c, 0xa2451d11, 0x24744ca7, 0x91549e8a])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x82222c93, 0x88bb6c44, 0xc951130a, 0x4461a722, 0x94d88a04, 0xa22a1511, 0xd137461a, 0xdd1b27e8, 0x751fa388, 0xb88d07c4, 0x361f11e6, 0x5947e2aa, 0x1c0f8904, 0x3e242971, 0x91455474, 0x915238b2, 0x495a2a48, 0x6aa93255, 0x25099127, 0x5644a5ae, 0x12bad095, 0x63425919, 0x2942464b, 0x51952e8c, 0xd4b634a5, 0x4b897c6, 0x2262d913, 0x9d684cab, 0xa1348c89, 0xc5a326b1, 0xca9b4614, 0x6b1a5328, 0x654de36a, 0x384da952, 0xb6a64d95, 0x9d2454e5, 0xd152d49a, 0x4d5a6a76, 0x6b87026c, 0x27adb13c, 0x26c4f9b6, 0x13f6b887, 0x5b6280db, 0xca125e50, 0x8da9436c, 0x55152728, 0x76baa335, 0x1290d854, 0x2369525b, 0x454a6dca, 0x322ca971, 0xd2a6c615, 0xbc05d448, 0x3f5381b9, 0xe108ea78, 0x2b9d213c, 0x7d85f3c0, 0x4fd5026e, 0x43ca3aa2, 0x2ae8b94f, 0xa5257d1e, 0xb57549a9, 0xd546b6a9, 0xa29aaad7])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6abc5755, 0x317d588b, 0xd4f02aab, 0xf2aa9f05, 0xf2825753, 0x124e5691, 0x99424bca, 0x6eb128a9, 0xd4ae5665, 0xbd5b95da, 0x4457c222, 0x4d488b01, 0xb62c2d11, 0xb146c559, 0x5f1630f8, 0x519322c8, 0x6b8b2a7c, 0x2cd5a157, 0x36c51126, 0x1678d8ac, 0xd3a2d099, 0x8acb5c51, 0x55e169ac, 0x4535222d, 0xb6d8a5a7, 0xa2d71b15, 0x68625b33, 0x896e0dcb, 0xc0b72de5, 0xd8b8a6e5, 0xe6db9726, 0x6e5d236a, 0x6badabac, 0x3e2ed5b9, 0xbc17c5dc, 0xd71654f8, 0x5e5be2b8, 0xac0bd47c, 0xaed5a16c, 0xc665da32, 0x566acab4, 0x1262d55b, 0x8a627451, 0xd9d15d6d, 0x45ef3e2e, 0xe6b8b426, 0x22f8d915, 0x4d645f63, 0x117baf0b, 0xa1222fc5, 0x88bf8443, 0x111164, 0x44604a23, 0x83688c12, 0x36309171, 0xc3574616, 0x1b9870c4, 0x624b1310, 0x48cc516e, 0xb1714543, 0x56d6322c, 0x18dadcc2, 0xcbe31c1f, 0xa1a4463])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb1a1868c, 0x66412331, 0x18baa225, 0x2b251799, 0x9c666363, 0xb594acac, 0x592232b5, 0xd8a22546, 0x1b5d1978, 0x64662be3, 0x988f0c9c, 0xa2332111, 0xc1244668, 0x1719b688, 0x62eba309, 0x2f8ce07c, 0x3291a19d, 0x24467a3e, 0x18cae8cb, 0x63c33f19, 0xcd006265, 0x4589a10d, 0x668cb734, 0x44dca324, 0x934b145a, 0xa45969a2, 0xb9a78bcc, 0xa13e3295, 0xd8d4c606, 0x99f1aa8, 0x646ad223, 0x698e8d64, 0xbe35b5c1, 0xa3a466ba, 0x185ac8aa, 0x65634b5f, 0x8cd856e, 0x364129b1, 0x14a6cca3, 0x9b548cda, 0x9a229095, 0xadbb466d, 0x9179918b, 0x56be36b0, 0x9accd2d6, 0x6b5b5a9a, 0x4a546beb, 0xf1b8688a, 0x9ab22e91, 0xf0dcd746, 0x509f191a, 0x606e9be3, 0x758d8dcc, 0x3e3775f1, 0xd5a44613, 0x1d1bc8c8, 0x646b82d3, 0x8aaded7c, 0x2eb15969, 0x46a6aa33, 0x14a488d7, 0x63a34f19, 0x8dec785d, 0xcd1592af])
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x76fda9b7, 0x16b6e035, 0x2b84d7dc, 0x1d6570e3, 0x89c40c4e, 0xf9aa38a5, 0xdce1c596, 0x8e971c6a, 0x6c721363, 0xc94d871b, 0x36394971, 0x88b6c72d, 0x5dcc4d8, 0x3881b9be, 0x8e7583f, 0xb9c13dcd, 0x5f3cc2b, 0xd1026e81, 0xca3a324f, 0xee814f73, 0x57d212a, 0x7745a9a6, 0x36b6e935, 0x9ba8d7dd, 0xb4577562, 0x7dd78b6e, 0x1c2abb11, 0xaae485d7, 0x98575ca2, 0x4e7651f3, 0xd94bced2, 0xb13b6999, 0xeed66772, 0x5b9dead4, 0x7652f3bf, 0x6d4f0366, 0xbb6939e1, 0xb5d789aa, 0x9e46c2f1, 0x5b4bcad8, 0x2f336e78, 0x1165e78a, 0x97a630bd, 0xa088f0c6, 0x23d6511e, 0x8a6c7b12, 0xb1e9688e, 0xb83e3db1, 0xb8f797c7, 0xc4d91d24, 0x687c1be3, 0xd34d8f8d, 0x363c2d31, 0xea25c7ca, 0xdd1f36c8, 0x7d2b23c6, 0x4d8fad78, 0x3d2d11dc, 0x46c79dba, 0x9f7ce8fb, 0x4373f018, 0xcfd1627e, 0x89b1fb2d, 0xe7f5373f])
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf8daff36, 0x6c011b9f, 0xd6e7dab, 0xf2020f90, 0x752e4065, 0xf90227c7, 0xb1f1f06, 0x687deb04, 0x18cb00d, 0xb2be919a, 0xfad6d7c6, 0xd31de4d8, 0x7a1ba3c2, 0xcf900e74, 0x3be97206, 0xb6481d32, 0x2088c8f9, 0xabc3e959, 0x90494481, 0x4110ea68, 0x4461a241, 0xc2890584, 0x241a9120, 0x7c5c839a, 0xd2108d90, 0x48314235, 0xc50986e8, 0x2a5ba142, 0x51781a34, 0x178b30b4, 0xb741f5b6, 0xc87c862, 0xd121a2f9, 0x846303c0, 0x68d0c468, 0xbc2d5a1b, 0xc5e8722e, 0xa188cb0e, 0xeb2c3d19, 0x91056d87, 0x2d522168, 0x488a363c, 0x3af90c57, 0xc43d1922, 0x204488e3, 0x12252891, 0x39a244c9, 0xe907c5c8, 0x4e1f216a, 0x688a0be4, 0x298f90fc, 0xba442d12, 0x1546485e, 0x18a208f1, 0x8b037456, 0x2dd16962, 0x3c4d1a2e, 0x4518bdb7, 0x6318a518, 0xa2f43f16, 0x90fd6e8c, 0x9182336f, 0xc8d63646, 0x668907e7])
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa46f1923, 0xc5707d23, 0x1a39af91, 0xde2abc6d, 0xd31d4618, 0x775ba208, 0x4a8f0234, 0x3e28d1e8, 0x2247e52a, 0x20a46901, 0xd5a4268d, 0x8722ebc8, 0x8db07c5e, 0x4615963a, 0x56a8d2b3, 0x23aadb1c, 0x5aa48691, 0x8ffc7c79, 0x95d231ac, 0xc872bc48, 0x36f922a7, 0x64891823, 0x357c8023, 0x120fcf92, 0x1e3246cd, 0xe0fa4749, 0x915f21ca, 0x567d22ac, 0x358cd004, 0xa24731aa, 0x19464799, 0x1e2008e9, 0x876be491, 0x68f24b43, 0xc96d2e4a, 0xb55931a7, 0x64e8cb26, 0xc3149d59, 0x92816293, 0xd1664d4a, 0x7946b749, 0x929eaf94, 0x7bd491d9, 0x1478912, 0x1d9a29eb, 0x9527bd69, 0x7f292378, 0xd891e534, 0x4389927b, 0x4d68edab, 0x2aca8d3d, 0xa6a56956, 0x179824bc, 0x95ab2b09, 0x47f2ba37, 0xac291e58, 0x34366d27, 0xde968f21, 0xa2acb2d3, 0xcf4b5696, 0xf17a0e6b, 0x596eb2c1, 0x449b2e24, 0x6cbad158])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf46583da, 0x8a5eacb2, 0x80b14be1, 0x8b2aa449, 0xb4d12564, 0x5e96da2c, 0x618d92f4, 0xb14c51ba, 0x3216e98c, 0x975a04ab, 0x99532b88, 0x6ab3326d, 0xc9ed762b, 0x36d99db2, 0x65f8a334, 0xab6cd316, 0xf34d6e9a, 0x84fd6326, 0xf7b91bb3, 0xb0c513a3, 0x74d81b26, 0x9459b43, 0xb66e2cad, 0xb122cde5, 0xdb382658, 0xe4d26714, 0x629ca374, 0x6b0dd318, 0x2eb44956, 0x39a65715, 0xd56744db, 0x941aec5a, 0x6db3ab65, 0xcc114676, 0x56d9de2c, 0xe77add3c, 0x49fac84d, 0xef7a3767, 0x818a2847, 0xe9b0364c, 0x328b3686, 0x6cf2595a, 0x72459e8b, 0xb67b4cb1, 0xf5a4cf89, 0xc13ec6e9, 0xdc1b2650, 0x6c9ccb04, 0x714d93c9, 0x3e4fcdf1, 0xb357c6aa, 0x9596548c, 0x5c533350, 0xe0c256d, 0x4de1f266, 0x17c9d0b8, 0x1a44a93d, 0x2b62e29d, 0x93386065, 0xa582700d, 0xc9ecb64e, 0xe6d93fa7, 0xe46b1f1f, 0x83467c6b])
set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x9a336acf, 0x3eb6bfcd, 0xf9340708, 0xec5c2710, 0x549f0be4, 0xfe6e917b, 0x3143f5b1, 0x3906e9a4, 0x5ba772c5, 0xa0122cfa, 0x68aca24d, 0x43ed3681, 0x25e64127, 0x1ab4cccb, 0xda7504d3, 0xab4c66a0, 0x95b680ac, 0xc6412650, 0x8e942b5, 0x63209528, 0x64746b63, 0x3194ae8c, 0x1d2750c9, 0xbd0db4ea, 0x6cd9a216, 0x657d2334, 0x88adb40d, 0xa6512972, 0x40c7486d, 0x1b21b6a9, 0x85e3a471, 0xc50fd74, 0xd1658a8a, 0xa656b12a, 0x68c4dab4, 0x1b2c6ed5, 0x346b6d7d, 0xd5ba5e8b, 0xda1122cb, 0x868acaa4, 0x2440d368, 0x74659863, 0x1a5eacb4, 0xa62aad09, 0xaaf9b465, 0x1e971f48, 0x44a40ae5, 0x90269479, 0xa6522932, 0x4896ca48, 0xdb2922d9, 0xa51a2526, 0x4894aa6c, 0x52ed3296, 0xa5ca6126, 0x29a2b94c, 0x81a53211, 0x94da4ca6, 0x61b29c29, 0xca703653, 0xe6894eb6, 0x253e9b29, 0xb4ca812, 0x82a24995])
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x911a5471, 0x6952b5ca, 0x46972a64, 0x6ca9d1a5, 0xa92d9540, 0x9a5540d2, 0x51a34aac, 0x1b2ac699, 0xab8b655a, 0xd951a34, 0x5605b2af, 0x354ac5b6, 0x2aa4b959, 0x1ae55697, 0x95634cab, 0xc932ad49, 0xcacdb655, 0x56d95a46, 0x656c1b2b, 0xc36cadd3, 0xb2b60d95, 0xd4305729, 0xc15b86ca, 0x725b2b82, 0x4cabd265, 0xb48c9582, 0x32575192, 0x5d244aee, 0x1b2bb689, 0xaf436579, 0x4895e86c, 0x57cd12ba, 0x344afe36, 0x2bf8c960, 0x232582d1, 0x95f464af, 0xf1b2c268, 0x4b0da257, 0x54696203, 0xa58cd12c, 0x3a34b101, 0xd2c86896, 0x291f5928, 0xab52246b, 0x87176c28, 0x38b141a5, 0xc7269630, 0x1a5904e2, 0x61b6cb25, 0x1b2a6489, 0xb2e2a597, 0x2a566052, 0x59c8d2cd, 0x354b3d36, 0x2cc6a968, 0x41a59ad5, 0x969134b4, 0x8d72d346, 0xcb54365a, 0x74696b16, 0x65b01b2d, 0x9c60b64b, 0xb2d34696, 0x6cb65b41])
set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa96e46cb, 0xbc8d2dd8, 0x34b7dae5, 0xd34b9702, 0xae5a2572, 0x6a35cb48, 0x532d4499, 0xb58a65aa, 0x8d970a6c, 0x5c69b2e2, 0x96cb9036, 0x2e64d972, 0xcb65c81b, 0x971860b9, 0xc582e50d, 0xcb9cb65c, 0xb2996d14, 0x25c5192d, 0x4c64ba23, 0x12e84897, 0xaa365d2d, 0xd97586cb, 0xd8912eb0, 0x6cba5a25, 0xee48976c, 0x225db192, 0x75464bbd, 0x912ec8c9, 0xbb6365e0, 0x6978a44, 0x5e64d2f2, 0x34bd122, 0x2f526979, 0xd1f5ec91, 0xb6f246bd, 0x3176f08a, 0x8bcc1a5e, 0x52697a03, 0xa5ec4e2f, 0x8b6cbe11, 0x12f84697, 0xe6365c09, 0x697cc54b, 0xf69b2fa4, 0x52bf1b25, 0xfe2a57e8, 0x2a5fa952, 0x5d464bf9, 0x54aff0a5, 0xba632600, 0x2a580852, 0x606d3302, 0xa44c1126, 0x3016897f, 0x12260b1b, 0x981344c0, 0xe14b068d, 0xc20a960, 0x62c18286, 0x66135b30, 0x5b6cc283, 0xb30c0d98, 0x393661a9, 0xd98796cc])
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22db3102, 0x6cc48b66, 0x144d989a, 0x3062a5b3, 0x8706cc2c, 0x5b3112c1, 0xc3428628, 0x2a18785c, 0x62a57313, 0xa4cc59a6, 0x7168ab8b, 0x1a663117, 0xb8b464c6, 0x3177178a, 0x4c652663, 0x18bb6])
set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_143, packedNum_144, packedNum_145, packedNum_146, packedNum_147, packedNum_148, packedNum_149, packedNum_150, packedNum_151, packedNum_152, packedNum_153, packedNum_154, packedNum_155, packedNum_156, packedNum_157])
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff, 0xffffffff, 0xffffffff])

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

def m_932 : Nat := packedNum_15
def s_932 : List Nat := [packedNum_16, packedNum_17, packedNum_18, 0xf000f000]
def g_932 : Nat := packedNum_19
def bds_932 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_932 : KnownBin bds_932 := by intro b hb; simp [bds_932] at hb
theorem sub_932 : ∀ b ∈ bds_932, m_932 &&& b.1 = b.1 := by intro b hb; simp [bds_932] at hb
theorem gl_932 : ∀ b ∈ bds_932, canon b.1 g_932 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_932] at hb
set_option maxRecDepth 10000 in
def f_932 : Nat → Nat × Nat := unpackForestF packedNum_20 5 10
set_option maxRecDepth 10000 in
def l_932 : Nat → Nat → Option Nat := unpackLinksF packedNum_21 packedNum_22 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_932 : dagCheckRootsF m_932 g_932 bds_932 (dagRefF 64 (dagTraceF m_932 s_932 5 f_932) l_932 0) s_932 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_932_0 : treeBlockF 0 16 (dagCheckNodeF m_932 g_932 bds_932 64 (dagTraceF m_932 s_932 5 f_932) l_932) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_932_1 : treeBlockF 16 32 (dagCheckNodeF m_932 g_932 bds_932 64 (dagTraceF m_932 s_932 5 f_932) l_932) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_932_2 : treeBlockF 32 48 (dagCheckNodeF m_932 g_932 bds_932 64 (dagTraceF m_932 s_932 5 f_932) l_932) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_932_3 : treeBlockF 48 64 (dagCheckNodeF m_932 g_932 bds_932 64 (dagTraceF m_932 s_932 5 f_932) l_932) = true := by decide +kernel
theorem nj_932_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_932 g_932 bds_932 64 (dagTraceF m_932 s_932 5 f_932) l_932) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_932_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_932_1 h1 h2)
theorem nj_932_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_932 g_932 bds_932 64 (dagTraceF m_932 s_932 5 f_932) l_932) k = true := block_join nj_932_1 (fun _ h1 h2 => treeBlockF_at nb_932_2 h1 h2)
theorem nj_932_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_932 g_932 bds_932 64 (dagTraceF m_932 s_932 5 f_932) l_932) k = true := block_join nj_932_2 (fun _ h1 h2 => treeBlockF_at nb_932_3 h1 h2)
theorem nc_932 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_932 g_932 bds_932 64 (dagTraceF m_932 s_932 5 f_932) l_932) k = true := nj_932_3
theorem lb_932 : LowerBin m_932 s_932 g_932 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_932 sub_932 gl_932 rc_932 nc_932
def m_1072 : Nat := packedNum_23
def s_1072 : List Nat := [packedNum_24, packedNum_25, packedNum_26, packedNum_27, 0xff00ff00]
def g_1072 : Nat := packedNum_28
def bds_1072 : List (Nat × List Nat × Nat × Nat) := [(m_932, s_932, 6, g_932)]
theorem kn_1072 : KnownBin bds_1072 := by
  intro b hb; simp only [bds_1072, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_932
theorem sub_1072 : ∀ b ∈ bds_1072, m_1072 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1072, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1072 : ∀ b ∈ bds_1072, canon b.1 g_1072 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1072, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1072 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1072 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1072 : dagCheckRootsF m_1072 g_1072 bds_1072 (dagRefF 0 (dagTraceF m_1072 s_1072 6 f_1072) l_1072 0) s_1072 6 = true := by decide +kernel
theorem nc_1072 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1072 g_1072 bds_1072 0 (dagTraceF m_1072 s_1072 6 f_1072) l_1072) k = true := by omega
theorem lb_1072 : LowerBin m_1072 s_1072 g_1072 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1072 sub_1072 gl_1072 rc_1072 nc_1072
def m_1068 : Nat := packedNum_29
def s_1068 : List Nat := [packedNum_30, packedNum_31, packedNum_32, packedNum_33, 0xf0f0f0f0]
def g_1068 : Nat := packedNum_34
def bds_1068 : List (Nat × List Nat × Nat × Nat) := [(m_932, s_932, 6, g_932)]
theorem kn_1068 : KnownBin bds_1068 := by
  intro b hb; simp only [bds_1068, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_932
theorem sub_1068 : ∀ b ∈ bds_1068, m_1068 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1068, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1068 : ∀ b ∈ bds_1068, canon b.1 g_1068 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1068, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1068 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1068 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1068 : dagCheckRootsF m_1068 g_1068 bds_1068 (dagRefF 0 (dagTraceF m_1068 s_1068 6 f_1068) l_1068 0) s_1068 6 = true := by decide +kernel
theorem nc_1068 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1068 g_1068 bds_1068 0 (dagTraceF m_1068 s_1068 6 f_1068) l_1068) k = true := by omega
theorem lb_1068 : LowerBin m_1068 s_1068 g_1068 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1068 sub_1068 gl_1068 rc_1068 nc_1068
def m_723 : Nat := packedNum_35
def s_723 : List Nat := [packedNum_36, packedNum_37, packedNum_38]
def g_723 : Nat := packedNum_39
def bds_723 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_723 : KnownBin bds_723 := by intro b hb; simp [bds_723] at hb
theorem sub_723 : ∀ b ∈ bds_723, m_723 &&& b.1 = b.1 := by intro b hb; simp [bds_723] at hb
theorem gl_723 : ∀ b ∈ bds_723, canon b.1 g_723 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_723] at hb
set_option maxRecDepth 10000 in
def f_723 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_723 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_723 : dagCheckRootsF m_723 g_723 bds_723 (dagRefF 1 (dagTraceF m_723 s_723 3 f_723) l_723 0) s_723 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_723_0 : treeBlockF 0 1 (dagCheckNodeF m_723 g_723 bds_723 1 (dagTraceF m_723 s_723 3 f_723) l_723) = true := by decide +kernel
theorem nc_723 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_723 g_723 bds_723 1 (dagTraceF m_723 s_723 3 f_723) l_723) k = true := (fun _ h1 h2 => treeBlockF_at nb_723_0 h1 h2)
theorem lb_723 : LowerBin m_723 s_723 g_723 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_723 sub_723 gl_723 rc_723 nc_723
def m_1000 : Nat := packedNum_40
def s_1000 : List Nat := [packedNum_41, packedNum_42, packedNum_43, packedNum_44]
def g_1000 : Nat := packedNum_45
def bds_1000 : List (Nat × List Nat × Nat × Nat) := [(m_723, s_723, 4, g_723)]
theorem kn_1000 : KnownBin bds_1000 := by
  intro b hb; simp only [bds_1000, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_723
theorem sub_1000 : ∀ b ∈ bds_1000, m_1000 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1000, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1000 : ∀ b ∈ bds_1000, canon b.1 g_1000 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1000, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1000 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1000 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1000 : dagCheckRootsF m_1000 g_1000 bds_1000 (dagRefF 0 (dagTraceF m_1000 s_1000 4 f_1000) l_1000 0) s_1000 4 = true := by decide +kernel
theorem nc_1000 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1000 g_1000 bds_1000 0 (dagTraceF m_1000 s_1000 4 f_1000) l_1000) k = true := by omega
theorem lb_1000 : LowerBin m_1000 s_1000 g_1000 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1000 sub_1000 gl_1000 rc_1000 nc_1000
def m_721 : Nat := packedNum_46
def s_721 : List Nat := [packedNum_47, packedNum_48, packedNum_49]
def g_721 : Nat := packedNum_50
def bds_721 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_721 : KnownBin bds_721 := by intro b hb; simp [bds_721] at hb
theorem sub_721 : ∀ b ∈ bds_721, m_721 &&& b.1 = b.1 := by intro b hb; simp [bds_721] at hb
theorem gl_721 : ∀ b ∈ bds_721, canon b.1 g_721 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_721] at hb
set_option maxRecDepth 10000 in
def f_721 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_721 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_721 : dagCheckRootsF m_721 g_721 bds_721 (dagRefF 1 (dagTraceF m_721 s_721 3 f_721) l_721 0) s_721 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_721_0 : treeBlockF 0 1 (dagCheckNodeF m_721 g_721 bds_721 1 (dagTraceF m_721 s_721 3 f_721) l_721) = true := by decide +kernel
theorem nc_721 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_721 g_721 bds_721 1 (dagTraceF m_721 s_721 3 f_721) l_721) k = true := (fun _ h1 h2 => treeBlockF_at nb_721_0 h1 h2)
theorem lb_721 : LowerBin m_721 s_721 g_721 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_721 sub_721 gl_721 rc_721 nc_721
def m_999 : Nat := packedNum_51
def s_999 : List Nat := [packedNum_52, packedNum_53, packedNum_54, packedNum_55]
def g_999 : Nat := packedNum_56
def bds_999 : List (Nat × List Nat × Nat × Nat) := [(m_721, s_721, 4, g_721)]
theorem kn_999 : KnownBin bds_999 := by
  intro b hb; simp only [bds_999, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_721
theorem sub_999 : ∀ b ∈ bds_999, m_999 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_999, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_999 : ∀ b ∈ bds_999, canon b.1 g_999 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_999, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_999 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_999 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_999 : dagCheckRootsF m_999 g_999 bds_999 (dagRefF 0 (dagTraceF m_999 s_999 4 f_999) l_999 0) s_999 4 = true := by decide +kernel
theorem nc_999 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_999 g_999 bds_999 0 (dagTraceF m_999 s_999 4 f_999) l_999) k = true := by omega
theorem lb_999 : LowerBin m_999 s_999 g_999 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_999 sub_999 gl_999 rc_999 nc_999
def m_968 : Nat := packedNum_57
def s_968 : List Nat := [packedNum_58, packedNum_59, packedNum_60, packedNum_35]
def g_968 : Nat := packedNum_61
def bds_968 : List (Nat × List Nat × Nat × Nat) := [(m_723, s_723, 4, g_723)]
theorem kn_968 : KnownBin bds_968 := by
  intro b hb; simp only [bds_968, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_723
theorem sub_968 : ∀ b ∈ bds_968, m_968 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_968, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_968 : ∀ b ∈ bds_968, canon b.1 g_968 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_968, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_968 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_968 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_968 : dagCheckRootsF m_968 g_968 bds_968 (dagRefF 0 (dagTraceF m_968 s_968 3 f_968) l_968 0) s_968 3 = true := by decide +kernel
theorem nc_968 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_968 g_968 bds_968 0 (dagTraceF m_968 s_968 3 f_968) l_968) k = true := by omega
theorem lb_968 : LowerBin m_968 s_968 g_968 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_968 sub_968 gl_968 rc_968 nc_968
def m_991 : Nat := packedNum_62
def s_991 : List Nat := [packedNum_63, packedNum_64, packedNum_65, packedNum_66]
def g_991 : Nat := packedNum_67
def bds_991 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_991 : KnownBin bds_991 := by intro b hb; simp [bds_991] at hb
theorem sub_991 : ∀ b ∈ bds_991, m_991 &&& b.1 = b.1 := by intro b hb; simp [bds_991] at hb
theorem gl_991 : ∀ b ∈ bds_991, canon b.1 g_991 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_991] at hb
set_option maxRecDepth 10000 in
def f_991 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_991 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_991 : dagCheckRootsF m_991 g_991 bds_991 (dagRefF 1 (dagTraceF m_991 s_991 3 f_991) l_991 0) s_991 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_991_0 : treeBlockF 0 1 (dagCheckNodeF m_991 g_991 bds_991 1 (dagTraceF m_991 s_991 3 f_991) l_991) = true := by decide +kernel
theorem nc_991 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_991 g_991 bds_991 1 (dagTraceF m_991 s_991 3 f_991) l_991) k = true := (fun _ h1 h2 => treeBlockF_at nb_991_0 h1 h2)
theorem lb_991 : LowerBin m_991 s_991 g_991 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_991 sub_991 gl_991 rc_991 nc_991
def m_983 : Nat := packedNum_68
def s_983 : List Nat := [packedNum_69, packedNum_70, packedNum_71, packedNum_72]
def g_983 : Nat := packedNum_73
def bds_983 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_983 : KnownBin bds_983 := by intro b hb; simp [bds_983] at hb
theorem sub_983 : ∀ b ∈ bds_983, m_983 &&& b.1 = b.1 := by intro b hb; simp [bds_983] at hb
theorem gl_983 : ∀ b ∈ bds_983, canon b.1 g_983 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_983] at hb
set_option maxRecDepth 10000 in
def f_983 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_983 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_983 : dagCheckRootsF m_983 g_983 bds_983 (dagRefF 1 (dagTraceF m_983 s_983 3 f_983) l_983 0) s_983 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_983_0 : treeBlockF 0 1 (dagCheckNodeF m_983 g_983 bds_983 1 (dagTraceF m_983 s_983 3 f_983) l_983) = true := by decide +kernel
theorem nc_983 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_983 g_983 bds_983 1 (dagTraceF m_983 s_983 3 f_983) l_983) k = true := (fun _ h1 h2 => treeBlockF_at nb_983_0 h1 h2)
theorem lb_983 : LowerBin m_983 s_983 g_983 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_983 sub_983 gl_983 rc_983 nc_983
def m_1080 : Nat := packedNum_74
def s_1080 : List Nat := [packedNum_75, packedNum_76, packedNum_77, packedNum_78, packedNum_40]
def g_1080 : Nat := packedNum_79
def bds_1080 : List (Nat × List Nat × Nat × Nat) := [(m_1000, s_1000, 5, g_1000), (m_999, s_999, 5, g_999), (m_968, s_968, 4, g_968), (m_991, s_991, 4, g_991), (m_983, s_983, 4, g_983), (m_723, s_723, 4, g_723)]
theorem kn_1080 : KnownBin bds_1080 := by
  intro b hb; simp only [bds_1080, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1000
  · exact lb_999
  · exact lb_968
  · exact lb_991
  · exact lb_983
  · exact lb_723
theorem sub_1080 : ∀ b ∈ bds_1080, m_1080 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1080, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1080 : ∀ b ∈ bds_1080, canon b.1 g_1080 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1080, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1080 : Nat → Nat × Nat := unpackForestF packedNum_80 3 10
set_option maxRecDepth 10000 in
def l_1080 : Nat → Nat → Option Nat := unpackLinksF packedNum_81 packedNum_82 7 3 10 3 4
set_option maxHeartbeats 0 in
theorem rc_1080 : dagCheckRootsF m_1080 g_1080 bds_1080 (dagRefF 8 (dagTraceF m_1080 s_1080 6 f_1080) l_1080 0) s_1080 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1080_0 : treeBlockF 0 8 (dagCheckNodeF m_1080 g_1080 bds_1080 8 (dagTraceF m_1080 s_1080 6 f_1080) l_1080) = true := by decide +kernel
theorem nc_1080 : ∀ k, 0 ≤ k → k < 8 → (dagCheckNodeF m_1080 g_1080 bds_1080 8 (dagTraceF m_1080 s_1080 6 f_1080) l_1080) k = true := (fun _ h1 h2 => treeBlockF_at nb_1080_0 h1 h2)
theorem lb_1080 : LowerBin m_1080 s_1080 g_1080 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1080 sub_1080 gl_1080 rc_1080 nc_1080
def m_724 : Nat := 0xaaaa0000
def s_724 : List Nat := [0x22220000, 0xa0a0000, 0xaa0000]
def g_724 : Nat := 0x22a0000
def bds_724 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_724 : KnownBin bds_724 := by intro b hb; simp [bds_724] at hb
theorem sub_724 : ∀ b ∈ bds_724, m_724 &&& b.1 = b.1 := by intro b hb; simp [bds_724] at hb
theorem gl_724 : ∀ b ∈ bds_724, canon b.1 g_724 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_724] at hb
set_option maxRecDepth 10000 in
def f_724 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_724 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_724 : dagCheckRootsF m_724 g_724 bds_724 (dagRefF 1 (dagTraceF m_724 s_724 3 f_724) l_724 0) s_724 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_724_0 : treeBlockF 0 1 (dagCheckNodeF m_724 g_724 bds_724 1 (dagTraceF m_724 s_724 3 f_724) l_724) = true := by decide +kernel
theorem nc_724 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_724 g_724 bds_724 1 (dagTraceF m_724 s_724 3 f_724) l_724) k = true := (fun _ h1 h2 => treeBlockF_at nb_724_0 h1 h2)
theorem lb_724 : LowerBin m_724 s_724 g_724 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_724 sub_724 gl_724 rc_724 nc_724
def m_1001 : Nat := 0xffff0000
def s_1001 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_1001 : Nat := 0x577f0000
def bds_1001 : List (Nat × List Nat × Nat × Nat) := [(m_724, s_724, 4, g_724)]
theorem kn_1001 : KnownBin bds_1001 := by
  intro b hb; simp only [bds_1001, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_724
theorem sub_1001 : ∀ b ∈ bds_1001, m_1001 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1001, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1001 : ∀ b ∈ bds_1001, canon b.1 g_1001 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1001, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1001 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1001 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1001 : dagCheckRootsF m_1001 g_1001 bds_1001 (dagRefF 0 (dagTraceF m_1001 s_1001 4 f_1001) l_1001 0) s_1001 4 = true := by decide +kernel
theorem nc_1001 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1001 g_1001 bds_1001 0 (dagTraceF m_1001 s_1001 4 f_1001) l_1001) k = true := by omega
theorem lb_1001 : LowerBin m_1001 s_1001 g_1001 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1001 sub_1001 gl_1001 rc_1001 nc_1001
def m_938 : Nat := packedNum_83
def s_938 : List Nat := [packedNum_84, packedNum_85, packedNum_86, 0xaaaa0000]
def g_938 : Nat := packedNum_87
def bds_938 : List (Nat × List Nat × Nat × Nat) := [(m_724, s_724, 4, g_724)]
theorem kn_938 : KnownBin bds_938 := by
  intro b hb; simp only [bds_938, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_724
theorem sub_938 : ∀ b ∈ bds_938, m_938 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_938, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_938 : ∀ b ∈ bds_938, canon b.1 g_938 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_938, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_938 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_938 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_938 : dagCheckRootsF m_938 g_938 bds_938 (dagRefF 0 (dagTraceF m_938 s_938 3 f_938) l_938 0) s_938 3 = true := by decide +kernel
theorem nc_938 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_938 g_938 bds_938 0 (dagTraceF m_938 s_938 3 f_938) l_938) k = true := by omega
theorem lb_938 : LowerBin m_938 s_938 g_938 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_938 sub_938 gl_938 rc_938 nc_938
def m_961 : Nat := packedNum_88
def s_961 : List Nat := [packedNum_89, packedNum_90, packedNum_91, 0xff000000]
def g_961 : Nat := packedNum_92
def bds_961 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_961 : KnownBin bds_961 := by intro b hb; simp [bds_961] at hb
theorem sub_961 : ∀ b ∈ bds_961, m_961 &&& b.1 = b.1 := by intro b hb; simp [bds_961] at hb
theorem gl_961 : ∀ b ∈ bds_961, canon b.1 g_961 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_961] at hb
set_option maxRecDepth 10000 in
def f_961 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_961 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_961 : dagCheckRootsF m_961 g_961 bds_961 (dagRefF 1 (dagTraceF m_961 s_961 3 f_961) l_961 0) s_961 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_961_0 : treeBlockF 0 1 (dagCheckNodeF m_961 g_961 bds_961 1 (dagTraceF m_961 s_961 3 f_961) l_961) = true := by decide +kernel
theorem nc_961 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_961 g_961 bds_961 1 (dagTraceF m_961 s_961 3 f_961) l_961) k = true := (fun _ h1 h2 => treeBlockF_at nb_961_0 h1 h2)
theorem lb_961 : LowerBin m_961 s_961 g_961 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_961 sub_961 gl_961 rc_961 nc_961
def m_953 : Nat := packedNum_93
def s_953 : List Nat := [packedNum_94, packedNum_95, packedNum_96, 0xf0f00000]
def g_953 : Nat := packedNum_97
def bds_953 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_953 : KnownBin bds_953 := by intro b hb; simp [bds_953] at hb
theorem sub_953 : ∀ b ∈ bds_953, m_953 &&& b.1 = b.1 := by intro b hb; simp [bds_953] at hb
theorem gl_953 : ∀ b ∈ bds_953, canon b.1 g_953 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_953] at hb
set_option maxRecDepth 10000 in
def f_953 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_953 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_953 : dagCheckRootsF m_953 g_953 bds_953 (dagRefF 1 (dagTraceF m_953 s_953 3 f_953) l_953 0) s_953 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_953_0 : treeBlockF 0 1 (dagCheckNodeF m_953 g_953 bds_953 1 (dagTraceF m_953 s_953 3 f_953) l_953) = true := by decide +kernel
theorem nc_953 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_953 g_953 bds_953 1 (dagTraceF m_953 s_953 3 f_953) l_953) k = true := (fun _ h1 h2 => treeBlockF_at nb_953_0 h1 h2)
theorem lb_953 : LowerBin m_953 s_953 g_953 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_953 sub_953 gl_953 rc_953 nc_953
def m_1076 : Nat := packedNum_98
def s_1076 : List Nat := [packedNum_99, packedNum_100, packedNum_101, packedNum_102, 0xffff0000]
def g_1076 : Nat := packedNum_103
def bds_1076 : List (Nat × List Nat × Nat × Nat) := [(m_1001, s_1001, 5, g_1001), (m_999, s_999, 5, g_999), (m_938, s_938, 4, g_938), (m_961, s_961, 4, g_961), (m_953, s_953, 4, g_953), (m_724, s_724, 4, g_724)]
theorem kn_1076 : KnownBin bds_1076 := by
  intro b hb; simp only [bds_1076, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1001
  · exact lb_999
  · exact lb_938
  · exact lb_961
  · exact lb_953
  · exact lb_724
theorem sub_1076 : ∀ b ∈ bds_1076, m_1076 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1076, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1076 : ∀ b ∈ bds_1076, canon b.1 g_1076 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1076, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1076 : Nat → Nat × Nat := unpackForestF packedNum_80 3 10
set_option maxRecDepth 10000 in
def l_1076 : Nat → Nat → Option Nat := unpackLinksF packedNum_81 packedNum_82 7 3 10 3 4
set_option maxHeartbeats 0 in
theorem rc_1076 : dagCheckRootsF m_1076 g_1076 bds_1076 (dagRefF 8 (dagTraceF m_1076 s_1076 6 f_1076) l_1076 0) s_1076 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1076_0 : treeBlockF 0 8 (dagCheckNodeF m_1076 g_1076 bds_1076 8 (dagTraceF m_1076 s_1076 6 f_1076) l_1076) = true := by decide +kernel
theorem nc_1076 : ∀ k, 0 ≤ k → k < 8 → (dagCheckNodeF m_1076 g_1076 bds_1076 8 (dagTraceF m_1076 s_1076 6 f_1076) l_1076) k = true := (fun _ h1 h2 => treeBlockF_at nb_1076_0 h1 h2)
theorem lb_1076 : LowerBin m_1076 s_1076 g_1076 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1076 sub_1076 gl_1076 rc_1076 nc_1076
def m_1081 : Nat := 0xffffffff
def s_1081 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_1081 : Nat := 0x577f777f
def bds_1081 : List (Nat × List Nat × Nat × Nat) := [(m_1001, s_1001, 5, g_1001)]
theorem kn_1081 : KnownBin bds_1081 := by
  intro b hb; simp only [bds_1081, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1001
theorem sub_1081 : ∀ b ∈ bds_1081, m_1081 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1081, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1081 : ∀ b ∈ bds_1081, canon b.1 g_1081 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1081, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1081 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1081 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1081 : dagCheckRootsF m_1081 g_1081 bds_1081 (dagRefF 0 (dagTraceF m_1081 s_1081 5 f_1081) l_1081 0) s_1081 5 = true := by decide +kernel
theorem nc_1081 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1081 g_1081 bds_1081 0 (dagTraceF m_1081 s_1081 5 f_1081) l_1081) k = true := by omega
theorem lb_1081 : LowerBin m_1081 s_1081 g_1081 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1081 sub_1081 gl_1081 rc_1081 nc_1081
def m_1077 : Nat := packedNum_104
def s_1077 : List Nat := [packedNum_105, packedNum_106, packedNum_107, packedNum_108, 0xffff]
def g_1077 : Nat := packedNum_109
def bds_1077 : List (Nat × List Nat × Nat × Nat) := [(m_1000, s_1000, 5, g_1000)]
theorem kn_1077 : KnownBin bds_1077 := by
  intro b hb; simp only [bds_1077, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1000
theorem sub_1077 : ∀ b ∈ bds_1077, m_1077 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1077, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1077 : ∀ b ∈ bds_1077, canon b.1 g_1077 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1077, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1077 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1077 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1077 : dagCheckRootsF m_1077 g_1077 bds_1077 (dagRefF 0 (dagTraceF m_1077 s_1077 5 f_1077) l_1077 0) s_1077 5 = true := by decide +kernel
theorem nc_1077 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1077 g_1077 bds_1077 0 (dagTraceF m_1077 s_1077 5 f_1077) l_1077) k = true := by omega
theorem lb_1077 : LowerBin m_1077 s_1077 g_1077 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1077 sub_1077 gl_1077 rc_1077 nc_1077
def m_970 : Nat := 0xaaaaaaaa
def s_970 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_970 : Nat := 0x22a222a
def bds_970 : List (Nat × List Nat × Nat × Nat) := [(m_724, s_724, 4, g_724)]
theorem kn_970 : KnownBin bds_970 := by
  intro b hb; simp only [bds_970, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_724
theorem sub_970 : ∀ b ∈ bds_970, m_970 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_970, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_970 : ∀ b ∈ bds_970, canon b.1 g_970 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_970, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_970 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_970 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_970 : dagCheckRootsF m_970 g_970 bds_970 (dagRefF 0 (dagTraceF m_970 s_970 4 f_970) l_970 0) s_970 4 = true := by decide +kernel
theorem nc_970 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_970 g_970 bds_970 0 (dagTraceF m_970 s_970 4 f_970) l_970) k = true := by omega
theorem lb_970 : LowerBin m_970 s_970 g_970 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_970 sub_970 gl_970 rc_970 nc_970
def m_1060 : Nat := packedNum_110
def s_1060 : List Nat := [packedNum_111, packedNum_112, packedNum_113, packedNum_114, 0xaaaaaaaa]
def g_1060 : Nat := packedNum_115
def bds_1060 : List (Nat × List Nat × Nat × Nat) := [(m_970, s_970, 5, g_970)]
theorem kn_1060 : KnownBin bds_1060 := by
  intro b hb; simp only [bds_1060, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_970
theorem sub_1060 : ∀ b ∈ bds_1060, m_1060 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1060, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1060 : ∀ b ∈ bds_1060, canon b.1 g_1060 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1060, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1060 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1060 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1060 : dagCheckRootsF m_1060 g_1060 bds_1060 (dagRefF 0 (dagTraceF m_1060 s_1060 5 f_1060) l_1060 0) s_1060 5 = true := by decide +kernel
theorem nc_1060 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1060 g_1060 bds_1060 0 (dagTraceF m_1060 s_1060 5 f_1060) l_1060) k = true := by omega
theorem lb_1060 : LowerBin m_1060 s_1060 g_1060 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1060 sub_1060 gl_1060 rc_1060 nc_1060
def m_940 : Nat := packedNum_114
def s_940 : List Nat := [packedNum_116, packedNum_117, packedNum_118, 0xaaaa]
def g_940 : Nat := packedNum_119
def bds_940 : List (Nat × List Nat × Nat × Nat) := [(m_723, s_723, 4, g_723)]
theorem kn_940 : KnownBin bds_940 := by
  intro b hb; simp only [bds_940, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_723
theorem sub_940 : ∀ b ∈ bds_940, m_940 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_940, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_940 : ∀ b ∈ bds_940, canon b.1 g_940 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_940, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_940 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_940 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_940 : dagCheckRootsF m_940 g_940 bds_940 (dagRefF 0 (dagTraceF m_940 s_940 4 f_940) l_940 0) s_940 4 = true := by decide +kernel
theorem nc_940 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_940 g_940 bds_940 0 (dagTraceF m_940 s_940 4 f_940) l_940) k = true := by omega
theorem lb_940 : LowerBin m_940 s_940 g_940 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_940 sub_940 gl_940 rc_940 nc_940
def m_1095 : Nat := packedNum_13
def s_1095 : List Nat := [packedNum_120, packedNum_121, packedNum_122, packedNum_123, packedNum_104, 0xffffffff]
def g_1095 : Nat := packedNum_124
def bds_1095 : List (Nat × List Nat × Nat × Nat) := [(m_1072, s_1072, 7, g_1072), (m_1068, s_1068, 7, g_1068), (m_1080, s_1080, 7, g_1080), (m_1076, s_1076, 7, g_1076), (m_1081, s_1081, 6, g_1081), (m_1077, s_1077, 6, g_1077), (m_1060, s_1060, 6, g_1060), (m_932, s_932, 6, g_932), (m_999, s_999, 5, g_999), (m_970, s_970, 5, g_970), (m_940, s_940, 5, g_940), (m_1000, s_1000, 5, g_1000), (m_1001, s_1001, 5, g_1001), (m_968, s_968, 4, g_968), (m_938, s_938, 4, g_938), (m_991, s_991, 4, g_991), (m_983, s_983, 4, g_983), (m_953, s_953, 4, g_953), (m_961, s_961, 4, g_961)]
theorem kn_1095 : KnownBin bds_1095 := by
  intro b hb; simp only [bds_1095, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_1072
  · exact lb_1068
  · exact lb_1080
  · exact lb_1076
  · exact lb_1081
  · exact lb_1077
  · exact lb_1060
  · exact lb_932
  · exact lb_999
  · exact lb_970
  · exact lb_940
  · exact lb_1000
  · exact lb_1001
  · exact lb_968
  · exact lb_938
  · exact lb_991
  · exact lb_983
  · exact lb_953
  · exact lb_961
theorem sub_1095 : ∀ b ∈ bds_1095, m_1095 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1095, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_1095 : ∀ b ∈ bds_1095, canon b.1 g_1095 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1095, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_1095 : Nat → Nat × Nat := unpackForestF packedNum_134 10 11
set_option maxRecDepth 10000 in
def l_1095 : Nat → Nat → Option Nat := unpackLinksF packedNum_142 packedNum_158 16 5 11 10 6
set_option maxHeartbeats 0 in
theorem rc_1095 : dagCheckRootsF m_1095 g_1095 bds_1095 (dagRefF 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095 0) s_1095 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_0 : treeBlockF 0 16 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_1 : treeBlockF 16 32 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_2 : treeBlockF 32 48 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_3 : treeBlockF 48 64 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_4 : treeBlockF 64 80 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_5 : treeBlockF 80 96 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_6 : treeBlockF 96 112 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_7 : treeBlockF 112 128 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_8 : treeBlockF 128 144 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_9 : treeBlockF 144 160 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_10 : treeBlockF 160 176 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_11 : treeBlockF 176 192 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_12 : treeBlockF 192 208 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_13 : treeBlockF 208 224 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_14 : treeBlockF 224 240 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_15 : treeBlockF 240 256 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_16 : treeBlockF 256 272 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_17 : treeBlockF 272 288 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_18 : treeBlockF 288 304 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_19 : treeBlockF 304 320 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_20 : treeBlockF 320 336 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_21 : treeBlockF 336 352 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_22 : treeBlockF 352 368 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_23 : treeBlockF 368 384 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_24 : treeBlockF 384 400 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_25 : treeBlockF 400 416 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_26 : treeBlockF 416 432 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_27 : treeBlockF 432 448 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_28 : treeBlockF 448 464 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_29 : treeBlockF 464 480 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_30 : treeBlockF 480 496 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_31 : treeBlockF 496 512 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_32 : treeBlockF 512 528 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_33 : treeBlockF 528 544 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_34 : treeBlockF 544 560 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_35 : treeBlockF 560 576 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_36 : treeBlockF 576 592 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_37 : treeBlockF 592 608 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_38 : treeBlockF 608 624 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_39 : treeBlockF 624 640 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_40 : treeBlockF 640 656 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_41 : treeBlockF 656 672 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_42 : treeBlockF 672 688 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_43 : treeBlockF 688 704 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_44 : treeBlockF 704 720 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_45 : treeBlockF 720 736 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_46 : treeBlockF 736 752 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_47 : treeBlockF 752 768 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_48 : treeBlockF 768 784 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1095_49 : treeBlockF 784 794 (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) = true := by decide +kernel
theorem nj_1095_1 : ∀ k, 0 ≤ k → k < 32 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_1095_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_1095_1 h1 h2)
theorem nj_1095_2 : ∀ k, 0 ≤ k → k < 48 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_1 (fun _ h1 h2 => treeBlockF_at nb_1095_2 h1 h2)
theorem nj_1095_3 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_2 (fun _ h1 h2 => treeBlockF_at nb_1095_3 h1 h2)
theorem nj_1095_4 : ∀ k, 0 ≤ k → k < 80 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_3 (fun _ h1 h2 => treeBlockF_at nb_1095_4 h1 h2)
theorem nj_1095_5 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_4 (fun _ h1 h2 => treeBlockF_at nb_1095_5 h1 h2)
theorem nj_1095_6 : ∀ k, 0 ≤ k → k < 112 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_5 (fun _ h1 h2 => treeBlockF_at nb_1095_6 h1 h2)
theorem nj_1095_7 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_6 (fun _ h1 h2 => treeBlockF_at nb_1095_7 h1 h2)
theorem nj_1095_8 : ∀ k, 0 ≤ k → k < 144 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_7 (fun _ h1 h2 => treeBlockF_at nb_1095_8 h1 h2)
theorem nj_1095_9 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_8 (fun _ h1 h2 => treeBlockF_at nb_1095_9 h1 h2)
theorem nj_1095_10 : ∀ k, 0 ≤ k → k < 176 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_9 (fun _ h1 h2 => treeBlockF_at nb_1095_10 h1 h2)
theorem nj_1095_11 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_10 (fun _ h1 h2 => treeBlockF_at nb_1095_11 h1 h2)
theorem nj_1095_12 : ∀ k, 0 ≤ k → k < 208 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_11 (fun _ h1 h2 => treeBlockF_at nb_1095_12 h1 h2)
theorem nj_1095_13 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_12 (fun _ h1 h2 => treeBlockF_at nb_1095_13 h1 h2)
theorem nj_1095_14 : ∀ k, 0 ≤ k → k < 240 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_13 (fun _ h1 h2 => treeBlockF_at nb_1095_14 h1 h2)
theorem nj_1095_15 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_14 (fun _ h1 h2 => treeBlockF_at nb_1095_15 h1 h2)
theorem nj_1095_16 : ∀ k, 0 ≤ k → k < 272 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_15 (fun _ h1 h2 => treeBlockF_at nb_1095_16 h1 h2)
theorem nj_1095_17 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_16 (fun _ h1 h2 => treeBlockF_at nb_1095_17 h1 h2)
theorem nj_1095_18 : ∀ k, 0 ≤ k → k < 304 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_17 (fun _ h1 h2 => treeBlockF_at nb_1095_18 h1 h2)
theorem nj_1095_19 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_18 (fun _ h1 h2 => treeBlockF_at nb_1095_19 h1 h2)
theorem nj_1095_20 : ∀ k, 0 ≤ k → k < 336 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_19 (fun _ h1 h2 => treeBlockF_at nb_1095_20 h1 h2)
theorem nj_1095_21 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_20 (fun _ h1 h2 => treeBlockF_at nb_1095_21 h1 h2)
theorem nj_1095_22 : ∀ k, 0 ≤ k → k < 368 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_21 (fun _ h1 h2 => treeBlockF_at nb_1095_22 h1 h2)
theorem nj_1095_23 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_22 (fun _ h1 h2 => treeBlockF_at nb_1095_23 h1 h2)
theorem nj_1095_24 : ∀ k, 0 ≤ k → k < 400 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_23 (fun _ h1 h2 => treeBlockF_at nb_1095_24 h1 h2)
theorem nj_1095_25 : ∀ k, 0 ≤ k → k < 416 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_24 (fun _ h1 h2 => treeBlockF_at nb_1095_25 h1 h2)
theorem nj_1095_26 : ∀ k, 0 ≤ k → k < 432 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_25 (fun _ h1 h2 => treeBlockF_at nb_1095_26 h1 h2)
theorem nj_1095_27 : ∀ k, 0 ≤ k → k < 448 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_26 (fun _ h1 h2 => treeBlockF_at nb_1095_27 h1 h2)
theorem nj_1095_28 : ∀ k, 0 ≤ k → k < 464 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_27 (fun _ h1 h2 => treeBlockF_at nb_1095_28 h1 h2)
theorem nj_1095_29 : ∀ k, 0 ≤ k → k < 480 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_28 (fun _ h1 h2 => treeBlockF_at nb_1095_29 h1 h2)
theorem nj_1095_30 : ∀ k, 0 ≤ k → k < 496 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_29 (fun _ h1 h2 => treeBlockF_at nb_1095_30 h1 h2)
theorem nj_1095_31 : ∀ k, 0 ≤ k → k < 512 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_30 (fun _ h1 h2 => treeBlockF_at nb_1095_31 h1 h2)
theorem nj_1095_32 : ∀ k, 0 ≤ k → k < 528 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_31 (fun _ h1 h2 => treeBlockF_at nb_1095_32 h1 h2)
theorem nj_1095_33 : ∀ k, 0 ≤ k → k < 544 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_32 (fun _ h1 h2 => treeBlockF_at nb_1095_33 h1 h2)
theorem nj_1095_34 : ∀ k, 0 ≤ k → k < 560 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_33 (fun _ h1 h2 => treeBlockF_at nb_1095_34 h1 h2)
theorem nj_1095_35 : ∀ k, 0 ≤ k → k < 576 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_34 (fun _ h1 h2 => treeBlockF_at nb_1095_35 h1 h2)
theorem nj_1095_36 : ∀ k, 0 ≤ k → k < 592 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_35 (fun _ h1 h2 => treeBlockF_at nb_1095_36 h1 h2)
theorem nj_1095_37 : ∀ k, 0 ≤ k → k < 608 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_36 (fun _ h1 h2 => treeBlockF_at nb_1095_37 h1 h2)
theorem nj_1095_38 : ∀ k, 0 ≤ k → k < 624 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_37 (fun _ h1 h2 => treeBlockF_at nb_1095_38 h1 h2)
theorem nj_1095_39 : ∀ k, 0 ≤ k → k < 640 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_38 (fun _ h1 h2 => treeBlockF_at nb_1095_39 h1 h2)
theorem nj_1095_40 : ∀ k, 0 ≤ k → k < 656 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_39 (fun _ h1 h2 => treeBlockF_at nb_1095_40 h1 h2)
theorem nj_1095_41 : ∀ k, 0 ≤ k → k < 672 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_40 (fun _ h1 h2 => treeBlockF_at nb_1095_41 h1 h2)
theorem nj_1095_42 : ∀ k, 0 ≤ k → k < 688 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_41 (fun _ h1 h2 => treeBlockF_at nb_1095_42 h1 h2)
theorem nj_1095_43 : ∀ k, 0 ≤ k → k < 704 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_42 (fun _ h1 h2 => treeBlockF_at nb_1095_43 h1 h2)
theorem nj_1095_44 : ∀ k, 0 ≤ k → k < 720 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_43 (fun _ h1 h2 => treeBlockF_at nb_1095_44 h1 h2)
theorem nj_1095_45 : ∀ k, 0 ≤ k → k < 736 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_44 (fun _ h1 h2 => treeBlockF_at nb_1095_45 h1 h2)
theorem nj_1095_46 : ∀ k, 0 ≤ k → k < 752 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_45 (fun _ h1 h2 => treeBlockF_at nb_1095_46 h1 h2)
theorem nj_1095_47 : ∀ k, 0 ≤ k → k < 768 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_46 (fun _ h1 h2 => treeBlockF_at nb_1095_47 h1 h2)
theorem nj_1095_48 : ∀ k, 0 ≤ k → k < 784 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_47 (fun _ h1 h2 => treeBlockF_at nb_1095_48 h1 h2)
theorem nj_1095_49 : ∀ k, 0 ≤ k → k < 794 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := block_join nj_1095_48 (fun _ h1 h2 => treeBlockF_at nb_1095_49 h1 h2)
theorem nc_1095 : ∀ k, 0 ≤ k → k < 794 → (dagCheckNodeF m_1095 g_1095 bds_1095 794 (dagTraceF m_1095 s_1095 9 f_1095) l_1095) k = true := nj_1095_49
theorem lb_1095 : LowerBin m_1095 s_1095 g_1095 10 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1095 sub_1095 gl_1095 rc_1095 nc_1095
def m_1096 : Nat := packedNum_159
def s_1096 : List Nat := [packedNum_7, packedNum_8, packedNum_9, packedNum_10, packedNum_11, packedNum_12, packedNum_13]
def g_1096 : Nat := packedNum_14
def bds_1096 : List (Nat × List Nat × Nat × Nat) := [(m_1095, s_1095, 10, g_1095)]
theorem kn_1096 : KnownBin bds_1096 := by
  intro b hb; simp only [bds_1096, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1095
theorem sub_1096 : ∀ b ∈ bds_1096, m_1096 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_1096, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_1096 : ∀ b ∈ bds_1096, canon b.1 g_1096 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_1096, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_1096 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_1096 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_1096 : dagCheckRootsF m_1096 g_1096 bds_1096 (dagRefF 0 (dagTraceF m_1096 s_1096 10 f_1096) l_1096 0) s_1096 10 = true := by decide +kernel
theorem nc_1096 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_1096 g_1096 bds_1096 0 (dagTraceF m_1096 s_1096 10 f_1096) l_1096) k = true := by omega
theorem lb_1096 : LowerBin m_1096 s_1096 g_1096 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_1096 sub_1096 gl_1096 rc_1096 nc_1096

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_1096

def wg : List Gate := [⟨.or, [4, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [0, 15]⟩, ⟨.and, [14, 16]⟩, ⟨.not, [17]⟩]
def witness : Circuit := ⟨wg, 18⟩
theorem witness_fan : FanInTwo witness := by simp [FanInTwo, witness, wg]
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = targetTable.testBit (tableIndex x) := by decide +kernel
end PEqualNP.Outside.V_meta_97230__k12

theorem PEqualNP.Outside.V_meta_97230__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25418065245879545905151027343309895551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25418065245879545905151027343309895551 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) := by
  constructor
  · exact ⟨PEqualNP.Outside.V_meta_97230__k12.witness, PEqualNP.Outside.V_meta_97230__k12.witness_fan, by decide +kernel, PEqualNP.Outside.V_meta_97230__k12.witness_eval⟩
  · exact PEqualNP.Outside.V_meta_97230__k12.size_from_lowerBin_not PEqualNP.Outside.V_meta_97230__k12.targetTable 11 PEqualNP.Outside.V_meta_97230__k12.root_lb (by decide +kernel) (by decide +kernel)
