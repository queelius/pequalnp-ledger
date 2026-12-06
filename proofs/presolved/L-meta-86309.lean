import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86309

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
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xeac8c880, 0xeeeaeaa0])
set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050000, 0x5050000])
set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030000, 0x3030000])
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0000, 0xf0000])
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5070000, 0x1050000])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc209800f, 0xf0836105, 0x9c211841, 0x2f085610, 0xdc21984, 0x43f08761, 0x149c2918, 0x852f0a56, 0x614dc299, 0x9853f0a7, 0x7618dc31, 0x92063f0c, 0x7840d04, 0xa9e15342, 0x404864d0, 0x1292202c, 0xc504894a, 0xf141a282, 0x4c5a80a0, 0x9317202d, 0x147468b, 0x109200c4, 0x48148851, 0x924d240c, 0x64c40927, 0x99390262, 0x1458249c, 0x2516492c, 0xe265c40b, 0xba997502])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21038001, 0x23623413, 0x4013e13a, 0xa4462422, 0x5a05244, 0x5c15a15a, 0x646225e2, 0x7606e46, 0x7e476476, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x860])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0xc1b0817, 0x1423101f, 0x1c2b1827, 0x2433202f, 0x2c3b2837, 0x3523303f, 0x3d2b3927, 0x4533412f, 0x4d3b4937, 0x5633513f, 0x5e3b5a37, 0x6524623f, 0x68346410, 0x71346c3c, 0x7934753c, 0x7c247820, 0x8524802c, 0x8c248928, 0x9434902c, 0x9d40983c, 0xa640a14c, 0xae34aa4c, 0xb014ad20, 0xb824b418, 0xc014bc28, 0xc934c418, 0xd040cd3c, 0xda40d44c, 0xe024de4c, 0xe924e428, 0xf040ed28, 0xf940f44c, 0xfd4c])
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000500, 0x5000500])
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000300, 0x3000300])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000700, 0x1000500])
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
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x105050f])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020202, 0x2020202])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20002, 0x20002])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x202, 0x202])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20202, 0x2])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1010101, 0x1010101])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30003, 0x30003])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x303, 0x303])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1030303, 0x1010103])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040404, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c, 0xc000c])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c, 0xc0c])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x404040c, 0x4040c])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020a, 0xa])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x507070f, 0x105050f])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8170001f, 0x70081b00, 0x82b0082, 0x37008330, 0x83b008, 0x8430083f, 0xb0084700, 0x84f0084, 0x37009270, 0x93f009, 0x94f00947, 0xf00a3700, 0xa4700a3, 0x4300a4f0, 0xb4700b, 0xb4f00b4b, 0x20103a00, 0x123a0104, 0x36013470, 0x1856018, 0x95601936, 0x201b5701, 0x213d0204, 0x26021470, 0x2856028, 0xa5702956, 0x60302602, 0x30560303, 0x37031440, 0x3245032, 0x34503257, 0x70335703, 0x40260392, 0x37040360, 0x4927042, 0xa3504935, 0x60502404, 0x50340502, 0x44050360, 0x504c050, 0x92705237, 0xd0595d05, 0x5b5005a5, 0x3705b5c0, 0x6927062, 0xa4506945, 0x70703306, 0x703b0703, 0x560703f0, 0x7256071, 0x34707343, 0xf0734b07, 0x73530734, 0x57073560, 0x735a073, 0x35f0735b, 0x70745307, 0x745b0745, 0x3d0745f0, 0x7a4d07a, 0x24508235, 0x60825708, 0x84560835, 0x5b088530])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8a3f088, 0xa4708a45, 0x708a4d08, 0x8a5d08a5, 0x5308a5f0, 0x8b5b08b, 0x25509245, 0x50994d09, 0xa3560a13, 0x530a4560, 0xa85b0a8, 0x95d0a957, 0x30a95f0a, 0xab5b0ab5, 0x340b1450, 0xb8380b8, 0x9350b934, 0x50ba340b, 0xc0500ba3, 0x5d0c05c0, 0xc25d0c1, 0x2450d145, 0xa0e0360d, 0xe3450e23, 0x5c0eb460, 0xf2500f1, 0xa560f856, 0xa0fb560f, 0x25d0fb5, 0x6c1125d1, 0x11a6c118, 0x13d12016, 0x61214512, 0x325c1294, 0x56133501, 0x13956138, 0xa5a13a56, 0xd1415d13, 0x506c1495, 0x361536c1, 0x15956159, 0xa3a15a36, 0xa15a5615, 0x5b4515a5, 0x3d161251, 0x16145161, 0x35616256, 0x51635a16, 0x695d1694, 0x5d16a451, 0x1712716a, 0x34d1784c, 0xd1886c18, 0x986c1924, 0x3a1aa361, 0x1b13d1aa, 0x3441b84c, 0xd1c3481c, 0xd14d1ca4, 0x2b1d9271, 0x1e1361d9, 0x23a1e236, 0xf1e9271e, 0xf1251e92])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x271f13d1, 0x201271f9, 0x3602084c, 0x2136c21, 0x146c2146, 0x4521a452, 0x24154221, 0x35424254, 0xd2435824, 0x515d24a5, 0x4c259442, 0x2624c261, 0x83426824, 0xc2685426, 0x694c2685, 0x5c273542, 0x27944273, 0x95e27946, 0x927a4127, 0x815e27a4, 0x49282412, 0x28c54282, 0x25c2915c, 0x82982429, 0x9c5c2982, 0x482a0442, 0x2a1442a0, 0x8242a244, 0xc2a8282a, 0xaa542aa4, 0x642aa5c2, 0x2b0522ac, 0x15e2b05e, 0x22b25e2b, 0xb35e2b35, 0x602b45e2, 0x2b86c2b8, 0xa6c2b96c, 0xc2bc602b, 0xc2562bc6, 0x542cc6c2, 0x2d2542d1, 0x8482d844, 0x42d9442d, 0xdb442da4, 0x602db482, 0x2e06c2e0, 0x36c2e360, 0x42f1542e, 0xf3542f25, 0x562f3582, 0x30b5630a, 0xc5a30c56, 0xc3196c30, 0x225d31b6, 0x5432a5d3, 0x34134338, 0x3643426c, 0xe3436c34, 0x4a4e3495, 0x5c3516c3, 0x35c5e352, 0x36036060, 0x43646c36])
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x945e3835, 0x563a35a3, 0x3a95d3a4, 0x543b15d, 0x3c8603c, 0xcc6c3cb6, 0x273eb543, 0x4092f409, 0x9274123d, 0xd4192f41, 0x3a554213, 0x4d441554, 0x4514d44a, 0x94c46344, 0xc4d14446, 0x5a5c4da4, 0x3c5915c5, 0x6f03c5c0, 0x24c7183c, 0xc7a84478, 0x15c7fa5, 0x5c8025c8, 0x80a50803, 0x25080a5c, 0x81a5081])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_58, packedNum_59, packedNum_60, packedNum_61])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1c8001, 0x4078a0d1, 0x2c272846, 0x230dc416, 0xf9c3c187, 0x9a1118e1, 0x28f04e18, 0x8e251b48, 0x84288767, 0x7916521c, 0x4e4f8890, 0xf0950728, 0xcc0580ca, 0xb6116632, 0x2f085c10, 0x8c201802, 0x33108610, 0x90cb1190, 0xa2344866, 0xc90d711a, 0xca837506, 0x7984ed31, 0x1f233d0a, 0x8800cfc2, 0x120e140c, 0x4850908, 0x121c243, 0x50489091, 0x19122c34, 0x47828d8d, 0x120323e1, 0x34a86931, 0x85300a5a, 0x444c8098, 0xc8d361a6, 0x7a34f029, 0xa28d402a, 0xa9a5520a, 0x6a98d520, 0x42b25558, 0x90b3215e, 0x822ec25b, 0xcbe117, 0x8a030c46, 0x6380c511, 0x190231c2, 0x26508ca0, 0x19a1330, 0xa46702ce, 0x20da11b3, 0x50569c2d, 0xd88dad23, 0x36816d00, 0x4da85b50, 0x137046d8, 0xdf09bc, 0x12b80170, 0x286e311c, 0xcd0b9a07, 0x7382e701, 0xdd0139e1, 0x37544e90, 0x85da0bae, 0xe37706ed])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x28de21bb, 0xd017a00f, 0xf585e913, 0x3da07b02, 0xf681ed0, 0x3da07b4, 0x40f681ed, 0xd03da07b, 0xb84f685e, 0xf10be017, 0x7c80f901, 0x1f203e40, 0x7c80f90, 0x1f203e4, 0x407c80f9, 0x901f203e, 0xe607c82f, 0xf981f303, 0x3e607cc0, 0xf985f30, 0x3e807d0, 0xfa01f4, 0x50be817d, 0xdc0fb05f, 0xf803ee17, 0x7e00fc01, 0x1f803f00, 0x7e00fc0, 0x1f803f0, 0x7e00fc, 0xc01f803f, 0xf007e00f, 0xfc01f803, 0x3f007e00, 0xfc01f80, 0x3f007e0, 0xfc01f8, 0x803f007e, 0xe00fc01f, 0xf803f007, 0x7e40fc05, 0x1f903f20, 0x7e42fc8, 0x1fa13f4, 0x807f00fe, 0xe01fc03f, 0xf807f00f, 0xfe01fc03, 0x3f817f00, 0xfe81fd0, 0x13fa07f4, 0xff85fd, 0x400080, 0x100020, 0x40008, 0x80030002, 0xa0414023, 0x38205030, 0x820d1414, 0xe083c107, 0x7820f041, 0x1e083c10, 0x7860f04, 0x42008401])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10802100, 0x4200840, 0x1080210, 0x420084, 0x40108021, 0x10042008, 0x84010802, 0x21004200, 0x8401080, 0x2100420, 0x840108, 0x80210042, 0x20084010, 0x8021004, 0xc2008401, 0x10886100, 0x4240848, 0x81090212, 0x20424084, 0x48309021, 0x14042618, 0x85010a02, 0x21404280, 0x85010a0, 0x2140428, 0x8085010a, 0xa0214042, 0x28085010, 0xa021404, 0x42808501, 0x10a02140, 0x4280850, 0x10a0214, 0x40428085, 0x5010a021, 0x8])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_63, packedNum_64, packedNum_65])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8170001f, 0x70101b00, 0x202b0182, 0x37028330, 0x383b030, 0x8430403f, 0xb0504704, 0x604f0584, 0x37069270, 0x793f071, 0x94f08147, 0xf0923708, 0xa24709a3, 0x430aa4f0, 0xbb470b3, 0xb4f0c34b, 0x20d03a0c, 0xe23a0d84, 0x360eb470, 0xf8560f0, 0x95610136, 0xa1135710, 0x18421001, 0x471213d1, 0x13026129, 0x12613856, 0x7141560d, 0x502614a5, 0x56158361, 0xd926160, 0x94411936, 0x51723716, 0x825717a4, 0x5718b451, 0x16830193, 0x2619927, 0x71a8361a, 0xb9271b23, 0x351c1351, 0x1d0241ca, 0x341d826, 0x41e8361e, 0xf84c1f04, 0x1a202371, 0x1402a108, 0x15d20927, 0x21a5d21, 0x2b5c2235, 0x27232372, 0x24145239, 0x3324a45, 0xb2583725, 0x683f2603, 0x47170432, 0x1b04b198, 0x531b84f, 0xb2085720, 0x385f2305, 0x56271562, 0x2834327a, 0x34b28b47, 0x329b4f29, 0xab562a35, 0x5a2b3572])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2c35b2bb, 0x4532cb5f, 0xb2dc572d, 0xec5f2e45, 0x31128272, 0x2f23d178, 0x2352fa4d, 0x730a4530, 0x1b563125, 0x2b324563, 0x18033148, 0x5b32853, 0xf2712633, 0x424533a3, 0x4d34a473, 0x2aa55352, 0x25d35a57, 0x336a5f36, 0x7b5b3735, 0x55382453, 0xe81738a, 0x93d18831, 0x53914d30, 0xf1453993, 0x56339572, 0x3ac563a3, 0x331101b, 0xb3b05319, 0x79253b85, 0x453113f2, 0x34947341, 0x9553894d, 0xd3c1572a, 0xd15f3c95, 0x5b3db533, 0x3e9453e3, 0x3435155, 0x73f8383f, 0x1342d12, 0x34409354, 0x41a35412, 0x85c42050, 0xd2d92742, 0x315d3213, 0x5d3aa3d4, 0x2e12743a, 0x1452e927, 0x644a4544, 0x5a3a4503, 0x42463454, 0x46b46458, 0x15c46040, 0x46a3847, 0x805647a5, 0x5648a564, 0x49b5a493, 0x25d49255, 0xd480264a, 0x88344aa5, 0x6c490644, 0x4ba6c4b0, 0x93d4c016, 0x24d1454c, 0xd9464c84])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3c4d0404, 0x4e25c4d9, 0x564eb50, 0x64f9564f, 0xa5a5025, 0x5d501555, 0x4f016511, 0x8245195d, 0xc500644f, 0x2b6c5206, 0x364c0365, 0x53956531, 0xa3a54236, 0xa5525654, 0x634555a5, 0x25450165, 0x54135569, 0x9455713d, 0x65825657, 0x935a58b5, 0x55599455, 0x5a15d551, 0xa555aa45, 0x75b25d58, 0x30245b92, 0x44568345, 0x5c04c540, 0x8365b954, 0xd4d13657, 0x38245cb4, 0x64598545, 0x5d06c550, 0x12656026, 0x45da4d46, 0xa8545803, 0x6c588645, 0x5b8405e0, 0x23a5ea36, 0xd5e9355f, 0xe8445f93, 0x446004c5, 0x6134860b, 0xa4d60a45, 0xd6094561, 0x29276214, 0x366312b6, 0x64236639, 0x12764a3a, 0x56592f65, 0x41356612, 0x276693d6, 0x67927671, 0x3463824, 0xc6404466, 0x70546804, 0x606785c6, 0x6936c68b, 0x46c69c60, 0x55182a6a, 0x924d6aa4, 0x454a81a6, 0x6914d6b1, 0x12769927, 0x46b9546a])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcb546c25, 0x266d3586, 0x6ca556b9, 0x1256da5d, 0xd6c9556c, 0xe9446e15, 0x4c6e8306, 0x6fa4c6f1, 0x83470024, 0xc7105470, 0x214c7185, 0x54720487, 0x7335c72b, 0x14673944, 0x17495e74, 0x5a497524, 0x46739447, 0x7615e741, 0x24976a41, 0xc77c5477, 0x8a5c7815, 0x2477b407, 0x79828790, 0x8447a45c, 0x47b0487a, 0xc2447b94, 0x247a3587, 0x7d0287c8, 0xa4c75164, 0xc7e2547d, 0x6b647ea5, 0x527f4647, 0x8005e7f8, 0x25e8095e, 0xe81b5281, 0xdc5d8235, 0x6082c5e7, 0x8386c830, 0xa6c8416c, 0x87f35084, 0x546082b5, 0x5585c6c8, 0x8625682a, 0x36475964, 0xc82c6477, 0x715486c6, 0x5487a548, 0x86b68863, 0x84888044, 0x48914488, 0xa34489a4, 0x608ab488, 0x8b86c8b0, 0xb6c8c360, 0x48d1548c, 0xe3548da5, 0x258eb588, 0x5c8414e0, 0xb568f256, 0xa904568f, 0x116c90c5, 0x648f2349, 0x91b6c903, 0x25d90255])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xd8fa3592, 0x305492a5, 0x6c939349, 0x94b64942, 0x9249536c, 0xe9595e73, 0x41249624, 0x5c9696c7, 0x97c5e972, 0x96c98060, 0x8125c96, 0x946c98b6, 0x3e528299, 0x81246942, 0x92497256, 0x49625474, 0x9b548126, 0x159a45e9, 0x5d831470, 0xb5693956, 0x69ab5a94, 0x49559b45, 0x359b95d9, 0x9c15d9b1, 0x609c854, 0xc8095c9d, 0xdb609726, 0x199e46c9, 0x9113e4b8, 0x95696946, 0x47612480, 0x9649594, 0x179eb548, 0x88927880, 0x92f9f127, 0x5891269f, 0x23d8a23, 0x2fa0927a, 0x89925a11, 0x93d8a135, 0x78b127a1, 0xc23d8b81, 0x5da22559, 0x9293d8ca, 0x95da2955, 0x58d1268c, 0x324d8e24, 0x458d925a, 0xa394d8e1, 0x94ca4344, 0xa4238a4, 0x4830a403, 0x3ca5144a, 0xa5a4ca51, 0x840a5030, 0xca625ca5, 0x703ca695, 0x34a7044a, 0xa4924a59, 0x3ca783c, 0x4a7834a8, 0x8a4ca804, 0x44a9044a, 0xa9248a8a])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15ca9a5c, 0xcaaa5caa, 0xba50ab35, 0x50ac25ca, 0xaca50aa0, 0x250aa850, 0xcab85cad, 0xd25cac95, 0x5cab050a, 0xa9a54ac0, 0x25caaa5c, 0xcaa15cad, 0xac95])
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_67, packedNum_68, packedNum_69, packedNum_70, packedNum_71, packedNum_72])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc209800f, 0xf0836105, 0x9c211841, 0x2f085610, 0xdc21984, 0x43f08761, 0x149c2918, 0x852f0a56, 0x614dc299, 0x9853f0a7, 0x7618dc31, 0x92063f0c, 0x9841104, 0xaa615442, 0x30586090, 0xc261844, 0x3a7874c, 0x10fa41f4, 0x2c6048a5, 0x4e1a9a30, 0x8187028d, 0xe531ca23, 0x3c3c7860, 0x8fd21fa0, 0xc5014948, 0x7150d280, 0x145824a8, 0x2516492c, 0xe265c40b, 0xba997502])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x21038001, 0x23623413, 0x4643e43a, 0xe14e04e0, 0x25225014, 0x6245a456, 0xa16a06a0, 0x26e26c16, 0x7e476472, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x60860860, 0x8608608, 0x86086086, 0x860])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0xc1b0817, 0x1423101f, 0x1c2b1827, 0x2433202f, 0x2c3b2837, 0x3523303f, 0x3d2b3927, 0x4533412f, 0x4d3b4937, 0x5633513f, 0x5e3b5a37, 0x6524623f, 0x68446410, 0x71446c4c, 0x7824754c, 0x80447c2c, 0x8930844c, 0x93408d3c, 0x99449748, 0x9c249830, 0xa534a02c, 0xac14a938, 0xb544b018, 0xbc30b94c, 0xc740c03c, 0xce44cb48, 0xd014cd30, 0xd834d418, 0xe024dc38, 0xe924e428, 0xf040ed28, 0xf940f44c, 0xfd4c])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8130001f, 0xb0081700, 0x81f0081, 0x2b008270, 0x833008, 0x83b00837, 0x30083f00, 0x8470084, 0x4f0084b0, 0x927008, 0x9330092b, 0xb0093700, 0x93f0093, 0x47009430, 0x94b009, 0xa360094f, 0xa00a3700, 0xa3f00a3, 0x4f00a470, 0xb4300a, 0xb4b00b47, 0x700b4f00, 0x10460103, 0x4a010470, 0x1056010, 0x5a01057, 0x40105f01, 0x11560112, 0x560115a0, 0x125a012, 0x34701346, 0x70134a01, 0x135f0135, 0x5f014570, 0x1a5a014, 0xb5f01b57, 0x60201e01, 0x225a0205, 0x5f023570, 0x285a023, 0xb5702956, 0x102b5f02, 0x382e0313, 0x47038460, 0x3a4b03a, 0x2c04024, 0x40403404, 0x40560405, 0x570405c0, 0x435f043, 0x92b0485a, 0x10494004, 0x494c0494, 0x5b049530, 0x4a57049, 0xc5a04a5f, 0xa0505a04, 0x523b0515, 0x5b052530, 0x5357052, 0xa340535f, 0xf05a5705, 0x5b5605a5, 0x2e0601e0])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x6046060, 0x24b06247, 0x70634a06, 0x694b0694, 0x5c069510, 0x702706a, 0x2f0702e, 0x70704607, 0x72470704, 0x570724b0, 0x725b072, 0x34a07346, 0x40745707, 0x79480794, 0x31079490, 0x8819080, 0x1408946, 0x40901809, 0x91540913, 0x5c091560, 0x9357091, 0x8400935f, 0xc0984109, 0x995a0984, 0x5f09a570, 0x9c5a09a, 0x25a0a15a, 0xf0a3570a, 0xaa340a35, 0x5f0aa570, 0xab560aa, 0x12e0b019, 0xa0b1460b, 0xb8510b34, 0x170ba5c0, 0xc0190c0, 0x1460c01b, 0x60c1470c, 0xc34a0c34, 0x440c4570, 0xc8480c8, 0x330c849, 0x60d1330d, 0xd2470d24, 0x410d24a0, 0xd9410d8, 0x3470e236, 0x10e34f0e, 0xf1510f05, 0x490f35d0, 0xf9490f8, 0x340fb45, 0x41003810, 0x1381013, 0x51102341, 0x10853108, 0x9511085b, 0xb1095310, 0x12341095, 0x49113561, 0x11949118, 0x85a12124, 0x41295a12, 0x2a3512a3])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5612b561, 0x12c5a12c, 0x85613344, 0xa1423613, 0x42451423, 0x521424d1, 0x1425e142, 0x34d14345, 0x41435d14, 0x4b6c1492, 0x56150461, 0x15346150, 0x9241534a, 0xa1601d15, 0x62471614, 0x5d1624f1, 0x16946168, 0x2561694a, 0x61725a17, 0x734a1734, 0x461785d1, 0x1834a183, 0x84e18842, 0x21894218, 0x8b5618a4, 0x6c1905c1, 0x1a8541a0, 0x8541b06c, 0x1c8601b, 0xca601c96, 0x261d2581, 0x1f06c1e8, 0xa581f854, 0xc200151f, 0x18582116, 0x46219542, 0x22a46229, 0xa472385c, 0x724a4f24, 0x524f2524, 0x4f262472, 0x26a45262, 0x86c26a4d, 0xd2805427, 0x89402884, 0x18289412, 0x2915c290, 0x94729927, 0x72994f29, 0x9a4f29a4, 0x472a1562, 0x2a94f2a9, 0x1442b018, 0x82b15c2b, 0xb95c2b81, 0x582c4602, 0x2cc582c8, 0xb6c31860, 0x63235431, 0x3a463394, 0x3533b4a3, 0x3485c341, 0x15036060, 0x63681836])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8a463894, 0x4638a563, 0x38b4a38b, 0x85c39b56, 0x7400463a, 0x124f4124, 0x4f41a474, 0x42a4741a, 0x24542a4f, 0xc4324d43, 0x49544416, 0x47450274, 0x4504f450, 0x2474514a, 0x64524f45, 0x5a5a4585, 0x4f461474, 0x4694d461, 0x95847460, 0x47c5847, 0xb36c4b16, 0x464bb544, 0x4cb4a4c8, 0x34650046, 0x65034a50, 0x502e5135, 0x43558195, 0x5604b560, 0x14b56143, 0x65a04656, 0xb8465a94, 0x345c1465, 0x65a34652, 0x13266032, 0xa6624666, 0x9a446624, 0x5c69b506, 0x6ba346a2, 0x1586e148, 0x46e25c6e, 0x11486f23, 0x46711587, 0x7285c719, 0x85473148, 0x57a85c78, 0xa94d8a94, 0x488d25c8, 0xa39488e8, 0x158a3a5c, 0xa5948a4])
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_77, packedNum_78, packedNum_79, packedNum_80])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x620001, 0xdc408d4, 0x10050ec5, 0x11841141, 0x148a1288, 0x19041708, 0x1b861a06, 0x21831d12, 0x22842241, 0x258a2388, 0x2a042808, 0x2c862b06, 0x32832e12, 0x35433348, 0x38013608, 0x3c0f384f, 0x410e3fc5, 0x45454483, 0x46c74681, 0x48c14881, 0x4b82490a, 0x4d024c04, 0x4f434d87, 0x51435005, 0x534b5205, 0x56845602, 0x58435783, 0x5a425905, 0x5b045ac1, 0x5c815c02, 0x5cc15cc0, 0x5d425d01, 0x5e005dc1, 0x5e425e01, 0x5ec25ec0, 0x5f425f40, 0x5fc25fc0, 0x60c06042, 0x614260c2, 0x61c461c0, 0x63c362c4, 0x65066482, 0x67026682, 0x68426783, 0x698468c3, 0x6a806a80, 0x6a806a80, 0x6a806a80, 0x6a806a80, 0x6a826a80, 0x6b406b01, 0x6b436b40, 0x6c436c01, 0x6d016d00, 0x6e426d44, 0x6f406ec2, 0x6f456f40, 0x70817080, 0x70c270c0, 0x71427140, 0x720371c1, 0x738172c3, 0x73c073c0, 0x73c073c0])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x744073c2, 0x74c27442, 0x75427540, 0x764075c2, 0x77447644, 0x79c27846, 0x7ac37a42, 0x7c447b83, 0x7d407d40, 0x7d407d40, 0x7d407d40, 0x7dc17d42, 0x7e037e00, 0x7ec17ec0, 0x7f427f01, 0x7fc07fc0, 0x81007fc5, 0x81408101, 0x82038143, 0x830082c1, 0x83008300, 0x83c38303, 0x85c08485, 0x85c085c0, 0x85c085c0, 0x85c085c0, 0x868385c3, 0x87438740, 0x88c08803, 0x88c088c0, 0x88c088c0, 0x88c088c0, 0x890288c1, 0x89818980, 0x8a4089c2, 0x8a408a40, 0x8a408a40, 0x8a818a41, 0x8c408ac6, 0x8c418c40, 0x8cc08c81, 0x8cc38cc0, 0x8dc08d81, 0x8dc18dc0, 0x8e018e00, 0x8e408e40, 0x8f018e43, 0x8f808f41, 0x8fc08f81, 0x90428fc2, 0x91c190c4, 0x92409201, 0x92409240, 0x92409240, 0x92809241, 0x92819280, 0x92c192c0, 0x93019300, 0x93839341, 0x94419440, 0x94819480, 0x94c094c0, 0x94c094c0, 0x950094c1])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x95009500, 0x95009500, 0x95009500, 0x95009500, 0x95009500, 0x95009500, 0x95009500, 0x95009500, 0x95009500, 0x95009500, 0x95029500, 0x95809580, 0x95809580, 0x96019582, 0x96419640, 0x96809680, 0x96809680, 0x96809680, 0x96809680, 0x96819680, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c096c0, 0x96c296c0, 0x97829741, 0x98019800, 0x98409840, 0x98409840, 0x98409840, 0x98809841, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880, 0x98809880])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x98809880, 0x98809880])
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_82, packedNum_83, packedNum_84, packedNum_85])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8130001f, 0xb0101700, 0x201f0181, 0x2b028270, 0x3833030, 0x83b04037, 0x30503f04, 0x60470584, 0x4f0684b0, 0x7927070, 0x9330812b, 0xb0913708, 0xa13f0993, 0x470a9430, 0xb94b0b1, 0xa360c14f, 0xa0d2370c, 0xe23f0da3, 0x4f0ea470, 0xfb430f2, 0xb4b10347, 0x71134f10, 0x20461183, 0x4a128471, 0x13856130, 0x85a14057, 0x41505f14, 0x61561592, 0x561695a1, 0x17a5a172, 0xb4718346, 0x71934a18, 0xa35f19b5, 0x5f1ac571, 0x158101b4, 0x3571ba5a, 0xe1cb5f1c, 0xd8561d01, 0x571e25a1, 0x1f35f1eb, 0x12e1f85a, 0x7201561d, 0x135f20b5, 0x2e219312, 0x22846220, 0xa4b23247, 0xc2402423, 0x50342482, 0x56258542, 0x2685c260, 0xb5f27357, 0xb2805a27, 0x91402892, 0x4c299412, 0x2a9532a1, 0xa572b15b, 0xa2c25f2b, 0x30222cc5, 0x5a2d05a1, 0x2e23b2d9, 0x25b2ea53, 0xf2fb572f, 0xa343035, 0x5f312573])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3235631a, 0x2e3281e, 0x73384633, 0x4a4b3424, 0x123534a3, 0x35947160, 0x9513614b, 0xd3725c36, 0x482232c5, 0x2e378271, 0x3882f380, 0x84739046, 0x22d04a39, 0xf92e1692, 0x4a281461, 0x3a2472d9, 0x2573aa4b, 0x63ba5b3b, 0xcb4a3c34, 0x443d4573, 0x3e1483d9, 0x313e949, 0x73f8193f, 0xe04b2884, 0x14401462, 0x41018408, 0x15441934, 0xc4295642, 0x3b574315, 0x2b4435f4, 0x44840230, 0x84c45041, 0xb3405345, 0x615a3a05, 0x5f46a574, 0x47c5a472, 0x83b13011, 0xb3485323, 0x815a3a85, 0x5748a5a4, 0x49b5f493, 0xa574a234, 0x64b25f4a, 0xc0194bb5, 0x4b2a8474, 0x4c92e2e8, 0xb4a4d146, 0x7170114d, 0xb04b3584, 0x5c4e0513, 0x4cc5d4ea, 0x1714811, 0xb4f8194f, 0x78215001, 0x471e0291, 0x2f04b2b0, 0x85b36057, 0x7509463b, 0x814a5114, 0x4a462464, 0x51b4648a, 0xc575234a, 0x85304452, 0x40495384])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33180135, 0x3c04b548, 0x94b55133, 0x755a4651, 0x6a4a5624, 0x41188135, 0x57941570, 0x4319013, 0x33c84b35, 0x214b4d94, 0x47582365, 0x5934f58b, 0x81358234, 0xb1c01719, 0x81f1e81, 0x37270332, 0x2f83b2b8, 0x8513103f, 0x74393359, 0x913b4693, 0x514a93f4, 0x5ab5d5a1, 0x8171a013, 0xf1f01b1c, 0x78332101, 0x3b2c0372, 0x3183f300, 0x1335b049, 0xb4713744, 0xb13f4993, 0x455b9494, 0x5c8345c3, 0x9345d038, 0x45e1385d, 0xa8135ea3, 0x513d04b1, 0x5f8535f0, 0x5b2d059, 0x15294b60, 0x11536095, 0x5b481596, 0x55a34619, 0xa3a56236, 0x46223458, 0x2b5656a4, 0x491b0136, 0x63949630, 0xb455923a, 0xa6412462, 0x515a6485, 0x3565a346, 0x66b56662, 0xc5a67456, 0x66834467, 0x92366885, 0x4569a3a6, 0x6aa4d6a2, 0xa5e6b252, 0xd6c3456b, 0x73556cb4, 0x246d35d6, 0x6e36c6d9, 0x566e846, 0xa6fb466f])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0547034, 0x1d709246, 0x64027710, 0x84f6d847, 0x77194a70, 0x2a4f7224, 0x467305d7, 0x7414a739, 0xa5664846, 0x67525a74, 0x634a75b4, 0x467685d7, 0x7494a739, 0x15665046, 0x67515a74, 0x7b4a7734, 0x35658347, 0x78042680, 0x567884e, 0x26f85a69, 0x595a7914, 0x5a79a427, 0x7a356772, 0x85c66044, 0xa698567a, 0x615a7005, 0x5477a5a7, 0x7b06c6a0, 0x85472124, 0x46a8647b, 0x68447292, 0x646c0546, 0x7c06c670, 0x8547a344, 0x6c8647c, 0x20107182, 0x607d0607, 0x7e2607d9, 0xa5872810, 0x66f0567e, 0xf86c7f02, 0x58800547, 0x8101580a, 0x588196c, 0x68295482, 0x3a468314, 0x5c8382c8, 0x84a47840, 0xa478524f, 0x78624f85, 0x724f86a4, 0x4d87a458, 0x84824882, 0x8548582c, 0x48886c87, 0x602c8502, 0x64890548, 0x8984d880, 0x9418a140, 0xc8b0188a, 0xa04a8b95, 0x478c1278, 0x8d14f8c9, 0x24f8da47])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x68a85a8e, 0xf1478e95, 0x188f94f8, 0x90944900, 0x8189115c, 0x9215c91, 0xf14c8d94, 0x5892c608, 0x8e140930, 0xc588f94c, 0xc9406093, 0x535494b6, 0x46959469, 0x96b4a962, 0x2c97135, 0xc9704496, 0x682e9785, 0x60738109, 0x98950980, 0x186f560, 0x67402099, 0x8a566f15, 0x46999469, 0x9aa569a2, 0xb4a9b346, 0xc9c3569b, 0xc85c9a02, 0x209a82c9, 0x75130749, 0x2e6f822, 0x2759229b, 0xb82e7002, 0x44761229, 0x9d0469c0, 0xa478b146, 0x79e24f9d, 0xf24f9ea4, 0x4f9fa479, 0xa0a45a02, 0x814a124d, 0x49e8189d, 0x196ca095, 0x189e014a, 0xa21549f0, 0x827a1164, 0xfa3047a2, 0x414aa384, 0x4fa4a47a, 0xa5856a52, 0x947a625a, 0xa714fa6, 0x6041a404, 0x40a794da, 0xa684ca48, 0x40a8460, 0x8a704ca5, 0x9458a895, 0x6ca9960a, 0xaab54aa3, 0x146ab046, 0x5abb4a90, 0xb8199083, 0x566f056a, 0xac046981])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15691946, 0xaacb4699, 0xdb56ad34, 0x196f811a, 0x77021ac8, 0x1970011, 0x477821ad, 0x8022ad94, 0x22ae02e7, 0x78011791, 0x821ae819, 0x37a01379, 0xf84baf04, 0x4bb0143a, 0xb1046b09, 0x14e7d126, 0x67d82594, 0x9a4eb194, 0x2eb2046a, 0x93146821, 0x94680829, 0x4a8a46b2, 0xc044af34, 0x44afb449, 0xad944b03, 0x234b0b44, 0x2b3a34b3, 0x304ab403, 0x4ab4932b, 0xb5246b39, 0x234b5a4a, 0x4b5a44b5, 0x5254b624, 0x5cb6b50b, 0xb7a34b72, 0x148b6234, 0xcb8958b8, 0x9124b925, 0x34b9a34b, 0xba148b98, 0x146ba958, 0x5b894abb, 0x881dba01, 0x4db8045b, 0xbb85cba8, 0x34bc148, 0x4b3834b3, 0x4034bc85, 0x44b4834b, 0xb5054b60, 0x814bd05c, 0xbd234bb, 0xd945bc02, 0x48be14db, 0xbea5cbd8, 0x48be058, 0x8bf140bf, 0x25cbf94, 0x45c0958c, 0xc084dbf8, 0x40c1148, 0xc1])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_87, packedNum_88, packedNum_89, packedNum_90, packedNum_91, packedNum_92])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcc])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x44c])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4004c])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x40444])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xcccccccc])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x4044c])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc209800f, 0x30866108, 0xcc299852, 0x3e106418, 0x13842108, 0x94212642, 0x29085190, 0xc42185c, 0x23508627, 0x70f421c6, 0x8240f881, 0xc934124, 0xa9c5508a, 0xba116422, 0x327c6064, 0x4e149b41, 0xc409874a, 0x1918283, 0x408858d9, 0xd0360c4f, 0x1d])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1e00b001, 0xfc1781f0, 0x715f09e0, 0x20e05c03, 0xc5d0b917, 0x8bd0782e, 0x17c2f81e, 0x104200bf, 0x210c1182, 0xc408630c, 0x8c114620, 0x1c230c60, 0x384708e1, 0x708e11c2, 0xe11c2384, 0x8])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x413000f, 0xc330823, 0x15331123, 0x1c321a33, 0x2442203e, 0x2d32284e, 0x36323142, 0x1c223a42, 0x40423c2e, 0x2d22444e, 0x4e314942, 0x24225342, 0x4032542e, 0x3122583e, 0x5e414932, 0x1c116341, 0x34216419, 0x69424c31, 0x72426d4e, 0x24117742, 0x38217819, 0x69325c41, 0x72327d3e, 0x40218341, 0x50318429, 0x69216041, 0x75318929, 0x8c4c8141, 0x9630903c, 0x95309a40, 0x9c2c9940, 0x9530a340, 0x9930a140, 0xa418a140, 0xaa40ab40, 0xaa40])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1115155f])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x404044c, 0x4044c])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15370000, 0x11150000])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15003700, 0x11001500])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10303070, 0x10101050])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x155f])
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4444, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc, 0xcc])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44c, 0x44c])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3300, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3700, 0x1500])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3070, 0x1050])
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x377f, 0x155f])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1ca4e01f, 0x6472a795, 0xe3970c9e, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x862c0681, 0x408101cb])
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1ca4e01f, 0x2476a7a5, 0xe6972c9f, 0xea])
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x15005f])
set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440044, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4004c, 0x4004c])
set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550000, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330000, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x370000, 0x150000])
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500050, 0x500050])
set_option maxRecDepth 10000 in
def packedNum_160 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300030, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_161 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300070, 0x100050])
set_option maxRecDepth 10000 in
def packedNum_162 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_163 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_164 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x37007f, 0x15005f])
set_option maxRecDepth 10000 in
def packedNum_165 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_166 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220022, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_167 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2222, 0x2222])
set_option maxRecDepth 10000 in
def packedNum_168 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x222222, 0x2])
set_option maxRecDepth 10000 in
def packedNum_169 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_170 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11333333, 0x11111113])
set_option maxRecDepth 10000 in
def packedNum_171 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_172 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11151555])
set_option maxRecDepth 10000 in
def packedNum_173 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x15151555, 0x11151555])
set_option maxRecDepth 10000 in
def packedNum_174 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_175 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_176 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222a, 0xa])
set_option maxRecDepth 10000 in
def packedNum_177 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040444, 0x40444])
set_option maxRecDepth 10000 in
def packedNum_178 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_179 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1537377f, 0x1115155f])
set_option maxRecDepth 10000 in
def packedNum_180 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4918003f, 0x560249c0, 0x8092f012, 0x252c04a3, 0x57012a60, 0xc04ad809, 0x148e0257, 0x2980a4b0, 0x60295c05, 0xa5f014b, 0x17c062b8, 0x6022ac03, 0x8b70116, 0xace048d0, 0xd0156f02, 0x6d880da, 0xd67036d4, 0x580eb781, 0x42cc085, 0x2b38216e, 0xac095bc1, 0x2a66054, 0xb59c1537, 0x6a05ade0, 0xc1933831, 0x6ac40c9a, 0xb30356a0, 0xc0e5b81c, 0x3b67074c, 0x5581db58, 0x7084cc10, 0x21b58436, 0x4961291c, 0xf84a5309, 0x12d80252, 0x156098da, 0x5c293705, 0xa6b614d, 0x9b785363, 0xd61699c2, 0x5c550b4, 0x95883135, 0x660cad41, 0x8353706a, 0xe4ac1ad9, 0xb0073660, 0xc1f1b43d, 0x836e104a, 0x58c462a8, 0x3122de24, 0x49378926, 0x8ae25178, 0xe0bc5f17, 0x305f860b, 0x37e184fc, 0xc062b70c, 0x1d6e43ad, 0x8be0ed6e, 0xe4445f88, 0x1156e226, 0xe9f09cb9, 0x6e274fc4, 0xa9b813d, 0xb4d8555c])
set_option maxRecDepth 10000 in
def packedNum_181 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x381897c2, 0x8644d0c6, 0xa97c342d, 0x4d0d6381, 0x376e06c, 0xe13e1bd7, 0x4f8711c0, 0x81cc7039, 0x755f0e9b, 0x1343f2d8, 0xb10db820, 0x536e29a9, 0x1302a27d, 0xbcb09896, 0x2e27c588, 0x54d7eb7, 0x5b702aee, 0xdc0afb81, 0xf2aefe54, 0xafbf95b7, 0x9004d1fc, 0x145e81ce, 0x4f2249e4, 0x11a])
set_option maxRecDepth 10000 in
def packedNum_182 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_180, packedNum_181])
set_option maxRecDepth 10000 in
def packedNum_183 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x98064001, 0x3e519309, 0x2949490a, 0xdd06642e, 0x54621f9c, 0xa113ca94, 0x8c075842, 0x5335a99c, 0x1ec0f607, 0xa77b13d8, 0x4382106f, 0xcb0e0870, 0x8f0460e1, 0x963c11e0, 0x2c094147, 0x2cb02581, 0x74136296, 0x9f0ce8a, 0x280140, 0x5400a005, 0x30510680, 0x6905461a, 0x22a71530, 0x568aac55, 0xc1660af2, 0xb40d986c, 0x86d836a1, 0x741b815b, 0x5d82ec1, 0xec1760bb, 0xbb05d82, 0xe12ec376, 0x3800c005, 0x11608300, 0xb145862c, 0xa4c92638, 0x69834459, 0x3a61d30, 0xd616a875, 0x3685b02, 0xb80dc06e, 0x6e03701, 0x701b80dc, 0xdc06e03, 0xe03701b8, 0x1b84dc06, 0x700380, 0x3801c00e, 0xe00700, 0x7003801c, 0x1c00e00, 0xe0270038, 0x87945c81, 0xd21e80f3, 0x7507a81, 0xac3d60eb, 0xec07603, 0x683b03d8, 0x1da0ed07, 0xd07683b4, 0xe])
set_option maxRecDepth 10000 in
def packedNum_184 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4918003f, 0x560449c0, 0x8212f032, 0xc52c14a3, 0x57072a60, 0xc24ad841, 0xb48e1457, 0x298624b0, 0x61c95c35, 0x825f0f4b, 0x17c462b8, 0x6132ac25, 0x54b70a16, 0xace2c8d0, 0xc56f17, 0x32d68589, 0xb6a1a6c4, 0xbc72b38d, 0x1e2ac3b5, 0xb70f966, 0xde4359c8, 0x11a5622a, 0xa9b89133, 0x6f26ace4, 0xca0b513d, 0xa4d65299, 0xb515d622, 0xc5a598b2, 0x7a662e2d, 0xdacc1b39, 0x6322ac62, 0xd1b399a6, 0x2946adac, 0x3999522f, 0x6e92cd92, 0xa5f384a6, 0xb4e9b01c, 0x3c2ac771, 0x53714256, 0xb67cd5cf, 0xa03633f6, 0xa5a905b7, 0x6b424ce7, 0xd122aa1a, 0xe2d66c59, 0xb122a6a3, 0xe8f5a91a, 0xf96b372c, 0x9b921331, 0x74a6cc92, 0xb59c16, 0x6cc96959, 0x5949474c, 0x6854cc0a, 0x24a422be, 0x81312925, 0x4e8da9ad, 0x4ad95157, 0xde6a58cc, 0x27a56432, 0xdb915ab, 0x6b392cea, 0x54135209, 0x7246a315])
set_option maxRecDepth 10000 in
def packedNum_185 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x958e1271, 0x64c4bc84, 0x996f522c, 0x9bd5131a, 0xe568bcaa, 0x6091ab46, 0x2563a49c, 0xb1392f22, 0xad1995a2, 0x45f578ae, 0xf964be2c, 0x57468b45, 0x1bf2da7e, 0xfcbb5b97, 0x2c2345da, 0xb5d976b3, 0x7057240b, 0x97db92f3, 0xafcc15b, 0xb32c1206, 0x8c15d982, 0x117e612f, 0x5b98db93, 0x664afcc9, 0x92bb3256, 0x4f8ca5c9, 0x733a7e66, 0xd15f9a2b, 0x57668acc, 0xc1a5b834, 0x6b4d8d55, 0x6383617c, 0xd8dc4d1b, 0x3817c6f2, 0x44d1c638, 0x70736e0e, 0x1d53e3a5, 0x74f8ed1c, 0xb83c4707, 0xef55f1e5, 0xb24b7348, 0x97de129b, 0xc6f2a8f2, 0xf09a3d96, 0x2c8f44d1, 0xe3eb7077, 0xe0991cab, 0x9477e4d8, 0x4db4a5b4, 0x7d2bee25, 0x51f3f254, 0x44fedc59, 0xc027d5b2, 0xe5c58c9c, 0x7d5c242f, 0xd7491c01, 0x4256c049, 0x303412f6, 0xd0498a05, 0x1c6e838b, 0x19a0e2b4, 0xc844f907, 0xd1a4227, 0xadd024c2])
set_option maxRecDepth 10000 in
def packedNum_186 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe4113085, 0x648216b, 0x153856e1, 0x6e1cabc3, 0x892bf105, 0xcabc5153, 0xbf1856e2, 0x471348d2, 0xf9d21090, 0x6c908bd1, 0x24130484, 0x1279204c, 0x4913c9])
set_option maxRecDepth 10000 in
def packedNum_187 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_184, packedNum_185, packedNum_186])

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
  Nat.testBit (4008372896 * 2 ^ 32 + 3939027072) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxHeartbeats 0 in
theorem targetFn_eq : ∀ x : Fin 6 → Bool, targetFn x =
    Nat.testBit targetTable (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by
  decide +kernel

def m_371 : Nat := packedNum_12
def s_371 : List Nat := [packedNum_13, packedNum_14, packedNum_15, 0xf0f0000]
def g_371 : Nat := packedNum_16
def bds_371 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_371 : KnownBin bds_371 := by intro b hb; simp [bds_371] at hb
theorem sub_371 : ∀ b ∈ bds_371, m_371 &&& b.1 = b.1 := by intro b hb; simp [bds_371] at hb
theorem gl_371 : ∀ b ∈ bds_371, canon b.1 g_371 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_371] at hb
set_option maxRecDepth 10000 in
def f_371 : Nat → Nat × Nat := unpackForestF packedNum_17 5 10
set_option maxRecDepth 10000 in
def l_371 : Nat → Nat → Option Nat := unpackLinksF packedNum_18 packedNum_19 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_371 : dagCheckRootsF m_371 g_371 bds_371 (dagRefF 64 (dagTraceF m_371 s_371 5 f_371) l_371 0) s_371 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_371_0 : treeBlockF 0 32 (dagCheckNodeF m_371 g_371 bds_371 64 (dagTraceF m_371 s_371 5 f_371) l_371) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_371_1 : treeBlockF 32 64 (dagCheckNodeF m_371 g_371 bds_371 64 (dagTraceF m_371 s_371 5 f_371) l_371) = true := by decide +kernel
theorem nj_371_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_371 g_371 bds_371 64 (dagTraceF m_371 s_371 5 f_371) l_371) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_371_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_371_1 h1 h2)
theorem nc_371 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_371 g_371 bds_371 64 (dagTraceF m_371 s_371 5 f_371) l_371) k = true := nj_371_1
theorem lb_371 : LowerBin m_371 s_371 g_371 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_371 sub_371 gl_371 rc_371 nc_371
def m_359 : Nat := packedNum_20
def s_359 : List Nat := [packedNum_21, packedNum_22, packedNum_23, 0xf000f00]
def g_359 : Nat := packedNum_24
def bds_359 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_359 : KnownBin bds_359 := by intro b hb; simp [bds_359] at hb
theorem sub_359 : ∀ b ∈ bds_359, m_359 &&& b.1 = b.1 := by intro b hb; simp [bds_359] at hb
theorem gl_359 : ∀ b ∈ bds_359, canon b.1 g_359 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_359] at hb
set_option maxRecDepth 10000 in
def f_359 : Nat → Nat × Nat := unpackForestF packedNum_17 5 10
set_option maxRecDepth 10000 in
def l_359 : Nat → Nat → Option Nat := unpackLinksF packedNum_18 packedNum_19 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_359 : dagCheckRootsF m_359 g_359 bds_359 (dagRefF 64 (dagTraceF m_359 s_359 5 f_359) l_359 0) s_359 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_359_0 : treeBlockF 0 32 (dagCheckNodeF m_359 g_359 bds_359 64 (dagTraceF m_359 s_359 5 f_359) l_359) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_359_1 : treeBlockF 32 64 (dagCheckNodeF m_359 g_359 bds_359 64 (dagTraceF m_359 s_359 5 f_359) l_359) = true := by decide +kernel
theorem nj_359_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_359 g_359 bds_359 64 (dagTraceF m_359 s_359 5 f_359) l_359) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_359_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_359_1 h1 h2)
theorem nc_359 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_359 g_359 bds_359 64 (dagTraceF m_359 s_359 5 f_359) l_359) k = true := nj_359_1
theorem lb_359 : LowerBin m_359 s_359 g_359 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_359 sub_359 gl_359 rc_359 nc_359
def m_278 : Nat := 0xa0a0a0a
def s_278 : List Nat := [0x2020202, 0xa000a, 0xa0a]
def g_278 : Nat := 0x2020a
def bds_278 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_278 : KnownBin bds_278 := by intro b hb; simp [bds_278] at hb
theorem sub_278 : ∀ b ∈ bds_278, m_278 &&& b.1 = b.1 := by intro b hb; simp [bds_278] at hb
theorem gl_278 : ∀ b ∈ bds_278, canon b.1 g_278 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_278] at hb
set_option maxRecDepth 10000 in
def f_278 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_278 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_278 : dagCheckRootsF m_278 g_278 bds_278 (dagRefF 1 (dagTraceF m_278 s_278 3 f_278) l_278 0) s_278 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_278_0 : treeBlockF 0 1 (dagCheckNodeF m_278 g_278 bds_278 1 (dagTraceF m_278 s_278 3 f_278) l_278) = true := by decide +kernel
theorem nc_278 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_278 g_278 bds_278 1 (dagTraceF m_278 s_278 3 f_278) l_278) k = true := (fun _ h1 h2 => treeBlockF_at nb_278_0 h1 h2)
theorem lb_278 : LowerBin m_278 s_278 g_278 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_278 sub_278 gl_278 rc_278 nc_278
def m_389 : Nat := 0xf0f0f0f
def s_389 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_389 : Nat := 0x507070f
def bds_389 : List (Nat × List Nat × Nat × Nat) := [(m_278, s_278, 4, g_278)]
theorem kn_389 : KnownBin bds_389 := by
  intro b hb; simp only [bds_389, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_278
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
def m_281 : Nat := packedNum_25
def s_281 : List Nat := [packedNum_26, packedNum_27, packedNum_28]
def g_281 : Nat := packedNum_29
def bds_281 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_281 : KnownBin bds_281 := by intro b hb; simp [bds_281] at hb
theorem sub_281 : ∀ b ∈ bds_281, m_281 &&& b.1 = b.1 := by intro b hb; simp [bds_281] at hb
theorem gl_281 : ∀ b ∈ bds_281, canon b.1 g_281 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_281] at hb
set_option maxRecDepth 10000 in
def f_281 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_281 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_281 : dagCheckRootsF m_281 g_281 bds_281 (dagRefF 1 (dagTraceF m_281 s_281 3 f_281) l_281 0) s_281 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_281_0 : treeBlockF 0 1 (dagCheckNodeF m_281 g_281 bds_281 1 (dagTraceF m_281 s_281 3 f_281) l_281) = true := by decide +kernel
theorem nc_281 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_281 g_281 bds_281 1 (dagTraceF m_281 s_281 3 f_281) l_281) k = true := (fun _ h1 h2 => treeBlockF_at nb_281_0 h1 h2)
theorem lb_281 : LowerBin m_281 s_281 g_281 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_281 sub_281 gl_281 rc_281 nc_281
def m_387 : Nat := packedNum_30
def s_387 : List Nat := [packedNum_31, packedNum_32, packedNum_33, packedNum_34]
def g_387 : Nat := packedNum_35
def bds_387 : List (Nat × List Nat × Nat × Nat) := [(m_281, s_281, 4, g_281)]
theorem kn_387 : KnownBin bds_387 := by
  intro b hb; simp only [bds_387, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_281
theorem sub_387 : ∀ b ∈ bds_387, m_387 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_387, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_387 : ∀ b ∈ bds_387, canon b.1 g_387 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_387, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_387 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_387 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_387 : dagCheckRootsF m_387 g_387 bds_387 (dagRefF 0 (dagTraceF m_387 s_387 4 f_387) l_387 0) s_387 4 = true := by decide +kernel
theorem nc_387 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_387 g_387 bds_387 0 (dagTraceF m_387 s_387 4 f_387) l_387) k = true := by omega
theorem lb_387 : LowerBin m_387 s_387 g_387 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_387 sub_387 gl_387 rc_387 nc_387
def m_207 : Nat := packedNum_36
def s_207 : List Nat := [packedNum_37, packedNum_38, 0x2020202]
def g_207 : Nat := packedNum_39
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
def m_349 : Nat := packedNum_40
def s_349 : List Nat := [packedNum_41, packedNum_42, packedNum_43, 0x3030303]
def g_349 : Nat := packedNum_44
def bds_349 : List (Nat × List Nat × Nat × Nat) := [(m_207, s_207, 4, g_207)]
theorem kn_349 : KnownBin bds_349 := by
  intro b hb; simp only [bds_349, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_207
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
def m_348 : Nat := packedNum_45
def s_348 : List Nat := [packedNum_46, packedNum_47, packedNum_48, 0xc0c0c0c]
def g_348 : Nat := packedNum_49
def bds_348 : List (Nat × List Nat × Nat × Nat) := [(m_281, s_281, 4, g_281)]
theorem kn_348 : KnownBin bds_348 := by
  intro b hb; simp only [bds_348, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_281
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
def m_344 : Nat := packedNum_50
def s_344 : List Nat := [packedNum_36, packedNum_51, packedNum_52, 0xa0a0a0a]
def g_344 : Nat := packedNum_53
def bds_344 : List (Nat × List Nat × Nat × Nat) := [(m_278, s_278, 4, g_278)]
theorem kn_344 : KnownBin bds_344 := by
  intro b hb; simp only [bds_344, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_278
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
def m_403 : Nat := packedNum_8
def s_403 : List Nat := [packedNum_54, packedNum_40, packedNum_55, packedNum_56, 0xf0f0f0f]
def g_403 : Nat := packedNum_57
def bds_403 : List (Nat × List Nat × Nat × Nat) := [(m_371, s_371, 6, g_371), (m_359, s_359, 6, g_359), (m_389, s_389, 5, g_389), (m_387, s_387, 5, g_387), (m_349, s_349, 5, g_349), (m_348, s_348, 5, g_348), (m_344, s_344, 5, g_344), (m_207, s_207, 4, g_207), (m_278, s_278, 4, g_278), (m_281, s_281, 4, g_281)]
theorem kn_403 : KnownBin bds_403 := by
  intro b hb; simp only [bds_403, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_371
  · exact lb_359
  · exact lb_389
  · exact lb_387
  · exact lb_349
  · exact lb_348
  · exact lb_344
  · exact lb_207
  · exact lb_278
  · exact lb_281
theorem sub_403 : ∀ b ∈ bds_403, m_403 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_403, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_403 : ∀ b ∈ bds_403, canon b.1 g_403 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_403, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_403 : Nat → Nat × Nat := unpackForestF packedNum_62 9 11
set_option maxRecDepth 10000 in
def l_403 : Nat → Nat → Option Nat := unpackLinksF packedNum_66 packedNum_73 15 5 11 9 6
set_option maxHeartbeats 0 in
theorem rc_403 : dagCheckRootsF m_403 g_403 bds_403 (dagRefF 347 (dagTraceF m_403 s_403 8 f_403) l_403 0) s_403 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_403_0 : treeBlockF 0 32 (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_403_1 : treeBlockF 32 64 (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_403_2 : treeBlockF 64 96 (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_403_3 : treeBlockF 96 128 (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_403_4 : treeBlockF 128 160 (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_403_5 : treeBlockF 160 192 (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_403_6 : treeBlockF 192 224 (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_403_7 : treeBlockF 224 256 (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_403_8 : treeBlockF 256 288 (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_403_9 : treeBlockF 288 320 (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_403_10 : treeBlockF 320 347 (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) = true := by decide +kernel
theorem nj_403_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_403_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_403_1 h1 h2)
theorem nj_403_2 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) k = true := block_join nj_403_1 (fun _ h1 h2 => treeBlockF_at nb_403_2 h1 h2)
theorem nj_403_3 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) k = true := block_join nj_403_2 (fun _ h1 h2 => treeBlockF_at nb_403_3 h1 h2)
theorem nj_403_4 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) k = true := block_join nj_403_3 (fun _ h1 h2 => treeBlockF_at nb_403_4 h1 h2)
theorem nj_403_5 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) k = true := block_join nj_403_4 (fun _ h1 h2 => treeBlockF_at nb_403_5 h1 h2)
theorem nj_403_6 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) k = true := block_join nj_403_5 (fun _ h1 h2 => treeBlockF_at nb_403_6 h1 h2)
theorem nj_403_7 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) k = true := block_join nj_403_6 (fun _ h1 h2 => treeBlockF_at nb_403_7 h1 h2)
theorem nj_403_8 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) k = true := block_join nj_403_7 (fun _ h1 h2 => treeBlockF_at nb_403_8 h1 h2)
theorem nj_403_9 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) k = true := block_join nj_403_8 (fun _ h1 h2 => treeBlockF_at nb_403_9 h1 h2)
theorem nj_403_10 : ∀ k, 0 ≤ k → k < 347 → (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) k = true := block_join nj_403_9 (fun _ h1 h2 => treeBlockF_at nb_403_10 h1 h2)
theorem nc_403 : ∀ k, 0 ≤ k → k < 347 → (dagCheckNodeF m_403 g_403 bds_403 347 (dagTraceF m_403 s_403 8 f_403) l_403) k = true := nj_403_10
theorem lb_403 : LowerBin m_403 s_403 g_403 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_403 sub_403 gl_403 rc_403 nc_403
def m_388 : Nat := 0xf0f0f0f0
def s_388 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_388 : Nat := 0x10303070
def bds_388 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_388 : KnownBin bds_388 := by intro b hb; simp [bds_388] at hb
theorem sub_388 : ∀ b ∈ bds_388, m_388 &&& b.1 = b.1 := by intro b hb; simp [bds_388] at hb
theorem gl_388 : ∀ b ∈ bds_388, canon b.1 g_388 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_388] at hb
set_option maxRecDepth 10000 in
def f_388 : Nat → Nat × Nat := unpackForestF packedNum_74 5 10
set_option maxRecDepth 10000 in
def l_388 : Nat → Nat → Option Nat := unpackLinksF packedNum_75 packedNum_76 12 5 10 6 6
set_option maxHeartbeats 0 in
theorem rc_388 : dagCheckRootsF m_388 g_388 bds_388 (dagRefF 64 (dagTraceF m_388 s_388 5 f_388) l_388 0) s_388 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_388_0 : treeBlockF 0 32 (dagCheckNodeF m_388 g_388 bds_388 64 (dagTraceF m_388 s_388 5 f_388) l_388) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_388_1 : treeBlockF 32 64 (dagCheckNodeF m_388 g_388 bds_388 64 (dagTraceF m_388 s_388 5 f_388) l_388) = true := by decide +kernel
theorem nj_388_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_388 g_388 bds_388 64 (dagTraceF m_388 s_388 5 f_388) l_388) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_388_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_388_1 h1 h2)
theorem nc_388 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_388 g_388 bds_388 64 (dagTraceF m_388 s_388 5 f_388) l_388) k = true := nj_388_1
theorem lb_388 : LowerBin m_388 s_388 g_388 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_388 sub_388 gl_388 rc_388 nc_388
def m_322 : Nat := 0xcccc
def s_322 : List Nat := [0x4444, 0xc0c, 0xcc]
def g_322 : Nat := 0x44c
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
def m_397 : Nat := 0xffff
def s_397 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_397 : Nat := 0x377f
def bds_397 : List (Nat × List Nat × Nat × Nat) := [(m_322, s_322, 4, g_322)]
theorem kn_397 : KnownBin bds_397 := by
  intro b hb; simp only [bds_397, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_322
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
def m_300 : Nat := 0xcc00cc
def s_300 : List Nat := [0x440044, 0xc000c, 0xcc]
def g_300 : Nat := 0x4004c
def bds_300 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_300 : KnownBin bds_300 := by intro b hb; simp [bds_300] at hb
theorem sub_300 : ∀ b ∈ bds_300, m_300 &&& b.1 = b.1 := by intro b hb; simp [bds_300] at hb
theorem gl_300 : ∀ b ∈ bds_300, canon b.1 g_300 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_300] at hb
set_option maxRecDepth 10000 in
def f_300 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_300 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_300 : dagCheckRootsF m_300 g_300 bds_300 (dagRefF 1 (dagTraceF m_300 s_300 3 f_300) l_300 0) s_300 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_300_0 : treeBlockF 0 1 (dagCheckNodeF m_300 g_300 bds_300 1 (dagTraceF m_300 s_300 3 f_300) l_300) = true := by decide +kernel
theorem nc_300 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_300 g_300 bds_300 1 (dagTraceF m_300 s_300 3 f_300) l_300) k = true := (fun _ h1 h2 => treeBlockF_at nb_300_0 h1 h2)
theorem lb_300 : LowerBin m_300 s_300 g_300 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_300 sub_300 gl_300 rc_300 nc_300
def m_393 : Nat := 0xff00ff
def s_393 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_393 : Nat := 0x37007f
def bds_393 : List (Nat × List Nat × Nat × Nat) := [(m_300, s_300, 4, g_300)]
theorem kn_393 : KnownBin bds_393 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_300
theorem sub_393 : ∀ b ∈ bds_393, m_393 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_393 : ∀ b ∈ bds_393, canon b.1 g_393 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_393 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_393 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_393 : dagCheckRootsF m_393 g_393 bds_393 (dagRefF 0 (dagTraceF m_393 s_393 4 f_393) l_393 0) s_393 4 = true := by decide +kernel
theorem nc_393 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_393 g_393 bds_393 0 (dagTraceF m_393 s_393 4 f_393) l_393) k = true := by omega
theorem lb_393 : LowerBin m_393 s_393 g_393 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_393 sub_393 gl_393 rc_393 nc_393
def m_384 : Nat := 0xcccccccc
def s_384 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_384 : Nat := 0x404044c
def bds_384 : List (Nat × List Nat × Nat × Nat) := [(m_322, s_322, 4, g_322)]
theorem kn_384 : KnownBin bds_384 := by
  intro b hb; simp only [bds_384, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_322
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
def m_380 : Nat := 0xaaaaaaaa
def s_380 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_380 : Nat := 0x22222a
def bds_380 : List (Nat × List Nat × Nat × Nat) := [(m_278, s_278, 4, g_278)]
theorem kn_380 : KnownBin bds_380 := by
  intro b hb; simp only [bds_380, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_278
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
def m_396 : Nat := 0xffff0000
def s_396 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_396 : Nat := 0x15370000
def bds_396 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_396 : KnownBin bds_396 := by intro b hb; simp [bds_396] at hb
theorem sub_396 : ∀ b ∈ bds_396, m_396 &&& b.1 = b.1 := by intro b hb; simp [bds_396] at hb
theorem gl_396 : ∀ b ∈ bds_396, canon b.1 g_396 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_396] at hb
set_option maxRecDepth 10000 in
def f_396 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_396 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_396 : dagCheckRootsF m_396 g_396 bds_396 (dagRefF 1 (dagTraceF m_396 s_396 3 f_396) l_396 0) s_396 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_396_0 : treeBlockF 0 1 (dagCheckNodeF m_396 g_396 bds_396 1 (dagTraceF m_396 s_396 3 f_396) l_396) = true := by decide +kernel
theorem nc_396 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_396 g_396 bds_396 1 (dagTraceF m_396 s_396 3 f_396) l_396) k = true := (fun _ h1 h2 => treeBlockF_at nb_396_0 h1 h2)
theorem lb_396 : LowerBin m_396 s_396 g_396 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_396 sub_396 gl_396 rc_396 nc_396
def m_392 : Nat := 0xff00ff00
def s_392 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_392 : Nat := 0x15003700
def bds_392 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_392 : KnownBin bds_392 := by intro b hb; simp [bds_392] at hb
theorem sub_392 : ∀ b ∈ bds_392, m_392 &&& b.1 = b.1 := by intro b hb; simp [bds_392] at hb
theorem gl_392 : ∀ b ∈ bds_392, canon b.1 g_392 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_392] at hb
set_option maxRecDepth 10000 in
def f_392 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_392 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_392 : dagCheckRootsF m_392 g_392 bds_392 (dagRefF 1 (dagTraceF m_392 s_392 3 f_392) l_392 0) s_392 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_392_0 : treeBlockF 0 1 (dagCheckNodeF m_392 g_392 bds_392 1 (dagTraceF m_392 s_392 3 f_392) l_392) = true := by decide +kernel
theorem nc_392 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_392 g_392 bds_392 1 (dagTraceF m_392 s_392 3 f_392) l_392) k = true := (fun _ h1 h2 => treeBlockF_at nb_392_0 h1 h2)
theorem lb_392 : LowerBin m_392 s_392 g_392 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_392 sub_392 gl_392 rc_392 nc_392
def m_409 : Nat := 0xffffffff
def s_409 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_409 : Nat := 0x1537377f
def bds_409 : List (Nat × List Nat × Nat × Nat) := [(m_388, s_388, 6, g_388), (m_397, s_397, 5, g_397), (m_393, s_393, 5, g_393), (m_389, s_389, 5, g_389), (m_384, s_384, 5, g_384), (m_380, s_380, 5, g_380), (m_396, s_396, 4, g_396), (m_392, s_392, 4, g_392), (m_278, s_278, 4, g_278), (m_322, s_322, 4, g_322), (m_300, s_300, 4, g_300)]
theorem kn_409 : KnownBin bds_409 := by
  intro b hb; simp only [bds_409, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_388
  · exact lb_397
  · exact lb_393
  · exact lb_389
  · exact lb_384
  · exact lb_380
  · exact lb_396
  · exact lb_392
  · exact lb_278
  · exact lb_322
  · exact lb_300
theorem sub_409 : ∀ b ∈ bds_409, m_409 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_409, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_409 : ∀ b ∈ bds_409, canon b.1 g_409 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_409, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_409 : Nat → Nat × Nat := unpackForestF packedNum_81 9 11
set_option maxRecDepth 10000 in
def l_409 : Nat → Nat → Option Nat := unpackLinksF packedNum_86 packedNum_93 16 6 11 9 7
set_option maxHeartbeats 0 in
theorem rc_409 : dagCheckRootsF m_409 g_409 bds_409 (dagRefF 387 (dagTraceF m_409 s_409 8 f_409) l_409 0) s_409 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_0 : treeBlockF 0 32 (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_1 : treeBlockF 32 64 (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_2 : treeBlockF 64 96 (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_3 : treeBlockF 96 128 (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_4 : treeBlockF 128 160 (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_5 : treeBlockF 160 192 (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_6 : treeBlockF 192 224 (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_7 : treeBlockF 224 256 (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_8 : treeBlockF 256 288 (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_9 : treeBlockF 288 320 (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_10 : treeBlockF 320 352 (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_11 : treeBlockF 352 384 (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_12 : treeBlockF 384 387 (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
theorem nj_409_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_409_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_409_1 h1 h2)
theorem nj_409_2 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := block_join nj_409_1 (fun _ h1 h2 => treeBlockF_at nb_409_2 h1 h2)
theorem nj_409_3 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := block_join nj_409_2 (fun _ h1 h2 => treeBlockF_at nb_409_3 h1 h2)
theorem nj_409_4 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := block_join nj_409_3 (fun _ h1 h2 => treeBlockF_at nb_409_4 h1 h2)
theorem nj_409_5 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := block_join nj_409_4 (fun _ h1 h2 => treeBlockF_at nb_409_5 h1 h2)
theorem nj_409_6 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := block_join nj_409_5 (fun _ h1 h2 => treeBlockF_at nb_409_6 h1 h2)
theorem nj_409_7 : ∀ k, 0 ≤ k → k < 256 → (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := block_join nj_409_6 (fun _ h1 h2 => treeBlockF_at nb_409_7 h1 h2)
theorem nj_409_8 : ∀ k, 0 ≤ k → k < 288 → (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := block_join nj_409_7 (fun _ h1 h2 => treeBlockF_at nb_409_8 h1 h2)
theorem nj_409_9 : ∀ k, 0 ≤ k → k < 320 → (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := block_join nj_409_8 (fun _ h1 h2 => treeBlockF_at nb_409_9 h1 h2)
theorem nj_409_10 : ∀ k, 0 ≤ k → k < 352 → (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := block_join nj_409_9 (fun _ h1 h2 => treeBlockF_at nb_409_10 h1 h2)
theorem nj_409_11 : ∀ k, 0 ≤ k → k < 384 → (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := block_join nj_409_10 (fun _ h1 h2 => treeBlockF_at nb_409_11 h1 h2)
theorem nj_409_12 : ∀ k, 0 ≤ k → k < 387 → (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := block_join nj_409_11 (fun _ h1 h2 => treeBlockF_at nb_409_12 h1 h2)
theorem nc_409 : ∀ k, 0 ≤ k → k < 387 → (dagCheckNodeF m_409 g_409 bds_409 387 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := nj_409_12
theorem lb_409 : LowerBin m_409 s_409 g_409 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_409 sub_409 gl_409 rc_409 nc_409
def m_318 : Nat := packedNum_94
def s_318 : List Nat := [packedNum_95, packedNum_28, packedNum_96]
def g_318 : Nat := packedNum_97
def bds_318 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_318 : KnownBin bds_318 := by intro b hb; simp [bds_318] at hb
theorem sub_318 : ∀ b ∈ bds_318, m_318 &&& b.1 = b.1 := by intro b hb; simp [bds_318] at hb
theorem gl_318 : ∀ b ∈ bds_318, canon b.1 g_318 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_318] at hb
set_option maxRecDepth 10000 in
def f_318 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_318 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_318 : dagCheckRootsF m_318 g_318 bds_318 (dagRefF 1 (dagTraceF m_318 s_318 3 f_318) l_318 0) s_318 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_318_0 : treeBlockF 0 1 (dagCheckNodeF m_318 g_318 bds_318 1 (dagTraceF m_318 s_318 3 f_318) l_318) = true := by decide +kernel
theorem nc_318 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_318 g_318 bds_318 1 (dagTraceF m_318 s_318 3 f_318) l_318) k = true := (fun _ h1 h2 => treeBlockF_at nb_318_0 h1 h2)
theorem lb_318 : LowerBin m_318 s_318 g_318 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_318 sub_318 gl_318 rc_318 nc_318
def m_296 : Nat := packedNum_98
def s_296 : List Nat := [packedNum_99, packedNum_27, packedNum_96]
def g_296 : Nat := packedNum_100
def bds_296 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_296 : KnownBin bds_296 := by intro b hb; simp [bds_296] at hb
theorem sub_296 : ∀ b ∈ bds_296, m_296 &&& b.1 = b.1 := by intro b hb; simp [bds_296] at hb
theorem gl_296 : ∀ b ∈ bds_296, canon b.1 g_296 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_296] at hb
set_option maxRecDepth 10000 in
def f_296 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_296 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_296 : dagCheckRootsF m_296 g_296 bds_296 (dagRefF 1 (dagTraceF m_296 s_296 3 f_296) l_296 0) s_296 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_296_0 : treeBlockF 0 1 (dagCheckNodeF m_296 g_296 bds_296 1 (dagTraceF m_296 s_296 3 f_296) l_296) = true := by decide +kernel
theorem nc_296 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_296 g_296 bds_296 1 (dagTraceF m_296 s_296 3 f_296) l_296) k = true := (fun _ h1 h2 => treeBlockF_at nb_296_0 h1 h2)
theorem lb_296 : LowerBin m_296 s_296 g_296 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_296 sub_296 gl_296 rc_296 nc_296
def m_268 : Nat := packedNum_101
def s_268 : List Nat := [packedNum_26, packedNum_99, packedNum_95]
def g_268 : Nat := packedNum_102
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
def m_382 : Nat := packedNum_103
def s_382 : List Nat := [packedNum_101, packedNum_25, packedNum_98, packedNum_94]
def g_382 : Nat := packedNum_104
def bds_382 : List (Nat × List Nat × Nat × Nat) := [(m_318, s_318, 4, g_318), (m_296, s_296, 4, g_296), (m_281, s_281, 4, g_281), (m_268, s_268, 4, g_268)]
theorem kn_382 : KnownBin bds_382 := by
  intro b hb; simp only [bds_382, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_318
  · exact lb_296
  · exact lb_281
  · exact lb_268
theorem sub_382 : ∀ b ∈ bds_382, m_382 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_382, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_382 : ∀ b ∈ bds_382, canon b.1 g_382 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_382, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_382 : Nat → Nat × Nat := unpackForestF packedNum_105 5 10
set_option maxRecDepth 10000 in
def l_382 : Nat → Nat → Option Nat := unpackLinksF packedNum_106 packedNum_107 11 4 10 6 5
set_option maxHeartbeats 0 in
theorem rc_382 : dagCheckRootsF m_382 g_382 bds_382 (dagRefF 43 (dagTraceF m_382 s_382 6 f_382) l_382 0) s_382 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_382_0 : treeBlockF 0 32 (dagCheckNodeF m_382 g_382 bds_382 43 (dagTraceF m_382 s_382 6 f_382) l_382) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_382_1 : treeBlockF 32 43 (dagCheckNodeF m_382 g_382 bds_382 43 (dagTraceF m_382 s_382 6 f_382) l_382) = true := by decide +kernel
theorem nj_382_1 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_382 g_382 bds_382 43 (dagTraceF m_382 s_382 6 f_382) l_382) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_382_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_382_1 h1 h2)
theorem nc_382 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_382 g_382 bds_382 43 (dagTraceF m_382 s_382 6 f_382) l_382) k = true := nj_382_1
theorem lb_382 : LowerBin m_382 s_382 g_382 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_382 sub_382 gl_382 rc_382 nc_382
def m_408 : Nat := packedNum_5
def s_408 : List Nat := [packedNum_108, packedNum_109, packedNum_30, packedNum_110, packedNum_111]
def g_408 : Nat := packedNum_112
def bds_408 : List (Nat × List Nat × Nat × Nat) := [(m_382, s_382, 7, g_382)]
theorem kn_408 : KnownBin bds_408 := by
  intro b hb; simp only [bds_408, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_382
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
def m_400 : Nat := packedNum_1
def s_400 : List Nat := [packedNum_113, packedNum_45, packedNum_114, packedNum_115, 0xcccccccc]
def g_400 : Nat := packedNum_116
def bds_400 : List (Nat × List Nat × Nat × Nat) := [(m_382, s_382, 7, g_382)]
theorem kn_400 : KnownBin bds_400 := by
  intro b hb; simp only [bds_400, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_382
theorem sub_400 : ∀ b ∈ bds_400, m_400 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_400, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_400 : ∀ b ∈ bds_400, canon b.1 g_400 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_400, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_400 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_400 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_400 : dagCheckRootsF m_400 g_400 bds_400 (dagRefF 0 (dagTraceF m_400 s_400 7 f_400) l_400 0) s_400 7 = true := by decide +kernel
theorem nc_400 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_400 g_400 bds_400 0 (dagTraceF m_400 s_400 7 f_400) l_400) k = true := by omega
theorem lb_400 : LowerBin m_400 s_400 g_400 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_400 sub_400 gl_400 rc_400 nc_400
def m_406 : Nat := packedNum_4
def s_406 : List Nat := [packedNum_117, packedNum_118, packedNum_12, packedNum_119, 0xffff0000]
def g_406 : Nat := packedNum_120
def bds_406 : List (Nat × List Nat × Nat × Nat) := [(m_371, s_371, 6, g_371)]
theorem kn_406 : KnownBin bds_406 := by
  intro b hb; simp only [bds_406, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_371
theorem sub_406 : ∀ b ∈ bds_406, m_406 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_406, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_406 : ∀ b ∈ bds_406, canon b.1 g_406 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_406, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_406 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_406 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_406 : dagCheckRootsF m_406 g_406 bds_406 (dagRefF 0 (dagTraceF m_406 s_406 6 f_406) l_406 0) s_406 6 = true := by decide +kernel
theorem nc_406 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_406 g_406 bds_406 0 (dagTraceF m_406 s_406 6 f_406) l_406) k = true := by omega
theorem lb_406 : LowerBin m_406 s_406 g_406 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_406 sub_406 gl_406 rc_406 nc_406
def m_404 : Nat := packedNum_3
def s_404 : List Nat := [packedNum_121, packedNum_122, packedNum_20, packedNum_123, 0xff00ff00]
def g_404 : Nat := packedNum_124
def bds_404 : List (Nat × List Nat × Nat × Nat) := [(m_359, s_359, 6, g_359)]
theorem kn_404 : KnownBin bds_404 := by
  intro b hb; simp only [bds_404, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_359
theorem sub_404 : ∀ b ∈ bds_404, m_404 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_404, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_404 : ∀ b ∈ bds_404, canon b.1 g_404 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_404, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_404 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_404 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_404 : dagCheckRootsF m_404 g_404 bds_404 (dagRefF 0 (dagTraceF m_404 s_404 6 f_404) l_404 0) s_404 6 = true := by decide +kernel
theorem nc_404 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_404 g_404 bds_404 0 (dagTraceF m_404 s_404 6 f_404) l_404) k = true := by omega
theorem lb_404 : LowerBin m_404 s_404 g_404 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_404 sub_404 gl_404 rc_404 nc_404
def m_402 : Nat := packedNum_2
def s_402 : List Nat := [packedNum_125, packedNum_126, packedNum_127, packedNum_128, 0xf0f0f0f0]
def g_402 : Nat := packedNum_129
def bds_402 : List (Nat × List Nat × Nat × Nat) := [(m_388, s_388, 6, g_388)]
theorem kn_402 : KnownBin bds_402 := by
  intro b hb; simp only [bds_402, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_388
theorem sub_402 : ∀ b ∈ bds_402, m_402 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_402, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_402 : ∀ b ∈ bds_402, canon b.1 g_402 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_402, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_402 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_402 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_402 : dagCheckRootsF m_402 g_402 bds_402 (dagRefF 0 (dagTraceF m_402 s_402 6 f_402) l_402 0) s_402 6 = true := by decide +kernel
theorem nc_402 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_402 g_402 bds_402 0 (dagTraceF m_402 s_402 6 f_402) l_402) k = true := by omega
theorem lb_402 : LowerBin m_402 s_402 g_402 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_402 sub_402 gl_402 rc_402 nc_402
def m_395 : Nat := packedNum_111
def s_395 : List Nat := [packedNum_130, packedNum_131, packedNum_34, packedNum_132]
def g_395 : Nat := packedNum_133
def bds_395 : List (Nat × List Nat × Nat × Nat) := [(m_318, s_318, 4, g_318)]
theorem kn_395 : KnownBin bds_395 := by
  intro b hb; simp only [bds_395, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_318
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
def m_368 : Nat := packedNum_115
def s_368 : List Nat := [packedNum_134, packedNum_48, packedNum_135, 0xcccc]
def g_368 : Nat := packedNum_136
def bds_368 : List (Nat × List Nat × Nat × Nat) := [(m_322, s_322, 4, g_322)]
theorem kn_368 : KnownBin bds_368 := by
  intro b hb; simp only [bds_368, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_322
theorem sub_368 : ∀ b ∈ bds_368, m_368 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_368, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_368 : ∀ b ∈ bds_368, canon b.1 g_368 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_368, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_368 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_368 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_368 : dagCheckRootsF m_368 g_368 bds_368 (dagRefF 0 (dagTraceF m_368 s_368 3 f_368) l_368 0) s_368 3 = true := by decide +kernel
theorem nc_368 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_368 g_368 bds_368 0 (dagTraceF m_368 s_368 3 f_368) l_368) k = true := by omega
theorem lb_368 : LowerBin m_368 s_368 g_368 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_368 sub_368 gl_368 rc_368 nc_368
def m_376 : Nat := packedNum_123
def s_376 : List Nat := [packedNum_137, packedNum_138, packedNum_23, 0xff00]
def g_376 : Nat := packedNum_139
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
def m_372 : Nat := packedNum_128
def s_372 : List Nat := [packedNum_140, packedNum_141, packedNum_142, 0xf0f0]
def g_372 : Nat := packedNum_143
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
def m_407 : Nat := packedNum_10
def s_407 : List Nat := [packedNum_144, packedNum_145, packedNum_56, packedNum_146, 0xffff]
def g_407 : Nat := packedNum_147
def bds_407 : List (Nat × List Nat × Nat × Nat) := [(m_397, s_397, 5, g_397), (m_395, s_395, 5, g_395), (m_368, s_368, 4, g_368), (m_376, s_376, 4, g_376), (m_372, s_372, 4, g_372), (m_318, s_318, 4, g_318)]
theorem kn_407 : KnownBin bds_407 := by
  intro b hb; simp only [bds_407, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_397
  · exact lb_395
  · exact lb_368
  · exact lb_376
  · exact lb_372
  · exact lb_318
theorem sub_407 : ∀ b ∈ bds_407, m_407 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_407, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_407 : ∀ b ∈ bds_407, canon b.1 g_407 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_407, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_407 : Nat → Nat × Nat := unpackForestF packedNum_148 3 10
set_option maxRecDepth 10000 in
def l_407 : Nat → Nat → Option Nat := unpackLinksF packedNum_149 packedNum_150 7 3 10 3 4
set_option maxHeartbeats 0 in
theorem rc_407 : dagCheckRootsF m_407 g_407 bds_407 (dagRefF 8 (dagTraceF m_407 s_407 6 f_407) l_407 0) s_407 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_407_0 : treeBlockF 0 8 (dagCheckNodeF m_407 g_407 bds_407 8 (dagTraceF m_407 s_407 6 f_407) l_407) = true := by decide +kernel
theorem nc_407 : ∀ k, 0 ≤ k → k < 8 → (dagCheckNodeF m_407 g_407 bds_407 8 (dagTraceF m_407 s_407 6 f_407) l_407) k = true := (fun _ h1 h2 => treeBlockF_at nb_407_0 h1 h2)
theorem lb_407 : LowerBin m_407 s_407 g_407 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_407 sub_407 gl_407 rc_407 nc_407
def m_391 : Nat := packedNum_110
def s_391 : List Nat := [packedNum_151, packedNum_152, packedNum_33, packedNum_132]
def g_391 : Nat := packedNum_153
def bds_391 : List (Nat × List Nat × Nat × Nat) := [(m_296, s_296, 4, g_296)]
theorem kn_391 : KnownBin bds_391 := by
  intro b hb; simp only [bds_391, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_296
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
def m_356 : Nat := packedNum_114
def s_356 : List Nat := [packedNum_154, packedNum_47, packedNum_135, 0xcc00cc]
def g_356 : Nat := packedNum_155
def bds_356 : List (Nat × List Nat × Nat × Nat) := [(m_300, s_300, 4, g_300)]
theorem kn_356 : KnownBin bds_356 := by
  intro b hb; simp only [bds_356, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_300
theorem sub_356 : ∀ b ∈ bds_356, m_356 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_356, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_356 : ∀ b ∈ bds_356, canon b.1 g_356 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_356, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_356 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_356 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_356 : dagCheckRootsF m_356 g_356 bds_356 (dagRefF 0 (dagTraceF m_356 s_356 3 f_356) l_356 0) s_356 3 = true := by decide +kernel
theorem nc_356 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_356 g_356 bds_356 0 (dagTraceF m_356 s_356 3 f_356) l_356) k = true := by omega
theorem lb_356 : LowerBin m_356 s_356 g_356 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_356 sub_356 gl_356 rc_356 nc_356
def m_375 : Nat := packedNum_119
def s_375 : List Nat := [packedNum_156, packedNum_157, packedNum_15, 0xff0000]
def g_375 : Nat := packedNum_158
def bds_375 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_375 : KnownBin bds_375 := by intro b hb; simp [bds_375] at hb
theorem sub_375 : ∀ b ∈ bds_375, m_375 &&& b.1 = b.1 := by intro b hb; simp [bds_375] at hb
theorem gl_375 : ∀ b ∈ bds_375, canon b.1 g_375 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_375] at hb
set_option maxRecDepth 10000 in
def f_375 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_375 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_375 : dagCheckRootsF m_375 g_375 bds_375 (dagRefF 1 (dagTraceF m_375 s_375 3 f_375) l_375 0) s_375 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_375_0 : treeBlockF 0 1 (dagCheckNodeF m_375 g_375 bds_375 1 (dagTraceF m_375 s_375 3 f_375) l_375) = true := by decide +kernel
theorem nc_375 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_375 g_375 bds_375 1 (dagTraceF m_375 s_375 3 f_375) l_375) k = true := (fun _ h1 h2 => treeBlockF_at nb_375_0 h1 h2)
theorem lb_375 : LowerBin m_375 s_375 g_375 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_375 sub_375 gl_375 rc_375 nc_375
def m_360 : Nat := packedNum_127
def s_360 : List Nat := [packedNum_159, packedNum_160, packedNum_142, 0xf000f0]
def g_360 : Nat := packedNum_161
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
def m_405 : Nat := packedNum_9
def s_405 : List Nat := [packedNum_162, packedNum_163, packedNum_55, packedNum_146, 0xff00ff]
def g_405 : Nat := packedNum_164
def bds_405 : List (Nat × List Nat × Nat × Nat) := [(m_393, s_393, 5, g_393), (m_391, s_391, 5, g_391), (m_356, s_356, 4, g_356), (m_375, s_375, 4, g_375), (m_360, s_360, 4, g_360), (m_296, s_296, 4, g_296)]
theorem kn_405 : KnownBin bds_405 := by
  intro b hb; simp only [bds_405, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_393
  · exact lb_391
  · exact lb_356
  · exact lb_375
  · exact lb_360
  · exact lb_296
theorem sub_405 : ∀ b ∈ bds_405, m_405 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_405, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_405 : ∀ b ∈ bds_405, canon b.1 g_405 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_405, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_405 : Nat → Nat × Nat := unpackForestF packedNum_148 3 10
set_option maxRecDepth 10000 in
def l_405 : Nat → Nat → Option Nat := unpackLinksF packedNum_149 packedNum_150 7 3 10 3 4
set_option maxHeartbeats 0 in
theorem rc_405 : dagCheckRootsF m_405 g_405 bds_405 (dagRefF 8 (dagTraceF m_405 s_405 6 f_405) l_405 0) s_405 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_405_0 : treeBlockF 0 8 (dagCheckNodeF m_405 g_405 bds_405 8 (dagTraceF m_405 s_405 6 f_405) l_405) = true := by decide +kernel
theorem nc_405 : ∀ k, 0 ≤ k → k < 8 → (dagCheckNodeF m_405 g_405 bds_405 8 (dagTraceF m_405 s_405 6 f_405) l_405) k = true := (fun _ h1 h2 => treeBlockF_at nb_405_0 h1 h2)
theorem lb_405 : LowerBin m_405 s_405 g_405 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_405 sub_405 gl_405 rc_405 nc_405
def m_341 : Nat := packedNum_165
def s_341 : List Nat := [packedNum_36, packedNum_166, packedNum_167, 0x22222222]
def g_341 : Nat := packedNum_168
def bds_341 : List (Nat × List Nat × Nat × Nat) := [(m_207, s_207, 4, g_207)]
theorem kn_341 : KnownBin bds_341 := by
  intro b hb; simp only [bds_341, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_207
theorem sub_341 : ∀ b ∈ bds_341, m_341 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_341, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_341 : ∀ b ∈ bds_341, canon b.1 g_341 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_341, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_341 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_341 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_341 : dagCheckRootsF m_341 g_341 bds_341 (dagRefF 0 (dagTraceF m_341 s_341 4 f_341) l_341 0) s_341 4 = true := by decide +kernel
theorem nc_341 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_341 g_341 bds_341 0 (dagTraceF m_341 s_341 4 f_341) l_341) k = true := by omega
theorem lb_341 : LowerBin m_341 s_341 g_341 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_341 sub_341 gl_341 rc_341 nc_341
def m_401 : Nat := packedNum_7
def s_401 : List Nat := [packedNum_169, packedNum_40, packedNum_163, packedNum_145, 0x33333333]
def g_401 : Nat := packedNum_170
def bds_401 : List (Nat × List Nat × Nat × Nat) := [(m_341, s_341, 5, g_341)]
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
theorem rc_401 : dagCheckRootsF m_401 g_401 bds_401 (dagRefF 0 (dagTraceF m_401 s_401 5 f_401) l_401 0) s_401 5 = true := by decide +kernel
theorem nc_401 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_401 g_401 bds_401 0 (dagTraceF m_401 s_401 5 f_401) l_401) k = true := by omega
theorem lb_401 : LowerBin m_401 s_401 g_401 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_401 sub_401 gl_401 rc_401 nc_401
def m_379 : Nat := packedNum_108
def s_379 : List Nat := [packedNum_171, packedNum_31, packedNum_151, packedNum_130]
def g_379 : Nat := packedNum_172
def bds_379 : List (Nat × List Nat × Nat × Nat) := [(m_268, s_268, 4, g_268)]
theorem kn_379 : KnownBin bds_379 := by
  intro b hb; simp only [bds_379, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_268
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
def m_399 : Nat := packedNum_6
def s_399 : List Nat := [packedNum_169, packedNum_54, packedNum_162, packedNum_144, 0x55555555]
def g_399 : Nat := packedNum_173
def bds_399 : List (Nat × List Nat × Nat × Nat) := [(m_379, s_379, 5, g_379)]
theorem kn_399 : KnownBin bds_399 := by
  intro b hb; simp only [bds_399, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_379
theorem sub_399 : ∀ b ∈ bds_399, m_399 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_399, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_399 : ∀ b ∈ bds_399, canon b.1 g_399 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_399, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_399 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_399 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_399 : dagCheckRootsF m_399 g_399 bds_399 (dagRefF 0 (dagTraceF m_399 s_399 5 f_399) l_399 0) s_399 5 = true := by decide +kernel
theorem nc_399 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_399 g_399 bds_399 0 (dagTraceF m_399 s_399 5 f_399) l_399) k = true := by omega
theorem lb_399 : LowerBin m_399 s_399 g_399 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_399 sub_399 gl_399 rc_399 nc_399
def m_398 : Nat := packedNum_0
def s_398 : List Nat := [packedNum_165, packedNum_50, packedNum_174, packedNum_175, 0xaaaaaaaa]
def g_398 : Nat := packedNum_176
def bds_398 : List (Nat × List Nat × Nat × Nat) := [(m_380, s_380, 5, g_380)]
theorem kn_398 : KnownBin bds_398 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_380
theorem sub_398 : ∀ b ∈ bds_398, m_398 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_398 : ∀ b ∈ bds_398, canon b.1 g_398 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_398, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_398 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_398 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_398 : dagCheckRootsF m_398 g_398 bds_398 (dagRefF 0 (dagTraceF m_398 s_398 5 f_398) l_398 0) s_398 5 = true := by decide +kernel
theorem nc_398 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_398 g_398 bds_398 0 (dagTraceF m_398 s_398 5 f_398) l_398) k = true := by omega
theorem lb_398 : LowerBin m_398 s_398 g_398 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_398 sub_398 gl_398 rc_398 nc_398
def m_340 : Nat := packedNum_113
def s_340 : List Nat := [packedNum_46, packedNum_154, packedNum_134, 0x44444444]
def g_340 : Nat := packedNum_177
def bds_340 : List (Nat × List Nat × Nat × Nat) := [(m_268, s_268, 4, g_268)]
theorem kn_340 : KnownBin bds_340 := by
  intro b hb; simp only [bds_340, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_268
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
def m_410 : Nat := packedNum_178
def s_410 : List Nat := [packedNum_6, packedNum_7, packedNum_8, packedNum_9, packedNum_10, 0xffffffff]
def g_410 : Nat := packedNum_179
def bds_410 : List (Nat × List Nat × Nat × Nat) := [(m_403, s_403, 9, g_403), (m_409, s_409, 9, g_409), (m_408, s_408, 8, g_408), (m_400, s_400, 8, g_400), (m_406, s_406, 7, g_406), (m_404, s_404, 7, g_404), (m_402, s_402, 7, g_402), (m_407, s_407, 7, g_407), (m_405, s_405, 7, g_405), (m_382, s_382, 7, g_382), (m_401, s_401, 6, g_401), (m_399, s_399, 6, g_399), (m_398, s_398, 6, g_398), (m_340, s_340, 5, g_340), (m_341, s_341, 5, g_341), (m_376, s_376, 4, g_376), (m_375, s_375, 4, g_375)]
theorem kn_410 : KnownBin bds_410 := by
  intro b hb; simp only [bds_410, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_403
  · exact lb_409
  · exact lb_408
  · exact lb_400
  · exact lb_406
  · exact lb_404
  · exact lb_402
  · exact lb_407
  · exact lb_405
  · exact lb_382
  · exact lb_401
  · exact lb_399
  · exact lb_398
  · exact lb_340
  · exact lb_341
  · exact lb_376
  · exact lb_375
theorem sub_410 : ∀ b ∈ bds_410, m_410 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_410, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_410 : ∀ b ∈ bds_410, canon b.1 g_410 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_410, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_410 : Nat → Nat × Nat := unpackForestF packedNum_182 8 11
set_option maxRecDepth 10000 in
def l_410 : Nat → Nat → Option Nat := unpackLinksF packedNum_183 packedNum_187 13 5 11 8 6
set_option maxHeartbeats 0 in
theorem rc_410 : dagCheckRootsF m_410 g_410 bds_410 (dagRefF 147 (dagTraceF m_410 s_410 10 f_410) l_410 0) s_410 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_0 : treeBlockF 0 32 (dagCheckNodeF m_410 g_410 bds_410 147 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_1 : treeBlockF 32 64 (dagCheckNodeF m_410 g_410 bds_410 147 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_2 : treeBlockF 64 96 (dagCheckNodeF m_410 g_410 bds_410 147 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_3 : treeBlockF 96 128 (dagCheckNodeF m_410 g_410 bds_410 147 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_4 : treeBlockF 128 147 (dagCheckNodeF m_410 g_410 bds_410 147 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
theorem nj_410_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_410 g_410 bds_410 147 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_410_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_410_1 h1 h2)
theorem nj_410_2 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_410 g_410 bds_410 147 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_1 (fun _ h1 h2 => treeBlockF_at nb_410_2 h1 h2)
theorem nj_410_3 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_410 g_410 bds_410 147 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_2 (fun _ h1 h2 => treeBlockF_at nb_410_3 h1 h2)
theorem nj_410_4 : ∀ k, 0 ≤ k → k < 147 → (dagCheckNodeF m_410 g_410 bds_410 147 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_3 (fun _ h1 h2 => treeBlockF_at nb_410_4 h1 h2)
theorem nc_410 : ∀ k, 0 ≤ k → k < 147 → (dagCheckNodeF m_410 g_410 bds_410 147 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := nj_410_4
theorem lb_410 : LowerBin m_410 s_410 g_410 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_410 sub_410 gl_410 rc_410 nc_410

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_410

def wg : List Gate := [⟨.or, [3, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [15, 16]⟩]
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

end PEqualNP.Outside.L_meta_86309

theorem PEqualNP.Outside.L_meta_86309 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372896 * 2 ^ 32 + 3939027072) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372896 * 2 ^ 32 + 3939027072) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_86309.solve
