import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_86257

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
def packedNum_11 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xeea8c880, 0xeee8eae8])
set_option maxRecDepth 10000 in
def packedNum_12 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc20b800f, 0x7086e109, 0xdc29b852, 0x46106c18, 0x51849b08, 0xa3a146c2, 0x29285230, 0x8d25188c, 0xc391869e, 0xa8f4a1e8, 0x6a453489, 0x1e924d24, 0xc8c5518a, 0xba517462, 0x346a6134, 0x4e269a4d, 0x44048753, 0x319a4243, 0x4c8268e9, 0x13369a51, 0x1d])
set_option maxRecDepth 10000 in
def packedNum_13 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1e00b001, 0xfc1781f0, 0x715f09e0, 0x42e45c0b, 0x5e03b17, 0xbd17a0f, 0x17e2fc1f, 0x10460840, 0x21842184, 0xc418630c, 0x8c118228, 0x1c238461, 0x384708e1, 0x708e11c2, 0xe11c2384, 0x8])
set_option maxRecDepth 10000 in
def packedNum_14 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x417000f, 0xc370827, 0x15371127, 0x1c361a37, 0x25362046, 0x2e362946, 0x3646323a, 0x1c163a4a, 0x41253c46, 0x453d2d35, 0x4f464a46, 0x2016534a, 0x55353c26, 0x594d3545, 0x4e455e35, 0x2415624d, 0x2c354025, 0x6946643d, 0x73466e46, 0x2815774a, 0x34455435, 0x6926784d, 0x72457e35, 0x4825824d, 0x4c455c35, 0x6d25844d, 0x71457d35, 0x8c24894d, 0x8c249034, 0x97489034, 0x9d349a4c, 0x9c348c14, 0x9014a14c, 0xa5349c24, 0xa84ca534, 0xa524])
set_option maxRecDepth 10000 in
def packedNum_15 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4098001f, 0x360205c0, 0x8081f010, 0x20dc0419, 0x3f010760, 0xc0421808, 0x10960211, 0x998084f0, 0x6024dc04, 0x93f0127, 0x51c04a18, 0xf0129602, 0x5a18094, 0x69602d1c, 0x300b4f01, 0x4158082, 0xa30028ae, 0x58102301, 0x60480a5, 0x81e0302c, 0xac0c1501, 0x8305c060, 0xc95c1929, 0x5f064b60, 0xc1c2d032, 0x72ae0e54, 0xaf8395b0, 0x40e9001c, 0x4253078b, 0x96c212b8, 0x3084be10, 0x24ab8495, 0x2be1256c, 0x304b5609, 0x18118282, 0x4570c496, 0x58352406, 0x102ac1c5, 0x22b88256, 0x28228e04, 0x9018120, 0x4510489e, 0x4c1228c2, 0x44d28091, 0x568a26d7, 0x1c0b0341, 0x2c4d058, 0xb2381627, 0x16c5c298, 0xb172a62e, 0x61ab0b95, 0x8ac34d58, 0x28d45a1a, 0x36d746da, 0x1431c0d8, 0x2c88a391, 0x2229e445, 0xca391943, 0x9e4652c8, 0x92141232, 0x852490a2, 0x242429a4, 0x9926130, 0x70d84c95])
set_option maxRecDepth 10000 in
def packedNum_16 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3613b602, 0x521509e, 0x593c2a48, 0x570aca21, 0x82b6a056, 0xb12015d6, 0x8c058980, 0x416b502c, 0x5c900b6b, 0x9272e8b0, 0x1cbc9597, 0x2f49e5e9, 0x52a18a4c, 0xd864d80c, 0x1a93c328, 0xa550d4a2, 0x6c364c06, 0x8e1aa1b3, 0xc04876d5, 0x28203453, 0xe8e0cd05, 0x383b4706, 0x9d1c1fa, 0x74a05694, 0x291fa523, 0x278ba511, 0x83094461, 0xc4d71892, 0x25065278, 0xc1b41a33, 0x726b0e48, 0x92e3a134, 0xa0ee931d, 0x3f95c7f2, 0x9023c1e, 0x4c950812, 0x4a8])
set_option maxRecDepth 10000 in
def packedNum_17 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_15, packedNum_16])
set_option maxRecDepth 10000 in
def packedNum_18 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8c070001, 0x3a11c08c, 0x38fa8782, 0xd0a60429, 0x43a01c84, 0xf84f8274, 0x28044001, 0xf3a2a910, 0x568aac44, 0x61643af9, 0xb68db02d, 0xc0e64701, 0x7703b81d, 0x91dc0ee0, 0xfe47b23b, 0x2c1960c0, 0x3c71a288, 0x3932c906, 0xe8a6c530, 0x55029f4c, 0xe0560aa8, 0xab875c0a, 0x61b30588, 0xda02d016, 0x836a1b40, 0xb705b82d, 0x86e036e1, 0x740ba05c, 0x25d12e81, 0x181844be, 0xcf16327, 0x883441a2, 0x1a20d106, 0x10e88344, 0x3483a40d, 0x60d30698, 0x69834c1a, 0xc3a60d30, 0xd406a034, 0xb505a80, 0xb00d806b, 0x6d0b605, 0x701b80dc, 0xdd16e07, 0x877c5be, 0x1c40e207, 0x40710b88, 0x7983c82e, 0x20e80f38, 0x7483a41d, 0x41d20e90, 0xe917483a, 0x83ac1d60, 0xd60eb075, 0x7583ac1, 0xac1d60eb, 0xeb07583, 0x583ac1d6, 0x1da2eb17, 0xf07783bc, 0x3bc5de0e, 0x20f10788, 0x7883c41e, 0x41e20f10])
set_option maxRecDepth 10000 in
def packedNum_19 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf107883c, 0x83c41e20, 0xe20f1078, 0x7883c41, 0xc41e20f1, 0x3])
set_option maxRecDepth 10000 in
def packedNum_20 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_18, packedNum_19])
set_option maxRecDepth 10000 in
def packedNum_21 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4098001f, 0x360405c0, 0x8201f030, 0xc0dc1419, 0x3f070760, 0xc2421840, 0xb0961411, 0x998604f0, 0x61c4dc34, 0x813f0f27, 0x51c44a18, 0xf1329624, 0x55a18a14, 0x6962cd1c, 0x30c34f17, 0x34158642, 0x2301b8ae, 0x5874230e, 0x1f0483c5, 0x41e1002c, 0xac441508, 0x9205c230, 0xc95c9529, 0x5f274b64, 0xca42d142, 0xb2ae5454, 0xaf9615b2, 0x45c900b4, 0x82532f8b, 0x96cc52b9, 0x3334be64, 0xd4ab9a15, 0x2be6c56c, 0x31c35637, 0x74118e42, 0xa4b2928c, 0x20f22b9d, 0x3e2ac7a9, 0xcab1d85b, 0xae80958f, 0x21238418, 0x80610c0a, 0x47250868, 0xcc025950, 0x52786813, 0xa3231444, 0x6905311c, 0x58372606, 0xfcc41d9, 0x402746a, 0x29aea4a5, 0x8e4e10d, 0x79904b2c, 0x500ccd82, 0x83b2d06e, 0x14dc1f99, 0x4c06896d, 0x89a26838, 0x709e4e13, 0x8d813504, 0x214cf025, 0x3b520b6a, 0xd4ca9a09, 0x56aca856])
set_option maxRecDepth 10000 in
def packedNum_22 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xab2ab455, 0x4af15959, 0xcb45588b, 0xd755daaa, 0x456088b4, 0x5c322c85, 0x286b61b1, 0x5ae9475c, 0xbe53d78a, 0x94760286, 0x3d88a5b0, 0x64282c65, 0x8a4b2945, 0x48ce5359, 0x2e04c680, 0x29319032, 0x3c6a4a8d, 0x1942a2e8, 0xc6c0d61b, 0x2636c6c6, 0x8cc19178, 0x70545f07, 0x9019c323, 0x470278de, 0xc8ae3894, 0xad0e6d41, 0x3aa4074, 0xef181d93, 0xd68786a0, 0x61e9203c, 0x6f094f71, 0x495be127, 0x8ee650df, 0xbc14b752, 0xc91de8a7, 0x517f49ef, 0x1e4acba1, 0x14a90093, 0x36413608, 0x9084f20e, 0x31548528, 0xdb21d304, 0x6896a910, 0x2c124535, 0x68b14112, 0xa46a508c, 0xd20ce30a, 0x3b7006e, 0xce101fc0, 0x8f06f1c0, 0x41fc803b, 0x6ad40c64, 0xc0839710, 0x409e181e, 0x33930572, 0xdd81bb60, 0x707f040e, 0x1bc693a8, 0x32a8fe51, 0x18396d06, 0x55228224, 0xc9628918, 0x60a24b93, 0x6b932942])
set_option maxRecDepth 10000 in
def packedNum_23 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x24d93c9a, 0x3894260a, 0x8549a6b9, 0x52581e4d, 0x9d069301, 0x82a4e054, 0xb13c8c26, 0x501349f6, 0xe55278a2, 0x4ca14b93, 0x28ca8512, 0x50794857, 0x204c054a, 0x13f16299, 0x404ca708, 0x5])
set_option maxRecDepth 10000 in
def packedNum_24 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_21, packedNum_22, packedNum_23])
set_option maxRecDepth 10000 in
def packedNum_25 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff])
set_option maxRecDepth 10000 in
def packedNum_26 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55])
set_option maxRecDepth 10000 in
def packedNum_27 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33])
set_option maxRecDepth 10000 in
def packedNum_28 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf])
set_option maxRecDepth 10000 in
def packedNum_29 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x17])
set_option maxRecDepth 10000 in
def packedNum_30 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0, 0xf0])
set_option maxRecDepth 10000 in
def packedNum_31 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50, 0x50])
set_option maxRecDepth 10000 in
def packedNum_32 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30, 0x30])
set_option maxRecDepth 10000 in
def packedNum_33 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x70, 0x10])
set_option maxRecDepth 10000 in
def packedNum_34 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc, 0xcc])
set_option maxRecDepth 10000 in
def packedNum_35 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44, 0x44])
set_option maxRecDepth 10000 in
def packedNum_36 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc, 0xc])
set_option maxRecDepth 10000 in
def packedNum_37 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4c, 0x4])
set_option maxRecDepth 10000 in
def packedNum_38 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa, 0xaa])
set_option maxRecDepth 10000 in
def packedNum_39 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22, 0x22])
set_option maxRecDepth 10000 in
def packedNum_40 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa, 0xa])
set_option maxRecDepth 10000 in
def packedNum_41 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2a, 0x2])
set_option maxRecDepth 10000 in
def packedNum_42 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff, 0xff])
set_option maxRecDepth 10000 in
def packedNum_43 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55, 0x55])
set_option maxRecDepth 10000 in
def packedNum_44 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33, 0x33])
set_option maxRecDepth 10000 in
def packedNum_45 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf, 0xf])
set_option maxRecDepth 10000 in
def packedNum_46 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x7f, 0x17])
set_option maxRecDepth 10000 in
def packedNum_47 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff])
set_option maxRecDepth 10000 in
def packedNum_48 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_49 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_50 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_51 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1517])
set_option maxRecDepth 10000 in
def packedNum_52 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a, 0xa0a])
set_option maxRecDepth 10000 in
def packedNum_53 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x202, 0x202])
set_option maxRecDepth 10000 in
def packedNum_54 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x20a, 0x2])
set_option maxRecDepth 10000 in
def packedNum_55 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f, 0xf0f])
set_option maxRecDepth 10000 in
def packedNum_56 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x505, 0x505])
set_option maxRecDepth 10000 in
def packedNum_57 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x303, 0x303])
set_option maxRecDepth 10000 in
def packedNum_58 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x70f, 0x507])
set_option maxRecDepth 10000 in
def packedNum_59 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0, 0xf0f0])
set_option maxRecDepth 10000 in
def packedNum_60 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050, 0x5050])
set_option maxRecDepth 10000 in
def packedNum_61 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030, 0x3030])
set_option maxRecDepth 10000 in
def packedNum_62 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3070, 0x1010])
set_option maxRecDepth 10000 in
def packedNum_63 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcccc, 0xcccc])
set_option maxRecDepth 10000 in
def packedNum_64 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4444, 0x4444])
set_option maxRecDepth 10000 in
def packedNum_65 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c, 0xc0c])
set_option maxRecDepth 10000 in
def packedNum_66 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44c, 0x404])
set_option maxRecDepth 10000 in
def packedNum_67 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaaaa, 0xaaaa])
set_option maxRecDepth 10000 in
def packedNum_68 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2222, 0x2222])
set_option maxRecDepth 10000 in
def packedNum_69 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x222a, 0x2])
set_option maxRecDepth 10000 in
def packedNum_70 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff00, 0xff00])
set_option maxRecDepth 10000 in
def packedNum_71 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5500, 0x5500])
set_option maxRecDepth 10000 in
def packedNum_72 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3300, 0x3300])
set_option maxRecDepth 10000 in
def packedNum_73 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf00, 0xf00])
set_option maxRecDepth 10000 in
def packedNum_74 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3700, 0x1500])
set_option maxRecDepth 10000 in
def packedNum_75 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5555, 0x5555])
set_option maxRecDepth 10000 in
def packedNum_76 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3333, 0x3333])
set_option maxRecDepth 10000 in
def packedNum_77 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x377f, 0x1517])
set_option maxRecDepth 10000 in
def packedNum_78 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4118001f, 0x560209c0, 0x8082f010, 0x20dc0419, 0x3f010760, 0xc0421808, 0x10960211, 0x198084f0, 0x6028dc05, 0xa3f0147, 0x91c05218, 0xf0149602, 0x5a180a4, 0x69602d1c, 0x300b4f01, 0x4158082, 0x930028ae, 0x58102301, 0x60580a9, 0x81e03034, 0xac0c1501, 0x8305c060, 0xcd5c19a9, 0x5f066b60, 0x1c2d033, 0x74a60e50, 0x2d83a570, 0x40e97c1d, 0x4353078b, 0xd6c21ab8, 0x3086be10, 0x252b84a5, 0x4be1296c, 0x304b5609, 0x18118282, 0x4570c696, 0x5834a406, 0x104ac1c9, 0x22b88356, 0x48224e04, 0x9028120, 0x49104894, 0x4c1248c2, 0x44ca8092, 0x568a26d7, 0x1c0b0341, 0x82c4e058, 0xb2381646, 0x16c5c298, 0xb174a62e, 0x61ab0ba5, 0x8ac34d58, 0x28d45a1a, 0x36d746da, 0x2431c0d8, 0x2c812390, 0x2049e409, 0xd2391a43, 0x9e4692c8, 0x92241234, 0x89249122, 0x342449a4, 0x991c130, 0x70d84cd5])
set_option maxRecDepth 10000 in
def packedNum_79 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3613a602, 0x521509e, 0x59272a28, 0x51cac979, 0x32b29e56, 0xad2395a4, 0x49e5692c, 0x2161282b, 0x58970b12, 0x9602cad0, 0xa0b63016, 0x2f8b05d5, 0x5aa18a38, 0xd864980c, 0x1a928328, 0xa950d522, 0x6c362c06, 0x8e1aa1b3, 0xc06876d5, 0xa8203453, 0xe8e0cd04, 0x383b4706, 0x5d1c1fa, 0x74a03694, 0x289fa513, 0x250ba911, 0x830a4461, 0xc4d7188a, 0x15065250, 0x41b41233, 0x734b8e69, 0x5223a924, 0xb0ec571d, 0x3e94c7a6, 0x5023c16, 0x4c950812, 0x4a8])
set_option maxRecDepth 10000 in
def packedNum_80 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_78, packedNum_79])
set_option maxRecDepth 10000 in
def packedNum_81 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x8c070001, 0x3a11c08c, 0x38fa8782, 0xd0a60429, 0x43a01c84, 0xf84f8274, 0x28044001, 0xf3a2a910, 0x568aac44, 0x61643af9, 0xb68db02d, 0xc0e64701, 0x7703b81d, 0x81ec0ee4, 0xfe47b23d, 0x2c1960c0, 0x3c71a288, 0x5934c906, 0x20a84738, 0x5502a615, 0xe0560aa8, 0xab875c0a, 0x61b30588, 0xda02d016, 0x836a1b40, 0xb705b82d, 0x86e036e1, 0x740ba05c, 0x25d12e81, 0x181844be, 0xcf16327, 0x883441a2, 0x1a20d106, 0x10e88344, 0x3483a40d, 0x60d30698, 0x69834c1a, 0xc3a60d30, 0xd406a034, 0xb505a80, 0xb00d806b, 0x6d0b605, 0x701b80dc, 0xdd16e07, 0x877c5be, 0x1c40e207, 0x21710388, 0x7905c80e, 0xe0e70730, 0x738b9c1c, 0x83d21e90, 0xeb07583a, 0x83ac1d60, 0xd60eb075, 0x7583ac1, 0xac1d60eb, 0xeb07583, 0x583ac1d6, 0x1da2eb17, 0xf07783bc, 0x3bc5de0e, 0x20f10788, 0x7883c41e, 0x41e20f10])
set_option maxRecDepth 10000 in
def packedNum_82 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf107883c, 0x83c41e20, 0xe20f1078, 0x7883c41, 0xc41e20f1, 0x3])
set_option maxRecDepth 10000 in
def packedNum_83 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_81, packedNum_82])
set_option maxRecDepth 10000 in
def packedNum_84 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4118001f, 0x560409c0, 0x8202f030, 0xc0dc1419, 0x3f070760, 0xc2421840, 0xb0961411, 0x198604f0, 0x61c8dc35, 0x823f0f47, 0x91c45218, 0xf1349624, 0x55a18a24, 0x6962cd1c, 0x30c34f17, 0x34158642, 0x1301b8ae, 0x5874230e, 0x1f0583c9, 0x41e10034, 0xac441508, 0x9205c230, 0xcd5c95a9, 0x5f276b64, 0xa42d143, 0xb4a65450, 0x2d962572, 0x45c97cb5, 0x83532f8b, 0xd6cc5ab9, 0x3336be64, 0xd52b9a25, 0x4be6c96c, 0x31c35637, 0x74118e42, 0xb4b2928c, 0x20f22b9d, 0x3e4ac7a5, 0xd2b1d85b, 0xae80d58f, 0x21138418, 0x80a10c12, 0x47250868, 0xcc025958, 0x52506813, 0x23232444, 0x6909311d, 0x60372606, 0xfcc41d9, 0xa492a06a, 0x29aea023, 0x8e4e10d, 0x79904b2d, 0x500ccd82, 0x83b2e06e, 0x14dc1f99, 0x4c06896d, 0x89c26838, 0x709e8d13, 0x8d823504, 0x214cf025, 0x3b520b6a, 0xd4d29a0a, 0x56aca896])
set_option maxRecDepth 10000 in
def packedNum_85 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xab2ab455, 0x4af15959, 0xcb45588b, 0xd755daaa, 0x456088b4, 0x5c322c85, 0x486b61b1, 0x5aea475c, 0xbe93d792, 0xa4760486, 0x3d8925b0, 0x64482c69, 0x924b2a45, 0x58ce9359, 0x340345c0, 0x28e19032, 0x2c6a6a8d, 0x1942a2e8, 0xc4c0d61b, 0x1636c6c6, 0x8cc19178, 0x70545f05, 0x5019c323, 0x76f094de, 0xc497b812, 0x29ee451d, 0x3ba24373, 0xec92dd52, 0x1287749e, 0x11d0a83c, 0x7a4b8f29, 0x4a03dd68, 0xc0f8581d, 0x3b1507d8, 0xe501fab4, 0x517f8b0e, 0x1f92cbda, 0x16a9008e, 0x36412608, 0x9084a20e, 0x32548548, 0xdb21cb04, 0x6896a910, 0x2c1a4535, 0x68b14112, 0xa469508c, 0xd20ce312, 0x3b7806e, 0xce101fc0, 0x8f06f1c0, 0x41fc803b, 0x6ad40c64, 0xc0839790, 0x405e181e, 0x33930372, 0xdf01bb60, 0x707f040e, 0x9fca1378, 0x31a8ea54, 0x18396d06, 0x95228224, 0x89648918, 0x61224b92, 0x6b932542])
set_option maxRecDepth 10000 in
def packedNum_86 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x24d9289a, 0x38542612, 0x8549a6b9, 0x5258164d, 0x9d049301, 0x82a4e054, 0xb93c9426, 0x501249f4, 0x45728522, 0x58a12614, 0x28d2a51b, 0x50594853, 0xa04c054a, 0x14716298, 0x404ca708, 0x5])
set_option maxRecDepth 10000 in
def packedNum_87 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_84, packedNum_85, packedNum_86])
set_option maxRecDepth 10000 in
def packedNum_88 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550055, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_89 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330033, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_90 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_91 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x57007f, 0x170017])
set_option maxRecDepth 10000 in
def packedNum_92 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050505, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_93 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030303, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_94 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x107070f, 0x1070507])
set_option maxRecDepth 10000 in
def packedNum_95 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xcc00cc, 0xcc00cc])
set_option maxRecDepth 10000 in
def packedNum_96 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440044, 0x440044])
set_option maxRecDepth 10000 in
def packedNum_97 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc000c, 0xc000c])
set_option maxRecDepth 10000 in
def packedNum_98 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44004c, 0x40004])
set_option maxRecDepth 10000 in
def packedNum_99 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xc0c0c0c, 0xc0c0c0c])
set_option maxRecDepth 10000 in
def packedNum_100 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040404, 0x4040404])
set_option maxRecDepth 10000 in
def packedNum_101 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4040c, 0x40404])
set_option maxRecDepth 10000 in
def packedNum_102 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44444444, 0x44444444])
set_option maxRecDepth 10000 in
def packedNum_103 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x44044c, 0x40404])
set_option maxRecDepth 10000 in
def packedNum_104 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_105 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_106 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_107 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0000])
set_option maxRecDepth 10000 in
def packedNum_108 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x170000])
set_option maxRecDepth 10000 in
def packedNum_109 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xffff0000])
set_option maxRecDepth 10000 in
def packedNum_110 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_111 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_112 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_113 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11170000])
set_option maxRecDepth 10000 in
def packedNum_114 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050000])
set_option maxRecDepth 10000 in
def packedNum_115 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030000])
set_option maxRecDepth 10000 in
def packedNum_116 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1070000])
set_option maxRecDepth 10000 in
def packedNum_117 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf0f0f0f])
set_option maxRecDepth 10000 in
def packedNum_118 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x5050505])
set_option maxRecDepth 10000 in
def packedNum_119 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x3030303])
set_option maxRecDepth 10000 in
def packedNum_120 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xf000f])
set_option maxRecDepth 10000 in
def packedNum_121 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x1070507])
set_option maxRecDepth 10000 in
def packedNum_122 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0xff00ff])
set_option maxRecDepth 10000 in
def packedNum_123 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x550055])
set_option maxRecDepth 10000 in
def packedNum_124 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x330033])
set_option maxRecDepth 10000 in
def packedNum_125 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x170017])
set_option maxRecDepth 10000 in
def packedNum_126 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x55555555])
set_option maxRecDepth 10000 in
def packedNum_127 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x33333333])
set_option maxRecDepth 10000 in
def packedNum_128 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x0, 0x11171517])
set_option maxRecDepth 10000 in
def packedNum_129 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x4774301f, 0x874f74b7, 0xd50a3893, 0xe50])
set_option maxRecDepth 10000 in
def packedNum_130 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x874a8601, 0x48912244, 0x24])
set_option maxRecDepth 10000 in
def packedNum_131 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x71d0c01f, 0x4f3d2cb4, 0xa3854e13, 0x22507541])
set_option maxRecDepth 10000 in
def packedNum_132 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xff0000, 0xff0000])
set_option maxRecDepth 10000 in
def packedNum_133 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x550000, 0x550000])
set_option maxRecDepth 10000 in
def packedNum_134 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x330000, 0x330000])
set_option maxRecDepth 10000 in
def packedNum_135 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0000, 0xf0000])
set_option maxRecDepth 10000 in
def packedNum_136 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x570000, 0x170000])
set_option maxRecDepth 10000 in
def packedNum_137 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf0f0000, 0xf0f0000])
set_option maxRecDepth 10000 in
def packedNum_138 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5050000, 0x5050000])
set_option maxRecDepth 10000 in
def packedNum_139 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3030000, 0x3030000])
set_option maxRecDepth 10000 in
def packedNum_140 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1070000, 0x1070000])
set_option maxRecDepth 10000 in
def packedNum_141 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55550000, 0x55550000])
set_option maxRecDepth 10000 in
def packedNum_142 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33330000, 0x33330000])
set_option maxRecDepth 10000 in
def packedNum_143 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11570000, 0x11170000])
set_option maxRecDepth 10000 in
def packedNum_144 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x50505050, 0x50505050])
set_option maxRecDepth 10000 in
def packedNum_145 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x30303030, 0x30303030])
set_option maxRecDepth 10000 in
def packedNum_146 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f0, 0xf000f0])
set_option maxRecDepth 10000 in
def packedNum_147 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x10503070, 0x10101010])
set_option maxRecDepth 10000 in
def packedNum_148 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x55005500, 0x55005500])
set_option maxRecDepth 10000 in
def packedNum_149 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x33003300, 0x33003300])
set_option maxRecDepth 10000 in
def packedNum_150 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xf000f00, 0xf000f00])
set_option maxRecDepth 10000 in
def packedNum_151 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11003700, 0x11001500])
set_option maxRecDepth 10000 in
def packedNum_152 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x22222222, 0x22222222])
set_option maxRecDepth 10000 in
def packedNum_153 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa0a0a0a, 0xa0a0a0a])
set_option maxRecDepth 10000 in
def packedNum_154 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xaa00aa, 0xaa00aa])
set_option maxRecDepth 10000 in
def packedNum_155 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2222a, 0x20002])
set_option maxRecDepth 10000 in
def packedNum_156 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x440444, 0x40404])
set_option maxRecDepth 10000 in
def packedNum_157 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11111111, 0x11111111])
set_option maxRecDepth 10000 in
def packedNum_158 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x11551555, 0x11151515])
set_option maxRecDepth 10000 in
def packedNum_159 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020202, 0x2020202])
set_option maxRecDepth 10000 in
def packedNum_160 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xa000a, 0xa000a])
set_option maxRecDepth 10000 in
def packedNum_161 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2020a, 0x20002])
set_option maxRecDepth 10000 in
def packedNum_162 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500050, 0x500050])
set_option maxRecDepth 10000 in
def packedNum_163 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x300030, 0x300030])
set_option maxRecDepth 10000 in
def packedNum_164 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x500070, 0x100010])
set_option maxRecDepth 10000 in
def packedNum_165 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5000500, 0x5000500])
set_option maxRecDepth 10000 in
def packedNum_166 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x3000300, 0x3000300])
set_option maxRecDepth 10000 in
def packedNum_167 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1000700, 0x1000500])
set_option maxRecDepth 10000 in
def packedNum_168 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x220022, 0x220022])
set_option maxRecDepth 10000 in
def packedNum_169 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x2002a, 0x20002])
set_option maxRecDepth 10000 in
def packedNum_170 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xffffffff, 0xffffffff])
set_option maxRecDepth 10000 in
def packedNum_171 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1157377f, 0x11171517])
set_option maxRecDepth 10000 in
def packedNum_172 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5198003f, 0x960290c0, 0x80a53014, 0x2d0c052d, 0x53016960, 0xc05ad80b, 0x18ae0314, 0x2f80c5b0, 0xe0495806, 0x125a024a, 0x988092f8, 0x7024cc04, 0x9350126, 0x4de049b8, 0x10135a02, 0x516809b, 0x563028c4, 0xac0ab381, 0x2ade055, 0xd3301a4e, 0xc6069b80, 0x1c6b038, 0x89881127, 0x6a044cc0, 0x81137022, 0x48b608da, 0x35824630, 0xe0959c12, 0x292804ad, 0x8f414950, 0x60549c0a, 0x152b82a5, 0x8a60a97c, 0x382c5b05, 0xb5ac16b, 0x2560649c, 0x6c1a2983, 0x68d60d1, 0xab583567, 0xcc0e8e41, 0x83b6e076, 0xd88211c, 0x6a086cc1, 0x821b7043, 0x8ace111a, 0x1c0456f0, 0x2120e824, 0x4b4d0947, 0xd5c25ab0, 0x7096be12, 0x26b584d6, 0x6ac148e4, 0x5855670a, 0x161202ab, 0xa480b290, 0x202d2485, 0xb69216d, 0xeb305c6e, 0xc6189842, 0x8626b0c4, 0x8d8c31b0, 0x5e0c6d61, 0x4322f864, 0xd6921a92])
set_option maxRecDepth 10000 in
def packedNum_173 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb706c660, 0x21c96436, 0x7c660e6b, 0x1a83e338, 0x30f8de1f, 0x3eb307d6, 0xad41f59c, 0x787d6b0f, 0x209d83eb, 0x576104fc, 0xd842bd08, 0x10cf4219, 0x53308a56, 0xde2359c4, 0x927e11a, 0x59d84abb, 0x56134a82, 0x8512509a, 0x48aa28d2, 0x368a45d1, 0xa2b59452, 0xad7d15ad, 0x998592b0, 0x5178aa2c, 0x62b28bc6, 0x8b4315d4, 0x38cc6219, 0x335bc66b, 0x45a1a6ac, 0xbc6eb38d, 0x1c8ac375, 0x4ac0e858, 0xaa3a9507, 0xf2721d4, 0xc9f4793e, 0x721e4fc3, 0x7a390f3, 0xf4aa3e95, 0x320fd761, 0x64099481, 0x2048226c, 0x95891221, 0x62d0904e, 0xba3316c6, 0x6865edc8, 0xb98b4b31, 0x6316cc62, 0x25e324ac, 0x2ccd2b19, 0x356a66ad, 0x1221ab5b, 0x9676950e, 0x222633d6, 0x91c91dab, 0x5b4e8ae9, 0x93dab274, 0x16ac9ed7, 0x2da92535, 0x8acd5149, 0x146e628d, 0x1c591273, 0xe648f2c9, 0x9638b2a4, 0x472ce8e5])
set_option maxRecDepth 10000 in
def packedNum_174 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x1b6a6368, 0xe2989b5b, 0xc51716c4, 0x79c62cb8, 0x738cce71, 0x4a43a848, 0xe0eb9d1d, 0x3b970770, 0x39f1de3e, 0x647a8c8f, 0x1f23a3dc, 0xf4f8f95e, 0xb242c747, 0xd0b5d216, 0xcc5695ad, 0xd2a693e4, 0xc9c6b538, 0x81ad4f27, 0x71531c2, 0x262928b0, 0xac913512, 0xc6cdb6c1, 0x71])
set_option maxRecDepth 10000 in
def packedNum_175 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_172, packedNum_173, packedNum_174])
set_option maxRecDepth 10000 in
def packedNum_176 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x200b4001, 0xad10141d, 0x82c193c4, 0xca4d2694, 0x24dcc2fb, 0xc250753d, 0x572942d4, 0x45f11706, 0x6630984, 0xa6267159, 0x5ae56a89, 0x95c226e1, 0x511d0271, 0x8095dd37, 0x187820c9, 0x288021e, 0x24089022, 0x22608906, 0x82260898, 0xa0e26189, 0x8c0e2e18, 0x28e92362, 0x80918642, 0x52292164, 0xe5a2958a, 0x8a641978, 0xa866a099, 0x9b066c09, 0x9b826e0, 0xe19b826e, 0x7009c026, 0x27209c06, 0x827209c8, 0xe0a7239c, 0xa10a7c49, 0x5a206880, 0x82a50a8a, 0x9e2a7069, 0x2a21a882, 0x6a40a90, 0xa02a61a9, 0xaa02a80a, 0x2aa02a80, 0xc6ab02a8, 0xbc0ae0aa, 0x2c82af1a, 0x2cc0b30, 0x30ecc0b3, 0xb502d21b, 0xb512d40, 0x1b70adc, 0xea0b892e, 0xaf20ba92, 0x8af62bc8, 0x10afe3be, 0xc207080c, 0xc3070a1, 0xc3870e, 0x182c4131, 0x3200c70b, 0x3200c80, 0x803200c8, 0xc807200c, 0xc887220])
set_option maxRecDepth 10000 in
def packedNum_177 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x40c90324, 0x263c9072, 0x7300cb0b, 0x3321cc0, 0xe07342cd, 0xcf033a1c, 0xd0033c2, 0xd00340, 0x422d0074, 0xb460d183, 0x834a2d18, 0x38b4e0d3, 0xd483520d, 0xd503521, 0x40d50354, 0x560d5075, 0x3560d583, 0x83560d58, 0x583560d5, 0xd587560d, 0xd607580, 0xa0d6835a, 0x5c0d6875, 0x35c0d703, 0x35c0d70, 0x7035c0d7, 0xd7835c1d, 0xd7835e0, 0x1d7875e, 0x621d8836, 0x3640d903, 0x7640d90, 0xa03661d9, 0xda03680d, 0xda03680, 0xa0da0768, 0x6a0da836, 0x36c0da87, 0x36c0db0, 0xb036c0db, 0xdb036c0d, 0xdb036c0, 0xc0db036c, 0x6c0db036, 0x36e0db07, 0x836e0db8, 0xb836e0db, 0xd])
set_option maxRecDepth 10000 in
def packedNum_178 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_176, packedNum_177])
set_option maxRecDepth 10000 in
def packedNum_179 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x5198003f, 0x960490c0, 0x82253034, 0xcd0c152d, 0x53076960, 0xc25ad843, 0xb8ae1514, 0x2f8645b0, 0xe1c95836, 0x825a0f4a, 0x988452f8, 0x7134cc24, 0x55350a26, 0x4de2c9b8, 0x10c35a17, 0x3516865b, 0x5631b8c4, 0xac76b38e, 0x1fade3d5, 0x5331024e, 0xc6449b88, 0x1246b238, 0xa9384121, 0x66264c44, 0x8a13513a, 0x8684529b, 0x2d9536a1, 0x65918cae, 0x75672d8d, 0x4a0beb79, 0xd3125460, 0x49211923, 0x4ac66938, 0xd1aa5734, 0x6c97c992, 0x36a19684, 0x6cde2999, 0x39ace711, 0x91e9d56b, 0x9c2a908c, 0x1e2563b4, 0x4d68a12d, 0x53326c45, 0xcfa2d9ec, 0xace7f1a, 0x1ca0d6b4, 0x66e98d09, 0x1b663d4d, 0x8c511b72, 0x14547220, 0xad2d8d24, 0x4d67098c, 0x3233623e, 0x90da91db, 0x46a496dc, 0xbd2eb3a5, 0x4d070995, 0x918a703a, 0x829e8e44, 0x91a531b4, 0xd34b12d, 0x57516aca, 0xd19ad293, 0x8d4a6d7])
set_option maxRecDepth 10000 in
def packedNum_180 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xb5aa5675, 0x22a8c556, 0x22535647, 0x9acb52d9, 0x65069a7e, 0x21ad2bb5, 0x8c495169, 0x5ac56750, 0xb412166b, 0x2335b290, 0x2571240e, 0x5e690ba9, 0x2372fb49, 0x66c35998, 0x9724b1d4, 0x96ce529, 0x63624c28, 0xca134b1a, 0xb696c89a, 0xadaa3534, 0x6cad8561, 0x4369666c, 0x1499db5a, 0xf688bcc3, 0x8236b4c5, 0x8ded11b9, 0x48f23369, 0x7498da92, 0xb49414d6, 0xad55b1b5, 0x6c8ccb2d, 0xd19b6d6e, 0xa25e92c7, 0xb7259264, 0xcd4531a5, 0x556f6b28, 0xda22b364, 0x88ccd315, 0x3534c676, 0xee1199b6, 0x946a718c, 0x58dce37b, 0x775acce9, 0xdeb53b56, 0xadef15ad, 0xf3d27679, 0xf95d9ed3, 0x6767daf4, 0x59ff3d3f, 0x814cd009, 0xeb7c1567, 0xfd009520, 0x42d76844, 0xe9521b3b, 0x4a884ad0, 0x629a544a, 0xc8bb1715, 0x36bac658, 0xaf495a36, 0x7d6d8eac, 0x5f5fabac, 0x6914ad21, 0x4e2ac926, 0x4ad29196])
set_option maxRecDepth 10000 in
def packedNum_181 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0x24225e7b, 0x2b596493, 0xa6696aeb, 0x8a5e2d44, 0x99acf311, 0xdab4d56f, 0xcd3916a6, 0x4bb5a8a4, 0xb59e71b1, 0x5a9eadf3, 0x27e2b4c3, 0x12b14016, 0x2ad1254a, 0xae09528d, 0x8a567c4a, 0x976092d3, 0x58b4c90c, 0x51364726, 0x4e52c9b6, 0xabaa74a4, 0x4a9f1f93, 0xa7ea64fb, 0xca65ad53, 0x9d8b550d, 0x92a54c72, 0xc956956a, 0x3ea65724, 0x695ab2bb, 0x64834b4e, 0x2b932d6a, 0xf4eb189d, 0x2d4d35a8, 0x7595967a, 0x8048af6c, 0x95ac5225, 0x8976a164, 0x61a85984, 0x8cd6919a, 0x141242b5, 0x6cdca65a, 0x34283485, 0x2edda1cd, 0xb98af70d, 0xd2b5d45b, 0xad7897ae, 0x4da32bd4, 0xcd2ef535, 0x5bbf6a77, 0x2ec94603, 0xc2517a8f, 0x9459254b, 0x182912dc, 0xf266b825, 0x4a271a85, 0x4ba25172, 0xda5e125, 0x4c78699b, 0x8e2b56c4, 0x3a906091, 0xa31c68e5, 0xe7920c1, 0xb3497609, 0x22de3c57, 0xbd92d5b2])
set_option maxRecDepth 10000 in
def packedNum_182 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xe5b56ca6, 0x892e7d18, 0x5bcc4a76, 0x32db566a, 0xb699920e, 0xaa65038c, 0x18e0e315, 0x7354c807, 0x8ced525e, 0xca146740, 0x423767c6, 0x49d4890b, 0xd54342d1, 0xa51c6d9a, 0x24ed38f3, 0xc75638ea, 0xd6473488, 0x938d4a41, 0xb5aa9e74, 0xeba39c68, 0x88cf4d38, 0x63d84c75, 0xb3e2a6cb, 0xb6c5b498, 0x2cee451d, 0xdbd17b76, 0xfc64df8c, 0x52380246, 0x4dcae9c2, 0x8c387167, 0x8f9c85c3, 0xa71560e5, 0xcd9f376b, 0x578e78c9, 0xf3a23273, 0xe78c9cb1, 0xabc74c74, 0xd9d0993a, 0x75a7ce94, 0xf19ba93e, 0x64df4a9b, 0x3b23a75c, 0xeae9db59, 0x3e7626ce, 0x9be953ad, 0x4254ee4d, 0x5bb952a7, 0xce74a9df, 0xad3e76a5, 0x4b9d2953, 0xe78456ee, 0xe4d2bc53, 0x356f36b5, 0x2bd13e79, 0xf56b5e0d, 0x52575a7c, 0xa9e8d2bc, 0x7b470da4, 0xcdc36d2a, 0x7cdf4a9e, 0x3dc1c75a, 0x2481e0d0, 0x9479a40f, 0x1ead03e0])
set_option maxRecDepth 10000 in
def packedNum_183 : Nat := (List.foldr (fun w acc => w + acc * 4294967296) 0 [0xca44f66a, 0xd83e9227, 0xcfb4c1f6, 0xf2327e46, 0x1f6953])
set_option maxRecDepth 10000 in
def packedNum_184 : Nat := (List.foldr (fun w acc => w + Nat.shiftLeft acc 2048) 0 [packedNum_179, packedNum_180, packedNum_181, packedNum_182, packedNum_183])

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
  Nat.testBit (4008241896 * 2 ^ 32 + 4004038784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

set_option maxHeartbeats 0 in
theorem targetFn_eq : ∀ x : Fin 6 → Bool, targetFn x =
    Nat.testBit targetTable (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by
  decide +kernel

def m_328 : Nat := 0xf0f0000
def s_328 : List Nat := [0x5050000, 0x3030000, 0xf0000]
def g_328 : Nat := 0x1070000
def bds_328 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_328 : KnownBin bds_328 := by intro b hb; simp [bds_328] at hb
theorem sub_328 : ∀ b ∈ bds_328, m_328 &&& b.1 = b.1 := by intro b hb; simp [bds_328] at hb
theorem gl_328 : ∀ b ∈ bds_328, canon b.1 g_328 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_328] at hb
set_option maxRecDepth 10000 in
def f_328 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_328 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_328 : dagCheckRootsF m_328 g_328 bds_328 (dagRefF 1 (dagTraceF m_328 s_328 3 f_328) l_328 0) s_328 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_328_0 : treeBlockF 0 1 (dagCheckNodeF m_328 g_328 bds_328 1 (dagTraceF m_328 s_328 3 f_328) l_328) = true := by decide +kernel
theorem nc_328 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_328 g_328 bds_328 1 (dagTraceF m_328 s_328 3 f_328) l_328) k = true := (fun _ h1 h2 => treeBlockF_at nb_328_0 h1 h2)
theorem lb_328 : LowerBin m_328 s_328 g_328 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_328 sub_328 gl_328 rc_328 nc_328
def m_305 : Nat := 0xf000f00
def s_305 : List Nat := [0x5000500, 0x3000300, 0xf00]
def g_305 : Nat := 0x1000700
def bds_305 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_305 : KnownBin bds_305 := by intro b hb; simp [bds_305] at hb
theorem sub_305 : ∀ b ∈ bds_305, m_305 &&& b.1 = b.1 := by intro b hb; simp [bds_305] at hb
theorem gl_305 : ∀ b ∈ bds_305, canon b.1 g_305 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_305] at hb
set_option maxRecDepth 10000 in
def f_305 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_305 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_305 : dagCheckRootsF m_305 g_305 bds_305 (dagRefF 1 (dagTraceF m_305 s_305 3 f_305) l_305 0) s_305 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_305_0 : treeBlockF 0 1 (dagCheckNodeF m_305 g_305 bds_305 1 (dagTraceF m_305 s_305 3 f_305) l_305) = true := by decide +kernel
theorem nc_305 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_305 g_305 bds_305 1 (dagTraceF m_305 s_305 3 f_305) l_305) k = true := (fun _ h1 h2 => treeBlockF_at nb_305_0 h1 h2)
theorem lb_305 : LowerBin m_305 s_305 g_305 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_305 sub_305 gl_305 rc_305 nc_305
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
def bds_389 : List (Nat × List Nat × Nat × Nat) := [(m_328, s_328, 4, g_328), (m_305, s_305, 4, g_305), (m_284, s_284, 4, g_284), (m_277, s_277, 4, g_277)]
theorem kn_389 : KnownBin bds_389 := by
  intro b hb; simp only [bds_389, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_328
  · exact lb_305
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
def m_396 : Nat := 0xffff0000
def s_396 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_396 : Nat := 0x11570000
def bds_396 : List (Nat × List Nat × Nat × Nat) := [(m_328, s_328, 4, g_328)]
theorem kn_396 : KnownBin bds_396 := by
  intro b hb; simp only [bds_396, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_328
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
def m_291 : Nat := 0xaa00aa
def s_291 : List Nat := [0x220022, 0xa000a, 0xaa]
def g_291 : Nat := 0x2002a
def bds_291 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_291 : KnownBin bds_291 := by intro b hb; simp [bds_291] at hb
theorem sub_291 : ∀ b ∈ bds_291, m_291 &&& b.1 = b.1 := by intro b hb; simp [bds_291] at hb
theorem gl_291 : ∀ b ∈ bds_291, canon b.1 g_291 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_291] at hb
set_option maxRecDepth 10000 in
def f_291 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_291 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_291 : dagCheckRootsF m_291 g_291 bds_291 (dagRefF 1 (dagTraceF m_291 s_291 3 f_291) l_291 0) s_291 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_291_0 : treeBlockF 0 1 (dagCheckNodeF m_291 g_291 bds_291 1 (dagTraceF m_291 s_291 3 f_291) l_291) = true := by decide +kernel
theorem nc_291 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_291 g_291 bds_291 1 (dagTraceF m_291 s_291 3 f_291) l_291) k = true := (fun _ h1 h2 => treeBlockF_at nb_291_0 h1 h2)
theorem lb_291 : LowerBin m_291 s_291 g_291 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_291 sub_291 gl_291 rc_291 nc_291
def m_393 : Nat := 0xff00ff
def s_393 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_393 : Nat := 0x57007f
def bds_393 : List (Nat × List Nat × Nat × Nat) := [(m_291, s_291, 4, g_291)]
theorem kn_393 : KnownBin bds_393 := by
  intro b hb; simp only [bds_393, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_291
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
def m_392 : Nat := 0xff00ff00
def s_392 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_392 : Nat := 0x11003700
def bds_392 : List (Nat × List Nat × Nat × Nat) := [(m_305, s_305, 4, g_305)]
theorem kn_392 : KnownBin bds_392 := by
  intro b hb; simp only [bds_392, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_305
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
def m_384 : Nat := 0xcccccccc
def s_384 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_384 : Nat := 0x44044c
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
def g_380 : Nat := 0x2222a
def bds_380 : List (Nat × List Nat × Nat × Nat) := [(m_291, s_291, 4, g_291)]
theorem kn_380 : KnownBin bds_380 := by
  intro b hb; simp only [bds_380, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_291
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
def m_388 : Nat := 0xf0f0f0f0
def s_388 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_388 : Nat := 0x10503070
def bds_388 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_388 : KnownBin bds_388 := by intro b hb; simp [bds_388] at hb
theorem sub_388 : ∀ b ∈ bds_388, m_388 &&& b.1 = b.1 := by intro b hb; simp [bds_388] at hb
theorem gl_388 : ∀ b ∈ bds_388, canon b.1 g_388 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_388] at hb
set_option maxRecDepth 10000 in
def f_388 : Nat → Nat × Nat := unpackForestF 0xf 1 4
set_option maxRecDepth 10000 in
def l_388 : Nat → Nat → Option Nat := unpackLinksF 0x9 0xf 2 1 4 1 2
set_option maxHeartbeats 0 in
theorem rc_388 : dagCheckRootsF m_388 g_388 bds_388 (dagRefF 1 (dagTraceF m_388 s_388 3 f_388) l_388 0) s_388 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_388_0 : treeBlockF 0 1 (dagCheckNodeF m_388 g_388 bds_388 1 (dagTraceF m_388 s_388 3 f_388) l_388) = true := by decide +kernel
theorem nc_388 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_388 g_388 bds_388 1 (dagTraceF m_388 s_388 3 f_388) l_388) k = true := (fun _ h1 h2 => treeBlockF_at nb_388_0 h1 h2)
theorem lb_388 : LowerBin m_388 s_388 g_388 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_388 sub_388 gl_388 rc_388 nc_388
def m_409 : Nat := 0xffffffff
def s_409 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_409 : Nat := 0x1157377f
def bds_409 : List (Nat × List Nat × Nat × Nat) := [(m_389, s_389, 7, g_389), (m_397, s_397, 5, g_397), (m_396, s_396, 5, g_396), (m_393, s_393, 5, g_393), (m_392, s_392, 5, g_392), (m_384, s_384, 5, g_384), (m_380, s_380, 5, g_380), (m_388, s_388, 4, g_388), (m_277, s_277, 4, g_277), (m_284, s_284, 4, g_284), (m_291, s_291, 4, g_291), (m_322, s_322, 4, g_322)]
theorem kn_409 : KnownBin bds_409 := by
  intro b hb; simp only [bds_409, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_389
  · exact lb_397
  · exact lb_396
  · exact lb_393
  · exact lb_392
  · exact lb_384
  · exact lb_380
  · exact lb_388
  · exact lb_277
  · exact lb_284
  · exact lb_291
  · exact lb_322
theorem sub_409 : ∀ b ∈ bds_409, m_409 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_409, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_409 : ∀ b ∈ bds_409, canon b.1 g_409 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_409, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_409 : Nat → Nat × Nat := unpackForestF packedNum_17 8 11
set_option maxRecDepth 10000 in
def l_409 : Nat → Nat → Option Nat := unpackLinksF packedNum_20 packedNum_24 13 5 11 8 6
set_option maxHeartbeats 0 in
theorem rc_409 : dagCheckRootsF m_409 g_409 bds_409 (dagRefF 169 (dagTraceF m_409 s_409 8 f_409) l_409 0) s_409 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_0 : treeBlockF 0 32 (dagCheckNodeF m_409 g_409 bds_409 169 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_1 : treeBlockF 32 64 (dagCheckNodeF m_409 g_409 bds_409 169 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_2 : treeBlockF 64 96 (dagCheckNodeF m_409 g_409 bds_409 169 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_3 : treeBlockF 96 128 (dagCheckNodeF m_409 g_409 bds_409 169 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_4 : treeBlockF 128 160 (dagCheckNodeF m_409 g_409 bds_409 169 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_409_5 : treeBlockF 160 169 (dagCheckNodeF m_409 g_409 bds_409 169 (dagTraceF m_409 s_409 8 f_409) l_409) = true := by decide +kernel
theorem nj_409_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_409 g_409 bds_409 169 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_409_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_409_1 h1 h2)
theorem nj_409_2 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_409 g_409 bds_409 169 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := block_join nj_409_1 (fun _ h1 h2 => treeBlockF_at nb_409_2 h1 h2)
theorem nj_409_3 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_409 g_409 bds_409 169 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := block_join nj_409_2 (fun _ h1 h2 => treeBlockF_at nb_409_3 h1 h2)
theorem nj_409_4 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_409 g_409 bds_409 169 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := block_join nj_409_3 (fun _ h1 h2 => treeBlockF_at nb_409_4 h1 h2)
theorem nj_409_5 : ∀ k, 0 ≤ k → k < 169 → (dagCheckNodeF m_409 g_409 bds_409 169 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := block_join nj_409_4 (fun _ h1 h2 => treeBlockF_at nb_409_5 h1 h2)
theorem nc_409 : ∀ k, 0 ≤ k → k < 169 → (dagCheckNodeF m_409 g_409 bds_409 169 (dagTraceF m_409 s_409 8 f_409) l_409) k = true := nj_409_5
theorem lb_409 : LowerBin m_409 s_409 g_409 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_409 sub_409 gl_409 rc_409 nc_409
def m_334 : Nat := packedNum_25
def s_334 : List Nat := [packedNum_26, packedNum_27, packedNum_28]
def g_334 : Nat := packedNum_29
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
def m_265 : Nat := packedNum_30
def s_265 : List Nat := [packedNum_31, packedNum_32, 0xf0]
def g_265 : Nat := packedNum_33
def bds_265 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_265 : KnownBin bds_265 := by intro b hb; simp [bds_265] at hb
theorem sub_265 : ∀ b ∈ bds_265, m_265 &&& b.1 = b.1 := by intro b hb; simp [bds_265] at hb
theorem gl_265 : ∀ b ∈ bds_265, canon b.1 g_265 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_265] at hb
set_option maxRecDepth 10000 in
def f_265 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_265 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_265 : dagCheckRootsF m_265 g_265 bds_265 (dagRefF 1 (dagTraceF m_265 s_265 3 f_265) l_265 0) s_265 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_265_0 : treeBlockF 0 1 (dagCheckNodeF m_265 g_265 bds_265 1 (dagTraceF m_265 s_265 3 f_265) l_265) = true := by decide +kernel
theorem nc_265 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_265 g_265 bds_265 1 (dagTraceF m_265 s_265 3 f_265) l_265) k = true := (fun _ h1 h2 => treeBlockF_at nb_265_0 h1 h2)
theorem lb_265 : LowerBin m_265 s_265 g_265 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_265 sub_265 gl_265 rc_265 nc_265
def m_257 : Nat := packedNum_34
def s_257 : List Nat := [packedNum_35, packedNum_36, 0xcc]
def g_257 : Nat := packedNum_37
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
def m_250 : Nat := packedNum_38
def s_250 : List Nat := [packedNum_39, packedNum_40, 0xaa]
def g_250 : Nat := packedNum_41
def bds_250 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_250 : KnownBin bds_250 := by intro b hb; simp [bds_250] at hb
theorem sub_250 : ∀ b ∈ bds_250, m_250 &&& b.1 = b.1 := by intro b hb; simp [bds_250] at hb
theorem gl_250 : ∀ b ∈ bds_250, canon b.1 g_250 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_250] at hb
set_option maxRecDepth 10000 in
def f_250 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_250 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_250 : dagCheckRootsF m_250 g_250 bds_250 (dagRefF 1 (dagTraceF m_250 s_250 3 f_250) l_250 0) s_250 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_250_0 : treeBlockF 0 1 (dagCheckNodeF m_250 g_250 bds_250 1 (dagTraceF m_250 s_250 3 f_250) l_250) = true := by decide +kernel
theorem nc_250 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_250 g_250 bds_250 1 (dagTraceF m_250 s_250 3 f_250) l_250) k = true := (fun _ h1 h2 => treeBlockF_at nb_250_0 h1 h2)
theorem lb_250 : LowerBin m_250 s_250 g_250 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_250 sub_250 gl_250 rc_250 nc_250
def m_377 : Nat := packedNum_42
def s_377 : List Nat := [packedNum_43, packedNum_44, packedNum_45, 0xff]
def g_377 : Nat := packedNum_46
def bds_377 : List (Nat × List Nat × Nat × Nat) := [(m_334, s_334, 4, g_334), (m_265, s_265, 4, g_265), (m_257, s_257, 4, g_257), (m_250, s_250, 4, g_250)]
theorem kn_377 : KnownBin bds_377 := by
  intro b hb; simp only [bds_377, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_334
  · exact lb_265
  · exact lb_257
  · exact lb_250
theorem sub_377 : ∀ b ∈ bds_377, m_377 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_377, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_377 : ∀ b ∈ bds_377, canon b.1 g_377 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_377, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_377 : Nat → Nat × Nat := unpackForestF packedNum_12 5 10
set_option maxRecDepth 10000 in
def l_377 : Nat → Nat → Option Nat := unpackLinksF packedNum_13 packedNum_14 11 4 10 6 5
set_option maxHeartbeats 0 in
theorem rc_377 : dagCheckRootsF m_377 g_377 bds_377 (dagRefF 43 (dagTraceF m_377 s_377 6 f_377) l_377 0) s_377 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_377_0 : treeBlockF 0 32 (dagCheckNodeF m_377 g_377 bds_377 43 (dagTraceF m_377 s_377 6 f_377) l_377) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_377_1 : treeBlockF 32 43 (dagCheckNodeF m_377 g_377 bds_377 43 (dagTraceF m_377 s_377 6 f_377) l_377) = true := by decide +kernel
theorem nj_377_1 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_377 g_377 bds_377 43 (dagTraceF m_377 s_377 6 f_377) l_377) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_377_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_377_1 h1 h2)
theorem nc_377 : ∀ k, 0 ≤ k → k < 43 → (dagCheckNodeF m_377 g_377 bds_377 43 (dagTraceF m_377 s_377 6 f_377) l_377) k = true := nj_377_1
theorem lb_377 : LowerBin m_377 s_377 g_377 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_377 sub_377 gl_377 rc_377 nc_377
def m_395 : Nat := packedNum_47
def s_395 : List Nat := [packedNum_48, packedNum_49, packedNum_50, packedNum_25]
def g_395 : Nat := packedNum_51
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
def m_236 : Nat := packedNum_52
def s_236 : List Nat := [packedNum_53, packedNum_40, 0xa0a]
def g_236 : Nat := packedNum_54
def bds_236 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_236 : KnownBin bds_236 := by intro b hb; simp [bds_236] at hb
theorem sub_236 : ∀ b ∈ bds_236, m_236 &&& b.1 = b.1 := by intro b hb; simp [bds_236] at hb
theorem gl_236 : ∀ b ∈ bds_236, canon b.1 g_236 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_236] at hb
set_option maxRecDepth 10000 in
def f_236 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_236 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_236 : dagCheckRootsF m_236 g_236 bds_236 (dagRefF 1 (dagTraceF m_236 s_236 3 f_236) l_236 0) s_236 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_236_0 : treeBlockF 0 1 (dagCheckNodeF m_236 g_236 bds_236 1 (dagTraceF m_236 s_236 3 f_236) l_236) = true := by decide +kernel
theorem nc_236 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_236 g_236 bds_236 1 (dagTraceF m_236 s_236 3 f_236) l_236) k = true := (fun _ h1 h2 => treeBlockF_at nb_236_0 h1 h2)
theorem lb_236 : LowerBin m_236 s_236 g_236 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_236 sub_236 gl_236 rc_236 nc_236
def m_373 : Nat := packedNum_55
def s_373 : List Nat := [packedNum_56, packedNum_57, packedNum_45, 0xf0f]
def g_373 : Nat := packedNum_58
def bds_373 : List (Nat × List Nat × Nat × Nat) := [(m_236, s_236, 4, g_236)]
theorem kn_373 : KnownBin bds_373 := by
  intro b hb; simp only [bds_373, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_236
theorem sub_373 : ∀ b ∈ bds_373, m_373 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_373, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_373 : ∀ b ∈ bds_373, canon b.1 g_373 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_373, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_373 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_373 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_373 : dagCheckRootsF m_373 g_373 bds_373 (dagRefF 0 (dagTraceF m_373 s_373 4 f_373) l_373 0) s_373 4 = true := by decide +kernel
theorem nc_373 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_373 g_373 bds_373 0 (dagTraceF m_373 s_373 4 f_373) l_373) k = true := by omega
theorem lb_373 : LowerBin m_373 s_373 g_373 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_373 sub_373 gl_373 rc_373 nc_373
def m_372 : Nat := packedNum_59
def s_372 : List Nat := [packedNum_60, packedNum_61, packedNum_30, 0xf0f0]
def g_372 : Nat := packedNum_62
def bds_372 : List (Nat × List Nat × Nat × Nat) := [(m_265, s_265, 4, g_265)]
theorem kn_372 : KnownBin bds_372 := by
  intro b hb; simp only [bds_372, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_265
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
def m_368 : Nat := packedNum_63
def s_368 : List Nat := [packedNum_64, packedNum_65, packedNum_34, 0xcccc]
def g_368 : Nat := packedNum_66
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
theorem rc_368 : dagCheckRootsF m_368 g_368 bds_368 (dagRefF 0 (dagTraceF m_368 s_368 4 f_368) l_368 0) s_368 4 = true := by decide +kernel
theorem nc_368 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_368 g_368 bds_368 0 (dagTraceF m_368 s_368 4 f_368) l_368) k = true := by omega
theorem lb_368 : LowerBin m_368 s_368 g_368 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_368 sub_368 gl_368 rc_368 nc_368
def m_364 : Nat := packedNum_67
def s_364 : List Nat := [packedNum_68, packedNum_52, packedNum_38, 0xaaaa]
def g_364 : Nat := packedNum_69
def bds_364 : List (Nat × List Nat × Nat × Nat) := [(m_250, s_250, 4, g_250)]
theorem kn_364 : KnownBin bds_364 := by
  intro b hb; simp only [bds_364, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_250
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
def m_376 : Nat := packedNum_70
def s_376 : List Nat := [packedNum_71, packedNum_72, packedNum_73, 0xff00]
def g_376 : Nat := packedNum_74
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
def m_407 : Nat := packedNum_10
def s_407 : List Nat := [packedNum_75, packedNum_76, packedNum_55, packedNum_42, 0xffff]
def g_407 : Nat := packedNum_77
def bds_407 : List (Nat × List Nat × Nat × Nat) := [(m_377, s_377, 7, g_377), (m_397, s_397, 5, g_397), (m_395, s_395, 5, g_395), (m_373, s_373, 5, g_373), (m_372, s_372, 5, g_372), (m_368, s_368, 5, g_368), (m_364, s_364, 5, g_364), (m_376, s_376, 4, g_376), (m_265, s_265, 4, g_265), (m_257, s_257, 4, g_257), (m_250, s_250, 4, g_250), (m_322, s_322, 4, g_322), (m_236, s_236, 4, g_236)]
theorem kn_407 : KnownBin bds_407 := by
  intro b hb; simp only [bds_407, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_377
  · exact lb_397
  · exact lb_395
  · exact lb_373
  · exact lb_372
  · exact lb_368
  · exact lb_364
  · exact lb_376
  · exact lb_265
  · exact lb_257
  · exact lb_250
  · exact lb_322
  · exact lb_236
theorem sub_407 : ∀ b ∈ bds_407, m_407 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_407, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_407 : ∀ b ∈ bds_407, canon b.1 g_407 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_407, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_407 : Nat → Nat × Nat := unpackForestF packedNum_80 8 11
set_option maxRecDepth 10000 in
def l_407 : Nat → Nat → Option Nat := unpackLinksF packedNum_83 packedNum_87 13 5 11 8 6
set_option maxHeartbeats 0 in
theorem rc_407 : dagCheckRootsF m_407 g_407 bds_407 (dagRefF 169 (dagTraceF m_407 s_407 8 f_407) l_407 0) s_407 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_407_0 : treeBlockF 0 32 (dagCheckNodeF m_407 g_407 bds_407 169 (dagTraceF m_407 s_407 8 f_407) l_407) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_407_1 : treeBlockF 32 64 (dagCheckNodeF m_407 g_407 bds_407 169 (dagTraceF m_407 s_407 8 f_407) l_407) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_407_2 : treeBlockF 64 96 (dagCheckNodeF m_407 g_407 bds_407 169 (dagTraceF m_407 s_407 8 f_407) l_407) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_407_3 : treeBlockF 96 128 (dagCheckNodeF m_407 g_407 bds_407 169 (dagTraceF m_407 s_407 8 f_407) l_407) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_407_4 : treeBlockF 128 160 (dagCheckNodeF m_407 g_407 bds_407 169 (dagTraceF m_407 s_407 8 f_407) l_407) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_407_5 : treeBlockF 160 169 (dagCheckNodeF m_407 g_407 bds_407 169 (dagTraceF m_407 s_407 8 f_407) l_407) = true := by decide +kernel
theorem nj_407_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_407 g_407 bds_407 169 (dagTraceF m_407 s_407 8 f_407) l_407) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_407_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_407_1 h1 h2)
theorem nj_407_2 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_407 g_407 bds_407 169 (dagTraceF m_407 s_407 8 f_407) l_407) k = true := block_join nj_407_1 (fun _ h1 h2 => treeBlockF_at nb_407_2 h1 h2)
theorem nj_407_3 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_407 g_407 bds_407 169 (dagTraceF m_407 s_407 8 f_407) l_407) k = true := block_join nj_407_2 (fun _ h1 h2 => treeBlockF_at nb_407_3 h1 h2)
theorem nj_407_4 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_407 g_407 bds_407 169 (dagTraceF m_407 s_407 8 f_407) l_407) k = true := block_join nj_407_3 (fun _ h1 h2 => treeBlockF_at nb_407_4 h1 h2)
theorem nj_407_5 : ∀ k, 0 ≤ k → k < 169 → (dagCheckNodeF m_407 g_407 bds_407 169 (dagTraceF m_407 s_407 8 f_407) l_407) k = true := block_join nj_407_4 (fun _ h1 h2 => treeBlockF_at nb_407_5 h1 h2)
theorem nc_407 : ∀ k, 0 ≤ k → k < 169 → (dagCheckNodeF m_407 g_407 bds_407 169 (dagTraceF m_407 s_407 8 f_407) l_407) k = true := nj_407_5
theorem lb_407 : LowerBin m_407 s_407 g_407 9 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_407 sub_407 gl_407 rc_407 nc_407
def m_405 : Nat := packedNum_9
def s_405 : List Nat := [packedNum_88, packedNum_89, packedNum_90, packedNum_42, 0xff00ff]
def g_405 : Nat := packedNum_91
def bds_405 : List (Nat × List Nat × Nat × Nat) := [(m_377, s_377, 7, g_377)]
theorem kn_405 : KnownBin bds_405 := by
  intro b hb; simp only [bds_405, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_377
theorem sub_405 : ∀ b ∈ bds_405, m_405 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_405, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_405 : ∀ b ∈ bds_405, canon b.1 g_405 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_405, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_405 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_405 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_405 : dagCheckRootsF m_405 g_405 bds_405 (dagRefF 0 (dagTraceF m_405 s_405 7 f_405) l_405 0) s_405 7 = true := by decide +kernel
theorem nc_405 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_405 g_405 bds_405 0 (dagTraceF m_405 s_405 7 f_405) l_405) k = true := by omega
theorem lb_405 : LowerBin m_405 s_405 g_405 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_405 sub_405 gl_405 rc_405 nc_405
def m_403 : Nat := packedNum_8
def s_403 : List Nat := [packedNum_92, packedNum_93, packedNum_90, packedNum_55, 0xf0f0f0f]
def g_403 : Nat := packedNum_94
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
theorem rc_403 : dagCheckRootsF m_403 g_403 bds_403 (dagRefF 0 (dagTraceF m_403 s_403 7 f_403) l_403 0) s_403 7 = true := by decide +kernel
theorem nc_403 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_403 g_403 bds_403 0 (dagTraceF m_403 s_403 7 f_403) l_403) k = true := by omega
theorem lb_403 : LowerBin m_403 s_403 g_403 8 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_403 sub_403 gl_403 rc_403 nc_403
def m_356 : Nat := packedNum_95
def s_356 : List Nat := [packedNum_96, packedNum_97, packedNum_34, 0xcc00cc]
def g_356 : Nat := packedNum_98
def bds_356 : List (Nat × List Nat × Nat × Nat) := [(m_257, s_257, 4, g_257)]
theorem kn_356 : KnownBin bds_356 := by
  intro b hb; simp only [bds_356, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_257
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
def m_348 : Nat := packedNum_99
def s_348 : List Nat := [packedNum_100, packedNum_97, packedNum_65, 0xc0c0c0c]
def g_348 : Nat := packedNum_101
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
theorem rc_348 : dagCheckRootsF m_348 g_348 bds_348 (dagRefF 0 (dagTraceF m_348 s_348 4 f_348) l_348 0) s_348 4 = true := by decide +kernel
theorem nc_348 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_348 g_348 bds_348 0 (dagTraceF m_348 s_348 4 f_348) l_348) k = true := by omega
theorem lb_348 : LowerBin m_348 s_348 g_348 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_348 sub_348 gl_348 rc_348 nc_348
def m_400 : Nat := packedNum_1
def s_400 : List Nat := [packedNum_102, packedNum_99, packedNum_95, packedNum_63, 0xcccccccc]
def g_400 : Nat := packedNum_103
def bds_400 : List (Nat × List Nat × Nat × Nat) := [(m_384, s_384, 5, g_384), (m_368, s_368, 5, g_368), (m_356, s_356, 5, g_356), (m_348, s_348, 5, g_348)]
theorem kn_400 : KnownBin bds_400 := by
  intro b hb; simp only [bds_400, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_384
  · exact lb_368
  · exact lb_356
  · exact lb_348
theorem sub_400 : ∀ b ∈ bds_400, m_400 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_400, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_400 : ∀ b ∈ bds_400, canon b.1 g_400 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_400, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_400 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxRecDepth 10000 in
def l_400 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x1f 2 1 5 1 2
set_option maxHeartbeats 0 in
theorem rc_400 : dagCheckRootsF m_400 g_400 bds_400 (dagRefF 1 (dagTraceF m_400 s_400 6 f_400) l_400 0) s_400 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_400_0 : treeBlockF 0 1 (dagCheckNodeF m_400 g_400 bds_400 1 (dagTraceF m_400 s_400 6 f_400) l_400) = true := by decide +kernel
theorem nc_400 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_400 g_400 bds_400 1 (dagTraceF m_400 s_400 6 f_400) l_400) k = true := (fun _ h1 h2 => treeBlockF_at nb_400_0 h1 h2)
theorem lb_400 : LowerBin m_400 s_400 g_400 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_400 sub_400 gl_400 rc_400 nc_400
def m_332 : Nat := packedNum_104
def s_332 : List Nat := [packedNum_105, packedNum_106, packedNum_107]
def g_332 : Nat := packedNum_108
def bds_332 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_332 : KnownBin bds_332 := by intro b hb; simp [bds_332] at hb
theorem sub_332 : ∀ b ∈ bds_332, m_332 &&& b.1 = b.1 := by intro b hb; simp [bds_332] at hb
theorem gl_332 : ∀ b ∈ bds_332, canon b.1 g_332 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_332] at hb
set_option maxRecDepth 10000 in
def f_332 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_332 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_332 : dagCheckRootsF m_332 g_332 bds_332 (dagRefF 1 (dagTraceF m_332 s_332 3 f_332) l_332 0) s_332 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_332_0 : treeBlockF 0 1 (dagCheckNodeF m_332 g_332 bds_332 1 (dagTraceF m_332 s_332 3 f_332) l_332) = true := by decide +kernel
theorem nc_332 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_332 g_332 bds_332 1 (dagTraceF m_332 s_332 3 f_332) l_332) k = true := (fun _ h1 h2 => treeBlockF_at nb_332_0 h1 h2)
theorem lb_332 : LowerBin m_332 s_332 g_332 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_332 sub_332 gl_332 rc_332 nc_332
def m_394 : Nat := packedNum_109
def s_394 : List Nat := [packedNum_110, packedNum_111, packedNum_112, packedNum_104]
def g_394 : Nat := packedNum_113
def bds_394 : List (Nat × List Nat × Nat × Nat) := [(m_332, s_332, 4, g_332)]
theorem kn_394 : KnownBin bds_394 := by
  intro b hb; simp only [bds_394, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_332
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
def m_324 : Nat := packedNum_112
def s_324 : List Nat := [packedNum_114, packedNum_115, packedNum_107]
def g_324 : Nat := packedNum_116
def bds_324 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_324 : KnownBin bds_324 := by intro b hb; simp [bds_324] at hb
theorem sub_324 : ∀ b ∈ bds_324, m_324 &&& b.1 = b.1 := by intro b hb; simp [bds_324] at hb
theorem gl_324 : ∀ b ∈ bds_324, canon b.1 g_324 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_324] at hb
set_option maxRecDepth 10000 in
def f_324 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxRecDepth 10000 in
def l_324 : Nat → Nat → Option Nat := unpackLinksF 0x9 0x7 2 1 3 1 2
set_option maxHeartbeats 0 in
theorem rc_324 : dagCheckRootsF m_324 g_324 bds_324 (dagRefF 1 (dagTraceF m_324 s_324 3 f_324) l_324 0) s_324 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_324_0 : treeBlockF 0 1 (dagCheckNodeF m_324 g_324 bds_324 1 (dagTraceF m_324 s_324 3 f_324) l_324) = true := by decide +kernel
theorem nc_324 : ∀ k, 0 ≤ k → k < 1 → (dagCheckNodeF m_324 g_324 bds_324 1 (dagTraceF m_324 s_324 3 f_324) l_324) k = true := (fun _ h1 h2 => treeBlockF_at nb_324_0 h1 h2)
theorem lb_324 : LowerBin m_324 s_324 g_324 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_324 sub_324 gl_324 rc_324 nc_324
def m_387 : Nat := packedNum_117
def s_387 : List Nat := [packedNum_118, packedNum_119, packedNum_120, packedNum_50]
def g_387 : Nat := packedNum_121
def bds_387 : List (Nat × List Nat × Nat × Nat) := [(m_324, s_324, 4, g_324)]
theorem kn_387 : KnownBin bds_387 := by
  intro b hb; simp only [bds_387, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_324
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
def m_391 : Nat := packedNum_122
def s_391 : List Nat := [packedNum_123, packedNum_124, packedNum_120, packedNum_25]
def g_391 : Nat := packedNum_125
def bds_391 : List (Nat × List Nat × Nat × Nat) := [(m_334, s_334, 4, g_334)]
theorem kn_391 : KnownBin bds_391 := by
  intro b hb; simp only [bds_391, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_334
theorem sub_391 : ∀ b ∈ bds_391, m_391 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_391, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_391 : ∀ b ∈ bds_391, canon b.1 g_391 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_391, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_391 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_391 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_391 : dagCheckRootsF m_391 g_391 bds_391 (dagRefF 0 (dagTraceF m_391 s_391 3 f_391) l_391 0) s_391 3 = true := by decide +kernel
theorem nc_391 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_391 g_391 bds_391 0 (dagTraceF m_391 s_391 3 f_391) l_391) k = true := by omega
theorem lb_391 : LowerBin m_391 s_391 g_391 4 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_391 sub_391 gl_391 rc_391 nc_391
def m_408 : Nat := packedNum_5
def s_408 : List Nat := [packedNum_126, packedNum_127, packedNum_117, packedNum_122, packedNum_47]
def g_408 : Nat := packedNum_128
def bds_408 : List (Nat × List Nat × Nat × Nat) := [(m_395, s_395, 5, g_395), (m_394, s_394, 5, g_394), (m_387, s_387, 5, g_387), (m_391, s_391, 4, g_391), (m_332, s_332, 4, g_332)]
theorem kn_408 : KnownBin bds_408 := by
  intro b hb; simp only [bds_408, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_395
  · exact lb_394
  · exact lb_387
  · exact lb_391
  · exact lb_332
theorem sub_408 : ∀ b ∈ bds_408, m_408 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_408, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_408 : ∀ b ∈ bds_408, canon b.1 g_408 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_408, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_408 : Nat → Nat × Nat := unpackForestF packedNum_129 2 10
set_option maxRecDepth 10000 in
def l_408 : Nat → Nat → Option Nat := unpackLinksF packedNum_130 packedNum_131 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_408 : dagCheckRootsF m_408 g_408 bds_408 (dagRefF 9 (dagTraceF m_408 s_408 6 f_408) l_408 0) s_408 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_408_0 : treeBlockF 0 9 (dagCheckNodeF m_408 g_408 bds_408 9 (dagTraceF m_408 s_408 6 f_408) l_408) = true := by decide +kernel
theorem nc_408 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_408 g_408 bds_408 9 (dagTraceF m_408 s_408 6 f_408) l_408) k = true := (fun _ h1 h2 => treeBlockF_at nb_408_0 h1 h2)
theorem lb_408 : LowerBin m_408 s_408 g_408 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_408 sub_408 gl_408 rc_408 nc_408
def m_375 : Nat := packedNum_132
def s_375 : List Nat := [packedNum_133, packedNum_134, packedNum_135, 0xff0000]
def g_375 : Nat := packedNum_136
def bds_375 : List (Nat × List Nat × Nat × Nat) := [(m_332, s_332, 4, g_332)]
theorem kn_375 : KnownBin bds_375 := by
  intro b hb; simp only [bds_375, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_332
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
def m_371 : Nat := packedNum_137
def s_371 : List Nat := [packedNum_138, packedNum_139, packedNum_135, 0xf0f0000]
def g_371 : Nat := packedNum_140
def bds_371 : List (Nat × List Nat × Nat × Nat) := [(m_328, s_328, 4, g_328)]
theorem kn_371 : KnownBin bds_371 := by
  intro b hb; simp only [bds_371, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_328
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
def s_406 : List Nat := [packedNum_141, packedNum_142, packedNum_137, packedNum_132, 0xffff0000]
def g_406 : Nat := packedNum_143
def bds_406 : List (Nat × List Nat × Nat × Nat) := [(m_396, s_396, 5, g_396), (m_394, s_394, 5, g_394), (m_375, s_375, 5, g_375), (m_371, s_371, 4, g_371), (m_324, s_324, 4, g_324)]
theorem kn_406 : KnownBin bds_406 := by
  intro b hb; simp only [bds_406, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_396
  · exact lb_394
  · exact lb_375
  · exact lb_371
  · exact lb_324
theorem sub_406 : ∀ b ∈ bds_406, m_406 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_406, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_406 : ∀ b ∈ bds_406, canon b.1 g_406 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_406, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_406 : Nat → Nat × Nat := unpackForestF packedNum_129 2 10
set_option maxRecDepth 10000 in
def l_406 : Nat → Nat → Option Nat := unpackLinksF packedNum_130 packedNum_131 7 3 10 4 4
set_option maxHeartbeats 0 in
theorem rc_406 : dagCheckRootsF m_406 g_406 bds_406 (dagRefF 9 (dagTraceF m_406 s_406 6 f_406) l_406 0) s_406 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_406_0 : treeBlockF 0 9 (dagCheckNodeF m_406 g_406 bds_406 9 (dagTraceF m_406 s_406 6 f_406) l_406) = true := by decide +kernel
theorem nc_406 : ∀ k, 0 ≤ k → k < 9 → (dagCheckNodeF m_406 g_406 bds_406 9 (dagTraceF m_406 s_406 6 f_406) l_406) k = true := (fun _ h1 h2 => treeBlockF_at nb_406_0 h1 h2)
theorem lb_406 : LowerBin m_406 s_406 g_406 7 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_406 sub_406 gl_406 rc_406 nc_406
def m_402 : Nat := packedNum_2
def s_402 : List Nat := [packedNum_144, packedNum_145, packedNum_146, packedNum_59, 0xf0f0f0f0]
def g_402 : Nat := packedNum_147
def bds_402 : List (Nat × List Nat × Nat × Nat) := [(m_372, s_372, 5, g_372)]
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
theorem rc_402 : dagCheckRootsF m_402 g_402 bds_402 (dagRefF 0 (dagTraceF m_402 s_402 5 f_402) l_402 0) s_402 5 = true := by decide +kernel
theorem nc_402 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_402 g_402 bds_402 0 (dagTraceF m_402 s_402 5 f_402) l_402) k = true := by omega
theorem lb_402 : LowerBin m_402 s_402 g_402 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_402 sub_402 gl_402 rc_402 nc_402
def m_404 : Nat := packedNum_3
def s_404 : List Nat := [packedNum_148, packedNum_149, packedNum_150, packedNum_70, 0xff00ff00]
def g_404 : Nat := packedNum_151
def bds_404 : List (Nat × List Nat × Nat × Nat) := [(m_392, s_392, 5, g_392)]
theorem kn_404 : KnownBin bds_404 := by
  intro b hb; simp only [bds_404, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_392
theorem sub_404 : ∀ b ∈ bds_404, m_404 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_404, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_404 : ∀ b ∈ bds_404, canon b.1 g_404 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_404, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_404 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_404 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_404 : dagCheckRootsF m_404 g_404 bds_404 (dagRefF 0 (dagTraceF m_404 s_404 5 f_404) l_404 0) s_404 5 = true := by decide +kernel
theorem nc_404 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_404 g_404 bds_404 0 (dagTraceF m_404 s_404 5 f_404) l_404) k = true := by omega
theorem lb_404 : LowerBin m_404 s_404 g_404 6 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_404 sub_404 gl_404 rc_404 nc_404
def m_398 : Nat := packedNum_0
def s_398 : List Nat := [packedNum_152, packedNum_153, packedNum_154, packedNum_67, 0xaaaaaaaa]
def g_398 : Nat := packedNum_155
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
def m_340 : Nat := packedNum_102
def s_340 : List Nat := [packedNum_100, packedNum_96, packedNum_64, 0x44444444]
def g_340 : Nat := packedNum_156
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
def m_399 : Nat := packedNum_6
def s_399 : List Nat := [packedNum_157, packedNum_92, packedNum_88, packedNum_75, 0x55555555]
def g_399 : Nat := packedNum_158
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
def m_344 : Nat := packedNum_153
def s_344 : List Nat := [packedNum_159, packedNum_160, packedNum_52, 0xa0a0a0a]
def g_344 : Nat := packedNum_161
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
theorem rc_344 : dagCheckRootsF m_344 g_344 bds_344 (dagRefF 0 (dagTraceF m_344 s_344 4 f_344) l_344 0) s_344 4 = true := by decide +kernel
theorem nc_344 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_344 g_344 bds_344 0 (dagTraceF m_344 s_344 4 f_344) l_344) k = true := by omega
theorem lb_344 : LowerBin m_344 s_344 g_344 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_344 sub_344 gl_344 rc_344 nc_344
def m_360 : Nat := packedNum_146
def s_360 : List Nat := [packedNum_162, packedNum_163, packedNum_30, 0xf000f0]
def g_360 : Nat := packedNum_164
def bds_360 : List (Nat × List Nat × Nat × Nat) := [(m_265, s_265, 4, g_265)]
theorem kn_360 : KnownBin bds_360 := by
  intro b hb; simp only [bds_360, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_265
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
def m_359 : Nat := packedNum_150
def s_359 : List Nat := [packedNum_165, packedNum_166, packedNum_73, 0xf000f00]
def g_359 : Nat := packedNum_167
def bds_359 : List (Nat × List Nat × Nat × Nat) := [(m_305, s_305, 4, g_305)]
theorem kn_359 : KnownBin bds_359 := by
  intro b hb; simp only [bds_359, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_305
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
def m_352 : Nat := packedNum_154
def s_352 : List Nat := [packedNum_168, packedNum_160, packedNum_38, 0xaa00aa]
def g_352 : Nat := packedNum_169
def bds_352 : List (Nat × List Nat × Nat × Nat) := [(m_291, s_291, 4, g_291)]
theorem kn_352 : KnownBin bds_352 := by
  intro b hb; simp only [bds_352, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_291
theorem sub_352 : ∀ b ∈ bds_352, m_352 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_352, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
theorem gl_352 : ∀ b ∈ bds_352, canon b.1 g_352 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_352, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl ; decide +kernel
set_option maxRecDepth 10000 in
def f_352 : Nat → Nat × Nat := unpackForestF 0x0 1 1
set_option maxRecDepth 10000 in
def l_352 : Nat → Nat → Option Nat := unpackLinksF 0x0 0x0 1 1 1 1 1
set_option maxHeartbeats 0 in
theorem rc_352 : dagCheckRootsF m_352 g_352 bds_352 (dagRefF 0 (dagTraceF m_352 s_352 4 f_352) l_352 0) s_352 4 = true := by decide +kernel
theorem nc_352 : ∀ k, 0 ≤ k → k < 0 → (dagCheckNodeF m_352 g_352 bds_352 0 (dagTraceF m_352 s_352 4 f_352) l_352) k = true := by omega
theorem lb_352 : LowerBin m_352 s_352 g_352 5 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_352 sub_352 gl_352 rc_352 nc_352
def m_410 : Nat := packedNum_170
def s_410 : List Nat := [packedNum_6, packedNum_7, packedNum_8, packedNum_9, packedNum_10, 0xffffffff]
def g_410 : Nat := packedNum_171
def bds_410 : List (Nat × List Nat × Nat × Nat) := [(m_409, s_409, 9, g_409), (m_407, s_407, 9, g_407), (m_405, s_405, 8, g_405), (m_403, s_403, 8, g_403), (m_400, s_400, 7, g_400), (m_408, s_408, 7, g_408), (m_406, s_406, 7, g_406), (m_402, s_402, 6, g_402), (m_404, s_404, 6, g_404), (m_398, s_398, 6, g_398), (m_399, s_399, 5, g_399), (m_380, s_380, 5, g_380), (m_344, s_344, 5, g_344), (m_364, s_364, 5, g_364), (m_348, s_348, 5, g_348), (m_360, s_360, 5, g_360), (m_359, s_359, 5, g_359), (m_356, s_356, 5, g_356), (m_352, s_352, 5, g_352), (m_340, s_340, 4, g_340)]
theorem kn_410 : KnownBin bds_410 := by
  intro b hb; simp only [bds_410, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_409
  · exact lb_407
  · exact lb_405
  · exact lb_403
  · exact lb_400
  · exact lb_408
  · exact lb_406
  · exact lb_402
  · exact lb_404
  · exact lb_398
  · exact lb_399
  · exact lb_380
  · exact lb_344
  · exact lb_364
  · exact lb_348
  · exact lb_360
  · exact lb_359
  · exact lb_356
  · exact lb_352
  · exact lb_340
theorem sub_410 : ∀ b ∈ bds_410, m_410 &&& b.1 = b.1 := by
  intro b hb; simp only [bds_410, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_410 : ∀ b ∈ bds_410, canon b.1 g_410 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by
  intro b hb; simp only [bds_410, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
set_option maxRecDepth 10000 in
def f_410 : Nat → Nat × Nat := unpackForestF packedNum_175 8 11
set_option maxRecDepth 10000 in
def l_410 : Nat → Nat → Option Nat := unpackLinksF packedNum_178 packedNum_184 14 5 11 8 6
set_option maxHeartbeats 0 in
theorem rc_410 : dagCheckRootsF m_410 g_410 bds_410 (dagRefF 253 (dagTraceF m_410 s_410 10 f_410) l_410 0) s_410 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_0 : treeBlockF 0 32 (dagCheckNodeF m_410 g_410 bds_410 253 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_1 : treeBlockF 32 64 (dagCheckNodeF m_410 g_410 bds_410 253 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_2 : treeBlockF 64 96 (dagCheckNodeF m_410 g_410 bds_410 253 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_3 : treeBlockF 96 128 (dagCheckNodeF m_410 g_410 bds_410 253 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_4 : treeBlockF 128 160 (dagCheckNodeF m_410 g_410 bds_410 253 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_5 : treeBlockF 160 192 (dagCheckNodeF m_410 g_410 bds_410 253 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_6 : treeBlockF 192 224 (dagCheckNodeF m_410 g_410 bds_410 253 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_410_7 : treeBlockF 224 253 (dagCheckNodeF m_410 g_410 bds_410 253 (dagTraceF m_410 s_410 10 f_410) l_410) = true := by decide +kernel
theorem nj_410_1 : ∀ k, 0 ≤ k → k < 64 → (dagCheckNodeF m_410 g_410 bds_410 253 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join (fun _ h1 h2 => treeBlockF_at nb_410_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_410_1 h1 h2)
theorem nj_410_2 : ∀ k, 0 ≤ k → k < 96 → (dagCheckNodeF m_410 g_410 bds_410 253 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_1 (fun _ h1 h2 => treeBlockF_at nb_410_2 h1 h2)
theorem nj_410_3 : ∀ k, 0 ≤ k → k < 128 → (dagCheckNodeF m_410 g_410 bds_410 253 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_2 (fun _ h1 h2 => treeBlockF_at nb_410_3 h1 h2)
theorem nj_410_4 : ∀ k, 0 ≤ k → k < 160 → (dagCheckNodeF m_410 g_410 bds_410 253 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_3 (fun _ h1 h2 => treeBlockF_at nb_410_4 h1 h2)
theorem nj_410_5 : ∀ k, 0 ≤ k → k < 192 → (dagCheckNodeF m_410 g_410 bds_410 253 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_4 (fun _ h1 h2 => treeBlockF_at nb_410_5 h1 h2)
theorem nj_410_6 : ∀ k, 0 ≤ k → k < 224 → (dagCheckNodeF m_410 g_410 bds_410 253 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_5 (fun _ h1 h2 => treeBlockF_at nb_410_6 h1 h2)
theorem nj_410_7 : ∀ k, 0 ≤ k → k < 253 → (dagCheckNodeF m_410 g_410 bds_410 253 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := block_join nj_410_6 (fun _ h1 h2 => treeBlockF_at nb_410_7 h1 h2)
theorem nc_410 : ∀ k, 0 ≤ k → k < 253 → (dagCheckNodeF m_410 g_410 bds_410 253 (dagTraceF m_410 s_410 10 f_410) l_410) k = true := nj_410_7
theorem lb_410 : LowerBin m_410 s_410 g_410 11 :=
  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_410 sub_410 gl_410 rc_410 nc_410

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) 11 := by
  exact lb_410

def wg : List Gate := [⟨.or, [0, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [10, 13]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [5, 15]⟩, ⟨.and, [14, 16]⟩]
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

end PEqualNP.Outside.L_meta_86257

theorem PEqualNP.Outside.L_meta_86257 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241896 * 2 ^ 32 + 4004038784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241896 * 2 ^ 32 + 4004038784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_86257.solve
