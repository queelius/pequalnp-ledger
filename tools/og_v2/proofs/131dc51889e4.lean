import Mathlib

namespace AG25_131d

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def M_ag : List ℕ :=
  [34636833, 35719234, 37884036, 42213640, 50872848,
   69345793, 71581730, 76022852, 83921032, 68227344,
   138938625, 142643714, 151068708, 135413832, 136578192,
   276906113, 285345026, 269748740, 271061032, 272670800,
   553914433, 538452098, 539017476, 541132296, 545392688]

def zP (i : Fin 25) (j : Fin 30) : Prop :=
  (M_ag.getD i.val 0).testBit j.val = false

instance (i : Fin 25) (j : Fin 30) : Decidable (zP i j) := by
  unfold zP; infer_instance

def ptX (p : Fin 25) : ZMod 5 := ((p.val / 5 : ℕ) : ZMod 5)
def ptY (p : Fin 25) : ZMod 5 := ((p.val % 5 : ℕ) : ZMod 5)

def mkPt (x y : ZMod 5) : Fin 25 :=
  ⟨5 * x.val + y.val, by have := x.val_lt; have := y.val_lt; omega⟩

lemma ptXY_mkPt (x y : ZMod 5) : ptX (mkPt x y) = x ∧ ptY (mkPt x y) = y := by
  have hx := x.val_lt; have hy := y.val_lt
  constructor
  · simp only [ptX, mkPt]
    have h1 : (5 * x.val + y.val) / 5 = x.val := by omega
    rw [h1, ZMod.natCast_zmod_val]
  · simp only [ptY, mkPt]
    have h2 : (5 * x.val + y.val) % 5 = y.val := by omega
    rw [h2, ZMod.natCast_zmod_val]

lemma mkPt_ptXY (p : Fin 25) : mkPt (ptX p) (ptY p) = p := by
  apply Fin.ext
  have hp := p.isLt
  have hx : (ptX p).val = p.val / 5 := by simp only [ptX, ZMod.val_natCast]; omega
  have hy : (ptY p).val = p.val % 5 := by simp only [ptY, ZMod.val_natCast]; omega
  simp only [mkPt, hx, hy]; omega

def onLineF (p : Fin 25) (j : Fin 30) : Prop :=
  if j.val < 25 then
    ptY p = ((j.val / 5 : ℕ) : ZMod 5) * ptX p + ((j.val % 5 : ℕ) : ZMod 5)
  else
    ptX p = ((j.val - 25 : ℕ) : ZMod 5)

instance (p : Fin 25) (j : Fin 30) : Decidable (onLineF p j) := by
  unfold onLineF; infer_instance

lemma not_zP_iff_onLineF (p : Fin 25) (j : Fin 30) : ¬ zP p j ↔ onLineF p j := by
  have h : ∀ (p : Fin 25) (j : Fin 30), (decide (¬ zP p j)) = decide (onLineF p j) := by decide
  simpa using congrArg (· = true) (h p j)

def affPt (a b c d x0 y0 : ZMod 5) (p : Fin 25) : Fin 25 :=
  mkPt (x0 + a * ptX p + b * ptY p) (y0 + c * ptX p + d * ptY p)

def affPtInv (a b c d x0 y0 : ZMod 5) (p : Fin 25) : Fin 25 :=
  let det := a * d - b * c
  let dx := ptX p - x0
  let dy := ptY p - y0
  mkPt (det⁻¹ * (d * dx - b * dy)) (det⁻¹ * (-c * dx + a * dy))

lemma affPt_left_inv (a b c d x0 y0 : ZMod 5) (hdet : a * d - b * c ≠ 0) (p : Fin 25) :
    affPtInv a b c d x0 y0 (affPt a b c d x0 y0 p) = p := by
  simp only [affPtInv, affPt]
  have hxy := ptXY_mkPt (x0 + a * ptX p + b * ptY p) (y0 + c * ptX p + d * ptY p)
  rw [hxy.1, hxy.2]
  have h1 : (a * d - b * c)⁻¹ * (d * (x0 + a * ptX p + b * ptY p - x0) - b * (y0 + c * ptX p + d * ptY p - y0)) = ptX p := by
    have : d * (x0 + a * ptX p + b * ptY p - x0) - b * (y0 + c * ptX p + d * ptY p - y0) = (a * d - b * c) * ptX p := by ring
    rw [this, ← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
  have h2 : (a * d - b * c)⁻¹ * (-c * (x0 + a * ptX p + b * ptY p - x0) + a * (y0 + c * ptX p + d * ptY p - y0)) = ptY p := by
    have : -c * (x0 + a * ptX p + b * ptY p - x0) + a * (y0 + c * ptX p + d * ptY p - y0) = (a * d - b * c) * ptY p := by ring
    rw [this, ← mul_assoc, inv_mul_cancel₀ hdet, one_mul]
  rw [h1, h2, mkPt_ptXY]

lemma affPt_right_inv (a b c d x0 y0 : ZMod 5) (hdet : a * d - b * c ≠ 0) (p : Fin 25) :
    affPt a b c d x0 y0 (affPtInv a b c d x0 y0 p) = p := by
  simp only [affPtInv, affPt]
  set det := a * d - b * c
  have hxy := ptXY_mkPt (det⁻¹ * (d * (ptX p - x0) - b * (ptY p - y0))) (det⁻¹ * (-c * (ptX p - x0) + a * (ptY p - y0)))
  rw [hxy.1, hxy.2]
  have h1 : x0 + a * (det⁻¹ * (d * (ptX p - x0) - b * (ptY p - y0))) + b * (det⁻¹ * (-c * (ptX p - x0) + a * (ptY p - y0))) = ptX p := by
    have : a * (det⁻¹ * (d * (ptX p - x0) - b * (ptY p - y0))) + b * (det⁻¹ * (-c * (ptX p - x0) + a * (ptY p - y0))) =
        det⁻¹ * det * (ptX p - x0) := by simp only [det]; ring
    rw [add_assoc, this, inv_mul_cancel₀ hdet, one_mul]; ring
  have h2 : y0 + c * (det⁻¹ * (d * (ptX p - x0) - b * (ptY p - y0))) + d * (det⁻¹ * (-c * (ptX p - x0) + a * (ptY p - y0))) = ptY p := by
    have : c * (det⁻¹ * (d * (ptX p - x0) - b * (ptY p - y0))) + d * (det⁻¹ * (-c * (ptX p - x0) + a * (ptY p - y0))) =
        det⁻¹ * det * (ptY p - y0) := by simp only [det]; ring
    rw [add_assoc, this, inv_mul_cancel₀ hdet, one_mul]; ring
  rw [h1, h2, mkPt_ptXY]

lemma affPtInv_inj (a b c d x0 y0 : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    Function.Injective (affPtInv a b c d x0 y0) := by
  intro p1 p2 heq
  have h1 := affPt_right_inv a b c d x0 y0 hdet p1
  have h2 := affPt_right_inv a b c d x0 y0 hdet p2
  rw [← h1, ← h2, heq]

def mkLineSlope (m k : ZMod 5) : Fin 30 :=
  ⟨5 * m.val + k.val, by have := m.val_lt; have := k.val_lt; omega⟩

def mkLineVert (x : ZMod 5) : Fin 30 :=
  ⟨25 + x.val, by have := x.val_lt; omega⟩

def affLine (a b c d x0 y0 : ZMod 5) (j : Fin 30) : Fin 30 :=
  if j.val < 25 then
    let m : ZMod 5 := ((j.val / 5 : ℕ) : ZMod 5)
    let k : ZMod 5 := ((j.val % 5 : ℕ) : ZMod 5)
    let den := d - m * b
    let numX := m * a - c
    let numC := m * x0 - y0 + k
    if den ≠ 0 then mkLineSlope (numX * den⁻¹) (numC * den⁻¹)
    else mkLineVert (-numC * numX⁻¹)
  else
    let k : ZMod 5 := ((j.val - 25 : ℕ) : ZMod 5)
    if b ≠ 0 then mkLineSlope (-a * b⁻¹) ((k - x0) * b⁻¹)
    else mkLineVert ((k - x0) * a⁻¹)

lemma onLineF_mkLineSlope (p : Fin 25) (m k : ZMod 5) :
    onLineF p (mkLineSlope m k) ↔ ptY p = m * ptX p + k := by
  have hm := m.val_lt; have hk := k.val_lt
  have hlt : (mkLineSlope m k).val < 25 := by simp only [mkLineSlope]; omega
  have hdiv : (mkLineSlope m k).val / 5 = m.val := by simp only [mkLineSlope]; omega
  have hmod : (mkLineSlope m k).val % 5 = k.val := by simp only [mkLineSlope]; omega
  simp only [onLineF, hlt, ↓reduceIte, hdiv, hmod, ZMod.natCast_zmod_val]

lemma onLineF_mkLineVert (p : Fin 25) (x : ZMod 5) :
    onLineF p (mkLineVert x) ↔ ptX p = x := by
  have hx := x.val_lt
  have hnlt : ¬ (mkLineVert x).val < 25 := by simp only [mkLineVert]; omega
  have hsub : (mkLineVert x).val - 25 = x.val := by simp only [mkLineVert]; omega
  simp only [onLineF, hnlt, ↓reduceIte, hsub, ZMod.natCast_zmod_val]

lemma affLine_preserves_onLineF (a b c d x0 y0 : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (p : Fin 25) (j : Fin 30) :
    onLineF (affPt a b c d x0 y0 p) j ↔ onLineF p (affLine a b c d x0 y0 j) := by
  have hxy := ptXY_mkPt (x0 + a * ptX p + b * ptY p) (y0 + c * ptX p + d * ptY p)
  by_cases hlt : j.val < 25
  · conv_lhs => simp only [onLineF, affPt, hlt, ↓reduceIte, hxy.1, hxy.2]
    conv_rhs => simp only [affLine, hlt, ↓reduceIte]
    set m : ZMod 5 := ((j.val / 5 : ℕ) : ZMod 5)
    set k : ZMod 5 := ((j.val % 5 : ℕ) : ZMod 5)
    set den := d - m * b
    set numX := m * a - c
    set numC := m * x0 - y0 + k
    have heq : (y0 + c * ptX p + d * ptY p = m * (x0 + a * ptX p + b * ptY p) + k) ↔
        den * ptY p = numX * ptX p + numC := by
      constructor <;> intro h <;> (simp only [den, numX, numC] at h ⊢; linear_combination h)
    rw [heq]
    split_ifs with hden
    · rw [onLineF_mkLineSlope]
      constructor
      · intro h
        calc ptY p = (den * ptY p) * den⁻¹ := by rw [mul_comm den, mul_assoc, mul_inv_cancel₀ hden, mul_one]
          _ = (numX * ptX p + numC) * den⁻¹ := by rw [h]
          _ = numX * den⁻¹ * ptX p + numC * den⁻¹ := by ring
      · intro h
        rw [h]
        have : den * (numX * den⁻¹ * ptX p + numC * den⁻¹) = (den * den⁻¹) * (numX * ptX p + numC) := by ring
        rw [this, mul_inv_cancel₀ hden, one_mul]
    · rw [onLineF_mkLineVert]
      have hden0 : den = 0 := not_not.mp hden
      have hnumX : numX ≠ 0 := by
        intro h0; apply hdet
        have h1 : d = m * b := sub_eq_zero.mp hden0
        have h2 : c = m * a := (sub_eq_zero.mp h0).symm
        rw [h1, h2]; ring
      rw [hden0, zero_mul]
      constructor
      · intro h
        have h1 : numX * ptX p = -numC := by linear_combination -h
        calc ptX p = (numX * ptX p) * numX⁻¹ := by rw [mul_comm numX, mul_assoc, mul_inv_cancel₀ hnumX, mul_one]
          _ = -numC * numX⁻¹ := by rw [h1]
      · intro h
        rw [h]
        have : numX * (-numC * numX⁻¹) + numC = -(numX * numX⁻¹) * numC + numC := by ring
        rw [this, mul_inv_cancel₀ hnumX]; ring
  · conv_lhs => simp only [onLineF, affPt, hlt, ↓reduceIte, hxy.1, hxy.2]
    conv_rhs => simp only [affLine, hlt, ↓reduceIte]
    set k : ZMod 5 := ((j.val - 25 : ℕ) : ZMod 5)
    split_ifs with hb
    · rw [onLineF_mkLineSlope]
      constructor
      · intro h
        have h1 : b * ptY p = -a * ptX p + (k - x0) := by linear_combination h
        calc ptY p = (b * ptY p) * b⁻¹ := by rw [mul_comm b, mul_assoc, mul_inv_cancel₀ hb, mul_one]
          _ = (-a * ptX p + (k - x0)) * b⁻¹ := by rw [h1]
          _ = -a * b⁻¹ * ptX p + (k - x0) * b⁻¹ := by ring
      · intro h
        rw [h]
        have : b * (-a * b⁻¹ * ptX p + (k - x0) * b⁻¹) = (b * b⁻¹) * (-a * ptX p + (k - x0)) := by ring
        rw [add_assoc, this, mul_inv_cancel₀ hb, one_mul]; ring
    · rw [onLineF_mkLineVert]
      have hb0 : b = 0 := not_not.mp hb
      have ha : a ≠ 0 := by intro h0; apply hdet; rw [h0, hb0]; ring
      rw [hb0, zero_mul, add_zero]
      constructor
      · intro h
        have h1 : a * ptX p = k - x0 := by linear_combination h
        calc ptX p = (a * ptX p) * a⁻¹ := by rw [mul_comm a, mul_assoc, mul_inv_cancel₀ ha, mul_one]
          _ = (k - x0) * a⁻¹ := by rw [h1]
      · intro h
        rw [h]
        have : a * ((k - x0) * a⁻¹) = (a * a⁻¹) * (k - x0) := by ring
        rw [this, mul_inv_cancel₀ ha, one_mul]; ring

lemma affLine_preserves_zP (a b c d x0 y0 : ZMod 5) (hdet : a * d - b * c ≠ 0)
    (p : Fin 25) (j : Fin 30) :
    zP (affPt a b c d x0 y0 p) j ↔ zP p (affLine a b c d x0 y0 j) := by
  have h1 := not_zP_iff_onLineF (affPt a b c d x0 y0 p) j
  have h2 := not_zP_iff_onLineF p (affLine a b c d x0 y0 j)
  have h3 := affLine_preserves_onLineF a b c d x0 y0 hdet p j
  constructor <;> intro h <;> by_contra hc
  · exact (h1.mpr (h3.mpr (h2.mp hc))) h
  · exact (h2.mpr (h3.mp (h1.mp hc))) h

lemma line_ext : ∀ j1 j2 : Fin 30, (∀ p : Fin 25, zP p j1 ↔ zP p j2) → j1 = j2 := by decide

lemma affLine_inj (a b c d x0 y0 : ZMod 5) (hdet : a * d - b * c ≠ 0) :
    Function.Injective (affLine a b c d x0 y0) := by
  intro j1 j2 heq
  apply line_ext
  intro p
  have h1 := affLine_preserves_zP a b c d x0 y0 hdet (affPtInv a b c d x0 y0 p) j1
  have h2 := affLine_preserves_zP a b c d x0 y0 hdet (affPtInv a b c d x0 y0 p) j2
  rw [affPt_right_inv a b c d x0 y0 hdet] at h1 h2
  rw [h1, h2, heq]

lemma noncollinear_det (p0 p1 p2 : Fin 25)
    (hnc : ∀ j : Fin 30, ¬ (¬ zP p0 j ∧ ¬ zP p1 j ∧ ¬ zP p2 j)) :
    (ptX p1 - ptX p0) * (ptY p2 - ptY p0) - (ptX p2 - ptX p0) * (ptY p1 - ptY p0) ≠ 0 := by
  intro hdet
  have hcol : ∃ j : Fin 30, onLineF p0 j ∧ onLineF p1 j ∧ onLineF p2 j := by
    by_cases hx1 : ptX p1 = ptX p0
    · by_cases hy1 : ptY p1 = ptY p0
      · by_cases hx2 : ptX p2 = ptX p0
        · refine ⟨mkLineVert (ptX p0), ?_, ?_, ?_⟩ <;> rw [onLineF_mkLineVert] <;> simp [hx1, hx2]
        · set m := (ptY p2 - ptY p0) * (ptX p2 - ptX p0)⁻¹
          set k := ptY p0 - m * ptX p0
          have hne : ptX p2 - ptX p0 ≠ 0 := sub_ne_zero.mpr hx2
          refine ⟨mkLineSlope m k, ?_, ?_, ?_⟩
          · rw [onLineF_mkLineSlope]; simp [k]
          · rw [onLineF_mkLineSlope, hx1, hy1]; simp [k]
          · rw [onLineF_mkLineSlope]; simp only [k, m]; field_simp [hne]; ring
      · have hx2 : ptX p2 = ptX p0 := by
          have h1 : (ptX p2 - ptX p0) * (ptY p1 - ptY p0) = 0 := by
            rw [hx1, sub_self, zero_mul, zero_sub, neg_eq_zero] at hdet; exact hdet
          rcases mul_eq_zero.mp h1 with h2 | h3
          · exact sub_eq_zero.mp h2
          · exact absurd (sub_eq_zero.mp h3) hy1
        refine ⟨mkLineVert (ptX p0), ?_, ?_, ?_⟩ <;> rw [onLineF_mkLineVert] <;> simp [hx1, hx2]
    · set m := (ptY p1 - ptY p0) * (ptX p1 - ptX p0)⁻¹
      set k := ptY p0 - m * ptX p0
      have hne : ptX p1 - ptX p0 ≠ 0 := sub_ne_zero.mpr hx1
      refine ⟨mkLineSlope m k, ?_, ?_, ?_⟩
      · rw [onLineF_mkLineSlope]; simp [k]
      · rw [onLineF_mkLineSlope]; simp only [k, m]; field_simp [hne]; ring
      · rw [onLineF_mkLineSlope]; simp only [k, m]; field_simp [hne]; linear_combination hdet
  rcases hcol with ⟨j, h0, h1, h2⟩
  exact hnc j ⟨(not_zP_iff_onLineF p0 j).mpr h0, (not_zP_iff_onLineF p1 j).mpr h1, (not_zP_iff_onLineF p2 j).mpr h2⟩

lemma affPt_0_5_1 (p0 p1 p2 : Fin 25) :
    let a := ptX p1 - ptX p0
    let b := ptX p2 - ptX p0
    let c := ptY p1 - ptY p0
    let d := ptY p2 - ptY p0
    affPt a b c d (ptX p0) (ptY p0) 0 = p0 ∧
    affPt a b c d (ptX p0) (ptY p0) 5 = p1 ∧
    affPt a b c d (ptX p0) (ptY p0) 1 = p2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h0x : ptX 0 = 0 := rfl; have h0y : ptY 0 = 0 := rfl
    simp only [affPt, h0x, h0y, mul_zero, add_zero, mkPt_ptXY]
  · have h5x : ptX 5 = 1 := rfl; have h5y : ptY 5 = 0 := rfl
    simp only [affPt, h5x, h5y, mul_one, mul_zero, add_zero, add_sub_cancel, mkPt_ptXY]
  · have h1x : ptX 1 = 0 := rfl; have h1y : ptY 1 = 1 := rfl
    simp only [affPt, h1x, h1y, mul_one, mul_zero, add_zero, add_sub_cancel, mkPt_ptXY]

def ptsOf (j : Fin 30) : Finset (Fin 25) := Finset.univ.filter (fun p => ¬ zP p j)

lemma card_ptsOf : ∀ j : Fin 30, (ptsOf j).card = 5 := by decide
lemma exists_line_through : ∀ p q : Fin 25, p ≠ q → ∃ j : Fin 30, ¬ zP p j ∧ ¬ zP q j := by decide
lemma inter_ptsOf_le_one : ∀ j1 j2 : Fin 30, j1 ≠ j2 → (ptsOf j1 ∩ ptsOf j2).card ≤ 1 := by
  decide +kernel

lemma unique_line_through (p q : Fin 25) (hne : p ≠ q) (j1 j2 : Fin 30)
    (hp1 : ¬ zP p j1) (hq1 : ¬ zP q j1) (hp2 : ¬ zP p j2) (hq2 : ¬ zP q j2) : j1 = j2 := by
  by_contra hj
  have hle := inter_ptsOf_le_one j1 j2 hj
  have hsub : ({p, q} : Finset (Fin 25)) ⊆ ptsOf j1 ∩ ptsOf j2 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [ptsOf, hp1, hq1, hp2, hq2]
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at h2
  omega

lemma exists_noncollinear_with (S : Finset (Fin 25)) (hS : 6 ≤ S.card) (p0 : Fin 25) (hp0 : p0 ∈ S) :
    ∃ p1 ∈ S, ∃ p2 ∈ S, ∀ j : Fin 30, ¬ (¬ zP p0 j ∧ ¬ zP p1 j ∧ ¬ zP p2 j) := by
  have h1ne : (S.erase p0).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Finset.card_erase_of_mem hp0
    rw [hemp, Finset.card_empty] at this
    omega
  rcases h1ne with ⟨p1, hp1e⟩
  rcases Finset.mem_erase.mp hp1e with ⟨hne10, hp1S⟩
  rcases exists_line_through p0 p1 hne10.symm with ⟨j0, h0j0, h1j0⟩
  have hnot_sub : ¬ (S ⊆ ptsOf j0) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [card_ptsOf] at hle
    omega
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨p2, hp2S, hp2not⟩
  have h2j0 : zP p2 j0 := by
    simp only [ptsOf, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp2not
    exact hp2not
  refine ⟨p1, hp1S, p2, hp2S, fun j hj => ?_⟩
  have hj_eq : j = j0 := unique_line_through p0 p1 hne10.symm j j0 hj.1 hj.2.1 h0j0 h1j0
  exact hj.2.2 (hj_eq ▸ h2j0)

-- Fast popcount
def pop5 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3 | 12 => 2 | 13 => 3 | 14 => 3 | 15 => 4
  | 16 => 1 | 17 => 2 | 18 => 2 | 19 => 3 | 20 => 2 | 21 => 3 | 22 => 3 | 23 => 4
  | 24 => 2 | 25 => 3 | 26 => 3 | 27 => 4 | 28 => 3 | 29 => 4 | 30 => 4 | 31 => 5
  | _ => 0

def pop25 (n : ℕ) : ℕ :=
  pop5 (n &&& 31) + pop5 ((n >>> 5) &&& 31) + pop5 ((n >>> 10) &&& 31) +
  pop5 ((n >>> 15) &&& 31) + pop5 ((n >>> 20) &&& 31)

lemma pop5_eq_card : ∀ n : Fin 32, pop5 n.val = (Finset.univ.filter (fun k : Fin 5 => n.val.testBit k.val = true)).card := by
  decide

lemma pop5_shift (n s : ℕ) :
    pop5 ((n >>> s) &&& 31) = (Finset.univ.filter (fun k : Fin 5 => n.testBit (s + k.val) = true)).card := by
  have hlt : ((n >>> s) &&& 31) < 32 := Nat.and_lt_two_pow _ (by decide : 31 < 2 ^ 5)
  have h := pop5_eq_card ⟨(n >>> s) &&& 31, hlt⟩
  rw [h]
  congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, Nat.testBit_shiftRight]
  have hk : (31 : ℕ).testBit k.val = true := by revert k; decide
  simp [hk]

lemma pop25_eq_card (n : ℕ) :
    pop25 n = (Finset.univ.filter (fun i : Fin 25 => n.testBit i.val = true)).card := by
  unfold pop25
  rw [show (n &&& 31) = ((n >>> 0) &&& 31) by simp]
  rw [pop5_shift, pop5_shift, pop5_shift, pop5_shift, pop5_shift]
  let f : Fin 5 → Finset (Fin 25) := fun b =>
    Finset.univ.filter (fun i : Fin 25 => i.val / 5 = b.val ∧ n.testBit i.val = true)
  have hpart : (Finset.univ.filter (fun i : Fin 25 => n.testBit i.val = true)) = Finset.univ.biUnion f := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, f]
    constructor
    · intro hi; exact ⟨⟨i.val / 5, by have := i.isLt; omega⟩, rfl, hi⟩
    · rintro ⟨_, _, hi⟩; exact hi
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 5)) f := by
    intro b1 _ b2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i h1 h2
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (Fin.ext (h1.1.symm.trans h2.1))
  rw [hpart, Finset.card_biUnion hdisj, Fin.sum_univ_five]
  have hblock : ∀ b : Fin 5, (f b).card = (Finset.univ.filter (fun k : Fin 5 => n.testBit (5 * b.val + k.val) = true)).card := by
    intro b
    refine Finset.card_bij (fun (i : Fin 25) _ => ⟨i.val % 5, by omega⟩) ?_ ?_ ?_
    · intro i hi; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [show 5 * b.val + i.val % 5 = i.val by omega]; exact hi.2
    · intro i1 h1 i2 h2 heq; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have := congrArg Fin.val heq; simp only [Fin.val_mk] at this; apply Fin.ext; omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨⟨5 * b.val + k.val, by have := b.isLt; have := k.isLt; omega⟩, ?_, ?_⟩
      · simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by have := k.isLt; omega, hk⟩
      · apply Fin.ext; simp only [Fin.val_mk]; have := k.isLt; omega
  simp only [hblock]; rfl

-- Explicit line lists and the 10 9-line exterior masks containing {0, 1, 5}
def L15_pairs : List (ℕ × ℕ) :=
  [(2, 29224827), (3, 24895223), (4, 16236015), (7, 31407867), (8, 29293047),
   (12, 32241147), (14, 29319087), (18, 32358327), (19, 31193967), (22, 24640443),
   (23, 16742263), (24, 32435951), (27, 33522687), (28, 32538623), (29, 1048575)]

def L24_pairs : List (ℕ × ℕ) :=
  [(1, 31389629), (2, 29224827), (3, 24895223), (4, 16236015), (6, 31973245),
   (7, 31407867), (8, 29293047), (9, 25032655), (11, 16644861), (12, 32241147),
   (13, 30928855), (14, 29319087), (16, 25128445), (17, 16703451), (18, 32358327),
   (19, 31193967), (21, 29081565), (22, 24640443), (23, 16742263), (24, 32435951),
   (26, 33553439), (27, 33522687), (28, 32538623), (29, 1048575)]

def E10 : List ℕ :=
  [151802244, 290209932, 294130068, 411324692, 423907592,
   549998744, 680280204, 696783240, 809779608, 818680080]

def Lrem_pairs (e : ℕ) : List (ℕ × ℕ) :=
  L24_pairs.filter (fun p => !(e.testBit p.1))

def dfsA : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], curPts, vm, c =>
      if pop25 curPts < 6 then true
      else (decide (c ≤ 8)) || ((c == 9) && E10.any (· == vm))
  | (j, rm) :: rest, curPts, vm, c =>
      if pop25 curPts < 6 then true
      else if c + (rest.length + 1) < 9 then true
      else dfsA rest (curPts &&& rm) (vm ||| (1 <<< j)) (c + 1) && dfsA rest curPts vm c

def dfsC : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], curPts, c => decide (pop25 curPts < 6) || decide (c < 9)
  | (_, rm) :: rest, curPts, c =>
      if pop25 curPts < 6 then true
      else if 9 ≤ c then false
      else if c + (rest.length + 1) < 9 then true
      else dfsC rest (curPts &&& rm) (c + 1) && dfsC rest curPts c

theorem dfsA_verified : dfsA L15_pairs 33554431 0 0 = true := by
  decide +kernel

theorem dfsC_verified : E10.all (fun e => dfsC (Lrem_pairs e) 33554431 0) = true := by
  decide +kernel

lemma card_le_list_len (V : Finset (Fin 30)) (L : List (ℕ × ℕ))
    (hmem : ∀ k ∈ V, k.val ∈ L.map Prod.fst) : V.card ≤ L.length := by
  have hsub : V.image Fin.val ⊆ (L.map Prod.fst).toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, hkV, rfl⟩
    exact List.mem_toFinset.mpr (hmem k hkV)
  calc V.card
    _ = (V.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (L.map Prod.fst).toFinset.card := Finset.card_le_card hsub
    _ ≤ (L.map Prod.fst).length := List.toFinset_card_le _
    _ = L.length := List.length_map _

lemma dfsA_sound : ∀ (rem : List (ℕ × ℕ)) (curPts vm c : ℕ) (V_acc V_rem : Finset (Fin 30)),
    dfsA rem curPts vm c = true →
    (rem.map Prod.fst).Nodup →
    (∀ p ∈ rem, ∃ h : p.1 < 30, ∀ i : Fin 25, p.2.testBit i.val = decide (zP i ⟨p.1, h⟩)) →
    (∀ i : Fin 25, curPts.testBit i.val = decide (∀ k ∈ V_acc, zP i k)) →
    (∀ k : Fin 30, vm.testBit k.val = decide (k ∈ V_acc)) →
    c = V_acc.card →
    (∀ k ∈ V_acc, k.val ∉ rem.map Prod.fst) →
    (∀ k ∈ V_rem, k.val ∈ rem.map Prod.fst) →
    (Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ V_acc ∪ V_rem, zP i k)).card < 6 ∨
    (V_acc ∪ V_rem).card ≤ 8 ∨
    ((V_acc ∪ V_rem).card = 9 ∧ ∃ vm' ∈ E10, ∀ k : Fin 30, vm'.testBit k.val = decide (k ∈ V_acc ∪ V_rem)) := by
  intro rem
  induction rem with
  | nil =>
    intro curPts vm c V_acc V_rem h _ _ hcur hvm hc _ hrem
    have hVrem : V_rem = ∅ := by
      ext k; simp only [Finset.notMem_empty, iff_false]
      intro hk; exact absurd (hrem k hk) (by simp)
    subst hVrem
    simp only [Finset.union_empty]
    simp only [dfsA] at h
    by_cases hlt6 : pop25 curPts < 6
    · left
      have hcard : pop25 curPts = (Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ V_acc, zP i k)).card := by
        rw [pop25_eq_card]; apply congrArg Finset.card; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcur i, decide_eq_true_eq]
      omega
    · simp only [hlt6, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with hle8 | ⟨hc9, hmem⟩
      · right; left; omega
      · right; right
        rcases List.any_eq_true.mp hmem with ⟨x, hx, heq⟩
        rw [beq_iff_eq] at heq
        exact ⟨by omega, vm, heq ▸ hx, hvm⟩
  | cons hd rest ih =>
    rcases hd with ⟨j, rm⟩
    intro curPts vm c V_acc V_rem h hnodup hprops hcur hvm hc hdisj hrem
    simp only [dfsA] at h
    by_cases hlt6 : pop25 curPts < 6
    · left
      have hsub : Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ V_acc ∪ V_rem, zP i k) ⊆
          Finset.univ.filter (fun i : Fin 25 => curPts.testBit i.val = true) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [hcur i, decide_eq_true_iff]
        exact fun k hk => hi k (Finset.mem_union_left _ hk)
      have hle := Finset.card_le_card hsub
      rw [← pop25_eq_card] at hle
      omega
    · simp only [hlt6, ↓reduceIte] at h
      by_cases hsmall : c + (rest.length + 1) < 9
      · right; left
        have hlen : V_rem.card ≤ rest.length + 1 := by
          simpa using card_le_list_len V_rem ((j, rm) :: rest) hrem
        have hu := Finset.card_union_le V_acc V_rem
        omega
      · simp only [hsmall, ↓reduceIte, Bool.and_eq_true] at h
        rcases hprops (j, rm) (by simp) with ⟨hj30, hrm⟩
        have hrest_props : ∀ p ∈ rest, ∃ h : p.1 < 30, ∀ i : Fin 25, p.2.testBit i.val = decide (zP i ⟨p.1, h⟩) :=
          fun p hp => hprops p (List.mem_cons_of_mem _ hp)
        have hnodup' : j ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by
          simpa [List.nodup_cons] using hnodup
        let jF : Fin 30 := ⟨j, hj30⟩
        by_cases hjmem : jF ∈ V_rem
        · have hjnotAcc : jF ∉ V_acc := fun hmem => hdisj jF hmem (by simp [jF])
          have hcur' : ∀ i : Fin 25, (curPts &&& rm).testBit i.val = decide (∀ k ∈ insert jF V_acc, zP i k) := by
            intro i
            rw [Nat.testBit_and, hcur i, hrm i]
            by_cases h1 : ∀ k ∈ V_acc, zP i k <;> by_cases h2 : zP i jF <;> simp [h1, h2, jF]
          have hvm' : ∀ k : Fin 30, (vm ||| (1 <<< j)).testBit k.val = decide (k ∈ insert jF V_acc) := by
            intro k
            rw [Nat.testBit_or, hvm k, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
            by_cases hk : k = jF
            · subst hk; simp [jF]
            · have hne : j ≠ k.val := fun heq => hk (Fin.ext heq.symm)
              simp [hk, hne]
          have hc' : c + 1 = (insert jF V_acc).card := by rw [Finset.card_insert_of_notMem hjnotAcc, hc]
          have hdisj' : ∀ k ∈ insert jF V_acc, k.val ∉ rest.map Prod.fst := by
            intro k hk
            rcases Finset.mem_insert.mp hk with rfl | hkA
            · exact hnodup'.1
            · exact fun hm => hdisj k hkA (List.mem_cons_of_mem _ hm)
          have hrem' : ∀ k ∈ V_rem.erase jF, k.val ∈ rest.map Prod.fst := by
            intro k hk
            rcases Finset.mem_erase.mp hk with ⟨hne, hkv⟩
            have hmem := hrem k hkv
            simp only [List.map_cons, List.mem_cons] at hmem
            rcases hmem with heq | hrest
            · exact absurd (Fin.ext heq) hne
            · exact hrest
          have hunion : insert jF V_acc ∪ V_rem.erase jF = V_acc ∪ V_rem := by
            ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            by_cases hk : k = jF
            · subst hk; simp [hjmem]
            · simp [hk]
          rw [← hunion]
          exact ih (curPts &&& rm) (vm ||| (1 <<< j)) (c + 1) (insert jF V_acc) (V_rem.erase jF)
            h.1 hnodup'.2 hrest_props hcur' hvm' hc' hdisj' hrem'
        · have hdisj' : ∀ k ∈ V_acc, k.val ∉ rest.map Prod.fst :=
            fun k hk hm => hdisj k hk (List.mem_cons_of_mem _ hm)
          have hrem' : ∀ k ∈ V_rem, k.val ∈ rest.map Prod.fst := by
            intro k hk
            have hmem := hrem k hk
            simp only [List.map_cons, List.mem_cons] at hmem
            rcases hmem with heq | hrest
            · have hjk : k = jF := Fin.ext heq
              exact absurd (hjk ▸ hk) hjmem
            · exact hrest
          exact ih curPts vm c V_acc V_rem h.2 hnodup'.2 hrest_props hcur hvm hc hdisj' hrem'

lemma dfsC_sound : ∀ (rem : List (ℕ × ℕ)) (curPts c : ℕ) (V_acc V_rem : Finset (Fin 30)),
    dfsC rem curPts c = true →
    (rem.map Prod.fst).Nodup →
    (∀ p ∈ rem, ∃ h : p.1 < 30, ∀ i : Fin 25, p.2.testBit i.val = decide (zP i ⟨p.1, h⟩)) →
    (∀ i : Fin 25, curPts.testBit i.val = decide (∀ k ∈ V_acc, zP i k)) →
    c = V_acc.card →
    (∀ k ∈ V_acc, k.val ∉ rem.map Prod.fst) →
    (∀ k ∈ V_rem, k.val ∈ rem.map Prod.fst) →
    (Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ V_acc ∪ V_rem, zP i k)).card < 6 ∨
    (V_acc ∪ V_rem).card < 9 := by
  intro rem
  induction rem with
  | nil =>
    intro curPts c V_acc V_rem h _ _ hcur hc _ hrem
    have hVrem : V_rem = ∅ := by
      ext k; simp only [Finset.notMem_empty, iff_false]
      intro hk; exact absurd (hrem k hk) (by simp)
    subst hVrem
    simp only [Finset.union_empty]
    simp only [dfsC, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hlt6 | hlt9
    · left
      have hcard : pop25 curPts = (Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ V_acc, zP i k)).card := by
        rw [pop25_eq_card]; apply congrArg Finset.card; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcur i, decide_eq_true_eq]
      omega
    · right; omega
  | cons hd rest ih =>
    rcases hd with ⟨j, rm⟩
    intro curPts c V_acc V_rem h hnodup hprops hcur hc hdisj hrem
    simp only [dfsC] at h
    by_cases hlt6 : pop25 curPts < 6
    · left
      have hsub : Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ V_acc ∪ V_rem, zP i k) ⊆
          Finset.univ.filter (fun i : Fin 25 => curPts.testBit i.val = true) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [hcur i, decide_eq_true_iff]
        exact fun k hk => hi k (Finset.mem_union_left _ hk)
      have hle := Finset.card_le_card hsub
      rw [← pop25_eq_card] at hle
      omega
    · simp only [hlt6, ↓reduceIte] at h
      by_cases hge9 : 9 ≤ c
      · simp only [hge9, ↓reduceIte] at h; exact absurd h (by decide)
      · simp only [hge9, ↓reduceIte] at h
        by_cases hsmall : c + (rest.length + 1) < 9
        · right
          have hlen : V_rem.card ≤ rest.length + 1 := by
            simpa using card_le_list_len V_rem ((j, rm) :: rest) hrem
          have hu := Finset.card_union_le V_acc V_rem
          omega
        · simp only [hsmall, ↓reduceIte, Bool.and_eq_true] at h
          rcases hprops (j, rm) (by simp) with ⟨hj30, hrm⟩
          have hrest_props : ∀ p ∈ rest, ∃ h : p.1 < 30, ∀ i : Fin 25, p.2.testBit i.val = decide (zP i ⟨p.1, h⟩) :=
            fun p hp => hprops p (List.mem_cons_of_mem _ hp)
          have hnodup' : j ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by
            simpa [List.nodup_cons] using hnodup
          let jF : Fin 30 := ⟨j, hj30⟩
          by_cases hjmem : jF ∈ V_rem
          · have hjnotAcc : jF ∉ V_acc := fun hmem => hdisj jF hmem (by simp [jF])
            have hcur' : ∀ i : Fin 25, (curPts &&& rm).testBit i.val = decide (∀ k ∈ insert jF V_acc, zP i k) := by
              intro i
              rw [Nat.testBit_and, hcur i, hrm i]
              by_cases h1 : ∀ k ∈ V_acc, zP i k <;> by_cases h2 : zP i jF <;> simp [h1, h2, jF]
            have hc' : c + 1 = (insert jF V_acc).card := by rw [Finset.card_insert_of_notMem hjnotAcc, hc]
            have hdisj' : ∀ k ∈ insert jF V_acc, k.val ∉ rest.map Prod.fst := by
              intro k hk
              rcases Finset.mem_insert.mp hk with rfl | hkA
              · exact hnodup'.1
              · exact fun hm => hdisj k hkA (List.mem_cons_of_mem _ hm)
            have hrem' : ∀ k ∈ V_rem.erase jF, k.val ∈ rest.map Prod.fst := by
              intro k hk
              rcases Finset.mem_erase.mp hk with ⟨hne, hkv⟩
              have hmem := hrem k hkv
              simp only [List.map_cons, List.mem_cons] at hmem
              rcases hmem with heq | hrest
              · exact absurd (Fin.ext heq) hne
              · exact hrest
            have hunion : insert jF V_acc ∪ V_rem.erase jF = V_acc ∪ V_rem := by
              ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
              by_cases hk : k = jF
              · subst hk; simp [hjmem]
              · simp [hk]
            rw [← hunion]
            exact ih (curPts &&& rm) (c + 1) (insert jF V_acc) (V_rem.erase jF)
              h.1 hnodup'.2 hrest_props hcur' hc' hdisj' hrem'
          · have hdisj' : ∀ k ∈ V_acc, k.val ∉ rest.map Prod.fst :=
              fun k hk hm => hdisj k hk (List.mem_cons_of_mem _ hm)
            have hrem' : ∀ k ∈ V_rem, k.val ∈ rest.map Prod.fst := by
              intro k hk
              have hmem := hrem k hk
              simp only [List.map_cons, List.mem_cons] at hmem
              rcases hmem with heq | hrest
              · have hjk : k = jF := Fin.ext heq
                exact absurd (hjk ▸ hk) hjmem
              · exact hrest
            exact ih curPts c V_acc V_rem h.2 hnodup'.2 hrest_props hcur hc hdisj' hrem'

lemma L15_nodup : (L15_pairs.map Prod.fst).Nodup := by decide
lemma L15_props : ∀ p ∈ L15_pairs, ∃ h : p.1 < 30, ∀ i : Fin 25, p.2.testBit i.val = decide (zP i ⟨p.1, h⟩) := by decide
lemma L15_covers : ∀ k : Fin 30, zP 0 k → zP 1 k → zP 5 k → k.val ∈ L15_pairs.map Prod.fst := by decide

lemma L24_nodup : (L24_pairs.map Prod.fst).Nodup := by decide
lemma L24_props : ∀ p ∈ L24_pairs, ∃ h : p.1 < 30, ∀ i : Fin 25, p.2.testBit i.val = decide (zP i ⟨p.1, h⟩) := by decide
lemma L24_covers : ∀ k : Fin 30, zP 0 k → k.val ∈ L24_pairs.map Prod.fst := by decide

lemma all25_testBit : ∀ i : Fin 25, (33554431 : ℕ).testBit i.val = true := by decide

lemma Lrem_nodup (e : ℕ) : ((Lrem_pairs e).map Prod.fst).Nodup := by
  have hsub : ((Lrem_pairs e).map Prod.fst).Sublist (L24_pairs.map Prod.fst) :=
    (List.filter_sublist).map Prod.fst
  exact hsub.nodup L24_nodup

lemma Lrem_props (e : ℕ) : ∀ p ∈ Lrem_pairs e, ∃ h : p.1 < 30, ∀ i : Fin 25, p.2.testBit i.val = decide (zP i ⟨p.1, h⟩) := by
  intro p hp
  exact L24_props p (List.mem_of_mem_filter hp)

lemma Lrem_covers (e : ℕ) (k : Fin 30) (h0 : zP 0 k) (he : e.testBit k.val = false) :
    k.val ∈ (Lrem_pairs e).map Prod.fst := by
  have hm := L24_covers k h0
  rw [List.mem_map] at hm ⊢
  rcases hm with ⟨p, hp, hpeq⟩
  refine ⟨p, List.mem_filter.mpr ⟨hp, by simp [hpeq, he]⟩, hpeq⟩

def colsP (S : Finset (Fin 25)) : Finset (Fin 30) :=
  Finset.univ.filter fun j => ∀ i ∈ S, zP i j

lemma card_cols_le_nine (S : Finset (Fin 25)) (hS : 6 ≤ S.card) : (colsP S).card ≤ 9 := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨p0, hp0⟩
  rcases exists_noncollinear_with S hS p0 hp0 with ⟨p1, hp1, p2, hp2, hnc⟩
  let a := ptX p1 - ptX p0
  let b := ptX p2 - ptX p0
  let c := ptY p1 - ptY p0
  let d := ptY p2 - ptY p0
  let x0 := ptX p0
  let y0 := ptY p0
  have hdet : a * d - b * c ≠ 0 := noncollinear_det p0 p1 p2 hnc
  let finv := affPtInv a b c d x0 y0
  let fline := affLine a b c d x0 y0
  have hfinv_inj : Function.Injective finv := affPtInv_inj a b c d x0 y0 hdet
  have hfline_inj : Function.Injective fline := affLine_inj a b c d x0 y0 hdet
  have h051 := affPt_0_5_1 p0 p1 p2
  let S' := S.image finv
  let VS := (colsP S).image fline
  have hS'_card : 6 ≤ S'.card := by rw [Finset.card_image_of_injective _ hfinv_inj]; exact hS
  have hVS_card : VS.card = (colsP S).card := Finset.card_image_of_injective _ hfline_inj
  have h0S' : (0 : Fin 25) ∈ S' := Finset.mem_image.mpr ⟨p0, hp0, by rw [← h051.1]; exact affPt_left_inv a b c d x0 y0 hdet 0⟩
  have h5S' : (5 : Fin 25) ∈ S' := Finset.mem_image.mpr ⟨p1, hp1, by rw [← h051.2.1]; exact affPt_left_inv a b c d x0 y0 hdet 5⟩
  have h1S' : (1 : Fin 25) ∈ S' := Finset.mem_image.mpr ⟨p2, hp2, by rw [← h051.2.2]; exact affPt_left_inv a b c d x0 y0 hdet 1⟩
  have hVS_z : ∀ p ∈ S', ∀ k ∈ VS, zP p k := by
    intro p hp k hk
    rcases Finset.mem_image.mp hp with ⟨q, hqS, rfl⟩
    rcases Finset.mem_image.mp hk with ⟨j, hjV, rfl⟩
    have hzj : zP q j := (Finset.mem_filter.mp hjV).2 q hqS
    have hpr := affLine_preserves_zP a b c d x0 y0 hdet (finv q) j
    dsimp only [finv] at hpr
    rw [affPt_right_inv a b c d x0 y0 hdet] at hpr
    exact hpr.mp hzj
  have hVS_in_L15 : ∀ k ∈ VS, k.val ∈ L15_pairs.map Prod.fst :=
    fun k hk => L15_covers k (hVS_z 0 h0S' k hk) (hVS_z 1 h1S' k hk) (hVS_z 5 h5S' k hk)
  have hres := dfsA_sound L15_pairs 33554431 0 0 ∅ VS dfsA_verified L15_nodup L15_props
    (fun i => by simp [all25_testBit i]) (fun k => by simp) rfl (fun _ hk => absurd hk (by simp)) hVS_in_L15
  simp only [Finset.empty_union] at hres
  have hsub : S' ⊆ Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ VS, zP i k) := by
    intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => hVS_z p hp k hk⟩
  have hge6 : 6 ≤ (Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ VS, zP i k)).card :=
    le_trans hS'_card (Finset.card_le_card hsub)
  rcases hres with hlt6 | hle8 | ⟨heq9, _⟩
  · omega
  · omega
  · omega

theorem main_bound (S T : Finset (Fin 25)) (hS : 6 ≤ S.card) (hT : 6 ≤ T.card)
    (hinter : (S ∩ T).Nonempty) : (colsP S ∪ colsP T).card ≤ 17 := by
  have hSc : (colsP S).card ≤ 9 := card_cols_le_nine S hS
  have hTc : (colsP T).card ≤ 9 := card_cols_le_nine T hT
  by_contra hgt
  push_neg at hgt
  have hadd := Finset.card_union_add_card_inter (colsP S) (colsP T)
  have hSc9 : (colsP S).card = 9 := by omega
  have hTc9 : (colsP T).card = 9 := by omega
  have hcap0 : (colsP S ∩ colsP T).card = 0 := by omega
  have hdisjST : Disjoint (colsP S) (colsP T) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hcap0)
  rcases hinter with ⟨p0, hp0ST⟩
  rcases Finset.mem_inter.mp hp0ST with ⟨hp0S, hp0T⟩
  rcases exists_noncollinear_with S hS p0 hp0S with ⟨p1, hp1S, p2, hp2S, hnc⟩
  let a := ptX p1 - ptX p0
  let b := ptX p2 - ptX p0
  let c := ptY p1 - ptY p0
  let d := ptY p2 - ptY p0
  let x0 := ptX p0
  let y0 := ptY p0
  have hdet : a * d - b * c ≠ 0 := noncollinear_det p0 p1 p2 hnc
  let finv := affPtInv a b c d x0 y0
  let fline := affLine a b c d x0 y0
  have hfinv_inj : Function.Injective finv := affPtInv_inj a b c d x0 y0 hdet
  have hfline_inj : Function.Injective fline := affLine_inj a b c d x0 y0 hdet
  have h051 := affPt_0_5_1 p0 p1 p2
  let S' := S.image finv
  let T' := T.image finv
  let VS := (colsP S).image fline
  let VT := (colsP T).image fline
  have hS'_card : 6 ≤ S'.card := by rw [Finset.card_image_of_injective _ hfinv_inj]; exact hS
  have hT'_card : 6 ≤ T'.card := by rw [Finset.card_image_of_injective _ hfinv_inj]; exact hT
  have hVS_card : VS.card = 9 := by rw [Finset.card_image_of_injective _ hfline_inj]; exact hSc9
  have hVT_card : VT.card = 9 := by rw [Finset.card_image_of_injective _ hfline_inj]; exact hTc9
  have hdisjV : Disjoint VS VT := by
    rw [Finset.disjoint_left]
    intro k hkS hkT
    rcases Finset.mem_image.mp hkS with ⟨j1, hj1, rfl⟩
    rcases Finset.mem_image.mp hkT with ⟨j2, hj2, heq⟩
    have hj12 : j1 = j2 := hfline_inj heq.symm
    exact Finset.disjoint_left.mp hdisjST hj1 (hj12 ▸ hj2)
  have h0S' : (0 : Fin 25) ∈ S' := Finset.mem_image.mpr ⟨p0, hp0S, by rw [← h051.1]; exact affPt_left_inv a b c d x0 y0 hdet 0⟩
  have h5S' : (5 : Fin 25) ∈ S' := Finset.mem_image.mpr ⟨p1, hp1S, by rw [← h051.2.1]; exact affPt_left_inv a b c d x0 y0 hdet 5⟩
  have h1S' : (1 : Fin 25) ∈ S' := Finset.mem_image.mpr ⟨p2, hp2S, by rw [← h051.2.2]; exact affPt_left_inv a b c d x0 y0 hdet 1⟩
  have h0T' : (0 : Fin 25) ∈ T' := Finset.mem_image.mpr ⟨p0, hp0T, by rw [← h051.1]; exact affPt_left_inv a b c d x0 y0 hdet 0⟩
  have hVS_z : ∀ p ∈ S', ∀ k ∈ VS, zP p k := by
    intro p hp k hk
    rcases Finset.mem_image.mp hp with ⟨q, hqS, rfl⟩
    rcases Finset.mem_image.mp hk with ⟨j, hjV, rfl⟩
    have hzj : zP q j := (Finset.mem_filter.mp hjV).2 q hqS
    have hpr := affLine_preserves_zP a b c d x0 y0 hdet (finv q) j
    dsimp only [finv] at hpr
    rw [affPt_right_inv a b c d x0 y0 hdet] at hpr
    exact hpr.mp hzj
  have hVT_z : ∀ p ∈ T', ∀ k ∈ VT, zP p k := by
    intro p hp k hk
    rcases Finset.mem_image.mp hp with ⟨q, hqT, rfl⟩
    rcases Finset.mem_image.mp hk with ⟨j, hjV, rfl⟩
    have hzj : zP q j := (Finset.mem_filter.mp hjV).2 q hqT
    have hpr := affLine_preserves_zP a b c d x0 y0 hdet (finv q) j
    dsimp only [finv] at hpr
    rw [affPt_right_inv a b c d x0 y0 hdet] at hpr
    exact hpr.mp hzj
  have hVS_in_L15 : ∀ k ∈ VS, k.val ∈ L15_pairs.map Prod.fst :=
    fun k hk => L15_covers k (hVS_z 0 h0S' k hk) (hVS_z 1 h1S' k hk) (hVS_z 5 h5S' k hk)
  have hresA := dfsA_sound L15_pairs 33554431 0 0 ∅ VS dfsA_verified L15_nodup L15_props
    (fun i => by simp [all25_testBit i]) (fun k => by simp) rfl (fun _ hk => absurd hk (by simp)) hVS_in_L15
  simp only [Finset.empty_union] at hresA
  have hS'_sub : S' ⊆ Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ VS, zP i k) :=
    fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => hVS_z p hp k hk⟩
  have hS'_ge6 : 6 ≤ (Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ VS, zP i k)).card :=
    le_trans hS'_card (Finset.card_le_card hS'_sub)
  have hvm_ex : ∃ vm ∈ E10, ∀ k : Fin 30, vm.testBit k.val = decide (k ∈ VS) := by
    rcases hresA with hlt6 | hle8 | ⟨_, hvm⟩
    · omega
    · omega
    · exact hvm
  rcases hvm_ex with ⟨vm, hvmE, hvm_bits⟩
  have hdfc : dfsC (Lrem_pairs vm) 33554431 0 = true :=
    List.all_eq_true.mp dfsC_verified vm hvmE
  have hVT_in_Lrem : ∀ k ∈ VT, k.val ∈ (Lrem_pairs vm).map Prod.fst := by
    intro k hk
    have h0k : zP 0 k := hVT_z 0 h0T' k hk
    have hnotVS : k ∉ VS := Finset.disjoint_right.mp hdisjV hk
    have hbit : vm.testBit k.val = false := by rw [hvm_bits k]; simp [hnotVS]
    exact Lrem_covers vm k h0k hbit
  have hresC := dfsC_sound (Lrem_pairs vm) 33554431 0 ∅ VT hdfc (Lrem_nodup vm) (Lrem_props vm)
    (fun i => by simp [all25_testBit i]) rfl (fun _ hk => absurd hk (by simp)) hVT_in_Lrem
  simp only [Finset.empty_union] at hresC
  have hT'_sub : T' ⊆ Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ VT, zP i k) :=
    fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => hVT_z p hp k hk⟩
  have hT'_ge6 : 6 ≤ (Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ VT, zP i k)).card :=
    le_trans hT'_card (Finset.card_le_card hT'_sub)
  rcases hresC with hlt6 | hlt9
  · omega
  · omega

end AG25_131d

theorem OG.Sd9d236816ccd9d7c21813af3f8b51f43 : open Finset in
let M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
let zero := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false

let cols (S : Finset (Fin 25)) := univ.filter fun j => ∀ i ∈ S, zero i j
∀ S T : Finset (Fin 25), S.card ≥ 6 → T.card ≥ 6 →
  (S ∩ T).Nonempty → (cols S ∪ cols T).card ≤ 17 := by
  dsimp only
  intro S T hS hT hinter
  exact AG25_131d.main_bound S T hS hT hinter
