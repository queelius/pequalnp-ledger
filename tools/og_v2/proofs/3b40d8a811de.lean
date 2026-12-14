import Mathlib

namespace AG25_3b40

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def M_ag : List ℕ :=
  [34636833,35719234,37884036,42213640,50872848,
   69345793,71581730,76022852,83921032,68227344,
   138938625,142643714,151068708,135413832,136578192,
   276906113,285345026,269748740,271061032,272670800,
   553914433,538452098,539017476,541132296,545392688]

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

def affDir (a b c d : ZMod 5) (dir : Fin 6) : Fin 6 :=
  if dir.val < 5 then
    let m : ZMod 5 := (dir.val : ZMod 5)
    let den := d - m * b
    let numX := m * a - c
    if den ≠ 0 then ⟨(numX * den⁻¹).val, by have := (numX * den⁻¹).val_lt; omega⟩
    else ⟨5, by omega⟩
  else
    if b ≠ 0 then ⟨(-a * b⁻¹).val, by have := (-a * b⁻¹).val_lt; omega⟩
    else ⟨5, by omega⟩

lemma affLine_dir (a b c d x0 y0 : ZMod 5) (j : Fin 30) :
    Fin.ofNat 6 ((affLine a b c d x0 y0 j).val / 5) = affDir a b c d (Fin.ofNat 6 (j.val / 5)) := by
  have hj := j.isLt
  by_cases hlt : j.val < 25
  · have hdir : (Fin.ofNat 6 (j.val / 5)).val = j.val / 5 := by simp only [Fin.val_ofNat]; omega
    have hdirlt : j.val / 5 < 5 := by omega
    simp only [affLine, hlt, ↓reduceIte, affDir, hdir, hdirlt]
    split_ifs with hden
    · simp only [mkLineSlope]
      apply Fin.ext; simp only [Fin.val_ofNat, Fin.val_mk]
      have h1 := (((j.val / 5 : ℕ) : ZMod 5) * a - c) * (d - ((j.val / 5 : ℕ) : ZMod 5) * b)⁻¹ |>.val_lt
      have h2 := (((j.val / 5 : ℕ) : ZMod 5) * x0 - y0 + ((j.val % 5 : ℕ) : ZMod 5)) * (d - ((j.val / 5 : ℕ) : ZMod 5) * b)⁻¹ |>.val_lt
      omega
    · simp only [mkLineVert]
      apply Fin.ext; simp only [Fin.val_ofNat, Fin.val_mk]
      have h2 := (-(((j.val / 5 : ℕ) : ZMod 5) * x0 - y0 + ((j.val % 5 : ℕ) : ZMod 5)) * (((j.val / 5 : ℕ) : ZMod 5) * a - c)⁻¹).val_lt
      omega
  · have hdir : (Fin.ofNat 6 (j.val / 5)).val = 5 := by simp only [Fin.val_ofNat]; omega
    have hdirnlt : ¬ (5 < 5) := by omega
    simp only [affLine, hlt, ↓reduceIte, affDir, hdir, hdirnlt]
    split_ifs with hb
    · simp only [mkLineSlope]
      apply Fin.ext; simp only [Fin.val_ofNat, Fin.val_mk]
      have h1 := (-a * b⁻¹).val_lt
      have h2 := ((((j.val - 25 : ℕ) : ZMod 5) - x0) * b⁻¹).val_lt
      omega
    · simp only [mkLineVert]
      apply Fin.ext; simp only [Fin.val_ofNat, Fin.val_mk]
      have h2 := ((((j.val - 25 : ℕ) : ZMod 5) - x0) * a⁻¹).val_lt
      omega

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

-- Incidence lemmas
def linesOf (p : Fin 25) : Finset (Fin 30) := Finset.univ.filter (fun j => ¬ zP p j)
def ptsOf (j : Fin 30) : Finset (Fin 25) := Finset.univ.filter (fun p => ¬ zP p j)

lemma card_linesOf : ∀ p : Fin 25, (linesOf p).card = 6 := by decide
lemma card_linesOf_inter : ∀ p q : Fin 25, p ≠ q → (linesOf p ∩ linesOf q).card = 1 := by decide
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
lemma parallel_of_disjoint : ∀ j k : Fin 30, (∀ p : Fin 25, ¬ zP p j → zP p k) → k ≠ j ∧ k.val / 5 = j.val / 5 := by decide
lemma card_parallel_other : ∀ j : Fin 30, (Finset.univ.filter (fun k : Fin 30 => k ≠ j ∧ k.val / 5 = j.val / 5)).card = 4 := by decide

lemma biUnion_linesOf_card_ge (U : Finset (Fin 25)) :
    6 * U.card ≤ (U.biUnion linesOf).card + U.card * (U.card - 1) / 2 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hp]
    have hunion : (linesOf p ∪ s.biUnion linesOf).card + (linesOf p ∩ s.biUnion linesOf).card =
        (linesOf p).card + (s.biUnion linesOf).card := Finset.card_union_add_card_inter _ _
    have hinter : (linesOf p ∩ s.biUnion linesOf).card ≤ s.card := by
      have hsub : linesOf p ∩ s.biUnion linesOf ⊆ s.biUnion (fun q => linesOf p ∩ linesOf q) := by
        intro j hj
        simp only [Finset.mem_inter, Finset.mem_biUnion] at hj ⊢
        rcases hj.2 with ⟨q, hqs, hjq⟩
        exact ⟨q, hqs, hj.1, hjq⟩
      calc (linesOf p ∩ s.biUnion linesOf).card
        _ ≤ (s.biUnion (fun q => linesOf p ∩ linesOf q)).card := Finset.card_le_card hsub
        _ ≤ ∑ q ∈ s, (linesOf p ∩ linesOf q).card := Finset.card_biUnion_le
        _ = ∑ _q ∈ s, 1 := Finset.sum_congr rfl fun q hq => card_linesOf_inter p q (fun h => hp (h ▸ hq))
        _ = s.card := by simp
    have h6 : (linesOf p).card = 6 := card_linesOf p
    have harith : (s.card + 1) * s.card / 2 = s.card * (s.card - 1) / 2 + s.card := by
      rcases s.card with _ | n
      · simp
      · have : (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by ring
        rw [Nat.add_sub_cancel, this, Nat.add_mul_div_left _ _ (by omega)]
    rw [Nat.add_sub_cancel]
    omega

-- Fast structural-recursion 15-line DFS
def pop5 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3 | 12 => 2 | 13 => 3 | 14 => 3 | 15 => 4
  | 16 => 1 | 17 => 2 | 18 => 2 | 19 => 3 | 20 => 2 | 21 => 3 | 22 => 3 | 23 => 4
  | 24 => 2 | 25 => 3 | 26 => 3 | 27 => 4 | 28 => 3 | 29 => 4 | 30 => 4 | 31 => 5
  | _ => 0

def pop25 (n : ℕ) : ℕ :=
  pop5 (n &&& 31) + pop5 ((n >>> 5) &&& 31) + pop5 ((n >>> 10) &&& 31) +
  pop5 ((n >>> 15) &&& 31) + pop5 ((n >>> 20) &&& 31)

def pop30 (n : ℕ) : ℕ := pop25 n + pop5 ((n >>> 25) &&& 31)

def maxClass (vm : ℕ) : ℕ :=
  max (pop5 (vm &&& 31)) (max (pop5 ((vm >>> 5) &&& 31)) (max (pop5 ((vm >>> 10) &&& 31))
  (max (pop5 ((vm >>> 15) &&& 31)) (max (pop5 ((vm >>> 20) &&& 31)) (pop5 ((vm >>> 25) &&& 31))))))

def tilesB : List (ℕ × ℕ) :=
  [(5,10),(6,8),(6,9),(7,7),(8,5),(8,6),(9,5),(10,4),(10,5),(11,3),
   (11,4),(12,3),(13,3),(14,2),(15,2),(16,2),(17,1),(18,1),(19,1),(20,1)]

def capB (t c : ℕ) : ℕ :=
  if (t, c) == (10, 5) || (t, c) == (11, 4) || (t, c) == (13, 3) || (t, c) == (16, 2) || 17 ≤ t then 1 else 2

lemma capB_eq (t c : ℕ) :
    capB t c = (if (t, c) = (10, 5) ∨ (t, c) = (11, 4) ∨ (t, c) = (13, 3) ∨
      (t, c) = (16, 2) ∨ 17 ≤ t then 1 else 2) := by
  unfold capB
  by_cases h : (t, c) = (10, 5) ∨ (t, c) = (11, 4) ∨ (t, c) = (13, 3) ∨ (t, c) = (16, 2) ∨ 17 ≤ t
  · have hb : ((t, c) == (10, 5) || (t, c) == (11, 4) || (t, c) == (13, 3) || (t, c) == (16, 2) || decide (17 ≤ t)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; tauto
    simp only [h, hb, ↓reduceIte]
  · have hb : ((t, c) == (10, 5) || (t, c) == (11, 4) || (t, c) == (13, 3) || (t, c) == (16, 2) || decide (17 ≤ t)) = false := by
      rw [Bool.eq_false_iff]; intro ht
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ht; tauto
    simp only [h, hb, Bool.false_eq_true, ↓reduceIte]

def checkT (t c maxA : ℕ) : Bool :=
  (t * c ≤ 54) && (14 * (c + 1) ≤ 840 / t) &&
  ((22 ≤ 840 / t - 14 * (c + 1)) || (tilesB.any (· == (t, c)) && maxA ≤ capB t c))

def checkUpTo (c maxA : ℕ) : ℕ → Bool
  | 0 => true
  | t + 1 => if t + 1 < 5 then true else checkT (t + 1) c maxA && checkUpTo c maxA t

def part2Aux (curPts vm : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | mq :: rest, q, acc =>
    let acc' :=
      if (curPts >>> q) &&& 1 == 1 then acc
      else
        let bad := pop30 (vm &&& mq)
        if bad < 2 then acc + (2 - bad) else acc
    part2Aux curPts vm rest (q + 1) acc'

def checkLeaf (curPts vm c : ℕ) : Bool :=
  let tmax := pop25 curPts
  if c == 0 || tmax < 5 then true
  else
    let ok1 := checkUpTo c (maxClass vm) tmax
    let ok2 := if tmax == 6 && (c == 8 || c == 9) then decide (part2Aux curPts vm M_ag 0 0 ≤ 3 * (9 - c)) else true
    ok1 && ok2

def L15_pairs : List (ℕ × ℕ) :=
  [(2, 29224827), (3, 24895223), (4, 16236015), (7, 31407867), (8, 29293047),
   (12, 32241147), (14, 29319087), (18, 32358327), (19, 31193967), (22, 24640443),
   (23, 16742263), (24, 32435951), (27, 33522687), (28, 32538623), (29, 1048575)]

def runDFS : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], curPts, vm, c => checkLeaf curPts vm c
  | (j, rm) :: rest, curPts, vm, c =>
    if pop25 curPts < 5 then true
    else runDFS rest (curPts &&& rm) (vm ||| (1 <<< j)) (c + 1) && runDFS rest curPts vm c

theorem dfs_verified : runDFS L15_pairs 33554431 0 0 = true := by
  decide +kernel

-- Bitmask <-> Finset bridge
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

lemma pop30_eq_card (n : ℕ) :
    pop30 n = (Finset.univ.filter (fun j : Fin 30 => n.testBit j.val = true)).card := by
  unfold pop30
  rw [pop25_eq_card, pop5_shift]
  let A : Finset (Fin 30) := Finset.univ.filter (fun j : Fin 30 => j.val < 25 ∧ n.testBit j.val = true)
  let B : Finset (Fin 30) := Finset.univ.filter (fun j : Fin 30 => 25 ≤ j.val ∧ n.testBit j.val = true)
  have hAB : Finset.univ.filter (fun j : Fin 30 => n.testBit j.val = true) = A ∪ B := by
    ext j; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hlt : j.val < 25
    · simp [hlt, show ¬ (25 ≤ j.val) by omega]
    · simp [hlt, show 25 ≤ j.val by omega]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [A, B, Finset.mem_filter] at h1 h2; omega
  rw [hAB, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun (i : Fin 25) _ => ⟨i.val, by have := i.isLt; omega⟩) ?_ ?_ ?_
    · intro i hi; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨i.isLt, hi⟩
    · intro i1 _ i2 _ heq; have := congrArg Fin.val heq; simp only [Fin.val_mk] at this; exact Fin.ext this
    · intro j hj; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, Fin.ext rfl⟩
  · refine Finset.card_bij (fun (k : Fin 5) _ => ⟨25 + k.val, by have := k.isLt; omega⟩) ?_ ?_ ?_
    · intro k hk; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact ⟨by omega, hk⟩
    · intro k1 _ k2 _ heq; apply Fin.ext; have := congrArg Fin.val heq; simp at this; omega
    · intro j hj; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjlt := j.isLt
      exact ⟨⟨j.val - 25, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [show 25 + (j.val - 25) = j.val by omega]; exact hj.2⟩, Fin.ext (by simp; omega)⟩

lemma maxClass_ge (vm : ℕ) (d : Fin 6) :
    (Finset.univ.filter (fun j : Fin 30 => Fin.ofNat 6 (j.val / 5) = d ∧ vm.testBit j.val = true)).card ≤ maxClass vm := by
  have hblock : (Finset.univ.filter (fun j : Fin 30 => Fin.ofNat 6 (j.val / 5) = d ∧ vm.testBit j.val = true)).card =
      pop5 ((vm >>> (5 * d.val)) &&& 31) := by
    rw [pop5_shift]
    refine Finset.card_bij (fun (j : Fin 30) _ => ⟨j.val % 5, by omega⟩) ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hdiv : j.val / 5 = d.val := by have := congrArg Fin.val hj.1; simp only [Fin.val_ofNat] at this; have := j.isLt; omega
      rw [show 5 * d.val + j.val % 5 = j.val by omega]; exact hj.2
    · intro j1 h1 j2 h2 heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hd1 : j1.val / 5 = d.val := by have := congrArg Fin.val h1.1; simp only [Fin.val_ofNat] at this; have := j1.isLt; omega
      have hd2 : j2.val / 5 = d.val := by have := congrArg Fin.val h2.1; simp only [Fin.val_ofNat] at this; have := j2.isLt; omega
      have hm := congrArg Fin.val heq; simp only [Fin.val_mk] at hm; apply Fin.ext; omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨⟨5 * d.val + k.val, by have := d.isLt; have := k.isLt; omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Fin.ext ?_, hk⟩; simp only [Fin.val_ofNat]; have := d.isLt; have := k.isLt; omega
      · apply Fin.ext; simp
  rw [hblock]
  rcases d with ⟨dv, hdv⟩
  unfold maxClass
  interval_cases dv
  · exact le_max_of_le_left (le_of_eq (by simp))
  · exact le_max_of_le_right (le_max_of_le_left (le_of_eq (by simp)))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_of_eq (by simp))))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_of_eq (by simp)))))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (le_of_eq (by simp))))))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_of_eq (by simp))))))

lemma part2Aux_eq (curPts vm : ℕ) :
    part2Aux curPts vm M_ag 0 0 =
      ∑ q : Fin 25, if curPts.testBit q.val = true then 0
        else
          let bad := (Finset.univ.filter (fun k : Fin 30 => vm.testBit k.val = true ∧ ¬ zP q k)).card
          if bad < 2 then 2 - bad else 0 := by
  have hstep : ∀ d (acc : ℕ),
      part2Aux curPts vm (M_ag.drop (25 - d)) (25 - d) acc =
      acc + ∑ q ∈ Finset.univ.filter (fun q : Fin 25 => 25 - d ≤ q.val),
        if curPts.testBit q.val = true then 0
        else
          let bad := pop30 (vm &&& M_ag.getD q.val 0)
          if bad < 2 then 2 - bad else 0 := by
    intro d
    induction d with
    | zero =>
      intro acc
      have hdrop : M_ag.drop 25 = [] := by decide
      have hempty : Finset.univ.filter (fun q : Fin 25 => 25 ≤ q.val) = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; exact not_le.mpr q.isLt
      simp [hdrop, hempty, part2Aux]
    | succ d ih =>
      intro acc
      by_cases hd : d < 25
      · set n := 25 - (d + 1)
        have hn25 : n < 25 := by omega
        have hn1 : n + 1 = 25 - d := by omega
        have hlen : n < M_ag.length := by change n < 25; exact hn25
        have hdrop : M_ag.drop n = M_ag.getD n 0 :: M_ag.drop (n + 1) := by
          rw [List.drop_eq_getElem_cons hlen]; congr 1
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
        rw [hdrop, part2Aux, hn1, ih]
        have hfilt : Finset.univ.filter (fun q : Fin 25 => n ≤ q.val) =
            insert ⟨n, hn25⟩ (Finset.univ.filter (fun q : Fin 25 => 25 - d ≤ q.val)) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnotmem : (⟨n, hn25⟩ : Fin 25) ∉ Finset.univ.filter (fun q : Fin 25 => 25 - d ≤ q.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hfilt, Finset.sum_insert hnotmem]
        have htb : (((curPts >>> n) &&& 1 == 1) = true) ↔ (curPts.testBit n = true) := by
          rw [Nat.testBit, Nat.and_one_is_mod]
          cases hmod : (curPts >>> n) % 2 with
          | zero => simp [hmod]
          | succ k =>
            have hk : k = 0 := by have := Nat.mod_lt (curPts >>> n) (by decide : 0 < 2); omega
            subst hk; simp [hmod]
        by_cases hc : curPts.testBit n = true
        · have hc' : ((curPts >>> n) &&& 1 == 1) = true := htb.mpr hc
          rw [hc']; simp only [↓reduceIte, hc, zero_add]
        · have hc' : ((curPts >>> n) &&& 1 == 1) = false := Bool.eq_false_iff.mpr (fun h => hc (htb.mp h))
          rw [hc']; simp only [Bool.false_eq_true, ↓reduceIte, hc, add_assoc]
          split_ifs <;> omega
      · have h1 : 25 - (d + 1) = 0 := by omega
        have h2 : 25 - d = 0 := by omega
        rw [h1]; rw [h2] at ih; exact ih acc
  have h0 := hstep 25 0
  simp only [Nat.sub_self, List.drop_zero, zero_add, Nat.zero_le, Finset.filter_true] at h0
  rw [h0]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : curPts.testBit q.val = true
  · simp [hq]
  · simp only [hq, ↓reduceIte]
    have hbad : pop30 (vm &&& M_ag.getD q.val 0) =
        (Finset.univ.filter (fun k : Fin 30 => vm.testBit k.val = true ∧ ¬ zP q k)).card := by
      rw [pop30_eq_card]; apply congrArg Finset.card; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, zP, Bool.and_eq_true, Bool.not_eq_false]
    rw [hbad]

lemma checkUpTo_sound (c maxA hi t : ℕ) (h : checkUpTo c maxA hi = true) (hlo : 5 ≤ t) (hhi : t ≤ hi) :
    checkT t c maxA = true := by
  induction hi with
  | zero => omega
  | succ m ih =>
    unfold checkUpTo at h
    by_cases hm : m + 1 < 5
    · omega
    · simp only [hm, ↓reduceIte, Bool.and_eq_true] at h
      by_cases htm : t = m + 1
      · subst htm; exact h.1
      · exact ih h.2 (by omega)

lemma L15_nodup : (L15_pairs.map Prod.fst).Nodup := by decide
lemma L15_props : ∀ p ∈ L15_pairs, ∃ h : p.1 < 30, ∀ i : Fin 25, p.2.testBit i.val = decide (zP i ⟨p.1, h⟩) := by decide
lemma L15_complete : ∀ j : Fin 30, zP 0 j → zP 1 j → zP 5 j → j.val ∈ L15_pairs.map Prod.fst := by decide

lemma runDFS_sound : ∀ (rem : List (ℕ × ℕ)) (curPts vm c : ℕ) (V_acc V_rem : Finset (Fin 30)),
    runDFS rem curPts vm c = true →
    (rem.map Prod.fst).Nodup →
    (∀ p ∈ rem, ∃ h : p.1 < 30, ∀ i : Fin 25, p.2.testBit i.val = decide (zP i ⟨p.1, h⟩)) →
    (∀ i : Fin 25, curPts.testBit i.val = decide (∀ k ∈ V_acc, zP i k)) →
    (∀ k : Fin 30, vm.testBit k.val = decide (k ∈ V_acc)) →
    c = V_acc.card →
    (∀ k ∈ V_acc, k.val ∉ rem.map Prod.fst) →
    (∀ k ∈ V_rem, k.val ∈ rem.map Prod.fst) →
    (Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ V_acc ∪ V_rem, zP i k)).card < 5 ∨
    ∃ curPts' vm',
      (∀ i : Fin 25, curPts'.testBit i.val = decide (∀ k ∈ V_acc ∪ V_rem, zP i k)) ∧
      (∀ k : Fin 30, vm'.testBit k.val = decide (k ∈ V_acc ∪ V_rem)) ∧
      checkLeaf curPts' vm' (V_acc ∪ V_rem).card = true := by
  intro rem
  induction rem with
  | nil =>
    intro curPts vm c V_acc V_rem h _ _ hcur hvm hc _ hrem
    have hVrem : V_rem = ∅ := by
      ext k; simp only [Finset.notMem_empty, iff_false]
      intro hk; exact absurd (hrem k hk) (by simp)
    subst hVrem
    simp only [Finset.union_empty]
    exact Or.inr ⟨curPts, vm, hcur, hvm, by simpa [runDFS, hc] using h⟩
  | cons hd rest ih =>
    rcases hd with ⟨j, rm⟩
    intro curPts vm c V_acc V_rem h hnodup hprops hcur hvm hc hdisj hrem
    simp only [runDFS] at h
    by_cases hlt5 : pop25 curPts < 5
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
    · simp only [hlt5, ↓reduceIte, Bool.and_eq_true] at h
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

theorem main_theorem :
  ∀ (U : Finset (Fin 25)) (V : Finset (Fin 30)),
    (∀ p ∈ U, ∀ j ∈ V, zP p j) → U.Nonempty → V.Nonempty →
    let t := U.card
    let c := V.card
    (t*c ≤ 54 ∧ 14*(c+1) ≤ 840/t ∧
      (22 ≤ 840 / t - 14*(c+1) ∨ (t,c) ∈ tilesB ∧ ∀ d : Fin 6,
        (V.filter fun j => Fin.ofNat 6 (j.val/5) = d).card ≤
          (if (t,c) = (10,5) ∨ (t,c) = (11,4) ∨ (t,c) = (13,3) ∨ (t,c) = (16,2) ∨ 17 ≤ t then 1 else 2))) ∧
    ∀ S : Finset (Fin 25), (∀ q ∈ S, q ∉ U) → t = 6 → c = 8 ∨ c = 9 →
      ∑ q ∈ S, (2 - ∑ k ∈ V, if zP q k then (0 : ℤ) else 1) ≤ 3*(9 - (c : ℤ)) := by
  dsimp only
  intro U V hUV hUne hVne
  have ht1 : 1 ≤ U.card := Finset.Nonempty.card_pos hUne
  have hc1 : 1 ≤ V.card := Finset.Nonempty.card_pos hVne
  by_cases ht4 : U.card ≤ 4
  · have hbonf := biUnion_linesOf_card_ge U
    have hdisj : Disjoint V (U.biUnion linesOf) := by
      rw [Finset.disjoint_left]
      intro j hjV hjU
      simp only [Finset.mem_biUnion, linesOf, Finset.mem_filter, Finset.mem_univ, true_and] at hjU
      rcases hjU with ⟨p, hpU, hnotz⟩
      exact hnotz (hUV p hpU j hjV)
    have hsum30 : V.card + (U.biUnion linesOf).card ≤ 30 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans (by simp)
    have ht_cases : U.card = 1 ∨ U.card = 2 ∨ U.card = 3 ∨ U.card = 4 := by omega
    constructor
    · rcases ht_cases with h | h | h | h <;> rw [h] at hbonf ⊢ <;> refine ⟨by omega, by omega, Or.inl (by omega)⟩
    · intro S _ ht6 _; omega
  · have ht5 : 5 ≤ U.card := by omega
    by_cases hcoll : ∃ j : Fin 30, ∀ p ∈ U, ¬ zP p j
    · rcases hcoll with ⟨j, hjU⟩
      have hsub : U ⊆ ptsOf j := fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjU p hp⟩
      have hpts5 : (ptsOf j).card = 5 := card_ptsOf j
      have hUeq : U = ptsOf j := Finset.eq_of_subset_of_card_le hsub (by omega)
      have ht5eq : U.card = 5 := by rw [hUeq, hpts5]
      have hVsub : V ⊆ Finset.univ.filter (fun k : Fin 30 => k ≠ j ∧ k.val / 5 = j.val / 5) := by
        intro k hkV
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        apply parallel_of_disjoint j k
        intro p hnotz
        have hpU : p ∈ U := by rw [hUeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotz⟩
        exact hUV p hpU k hkV
      have hc4 : V.card ≤ 4 := (Finset.card_le_card hVsub).trans (card_parallel_other j).le
      constructor
      · rw [ht5eq]; refine ⟨by omega, by omega, Or.inl (by omega)⟩
      · intro S _ ht6 _; omega
    · push Not at hcoll
      have h2 : 1 < U.card := by omega
      rcases Finset.one_lt_card.mp h2 with ⟨p0, hp0, p1, hp1, hne01⟩
      rcases exists_line_through p0 p1 hne01 with ⟨j0, hj0p0, hj0p1⟩
      rcases hcoll j0 with ⟨p2, hp2, hj0p2⟩
      have hnc : ∀ j : Fin 30, ¬ (¬ zP p0 j ∧ ¬ zP p1 j ∧ ¬ zP p2 j) := by
        intro j ⟨h0, h1, h2⟩
        have heq : j = j0 := unique_line_through p0 p1 hne01 j j0 h0 h1 hj0p0 hj0p1
        rw [heq] at h2; exact h2 hj0p2
      set a := ptX p1 - ptX p0
      set b := ptX p2 - ptX p0
      set c := ptY p1 - ptY p0
      set d := ptY p2 - ptY p0
      set x0 := ptX p0
      set y0 := ptY p0
      have hdet : a * d - b * c ≠ 0 := noncollinear_det p0 p1 p2 hnc
      let f := affPt a b c d x0 y0
      let finv := affPtInv a b c d x0 y0
      let g := affLine a b c d x0 y0
      let U' : Finset (Fin 25) := U.image finv
      let V' : Finset (Fin 30) := V.image g
      have hU'card : U'.card = U.card := Finset.card_image_of_injective U (affPtInv_inj a b c d x0 y0 hdet)
      have hV'card : V'.card = V.card := Finset.card_image_of_injective V (affLine_inj a b c d x0 y0 hdet)
      have hU'V' : ∀ p ∈ U', ∀ k ∈ V', zP p k := by
        intro p hp k hk
        rcases Finset.mem_image.mp hp with ⟨p', hp'U, rfl⟩
        rcases Finset.mem_image.mp hk with ⟨k', hk'V, rfl⟩
        have h1 := (affLine_preserves_zP a b c d x0 y0 hdet (affPtInv a b c d x0 y0 p') k').mp
        rw [affPt_right_inv a b c d x0 y0 hdet] at h1
        exact h1 (hUV p' hp'U k' hk'V)
      have h051 := affPt_0_5_1 p0 p1 p2
      have h0U' : (0 : Fin 25) ∈ U' := by
        refine Finset.mem_image.mpr ⟨p0, hp0, ?_⟩
        dsimp only [finv]
        rw [← h051.1]; exact affPt_left_inv a b c d x0 y0 hdet 0
      have h5U' : (5 : Fin 25) ∈ U' := by
        refine Finset.mem_image.mpr ⟨p1, hp1, ?_⟩
        dsimp only [finv]
        rw [← h051.2.1]; exact affPt_left_inv a b c d x0 y0 hdet 5
      have h1U' : (1 : Fin 25) ∈ U' := by
        refine Finset.mem_image.mpr ⟨p2, hp2, ?_⟩
        dsimp only [finv]
        rw [← h051.2.2]; exact affPt_left_inv a b c d x0 y0 hdet 1
      have hV'L15 : ∀ k ∈ V', k.val ∈ L15_pairs.map Prod.fst :=
        fun k hk => L15_complete k (hU'V' 0 h0U' k hk) (hU'V' 1 h1U' k hk) (hU'V' 5 h5U' k hk)
      have hcur0 : ∀ i : Fin 25, (33554431 : ℕ).testBit i.val = decide (∀ k ∈ (∅ : Finset (Fin 30)), zP i k) := by
        intro i; simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, decide_true]
        revert i; decide
      have hvm0 : ∀ k : Fin 30, (0 : ℕ).testBit k.val = decide (k ∈ (∅ : Finset (Fin 30))) := by
        intro k; simp
      have hdfs := runDFS_sound L15_pairs 33554431 0 0 ∅ V' dfs_verified L15_nodup L15_props hcur0 hvm0 rfl (by simp) hV'L15
      simp only [Finset.empty_union] at hdfs
      have hU'sub : U' ⊆ Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ V', zP i k) :=
        fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => hU'V' p hp k hk⟩
      have hcard_ge5 : 5 ≤ (Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ V', zP i k)).card := by
        have := Finset.card_le_card hU'sub; omega
      rcases hdfs with hlt5 | ⟨curPts', vm', hcur', hvm', hleaf⟩
      · omega
      · have htmax_eq : pop25 curPts' = (Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ V', zP i k)).card := by
          rw [pop25_eq_card]; apply congrArg Finset.card; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcur' i, decide_eq_true_eq]
        have htmax_ge : U.card ≤ pop25 curPts' := by
          rw [htmax_eq, ← hU'card]; exact Finset.card_le_card hU'sub
        have hc_ne0 : V'.card ≠ 0 := by omega
        have htmax_ge5 : 5 ≤ pop25 curPts' := by omega
        unfold checkLeaf at hleaf
        dsimp only at hleaf
        have hcond : (V'.card == 0 || pop25 curPts' < 5) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; exact ⟨hc_ne0, by omega⟩
        rw [hcond] at hleaf
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hleaf
        have hcheckT := checkUpTo_sound V'.card (maxClass vm') (pop25 curPts') U.card hleaf.1 ht5 htmax_ge
        rw [hV'card] at hcheckT
        unfold checkT at hcheckT
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcheckT
        have hclass_le : ∀ dir : Fin 6, (V.filter (fun j => Fin.ofNat 6 (j.val / 5) = dir)).card ≤ maxClass vm' := by
          intro dir
          let dir' := affDir a b c d dir
          have hmap : (V.filter (fun j => Fin.ofNat 6 (j.val / 5) = dir)).image g ⊆
              Finset.univ.filter (fun k : Fin 30 => Fin.ofNat 6 (k.val / 5) = dir' ∧ vm'.testBit k.val = true) := by
            intro k hk
            rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
            rcases Finset.mem_filter.mp hj with ⟨hjV, hjdir⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · rw [affLine_dir, hjdir]
            · rw [hvm']; simp [V', Finset.mem_image_of_mem g hjV]
          calc (V.filter (fun j => Fin.ofNat 6 (j.val / 5) = dir)).card
            _ = ((V.filter (fun j => Fin.ofNat 6 (j.val / 5) = dir)).image g).card :=
                (Finset.card_image_of_injective _ (affLine_inj a b c d x0 y0 hdet)).symm
            _ ≤ (Finset.univ.filter (fun k : Fin 30 => Fin.ofNat 6 (k.val / 5) = dir' ∧ vm'.testBit k.val = true)).card :=
                Finset.card_le_card hmap
            _ ≤ maxClass vm' := maxClass_ge vm' dir'
        constructor
        · refine ⟨hcheckT.1.1, hcheckT.1.2, ?_⟩
          rcases hcheckT.2 with hloss | ⟨htile, hcap⟩
          · exact Or.inl hloss
          · right
            have htile_mem : (U.card, V.card) ∈ tilesB := by
              rcases List.any_eq_true.mp htile with ⟨x, hx, heq⟩
              rw [beq_iff_eq] at heq; exact heq ▸ hx
            refine ⟨htile_mem, fun dir => ?_⟩
            rw [← capB_eq]
            exact (hclass_le dir).trans hcap
        · intro S hSU ht6 hc89
          have htmax_le6 : pop25 curPts' ≤ 6 := by
            by_contra hgt6
            have h7 := checkUpTo_sound V'.card (maxClass vm') (pop25 curPts') 7 hleaf.1 (by omega) (by omega)
            unfold checkT at h7
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h7
            omega
          have htmax6 : pop25 curPts' = 6 := by omega
          have hU'eq : U' = Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ V', zP i k) :=
            Finset.eq_of_subset_of_card_le hU'sub (by rw [← htmax_eq, htmax6, hU'card, ht6])
          have hcurU' : ∀ i : Fin 25, curPts'.testBit i.val = true ↔ i ∈ U' := by
            intro i; rw [hcur' i, hU'eq]; simp
          have hok2 := hleaf.2
          have hcond2 : (pop25 curPts' == 6) = true ∧ (V'.card == 8 || V'.card == 9) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq]; exact ⟨htmax6, by omega⟩
          simp only [hcond2.1, hcond2.2, and_self, ↓reduceIte, decide_eq_true_eq] at hok2
          rw [part2Aux_eq] at hok2
          let S' : Finset (Fin 25) := S.image finv
          have hS'disj : ∀ q ∈ S', q ∉ U' := by
            intro q hq hqU'
            rcases Finset.mem_image.mp hq with ⟨q0, hq0S, rfl⟩
            rcases Finset.mem_image.mp hqU' with ⟨u0, hu0U, heq⟩
            exact hSU q0 hq0S (affPtInv_inj a b c d x0 y0 hdet heq ▸ hu0U)
          have hsum_eq : ∑ q ∈ S, (2 - ∑ k ∈ V, if zP q k then (0 : ℤ) else 1) =
              ∑ q ∈ S', (2 - ((Finset.univ.filter (fun k : Fin 30 => vm'.testBit k.val = true ∧ ¬ zP q k)).card : ℤ)) := by
            rw [Finset.sum_image (fun x _ y _ hxy => affPtInv_inj a b c d x0 y0 hdet hxy)]
            refine Finset.sum_congr rfl fun q _ => ?_
            apply congrArg (2 - ·)
            have hinner : (∑ k ∈ V, if zP q k then (0 : ℤ) else 1) =
                ((V.filter (fun k => ¬ zP q k)).card : ℤ) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [hinner]
            have hcard_eq : (V.filter (fun k => ¬ zP q k)).card =
                (Finset.univ.filter (fun k : Fin 30 => vm'.testBit k.val = true ∧ ¬ zP (finv q) k)).card := by
              refine Finset.card_bij (fun k _ => g k) ?_ ?_ ?_
              · intro k hk
                rcases Finset.mem_filter.mp hk with ⟨hkV, hnotz⟩
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
                · rw [hvm']; simp [V', Finset.mem_image_of_mem g hkV]
                · intro hz
                  have h1 := (affLine_preserves_zP a b c d x0 y0 hdet (affPtInv a b c d x0 y0 q) k).mpr hz
                  rw [affPt_right_inv a b c d x0 y0 hdet] at h1
                  exact hnotz h1
              · intro k1 _ k2 _ heq; exact affLine_inj a b c d x0 y0 hdet heq
              · intro k hk
                rcases Finset.mem_filter.mp hk with ⟨_, htb, hnotz⟩
                rw [hvm'] at htb
                have hkV' : k ∈ V' := by simpa using htb
                rcases Finset.mem_image.mp hkV' with ⟨k0, hk0V, rfl⟩
                refine ⟨k0, Finset.mem_filter.mpr ⟨hk0V, ?_⟩, rfl⟩
                intro hz
                have h1 := (affLine_preserves_zP a b c d x0 y0 hdet (affPtInv a b c d x0 y0 q) k0).mp
                rw [affPt_right_inv a b c d x0 y0 hdet] at h1
                exact hnotz (h1 hz)
            exact congrArg (Nat.cast : ℕ → ℤ) hcard_eq
          rw [hsum_eq]
          have hle_nat : ∑ q ∈ S', (2 - ((Finset.univ.filter (fun k : Fin 30 => vm'.testBit k.val = true ∧ ¬ zP q k)).card : ℤ)) ≤
              ((∑ q : Fin 25, if curPts'.testBit q.val = true then 0
                else let bad := (Finset.univ.filter (fun k : Fin 30 => vm'.testBit k.val = true ∧ ¬ zP q k)).card
                     if bad < 2 then 2 - bad else 0 : ℕ) : ℤ) := by
            rw [Nat.cast_sum]
            calc ∑ q ∈ S', (2 - ((Finset.univ.filter (fun k : Fin 30 => vm'.testBit k.val = true ∧ ¬ zP q k)).card : ℤ))
              _ ≤ ∑ q ∈ S', ((if curPts'.testBit q.val = true then 0
                  else let bad := (Finset.univ.filter (fun k : Fin 30 => vm'.testBit k.val = true ∧ ¬ zP q k)).card
                       if bad < 2 then 2 - bad else 0 : ℕ) : ℤ) := by
                refine Finset.sum_le_sum fun q hq => ?_
                have hqnot : curPts'.testBit q.val = false :=
                  Bool.eq_false_iff.mpr fun ht => hS'disj q hq ((hcurU' q).mp ht)
                simp only [hqnot, Bool.false_eq_true, ↓reduceIte]
                set bad := (Finset.univ.filter (fun k : Fin 30 => vm'.testBit k.val = true ∧ ¬ zP q k)).card
                by_cases hlt2 : bad < 2
                · simp only [hlt2, ↓reduceIte]; omega
                · simp only [hlt2, ↓reduceIte, Nat.cast_zero]; omega
              _ ≤ ∑ q : Fin 25, ((if curPts'.testBit q.val = true then 0
                  else let bad := (Finset.univ.filter (fun k : Fin 30 => vm'.testBit k.val = true ∧ ¬ zP q k)).card
                       if bad < 2 then 2 - bad else 0 : ℕ) : ℤ) := by
                refine Finset.sum_le_univ_sum_of_nonneg fun q => Nat.cast_nonneg _
          have hok2_int : ((∑ q : Fin 25, if curPts'.testBit q.val = true then 0
                else let bad := (Finset.univ.filter (fun k : Fin 30 => vm'.testBit k.val = true ∧ ¬ zP q k)).card
                     if bad < 2 then 2 - bad else 0 : ℕ) : ℤ) ≤ 3 * (9 - (V.card : ℤ)) := by
            have hle9 : V.card ≤ 9 := by omega
            have : (3 * (9 - V'.card) : ℕ) = (3 * (9 - V.card) : ℕ) := by rw [hV'card]
            have hcast : ((3 * (9 - V'.card) : ℕ) : ℤ) = 3 * (9 - (V.card : ℤ)) := by
              rw [hV'card]; omega
            rw [← hcast]
            exact_mod_cast hok2
          exact hle_nat.trans hok2_int

end AG25_3b40

theorem OG.Sfea91c90e016a4e3f8e4691277df6918 : let M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false
let tiles : List (ℕ × ℕ) :=
  [(5,10),(6,8),(6,9),(7,7),(8,5),(8,6),(9,5),(10,4),(10,5),(11,3),
   (11,4),(12,3),(13,3),(14,2),(15,2),(16,2),(17,1),(18,1),(19,1),(20,1)]
let cap := fun u : ℕ × ℕ => if u = (10,5) ∨ u = (11,4) ∨ u = (13,3) ∨ u = (16,2) ∨
  17 ≤ u.1 then 1 else 2
let loss := fun u : ℕ × ℕ => 840 / u.1 - 14*(u.2+1)
∀ (U : Finset (Fin 25)) (V : Finset (Fin 30)),
  (∀ p ∈ U, ∀ j ∈ V, z p j) → U.Nonempty → V.Nonempty →
  let t := U.card
  let c := V.card
  (t*c ≤ 54 ∧ 14*(c+1) ≤ 840/t ∧
    (22 ≤ loss (t,c) ∨ (t,c) ∈ tiles ∧ ∀ d : Fin 6,
      (V.filter fun j => Fin.ofNat 6 (j.val/5) = d).card ≤ cap (t,c))) ∧
  ∀ S : Finset (Fin 25), (∀ q ∈ S, q ∉ U) → t = 6 → c = 8 ∨ c = 9 →
    ∑ q ∈ S, (2 - ∑ k ∈ V, if z q k then (0 : ℤ) else 1) ≤ 3*(9 - (c : ℤ)) := by
  dsimp only
  intro U V hUV hUne hVne
  exact AG25_3b40.main_theorem U V hUV hUne hVne
