import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_514_aux

open PEqualNP.CircuitLowerBounds

private def evalGates (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

private lemma evalGates_length (gs : List Gate) (x : List Bool) :
    (evalGates gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [evalGates]
  | cons g gs ih =>
    simp only [evalGates, List.foldl_cons, List.length_cons]
    change (evalGates gs _).length = _
    rw [ih, List.length_append, List.length_singleton]
    omega

private lemma evalGates_append (gs1 gs2 : List Gate) (x : List Bool) :
    evalGates (gs1 ++ gs2) x = evalGates gs2 (evalGates gs1 x) := by
  simp [evalGates, List.foldl_append]

private lemma getD_append_left {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (h : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private lemma getD_snoc_eq {α : Type*} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  simp [List.getD_eq_getElem?_getD]

private lemma evalGates_getD_of_lt (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (evalGates gs x).getD i false = x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalGates, List.foldl_cons]
    have hlt : i < (x ++ [g.op.eval (g.inputs.map fun k => x.getD k false)]).length := by
      rw [List.length_append, List.length_singleton]; omega
    change (evalGates gs _).getD i false = _
    rw [ih _ hlt, getD_append_left _ _ _ _ hi]

private lemma evalGates_snoc_eq (gs : List Gate) (g : Gate) (x : List Bool) :
    (evalGates (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun k => (evalGates gs x).getD k false) := by
  rw [evalGates_append]
  simp only [evalGates, List.foldl_cons, List.foldl_nil]
  have hlen : (evalGates gs x).length = x.length + gs.length := evalGates_length gs x
  rw [← hlen]
  exact getD_snoc_eq _ _ _

private structure F2Build (r : ℕ) where
  gates : List Gate
  hfan : ∀ g ∈ gates,
    g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private def wval {r : ℕ} (b : F2Build r) (x : Fin r → Bool) (w : ℕ) : Bool :=
  (evalGates b.gates (List.ofFn x)).getD w false

private def bExtends {r : ℕ} (b1 b2 : F2Build r) : Prop :=
  ∃ suf : List Gate, b2.gates = b1.gates ++ suf

private lemma bExtends_refl {r : ℕ} (b : F2Build r) : bExtends b b :=
  ⟨[], (List.append_nil _).symm⟩

private lemma bExtends_trans {r : ℕ} {b1 b2 b3 : F2Build r}
    (h12 : bExtends b1 b2) (h23 : bExtends b2 b3) : bExtends b1 b3 := by
  rcases h12 with ⟨s1, h1⟩
  rcases h23 with ⟨s2, h2⟩
  exact ⟨s1 ++ s2, by rw [h2, h1, List.append_assoc]⟩

private lemma wval_of_extends {r : ℕ} {b1 b2 : F2Build r} (hext : bExtends b1 b2)
    (x : Fin r → Bool) (w : ℕ) (hw : w < r + b1.gates.length) :
    wval b2 x w = wval b1 x w := by
  rcases hext with ⟨suf, hsuf⟩
  simp only [wval, hsuf, evalGates_append]
  have hlen : (evalGates b1.gates (List.ofFn x)).length = r + b1.gates.length := by
    rw [evalGates_length, List.length_ofFn]
  exact evalGates_getD_of_lt suf _ w (by omega)

private lemma wval_input {r : ℕ} (b : F2Build r) (x : Fin r → Bool) (j : Fin r) :
    wval b x j.val = x j := by
  simp only [wval]
  rw [evalGates_getD_of_lt b.gates (List.ofFn x) j.val (by rw [List.length_ofFn]; exact j.isLt)]
  simp [List.getD_eq_getElem?_getD, j.isLt]

private def addGate {r : ℕ} (b : F2Build r) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    F2Build r × ℕ :=
  (⟨b.gates ++ [g], by
    intro g' hg'
    rw [List.mem_append, List.mem_singleton] at hg'
    rcases hg' with h | rfl
    · exact b.hfan g' h
    · exact hg⟩, r + b.gates.length)

private lemma addGate_extends {r : ℕ} (b : F2Build r) (g : Gate) (hg) :
    bExtends b (addGate b g hg).1 := ⟨[g], rfl⟩

private lemma addGate_len {r : ℕ} (b : F2Build r) (g : Gate) (hg) :
    (addGate b g hg).1.gates.length = b.gates.length + 1 := by
  simp [addGate]

private lemma addGate_wire_lt {r : ℕ} (b : F2Build r) (g : Gate) (hg) :
    (addGate b g hg).2 < r + (addGate b g hg).1.gates.length := by
  simp [addGate]

private lemma addGate_wval {r : ℕ} (b : F2Build r) (g : Gate) (hg) (x : Fin r → Bool) :
    wval (addGate b g hg).1 x (addGate b g hg).2 =
      g.op.eval (g.inputs.map fun k => wval b x k) := by
  simp only [wval, addGate]
  have h := evalGates_snoc_eq b.gates g (List.ofFn x)
  rwa [List.length_ofFn] at h

private def addFalse {r : ℕ} (b : F2Build r) : F2Build r × ℕ :=
  addGate b ⟨GateOp.or, []⟩ ⟨Or.inr (Or.inl rfl), by simp⟩

private def addNot {r : ℕ} (b : F2Build r) (w : ℕ) : F2Build r × ℕ :=
  addGate b ⟨GateOp.not, [w]⟩ ⟨Or.inr (Or.inr rfl), by simp⟩

private def addAnd {r : ℕ} (b : F2Build r) (w1 w2 : ℕ) : F2Build r × ℕ :=
  addGate b ⟨GateOp.and, [w1, w2]⟩ ⟨Or.inl rfl, by simp⟩

private def addOr {r : ℕ} (b : F2Build r) (w1 w2 : ℕ) : F2Build r × ℕ :=
  addGate b ⟨GateOp.or, [w1, w2]⟩ ⟨Or.inr (Or.inl rfl), by simp⟩

private lemma addFalse_wval {r : ℕ} (b : F2Build r) (x : Fin r → Bool) :
    wval (addFalse b).1 x (addFalse b).2 = false := by
  simp [addFalse, addGate_wval, GateOp.eval]

private lemma addNot_wval {r : ℕ} (b : F2Build r) (w : ℕ) (x : Fin r → Bool) :
    wval (addNot b w).1 x (addNot b w).2 = !(wval b x w) := by
  simp [addNot, addGate_wval, GateOp.eval]

private lemma addAnd_wval {r : ℕ} (b : F2Build r) (w1 w2 : ℕ) (x : Fin r → Bool) :
    wval (addAnd b w1 w2).1 x (addAnd b w1 w2).2 = (wval b x w1 && wval b x w2) := by
  simp [addAnd, addGate_wval, GateOp.eval]

private lemma addOr_wval {r : ℕ} (b : F2Build r) (w1 w2 : ℕ) (x : Fin r → Bool) :
    wval (addOr b w1 w2).1 x (addOr b w1 w2).2 = (wval b x w1 || wval b x w2) := by
  simp [addOr, addGate_wval, GateOp.eval]

private lemma addFalse_len {r : ℕ} (b : F2Build r) : (addFalse b).1.gates.length = b.gates.length + 1 := addGate_len b _ _
private lemma addNot_len {r : ℕ} (b : F2Build r) (w : ℕ) : (addNot b w).1.gates.length = b.gates.length + 1 := addGate_len b _ _
private lemma addAnd_len {r : ℕ} (b : F2Build r) (w1 w2 : ℕ) : (addAnd b w1 w2).1.gates.length = b.gates.length + 1 := addGate_len b _ _
private lemma addOr_len {r : ℕ} (b : F2Build r) (w1 w2 : ℕ) : (addOr b w1 w2).1.gates.length = b.gates.length + 1 := addGate_len b _ _

private lemma addFalse_wire_lt {r : ℕ} (b : F2Build r) : (addFalse b).2 < r + (addFalse b).1.gates.length := addGate_wire_lt b _ _
private lemma addNot_wire_lt {r : ℕ} (b : F2Build r) (w : ℕ) : (addNot b w).2 < r + (addNot b w).1.gates.length := addGate_wire_lt b _ _
private lemma addAnd_wire_lt {r : ℕ} (b : F2Build r) (w1 w2 : ℕ) : (addAnd b w1 w2).2 < r + (addAnd b w1 w2).1.gates.length := addGate_wire_lt b _ _
private lemma addOr_wire_lt {r : ℕ} (b : F2Build r) (w1 w2 : ℕ) : (addOr b w1 w2).2 < r + (addOr b w1 w2).1.gates.length := addGate_wire_lt b _ _

-- 4-gate XOR: (w1 || w2) && !(w1 && w2)
private def addXor {r : ℕ} (b : F2Build r) (w1 w2 : ℕ) : F2Build r × ℕ :=
  let g1 := addOr b w1 w2
  let g2 := addAnd g1.1 w1 w2
  let g3 := addNot g2.1 g2.2
  addAnd g3.1 g1.2 g3.2

private lemma addXor_spec {r : ℕ} (b : F2Build r) (w1 w2 : ℕ)
    (h1 : w1 < r + b.gates.length) (h2 : w2 < r + b.gates.length) :
    let res := addXor b w1 w2
    bExtends b res.1 ∧
    res.1.gates.length = b.gates.length + 4 ∧
    res.2 < r + res.1.gates.length ∧
    (∀ x : Fin r → Bool, wval res.1 x res.2 = xor (wval b x w1) (wval b x w2)) := by
  let g1 := addOr b w1 w2
  let g2 := addAnd g1.1 w1 w2
  let g3 := addNot g2.1 g2.2
  let g4 := addAnd g3.1 g1.2 g3.2
  have he1 : bExtends b g1.1 := addGate_extends b _ _
  have he2 : bExtends g1.1 g2.1 := addGate_extends g1.1 _ _
  have he3 : bExtends g2.1 g3.1 := addGate_extends g2.1 _ _
  have he4 : bExtends g3.1 g4.1 := addGate_extends g3.1 _ _
  have hl1 : g1.1.gates.length = b.gates.length + 1 := addOr_len b w1 w2
  have hl2 : g2.1.gates.length = b.gates.length + 2 := by rw [show g2.1.gates.length = g1.1.gates.length + 1 from addAnd_len g1.1 w1 w2, hl1]
  have hl3 : g3.1.gates.length = b.gates.length + 3 := by rw [show g3.1.gates.length = g2.1.gates.length + 1 from addNot_len g2.1 g2.2, hl2]
  have hl4 : g4.1.gates.length = b.gates.length + 4 := by rw [show g4.1.gates.length = g3.1.gates.length + 1 from addAnd_len g3.1 g1.2 g3.2, hl3]
  refine ⟨bExtends_trans (bExtends_trans (bExtends_trans he1 he2) he3) he4, hl4,
    addAnd_wire_lt g3.1 g1.2 g3.2, ?_⟩
  intro x
  have hv1 : wval g1.1 x g1.2 = (wval b x w1 || wval b x w2) := addOr_wval b w1 w2 x
  have hv2 : wval g2.1 x g2.2 = (wval b x w1 && wval b x w2) := by
    rw [addAnd_wval, wval_of_extends he1 x w1 h1, wval_of_extends he1 x w2 h2]
  have hv3 : wval g3.1 x g3.2 = !(wval b x w1 && wval b x w2) := by
    rw [addNot_wval, hv2]
  have hv1_3 : wval g3.1 x g1.2 = wval g1.1 x g1.2 :=
    wval_of_extends (bExtends_trans he2 he3) x g1.2 (addGate_wire_lt b _ _)
  change wval g4.1 x g4.2 = _
  rw [addAnd_wval, hv1_3, hv1, hv3]
  cases wval b x w1 <;> cases wval b x w2 <;> rfl

-- ZMod 2 conversion helpers
private def b2z (t : Bool) : ZMod 2 := if t then 1 else 0
private def z2b (z : ZMod 2) : Bool := decide (z = 1)

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma b2z_z2b (z : ZMod 2) : b2z (z2b z) = z := by
  rcases zmod2_cases z with rfl | rfl <;> decide

private lemma b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

private lemma b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by
  cases a <;> cases b <;> decide

-- Linear algebra dimension reduction: reduce d unknowns to k <= min d r unknowns
private lemma reduce_dim {r d : ℕ} (a : Fin r → Fin d → ZMod 2) (b : Fin r → ZMod 2) :
    ∃ (k : ℕ) (a' : Fin r → Fin k → ZMod 2),
      k ≤ min d r ∧
      ∀ x : Fin r → Bool,
        (∃ y : Fin d → ZMod 2, ∀ j : Fin r, x j = true → ∑ i : Fin d, a j i * y i = b j) ↔
        (∃ z : Fin k → ZMod 2, ∀ j : Fin r, x j = true → ∑ c : Fin k, a' j c * z c = b j) := by
  let S : Submodule (ZMod 2) (Fin d → ZMod 2) := Submodule.span (ZMod 2) (Set.range a)
  let k := Module.finrank (ZMod 2) S
  have hk_le_d : k ≤ d := by
    have h := Submodule.finrank_le S
    simpa [Module.finrank_fin_fun] using h
  have hk_le_r : k ≤ r := by
    let L : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
      { toFun := fun c => ∑ j : Fin r, c j • a j
        map_add' := fun c1 c2 => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun s c => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply] }
    have hrange : S ≤ LinearMap.range L := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨Pi.single j 1, ?_⟩
      simp [L, Pi.single_apply]
    calc k = Module.finrank (ZMod 2) S := rfl
      _ ≤ Module.finrank (ZMod 2) (LinearMap.range L) := Submodule.finrank_mono hrange
      _ ≤ Module.finrank (ZMod 2) (Fin r → ZMod 2) := LinearMap.finrank_range_le L
      _ = r := Module.finrank_fin_fun (ZMod 2)
  let B : Module.Basis (Fin k) (ZMod 2) S := Module.finBasis (ZMod 2) S
  let a' : Fin r → Fin k → ZMod 2 := fun j c => B.repr ⟨a j, Submodule.subset_span ⟨j, rfl⟩⟩ c
  have ha_repr : ∀ j : Fin r, ∑ c : Fin k, a' j c • (B c : Fin d → ZMod 2) = a j := by
    intro j
    calc ∑ c : Fin k, a' j c • (B c : Fin d → ZMod 2)
        = ((∑ c : Fin k, a' j c • B c : S) : Fin d → ZMod 2) := by
          simp [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      _ = a j := by
          have h := B.sum_repr ⟨a j, Submodule.subset_span ⟨j, rfl⟩⟩
          exact congrArg Subtype.val h
  refine ⟨k, a', le_min hk_le_d hk_le_r, ?_⟩
  intro x
  constructor
  · rintro ⟨y, hy⟩
    let φ : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => ∑ i : Fin d, v i * y i
        map_add' := fun u v => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun s v => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply] }
    refine ⟨fun c => φ (B c : Fin d → ZMod 2), fun j hxj => ?_⟩
    calc ∑ c : Fin k, a' j c * φ (B c : Fin d → ZMod 2)
        = ∑ c : Fin k, φ (a' j c • (B c : Fin d → ZMod 2)) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [map_smul, smul_eq_mul]
      _ = φ (∑ c : Fin k, a' j c • (B c : Fin d → ZMod 2)) := (map_sum φ _ _).symm
      _ = φ (a j) := by rw [ha_repr j]
      _ = b j := hy j hxj
  · rintro ⟨z, hz⟩
    let ψ : S →ₗ[ZMod 2] ZMod 2 := B.constr (ZMod 2) z
    obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
    let proj : (Fin d → ZMod 2) →ₗ[ZMod 2] S := Submodule.projectionOnto S T hT
    let Ψ : (Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ψ.comp proj
    let y : Fin d → ZMod 2 := fun i => Ψ (Pi.single i 1)
    refine ⟨y, fun j hxj => ?_⟩
    have hde : a j = ∑ i : Fin d, a j i • Pi.single i (1 : ZMod 2) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    have h1 : ∑ i : Fin d, a j i * y i = Ψ (a j) := by
      conv_rhs => rw [hde]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
    rw [h1]
    have hmem : a j ∈ S := Submodule.subset_span ⟨j, rfl⟩
    have hproj : proj (a j) = ⟨a j, hmem⟩ := Submodule.projectionOnto_apply_left hT ⟨a j, hmem⟩
    have h2 : Ψ (a j) = ψ ⟨a j, hmem⟩ := by simp [Ψ, hproj]
    rw [h2]
    have h3 : ⟨a j, hmem⟩ = ∑ c : Fin k, a' j c • B c := (B.sum_repr ⟨a j, hmem⟩).symm
    conv_lhs => rw [h3]
    rw [map_sum]
    calc ∑ c : Fin k, ψ (a' j c • B c)
        = ∑ c : Fin k, a' j c * z c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [map_smul, smul_eq_mul]
          simp [ψ]
      _ = b j := hz j hxj

-- Unsatisfiability iff e_last ∈ span of active augmented rows
private def augRow {r k : ℕ} (a' : Fin r → Fin k → ZMod 2) (b : Fin r → ZMod 2)
    (j : Fin r) (c : Fin (k + 1)) : ZMod 2 :=
  if h : c.val < k then a' j ⟨c.val, h⟩ else b j

private def eLast (k : ℕ) : Fin (k + 1) → ZMod 2 :=
  fun c => if c.val = k then 1 else 0

private lemma unsat_iff_eLast_mem_span {r k : ℕ} (a' : Fin r → Fin k → ZMod 2) (b : Fin r → ZMod 2)
    (x : Fin r → Bool) :
    (¬ ∃ z : Fin k → ZMod 2, ∀ j : Fin r, x j = true → ∑ c : Fin k, a' j c * z c = b j) ↔
      eLast k ∈ Submodule.span (ZMod 2) (Set.image (augRow a' b) {j : Fin r | x j = true}) := by
  let S1 := Submodule.span (ZMod 2) (Set.image (augRow a' b) {j : Fin r | x j = true})
  constructor
  · intro hnosol
    by_contra hnotmem
    -- Separate eLast k from S1 with a linear functional
    obtain ⟨T, hT⟩ := Submodule.exists_isCompl S1
    let proj : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] T := Submodule.projectionOnto T S1 hT.symm
    have hproj_S1 : ∀ w ∈ S1, proj w = 0 := fun w hw =>
      Submodule.projectionOnto_apply_right hT.symm ⟨w, hw⟩
    set t0 : T := proj (eLast k)
    have ht0_ne : t0 ≠ 0 := by
      intro h0
      have hmem : eLast k ∈ S1 := by
        have htop : eLast k ∈ S1 ⊔ T := by rw [hT.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp htop with ⟨s, hs, t, ht, hst⟩
        have hp : proj (eLast k) = ⟨t, ht⟩ := by
          rw [← hst, map_add, hproj_S1 s hs, zero_add]
          exact Submodule.projectionOnto_apply_left hT.symm ⟨t, ht⟩
        have ht0 : (⟨t, ht⟩ : T) = 0 := hp.symm.trans h0
        have ht_val : t = 0 := congrArg Subtype.val ht0
        rw [← hst, ht_val, add_zero]
        exact hs
      exact hnotmem hmem
    let L0 : Submodule (ZMod 2) T := Submodule.span (ZMod 2) ({t0} : Set T)
    obtain ⟨T', hT'⟩ := Submodule.exists_isCompl L0
    let proj2 : T →ₗ[ZMod 2] L0 := Submodule.projectionOnto L0 T' hT'
    let toL0 : ZMod 2 →ₗ[ZMod 2] L0 :=
      LinearMap.codRestrict L0 (LinearMap.toSpanSingleton (ZMod 2) T t0) (fun c => by
        simp only [LinearMap.toSpanSingleton_apply]
        exact Submodule.smul_mem L0 c (Submodule.subset_span (Set.mem_singleton t0)))
    have hbij : Function.Bijective toL0 := by
      constructor
      · intro c1 c2 h
        have hv : c1 • t0 = c2 • t0 := congrArg Subtype.val h
        exact smul_left_injective (ZMod 2) ht0_ne hv
      · rintro ⟨w, hw⟩
        rw [Submodule.mem_span_singleton] at hw
        rcases hw with ⟨c, rfl⟩
        exact ⟨c, rfl⟩
    let e : ZMod 2 ≃ₗ[ZMod 2] L0 := LinearEquiv.ofBijective toL0 hbij
    let φ : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 := e.symm.toLinearMap.comp (proj2.comp proj)
    have hφ_last : φ (eLast k) = 1 := by
      have hp2 : proj2 t0 = ⟨t0, Submodule.subset_span (Set.mem_singleton t0)⟩ :=
        Submodule.projectionOnto_apply_left hT' ⟨t0, Submodule.subset_span (Set.mem_singleton t0)⟩
      have he1 : e 1 = ⟨t0, Submodule.subset_span (Set.mem_singleton t0)⟩ := by
        ext; simp [e, toL0]
      change e.symm (proj2 t0) = 1
      rw [hp2, ← he1, LinearEquiv.symm_apply_apply]
    have hφ_S1 : ∀ w ∈ S1, φ w = 0 := fun w hw => by
      simp only [φ, LinearMap.comp_apply, hproj_S1 w hw, map_zero]
    let z : Fin k → ZMod 2 := fun c => φ (Pi.single ⟨c.val, by omega⟩ 1)
    apply hnosol
    refine ⟨z, fun j hxj => ?_⟩
    have h0 : φ (augRow a' b j) = 0 := hφ_S1 _ (Submodule.subset_span ⟨j, hxj, rfl⟩)
    have hde : augRow a' b j =
        (∑ c : Fin k, a' j c • Pi.single (⟨c.val, by omega⟩ : Fin (k + 1)) (1 : ZMod 2)) +
        b j • eLast k := by
      ext m
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        augRow, eLast]
      by_cases hm : m.val < k
      · simp only [hm, ↓reduceDIte, show m.val ≠ k by omega, ↓reduceIte, mul_zero, add_zero]
        rw [Finset.sum_eq_single ⟨m.val, hm⟩]
        · simp [Fin.ext_iff]
        · intro c _ hc
          have hne : m ≠ ⟨c.val, by omega⟩ := fun h => hc (Fin.ext (congrArg Fin.val h).symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hmk : m.val = k := by omega
        simp only [hm, ↓reduceDIte, hmk, ↓reduceIte, mul_one]
        have hsum0' : ∑ c : Fin k, a' j c * (if ⟨c.val, by omega⟩ = m then (1 : ZMod 2) else 0) = 0 := by
          refine Finset.sum_eq_zero fun c _ => ?_
          have hne : (⟨c.val, by omega⟩ : Fin (k + 1)) ≠ m := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
        have hsum0 : ∑ c : Fin k, a' j c * (if m = ⟨c.val, by omega⟩ then (1 : ZMod 2) else 0) = 0 := by
          refine Finset.sum_eq_zero fun c _ => ?_
          have hne : m ≠ ⟨c.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [hne]
        first | rw [hsum0, zero_add] | rw [hsum0', zero_add]
        simp
    rw [hde, map_add, map_sum, map_smul, hφ_last, smul_eq_mul, mul_one] at h0
    have hsum_eq : ∑ c : Fin k, φ (a' j c • Pi.single (⟨c.val, by omega⟩ : Fin (k + 1)) (1 : ZMod 2)) =
        ∑ c : Fin k, a' j c * z c := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_smul, smul_eq_mul]
    rw [hsum_eq] at h0
    have hchar : ∀ u v : ZMod 2, u + v = 0 → u = v := by
      intro u v huv; rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;> simp_all
    exact hchar _ _ h0
  · intro hmem ⟨z, hz⟩
    let φ : (Fin (k + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => (∑ c : Fin k, v ⟨c.val, by omega⟩ * z c) + v ⟨k, by omega⟩
        map_add' := fun u v => by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
        map_smul' := fun s v => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]; ring }
    have hzero : ∀ w ∈ S1, φ w = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨j, hxj, rfl⟩
        show (∑ c : Fin k, augRow a' b j ⟨c.val, by omega⟩ * z c) + augRow a' b j ⟨k, by omega⟩ = 0
        have h1 : ∀ c : Fin k, augRow a' b j ⟨c.val, by omega⟩ = a' j c := by
          intro c; simp [augRow, c.isLt]
        have h2 : augRow a' b j ⟨k, by omega⟩ = b j := by simp [augRow]
        simp_rw [h1, h2]
        rw [hz j hxj]
        rcases zmod2_cases (b j) with h | h <;> rw [h] <;> decide
      · exact map_zero φ
      · intro u v _ _ hu hv; rw [map_add, hu, hv, add_zero]
      · intro c u _ hu; rw [map_smul, hu, smul_zero]
    have h1 := hzero (eLast k) hmem
    have h2 : φ (eLast k) = 1 := by
      show (∑ c : Fin k, eLast k ⟨c.val, by omega⟩ * z c) + eLast k ⟨k, by omega⟩ = 1
      have hs0 : ∑ c : Fin k, eLast k ⟨c.val, by omega⟩ * z c = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        have hne : c.val ≠ k := by omega
        simp [eLast, hne]
      rw [hs0, zero_add]
      simp [eLast]
    rw [h2] at h1
    exact one_ne_zero h1

-- Boolean echelon table semantics over ZMod 2
private def Echelon (k : ℕ) (P : Fin (k + 1) → Fin (k + 1) → Bool) : Prop :=
  (∀ p c : Fin (k + 1), c.val < p.val → P p c = false) ∧
  (∀ p c : Fin (k + 1), P p p = false → P p c = false)

private def vecOfBool {m : ℕ} (v : Fin m → Bool) : Fin m → ZMod 2 := fun c => b2z (v c)

private def tableSpan (k : ℕ) (P : Fin (k + 1) → Fin (k + 1) → Bool) :
    Submodule (ZMod 2) (Fin (k + 1) → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (fun p : Fin (k + 1) => vecOfBool (P p)))

private lemma eLast_mem_tableSpan_iff (k : ℕ) (P : Fin (k + 1) → Fin (k + 1) → Bool)
    (hech : Echelon k P) :
    eLast k ∈ tableSpan k P ↔ P ⟨k, by omega⟩ ⟨k, by omega⟩ = true := by
  constructor
  · intro hmem
    rw [tableSpan, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨f, hf⟩ := hmem
    have hf' : (∑ i : Fin (k + 1), f i • vecOfBool (P i)) = eLast k := by
      rw [← hf]
      exact (Finsupp.sum_fintype f (fun i c => c • vecOfBool (P i)) (fun _ => zero_smul (ZMod 2) _)).symm
    -- Show by strong induction on q < k that f q • vecOfBool (P q) = 0
    have hzero_lt : ∀ q : ℕ, (hq : q < k) → f ⟨q, by omega⟩ • vecOfBool (P ⟨q, by omega⟩) = 0 := by
      intro q
      induction q using Nat.strong_induction_on with
      | _ q ih =>
        intro hq
        have hcoord := congrFun hf' ⟨q, by omega⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eLast, show q ≠ k by omega, ↓reduceIte] at hcoord
        have hterm : ∑ i : Fin (k + 1), f i * vecOfBool (P i) ⟨q, by omega⟩ =
            f ⟨q, by omega⟩ * vecOfBool (P ⟨q, by omega⟩) ⟨q, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨q, by omega⟩]
          · intro i _ hi
            by_cases hlt : i.val < q
            · have hi0 := congrFun (ih i.val hlt (by omega)) ⟨q, by omega⟩
              simpa [Pi.smul_apply, smul_eq_mul] using hi0
            · have hgt : q < i.val := by
                have : i.val ≠ q := fun h => hi (Fin.ext h)
                omega
              have hP0 : P i ⟨q, by omega⟩ = false := hech.1 i ⟨q, by omega⟩ hgt
              simp [vecOfBool, hP0, b2z]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hterm] at hcoord
        cases hPqq : P ⟨q, by omega⟩ ⟨q, by omega⟩
        · ext c
          simp [vecOfBool, hech.2 ⟨q, by omega⟩ c hPqq, b2z]
        · simp only [vecOfBool, hPqq, b2z, ↓reduceIte, mul_one] at hcoord
          rw [hcoord, zero_smul]
    have hlast := congrFun hf' ⟨k, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eLast, ↓reduceIte] at hlast
    have hterm : ∑ i : Fin (k + 1), f i * vecOfBool (P i) ⟨k, by omega⟩ =
        f ⟨k, by omega⟩ * vecOfBool (P ⟨k, by omega⟩) ⟨k, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨k, by omega⟩]
      · intro i _ hi
        have hlt : i.val < k := by have := i.isLt; have : i.val ≠ k := fun h => hi (Fin.ext h); omega
        have hi0 := congrFun (hzero_lt i.val hlt) ⟨k, by omega⟩
        simpa [Pi.smul_apply, smul_eq_mul] using hi0
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hterm] at hlast
    cases hPkk : P ⟨k, by omega⟩ ⟨k, by omega⟩
    · simp [vecOfBool, hPkk, b2z] at hlast
    · rfl
  · intro htrue
    have heq : vecOfBool (P ⟨k, by omega⟩) = eLast k := by
      ext c
      by_cases hc : c.val = k
      · have hceq : c = ⟨k, by omega⟩ := Fin.ext hc
        rw [hceq]; simp [vecOfBool, htrue, b2z, eLast]
      · have hlt : c.val < k := by omega
        simp [vecOfBool, hech.1 ⟨k, by omega⟩ c hlt, b2z, eLast, hc]
    rw [← heq]
    exact Submodule.subset_span ⟨⟨k, by omega⟩, rfl⟩

-- Pure Boolean one-pivot step (matches circuit semantics!)
private def pivotStepBool {k : ℕ} (p : Fin (k + 1))
    (P : Fin (k + 1) → Fin (k + 1) → Bool) (v : Fin (k + 1) → Bool) :
    (Fin (k + 1) → Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) :=
  let use := v p && P p p
  let ins := v p && !(P p p)
  let P' : Fin (k + 1) → Fin (k + 1) → Bool := fun q c =>
    if q = p then
      if c = p then (P p p || v p)
      else if p.val < c.val then (P p c || (ins && v c))
      else P p c
    else P q c
  let v' : Fin (k + 1) → Bool := fun c =>
    if c = p then false
    else if p.val < c.val then (xor (v c) (use && P p c) && !ins)
    else v c
  (P', v')

private lemma pivotStepBool_spec {k : ℕ} (p : Fin (k + 1))
    (P : Fin (k + 1) → Fin (k + 1) → Bool) (v : Fin (k + 1) → Bool)
    (hech : Echelon k P) (hv_lt : ∀ c : Fin (k + 1), c.val < p.val → v c = false) :
    let res := pivotStepBool p P v
    Echelon k res.1 ∧
    (∀ c : Fin (k + 1), c.val ≤ p.val → res.2 c = false) ∧
    (tableSpan k res.1 ⊔ Submodule.span (ZMod 2) {vecOfBool res.2} =
     tableSpan k P ⊔ Submodule.span (ZMod 2) {vecOfBool v}) := by
  cases hvp : v p
  · -- v p = false: no-op!
    have hPeq : (pivotStepBool p P v).1 = P := by
      funext q c
      simp only [pivotStepBool, hvp]
      by_cases hqp : q = p
      · subst hqp
        by_cases hcp : c = q
        · subst hcp; simp
        · split_ifs <;> simp
      · simp [hqp]
    have hveq : (pivotStepBool p P v).2 = v := by
      funext c
      simp only [pivotStepBool, hvp]
      by_cases hcp : c = p
      · subst hcp; simp [hvp]
      · split_ifs <;> simp
    dsimp only
    rw [hPeq, hveq]
    refine ⟨hech, ?_, rfl⟩
    intro c hc
    by_cases hlt : c.val < p.val
    · exact hv_lt c hlt
    · have hceq : c = p := Fin.ext (by omega)
      rw [hceq]; exact hvp
  · cases hPpp : P p p
    · -- v p = true, P p p = false: insert v into slot p, zero out v!
      have hProw_zero : ∀ c, P p c = false := fun c => hech.2 p c hPpp
      have hPeq : (pivotStepBool p P v).1 = (fun q c => if q = p then v c else P q c) := by
        funext q c
        simp only [pivotStepBool, hvp, hPpp]
        by_cases hqp : q = p
        · subst hqp
          by_cases hcp : c = q
          · subst hcp; simp [hvp]
          · by_cases hlt : q.val < c.val
            · simp [hcp, hlt, hProw_zero c]
            · have hlt' : c.val < q.val := by have : c.val ≠ q.val := fun h => hcp (Fin.ext h); omega
              simp [hcp, hlt, hProw_zero c, hv_lt c hlt']
        · simp [hqp]
      have hveq : (pivotStepBool p P v).2 = (fun _ => false) := by
        funext c
        simp only [pivotStepBool, hvp, hPpp]
        by_cases hcp : c = p
        · simp [hcp]
        · by_cases hlt : p.val < c.val
          · simp [hcp, hlt]
          · have hlt' : c.val < p.val := by have : c.val ≠ p.val := fun h => hcp (Fin.ext h); omega
            simp [hcp, hlt, hv_lt c hlt']
      dsimp only
      rw [hPeq, hveq]
      refine ⟨⟨?_, ?_⟩, fun _ _ => rfl, ?_⟩
      · intro q c hcq
        by_cases hqp : q = p
        · subst hqp; simp [hv_lt c hcq]
        · simp [hqp, hech.1 q c hcq]
      · intro q c hqq
        by_cases hqp : q = p
        · subst hqp; simp [hvp] at hqq
        · simp only [hqp, ↓reduceIte] at hqq ⊢
          exact hech.2 q c hqq
      · apply le_antisymm
        · refine sup_le ?_ ?_
          · rw [tableSpan, Submodule.span_le]
            rintro _ ⟨q, rfl⟩
            by_cases hqp : q = p
            · subst hqp
              dsimp only
              have heq : vecOfBool (fun c => if q = q then v c else P q c) = vecOfBool v := by
                ext c; simp [vecOfBool]
              rw [heq]
              exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
            · dsimp only
              have heq : vecOfBool (fun c => if q = p then v c else P q c) = vecOfBool (P q) := by
                ext c; simp [vecOfBool, hqp]
              rw [heq]
              exact Submodule.mem_sup_left (Submodule.subset_span ⟨q, rfl⟩)
          · rw [Submodule.span_singleton_le_iff_mem]
            have hz : vecOfBool (fun _ : Fin (k + 1) => false) = 0 := by ext c; simp [vecOfBool, b2z]
            rw [hz]; exact Submodule.zero_mem _
        · refine sup_le ?_ ?_
          · rw [tableSpan, Submodule.span_le]
            rintro _ ⟨q, rfl⟩
            by_cases hqp : q = p
            · subst hqp
              dsimp only
              have hz : vecOfBool (P q) = 0 := by ext c; simp [vecOfBool, hProw_zero c, b2z]
              rw [hz]; exact Submodule.zero_mem _
            · refine Submodule.mem_sup_left ?_
              dsimp only
              have heq : vecOfBool (P q) = vecOfBool (fun c => if q = p then v c else P q c) := by
                ext c; simp [vecOfBool, hqp]
              rw [heq]
              exact Submodule.subset_span ⟨q, rfl⟩
          · rw [Submodule.span_singleton_le_iff_mem]
            refine Submodule.mem_sup_left ?_
            have heq : vecOfBool v = vecOfBool (fun c => if p = p then v c else P p c) := by
              ext c; simp [vecOfBool]
            rw [heq]
            exact Submodule.subset_span ⟨p, rfl⟩
    · -- v p = true, P p p = true: XOR P p into v!
      have hPeq : (pivotStepBool p P v).1 = P := by
        funext q c
        simp only [pivotStepBool, hvp, hPpp]
        by_cases hqp : q = p
        · subst hqp
          by_cases hcp : c = q
          · subst hcp; simp [hPpp]
          · split_ifs <;> simp
        · simp [hqp]
      have hv_add : vecOfBool (pivotStepBool p P v).2 = vecOfBool v + vecOfBool (P p) := by
        ext c
        simp only [pivotStepBool, hvp, hPpp, vecOfBool, Pi.add_apply]
        by_cases hcp : c = p
        · subst hcp; simp [hvp, hPpp, b2z]; decide
        · by_cases hlt : p.val < c.val
          · simp only [hcp, hlt, ↓reduceIte, Bool.and_true, Bool.not_true, Bool.and_false,
              Bool.not_false]
            exact b2z_xor (v c) (P p c)
          · have hlt' : c.val < p.val := by have : c.val ≠ p.val := fun h => hcp (Fin.ext h); omega
            simp [hcp, hlt, hech.1 p c hlt', b2z]
      dsimp only
      rw [hPeq]
      refine ⟨hech, ?_, ?_⟩
      · intro c hc
        simp only [pivotStepBool, hvp, hPpp]
        by_cases hcp : c = p
        · simp [hcp]
        · have hlt : c.val < p.val := by have : c.val ≠ p.val := fun h => hcp (Fin.ext h); omega
          have hnot : ¬ (p.val < c.val) := by omega
          simp [hcp, hnot, hv_lt c hlt]
      · rw [hv_add]
        have hPmem : vecOfBool (P p) ∈ tableSpan k P := Submodule.subset_span ⟨p, rfl⟩
        apply le_antisymm
        · refine sup_le le_sup_left ?_
          rw [Submodule.span_singleton_le_iff_mem]
          exact add_mem
            (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
            (Submodule.mem_sup_left hPmem)
        · refine sup_le le_sup_left ?_
          rw [Submodule.span_singleton_le_iff_mem]
          have hback : (vecOfBool v + vecOfBool (P p)) + vecOfBool (P p) = vecOfBool v := by
            ext c; simp only [Pi.add_apply, vecOfBool]
            cases v c <;> cases P p c <;> decide
          have hmem' : (vecOfBool v + vecOfBool (P p)) + vecOfBool (P p) ∈
              tableSpan k P ⊔ Submodule.span (ZMod 2) {vecOfBool v + vecOfBool (P p)} :=
            add_mem
              (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
              (Submodule.mem_sup_left hPmem)
          rwa [hback] at hmem'

-- Circuit implementation of pivotStepBool for a single pivot p
private def colUpdateBuild {r k : ℕ} (p : Fin (k + 1)) (useW insW nInsW : ℕ) :
    List (Fin (k + 1)) → F2Build r →
      (Fin (k + 1) → Fin (k + 1) → ℕ) → (Fin (k + 1) → ℕ) →
      F2Build r × (Fin (k + 1) → Fin (k + 1) → ℕ) × (Fin (k + 1) → ℕ)
  | [], b, P, v => (b, P, v)
  | c :: rest, b, P, v =>
    -- 2 gates for P'[p][c] = P[p][c] || (ins && v[c])
    let g1 := addAnd b insW (v c)
    let g2 := addOr g1.1 (P p c) g1.2
    -- 6 gates for v'[c] = (v[c] XOR (use && P[p][c])) && nIns
    let g3 := addAnd g2.1 useW (P p c)
    let g4 := addXor g3.1 (v c) g3.2
    let g5 := addAnd g4.1 g4.2 nInsW
    let P' : Fin (k + 1) → Fin (k + 1) → ℕ := fun q c' => if q = p ∧ c' = c then g2.2 else P q c'
    let v' : Fin (k + 1) → ℕ := fun c' => if c' = c then g5.2 else v c'
    colUpdateBuild p useW insW nInsW rest g5.1 P' v'

private lemma colUpdateBuild_spec {r k : ℕ} (p : Fin (k + 1)) (useW insW nInsW : ℕ)
    (cs : List (Fin (k + 1))) (hnodup : cs.Nodup)
    (b : F2Build r) (P : Fin (k + 1) → Fin (k + 1) → ℕ) (v : Fin (k + 1) → ℕ)
    (huse : useW < r + b.gates.length) (hins : insW < r + b.gates.length)
    (hnins : nInsW < r + b.gates.length)
    (hP : ∀ q c, P q c < r + b.gates.length) (hv : ∀ c, v c < r + b.gates.length) :
    let res := colUpdateBuild p useW insW nInsW cs b P v
    bExtends b res.1 ∧
    res.1.gates.length = b.gates.length + 8 * cs.length ∧
    (∀ q c, res.2.1 q c < r + res.1.gates.length) ∧
    (∀ c, res.2.2 c < r + res.1.gates.length) ∧
    (∀ x : Fin r → Bool,
      (∀ q c, wval res.1 x (res.2.1 q c) =
        if q = p ∧ c ∈ cs then (wval b x (P p c) || (wval b x insW && wval b x (v c)))
        else wval b x (P q c)) ∧
      (∀ c, wval res.1 x (res.2.2 c) =
        if c ∈ cs then (xor (wval b x (v c)) (wval b x useW && wval b x (P p c)) && wval b x nInsW)
        else wval b x (v c))) := by
  induction cs generalizing b P v with
  | nil =>
    refine ⟨bExtends_refl b, by simp [colUpdateBuild], hP, hv, ?_⟩
    intro x; simp [colUpdateBuild]
  | cons c0 rest ih =>
    simp only [colUpdateBuild]
    rw [List.nodup_cons] at hnodup
    obtain ⟨hc0_notin, hrest_nd⟩ := hnodup
    let g1 := addAnd b insW (v c0)
    let g2 := addOr g1.1 (P p c0) g1.2
    let g3 := addAnd g2.1 useW (P p c0)
    have he1 : bExtends b g1.1 := addGate_extends b _ _
    have he2 : bExtends g1.1 g2.1 := addGate_extends g1.1 _ _
    have he3 : bExtends g2.1 g3.1 := addGate_extends g2.1 _ _
    have hl1 : g1.1.gates.length = b.gates.length + 1 := addAnd_len b insW (v c0)
    have hl2 : g2.1.gates.length = b.gates.length + 2 := by rw [show g2.1.gates.length = g1.1.gates.length + 1 from addOr_len g1.1 (P p c0) g1.2, hl1]
    have hl3 : g3.1.gates.length = b.gates.length + 3 := by rw [show g3.1.gates.length = g2.1.gates.length + 1 from addAnd_len g2.1 useW (P p c0), hl2]
    have hvc0_3 : v c0 < r + g3.1.gates.length := by have := hv c0; omega
    have hg3_lt : g3.2 < r + g3.1.gates.length := addGate_wire_lt g2.1 _ _
    obtain ⟨he4, hl4, hg4_lt, hval4⟩ := addXor_spec g3.1 (v c0) g3.2 hvc0_3 hg3_lt
    let g4 := addXor g3.1 (v c0) g3.2
    let g5 := addAnd g4.1 g4.2 nInsW
    have he5 : bExtends g4.1 g5.1 := addGate_extends g4.1 _ _
    have he_step : bExtends b g5.1 :=
      bExtends_trans (bExtends_trans (bExtends_trans (bExtends_trans he1 he2) he3) he4) he5
    have hl5 : g5.1.gates.length = b.gates.length + 8 := by
      have hl4' : g4.1.gates.length = g3.1.gates.length + 4 := hl4
      have hl5' : g5.1.gates.length = g4.1.gates.length + 1 := addGate_len g4.1 _ _
      omega
    let P' : Fin (k + 1) → Fin (k + 1) → ℕ := fun q c' => if q = p ∧ c' = c0 then g2.2 else P q c'
    let v' : Fin (k + 1) → ℕ := fun c' => if c' = c0 then g5.2 else v c'
    have hg2_lt : g2.2 < r + g2.1.gates.length := addGate_wire_lt g1.1 _ _
    have hg5_lt : g5.2 < r + g5.1.gates.length := addGate_wire_lt g4.1 _ _
    have hP' : ∀ q c, P' q c < r + g5.1.gates.length := by
      intro q c; by_cases h : q = p ∧ c = c0
      · simp only [P', h, and_self, ↓reduceIte]; omega
      · simp only [P', h, ↓reduceIte]; have := hP q c; omega
    have hv' : ∀ c, v' c < r + g5.1.gates.length := by
      intro c; by_cases h : c = c0
      · simp only [v', h, ↓reduceIte]; exact hg5_lt
      · simp only [v', h, ↓reduceIte]; have := hv c; omega
    obtain ⟨hext_r, hlen_r, hP_r, hv_r, hval_r⟩ :=
      ih hrest_nd g5.1 P' v' (by omega) (by omega) (by omega) hP' hv'
    refine ⟨bExtends_trans he_step hext_r, by rw [hlen_r, hl5, List.length_cons]; omega, hP_r, hv_r, ?_⟩
    intro x
    have hv_g2 : wval g5.1 x g2.2 = (wval b x (P p c0) || (wval b x insW && wval b x (v c0))) := by
      rw [wval_of_extends (bExtends_trans (bExtends_trans he3 he4) he5) x g2.2 hg2_lt,
          addOr_wval, wval_of_extends he1 x (P p c0) (hP p c0), addAnd_wval]
    have hv_g3 : wval g3.1 x g3.2 = (wval b x useW && wval b x (P p c0)) := by
      rw [addAnd_wval, wval_of_extends (bExtends_trans he1 he2) x useW huse,
          wval_of_extends (bExtends_trans he1 he2) x (P p c0) (hP p c0)]
    have hv_g5 : wval g5.1 x g5.2 =
        (xor (wval b x (v c0)) (wval b x useW && wval b x (P p c0)) && wval b x nInsW) := by
      rw [addAnd_wval, hval4 x,
          wval_of_extends (bExtends_trans (bExtends_trans he1 he2) he3) x (v c0) (hv c0),
          hv_g3, wval_of_extends (bExtends_trans (bExtends_trans (bExtends_trans he1 he2) he3) he4) x nInsW hnins]
    have huse_5 : wval g5.1 x useW = wval b x useW := wval_of_extends he_step x useW huse
    have hins_5 : wval g5.1 x insW = wval b x insW := wval_of_extends he_step x insW hins
    have hnins_5 : wval g5.1 x nInsW = wval b x nInsW := wval_of_extends he_step x nInsW hnins
    constructor
    · intro q c
      rw [(hval_r x).1 q c, hins_5]
      by_cases hcr : c ∈ rest
      · have hcne : c ≠ c0 := fun h => hc0_notin (h ▸ hcr)
        simp only [List.mem_cons, hcr, or_true, hcne, and_false, ↓reduceIte, P', v']
        by_cases hqp : q = p
        · subst hqp
          simp only [true_and, ↓reduceIte]
          rw [wval_of_extends he_step x (P q c) (hP q c), wval_of_extends he_step x (v c) (hv c)]
        · simp only [hqp, false_and, ↓reduceIte]
          rw [wval_of_extends he_step x (P q c) (hP q c)]
      · simp only [hcr, and_false, ↓reduceIte]
        by_cases hqc : q = p ∧ c = c0
        · rcases hqc with ⟨rfl, rfl⟩
          simp only [P', and_self, ↓reduceIte, List.mem_cons, true_or, hv_g2]
        · have hnot : ¬ (q = p ∧ c ∈ c0 :: rest) := by
            rintro ⟨rfl, hm⟩
            rw [List.mem_cons] at hm
            rcases hm with rfl | hm
            · exact hqc ⟨rfl, rfl⟩
            · exact hcr hm
          simp only [P', hqc, hnot, ↓reduceIte]
          rw [wval_of_extends he_step x (P q c) (hP q c)]
    · intro c
      rw [(hval_r x).2 c, huse_5, hnins_5]
      by_cases hcr : c ∈ rest
      · have hcne : c ≠ c0 := fun h => hc0_notin (h ▸ hcr)
        simp only [List.mem_cons, hcr, or_true, hcne, and_false, ↓reduceIte, P', v']
        rw [wval_of_extends he_step x (v c) (hv c), wval_of_extends he_step x (P p c) (hP p c)]
      · simp only [hcr, ↓reduceIte]
        by_cases hc0 : c = c0
        · subst hc0
          simp only [v', ↓reduceIte, List.mem_cons, true_or, hv_g5]
        · simp only [v', hc0, ↓reduceIte, List.mem_cons, hcr, or_false]
          rw [wval_of_extends he_step x (v c) (hv c)]

private def gtCols (k : ℕ) (p : Fin (k + 1)) : List (Fin (k + 1)) :=
  (List.finRange (k + 1)).filter (fun c => decide (p.val < c.val))

private lemma gtCols_nodup (k : ℕ) (p : Fin (k + 1)) : (gtCols k p).Nodup :=
  (List.nodup_finRange (k + 1)).filter _

private lemma mem_gtCols (k : ℕ) (p c : Fin (k + 1)) : c ∈ gtCols k p ↔ p.val < c.val := by
  simp [gtCols, List.mem_finRange]

private lemma gtCols_length_le (k : ℕ) (p : Fin (k + 1)) : (gtCols k p).length ≤ k := by
  have h1 : (gtCols k p).toFinset = Finset.univ.filter (fun c : Fin (k + 1) => p.val < c.val) := by
    ext c; simp [mem_gtCols]
  rw [← List.toFinset_card_of_nodup (gtCols_nodup k p), h1]
  have hsub : Finset.univ.filter (fun c : Fin (k + 1) => p.val < c.val) ⊆
      Finset.univ.erase p := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact Finset.mem_erase.mpr ⟨fun h => by subst h; omega, Finset.mem_univ _⟩
  calc (Finset.univ.filter (fun c : Fin (k + 1) => p.val < c.val)).card
      ≤ (Finset.univ.erase p).card := Finset.card_le_card hsub
    _ = k := by simp

private def pivotStepBuild {r k : ℕ} (wF : ℕ) (p : Fin (k + 1))
    (b : F2Build r) (P : Fin (k + 1) → Fin (k + 1) → ℕ) (v : Fin (k + 1) → ℕ) :
    F2Build r × (Fin (k + 1) → Fin (k + 1) → ℕ) × (Fin (k + 1) → ℕ) :=
  -- 5 overhead gates
  let gNP := addNot b (P p p)
  let gUse := addAnd gNP.1 (v p) (P p p)
  let gIns := addAnd gUse.1 (v p) gNP.2
  let gNIns := addNot gIns.1 gIns.2
  let gPpp := addOr gNIns.1 (P p p) (v p)
  let resC := colUpdateBuild p gUse.2 gIns.2 gNIns.2 (gtCols k p) gPpp.1 P v
  let P_out : Fin (k + 1) → Fin (k + 1) → ℕ := fun q c =>
    if q = p ∧ c = p then gPpp.2 else resC.2.1 q c
  let v_out : Fin (k + 1) → ℕ := fun c =>
    if c = p then wF else resC.2.2 c
  (resC.1, P_out, v_out)

private lemma pivotStepBuild_spec {r k : ℕ} (wF : ℕ) (p : Fin (k + 1))
    (b : F2Build r) (P : Fin (k + 1) → Fin (k + 1) → ℕ) (v : Fin (k + 1) → ℕ)
    (hwF : wF < r + b.gates.length) (hwF_val : ∀ x, wval b x wF = false)
    (hP : ∀ q c, P q c < r + b.gates.length) (hv : ∀ c, v c < r + b.gates.length) :
    let res := pivotStepBuild wF p b P v
    bExtends b res.1 ∧
    res.1.gates.length ≤ b.gates.length + (8 * k + 5) ∧
    (∀ q c, res.2.1 q c < r + res.1.gates.length) ∧
    (∀ c, res.2.2 c < r + res.1.gates.length) ∧
    (∀ x : Fin r → Bool,
      let step := pivotStepBool p (fun q c => wval b x (P q c)) (fun c => wval b x (v c))
      (∀ q c, wval res.1 x (res.2.1 q c) = step.1 q c) ∧
      (∀ c, wval res.1 x (res.2.2 c) = step.2 c)) := by
  simp only [pivotStepBuild]
  let gNP := addNot b (P p p)
  let gUse := addAnd gNP.1 (v p) (P p p)
  let gIns := addAnd gUse.1 (v p) gNP.2
  let gNIns := addNot gIns.1 gIns.2
  let gPpp := addOr gNIns.1 (P p p) (v p)
  have he1 : bExtends b gNP.1 := addGate_extends b _ _
  have he2 : bExtends gNP.1 gUse.1 := addGate_extends gNP.1 _ _
  have he3 : bExtends gUse.1 gIns.1 := addGate_extends gUse.1 _ _
  have he4 : bExtends gIns.1 gNIns.1 := addGate_extends gIns.1 _ _
  have he5 : bExtends gNIns.1 gPpp.1 := addGate_extends gNIns.1 _ _
  have he_pre : bExtends b gPpp.1 :=
    bExtends_trans (bExtends_trans (bExtends_trans (bExtends_trans he1 he2) he3) he4) he5
  have hl1 : gNP.1.gates.length = b.gates.length + 1 := addNot_len b (P p p)
  have hl2 : gUse.1.gates.length = b.gates.length + 2 := by rw [show gUse.1.gates.length = gNP.1.gates.length + 1 from addAnd_len gNP.1 (v p) (P p p), hl1]
  have hl3 : gIns.1.gates.length = b.gates.length + 3 := by rw [show gIns.1.gates.length = gUse.1.gates.length + 1 from addAnd_len gUse.1 (v p) gNP.2, hl2]
  have hl4 : gNIns.1.gates.length = b.gates.length + 4 := by rw [show gNIns.1.gates.length = gIns.1.gates.length + 1 from addNot_len gIns.1 gIns.2, hl3]
  have hl5 : gPpp.1.gates.length = b.gates.length + 5 := by rw [show gPpp.1.gates.length = gNIns.1.gates.length + 1 from addOr_len gNIns.1 (P p p) (v p), hl4]
  have hUse_lt : gUse.2 < r + gPpp.1.gates.length := by
    have h : gUse.2 < r + gUse.1.gates.length := addAnd_wire_lt gNP.1 (v p) (P p p); omega
  have hIns_lt : gIns.2 < r + gPpp.1.gates.length := by
    have h : gIns.2 < r + gIns.1.gates.length := addAnd_wire_lt gUse.1 (v p) gNP.2; omega
  have hNIns_lt : gNIns.2 < r + gPpp.1.gates.length := by
    have h : gNIns.2 < r + gNIns.1.gates.length := addNot_wire_lt gIns.1 gIns.2; omega
  have hP5 : ∀ q c, P q c < r + gPpp.1.gates.length := fun q c => by have := hP q c; omega
  have hv5 : ∀ c, v c < r + gPpp.1.gates.length := fun c => by have := hv c; omega
  obtain ⟨heC, hlC, hPC, hvC, hvalC⟩ :=
    colUpdateBuild_spec p gUse.2 gIns.2 gNIns.2 (gtCols k p) (gtCols_nodup k p)
      gPpp.1 P v hUse_lt hIns_lt hNIns_lt hP5 hv5
  let resC := colUpdateBuild p gUse.2 gIns.2 gNIns.2 (gtCols k p) gPpp.1 P v
  have hgtlen := gtCols_length_le k p
  have hgPpp_lt : gPpp.2 < r + gPpp.1.gates.length := addOr_wire_lt gNIns.1 (P p p) (v p)
  have hlC' : resC.1.gates.length = gPpp.1.gates.length + 8 * (gtCols k p).length := hlC
  refine ⟨bExtends_trans he_pre heC, ?_, ?_, ?_, ?_⟩
  · change resC.1.gates.length ≤ _; omega
  · intro q c; by_cases h : q = p ∧ c = p
    · simp only [h, and_self, ↓reduceIte]; change gPpp.2 < r + resC.1.gates.length; omega
    · simp only [h, ↓reduceIte]; exact hPC q c
  · intro c; by_cases h : c = p
    · simp only [h, ↓reduceIte]; change wF < r + resC.1.gates.length; omega
    · simp only [h, ↓reduceIte]; exact hvC c
  · intro x
    have hv_Use : wval gPpp.1 x gUse.2 = (wval b x (v p) && wval b x (P p p)) := by
      rw [wval_of_extends (bExtends_trans (bExtends_trans he3 he4) he5) x gUse.2 (addGate_wire_lt gNP.1 _ _),
          addAnd_wval, wval_of_extends he1 x (v p) (hv p), wval_of_extends he1 x (P p p) (hP p p)]
    have hv_Ins : wval gPpp.1 x gIns.2 = (wval b x (v p) && !(wval b x (P p p))) := by
      rw [wval_of_extends (bExtends_trans he4 he5) x gIns.2 (addGate_wire_lt gUse.1 _ _),
          addAnd_wval, wval_of_extends (bExtends_trans he1 he2) x (v p) (hv p),
          wval_of_extends he2 x gNP.2 (addGate_wire_lt b _ _), addNot_wval]
    have hv_NIns : wval gPpp.1 x gNIns.2 = !(wval b x (v p) && !(wval b x (P p p))) := by
      rw [wval_of_extends he5 x gNIns.2 (addGate_wire_lt gIns.1 _ _),
          addNot_wval, ← wval_of_extends (bExtends_trans he4 he5) x gIns.2 (addGate_wire_lt gUse.1 _ _),
          hv_Ins]
    have hv_Ppp : wval resC.1 x gPpp.2 = (wval b x (P p p) || wval b x (v p)) := by
      rw [wval_of_extends heC x gPpp.2 hgPpp_lt, addOr_wval,
          wval_of_extends (bExtends_trans (bExtends_trans (bExtends_trans he1 he2) he3) he4) x (P p p) (hP p p),
          wval_of_extends (bExtends_trans (bExtends_trans (bExtends_trans he1 he2) he3) he4) x (v p) (hv p)]
    constructor
    · intro q c
      dsimp only [pivotStepBool]
      by_cases hqp : q = p
      · subst hqp
        by_cases hcp : c = q
        · subst hcp
          simp only [and_self, ↓reduceIte]
          exact hv_Ppp
        · simp only [hcp, and_false, ↓reduceIte]
          rw [(hvalC x).1 q c, hv_Ins]
          simp only [true_and, mem_gtCols]
          by_cases hlt : q.val < c.val
          · simp only [hlt, ↓reduceIte]
            rw [wval_of_extends he_pre x (P q c) (hP q c), wval_of_extends he_pre x (v c) (hv c)]
          · simp only [hlt, ↓reduceIte]
            rw [wval_of_extends he_pre x (P q c) (hP q c)]
      · simp only [hqp, false_and, ↓reduceIte]
        rw [(hvalC x).1 q c]
        simp only [hqp, false_and, ↓reduceIte]
        rw [wval_of_extends he_pre x (P q c) (hP q c)]
    · intro c
      dsimp only [pivotStepBool]
      by_cases hcp : c = p
      · subst hcp
        simp only [↓reduceIte]
        rw [wval_of_extends (bExtends_trans he_pre heC) x wF hwF, hwF_val x]
      · simp only [hcp, ↓reduceIte]
        rw [(hvalC x).2 c, hv_Use, hv_NIns]
        simp only [mem_gtCols]
        by_cases hlt : p.val < c.val
        · simp only [hlt, ↓reduceIte]
          rw [wval_of_extends he_pre x (v c) (hv c), wval_of_extends he_pre x (P p c) (hP p c)]
        · simp only [hlt, ↓reduceIte]
          rw [wval_of_extends he_pre x (v c) (hv c)]

-- Loop over all pivots p = 0..k for one input vector v
private def insertRowBuild {r k : ℕ} (wF : ℕ) :
    List (Fin (k + 1)) → F2Build r →
      (Fin (k + 1) → Fin (k + 1) → ℕ) → (Fin (k + 1) → ℕ) →
      F2Build r × (Fin (k + 1) → Fin (k + 1) → ℕ) × (Fin (k + 1) → ℕ)
  | [], b, P, v => (b, P, v)
  | p :: rest, b, P, v =>
    let res1 := pivotStepBuild wF p b P v
    insertRowBuild wF rest res1.1 res1.2.1 res1.2.2

private def insertRowBool {k : ℕ} :
    List (Fin (k + 1)) → (Fin (k + 1) → Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) →
      (Fin (k + 1) → Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)
  | [], P, v => (P, v)
  | p :: rest, P, v =>
    let res1 := pivotStepBool p P v
    insertRowBool rest res1.1 res1.2

private lemma insertRowBuild_spec {r k : ℕ} (wF : ℕ) (ps : List (Fin (k + 1)))
    (b : F2Build r) (P : Fin (k + 1) → Fin (k + 1) → ℕ) (v : Fin (k + 1) → ℕ)
    (hwF : wF < r + b.gates.length) (hwF_val : ∀ x, wval b x wF = false)
    (hP : ∀ q c, P q c < r + b.gates.length) (hv : ∀ c, v c < r + b.gates.length) :
    let res := insertRowBuild wF ps b P v
    bExtends b res.1 ∧
    res.1.gates.length ≤ b.gates.length + ps.length * (8 * k + 5) ∧
    (∀ q c, res.2.1 q c < r + res.1.gates.length) ∧
    (∀ c, res.2.2 c < r + res.1.gates.length) ∧
    (∀ x : Fin r → Bool,
      let step := insertRowBool ps (fun q c => wval b x (P q c)) (fun c => wval b x (v c))
      (∀ q c, wval res.1 x (res.2.1 q c) = step.1 q c) ∧
      (∀ c, wval res.1 x (res.2.2 c) = step.2 c)) := by
  induction ps generalizing b P v with
  | nil =>
    refine ⟨bExtends_refl b, by simp [insertRowBuild], hP, hv, ?_⟩
    intro x; simp [insertRowBuild, insertRowBool]
  | cons p rest ih =>
    simp only [insertRowBuild]
    obtain ⟨he1, hl1, hP1, hv1, hval1⟩ := pivotStepBuild_spec wF p b P v hwF hwF_val hP hv
    let res1 := pivotStepBuild wF p b P v
    have hwF1 : wF < r + res1.1.gates.length := by
      rcases he1 with ⟨suf, hsuf⟩; rw [hsuf, List.length_append]; omega
    have hwF1_val : ∀ x, wval res1.1 x wF = false := fun x => by
      rw [wval_of_extends he1 x wF hwF, hwF_val x]
    obtain ⟨he2, hl2, hP2, hv2, hval2⟩ := ih res1.1 res1.2.1 res1.2.2 hwF1 hwF1_val hP1 hv1
    have hl1' : res1.1.gates.length ≤ b.gates.length + (8 * k + 5) := hl1
    refine ⟨bExtends_trans he1 he2, ?_, hP2, hv2, ?_⟩
    · simp only [List.length_cons]
      have hl2' : (insertRowBuild wF rest res1.1 res1.2.1 res1.2.2).1.gates.length ≤
          res1.1.gates.length + rest.length * (8 * k + 5) := hl2
      calc (insertRowBuild wF rest res1.1 res1.2.1 res1.2.2).1.gates.length
          ≤ res1.1.gates.length + rest.length * (8 * k + 5) := hl2'
        _ ≤ (b.gates.length + (8 * k + 5)) + rest.length * (8 * k + 5) := by omega
        _ = b.gates.length + (rest.length + 1) * (8 * k + 5) := by ring
    · intro x
      simp only [insertRowBool]
      have hfnP : (fun q c => wval res1.1 x (res1.2.1 q c)) =
          (pivotStepBool p (fun q c => wval b x (P q c)) (fun c => wval b x (v c))).1 := by
        funext q c; exact (hval1 x).1 q c
      have hfnv : (fun c => wval res1.1 x (res1.2.2 c)) =
          (pivotStepBool p (fun q c => wval b x (P q c)) (fun c => wval b x (v c))).2 := by
        funext c; exact (hval1 x).2 c
      have h2 := hval2 x
      rw [hfnP, hfnv] at h2
      exact h2

private lemma insertRowBool_finRange_spec {k : ℕ}
    (P : Fin (k + 1) → Fin (k + 1) → Bool) (v : Fin (k + 1) → Bool)
    (hech : Echelon k P) :
    let res := insertRowBool (List.finRange (k + 1)) P v
    Echelon k res.1 ∧
    tableSpan k res.1 = tableSpan k P ⊔ Submodule.span (ZMod 2) {vecOfBool v} := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ k + 1),
      let ps : List (Fin (k + 1)) := (List.finRange (k + 1)).take m
      let res := insertRowBool ps P v
      Echelon k res.1 ∧
      (∀ c : Fin (k + 1), c.val < m → res.2 c = false) ∧
      tableSpan k res.1 ⊔ Submodule.span (ZMod 2) {vecOfBool res.2} =
        tableSpan k P ⊔ Submodule.span (ZMod 2) {vecOfBool v} := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨hech, fun c hc => by omega, rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨hech_m, hv_m, hspan_m⟩ := ih (by omega)
      have htake : (List.finRange (k + 1)).take (m + 1) =
          (List.finRange (k + 1)).take m ++ [⟨m, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; omega)]
        simp
      have happ : ∀ (l1 l2 : List (Fin (k + 1))) P0 v0,
          insertRowBool (l1 ++ l2) P0 v0 =
            insertRowBool l2 (insertRowBool l1 P0 v0).1 (insertRowBool l1 P0 v0).2 := by
        intro l1
        induction l1 with
        | nil => intro _ _ _; rfl
        | cons a t iht => intro l2 P0 v0; simp only [List.cons_append, insertRowBool]; exact iht l2 _ _
      simp only [htake, happ, insertRowBool]
      obtain ⟨hech', hv', hspan'⟩ := pivotStepBool_spec ⟨m, by omega⟩ _ _ hech_m hv_m
      exact ⟨hech', fun c hc => hv' c (by dsimp; omega), hspan'.trans hspan_m⟩
  obtain ⟨hech_f, hv_f, hspan_f⟩ := hprefix (k + 1) (le_refl _)
  have htake_all : (List.finRange (k + 1)).take (k + 1) = List.finRange (k + 1) := by
    rw [List.take_of_length_le (by simp)]
  simp only [htake_all] at hech_f hv_f hspan_f
  have hv_zero : vecOfBool (insertRowBool (List.finRange (k + 1)) P v).2 = 0 := by
    ext c; simp [vecOfBool, hv_f c c.isLt, b2z]
  rw [hv_zero, Submodule.span_zero_singleton, sup_bot_eq] at hspan_f
  exact ⟨hech_f, hspan_f⟩

-- Process all r rows
private def processRowsBuild {r k : ℕ} (wF : ℕ) (a' : Fin r → Fin k → ZMod 2) (b_rhs : Fin r → ZMod 2) :
    List (Fin r) → F2Build r → (Fin (k + 1) → Fin (k + 1) → ℕ) →
      F2Build r × (Fin (k + 1) → Fin (k + 1) → ℕ)
  | [], b, P => (b, P)
  | j :: rest, b, P =>
    let v : Fin (k + 1) → ℕ := fun c => if z2b (augRow a' b_rhs j c) then j.val else wF
    let res1 := insertRowBuild wF (List.finRange (k + 1)) b P v
    processRowsBuild wF a' b_rhs rest res1.1 res1.2.1

private def processRowsBool {r k : ℕ} (a' : Fin r → Fin k → ZMod 2) (b_rhs : Fin r → ZMod 2)
    (x : Fin r → Bool) :
    List (Fin r) → (Fin (k + 1) → Fin (k + 1) → Bool) → (Fin (k + 1) → Fin (k + 1) → Bool)
  | [], P => P
  | j :: rest, P =>
    let v : Fin (k + 1) → Bool := fun c => if z2b (augRow a' b_rhs j c) then x j else false
    let res1 := insertRowBool (List.finRange (k + 1)) P v
    processRowsBool a' b_rhs x rest res1.1

private lemma processRowsBuild_spec {r k : ℕ} (wF : ℕ) (a' : Fin r → Fin k → ZMod 2)
    (b_rhs : Fin r → ZMod 2) (js : List (Fin r))
    (b : F2Build r) (P : Fin (k + 1) → Fin (k + 1) → ℕ)
    (hwF : wF < r + b.gates.length) (hwF_val : ∀ x, wval b x wF = false)
    (hP : ∀ q c, P q c < r + b.gates.length) :
    let res := processRowsBuild wF a' b_rhs js b P
    bExtends b res.1 ∧
    res.1.gates.length ≤ b.gates.length + js.length * (k + 1) * (8 * k + 5) ∧
    (∀ q c, res.2 q c < r + res.1.gates.length) ∧
    (∀ x : Fin r → Bool, ∀ q c,
      wval res.1 x (res.2 q c) =
        processRowsBool a' b_rhs x js (fun q' c' => wval b x (P q' c')) q c) := by
  induction js generalizing b P with
  | nil =>
    refine ⟨bExtends_refl b, by simp [processRowsBuild], hP, ?_⟩
    intro x q c; simp [processRowsBuild, processRowsBool]
  | cons j rest ih =>
    simp only [processRowsBuild]
    let v : Fin (k + 1) → ℕ := fun c => if z2b (augRow a' b_rhs j c) then j.val else wF
    have hv : ∀ c, v c < r + b.gates.length := by
      intro c; by_cases h : z2b (augRow a' b_rhs j c) = true
      · simp only [v, h, ↓reduceIte]; have := j.isLt; omega
      · simp only [v, h, ↓reduceIte]; exact hwF
    obtain ⟨he1, hl1, hP1, _, hval1⟩ :=
      insertRowBuild_spec wF (List.finRange (k + 1)) b P v hwF hwF_val hP hv
    let res1 := insertRowBuild wF (List.finRange (k + 1)) b P v
    have hwF1 : wF < r + res1.1.gates.length := by
      rcases he1 with ⟨suf, hsuf⟩; rw [hsuf, List.length_append]; omega
    have hwF1_val : ∀ x, wval res1.1 x wF = false := fun x => by
      rw [wval_of_extends he1 x wF hwF, hwF_val x]
    obtain ⟨he2, hl2, hP2, hval2⟩ := ih res1.1 res1.2.1 hwF1 hwF1_val hP1
    have hl1' : res1.1.gates.length ≤ b.gates.length + (k + 1) * (8 * k + 5) := by
      simpa [res1, List.length_finRange] using hl1
    refine ⟨bExtends_trans he1 he2, ?_, hP2, ?_⟩
    · simp only [List.length_cons]
      have hl2' : (processRowsBuild wF a' b_rhs rest res1.1 res1.2.1).1.gates.length ≤
          res1.1.gates.length + rest.length * (k + 1) * (8 * k + 5) := hl2
      calc (processRowsBuild wF a' b_rhs rest res1.1 res1.2.1).1.gates.length
          ≤ res1.1.gates.length + rest.length * (k + 1) * (8 * k + 5) := hl2'
        _ ≤ (b.gates.length + (k + 1) * (8 * k + 5)) + rest.length * (k + 1) * (8 * k + 5) := by omega
        _ = b.gates.length + (rest.length + 1) * (k + 1) * (8 * k + 5) := by ring
    · intro x q c
      simp only [processRowsBool]
      rw [hval2 x q c]
      have hfnv : (fun c' => wval b x (v c')) = (fun c' => if z2b (augRow a' b_rhs j c') then x j else false) := by
        funext c'
        by_cases h : z2b (augRow a' b_rhs j c') = true
        · simp [v, h, wval_input]
        · simp [v, h, hwF_val]
      have hfnP : (fun q' c' => wval res1.1 x (res1.2.1 q' c')) =
          (insertRowBool (List.finRange (k + 1)) (fun q' c' => wval b x (P q' c'))
            (fun c' => if z2b (augRow a' b_rhs j c') then x j else false)).1 := by
        funext q' c'
        rw [(hval1 x).1 q' c', hfnv]
      rw [hfnP]

private lemma processRowsBool_spec {r k : ℕ} (a' : Fin r → Fin k → ZMod 2) (b_rhs : Fin r → ZMod 2)
    (x : Fin r → Bool) (js : List (Fin r)) (P : Fin (k + 1) → Fin (k + 1) → Bool)
    (hech : Echelon k P) :
    Echelon k (processRowsBool a' b_rhs x js P) ∧
    tableSpan k (processRowsBool a' b_rhs x js P) =
      tableSpan k P ⊔ Submodule.span (ZMod 2) (Set.image (augRow a' b_rhs) {j : Fin r | j ∈ js ∧ x j = true}) := by
  induction js generalizing P with
  | nil =>
    simp [processRowsBool]
    exact hech
  | cons j rest ih =>
    simp only [processRowsBool]
    let v : Fin (k + 1) → Bool := fun c => if z2b (augRow a' b_rhs j c) then x j else false
    obtain ⟨hech1, hspan1⟩ := insertRowBool_finRange_spec P v hech
    obtain ⟨hech2, hspan2⟩ := ih _ hech1
    refine ⟨hech2, ?_⟩
    rw [hspan2, hspan1, sup_assoc]
    congr 1
    have hv_vec : vecOfBool v = if x j = true then augRow a' b_rhs j else 0 := by
      ext c
      cases hxj : x j
      · simp [vecOfBool, v, hxj, b2z]
      · simp only [vecOfBool, v, hxj, ↓reduceIte]
        by_cases h : z2b (augRow a' b_rhs j c) = true
        · simp only [h, ↓reduceIte]
          have h1 := b2z_z2b (augRow a' b_rhs j c)
          rw [h] at h1; exact h1
        · simp only [h, ↓reduceIte]
          have h1 := b2z_z2b (augRow a' b_rhs j c)
          have hfalse : z2b (augRow a' b_rhs j c) = false := Bool.eq_false_iff.mpr h
          rw [hfalse] at h1; exact h1
    rw [hv_vec]
    cases hxj : x j
    · simp only [Bool.false_eq_true, ↓reduceIte, Submodule.span_zero_singleton, bot_sup_eq]
      congr 1
      ext w
      simp only [Set.mem_image, Set.mem_setOf_eq, List.mem_cons]
      constructor
      · rintro ⟨j', ⟨hj', hxj'⟩, rfl⟩; exact ⟨j', ⟨Or.inr hj', hxj'⟩, rfl⟩
      · rintro ⟨j', ⟨rfl | hj', hxj'⟩, rfl⟩
        · rw [hxj] at hxj'; cases hxj'
        · exact ⟨j', ⟨hj', hxj'⟩, rfl⟩
    · simp only [↓reduceIte]
      rw [← Submodule.span_union]
      congr 1
      ext w
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image, Set.mem_setOf_eq, List.mem_cons]
      constructor
      · rintro (rfl | ⟨j', ⟨hj', hxj'⟩, rfl⟩)
        · exact ⟨j, ⟨Or.inl rfl, hxj⟩, rfl⟩
        · exact ⟨j', ⟨Or.inr hj', hxj'⟩, rfl⟩
      · rintro ⟨j', ⟨rfl | hj', hxj'⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j', ⟨hj', hxj'⟩, rfl⟩

end PEqualNP.Outside.L_clb_514_aux

theorem PEqualNP.Outside.L_clb_514 : ∀ (r d : ℕ) (a : Fin r → Fin d → ZMod 2) (b : Fin r → ZMod 2),
  PEqualNP.MetaComplexity.HasCircuitSize r
    (fun x : Fin r → Bool =>
      decide (¬ ∃ y : Fin d → ZMod 2, ∀ j : Fin r, x j = true → ∑ i : Fin d, a j i * y i = b j))
    (r * (min d r + 1) * (8 * min d r + 11)) := by
  intro r d a b
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨⟨[], 0⟩, by intro g hg; simp at hg, by simp [PEqualNP.CircuitLowerBounds.Circuit.size], ?_⟩
    intro x
    have hsat : ∃ y : Fin d → ZMod 2, ∀ j : Fin 0, x j = true → ∑ i : Fin d, a j i * y i = b j :=
      ⟨fun _ => 0, fun j => Fin.elim0 j⟩
    simp [PEqualNP.CircuitLowerBounds.Circuit.eval, PEqualNP.CircuitLowerBounds.Circuit.wires, hsat]
  · obtain ⟨k, a', hk_le, hred⟩ := PEqualNP.Outside.L_clb_514_aux.reduce_dim a b
    let b0 : PEqualNP.Outside.L_clb_514_aux.F2Build r := ⟨[], by intro g hg; simp at hg⟩
    let pF := PEqualNP.Outside.L_clb_514_aux.addFalse b0
    let b1 := pF.1
    let wF := pF.2
    have hb1_len : b1.gates.length = 1 := by
      simp [b1, pF, b0, PEqualNP.Outside.L_clb_514_aux.addFalse, PEqualNP.Outside.L_clb_514_aux.addGate]
    have hwF_lt : wF < r + b1.gates.length := PEqualNP.Outside.L_clb_514_aux.addGate_wire_lt b0 _ _
    have hwF_val : ∀ x, PEqualNP.Outside.L_clb_514_aux.wval b1 x wF = false :=
      fun x => PEqualNP.Outside.L_clb_514_aux.addFalse_wval b0 x
    let P0 : Fin (k + 1) → Fin (k + 1) → ℕ := fun _ _ => wF
    have hP0_lt : ∀ q c, P0 q c < r + b1.gates.length := fun _ _ => hwF_lt
    let res := PEqualNP.Outside.L_clb_514_aux.processRowsBuild wF a' b (List.finRange r) b1 P0
    obtain ⟨_, hlen, _, hval⟩ :=
      PEqualNP.Outside.L_clb_514_aux.processRowsBuild_spec wF a' b (List.finRange r) b1 P0
        hwF_lt hwF_val hP0_lt
    refine ⟨⟨res.1.gates, res.2 ⟨k, by omega⟩ ⟨k, by omega⟩⟩, res.1.hfan, ?_, ?_⟩
    · change res.1.gates.length ≤ r * (min d r + 1) * (8 * min d r + 11)
      have hlen' : res.1.gates.length ≤ 1 + r * (k + 1) * (8 * k + 5) := by
        simpa [res, hb1_len, List.length_finRange] using hlen
      have h1 : 1 ≤ r * (k + 1) * 6 := by
        have hr1 : 1 ≤ r := by omega
        have hk1 : 1 ≤ k + 1 := by omega
        nlinarith
      have h2 : r * (k + 1) * (8 * k + 11) ≤ r * (min d r + 1) * (8 * min d r + 11) := by
        gcongr
      calc res.1.gates.length
          ≤ 1 + r * (k + 1) * (8 * k + 5) := hlen'
        _ ≤ r * (k + 1) * 6 + r * (k + 1) * (8 * k + 5) := by omega
        _ = r * (k + 1) * (8 * k + 11) := by ring
        _ ≤ r * (min d r + 1) * (8 * min d r + 11) := h2
    · intro x
      change PEqualNP.Outside.L_clb_514_aux.wval res.1 x (res.2 ⟨k, by omega⟩ ⟨k, by omega⟩) = _
      rw [hval x ⟨k, by omega⟩ ⟨k, by omega⟩]
      have hP0_val : (fun q' c' => PEqualNP.Outside.L_clb_514_aux.wval b1 x (P0 q' c')) =
          (fun _ _ => false) := by
        funext q' c'; exact hwF_val x
      rw [hP0_val]
      have hech0 : PEqualNP.Outside.L_clb_514_aux.Echelon k (fun _ _ => false) :=
        ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      obtain ⟨hech_f, hspan_f⟩ :=
        PEqualNP.Outside.L_clb_514_aux.processRowsBool_spec a' b x (List.finRange r)
          (fun _ _ => false) hech0
      have hspan0 : PEqualNP.Outside.L_clb_514_aux.tableSpan k (fun _ _ => false) = ⊥ := by
        rw [PEqualNP.Outside.L_clb_514_aux.tableSpan, Submodule.span_eq_bot]
        rintro _ ⟨_, rfl⟩
        ext c; simp [PEqualNP.Outside.L_clb_514_aux.vecOfBool, PEqualNP.Outside.L_clb_514_aux.b2z]
      rw [hspan0, bot_sup_eq] at hspan_f
      have hset : {j : Fin r | j ∈ List.finRange r ∧ x j = true} = {j : Fin r | x j = true} := by
        ext j; simp [List.mem_finRange]
      rw [hset] at hspan_f
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, hred x, PEqualNP.Outside.L_clb_514_aux.unsat_iff_eLast_mem_span a' b x,
          ← hspan_f, PEqualNP.Outside.L_clb_514_aux.eLast_mem_tableSpan_iff k _ hech_f]
