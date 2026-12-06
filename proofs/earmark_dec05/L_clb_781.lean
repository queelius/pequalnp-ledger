import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_781

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private lemma wires_len_foldl (gs : List Gate) (acc : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) acc).length =
      acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton]
      simp only [List.length_cons]
      omega

private lemma wires_getD_lt_foldl (gs : List Gate) (acc : List Bool) (i : ℕ) (hi : i < acc.length) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) acc).getD i false =
      acc.getD i false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      rw [List.foldl_cons, ih]
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [List.length_append]; omega

private def clampGates (m bad : ℕ) : ℕ → List Gate → List Gate
  | _, [] => []
  | j, g :: gs =>
      { op := g.op, inputs := g.inputs.map (fun w => if w < m + j then w else bad) } ::
        clampGates m bad (j + 1) gs

private lemma clampGates_len (m bad j : ℕ) (gs : List Gate) :
    (clampGates m bad j gs).length = gs.length := by
  induction gs generalizing j with
  | nil => rfl
  | cons g gs ih => simp [clampGates, ih]

private lemma clampGates_mono (m bad j : ℕ) (gs : List Gate)
    (h : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ clampGates m bad j gs,
      g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing j with
  | nil => intro g hg; cases hg
  | cons g gs ih =>
      intro g' hg'
      simp only [clampGates, List.mem_cons] at hg'
      rcases hg' with rfl | hmem
      · have h0 := h g (List.mem_cons_self ..)
        simpa using h0
      · exact ih (j + 1) (fun x hx => h x (List.mem_cons_of_mem g hx)) g' hmem

private lemma clampGates_foldl (m bad : ℕ) (gs : List Gate) :
    ∀ (j : ℕ) (acc : List Bool), acc.length = m + j → m + j + gs.length ≤ bad →
      (clampGates m bad j gs).foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) acc =
      gs.foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) acc := by
  induction gs with
  | nil => intro j acc _ _; rfl
  | cons g gs ih =>
      intro j acc hlen hbad
      simp only [clampGates, List.foldl_cons]
      have hmap :
          (g.inputs.map (fun w => if w < m + j then w else bad)).map (fun i => acc.getD i false) =
          g.inputs.map (fun i => acc.getD i false) := by
        rw [List.map_map]
        refine List.map_congr_left (fun w _ => ?_)
        simp only [Function.comp_apply]
        by_cases hw : w < m + j
        · rw [if_pos hw]
        · rw [if_neg hw]
          have h1 : acc.length ≤ bad := by omega
          have h2 : acc.length ≤ w := by omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2]
      rw [hmap]
      apply ih (j + 1)
      · rw [List.length_append, List.length_singleton, hlen]; omega
      · simp only [List.length_cons] at hbad; omega

private def shiftGates (m s1 bad : ℕ) : ℕ → List Gate → List Gate
  | _, [] => []
  | j, g :: gs =>
      { op := g.op
        inputs := g.inputs.map (fun w => if w < m then w else if w < m + j then w + s1 else bad) } ::
        shiftGates m s1 bad (j + 1) gs

private lemma shiftGates_len (m s1 bad j : ℕ) (gs : List Gate) :
    (shiftGates m s1 bad j gs).length = gs.length := by
  induction gs generalizing j with
  | nil => rfl
  | cons g gs ih => simp [shiftGates, ih]

private lemma shiftGates_mono (m s1 bad j : ℕ) (gs : List Gate)
    (h : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ g ∈ shiftGates m s1 bad j gs,
      g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction gs generalizing j with
  | nil => intro g hg; cases hg
  | cons g gs ih =>
      intro g' hg'
      simp only [shiftGates, List.mem_cons] at hg'
      rcases hg' with rfl | hmem
      · have h0 := h g (List.mem_cons_self ..)
        simpa using h0
      · exact ih (j + 1) (fun x hx => h x (List.mem_cons_of_mem g hx)) g' hmem

private lemma shiftGates_foldl (m s1 bad : ℕ) (gs : List Gate) :
    ∀ (j : ℕ) (w1 w2 : List Bool),
      w2.length = m + j → w1.length = m + s1 + j → m + s1 + j + gs.length ≤ bad →
      (∀ i < m, w1.getD i false = w2.getD i false) →
      (∀ i, m ≤ i → i < m + j → w1.getD (i + s1) false = w2.getD i false) →
      let r1 := (shiftGates m s1 bad j gs).foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w1
      let r2 := gs.foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w2
      (∀ i < m, r1.getD i false = r2.getD i false) ∧
      (∀ i, m ≤ i → i < m + j + gs.length → r1.getD (i + s1) false = r2.getD i false) := by
  induction gs with
  | nil =>
      intro j w1 w2 _ _ _ hlt hmid
      refine ⟨hlt, ?_⟩
      simpa [shiftGates] using hmid
  | cons g gs ih =>
      intro j w1 w2 hw2 hw1 hbad hlt hmid
      simp only [shiftGates, List.foldl_cons]
      have hmap :
          (g.inputs.map (fun w => if w < m then w else if w < m + j then w + s1 else bad)).map
            (fun i => w1.getD i false) =
          g.inputs.map (fun i => w2.getD i false) := by
        rw [List.map_map]
        refine List.map_congr_left (fun w _ => ?_)
        simp only [Function.comp_apply]
        by_cases h1 : w < m
        · rw [if_pos h1]
          exact hlt w h1
        · rw [if_neg h1]
          by_cases h2 : w < m + j
          · rw [if_pos h2]
            exact hmid w (by omega) h2
          · rw [if_neg h2]
            have hb1 : w1.length ≤ bad := by omega
            have hb2 : w2.length ≤ w := by omega
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hb1, List.getElem?_eq_none hb2]
      rw [hmap]
      set v := g.op.eval (g.inputs.map fun i => w2.getD i false)
      have hstep := ih (j + 1) (w1 ++ [v]) (w2 ++ [v])
        (by rw [List.length_append, List.length_singleton, hw2]; omega)
        (by rw [List.length_append, List.length_singleton, hw1]; omega)
        (by simp only [List.length_cons] at hbad; omega)
        (fun i hi => by
          have hi1 : i < w1.length := by omega
          have hi2 : i < w2.length := by omega
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi1,
            List.getElem?_append_left hi2]
          exact hlt i hi)
        (fun i hmi hij => by
          by_cases hltj : i < m + j
          · have hi1 : i + s1 < w1.length := by omega
            have hi2 : i < w2.length := by omega
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi1,
              List.getElem?_append_left hi2]
            exact hmid i hmi hltj
          · have hieq : i = m + j := by omega
            subst hieq
            have h1 : (w1 ++ [v]).getD (m + j + s1) false = v := by
              have hlen : m + j + s1 = w1.length := by omega
              rw [hlen]
              simp [List.getD_eq_getElem?_getD]
            have h2 : (w2 ++ [v]).getD (m + j) false = v := by
              rw [← hw2]
              simp [List.getD_eq_getElem?_getD]
            rw [h1, h2])
      refine ⟨hstep.1, fun i hmi hij => ?_⟩
      apply hstep.2 i hmi
      simp only [List.length_cons] at hij
      omega

private def andTwo (m : ℕ) (C₁ C₂ : Circuit) : Circuit :=
  let s1 := C₁.gates.length
  let s2 := C₂.gates.length
  let bad := m + s1 + s2 + 1
  let o1 := if C₁.output < m + s1 then C₁.output else bad
  let o2 := if C₂.output < m then C₂.output else if C₂.output < m + s2 then C₂.output + s1 else bad
  { gates := clampGates m bad 0 C₁.gates ++ shiftGates m s1 bad 0 C₂.gates ++
      [{ op := GateOp.and, inputs := [o1, o2] }]
    output := m + s1 + s2 }

private lemma andTwo_size (m : ℕ) (C₁ C₂ : Circuit) :
    (andTwo m C₁ C₂).size = C₁.size + C₂.size + 1 := by
  simp [andTwo, Circuit.size, clampGates_len, shiftGates_len]
  omega

private lemma andTwo_mono (m : ℕ) (C₁ C₂ : Circuit) (h1 : Monotone2 C₁) (h2 : Monotone2 C₂) :
    Monotone2 (andTwo m C₁ C₂) := by
  intro g hg
  simp only [andTwo, List.mem_append, List.mem_singleton] at hg
  rcases hg with (hg1 | hg2) | rfl
  · exact clampGates_mono m _ 0 C₁.gates h1 g hg1
  · exact shiftGates_mono m _ _ 0 C₂.gates h2 g hg2
  · exact ⟨Or.inl rfl, by simp⟩

private lemma andTwo_eval (m : ℕ) (C₁ C₂ : Circuit) (x : List Bool) (hx : x.length = m) :
    (andTwo m C₁ C₂).eval x = (C₁.eval x && C₂.eval x) := by
  set s1 := C₁.gates.length
  set s2 := C₂.gates.length
  set bad := m + s1 + s2 + 1
  set o1 := if C₁.output < m + s1 then C₁.output else bad
  set o2 := if C₂.output < m then C₂.output else if C₂.output < m + s2 then C₂.output + s1 else bad
  set w1 := (clampGates m bad 0 C₁.gates).foldl
    (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
  set w2 := (shiftGates m s1 bad 0 C₂.gates).foldl
    (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w1
  have hw1_eq : w1 = C₁.wires x := by
    exact clampGates_foldl m bad C₁.gates 0 x (by omega) (by omega)
  have hw1_len : w1.length = m + s1 := by
    rw [hw1_eq, Circuit.wires, wires_len_foldl, hx]
  have hw2_len : w2.length = m + s1 + s2 := by
    rw [wires_len_foldl, hw1_len, shiftGates_len]
  have hw2_eq_c1 : ∀ i < m + s1, w2.getD i false = (C₁.wires x).getD i false := by
    intro i hi
    rw [← hw1_eq]
    exact wires_getD_lt_foldl _ w1 i (by omega)
  have hsh := shiftGates_foldl m s1 bad C₂.gates 0 w1 x
    (by omega) (by omega) (by omega)
    (fun i hi => by
      rw [hw1_eq]
      exact wires_getD_lt_foldl C₁.gates x i (by omega))
    (fun i h1 h2 => by omega)
  have ho1 : w2.getD o1 false = C₁.eval x := by
    simp only [o1, Circuit.eval]
    by_cases hc1 : C₁.output < m + s1
    · rw [if_pos hc1]
      exact hw2_eq_c1 C₁.output hc1
    · rw [if_neg hc1]
      have hlen1 : (C₁.wires x).length = m + s1 := by rw [Circuit.wires, wires_len_foldl, hx]
      have hb1 : w2.length ≤ bad := by omega
      have hb2 : (C₁.wires x).length ≤ C₁.output := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hb1, List.getElem?_eq_none hb2]
  have ho2 : w2.getD o2 false = C₂.eval x := by
    simp only [o2, Circuit.eval]
    by_cases hc2a : C₂.output < m
    · rw [if_pos hc2a]
      exact hsh.1 C₂.output hc2a
    · rw [if_neg hc2a]
      by_cases hc2b : C₂.output < m + s2
      · rw [if_pos hc2b]
        exact hsh.2 C₂.output (by omega) (by omega)
      · rw [if_neg hc2b]
        have hlen2 : (C₂.wires x).length = m + s2 := by rw [Circuit.wires, wires_len_foldl, hx]
        have hb1 : w2.length ≤ bad := by omega
        have hb2 : (C₂.wires x).length ≤ C₂.output := by omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hb1, List.getElem?_eq_none hb2]
  have hfull : (andTwo m C₁ C₂).wires x =
      w2 ++ [GateOp.and.eval ([o1, o2].map fun i => w2.getD i false)] := by
    simp only [Circuit.wires, andTwo, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rfl
  have hgate : (w2 ++ [GateOp.and.eval ([o1, o2].map fun i => w2.getD i false)]).getD w2.length false =
      GateOp.and.eval ([o1, o2].map fun i => w2.getD i false) := by
    simp [List.getD_eq_getElem?_getD]
  simp only [Circuit.eval, hfull]
  change (w2 ++ [GateOp.and.eval ([o1, o2].map fun i => w2.getD i false)]).getD (m + s1 + s2) false = _
  rw [← hw2_len, hgate]
  simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq,
    Bool.and_true, ho1, ho2]
  rfl

private def constTrueCircuit (m : ℕ) : Circuit :=
  { gates := [{ op := GateOp.and, inputs := [] }], output := m }

private lemma constTrueCircuit_size (m : ℕ) : (constTrueCircuit m).size = 1 := rfl

private lemma constTrueCircuit_mono (m : ℕ) : Monotone2 (constTrueCircuit m) := by
  intro g hg
  simp only [constTrueCircuit, List.mem_singleton] at hg
  subst hg
  exact ⟨Or.inl rfl, by decide⟩

private lemma constTrueCircuit_eval (m : ℕ) (x : List Bool) (hx : x.length = m) :
    (constTrueCircuit m).eval x = true := by
  simp only [Circuit.eval, Circuit.wires, constTrueCircuit, List.foldl_cons, List.foldl_nil,
    List.map_nil, GateOp.eval, List.all_nil]
  rw [← hx]
  simp [List.getD_eq_getElem?_getD]

private def HasClique (N k : ℕ) (x : Fin (N * (N - 1) / 2) → Bool) : Prop :=
  ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
    (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true

end PEqualNP.Outside.L_clb_781

theorem PEqualNP.Outside.L_clb_781 :
∀ (N k e S : ℕ),
  (¬ ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 M ∧ M.size ≤ (N * (N - 1) / 2 + 1) * (S + 1) ∧
    ∀ x : Fin (N * (N - 1) / 2) → Bool, (List.ofFn x).count true = e →
      (M.eval (List.ofFn x) = true ↔
        ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true)) →
  ∃ B : Finset (Fin (N * (N - 1) / 2) → Bool),
    B.Nonempty ∧
    (∀ x ∈ B, (List.ofFn x).count true = e ∧
      ¬ ∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
        (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) ∧
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C → C.size ≤ S →
      (∀ x : Fin (N * (N - 1) / 2) → Bool, (List.ofFn x).count true = e →
        (∃ K : Finset (Fin N), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) →
        C.eval (List.ofFn x) = true) →
      B.card < 2 * (B.filter (fun x => C.eval (List.ofFn x) = true)).card := by
  classical
  intro N k e S hnoM
  by_contra hnone
  let m := N * (N - 1) / 2
  let B0 : Finset (Fin m → Bool) :=
    Finset.univ.filter (fun x => (List.ofFn x).count true = e ∧ ¬ PEqualNP.Outside.L_clb_781.HasClique N k x)
  have hstep_exists : ∀ B : Finset (Fin m → Bool),
      B ⊆ B0 → B.Nonempty →
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ S ∧
        (∀ x : Fin m → Bool, (List.ofFn x).count true = e →
          PEqualNP.Outside.L_clb_781.HasClique N k x → C.eval (List.ofFn x) = true) ∧
        2 * (B.filter (fun x => C.eval (List.ofFn x) = true)).card ≤ B.card := by
    intro B hBsub hBne
    by_contra hbad
    apply hnone
    refine ⟨B, hBne, ?_, ?_⟩
    · intro x hx
      exact (Finset.mem_filter.mp (hBsub hx)).2
    · intro C hCm hCs hCacc
      by_contra hle
      apply hbad
      refine ⟨C, hCm, hCs, hCacc, ?_⟩
      convert Nat.le_of_not_lt hle
  -- Construct by induction on t a circuit M_t of size ≤ t * (S + 1) + 1?
  -- Better: for t ≥ 1, size ≤ t * S + (t - 1), and for t = 0, constTrue (size 1) if B0 = ∅!
  -- Actually even simpler: start at t = 0 with M_0 = constTrue (size 1), wait:
  -- t steps of andTwo from M_0 gives size 1 + t * (S + 1)! Wait: for t = m, 1 + m * (S + 1) ≤ (m + 1) * (S + 1)!!
  -- Let's check: does t = m + 1 work with size t * S + (t - 1) = (m + 1) * S + m ≤ (m + 1) * (S + 1)?
  -- YES! Let's prove for every t ≥ 1, ∃ M and B_t such that M.size + 1 ≤ t * (S + 1), ...
  by_cases hB0_empty : B0 = ∅
  · apply hnoM
    refine ⟨PEqualNP.Outside.L_clb_781.constTrueCircuit m,
      PEqualNP.Outside.L_clb_781.constTrueCircuit_mono m, ?_, ?_⟩
    · rw [PEqualNP.Outside.L_clb_781.constTrueCircuit_size]
      have : 1 ≤ (m + 1) * (S + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos S)
      exact this
    · intro x hcnt
      rw [PEqualNP.Outside.L_clb_781.constTrueCircuit_eval m (List.ofFn x) (List.length_ofFn)]
      simp only [true_iff]
      by_contra hnocl
      have hxB0 : x ∈ B0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcnt, hnocl⟩
      rw [hB0_empty] at hxB0
      exact Finset.notMem_empty x hxB0
  have hB0_ne : B0.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB0_empty
  have hbuild : ∀ t : ℕ, 1 ≤ t →
      ∃ (M : PEqualNP.CircuitLowerBounds.Circuit) (Bt : Finset (Fin m → Bool)),
        PEqualNP.MetaComplexity.Monotone2 M ∧
        M.size + 1 ≤ t * (S + 1) ∧
        (∀ x : Fin m → Bool, (List.ofFn x).count true = e →
          PEqualNP.Outside.L_clb_781.HasClique N k x → M.eval (List.ofFn x) = true) ∧
        Bt = B0.filter (fun x => M.eval (List.ofFn x) = true) ∧
        2 ^ t * Bt.card ≤ B0.card := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
        by_cases ht0 : t = 0
        · subst ht0
          rcases hstep_exists B0 (Finset.Subset.refl _) hB0_ne with ⟨C, hCm, hCs, hCacc, hChalv⟩
          refine ⟨C, B0.filter (fun x => C.eval (List.ofFn x) = true), hCm, by omega, hCacc, rfl, ?_⟩
          simpa using hChalv
        · rcases ih (by omega) with ⟨M, Bt, hMm, hMs, hMacc, hBt_eq, hBcard⟩
          by_cases hBne : Bt.Nonempty
          · have hBsub : Bt ⊆ B0 := by rw [hBt_eq]; exact Finset.filter_subset _ _
            rcases hstep_exists Bt hBsub hBne with ⟨C, hCm, hCs, hCacc, hChalv⟩
            let M' := PEqualNP.Outside.L_clb_781.andTwo m M C
            refine ⟨M', B0.filter (fun x => M'.eval (List.ofFn x) = true),
              PEqualNP.Outside.L_clb_781.andTwo_mono m M C hMm hCm, ?_, ?_, rfl, ?_⟩
            · rw [PEqualNP.Outside.L_clb_781.andTwo_size]
              have hmul : (t + 1) * (S + 1) = t * (S + 1) + (S + 1) := by ring
              omega
            · intro x hcnt hcl
              rw [PEqualNP.Outside.L_clb_781.andTwo_eval m M C (List.ofFn x) (List.length_ofFn),
                hMacc x hcnt hcl, hCacc x hcnt hcl]
              rfl
            · have hfilt : B0.filter (fun x => M'.eval (List.ofFn x) = true) =
                  Bt.filter (fun x => C.eval (List.ofFn x) = true) := by
                ext x
                simp only [hBt_eq, Finset.mem_filter, M',
                  PEqualNP.Outside.L_clb_781.andTwo_eval m M C (List.ofFn x) (List.length_ofFn),
                  Bool.and_eq_true]
                tauto
              rw [hfilt, pow_succ]
              have h1 : 2 ^ t * (2 * (Bt.filter (fun x => C.eval (List.ofFn x) = true)).card) ≤
                  2 ^ t * Bt.card := Nat.mul_le_mul_left (2 ^ t) hChalv
              linarith
          · rw [Finset.not_nonempty_iff_eq_empty] at hBne
            refine ⟨M, Bt, hMm, ?_, hMacc, hBt_eq, ?_⟩
            · have hmul : (t + 1) * (S + 1) = t * (S + 1) + (S + 1) := by ring
              omega
            · rw [hBne, Finset.card_empty, mul_zero]; exact Nat.zero_le _
  rcases hbuild (m + 1) (by omega) with ⟨M, Bm, hMm, hMs, hMacc, hBm_eq, hBcard⟩
  have hB0_le : B0.card ≤ 2 ^ m := by
    calc B0.card ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ m := by simp [Fintype.card_pi, Fintype.card_bool]
  have hBm_zero : Bm.card = 0 := by
    have hpow_pos : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
    have hlt : 2 ^ m < 2 ^ (m + 1) := by rw [pow_succ]; omega
    by_contra hne
    have h1 : 1 ≤ Bm.card := by omega
    have h2 : 2 ^ (m + 1) ≤ 2 ^ (m + 1) * Bm.card := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hBm_empty : Bm = ∅ := Finset.card_eq_zero.mp hBm_zero
  apply hnoM
  refine ⟨M, hMm, ?_, ?_⟩
  · change M.size ≤ (m + 1) * (S + 1); omega
  intro x hcnt
  constructor
  · intro heval
    by_contra hnocl
    have hxB0 : x ∈ B0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcnt, hnocl⟩
    have hxBm : x ∈ Bm := by
      rw [hBm_eq]
      exact Finset.mem_filter.mpr ⟨hxB0, heval⟩
    rw [hBm_empty] at hxBm
    exact Finset.notMem_empty x hxBm
  · intro hcl
    exact hMacc x hcnt hcl
