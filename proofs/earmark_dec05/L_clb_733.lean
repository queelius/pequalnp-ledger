import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_733

open PEqualNP.CircuitLowerBounds

def edgeIdx (n : ℕ) (u v : Fin n) : ℕ := u.val * n + v.val

def cliqueEdges (n : ℕ) (K : Finset (Fin n)) : Finset ℕ :=
  (K ×ˢ K).filter (fun p => p.1 < p.2) |>.image (fun p => p.1.val * n + p.2.val)

theorem mem_cliqueEdges {n : ℕ} {K : Finset (Fin n)} {e : ℕ} :
    e ∈ cliqueEdges n K ↔ ∃ u ∈ K, ∃ v ∈ K, u < v ∧ e = u.val * n + v.val := by
  simp only [cliqueEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, rfl⟩; exact ⟨u, hu, v, hv, huv, rfl⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩; exact ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, rfl⟩

theorem cliqueEdges_lt {n : ℕ} {K : Finset (Fin n)} {e : ℕ} (he : e ∈ cliqueEdges n K) : e < n * n := by
  rcases mem_cliqueEdges.mp he with ⟨u, _, v, _, _, rfl⟩
  have hu := u.isLt
  have hv := v.isLt
  nlinarith

theorem cliqueEdges_nonempty {n k : ℕ} (hk : 2 ≤ k) {K : Finset (Fin n)} (hK : K.card = k) :
    (cliqueEdges n K).Nonempty := by
  have h1 : 1 < K.card := by omega
  rcases Finset.one_lt_card.mp h1 with ⟨u, hu, v, hv, huv⟩
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact ⟨u.val * n + v.val, mem_cliqueEdges.mpr ⟨u, hu, v, hv, hlt, rfl⟩⟩
  · exact ⟨v.val * n + u.val, mem_cliqueEdges.mpr ⟨v, hv, u, hu, hgt, rfl⟩⟩

theorem cliqueEdges_card_ge_two {n k : ℕ} (hk : 3 ≤ k) {K : Finset (Fin n)} (hK : K.card = k) :
    2 ≤ (cliqueEdges n K).card := by
  have h1 : 1 < K.card := by omega
  rcases Finset.one_lt_card.mp h1 with ⟨a, ha, b, hb, hab⟩
  have h2 : (K.erase a |>.erase b).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc : (K.erase a |>.erase b).card = 0 := by rw [hemp]; rfl
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha] at hc
    omega
  rcases h2 with ⟨c, hc⟩
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hcK : c ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
  -- Sort {a, b, c} to get x < y < z in K, giving distinct edges (x, y) and (x, z)
  have hex : ∃ x ∈ K, ∃ y ∈ K, ∃ z ∈ K, x < y ∧ y < z := by
    rcases lt_or_gt_of_ne hab with h1 | h1
    · rcases lt_or_gt_of_ne hca with h2 | h2
      · exact ⟨c, hcK, a, ha, b, hb, h2, h1⟩
      · rcases lt_or_gt_of_ne hcb with h3 | h3
        · exact ⟨a, ha, c, hcK, b, hb, h2, h3⟩
        · exact ⟨a, ha, b, hb, c, hcK, h1, h3⟩
    · rcases lt_or_gt_of_ne hcb with h2 | h2
      · exact ⟨c, hcK, b, hb, a, ha, h2, h1⟩
      · rcases lt_or_gt_of_ne hca with h3 | h3
        · exact ⟨b, hb, c, hcK, a, ha, h2, h3⟩
        · exact ⟨b, hb, a, ha, c, hcK, h1, h3⟩
  rcases hex with ⟨x, hx, y, hy, z, hz, hxy, hyz⟩
  have he1 : x.val * n + y.val ∈ cliqueEdges n K := mem_cliqueEdges.mpr ⟨x, hx, y, hy, hxy, rfl⟩
  have he2 : x.val * n + z.val ∈ cliqueEdges n K := mem_cliqueEdges.mpr ⟨x, hx, z, hz, lt_trans hxy hyz, rfl⟩
  have hne : x.val * n + y.val ≠ x.val * n + z.val := by
    have : y.val < z.val := hyz; omega
  have hsub : ({x.val * n + y.val, x.val * n + z.val} : Finset ℕ) ⊆ cliqueEdges n K := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he; rcases he with rfl | rfl <;> assumption
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at hc
  exact hc

theorem cliqueEdges_injective {n k : ℕ} (hk : 2 ≤ k) {K1 K2 : Finset (Fin n)}
    (h1 : K1.card = k) (h2 : K2.card = k) (heq : cliqueEdges n K1 = cliqueEdges n K2) :
    K1 = K2 := by
  ext u
  have hmem_iff : ∀ (K : Finset (Fin n)), K.card = k → (u ∈ K ↔ ∃ v : Fin n,
      (u < v ∧ u.val * n + v.val ∈ cliqueEdges n K) ∨ (v < u ∧ v.val * n + u.val ∈ cliqueEdges n K)) := by
    intro K hK
    constructor
    · intro hu
      have hgt : 1 < K.card := by omega
      rcases Finset.one_lt_card.mp hgt with ⟨v1, hv1, v2, hv2, hv12⟩
      have ⟨v, hv, hvu⟩ : ∃ v ∈ K, v ≠ u := if h : v1 = u then ⟨v2, hv2, h ▸ hv12.symm⟩ else ⟨v1, hv1, h⟩
      rcases lt_or_gt_of_ne hvu with hlt | hgt'
      · exact ⟨v, Or.inr ⟨hlt, mem_cliqueEdges.mpr ⟨v, hv, u, hu, hlt, rfl⟩⟩⟩
      · exact ⟨v, Or.inl ⟨hgt', mem_cliqueEdges.mpr ⟨u, hu, v, hv, hgt', rfl⟩⟩⟩
    · rintro ⟨v, ⟨_, hm⟩ | ⟨_, hm⟩⟩
      · rcases mem_cliqueEdges.mp hm with ⟨a, ha, b, hb, _, hidx⟩
        have ha_eq : a = u := by
          apply Fin.ext
          have h1 : (a.val * n + b.val) / n = a.val := by
            rw [Nat.mul_comm a.val n, Nat.mul_add_div (by have := u.isLt; omega), Nat.div_eq_of_lt b.isLt]; omega
          have h2 : (u.val * n + v.val) / n = u.val := by
            rw [Nat.mul_comm u.val n, Nat.mul_add_div (by have := u.isLt; omega), Nat.div_eq_of_lt v.isLt]; omega
          rw [← h1, ← h2, hidx]
        exact ha_eq ▸ ha
      · rcases mem_cliqueEdges.mp hm with ⟨a, ha, b, hb, _, hidx⟩
        have hb_eq : b = u := by
          apply Fin.ext
          have h1 : (a.val * n + b.val) % n = b.val := by
            rw [Nat.mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
          have h2 : (v.val * n + u.val) % n = u.val := by
            rw [Nat.mul_comm v.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
          rw [← h1, ← h2, hidx]
        exact hb_eq ▸ hb
  rw [hmem_iff K1 h1, hmem_iff K2 h2, heq]

def vecOfEdges (n : ℕ) (H : Finset ℕ) : List Bool :=
  List.ofFn fun idx : Fin (n * n) => decide (idx.val ∈ H)

theorem vecOfEdges_len (n : ℕ) (H : Finset ℕ) : (vecOfEdges n H).length = n * n := by
  simp [vecOfEdges]

theorem vecOfEdges_getD (n : ℕ) (H : Finset ℕ) (i : ℕ) :
    (vecOfEdges n H).getD i false = decide (i < n * n ∧ i ∈ H) := by
  by_cases hi : i < n * n
  · simp [vecOfEdges, List.getD, hi]
  · have hge : (vecOfEdges n H).length ≤ i := by rw [vecOfEdges_len]; omega
    simp [List.getD, List.getElem?_eq_none hge, hi]

-- Parity sum over powerset of E: ∑_{H ⊆ E} [A ⊆ H] = 1 (mod 2) iff A = E!
theorem sum_powerset_superset_zmod2 (E A : Finset ℕ) :
    (∑ H ∈ E.powerset, (if A ⊆ H then (1 : ZMod 2) else 0)) = if A = E then 1 else 0 := by
  by_cases hsub : A ⊆ E
  · by_cases heq : A = E
    · subst heq
      rw [if_pos rfl]
      rw [Finset.sum_eq_single A]
      · simp
      · intro H hH hne
        have hHE : H ⊆ A := Finset.mem_powerset.mp hH
        rw [if_neg]
        intro hAH
        exact hne (Finset.Subset.antisymm hHE hAH)
      · intro hnot; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl A)) hnot
    · rw [if_neg heq]
      -- Pick e0 ∈ E \ A and pair H with symmDiff H {e0}
      have hdiff : (E \ A).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact heq (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      rcases hdiff with ⟨e0, he0⟩
      have he0E : e0 ∈ E := (Finset.mem_sdiff.mp he0).1
      have he0A : e0 ∉ A := (Finset.mem_sdiff.mp he0).2
      -- Split E.powerset into {H | e0 ∉ H} and {H | e0 ∈ H} via insert e0 bijection!
      let P0 := (E.erase e0).powerset
      have hpart : E.powerset = P0 ∪ P0.image (insert e0) := by
        ext H
        simp only [P0, Finset.mem_union, Finset.mem_powerset, Finset.mem_image]
        constructor
        · intro hHE
          by_cases he0H : e0 ∈ H
          · right
            refine ⟨H.erase e0, ?_, Finset.insert_erase he0H⟩
            exact Finset.erase_subset_erase e0 hHE
          · left
            intro x hx
            exact Finset.mem_erase.mpr ⟨fun h => he0H (h ▸ hx), hHE hx⟩
        · rintro (h1 | ⟨H', hH', rfl⟩)
          · exact Finset.Subset.trans h1 (Finset.erase_subset e0 E)
          · exact Finset.insert_subset_iff.mpr ⟨he0E, Finset.Subset.trans hH' (Finset.erase_subset e0 E)⟩
      have hdisj : Disjoint P0 (P0.image (insert e0)) := by
        rw [Finset.disjoint_left]
        intro H h1 h2
        rcases Finset.mem_image.mp h2 with ⟨H', _, rfl⟩
        have hsub' := Finset.mem_powerset.mp h1
        exact (Finset.notMem_erase e0 E) (hsub' (Finset.mem_insert_self e0 H'))
      have hinj : Set.InjOn (insert e0) (P0 : Set (Finset ℕ)) := by
        intro H1 h1 H2 h2 heq'
        have hn1 : e0 ∉ H1 := fun hm => (Finset.notMem_erase e0 E) ((Finset.mem_powerset.mp h1) hm)
        have hn2 : e0 ∉ H2 := fun hm => (Finset.notMem_erase e0 E) ((Finset.mem_powerset.mp h2) hm)
        have := congrArg (fun S => S.erase e0) heq'
        simpa [Finset.erase_insert hn1, Finset.erase_insert hn2] using this
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj]
      have hsame : ∑ H ∈ P0, (if A ⊆ insert e0 H then (1 : ZMod 2) else 0) =
          ∑ H ∈ P0, (if A ⊆ H then (1 : ZMod 2) else 0) := by
        apply Finset.sum_congr rfl
        intro H _
        have hiff : A ⊆ insert e0 H ↔ A ⊆ H := by
          constructor
          · intro h x hx
            rcases Finset.mem_insert.mp (h hx) with rfl | hxH
            · exact absurd hx he0A
            · exact hxH
          · intro h x hx; exact Finset.mem_insert_of_mem (h hx)
        simp [hiff]
      rw [hsame, ← two_mul]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul]
  · rw [if_neg (fun h => hsub (by rw [h]))]
    apply Finset.sum_eq_zero
    intro H hH
    rw [if_neg]
    intro hAH
    exact hsub (Finset.Subset.trans hAH (Finset.mem_powerset.mp hH))

theorem sum_powerset_const_zmod2 (E : Finset ℕ) (hE : E.Nonempty) (c : ZMod 2) :
    (∑ _H ∈ E.powerset, c) = 0 := by
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
  have hpos : 1 ≤ E.card := Finset.card_pos.mpr hE
  have heven : ((2 ^ E.card : ℕ) : ZMod 2) = 0 := by
    have h1 : E.card = (E.card - 1) + 1 := by omega
    rw [h1, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp [h2]
  rw [heven, zero_mul]

-- Wire evaluation up to gate j only depends on gates < j + 1 and matches foldl
theorem wires_len_foldl (gs : List Gate) (x : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).length =
      x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g t ih => rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]; omega

theorem wires_getD_lt_foldl (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x).getD i false =
      x.getD i false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g t ih =>
    simp only [List.foldl_cons]
    have hi' : i < (x ++ [g.op.eval (g.inputs.map fun k => x.getD k false)]).length := by simp; omega
    rw [ih _ hi']
    simp [List.getD, List.getElem?_append_left hi]

theorem wires_getD_gate (C : Circuit) (x : List Bool) (j : ℕ) (g : Gate)
    (hj : C.gates[j]? = some g) :
    (C.wires x).getD (x.length + j) false =
      let prev := (C.gates.take j).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x
      g.op.eval (g.inputs.map fun k => prev.getD k false) := by
  have hjlt : j < C.gates.length := by
    by_contra hge; simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hj
  have hsplit : C.gates = C.gates.take j ++ g :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    have hdrop : C.gates.drop j = g :: C.gates.drop (j + 1) := by
      rw [List.drop_eq_getElem_cons hjlt]
      have hg : C.gates[j] = g := by
        rw [List.getElem?_eq_getElem hjlt] at hj; exact Option.some.inj hj
      rw [hg]
    rw [← hdrop, h1]
  unfold Circuit.wires
  conv_lhs => rw [hsplit]
  rw [List.foldl_append, List.foldl_cons]
  set prev := (C.gates.take j).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) x
  have hplen : prev.length = x.length + j := by
    rw [wires_len_foldl, List.length_take, Nat.min_eq_left (Nat.le_of_lt hjlt)]
  have hilt : x.length + j < (prev ++ [g.op.eval (g.inputs.map fun k => prev.getD k false)]).length := by
    simp [hplen]
  rw [wires_getD_lt_foldl _ _ _ hilt]
  simp [List.getD, hplen]

theorem zmod2_of_bool_mod2 (l : List Bool) :
    (if (GateOp.mod 2).eval l = true then (1 : ZMod 2) else 0) =
      1 + (l.map fun b => if b = true then (1 : ZMod 2) else 0).sum := by
  have hsum : (l.map fun b => if b = true then (1 : ZMod 2) else 0).sum = ((l.count true : ℕ) : ZMod 2) := by
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
      cases a <;> simp [add_comm]
  rw [hsum]
  simp only [GateOp.eval, decide_eq_true_eq]
  have hmod : l.count true % 2 = 0 ∨ l.count true % 2 = 1 := by omega
  have hcast : ((l.count true : ℕ) : ZMod 2) = ((l.count true % 2 : ℕ) : ZMod 2) := by
    have hdiv := Nat.div_add_mod (l.count true) 2
    conv_lhs => rw [← hdiv]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp [h2]
  rw [hcast]
  rcases hmod with h0 | h1
  · rw [h0]; decide
  · rw [h1]; decide

theorem main :
∀ (n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  3 ≤ k → k ≤ n →
  (∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g →
    (n * n + j = C.output → g.op = PEqualNP.CircuitLowerBounds.GateOp.mod 2) ∧
    (n * n + j ≠ C.output → g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ∀ i ∈ g.inputs, i < n * n)) →
  C.Decides ({x : List Bool | ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
      x.getD (u.val * n + v.val) false = true} : Language Bool) (n * n) →
  n.choose k ≤ C.size := by
  intro n k C hk3 hkn hstruct hdec
  -- Helper: for any k-clique K, C.eval (vecOfEdges n H) = true ↔ H = cliqueEdges n K for H ⊆ cliqueEdges n K
  have hclique_iff : ∀ (K : Finset (Fin n)), K.card = k → ∀ H ∈ (cliqueEdges n K).powerset,
      C.eval (vecOfEdges n H) = true ↔ H = cliqueEdges n K := by
    intro K hK H hH
    have hHsub : H ⊆ cliqueEdges n K := Finset.mem_powerset.mp hH
    rw [hdec (vecOfEdges n H) (vecOfEdges_len n H)]
    change (∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v → (vecOfEdges n H).getD (u.val * n + v.val) false = true) ↔ H = cliqueEdges n K
    constructor
    · rintro ⟨S, hScard, hSedge⟩
      -- Every vertex in S must lie in K (since k >= 3 >= 2, each vertex of S has an edge in H ⊆ cliqueEdges n K)
      have hSK : S ⊆ K := by
        intro u hu
        have hgt : 1 < S.card := by omega
        rcases Finset.one_lt_card.mp hgt with ⟨v1, hv1, v2, hv2, hv12⟩
        have ⟨v, hv, hvu⟩ : ∃ v ∈ S, v ≠ u := if h : v1 = u then ⟨v2, hv2, h ▸ hv12.symm⟩ else ⟨v1, hv1, h⟩
        rcases lt_or_gt_of_ne hvu with hlt | hgt'
        · have he := hSedge v hv u hu hlt
          rw [vecOfEdges_getD, decide_eq_true_eq] at he
          rcases mem_cliqueEdges.mp (hHsub he.2) with ⟨a, ha, b, hb, _, hidx⟩
          have hb_eq : b = u := by
            apply Fin.ext
            have h1 : (a.val * n + b.val) % n = b.val := by
              rw [Nat.mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
            have h2 : (v.val * n + u.val) % n = u.val := by
              rw [Nat.mul_comm v.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
            rw [← h1, ← h2, hidx]
          exact hb_eq ▸ hb
        · have he := hSedge u hu v hv hgt'
          rw [vecOfEdges_getD, decide_eq_true_eq] at he
          rcases mem_cliqueEdges.mp (hHsub he.2) with ⟨a, ha, b, hb, _, hidx⟩
          have ha_eq : a = u := by
            apply Fin.ext
            have h1 : (a.val * n + b.val) / n = a.val := by
              rw [Nat.mul_comm a.val n, Nat.mul_add_div (by have := u.isLt; omega), Nat.div_eq_of_lt b.isLt]; omega
            have h2 : (u.val * n + v.val) / n = u.val := by
              rw [Nat.mul_comm u.val n, Nat.mul_add_div (by have := u.isLt; omega), Nat.div_eq_of_lt v.isLt]; omega
            rw [← h1, ← h2, hidx]
          exact ha_eq ▸ ha
      have hSeqK : S = K := Finset.eq_of_subset_of_card_le hSK (by omega)
      subst hSeqK
      apply Finset.Subset.antisymm hHsub
      intro e he
      rcases mem_cliqueEdges.mp he with ⟨u, hu, v, hv, huv, rfl⟩
      have h1 := hSedge u hu v hv huv
      rw [vecOfEdges_getD, decide_eq_true_eq] at h1
      exact h1.2
    · intro hHeq
      subst hHeq
      refine ⟨K, hK, fun u hu v hv huv => ?_⟩
      rw [vecOfEdges_getD, decide_eq_true_eq]
      exact ⟨by have := u.isLt; have := v.isLt; nlinarith, mem_cliqueEdges.mpr ⟨u, hu, v, hv, huv, rfl⟩⟩
  -- For any k-clique K, sum of C.eval over powerset of cliqueEdges n K is 1 in ZMod 2
  have hsum_eval_one : ∀ (K : Finset (Fin n)), K.card = k →
      (∑ H ∈ (cliqueEdges n K).powerset, (if C.eval (vecOfEdges n H) = true then (1 : ZMod 2) else 0)) = 1 := by
    intro K hK
    have hcongr : (∑ H ∈ (cliqueEdges n K).powerset, (if C.eval (vecOfEdges n H) = true then (1 : ZMod 2) else 0)) =
        (∑ H ∈ (cliqueEdges n K).powerset, (if H = cliqueEdges n K then (1 : ZMod 2) else 0)) :=
      Finset.sum_congr rfl (fun H hH => by simp [hclique_iff K hK H hH])
    rw [hcongr]
    rw [Finset.sum_eq_single (cliqueEdges n K)]
    · simp
    · intro H _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl _)) hnot
  -- Show there exists at least one k-clique K0
  have hex_K0 : ∃ K0 : Finset (Fin n), K0.card = k := by
    obtain ⟨K0, _, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hkn)
    exact ⟨K0, hcard⟩
  -- Show C.output must be an internal gate n * n + j_out with j_out < C.gates.length
  have hout_ge : n * n ≤ C.output := by
    by_contra hlt
    push_neg at hlt
    rcases hex_K0 with ⟨K0, hK0⟩
    have hsum1 := hsum_eval_one K0 hK0
    have hev_in : ∀ H, C.eval (vecOfEdges n H) = decide (C.output ∈ H) := by
      intro H
      unfold Circuit.eval Circuit.wires
      rw [wires_getD_lt_foldl C.gates (vecOfEdges n H) C.output (by rw [vecOfEdges_len]; exact hlt)]
      rw [vecOfEdges_getD]; simp [hlt]
    have hrew : (∑ H ∈ (cliqueEdges n K0).powerset, (if C.eval (vecOfEdges n H) = true then (1 : ZMod 2) else 0)) =
        ∑ H ∈ (cliqueEdges n K0).powerset, (if ({C.output} : Finset ℕ) ⊆ H then (1 : ZMod 2) else 0) :=
      Finset.sum_congr rfl (fun H _ => by simp [hev_in H])
    rw [hrew, sum_powerset_superset_zmod2] at hsum1
    have hne : ({C.output} : Finset ℕ) ≠ cliqueEdges n K0 := by
      intro heq
      have hcard := congrArg Finset.card heq
      have hc2 := cliqueEdges_card_ge_two hk3 hK0
      simp at hcard; omega
    rw [if_neg hne] at hsum1
    exact zero_ne_one hsum1
  have hout_lt : C.output < n * n + C.gates.length := by
    by_contra hge
    push_neg at hge
    rcases hex_K0 with ⟨K0, hK0⟩
    have h1 : C.eval (vecOfEdges n (cliqueEdges n K0)) = true := (hclique_iff K0 hK0 (cliqueEdges n K0) (Finset.mem_powerset.mpr (Finset.Subset.refl _))).mpr rfl
    unfold Circuit.eval Circuit.wires at h1
    have hlen : (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (vecOfEdges n (cliqueEdges n K0))).length =
        n * n + C.gates.length := by
      rw [wires_len_foldl, vecOfEdges_len]
    have hge' : (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (vecOfEdges n (cliqueEdges n K0))).length ≤ C.output := by rw [hlen]; exact hge
    rw [List.getD, List.getElem?_eq_none hge'] at h1
    exact absurd h1 (by decide)
  let j_out := C.output - n * n
  have hj_out_lt : j_out < C.gates.length := by omega
  have hj_out_eq : n * n + j_out = C.output := by omega
  let g_out := C.gates[j_out]
  have hg_out_some : C.gates[j_out]? = some g_out := List.getElem?_eq_getElem hj_out_lt
  have hg_out_op : g_out.op = GateOp.mod 2 := (hstruct j_out g_out hg_out_some).1 hj_out_eq
  -- For EVERY k-clique K, find a gate j < j_out whose input finset equals cliqueEdges n K!
  have hfind_gate : ∀ (K : Finset (Fin n)), K.card = k →
      ∃ j : Fin C.gates.length, j.val < j_out ∧ C.gates[j.val].inputs.toFinset = cliqueEdges n K := by
    intro K hK
    have hsum1 := hsum_eval_one K hK
    -- Express C.eval (vecOfEdges n H) via g_out
    let prevW : Finset ℕ → List Bool := fun H =>
      (C.gates.take j_out).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (vecOfEdges n H)
    have hev_out : ∀ H, (if C.eval (vecOfEdges n H) = true then (1 : ZMod 2) else 0) =
        1 + (g_out.inputs.map fun i => if (prevW H).getD i false = true then (1 : ZMod 2) else 0).sum := by
      intro H
      have h1 : C.eval (vecOfEdges n H) = g_out.op.eval (g_out.inputs.map fun i => (prevW H).getD i false) := by
        unfold Circuit.eval
        rw [← hj_out_eq, ← vecOfEdges_len n H]
        exact wires_getD_gate C (vecOfEdges n H) j_out g_out hg_out_some
      rw [h1, hg_out_op, zmod2_of_bool_mod2]
      simp [List.map_map, Function.comp_def]
    have hsum_rew : (∑ H ∈ (cliqueEdges n K).powerset, (if C.eval (vecOfEdges n H) = true then (1 : ZMod 2) else 0)) =
        (∑ _H ∈ (cliqueEdges n K).powerset, (1 : ZMod 2)) +
        (g_out.inputs.map fun i => ∑ H ∈ (cliqueEdges n K).powerset,
          if (prevW H).getD i false = true then (1 : ZMod 2) else 0).sum := by
      rw [Finset.sum_congr rfl (fun H _ => hev_out H), Finset.sum_add_distrib]
      congr 1
      clear hsum1 hev_out
      induction g_out.inputs with
      | nil => simp
      | cons i rest ih =>
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    rw [hsum_rew, sum_powerset_const_zmod2 _ (cliqueEdges_nonempty (by omega) hK) 1, zero_add] at hsum1
    -- Therefore some wire i ∈ g_out.inputs has nonzero powerset sum!
    have hex_i : ∃ i ∈ g_out.inputs,
        (∑ H ∈ (cliqueEdges n K).powerset, if (prevW H).getD i false = true then (1 : ZMod 2) else 0) ≠ 0 := by
      by_contra hall
      push_neg at hall
      have hz : (g_out.inputs.map fun i => ∑ H ∈ (cliqueEdges n K).powerset,
          if (prevW H).getD i false = true then (1 : ZMod 2) else 0).sum = 0 := by
        have hzero : ∀ x ∈ (g_out.inputs.map fun i => ∑ H ∈ (cliqueEdges n K).powerset,
            if (prevW H).getD i false = true then (1 : ZMod 2) else 0), x = 0 := by
          intro x hx
          rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
          exact hall i hi
        exact List.sum_eq_zero hzero
      rw [hz] at hsum1
      exact zero_ne_one hsum1
    rcases hex_i with ⟨i, _hi_mem, hsum_ne0⟩
    -- Analyze wire i in prevW H (length = n * n + j_out):
    have hplen : ∀ H, (prevW H).length = n * n + j_out := fun H => by
      dsimp [prevW]; rw [wires_len_foldl, vecOfEdges_len, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj_out_lt)]
    -- Case 1: i ≥ n * n + j_out -> always false -> sum = 0
    have hi_lt : i < n * n + j_out := by
      by_contra hge; push_neg at hge
      apply hsum_ne0
      apply Finset.sum_eq_zero
      intro H _
      have hge' : (prevW H).length ≤ i := by rw [hplen H]; exact hge
      simp [List.getD, List.getElem?_eq_none hge']
    -- Case 2: i < n * n -> degree-1 monomial -> sum = 0 since |cliqueEdges n K| ≥ 2
    have hi_ge : n * n ≤ i := by
      by_contra hlt; push_neg at hlt
      apply hsum_ne0
      have hrew : (∑ H ∈ (cliqueEdges n K).powerset, if (prevW H).getD i false = true then (1 : ZMod 2) else 0) =
          ∑ H ∈ (cliqueEdges n K).powerset, if ({i} : Finset ℕ) ⊆ H then (1 : ZMod 2) else 0 := by
        apply Finset.sum_congr rfl
        intro H _
        dsimp [prevW]
        rw [wires_getD_lt_foldl _ (vecOfEdges n H) i (by rw [vecOfEdges_len]; exact hlt), vecOfEdges_getD]
        simp [hlt]
      rw [hrew, sum_powerset_superset_zmod2]
      have hne : ({i} : Finset ℕ) ≠ cliqueEdges n K := by
        intro heq
        have hcard := congrArg Finset.card heq
        have hc2 := cliqueEdges_card_ge_two hk3 hK
        simp at hcard; omega
      rw [if_neg hne]
    -- Case 3: i = n * n + j with j < j_out!
    let j := i - n * n
    have hj_lt : j < j_out := by omega
    have hj_lt_len : j < C.gates.length := by omega
    let gj := C.gates[j]
    have hgj_some : C.gates[j]? = some gj := List.getElem?_eq_getElem hj_lt_len
    have hgj_ne : n * n + j ≠ C.output := by omega
    have hgj_spec := (hstruct j gj hgj_some).2 hgj_ne
    have hgj_op : gj.op = GateOp.and := hgj_spec.1
    have hgj_in : ∀ r ∈ gj.inputs, r < n * n := hgj_spec.2
    -- Value of wire i = n * n + j in prevW H is decide (gj.inputs.toFinset ⊆ H)!
    have hwire_j : ∀ H, (prevW H).getD i false = decide (gj.inputs.toFinset ⊆ H) := by
      intro H
      have hi_eq : i = (vecOfEdges n H).length + j := by rw [vecOfEdges_len]; omega
      rw [hi_eq]
      let Cpref : Circuit := { gates := C.gates.take j_out, output := 0 }
      have hgj_take : Cpref.gates[j]? = some gj := by
        dsimp [Cpref, gj]
        rw [List.getElem?_take_of_lt hj_lt, List.getElem?_eq_getElem hj_lt_len]
      have hstep := wires_getD_gate Cpref (vecOfEdges n H) j gj hgj_take
      dsimp only [Cpref] at hstep
      change (Cpref.wires (vecOfEdges n H)).getD ((vecOfEdges n H).length + j) false = _
      rw [hstep, hgj_op]
      simp only [GateOp.eval, List.all_eq_true, id_eq]
      -- Simplify by showing both sides are equal booleans via iff
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        id_eq, decide_eq_true_eq]
      constructor
      · intro hall r hr
        have hrmem : r ∈ gj.inputs := List.mem_toFinset.mp hr
        have hrlt : r < n * n := hgj_in r hrmem
        have h1 : ((C.gates.take j_out).take j |>.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) (vecOfEdges n H)).getD r false = true := hall r hrmem
        have hlt_r : r < (vecOfEdges n H).length := by rw [vecOfEdges_len]; exact hrlt
        have hw := wires_getD_lt_foldl ((C.gates.take j_out).take j) (vecOfEdges n H) r hlt_r
        rw [hw, vecOfEdges_getD, decide_eq_true_eq] at h1
        exact h1.2
      · intro hsub r hr
        have hrlt : r < n * n := hgj_in r hr
        have hlt_r : r < (vecOfEdges n H).length := by rw [vecOfEdges_len]; exact hrlt
        have hw := wires_getD_lt_foldl ((C.gates.take j_out).take j) (vecOfEdges n H) r hlt_r
        change ((C.gates.take j_out).take j |>.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) (vecOfEdges n H)).getD r false = true
        rw [hw, vecOfEdges_getD, decide_eq_true_eq]
        exact ⟨hrlt, hsub (List.mem_toFinset.mpr hr)⟩
    have hrew : (∑ H ∈ (cliqueEdges n K).powerset, if (prevW H).getD i false = true then (1 : ZMod 2) else 0) =
        ∑ H ∈ (cliqueEdges n K).powerset, if gj.inputs.toFinset ⊆ H then (1 : ZMod 2) else 0 :=
      Finset.sum_congr rfl (fun H _ => by rw [hwire_j H]; simp)
    rw [hrew, sum_powerset_superset_zmod2] at hsum_ne0
    have heq_set : gj.inputs.toFinset = cliqueEdges n K := by
      by_contra hne
      rw [if_neg hne] at hsum_ne0
      exact hsum_ne0 rfl
    exact ⟨⟨j, hj_lt_len⟩, hj_lt, heq_set⟩
  -- Inject Finset.powersetCard k (Finset.univ : Finset (Fin n)) into Fin C.size!
  let Ks := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  let mapK : {K // K ∈ Ks} → Fin C.size := fun ⟨K, hK⟩ =>
    let hcard : K.card = k := (Finset.mem_powersetCard.mp hK).2
    let j := Classical.choose (hfind_gate K hcard)
    ⟨j.val, j.isLt⟩
  have hinj : Function.Injective mapK := by
    rintro ⟨K1, hK1⟩ ⟨K2, hK2⟩ heq
    have hcard1 : K1.card = k := (Finset.mem_powersetCard.mp hK1).2
    have hcard2 : K2.card = k := (Finset.mem_powersetCard.mp hK2).2
    have hjval : (Classical.choose (hfind_gate K1 hcard1)).val = (Classical.choose (hfind_gate K2 hcard2)).val :=
      congrArg Fin.val heq
    have hs1 := (Classical.choose_spec (hfind_gate K1 hcard1)).2
    have hs2 := (Classical.choose_spec (hfind_gate K2 hcard2)).2
    have hceq : cliqueEdges n K1 = cliqueEdges n K2 := by
      rw [← hs1, ← hs2]; simp only [hjval]
    exact Subtype.ext (cliqueEdges_injective (by omega) hcard1 hcard2 hceq)
  have hle := Fintype.card_le_of_injective mapK hinj
  simp only [Fintype.card_coe, Ks, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle
  exact hle

end PEqualNP.Outside.L_clb_733

theorem PEqualNP.Outside.L_clb_733 :
∀ (n k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  3 ≤ k → k ≤ n →
  (∀ (j : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[j]? = some g →
    (n * n + j = C.output → g.op = PEqualNP.CircuitLowerBounds.GateOp.mod 2) ∧
    (n * n + j ≠ C.output → g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∧ ∀ i ∈ g.inputs, i < n * n)) →
  C.Decides ({x : List Bool | ∃ S : Finset (Fin n), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u < v →
      x.getD (u.val * n + v.val) false = true} : Language Bool) (n * n) →
  n.choose k ≤ C.size := PEqualNP.Outside.L_clb_733.main
