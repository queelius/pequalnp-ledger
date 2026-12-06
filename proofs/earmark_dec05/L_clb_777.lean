import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_777

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private inductive FTree (m : ℕ)
  | leaf (i : Fin m)
  | node (isAnd : Bool) (l r : FTree m)

private def FTree.eval {m : ℕ} (x : Fin m → Bool) : FTree m → Bool
  | .leaf i => x i
  | .node true l r => l.eval x && r.eval x
  | .node false l r => l.eval x || r.eval x

private def FTree.depth {m : ℕ} : FTree m → ℕ
  | .leaf _ => 0
  | .node _ l r => max l.depth r.depth + 1

private def FTree.numLeaves {m : ℕ} : FTree m → ℕ
  | .leaf _ => 1
  | .node _ l r => l.numLeaves + r.numLeaves

-- Helper lemmas for Circuit.wires and Circuit.depths
private lemma wires_len_foldl (gs : List Gate) (acc : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) acc).length =
      acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton]
      simp only [List.length_cons]; omega

private lemma wires_getD_lt_foldl (gs : List Gate) (acc : List Bool) (i : ℕ) (hi : i < acc.length) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) acc).getD i false =
      acc.getD i false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      rw [List.foldl_cons, ih]
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [List.length_append]; omega

private lemma wires_gate_val (gs : List Gate) (acc : List Bool) (j : ℕ) (hj : j < gs.length) :
    (∀ a ∈ gs[j].inputs, a < acc.length + j) →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) acc).getD
      (acc.length + j) false =
      gs[j].op.eval (gs[j].inputs.map fun a =>
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]) acc).getD a false) := by
  induction gs generalizing acc j with
  | nil => cases hj
  | cons g0 gs ih =>
      intro hlt
      cases j with
      | zero =>
          simp only [Nat.add_zero] at hlt ⊢
          simp only [List.foldl_cons, List.getElem_cons_zero]
          set v := g0.op.eval (g0.inputs.map fun k => acc.getD k false)
          have h1 : (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
              (acc ++ [v])).getD acc.length false = (acc ++ [v]).getD acc.length false :=
            wires_getD_lt_foldl gs (acc ++ [v]) acc.length (by rw [List.length_append]; simp)
          rw [h1]
          have h2 : (acc ++ [v]).getD acc.length false = v := by
            simp [List.getD_eq_getElem?_getD]
          rw [h2]
          dsimp only [v]
          congr 1
          refine List.map_congr_left (fun a ha => ?_)
          have ha_lt : a < acc.length := hlt a ha
          symm
          rw [wires_getD_lt_foldl gs (acc ++ [v]) a (by rw [List.length_append]; omega)]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left ha_lt]
      | succ j =>
          simp only [List.foldl_cons, List.getElem_cons_succ]
          have hlen : (acc ++ [g0.op.eval (g0.inputs.map fun k => acc.getD k false)]).length + j =
              acc.length + (j + 1) := by
            rw [List.length_append, List.length_singleton]; omega
          rw [← hlen]
          exact ih (acc ++ [g0.op.eval (g0.inputs.map fun k => acc.getD k false)]) j
            (by simp only [List.length_cons] at hj; omega)
            (fun a ha => by rw [hlen]; exact hlt a ha)

private lemma depths_len_foldl (gs : List Gate) (acc : List ℕ) :
    (gs.foldl (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) acc).length =
      acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih =>
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton]
      simp only [List.length_cons]; omega

private lemma depths_getD_lt_foldl (gs : List Gate) (acc : List ℕ) (i : ℕ) (hi : i < acc.length) :
    (gs.foldl (fun d g => d ++ [(g.inputs.map fun k => d.getD k 0).foldr max 0 + 1]) acc).getD i 0 =
      acc.getD i 0 := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      rw [List.foldl_cons, ih]
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [List.length_append]; omega

private lemma depths_gate_val (gs : List Gate) (acc : List ℕ) (j : ℕ) (hj : j < gs.length) :
    (∀ a ∈ gs[j].inputs, a < acc.length + j) →
    (gs.foldl (fun d g => d ++ [(g.inputs.map fun k => d.getD k 0).foldr max 0 + 1]) acc).getD
      (acc.length + j) 0 =
      (gs[j].inputs.map fun a =>
        (gs.foldl (fun d g => d ++ [(g.inputs.map fun k => d.getD k 0).foldr max 0 + 1]) acc).getD a 0).foldr max 0 + 1 := by
  induction gs generalizing acc j with
  | nil => cases hj
  | cons g0 gs ih =>
      intro hlt
      cases j with
      | zero =>
          simp only [Nat.add_zero] at hlt ⊢
          simp only [List.foldl_cons, List.getElem_cons_zero]
          set v := (g0.inputs.map fun k => acc.getD k 0).foldr max 0 + 1
          have h1 : (gs.foldl (fun d g => d ++ [(g.inputs.map fun k => d.getD k 0).foldr max 0 + 1])
              (acc ++ [v])).getD acc.length 0 = (acc ++ [v]).getD acc.length 0 :=
            depths_getD_lt_foldl gs (acc ++ [v]) acc.length (by rw [List.length_append]; simp)
          rw [h1]
          have h2 : (acc ++ [v]).getD acc.length 0 = v := by
            simp [List.getD_eq_getElem?_getD]
          rw [h2]
          dsimp only [v]
          congr 2
          refine List.map_congr_left (fun a ha => ?_)
          have ha_lt : a < acc.length := hlt a ha
          symm
          rw [depths_getD_lt_foldl gs (acc ++ [v]) a (by rw [List.length_append]; omega)]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left ha_lt]
      | succ j =>
          simp only [List.foldl_cons, List.getElem_cons_succ]
          have hlen : (acc ++ [(g0.inputs.map fun k => acc.getD k 0).foldr max 0 + 1]).length + j =
              acc.length + (j + 1) := by
            rw [List.length_append, List.length_singleton]; omega
          rw [← hlen]
          exact ih (acc ++ [(g0.inputs.map fun k => acc.getD k 0).foldr max 0 + 1]) j
            (by simp only [List.length_cons] at hj; omega)
            (fun a ha => by rw [hlen]; exact hlt a ha)

-- Convert a tree-like Monotone2 circuit on m inputs into an FTree m
private def wireTree (m : ℕ) (ψ : Circuit)
    (h2 : ∀ g ∈ ψ.gates, g.inputs.length = 2)
    (hacyc : ∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < m + (j : ℕ)) :
    (w : ℕ) → w < m + ψ.gates.length → FTree m
  | w, hw =>
      if h : w < m then
        .leaf ⟨w, h⟩
      else
        let j : Fin ψ.gates.length := ⟨w - m, by omega⟩
        let g := ψ.gates.get j
        have hlen : g.inputs.length = 2 := h2 g (List.get_mem ψ.gates j)
        let a := g.inputs[0]'(by omega)
        let b := g.inputs[1]'(by omega)
        have ha : a < w := by
          have := hacyc j a (List.getElem_mem _)
          dsimp [j] at this; omega
        have hb : b < w := by
          have := hacyc j b (List.getElem_mem _)
          dsimp [j] at this; omega
        let isAnd : Bool := match g.op with | GateOp.and => true | _ => false
        .node isAnd
          (wireTree m ψ h2 hacyc a (by omega))
          (wireTree m ψ h2 hacyc b (by omega))
termination_by w => w

private def wireUsed (m : ℕ) (ψ : Circuit)
    (h2 : ∀ g ∈ ψ.gates, g.inputs.length = 2)
    (hacyc : ∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < m + (j : ℕ)) :
    (w : ℕ) → w < m + ψ.gates.length → Finset (Fin ψ.gates.length)
  | w, hw =>
      if h : w < m then
        ∅
      else
        let j : Fin ψ.gates.length := ⟨w - m, by omega⟩
        let g := ψ.gates.get j
        have hlen : g.inputs.length = 2 := h2 g (List.get_mem ψ.gates j)
        let a := g.inputs[0]'(by omega)
        let b := g.inputs[1]'(by omega)
        have ha : a < w := by
          have := hacyc j a (List.getElem_mem _)
          dsimp [j] at this; omega
        have hb : b < w := by
          have := hacyc j b (List.getElem_mem _)
          dsimp [j] at this; omega
        insert j (wireUsed m ψ h2 hacyc a (by omega) ∪ wireUsed m ψ h2 hacyc b (by omega))
termination_by w => w

private lemma wireUsed_le (m : ℕ) (ψ : Circuit)
    (h2 : ∀ g ∈ ψ.gates, g.inputs.length = 2)
    (hacyc : ∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < m + (j : ℕ)) :
    ∀ (w : ℕ) (hw : w < m + ψ.gates.length) (k : Fin ψ.gates.length),
      k ∈ wireUsed m ψ h2 hacyc w hw → m + (k : ℕ) ≤ w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw k hk
      rw [wireUsed] at hk
      by_cases hlt : w < m
      · rw [dif_pos hlt] at hk; exact (Finset.notMem_empty k hk).elim
      · rw [dif_neg hlt] at hk
        simp only [Finset.mem_insert, Finset.mem_union] at hk
        let j : Fin ψ.gates.length := ⟨w - m, by omega⟩
        have hlen : (ψ.gates.get j).inputs.length = 2 := h2 _ (List.get_mem ψ.gates j)
        let a := (ψ.gates.get j).inputs[0]'(by omega)
        let b := (ψ.gates.get j).inputs[1]'(by omega)
        have ha : a < w := by
          have := hacyc j a (List.getElem_mem (l := (ψ.gates.get j).inputs) (n := 0) (by omega))
          dsimp [j] at this; omega
        have hb : b < w := by
          have := hacyc j b (List.getElem_mem (l := (ψ.gates.get j).inputs) (n := 1) (by omega))
          dsimp [j] at this; omega
        rcases hk with rfl | hka | hkb
        · dsimp [j]; omega
        · have := ih a ha (by omega) k hka; omega
        · have := ih b hb (by omega) k hkb; omega

private lemma wireUsed_parent (m : ℕ) (ψ : Circuit)
    (h2 : ∀ g ∈ ψ.gates, g.inputs.length = 2)
    (hacyc : ∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < m + (j : ℕ)) :
    ∀ (w : ℕ) (hw : w < m + ψ.gates.length) (k : Fin ψ.gates.length),
      k ∈ wireUsed m ψ h2 hacyc w hw → m + (k : ℕ) < w →
      ∃ p ∈ wireUsed m ψ h2 hacyc w hw,
        (k : ℕ) < (p : ℕ) ∧ m + (k : ℕ) ∈ (ψ.gates.get p).inputs := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw k hk hkw
      have hk' := hk
      rw [wireUsed] at hk'
      by_cases hlt : w < m
      · rw [dif_pos hlt] at hk'; exact (Finset.notMem_empty k hk').elim
      · rw [dif_neg hlt] at hk'
        simp only [Finset.mem_insert, Finset.mem_union] at hk'
        let j : Fin ψ.gates.length := ⟨w - m, by omega⟩
        have hlen : (ψ.gates.get j).inputs.length = 2 := h2 _ (List.get_mem ψ.gates j)
        let a := (ψ.gates.get j).inputs[0]'(by omega)
        let b := (ψ.gates.get j).inputs[1]'(by omega)
        have ha : a < w := by
          have := hacyc j a (List.getElem_mem _); dsimp [j] at this; omega
        have hb : b < w := by
          have := hacyc j b (List.getElem_mem _); dsimp [j] at this; omega
        have hj_mem : j ∈ wireUsed m ψ h2 hacyc w hw := by
          rw [wireUsed, dif_neg hlt]; exact Finset.mem_insert_self j _
        have ha_sub : wireUsed m ψ h2 hacyc a (by omega) ⊆ wireUsed m ψ h2 hacyc w hw := by
          intro x hx; rw [wireUsed, dif_neg hlt]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
        have hb_sub : wireUsed m ψ h2 hacyc b (by omega) ⊆ wireUsed m ψ h2 hacyc w hw := by
          intro x hx; rw [wireUsed, dif_neg hlt]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
        rcases hk' with rfl | hka | hkb
        · dsimp [j] at hkw; omega
        · have hle := wireUsed_le m ψ h2 hacyc a (by omega) k hka
          by_cases heq : m + (k : ℕ) = a
          · refine ⟨j, hj_mem, by dsimp [j]; omega, ?_⟩
            rw [heq]; exact List.getElem_mem _
          · rcases ih a ha (by omega) k hka (by omega) with ⟨p, hp, hkp, hpin⟩
            exact ⟨p, ha_sub hp, hkp, hpin⟩
        · have hle := wireUsed_le m ψ h2 hacyc b (by omega) k hkb
          by_cases heq : m + (k : ℕ) = b
          · refine ⟨j, hj_mem, by dsimp [j]; omega, ?_⟩
            rw [heq]; exact List.getElem_mem _
          · rcases ih b hb (by omega) k hkb (by omega) with ⟨p, hp, hkp, hpin⟩
            exact ⟨p, hb_sub hp, hkp, hpin⟩

private lemma list_sum_count_ge_two {gs : List Gate} {v : ℕ}
    (p1 p2 : Fin gs.length) (hne : p1 ≠ p2)
    (h1 : v ∈ (gs.get p1).inputs) (h2 : v ∈ (gs.get p2).inputs) :
    2 ≤ (gs.map (fun g => g.inputs.count v)).sum := by
  have hsum : (gs.map (fun g => g.inputs.count v)).sum =
      ∑ i : Fin gs.length, (gs.get i).inputs.count v := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rw [hsum]
  have hc1 : 1 ≤ (gs.get p1).inputs.count v := List.count_pos_iff.mpr h1
  have hc2 : 1 ≤ (gs.get p2).inputs.count v := List.count_pos_iff.mpr h2
  have hpair : ∑ i ∈ ({p1, p2} : Finset (Fin gs.length)), (gs.get i).inputs.count v ≤
      ∑ i : Fin gs.length, (gs.get i).inputs.count v :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  rw [Finset.sum_pair hne] at hpair
  omega

private lemma wireTree_leaves_eq (m : ℕ) (ψ : Circuit)
    (h2 : ∀ g ∈ ψ.gates, g.inputs.length = 2)
    (hacyc : ∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < m + (j : ℕ))
    (hfan : ∀ v : ℕ, m ≤ v → (ψ.gates.map (fun g => g.inputs.count v)).sum ≤ 1) :
    ∀ (w : ℕ) (hw : w < m + ψ.gates.length),
      (wireTree m ψ h2 hacyc w hw).numLeaves = (wireUsed m ψ h2 hacyc w hw).card + 1 := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw
      rw [wireTree, wireUsed]
      by_cases hlt : w < m
      · rw [dif_pos hlt, dif_pos hlt]; rfl
      · rw [dif_neg hlt, dif_neg hlt]
        let j : Fin ψ.gates.length := ⟨w - m, by omega⟩
        have hlen : (ψ.gates.get j).inputs.length = 2 := h2 _ (List.get_mem ψ.gates j)
        let a := (ψ.gates.get j).inputs[0]'(by omega)
        let b := (ψ.gates.get j).inputs[1]'(by omega)
        have ha : a < w := by
          have := hacyc j a (List.getElem_mem _); dsimp [j] at this; omega
        have hb : b < w := by
          have := hacyc j b (List.getElem_mem _); dsimp [j] at this; omega
        let Ua := wireUsed m ψ h2 hacyc a (by omega)
        let Ub := wireUsed m ψ h2 hacyc b (by omega)
        have hj_not_mem : j ∉ Ua ∪ Ub := by
          intro hmem
          rcases Finset.mem_union.mp hmem with h1 | h2'
          · have := wireUsed_le m ψ h2 hacyc a (by omega) j h1; dsimp [j] at this; omega
          · have := wireUsed_le m ψ h2 hacyc b (by omega) j h2'; dsimp [j] at this; omega
        have hdisj : Disjoint Ua Ub := by
          rw [Finset.disjoint_iff_inter_eq_empty]
          by_contra hne
          have hnon : (Ua ∩ Ub).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
          let k := (Ua ∩ Ub).max' hnon
          have hk_mem : k ∈ Ua ∩ Ub := Finset.max'_mem _ hnon
          have hka : k ∈ Ua := (Finset.mem_inter.mp hk_mem).1
          have hkb : k ∈ Ub := (Finset.mem_inter.mp hk_mem).2
          have hle_a := wireUsed_le m ψ h2 hacyc a (by omega) k hka
          have hle_b := wireUsed_le m ψ h2 hacyc b (by omega) k hkb
          have hfan_k := hfan (m + (k : ℕ)) (by omega)
          by_cases ha_eq : m + (k : ℕ) = a
          · by_cases hb_eq : m + (k : ℕ) = b
            · -- Both inputs of gate j equal m + k
              have hinputs : (ψ.gates.get j).inputs = [a, b] := by
                apply List.ext_getElem
                · simpa using hlen
                · intro idx hidx _
                  have hidx2 : idx < 2 := by omega
                  interval_cases idx <;> rfl
              have hcnt : (ψ.gates.get j).inputs.count (m + (k : ℕ)) = 2 := by
                rw [hinputs, ← ha_eq, ← hb_eq]; simp
              have hge : 2 ≤ (ψ.gates.map (fun g => g.inputs.count (m + (k : ℕ)))).sum := by
                have hmem : (ψ.gates.get j).inputs.count (m + (k : ℕ)) ∈
                    ψ.gates.map (fun g => g.inputs.count (m + (k : ℕ))) :=
                  List.mem_map.mpr ⟨ψ.gates.get j, List.get_mem ψ.gates j, rfl⟩
                have hle_sum := List.le_sum_of_mem hmem
                omega
              omega
            · rcases wireUsed_parent m ψ h2 hacyc b (by omega) k hkb (by omega) with
                ⟨p, hp, _, hpin⟩
              have hpne : p ≠ j := by
                intro heq; subst heq
                have := wireUsed_le m ψ h2 hacyc b (by omega) j hp
                dsimp [j] at this; omega
              have hj_in : m + (k : ℕ) ∈ (ψ.gates.get j).inputs := by
                rw [ha_eq]; exact List.getElem_mem _
              have h2c := list_sum_count_ge_two p j hpne hpin hj_in
              omega
          · by_cases hb_eq : m + (k : ℕ) = b
            · rcases wireUsed_parent m ψ h2 hacyc a (by omega) k hka (by omega) with
                ⟨p, hp, _, hpin⟩
              have hpne : p ≠ j := by
                intro heq; subst heq
                have := wireUsed_le m ψ h2 hacyc a (by omega) j hp
                dsimp [j] at this; omega
              have hj_in : m + (k : ℕ) ∈ (ψ.gates.get j).inputs := by
                rw [hb_eq]; exact List.getElem_mem _
              have h2c := list_sum_count_ge_two p j hpne hpin hj_in
              omega
            · rcases wireUsed_parent m ψ h2 hacyc a (by omega) k hka (by omega) with
                ⟨p1, hp1, hkp1, hp1in⟩
              rcases wireUsed_parent m ψ h2 hacyc b (by omega) k hkb (by omega) with
                ⟨p2, hp2, hkp2, hp2in⟩
              have hpne : p1 ≠ p2 := by
                intro heq; subst heq
                have hmem : p1 ∈ Ua ∩ Ub := Finset.mem_inter.mpr ⟨hp1, hp2⟩
                have hle := Finset.le_max' (Ua ∩ Ub) p1 hmem
                have : (p1 : ℕ) ≤ (k : ℕ) := hle
                omega
              have h2c := list_sum_count_ge_two p1 p2 hpne hp1in hp2in
              omega
        simp only [FTree.numLeaves]
        rw [ih a ha (by omega), ih b hb (by omega),
          Finset.card_insert_of_notMem hj_not_mem, Finset.card_union_of_disjoint hdisj]
        change (Ua.card + 1) + (Ub.card + 1) = Ua.card + Ub.card + 1 + 1
        omega

private lemma wireTree_eval (m : ℕ) (ψ : Circuit) (hM : Monotone2 ψ)
    (h2 : ∀ g ∈ ψ.gates, g.inputs.length = 2)
    (hacyc : ∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < m + (j : ℕ))
    (x : Fin m → Bool) :
    ∀ (w : ℕ) (hw : w < m + ψ.gates.length),
      (wireTree m ψ h2 hacyc w hw).eval x = (ψ.wires (List.ofFn x)).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw
      rw [wireTree]
      by_cases hlt : w < m
      · rw [dif_pos hlt]
        simp only [FTree.eval, Circuit.wires]
        rw [wires_getD_lt_foldl ψ.gates (List.ofFn x) w (by simp [hlt])]
        simp [List.getD_eq_getElem?_getD, hlt]
      · rw [dif_neg hlt]
        let j : Fin ψ.gates.length := ⟨w - m, by omega⟩
        have hlen : (ψ.gates.get j).inputs.length = 2 := h2 _ (List.get_mem ψ.gates j)
        let a := (ψ.gates.get j).inputs[0]'(by omega)
        let b := (ψ.gates.get j).inputs[1]'(by omega)
        have ha : a < w := by
          have := hacyc j a (List.getElem_mem _); dsimp [j] at this; omega
        have hb : b < w := by
          have := hacyc j b (List.getElem_mem _); dsimp [j] at this; omega
        have hval := wires_gate_val ψ.gates (List.ofFn x) (w - m) (by omega) (by
          intro u hu
          have := hacyc j u (by simpa [j] using hu)
          rw [List.length_ofFn]; dsimp [j] at this; exact this)
        have hw_eq : (List.ofFn x).length + (w - m) = w := by rw [List.length_ofFn]; omega
        rw [hw_eq] at hval
        rw [Circuit.wires, hval]
        have hinputs : ψ.gates[w - m].inputs = [a, b] := by
          have hget : ψ.gates[w - m] = ψ.gates.get j := rfl
          rw [hget]
          apply List.ext_getElem
          · simpa using hlen
          · intro idx hidx _
            have hidx2 : idx < 2 := by omega
            interval_cases idx <;> rfl
        rw [hinputs]
        have hop := (hM (ψ.gates.get j) (List.get_mem ψ.gates j)).1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
        have hget : ψ.gates[w - m] = ψ.gates.get j := rfl
        rw [hget]
        change (FTree.node (match (ψ.gates.get j).op with | GateOp.and => true | _ => false)
          (wireTree m ψ h2 hacyc a (by omega)) (wireTree m ψ h2 hacyc b (by omega))).eval x = _
        rcases hop with hop_and | hop_or
        · simp only [hop_and, FTree.eval, List.map_cons, List.map_nil, GateOp.eval,
            List.all_cons, List.all_nil, id_eq, Bool.and_true]
          rw [ih a ha (by omega), ih b hb (by omega)]
          rfl
        · simp only [hop_or, FTree.eval, List.map_cons, List.map_nil, GateOp.eval,
            List.any_cons, List.any_nil, id_eq, Bool.or_false]
          rw [ih a ha (by omega), ih b hb (by omega)]
          rfl

private lemma wireTree_depth (m : ℕ) (ψ : Circuit)
    (h2 : ∀ g ∈ ψ.gates, g.inputs.length = 2)
    (hacyc : ∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < m + (j : ℕ)) :
    ∀ (w : ℕ) (hw : w < m + ψ.gates.length),
      (wireTree m ψ h2 hacyc w hw).depth = (ψ.depths m).getD w 0 := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw
      rw [wireTree]
      by_cases hlt : w < m
      · rw [dif_pos hlt]
        simp only [FTree.depth, Circuit.depths]
        rw [depths_getD_lt_foldl ψ.gates (List.replicate m 0) w (by simp [hlt])]
        simp [List.getD_eq_getElem?_getD, hlt]
      · rw [dif_neg hlt]
        let j : Fin ψ.gates.length := ⟨w - m, by omega⟩
        have hlen : (ψ.gates.get j).inputs.length = 2 := h2 _ (List.get_mem ψ.gates j)
        let a := (ψ.gates.get j).inputs[0]'(by omega)
        let b := (ψ.gates.get j).inputs[1]'(by omega)
        have ha : a < w := by
          have := hacyc j a (List.getElem_mem _); dsimp [j] at this; omega
        have hb : b < w := by
          have := hacyc j b (List.getElem_mem _); dsimp [j] at this; omega
        have hval := depths_gate_val ψ.gates (List.replicate m 0) (w - m) (by omega) (by
          intro u hu
          have := hacyc j u (by simpa [j] using hu)
          rw [List.length_replicate]; dsimp [j] at this; exact this)
        have hw_eq : (List.replicate m 0).length + (w - m) = w := by rw [List.length_replicate]; omega
        rw [hw_eq] at hval
        rw [Circuit.depths, hval]
        have hinputs : ψ.gates[w - m].inputs = [a, b] := by
          have hget : ψ.gates[w - m] = ψ.gates.get j := rfl
          rw [hget]
          apply List.ext_getElem
          · simpa using hlen
          · intro idx hidx _
            have hidx2 : idx < 2 := by omega
            interval_cases idx <;> rfl
        rw [hinputs]
        change (FTree.node (match (ψ.gates.get j).op with | GateOp.and => true | _ => false)
          (wireTree m ψ h2 hacyc a (by omega)) (wireTree m ψ h2 hacyc b (by omega))).depth = _
        simp only [FTree.depth, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
          Nat.max_zero]
        rw [ih a ha (by omega), ih b hb (by omega)]
        rfl

-- Part 1 & 2 core: from any FTree m to a KW protocol on (Fin m → Bool)
private lemma ftree_to_protocol {m : ℕ} (t : FTree m) :
    ∃ (d : ℕ) (τ : (Fin m → Bool) → (Fin m → Bool) → Fin d → Bool) (o : (Fin d → Bool) → Fin m),
      d = t.depth ∧
      (∀ t0 : Fin d, ∀ w : Fin d → Bool,
        (∀ x y y' : Fin m → Bool, (∀ u < t0, τ x y u = w u) → (∀ u < t0, τ x y' u = w u) →
          τ x y t0 = τ x y' t0) ∨
        (∀ x x' y : Fin m → Bool, (∀ u < t0, τ x y u = w u) → (∀ u < t0, τ x' y u = w u) →
          τ x y t0 = τ x' y t0)) ∧
      (∀ x y : Fin m → Bool, t.eval x = true → t.eval y = false →
        x (o (τ x y)) = true ∧ y (o (τ x y)) = false) ∧
      ∀ A B : Finset (Fin m → Bool),
        (∀ x ∈ A, t.eval x = true) → (∀ y ∈ B, t.eval y = false) →
        ((A ×ˢ B).image (fun p => τ p.1 p.2)).card ≤ t.numLeaves := by
  classical
  induction t with
  | leaf i =>
      refine ⟨0, fun _ _ => Fin.elim0, fun _ => i, rfl, ?_, ?_, ?_⟩
      · intro t0; exact Fin.elim0 t0
      · intro x y hx hy
        simp only [FTree.eval] at hx hy
        exact ⟨hx, hy⟩
      · intro A B _ _
        have hsub : ((A ×ˢ B).image (fun p : (Fin m → Bool) × (Fin m → Bool) => (Fin.elim0 : Fin 0 → Bool))) ⊆
            {Fin.elim0} := by
          intro s hs
          simp only [Finset.mem_image] at hs
          rcases hs with ⟨_, _, rfl⟩
          exact Finset.mem_singleton_self _
        exact (Finset.card_le_card hsub).trans (by simp [FTree.numLeaves])
  | node isAnd l r ihl ihr =>
      rcases ihl with ⟨dl, τl, ol, hdl, hprotl, hcorrl, hcardl⟩
      rcases ihr with ⟨dr, τr, or_, hdr, hprotr, hcorrr, hcardr⟩
      let d := max dl dr + 1
      let padL : (Fin dl → Bool) → Fin (max dl dr) → Bool := fun s k =>
        if h : (k : ℕ) < dl then s ⟨(k : ℕ), h⟩ else false
      let padR : (Fin dr → Bool) → Fin (max dl dr) → Bool := fun s k =>
        if h : (k : ℕ) < dr then s ⟨(k : ℕ), h⟩ else false
      let unpadL : (Fin (max dl dr) → Bool) → Fin dl → Bool := fun s k =>
        s ⟨(k : ℕ), by omega⟩
      let unpadR : (Fin (max dl dr) → Bool) → Fin dr → Bool := fun s k =>
        s ⟨(k : ℕ), by omega⟩
      have hunpadL : ∀ s, unpadL (padL s) = s := by
        intro s; funext k; simp [unpadL, padL, k.isLt]
      have hunpadR : ∀ s, unpadR (padR s) = s := by
        intro s; funext k; simp [unpadR, padR, k.isLt]
      let bit : (Fin m → Bool) → (Fin m → Bool) → Bool :=
        if isAnd then fun _ y => l.eval y else fun x _ => !(l.eval x)
      let τ : (Fin m → Bool) → (Fin m → Bool) → Fin d → Bool := fun x y t0 =>
        if h0 : (t0 : ℕ) = 0 then bit x y
        else
          let k : Fin (max dl dr) := ⟨(t0 : ℕ) - 1, by omega⟩
          if bit x y = false then padL (τl x y) k else padR (τr x y) k
      let o : (Fin d → Bool) → Fin m := fun s =>
        if s ⟨0, by omega⟩ = false then
          ol (unpadL (fun k => s ⟨(k : ℕ) + 1, by omega⟩))
        else
          or_ (unpadR (fun k => s ⟨(k : ℕ) + 1, by omega⟩))
      refine ⟨d, τ, o, ?_, ?_, ?_, ?_⟩
      · simp [d, FTree.depth, hdl, hdr]
      · intro t0 w
        by_cases ht0 : (t0 : ℕ) = 0
        · cases isAnd
          · left
            intro x y y' _ _
            simp only [τ, dif_pos ht0, bit, Bool.false_eq_true, ↓reduceIte]
          · right
            intro x x' y _ _
            simp only [τ, dif_pos ht0, bit, ↓reduceIte]
        · have hk_lt : (t0 : ℕ) - 1 < max dl dr := by omega
          by_cases hw0 : w ⟨0, by omega⟩ = false
          · by_cases hkl : (t0 : ℕ) - 1 < dl
            · let kl : Fin dl := ⟨(t0 : ℕ) - 1, hkl⟩
              let wl : Fin dl → Bool := fun u => w ⟨(u : ℕ) + 1, by omega⟩
              have hpre_l : ∀ x y, (∀ u < t0, τ x y u = w u) →
                  bit x y = false ∧ ∀ u < kl, τl x y u = wl u := by
                intro x y hpre
                have h0eq : τ x y ⟨0, by omega⟩ = w ⟨0, by omega⟩ :=
                  hpre ⟨0, by omega⟩ (by show 0 < (t0 : ℕ); omega)
                have hbit : bit x y = false := by
                  simp only [τ, ↓reduceDIte] at h0eq
                  rw [h0eq, hw0]
                refine ⟨hbit, fun u hu => ?_⟩
                have hlt_u : (⟨(u : ℕ) + 1, by omega⟩ : Fin d) < t0 := by
                  show (u : ℕ) + 1 < (t0 : ℕ)
                  have : (u : ℕ) < (kl : ℕ) := hu
                  dsimp [kl] at this; omega
                have hueq := hpre ⟨(u : ℕ) + 1, by omega⟩ hlt_u
                simp only [τ, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel,
                  hbit, ↓reduceIte, padL, u.isLt] at hueq
                exact hueq
              rcases hprotl kl wl with hA | hB
              · left
                intro x y y' h1 h2
                rcases hpre_l x y h1 with ⟨hb1, hp1⟩
                rcases hpre_l x y' h2 with ⟨hb2, hp2⟩
                simp only [τ, dif_neg ht0, hb1, hb2, ↓reduceIte, padL, dif_pos hkl]
                exact hA x y y' hp1 hp2
              · right
                intro x x' y h1 h2
                rcases hpre_l x y h1 with ⟨hb1, hp1⟩
                rcases hpre_l x' y h2 with ⟨hb2, hp2⟩
                simp only [τ, dif_neg ht0, hb1, hb2, ↓reduceIte, padL, dif_pos hkl]
                exact hB x x' y hp1 hp2
            · left
              intro x y y' h1 h2
              have h0a := h1 ⟨0, by omega⟩ (by show 0 < (t0 : ℕ); omega)
              have h0b := h2 ⟨0, by omega⟩ (by show 0 < (t0 : ℕ); omega)
              simp only [τ, ↓reduceDIte] at h0a h0b
              have hb1 : bit x y = false := h0a.trans hw0
              have hb2 : bit x y' = false := h0b.trans hw0
              simp only [τ, dif_neg ht0, hb1, hb2, ↓reduceIte, padL, dif_neg hkl]
          · have hw0t : w ⟨0, by omega⟩ = true := by cases h : w ⟨0, by omega⟩ <;> simp_all
            by_cases hkr : (t0 : ℕ) - 1 < dr
            · let kr : Fin dr := ⟨(t0 : ℕ) - 1, hkr⟩
              let wr : Fin dr → Bool := fun u => w ⟨(u : ℕ) + 1, by omega⟩
              have hpre_r : ∀ x y, (∀ u < t0, τ x y u = w u) →
                  bit x y = true ∧ ∀ u < kr, τr x y u = wr u := by
                intro x y hpre
                have h0eq : τ x y ⟨0, by omega⟩ = w ⟨0, by omega⟩ :=
                  hpre ⟨0, by omega⟩ (by show 0 < (t0 : ℕ); omega)
                have hbit : bit x y = true := by
                  simp only [τ, ↓reduceDIte] at h0eq
                  rw [h0eq, hw0t]
                refine ⟨hbit, fun u hu => ?_⟩
                have hlt_u : (⟨(u : ℕ) + 1, by omega⟩ : Fin d) < t0 := by
                  show (u : ℕ) + 1 < (t0 : ℕ)
                  have : (u : ℕ) < (kr : ℕ) := hu
                  dsimp [kr] at this; omega
                have hueq := hpre ⟨(u : ℕ) + 1, by omega⟩ hlt_u
                simp only [τ, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel,
                  hbit, Bool.true_eq_false, ↓reduceIte, padR, u.isLt] at hueq
                exact hueq
              rcases hprotr kr wr with hA | hB
              · left
                intro x y y' h1 h2
                rcases hpre_r x y h1 with ⟨hb1, hp1⟩
                rcases hpre_r x y' h2 with ⟨hb2, hp2⟩
                simp only [τ, dif_neg ht0, hb1, hb2, Bool.true_eq_false, ↓reduceIte, padR, dif_pos hkr]
                exact hA x y y' hp1 hp2
              · right
                intro x x' y h1 h2
                rcases hpre_r x y h1 with ⟨hb1, hp1⟩
                rcases hpre_r x' y h2 with ⟨hb2, hp2⟩
                simp only [τ, dif_neg ht0, hb1, hb2, Bool.true_eq_false, ↓reduceIte, padR, dif_pos hkr]
                exact hB x x' y hp1 hp2
            · left
              intro x y y' h1 h2
              have h0a := h1 ⟨0, by omega⟩ (by show 0 < (t0 : ℕ); omega)
              have h0b := h2 ⟨0, by omega⟩ (by show 0 < (t0 : ℕ); omega)
              simp only [τ, ↓reduceDIte] at h0a h0b
              have hb1 : bit x y = true := h0a.trans hw0t
              have hb2 : bit x y' = true := h0b.trans hw0t
              simp only [τ, dif_neg ht0, hb1, hb2, Bool.true_eq_false, ↓reduceIte, padR, dif_neg hkr]
      · intro x y hx hy
        have hτ0 : τ x y ⟨0, by omega⟩ = bit x y := by simp [τ]
        have htail : ∀ k : Fin (max dl dr), τ x y ⟨(k : ℕ) + 1, by omega⟩ =
            if bit x y = false then padL (τl x y) k else padR (τr x y) k := by
          intro k
          simp only [τ, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        have ho_eq : o (τ x y) = if bit x y = false then ol (τl x y) else or_ (τr x y) := by
          simp only [o, hτ0]
          split_ifs with hb
          · have hfn : (fun k : Fin (max dl dr) => τ x y ⟨(k : ℕ) + 1, by omega⟩) = padL (τl x y) := by
              funext k; rw [htail k, if_pos hb]
            rw [hfn, hunpadL]
          · have hfn : (fun k : Fin (max dl dr) => τ x y ⟨(k : ℕ) + 1, by omega⟩) = padR (τr x y) := by
              funext k; rw [htail k, if_neg hb]
            rw [hfn, hunpadR]
        rw [ho_eq]
        cases isAnd
        · -- OR gate: bit x y = !(l.eval x)
          simp only [FTree.eval, Bool.or_eq_true, Bool.or_eq_false_iff] at hx hy
          simp only [bit, Bool.false_eq_true, ↓reduceIte]
          by_cases hlx : l.eval x = true
          · simp only [hlx, Bool.not_true, ↓reduceIte]
            exact hcorrl x y hlx hy.1
          · have hlxf : l.eval x = false := by cases h : l.eval x <;> simp_all
            have hrx : r.eval x = true := by rcases hx with h | h <;> simp_all
            simp only [hlxf, Bool.not_false, Bool.true_eq_false, ↓reduceIte]
            exact hcorrr x y hrx hy.2
        · -- AND gate: bit x y = l.eval y
          simp only [FTree.eval, Bool.and_eq_true, Bool.and_eq_false_iff] at hx hy
          simp only [bit, ↓reduceIte]
          by_cases hly : l.eval y = false
          · simp only [hly, ↓reduceIte]
            exact hcorrl x y hx.1 hly
          · have hlyt : l.eval y = true := by cases h : l.eval y <;> simp_all
            have hry : r.eval y = false := by rcases hy with h | h <;> simp_all
            simp only [hlyt, Bool.true_eq_false, ↓reduceIte]
            exact hcorrr x y hx.2 hry
      · intro A B hA hB
        let liftL : (Fin dl → Bool) → Fin d → Bool := fun s t0 =>
          if h0 : (t0 : ℕ) = 0 then false else padL s ⟨(t0 : ℕ) - 1, by omega⟩
        let liftR : (Fin dr → Bool) → Fin d → Bool := fun s t0 =>
          if h0 : (t0 : ℕ) = 0 then true else padR s ⟨(t0 : ℕ) - 1, by omega⟩
        let AL := if isAnd then A else A.filter (fun x => l.eval x = true)
        let AR := if isAnd then A else A.filter (fun x => l.eval x = false)
        let BL := if isAnd then B.filter (fun y => l.eval y = false) else B
        let BR := if isAnd then B.filter (fun y => l.eval y = true) else B
        have hsub : (A ×ˢ B).image (fun p => τ p.1 p.2) ⊆
            ((AL ×ˢ BL).image (fun p => τl p.1 p.2)).image liftL ∪
            ((AR ×ˢ BR).image (fun p => τr p.1 p.2)).image liftR := by
          intro s hs
          rcases Finset.mem_image.mp hs with ⟨⟨x, y⟩, hxy, rfl⟩
          rcases Finset.mem_product.mp hxy with ⟨hxA, hyB⟩
          by_cases hb : bit x y = false
          · apply Finset.mem_union_left
            refine Finset.mem_image.mpr ⟨τl x y, Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩, ?_⟩
            · cases isAnd
              · simp only [bit, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_false'] at hb
                exact Finset.mem_filter.mpr ⟨hxA, hb⟩
              · simpa [AL] using hxA
            · cases isAnd
              · simpa [BL] using hyB
              · simp only [bit, ↓reduceIte] at hb
                exact Finset.mem_filter.mpr ⟨hyB, hb⟩
            · funext t0
              simp only [liftL, τ]
              split_ifs <;> simp_all
          · have hbt : bit x y = true := by cases h : bit x y <;> simp_all
            apply Finset.mem_union_right
            refine Finset.mem_image.mpr ⟨τr x y, Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩, ?_⟩
            · cases isAnd
              · simp only [bit, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hbt
                exact Finset.mem_filter.mpr ⟨hxA, hbt⟩
              · simpa [AR] using hxA
            · cases isAnd
              · simpa [BR] using hyB
              · simp only [bit, ↓reduceIte] at hbt
                exact Finset.mem_filter.mpr ⟨hyB, hbt⟩
            · funext t0
              simp only [liftR, τ]
              split_ifs <;> simp_all
        have hAL : ∀ x ∈ AL, l.eval x = true := by
          intro x hx
          cases isAnd
          · exact (Finset.mem_filter.mp hx).2
          · have h1 := hA x (by simpa [AL] using hx)
            simp only [FTree.eval, Bool.and_eq_true] at h1
            exact h1.1
        have hBL : ∀ y ∈ BL, l.eval y = false := by
          intro y hy
          cases isAnd
          · have h1 := hB y (by simpa [BL] using hy)
            simp only [FTree.eval, Bool.or_eq_false_iff] at h1
            exact h1.1
          · exact (Finset.mem_filter.mp hy).2
        have hAR : ∀ x ∈ AR, r.eval x = true := by
          intro x hx
          cases isAnd
          · rcases Finset.mem_filter.mp hx with ⟨hxA, hlx⟩
            have h1 := hA x hxA
            simp only [FTree.eval, Bool.or_eq_true] at h1
            rcases h1 with h | h <;> simp_all
          · have h1 := hA x (by simpa [AR] using hx)
            simp only [FTree.eval, Bool.and_eq_true] at h1
            exact h1.2
        have hBR : ∀ y ∈ BR, r.eval y = false := by
          intro y hy
          cases isAnd
          · have h1 := hB y (by simpa [BR] using hy)
            simp only [FTree.eval, Bool.or_eq_false_iff] at h1
            exact h1.2
          · rcases Finset.mem_filter.mp hy with ⟨hyB, hly⟩
            have h1 := hB y hyB
            simp only [FTree.eval, Bool.and_eq_false_iff] at h1
            rcases h1 with h | h <;> simp_all
        calc ((A ×ˢ B).image (fun p => τ p.1 p.2)).card
            ≤ (((AL ×ˢ BL).image (fun p => τl p.1 p.2)).image liftL ∪
               ((AR ×ˢ BR).image (fun p => τr p.1 p.2)).image liftR).card := Finset.card_le_card hsub
          _ ≤ (((AL ×ˢ BL).image (fun p => τl p.1 p.2)).image liftL).card +
              (((AR ×ˢ BR).image (fun p => τr p.1 p.2)).image liftR).card := Finset.card_union_le _ _
          _ ≤ ((AL ×ˢ BL).image (fun p => τl p.1 p.2)).card +
              ((AR ×ˢ BR).image (fun p => τr p.1 p.2)).card :=
                Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ ≤ l.numLeaves + r.numLeaves := Nat.add_le_add (hcardl AL BL hAL hBL) (hcardr AR BR hAR hBR)
          _ = (FTree.node isAnd l r).numLeaves := rfl

-- Part 3 core: from KW protocol to FTree n
private lemma protocol_to_ftree {n : ℕ} :
    ∀ (d : ℕ) (τ : (Fin n → Bool) → (Fin n → Bool) → Fin d → Bool) (o : (Fin d → Bool) → Fin n)
      (A B : Finset (Fin n → Bool)),
      A.Nonempty → B.Nonempty →
      (∀ t : Fin d, ∀ w : Fin d → Bool,
        (∀ x y y' : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
          τ x y t = τ x y' t) ∨
        (∀ x x' y : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
          τ x y t = τ x' y t)) →
      (∀ x ∈ A, ∀ y ∈ B, x (o (τ x y)) = true ∧ y (o (τ x y)) = false) →
      ∃ t : FTree n,
        t.numLeaves ≤ ((A ×ˢ B).image (fun p => τ p.1 p.2)).card ∧
        t.depth ≤ d ∧
        (∀ x ∈ A, t.eval x = true) ∧ (∀ y ∈ B, t.eval y = false) := by
  classical
  intro d
  induction d with
  | zero =>
      intro τ o A B hA hB _ hcorr
      let s0 : Fin 0 → Bool := Fin.elim0
      refine ⟨.leaf (o s0), ?_, le_rfl, ?_, ?_⟩
      · rcases hA with ⟨x0, hx0⟩
        rcases hB with ⟨y0, hy0⟩
        have hne : ((A ×ˢ B).image (fun p => τ p.1 p.2)).Nonempty :=
          ⟨τ x0 y0, Finset.mem_image.mpr ⟨(x0, y0), Finset.mem_product.mpr ⟨hx0, hy0⟩, rfl⟩⟩
        have hpos := Finset.card_pos.mpr hne
        exact hpos
      · intro x hx
        rcases hB with ⟨y0, hy0⟩
        have h := (hcorr x hx y0 hy0).1
        have heq : τ x y0 = s0 := Subsingleton.elim _ _
        rwa [heq] at h
      · intro y hy
        rcases hA with ⟨x0, hx0⟩
        have h := (hcorr x0 hx0 y hy).2
        have heq : τ x0 y = s0 := Subsingleton.elim _ _
        rwa [heq] at h
  | succ d ih =>
      intro τ o A B hA hB hprot hcorr
      let w0 : Fin (d + 1) → Bool := fun _ => false
      have h0 := hprot 0 w0
      have hsub_prot : ∀ (b : Bool),
          ∀ t : Fin d, ∀ w : Fin d → Bool,
            (∀ x y y' : Fin n → Bool,
              (∀ u < t, τ x y u.succ = w u) → (∀ u < t, τ x y' u.succ = w u) →
              τ x y 0 = b → τ x y' 0 = b → τ x y t.succ = τ x y' t.succ) ∨
            (∀ x x' y : Fin n → Bool,
              (∀ u < t, τ x y u.succ = w u) → (∀ u < t, τ x' y u.succ = w u) →
              τ x y 0 = b → τ x' y 0 = b → τ x y t.succ = τ x' y t.succ) := by
        intro b t w
        let w' : Fin (d + 1) → Bool := Fin.cons b w
        rcases hprot t.succ w' with hPA | hPB
        · left
          intro x y y' h1 h2 hb1 hb2
          apply hPA x y y'
          · intro u
            refine Fin.cases ?_ ?_ u
            · intro _; simpa [w'] using hb1
            · intro u' hu; exact h1 u' (Fin.succ_lt_succ_iff.mp hu)
          · intro u
            refine Fin.cases ?_ ?_ u
            · intro _; simpa [w'] using hb2
            · intro u' hu; exact h2 u' (Fin.succ_lt_succ_iff.mp hu)
        · right
          intro x x' y h1 h2 hb1 hb2
          apply hPB x x' y
          · intro u
            refine Fin.cases ?_ ?_ u
            · intro _; simpa [w'] using hb1
            · intro u' hu; exact h1 u' (Fin.succ_lt_succ_iff.mp hu)
          · intro u
            refine Fin.cases ?_ ?_ u
            · intro _; simpa [w'] using hb2
            · intro u' hu; exact h2 u' (Fin.succ_lt_succ_iff.mp hu)
      -- Wait: hprot on τ' needs to hold for ALL x, y (even outside A_b x B_b)!
      -- Clean trick: define τ_b x y k := if τ x y 0 = b then τ x y k.succ else w_default?
      -- NO! Better: if Alice speaks at 0, bit x := τ x y0 0 depends ONLY on x!
      -- If we want τ_b to be a valid protocol globally, just define:
      -- τ_b x y k := τ x y k.succ when x has bit x = b, and constant false otherwise?
      -- WAIT: if Alice speaks at 0, does τ x y 0 = τ x y' 0 hold for ALL x, y, y'? YES!!
      -- Because at t = 0, `∀ u < 0` is VACUOUS for EVERY x, y, y'!
      -- So we can replace x (when bit x ≠ b) by a fixed x_b ∈ A_b (which has bit x_b = b)!
      -- Check: replace x by `fx x := if bit x = b then x else x_b`!
      -- Then for ALL x, y: `τ (fx x) y 0 = b` ALWAYS!!
      -- And `τ' x y k := τ (fx x) y k.succ` is a GLOBALLY VALID protocol on ALL (Fin n → Bool)!!
      rcases h0 with hAlice | hBob
      · -- Alice speaks at step 0
        rcases hB with ⟨y0, hy0⟩
        let bit : (Fin n → Bool) → Bool := fun x => τ x y0 0
        have hbit : ∀ x y, τ x y 0 = bit x := fun x y =>
          hAlice x y y0 (fun u hu => (Nat.not_lt_zero _ hu).elim) (fun u hu => (Nat.not_lt_zero _ hu).elim)
        let A0 := A.filter (fun x => bit x = false)
        let A1 := A.filter (fun x => bit x = true)
        have hsolve_branch : ∀ (b : Bool) (Ab : Finset (Fin n → Bool)),
            Ab ⊆ A → (∀ x ∈ Ab, bit x = b) → Ab.Nonempty →
            ∃ t : FTree n,
              t.numLeaves ≤ ((Ab ×ˢ B).image (fun p => τ p.1 p.2)).card ∧
              t.depth ≤ d ∧
              (∀ x ∈ Ab, t.eval x = true) ∧ (∀ y ∈ B, t.eval y = false) := by
          intro b Ab hAb_sub hAb_bit hAb_ne
          rcases hAb_ne with ⟨xb, hxb⟩
          let fx : (Fin n → Bool) → (Fin n → Bool) := fun x => if bit x = b then x else xb
          have hfx_bit : ∀ x y, τ (fx x) y 0 = b := by
            intro x y
            rw [hbit]
            simp only [fx]
            split_ifs with h
            · exact h
            · exact hAb_bit xb hxb
          let τ' : (Fin n → Bool) → (Fin n → Bool) → Fin d → Bool := fun x y k => τ (fx x) y k.succ
          let o' : (Fin d → Bool) → Fin n := fun s => o (Fin.cons b s)
          have hprot' : ∀ t : Fin d, ∀ w : Fin d → Bool,
              (∀ x y y' : Fin n → Bool, (∀ u < t, τ' x y u = w u) → (∀ u < t, τ' x y' u = w u) →
                τ' x y t = τ' x y' t) ∨
              (∀ x x' y : Fin n → Bool, (∀ u < t, τ' x y u = w u) → (∀ u < t, τ' x' y u = w u) →
                τ' x y t = τ' x' y t) := by
            intro t w
            rcases hsub_prot b t w with hPA | hPB
            · left
              intro x y y' h1 h2
              exact hPA (fx x) y y' h1 h2 (hfx_bit x y) (hfx_bit x y')
            · right
              intro x x' y h1 h2
              exact hPB (fx x) (fx x') y h1 h2 (hfx_bit x y) (hfx_bit x' y)
          have hcorr' : ∀ x ∈ Ab, ∀ y ∈ B, x (o' (τ' x y)) = true ∧ y (o' (τ' x y)) = false := by
            intro x hx y hy
            have hfx_eq : fx x = x := by simp [fx, hAb_bit x hx]
            have hcons : Fin.cons b (τ' x y) = τ x y := by
              funext k
              refine Fin.cases ?_ ?_ k
              · simp [hbit, hAb_bit x hx]
              · intro k'; simp [τ', hfx_eq]
            simpa [o', hcons] using hcorr x (hAb_sub hx) y hy
          rcases ih τ' o' Ab B ⟨xb, hxb⟩ ⟨y0, hy0⟩ hprot' hcorr' with ⟨t, htl, htd, htA, htB⟩
          have hcard_eq : ((Ab ×ˢ B).image (fun p => τ' p.1 p.2)).card ≤
              ((Ab ×ˢ B).image (fun p => τ p.1 p.2)).card := by
            have hmap : (Ab ×ˢ B).image (fun p => τ' p.1 p.2) =
                ((Ab ×ˢ B).image (fun p => τ p.1 p.2)).image (fun s k => s k.succ) := by
              ext s
              simp only [Finset.mem_image, Finset.mem_product]
              constructor
              · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
                have hfx_eq : fx x = x := by simp [fx, hAb_bit x hx]
                exact ⟨τ x y, ⟨(x, y), ⟨hx, hy⟩, rfl⟩, by funext k; simp [τ', hfx_eq]⟩
              · rintro ⟨s', ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, rfl⟩
                have hfx_eq : fx x = x := by simp [fx, hAb_bit x hx]
                exact ⟨(x, y), ⟨hx, hy⟩, by funext k; simp [τ', hfx_eq]⟩
            rw [hmap]
            exact Finset.card_image_le
          exact ⟨t, htl.trans hcard_eq, htd, htA, htB⟩
        by_cases hA0 : A0.Nonempty
        · by_cases hA1 : A1.Nonempty
          · rcases hsolve_branch false A0 (Finset.filter_subset _ _) (fun x hx => (Finset.mem_filter.mp hx).2) hA0 with
              ⟨t0, hl0, hd0, hA0_ev, hB0_ev⟩
            rcases hsolve_branch true A1 (Finset.filter_subset _ _) (fun x hx => (Finset.mem_filter.mp hx).2) hA1 with
              ⟨t1, hl1, hd1, hA1_ev, hB1_ev⟩
            refine ⟨.node false t0 t1, ?_, ?_, ?_, ?_⟩
            · have hdisj : Disjoint ((A0 ×ˢ B).image (fun p => τ p.1 p.2))
                  ((A1 ×ˢ B).image (fun p => τ p.1 p.2)) := by
                rw [Finset.disjoint_left]
                intro s hs0 hs1
                rcases Finset.mem_image.mp hs0 with ⟨⟨x0, y0'⟩, h0', rfl⟩
                rcases Finset.mem_image.mp hs1 with ⟨⟨x1, y1'⟩, h1', heq⟩
                have hb0 := (Finset.mem_filter.mp (Finset.mem_product.mp h0').1).2
                have hb1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1').1).2
                have h0val := congrFun heq 0
                rw [hbit, hbit, hb0, hb1] at h0val
                exact Bool.noConfusion h0val
              have hsub : ((A0 ×ˢ B).image (fun p => τ p.1 p.2)) ∪
                  ((A1 ×ˢ B).image (fun p => τ p.1 p.2)) ⊆
                  (A ×ˢ B).image (fun p => τ p.1 p.2) := by
                intro s hs
                rcases Finset.mem_union.mp hs with h | h
                · rcases Finset.mem_image.mp h with ⟨p, hp, rfl⟩
                  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
                  exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩, rfl⟩
                · rcases Finset.mem_image.mp h with ⟨p, hp, rfl⟩
                  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
                  exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩, rfl⟩
              calc (FTree.node false t0 t1).numLeaves
                  = t0.numLeaves + t1.numLeaves := rfl
                _ ≤ ((A0 ×ˢ B).image (fun p => τ p.1 p.2)).card +
                    ((A1 ×ˢ B).image (fun p => τ p.1 p.2)).card := Nat.add_le_add hl0 hl1
                _ = (((A0 ×ˢ B).image (fun p => τ p.1 p.2)) ∪
                    ((A1 ×ˢ B).image (fun p => τ p.1 p.2))).card := (Finset.card_union_of_disjoint hdisj).symm
                _ ≤ ((A ×ˢ B).image (fun p => τ p.1 p.2)).card := Finset.card_le_card hsub
            · simp only [FTree.depth]; omega
            · intro x hx
              simp only [FTree.eval, Bool.or_eq_true]
              cases hbx : bit x
              · left; exact hA0_ev x (Finset.mem_filter.mpr ⟨hx, hbx⟩)
              · right; exact hA1_ev x (Finset.mem_filter.mpr ⟨hx, hbx⟩)
            · intro y hy
              simp [FTree.eval, hB0_ev y hy, hB1_ev y hy]
          · have hA_eq : A = A0 := by
              ext x
              simp only [A0, Finset.mem_filter]
              refine ⟨fun hx => ⟨hx, ?_⟩, And.left⟩
              cases hbx : bit x
              · rfl
              · exfalso; exact hA1 ⟨x, Finset.mem_filter.mpr ⟨hx, hbx⟩⟩
            rcases hsolve_branch false A0 (Finset.filter_subset _ _) (fun x hx => (Finset.mem_filter.mp hx).2) hA0 with
              ⟨t0, hl0, hd0, hA0_ev, hB0_ev⟩
            rw [← hA_eq] at hl0 hA0_ev
            exact ⟨t0, hl0, by omega, hA0_ev, hB0_ev⟩
        · have hA_eq : A = A1 := by
            ext x
            simp only [A1, Finset.mem_filter]
            refine ⟨fun hx => ⟨hx, ?_⟩, And.left⟩
            cases hbx : bit x
            · exfalso; exact hA0 ⟨x, Finset.mem_filter.mpr ⟨hx, hbx⟩⟩
            · rfl
          have hA1 : A1.Nonempty := by rw [← hA_eq]; exact hA
          rcases hsolve_branch true A1 (Finset.filter_subset _ _) (fun x hx => (Finset.mem_filter.mp hx).2) hA1 with
            ⟨t1, hl1, hd1, hA1_ev, hB1_ev⟩
          rw [← hA_eq] at hl1 hA1_ev
          exact ⟨t1, hl1, by omega, hA1_ev, hB1_ev⟩
      · -- Bob speaks at step 0
        rcases hA with ⟨x0, hx0⟩
        let bit : (Fin n → Bool) → Bool := fun y => τ x0 y 0
        have hbit : ∀ x y, τ x y 0 = bit y := fun x y =>
          hBob x x0 y (fun u hu => (Nat.not_lt_zero _ hu).elim) (fun u hu => (Nat.not_lt_zero _ hu).elim)
        let B0 := B.filter (fun y => bit y = false)
        let B1 := B.filter (fun y => bit y = true)
        have hsolve_branch : ∀ (b : Bool) (Bb : Finset (Fin n → Bool)),
            Bb ⊆ B → (∀ y ∈ Bb, bit y = b) → Bb.Nonempty →
            ∃ t : FTree n,
              t.numLeaves ≤ ((A ×ˢ Bb).image (fun p => τ p.1 p.2)).card ∧
              t.depth ≤ d ∧
              (∀ x ∈ A, t.eval x = true) ∧ (∀ y ∈ Bb, t.eval y = false) := by
          intro b Bb hBb_sub hBb_bit hBb_ne
          rcases hBb_ne with ⟨yb, hyb⟩
          let fy : (Fin n → Bool) → (Fin n → Bool) := fun y => if bit y = b then y else yb
          have hfy_bit : ∀ x y, τ x (fy y) 0 = b := by
            intro x y
            rw [hbit]
            simp only [fy]
            split_ifs with h
            · exact h
            · exact hBb_bit yb hyb
          let τ' : (Fin n → Bool) → (Fin n → Bool) → Fin d → Bool := fun x y k => τ x (fy y) k.succ
          let o' : (Fin d → Bool) → Fin n := fun s => o (Fin.cons b s)
          have hprot' : ∀ t : Fin d, ∀ w : Fin d → Bool,
              (∀ x y y' : Fin n → Bool, (∀ u < t, τ' x y u = w u) → (∀ u < t, τ' x y' u = w u) →
                τ' x y t = τ' x y' t) ∨
              (∀ x x' y : Fin n → Bool, (∀ u < t, τ' x y u = w u) → (∀ u < t, τ' x' y u = w u) →
                τ' x y t = τ' x' y t) := by
            intro t w
            rcases hsub_prot b t w with hPA | hPB
            · left
              intro x y y' h1 h2
              exact hPA x (fy y) (fy y') h1 h2 (hfy_bit x y) (hfy_bit x y')
            · right
              intro x x' y h1 h2
              exact hPB x x' (fy y) h1 h2 (hfy_bit x y) (hfy_bit x' y)
          have hcorr' : ∀ x ∈ A, ∀ y ∈ Bb, x (o' (τ' x y)) = true ∧ y (o' (τ' x y)) = false := by
            intro x hx y hy
            have hfy_eq : fy y = y := by simp [fy, hBb_bit y hy]
            have hcons : Fin.cons b (τ' x y) = τ x y := by
              funext k
              refine Fin.cases ?_ ?_ k
              · simp [hbit, hBb_bit y hy]
              · intro k'; simp [τ', hfy_eq]
            simpa [o', hcons] using hcorr x hx y (hBb_sub hy)
          rcases ih τ' o' A Bb ⟨x0, hx0⟩ ⟨yb, hyb⟩ hprot' hcorr' with ⟨t, htl, htd, htA, htB⟩
          have hcard_eq : ((A ×ˢ Bb).image (fun p => τ' p.1 p.2)).card ≤
              ((A ×ˢ Bb).image (fun p => τ p.1 p.2)).card := by
            have hmap : (A ×ˢ Bb).image (fun p => τ' p.1 p.2) =
                ((A ×ˢ Bb).image (fun p => τ p.1 p.2)).image (fun s k => s k.succ) := by
              ext s
              simp only [Finset.mem_image, Finset.mem_product]
              constructor
              · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
                have hfy_eq : fy y = y := by simp [fy, hBb_bit y hy]
                exact ⟨τ x y, ⟨(x, y), ⟨hx, hy⟩, rfl⟩, by funext k; simp [τ', hfy_eq]⟩
              · rintro ⟨s', ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, rfl⟩
                have hfy_eq : fy y = y := by simp [fy, hBb_bit y hy]
                exact ⟨(x, y), ⟨hx, hy⟩, by funext k; simp [τ', hfy_eq]⟩
            rw [hmap]
            exact Finset.card_image_le
          exact ⟨t, htl.trans hcard_eq, htd, htA, htB⟩
        by_cases hB0 : B0.Nonempty
        · by_cases hB1 : B1.Nonempty
          · rcases hsolve_branch false B0 (Finset.filter_subset _ _) (fun y hy => (Finset.mem_filter.mp hy).2) hB0 with
              ⟨t0, hl0, hd0, hA0_ev, hB0_ev⟩
            rcases hsolve_branch true B1 (Finset.filter_subset _ _) (fun y hy => (Finset.mem_filter.mp hy).2) hB1 with
              ⟨t1, hl1, hd1, hA1_ev, hB1_ev⟩
            refine ⟨.node true t0 t1, ?_, ?_, ?_, ?_⟩
            · have hdisj : Disjoint ((A ×ˢ B0).image (fun p => τ p.1 p.2))
                  ((A ×ˢ B1).image (fun p => τ p.1 p.2)) := by
                rw [Finset.disjoint_left]
                intro s hs0 hs1
                rcases Finset.mem_image.mp hs0 with ⟨⟨x0', y0⟩, h0', rfl⟩
                rcases Finset.mem_image.mp hs1 with ⟨⟨x1', y1⟩, h1', heq⟩
                have hb0 := (Finset.mem_filter.mp (Finset.mem_product.mp h0').2).2
                have hb1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1').2).2
                have h0val := congrFun heq 0
                rw [hbit, hbit, hb0, hb1] at h0val
                exact Bool.noConfusion h0val
              have hsub : ((A ×ˢ B0).image (fun p => τ p.1 p.2)) ∪
                  ((A ×ˢ B1).image (fun p => τ p.1 p.2)) ⊆
                  (A ×ˢ B).image (fun p => τ p.1 p.2) := by
                intro s hs
                rcases Finset.mem_union.mp hs with h | h
                · rcases Finset.mem_image.mp h with ⟨p, hp, rfl⟩
                  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
                  exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨h1, (Finset.mem_filter.mp h2).1⟩, rfl⟩
                · rcases Finset.mem_image.mp h with ⟨p, hp, rfl⟩
                  rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
                  exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨h1, (Finset.mem_filter.mp h2).1⟩, rfl⟩
              calc (FTree.node true t0 t1).numLeaves
                  = t0.numLeaves + t1.numLeaves := rfl
                _ ≤ ((A ×ˢ B0).image (fun p => τ p.1 p.2)).card +
                    ((A ×ˢ B1).image (fun p => τ p.1 p.2)).card := Nat.add_le_add hl0 hl1
                _ = (((A ×ˢ B0).image (fun p => τ p.1 p.2)) ∪
                    ((A ×ˢ B1).image (fun p => τ p.1 p.2))).card := (Finset.card_union_of_disjoint hdisj).symm
                _ ≤ ((A ×ˢ B).image (fun p => τ p.1 p.2)).card := Finset.card_le_card hsub
            · simp only [FTree.depth]; omega
            · intro x hx
              simp [FTree.eval, hA0_ev x hx, hA1_ev x hx]
            · intro y hy
              simp only [FTree.eval, Bool.and_eq_false_iff]
              cases hby : bit y
              · left; exact hB0_ev y (Finset.mem_filter.mpr ⟨hy, hby⟩)
              · right; exact hB1_ev y (Finset.mem_filter.mpr ⟨hy, hby⟩)
          · have hB_eq : B = B0 := by
              ext y
              simp only [B0, Finset.mem_filter]
              refine ⟨fun hy => ⟨hy, ?_⟩, And.left⟩
              cases hby : bit y
              · rfl
              · exfalso; exact hB1 ⟨y, Finset.mem_filter.mpr ⟨hy, hby⟩⟩
            rcases hsolve_branch false B0 (Finset.filter_subset _ _) (fun y hy => (Finset.mem_filter.mp hy).2) hB0 with
              ⟨t0, hl0, hd0, hA0_ev, hB0_ev⟩
            rw [← hB_eq] at hl0 hB0_ev
            exact ⟨t0, hl0, by omega, hA0_ev, hB0_ev⟩
        · have hB_eq : B = B1 := by
            ext y
            simp only [B1, Finset.mem_filter]
            refine ⟨fun hy => ⟨hy, ?_⟩, And.left⟩
            cases hby : bit y
            · exfalso; exact hB0 ⟨y, Finset.mem_filter.mpr ⟨hy, hby⟩⟩
            · rfl
          have hB1 : B1.Nonempty := by rw [← hB_eq]; exact hB
          rcases hsolve_branch true B1 (Finset.filter_subset _ _) (fun y hy => (Finset.mem_filter.mp hy).2) hB1 with
            ⟨t1, hl1, hd1, hA1_ev, hB1_ev⟩
          rw [← hB_eq] at hl1 hB1_ev
          exact ⟨t1, hl1, by omega, hA1_ev, hB1_ev⟩

-- Convert FTree n back to a formula Circuit satisfying all Part 3 invariants
private def shiftWire (n s : ℕ) (w : ℕ) : ℕ :=
  if w < n then w else w + s

private def shiftGate (n s : ℕ) (g : Gate) : Gate :=
  { op := g.op, inputs := g.inputs.map (shiftWire n s) }

private def ftreeToCircuit {n : ℕ} : FTree n → Circuit
  | .leaf i => { gates := [], output := i.val }
  | .node isAnd l r =>
      let c1 := ftreeToCircuit l
      let c2 := ftreeToCircuit r
      let s1 := c1.gates.length
      let s2 := c2.gates.length
      { gates := c1.gates ++ c2.gates.map (shiftGate n s1) ++
          [{ op := if isAnd then GateOp.and else GateOp.or
             inputs := [c1.output, shiftWire n s1 c2.output] }]
        output := n + s1 + s2 }

private lemma shiftGate_foldl_wires (n s : ℕ) (gs : List Gate)
    (hacyc : ∀ j : Fin gs.length, ∀ a ∈ (gs.get j).inputs, a < n + (j : ℕ)) :
    ∀ (w1 w2 : List Bool),
      w2.length = n → w1.length = n + s →
      (∀ i < n, w1.getD i false = w2.getD i false) →
      ∀ i < n + gs.length,
        ((gs.map (shiftGate n s)).foldl
          (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w1).getD
            (shiftWire n s i) false =
        (gs.foldl
          (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w2).getD i false := by
  have hgen : ∀ (gs : List Gate) (k : ℕ) (w1 w2 : List Bool),
      (∀ j : Fin gs.length, ∀ a ∈ (gs.get j).inputs, a < n + k + (j : ℕ)) →
      w2.length = n + k → w1.length = n + s + k →
      (∀ i < n + k, w1.getD (shiftWire n s i) false = w2.getD i false) →
      ∀ i < n + k + gs.length,
        ((gs.map (shiftGate n s)).foldl
          (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w1).getD
            (shiftWire n s i) false =
        (gs.foldl
          (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w2).getD i false := by
    intro gs
    induction gs with
    | nil =>
        intro k w1 w2 _ _ _ h i hi
        simp only [List.map_nil, List.foldl_nil]
        exact h i (by simp only [List.length_nil, Nat.add_zero] at hi; exact hi)
    | cons g gs ih =>
        intro k w1 w2 ha hw2 hw1 h
        simp only [List.map_cons, List.foldl_cons]
        have hmap : ((shiftGate n s g).inputs.map fun i => w1.getD i false) =
            g.inputs.map fun i => w2.getD i false := by
          simp only [shiftGate, List.map_map]
          refine List.map_congr_left (fun a ham => ?_)
          have ha0 := ha ⟨0, by simp⟩ a (by simpa using ham)
          exact h a (by omega)
        rw [hmap]
        set v := g.op.eval (g.inputs.map fun i => w2.getD i false)
        have hstep := ih (k + 1) (w1 ++ [v]) (w2 ++ [v])
          (fun j a ham => by
            have := ha j.succ a (by simpa using ham)
            dsimp at this; omega)
          (by rw [List.length_append, List.length_singleton, hw2]; omega)
          (by rw [List.length_append, List.length_singleton, hw1]; omega)
          (fun i hi => by
            by_cases hilt : i < n + k
            · have hi1 : shiftWire n s i < w1.length := by
                unfold shiftWire; split_ifs <;> omega
              have hi2 : i < w2.length := by omega
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi1,
                List.getElem?_append_left hi2]
              exact h i hilt
            · have hieq : i = n + k := by omega
              subst hieq
              have hsh : shiftWire n s (n + k) = w1.length := by
                unfold shiftWire; rw [if_neg (by omega)]; omega
              rw [hsh, ← hw2]
              simp [List.getD_eq_getElem?_getD])
        intro i hi
        apply hstep i
        simp only [List.length_cons] at hi; omega
  intro w1 w2 hw2 hw1 h i hi
  exact hgen gs 0 w1 w2 (by simpa using hacyc) (by omega) (by omega) (fun u hu => by
    have hilt : u < n := by omega
    rw [shiftWire, if_pos hilt]
    exact h u hilt) i (by omega)

private lemma shiftGate_foldl_depths (n s : ℕ) (gs : List Gate)
    (hacyc : ∀ j : Fin gs.length, ∀ a ∈ (gs.get j).inputs, a < n + (j : ℕ)) :
    ∀ (d1 d2 : List ℕ),
      d2.length = n → d1.length = n + s →
      (∀ i < n, d1.getD i 0 = d2.getD i 0) →
      ∀ i < n + gs.length,
        ((gs.map (shiftGate n s)).foldl
          (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) d1).getD
            (shiftWire n s i) 0 =
        (gs.foldl
          (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) d2).getD i 0 := by
  have hgen : ∀ (gs : List Gate) (k : ℕ) (d1 d2 : List ℕ),
      (∀ j : Fin gs.length, ∀ a ∈ (gs.get j).inputs, a < n + k + (j : ℕ)) →
      d2.length = n + k → d1.length = n + s + k →
      (∀ i < n + k, d1.getD (shiftWire n s i) 0 = d2.getD i 0) →
      ∀ i < n + k + gs.length,
        ((gs.map (shiftGate n s)).foldl
          (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) d1).getD
            (shiftWire n s i) 0 =
        (gs.foldl
          (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) d2).getD i 0 := by
    intro gs
    induction gs with
    | nil =>
        intro k d1 d2 _ _ _ h i hi
        simp only [List.map_nil, List.foldl_nil]
        exact h i (by simp only [List.length_nil, Nat.add_zero] at hi; exact hi)
    | cons g gs ih =>
        intro k d1 d2 ha hd2 hd1 h
        simp only [List.map_cons, List.foldl_cons]
        have hmap : ((shiftGate n s g).inputs.map fun i => d1.getD i 0) =
            g.inputs.map fun i => d2.getD i 0 := by
          simp only [shiftGate, List.map_map]
          refine List.map_congr_left (fun a ham => ?_)
          have ha0 := ha ⟨0, by simp⟩ a (by simpa using ham)
          exact h a (by omega)
        rw [hmap]
        set v := (g.inputs.map fun i => d2.getD i 0).foldr max 0 + 1
        have hstep := ih (k + 1) (d1 ++ [v]) (d2 ++ [v])
          (fun j a ham => by
            have := ha j.succ a (by simpa using ham)
            dsimp at this; omega)
          (by rw [List.length_append, List.length_singleton, hd2]; omega)
          (by rw [List.length_append, List.length_singleton, hd1]; omega)
          (fun i hi => by
            by_cases hilt : i < n + k
            · have hi1 : shiftWire n s i < d1.length := by
                unfold shiftWire; split_ifs <;> omega
              have hi2 : i < d2.length := by omega
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi1,
                List.getElem?_append_left hi2]
              exact h i hilt
            · have hieq : i = n + k := by omega
              subst hieq
              have hsh : shiftWire n s (n + k) = d1.length := by
                unfold shiftWire; rw [if_neg (by omega)]; omega
              rw [hsh, ← hd2]
              simp [List.getD_eq_getElem?_getD])
        intro i hi
        apply hstep i
        simp only [List.length_cons] at hi; omega
  intro d1 d2 hd2 hd1 h i hi
  exact hgen gs 0 d1 d2 (by simpa using hacyc) (by omega) (by omega) (fun u hu => by
    have hilt : u < n := by omega
    rw [shiftWire, if_pos hilt]
    exact h u hilt) i (by omega)

private lemma ftreeToCircuit_props {n : ℕ} (t : FTree n) :
    Monotone2 (ftreeToCircuit t) ∧
    (∀ g ∈ (ftreeToCircuit t).gates, g.inputs.length = 2) ∧
    (∀ j : Fin (ftreeToCircuit t).gates.length, ∀ a ∈ ((ftreeToCircuit t).gates.get j).inputs, a < n + (j : ℕ)) ∧
    (∀ v : ℕ, n ≤ v → ((ftreeToCircuit t).gates.map (fun g => g.inputs.count v)).sum ≤ 1) ∧
    ((ftreeToCircuit t).gates.length = 0 → (ftreeToCircuit t).output < n) ∧
    ((ftreeToCircuit t).gates.length ≠ 0 → (ftreeToCircuit t).output + 1 = n + (ftreeToCircuit t).gates.length) ∧
    (ftreeToCircuit t).gates.length + 1 = t.numLeaves ∧
    (ftreeToCircuit t).depth n = t.depth ∧
    ∀ x : Fin n → Bool, (ftreeToCircuit t).eval (List.ofFn x) = t.eval x := by
  induction t with
  | leaf i =>
      refine ⟨fun g hg => by simp [ftreeToCircuit] at hg, fun g hg => by simp [ftreeToCircuit] at hg,
        fun j => Fin.elim0 j, fun v _ => by simp [ftreeToCircuit],
        fun _ => i.isLt, fun h => (h rfl).elim, rfl, ?_, ?_⟩
      · simp [ftreeToCircuit, Circuit.depth, Circuit.depths, FTree.depth, List.getD_eq_getElem?_getD, i.isLt]
      · intro x
        simp [ftreeToCircuit, Circuit.eval, Circuit.wires, FTree.eval, List.getD_eq_getElem?_getD, i.isLt]
  | node isAnd l r ihl ihr =>
      rcases ihl with ⟨hM1, h2_1, hacyc1, hfan1, h0_1, hne1, hlen1, hdep1, hev1⟩
      rcases ihr with ⟨hM2, h2_2, hacyc2, hfan2, h0_2, hne2, hlen2, hdep2, hev2⟩
      set c1 := ftreeToCircuit l
      set c2 := ftreeToCircuit r
      set s1 := c1.gates.length
      set s2 := c2.gates.length
      let rootGate : Gate :=
        { op := if isAnd then GateOp.and else GateOp.or
          inputs := [c1.output, shiftWire n s1 c2.output] }
      have hc1_out_lt : c1.output < n + s1 := by
        by_cases h : s1 = 0
        · have := h0_1 h; omega
        · have := hne1 h; omega
      have hc2_out_lt : c2.output < n + s2 := by
        by_cases h : s2 = 0
        · have := h0_2 h; omega
        · have := hne2 h; omega
      have hsh_out_lt : shiftWire n s1 c2.output < n + s1 + s2 := by
        unfold shiftWire; split_ifs <;> omega
      have hM : Monotone2 (ftreeToCircuit (.node isAnd l r)) := by
        intro g hg
        simp only [ftreeToCircuit, List.mem_append, List.mem_map, List.mem_singleton] at hg
        rcases hg with (hg1 | ⟨g2, hg2, rfl⟩) | rfl
        · exact hM1 g hg1
        · rcases hM2 g2 hg2 with ⟨hop, hgl⟩
          exact ⟨hop, by simp [shiftGate, hgl]⟩
        · cases isAnd
          · exact ⟨Or.inr rfl, by simp⟩
          · exact ⟨Or.inl rfl, by simp⟩
      have h2_all : ∀ g ∈ (ftreeToCircuit (.node isAnd l r)).gates, g.inputs.length = 2 := by
        intro g hg
        simp only [ftreeToCircuit, List.mem_append, List.mem_map, List.mem_singleton] at hg
        rcases hg with (hg1 | ⟨g2, hg2, rfl⟩) | rfl
        · exact h2_1 g hg1
        · simp [shiftGate, h2_2 g2 hg2]
        · rfl
      have hacyc_all : ∀ j : Fin (ftreeToCircuit (.node isAnd l r)).gates.length,
          ∀ a ∈ ((ftreeToCircuit (.node isAnd l r)).gates.get j).inputs, a < n + (j : ℕ) := by
        intro j a ha
        have hj_len : (ftreeToCircuit (.node isAnd l r)).gates.length = s1 + s2 + 1 := by
          simp only [ftreeToCircuit, List.length_append, List.length_map, List.length_singleton]
          rfl
        have hlen12 : (c1.gates ++ c2.gates.map (shiftGate n s1)).length = s1 + s2 := by
          simp only [List.length_append, List.length_map]; rfl
        have hgates_eq : (ftreeToCircuit (.node isAnd l r)).gates =
            (c1.gates ++ c2.gates.map (shiftGate n s1)) ++ [rootGate] := rfl
        by_cases hj1 : (j : ℕ) < s1
        · have hget : (ftreeToCircuit (.node isAnd l r)).gates.get j = c1.gates.get ⟨(j : ℕ), hj1⟩ := by
            rw [List.get_eq_getElem, List.get_eq_getElem]
            have h1 : ((c1.gates ++ c2.gates.map (shiftGate n s1)) ++ [rootGate])[(j : ℕ)]'(by rw [← hgates_eq]; exact j.isLt) =
                (c1.gates ++ c2.gates.map (shiftGate n s1))[(j : ℕ)]'(by omega) :=
              List.getElem_append_left (by omega)
            have h2 : (c1.gates ++ c2.gates.map (shiftGate n s1))[(j : ℕ)]'(by omega) = c1.gates[(j : ℕ)]'hj1 :=
              List.getElem_append_left hj1
            exact h1.trans h2
          rw [hget] at ha
          exact hacyc1 ⟨(j : ℕ), hj1⟩ a ha
        · by_cases hj2 : (j : ℕ) < s1 + s2
          · have hget : (ftreeToCircuit (.node isAnd l r)).gates.get j =
                shiftGate n s1 (c2.gates.get ⟨(j : ℕ) - s1, by omega⟩) := by
              rw [List.get_eq_getElem, List.get_eq_getElem]
              have h1 : ((c1.gates ++ c2.gates.map (shiftGate n s1)) ++ [rootGate])[(j : ℕ)]'(by rw [← hgates_eq]; exact j.isLt) =
                  (c1.gates ++ c2.gates.map (shiftGate n s1))[(j : ℕ)]'(by omega) :=
                List.getElem_append_left (by omega)
              have h2 : (c1.gates ++ c2.gates.map (shiftGate n s1))[(j : ℕ)]'(by omega) =
                  (c2.gates.map (shiftGate n s1))[(j : ℕ) - s1]'(by simp only [List.length_map]; change (j : ℕ) - s1 < s2; omega) :=
                List.getElem_append_right (by change s1 ≤ (j : ℕ); omega)
              have h3 : (c2.gates.map (shiftGate n s1))[(j : ℕ) - s1]'(by simp only [List.length_map]; change (j : ℕ) - s1 < s2; omega) =
                  shiftGate n s1 (c2.gates[(j : ℕ) - s1]'(by omega)) :=
                List.getElem_map _
              exact (h1.trans h2).trans h3
            rw [hget] at ha
            simp only [shiftGate, List.mem_map] at ha
            rcases ha with ⟨b, hb, rfl⟩
            have hblt := hacyc2 ⟨(j : ℕ) - s1, by omega⟩ b hb
            dsimp at hblt
            unfold shiftWire; split_ifs <;> omega
          · have hjeq : (j : ℕ) = s1 + s2 := by omega
            have hget : (ftreeToCircuit (.node isAnd l r)).gates.get j = rootGate := by
              rw [List.get_eq_getElem]
              have hidx : (j : ℕ) - (c1.gates ++ c2.gates.map (shiftGate n s1)).length = 0 := by omega
              have h1 : ((c1.gates ++ c2.gates.map (shiftGate n s1)) ++ [rootGate])[(j : ℕ)]'(by rw [← hgates_eq]; exact j.isLt) =
                  ([rootGate])[(j : ℕ) - (c1.gates ++ c2.gates.map (shiftGate n s1)).length]'(by rw [hidx]; simp) :=
                List.getElem_append_right (by omega)
              have h2 : ([rootGate])[(j : ℕ) - (c1.gates ++ c2.gates.map (shiftGate n s1)).length]'(by rw [hidx]; simp) = rootGate := by
                simp [hidx]
              exact h1.trans h2
            rw [hget] at ha
            simp only [rootGate, List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> omega
      have hfan_all : ∀ v : ℕ, n ≤ v →
          ((ftreeToCircuit (.node isAnd l r)).gates.map (fun g => g.inputs.count v)).sum ≤ 1 := by
        intro v hv
        simp only [ftreeToCircuit, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        -- Helper: count of v in c1.gates is 0 if v ≥ n + s1 - 1 (or s1 = 0)
        have hc1_zero : ∀ w, n + s1 ≤ w + 1 → (c1.gates.map (fun g => g.inputs.count w)).sum = 0 := by
          intro w hw
          rw [List.sum_eq_zero_iff]
          intro x hx
          rcases List.mem_map.mp hx with ⟨g, hg, rfl⟩
          rcases List.mem_iff_get.mp hg with ⟨j, rfl⟩
          rw [List.count_eq_zero]
          intro hmem
          have := hacyc1 j w hmem
          omega
        -- Helper: count of v in shifted c2.gates is 0 if v < n + s1, and equals c2 count of (v - s1) if v ≥ n + s1
        have hc2_lt : ∀ w, n ≤ w → w < n + s1 →
            ((c2.gates.map (shiftGate n s1)).map (fun g => g.inputs.count w)).sum = 0 := by
          intro w hwn hws
          rw [List.sum_eq_zero_iff]
          intro x hx
          rcases List.mem_map.mp hx with ⟨g, hg, rfl⟩
          rcases List.mem_map.mp hg with ⟨g2, _, rfl⟩
          rw [List.count_eq_zero]
          intro hmem
          simp only [shiftGate, List.mem_map] at hmem
          rcases hmem with ⟨b, _, hb⟩
          unfold shiftWire at hb
          split_ifs at hb <;> omega
        have hc2_ge : ∀ w, n + s1 ≤ w →
            ((c2.gates.map (shiftGate n s1)).map (fun g => g.inputs.count w)).sum =
            (c2.gates.map (fun g => g.inputs.count (w - s1))).sum := by
          intro w hw
          congr 1
          rw [List.map_map]
          refine List.map_congr_left (fun g2 _ => ?_)
          simp only [Function.comp_apply, shiftGate]
          have hcnt : (g2.inputs.map (shiftWire n s1)).count w = g2.inputs.count (w - s1) := by
            induction g2.inputs with
            | nil => simp
            | cons a as ihas =>
                simp only [List.map_cons, List.count_cons, ihas]
                congr 1
                unfold shiftWire
                by_cases ha : a < n
                · rw [if_pos ha]
                  have h1 : (a == w) = false := beq_false_of_ne (by omega)
                  have h2 : (a == w - s1) = false := beq_false_of_ne (by omega)
                  rw [h1, h2]
                · rw [if_neg ha]
                  by_cases heq : a + s1 = w
                  · have h1 : (a + s1 == w) = true := beq_iff_eq.mpr heq
                    have h2 : (a == w - s1) = true := beq_iff_eq.mpr (by omega)
                    rw [h1, h2]
                  · have h1 : (a + s1 == w) = false := beq_false_of_ne heq
                    have h2 : (a == w - s1) = false := beq_false_of_ne (by omega)
                    rw [h1, h2]
          exact hcnt
        have hroot_cnt : [c1.output, shiftWire n s1 c2.output].count v ≤
            (if v = c1.output then 1 else 0) + (if v = shiftWire n s1 c2.output then 1 else 0) := by
          simp only [List.count_cons, List.count_nil]
          by_cases h1 : c1.output = v <;> by_cases h2 : shiftWire n s1 c2.output = v <;> simp_all
        by_cases hvs1 : v < n + s1
        · have hc20 := hc2_lt v hv hvs1
          have hne_r : v ≠ shiftWire n s1 c2.output := by
            unfold shiftWire; split_ifs <;> omega
          rw [hc20, add_zero]
          by_cases hvc1 : v = c1.output
          · subst hvc1
            have hs1_ne : s1 ≠ 0 := by intro h0; have := h0_1 h0; omega
            have hc1_out_eq := hne1 hs1_ne
            have hc10 := hc1_zero c1.output (by omega)
            rw [hc10, zero_add]
            simp only [if_pos rfl, if_neg hne_r, add_zero] at hroot_cnt
            exact hroot_cnt
          · have hr0 : [c1.output, shiftWire n s1 c2.output].count v = 0 := by
              simp [List.count_cons, Ne.symm hvc1, Ne.symm hne_r]
            rw [hr0, add_zero]
            exact hfan1 v hv
        · have hc10 := hc1_zero v (by omega)
          have hne_l : v ≠ c1.output := by omega
          rw [hc10, zero_add, hc2_ge v (by omega)]
          by_cases hvc2 : v = shiftWire n s1 c2.output
          · have hs2_ne : s2 ≠ 0 := by
              intro h0; have := h0_2 h0; unfold shiftWire at hvc2; split_ifs at hvc2 <;> omega
            have hc2_out_eq := hne2 hs2_ne
            have hc2_out_ge : n ≤ c2.output := by omega
            have hsh_eq : shiftWire n s1 c2.output = c2.output + s1 := by
              unfold shiftWire; rw [if_neg (by omega)]
            have hv_sub : v - s1 = c2.output := by omega
            have hc20 : (c2.gates.map (fun g => g.inputs.count (v - s1))).sum = 0 := by
              rw [List.sum_eq_zero_iff]
              intro x hx
              rcases List.mem_map.mp hx with ⟨g, hg, rfl⟩
              rcases List.mem_iff_get.mp hg with ⟨j, rfl⟩
              rw [List.count_eq_zero]
              intro hmem
              have := hacyc2 j (v - s1) hmem
              omega
            rw [hc20, zero_add]
            simp only [if_neg hne_l, if_pos hvc2, zero_add] at hroot_cnt
            exact hroot_cnt
          · have hr0 : [c1.output, shiftWire n s1 c2.output].count v = 0 := by
              simp [List.count_cons, Ne.symm hne_l, Ne.symm hvc2]
            rw [hr0, add_zero]
            exact hfan2 (v - s1) (by omega)
      refine ⟨hM, h2_all, hacyc_all, hfan_all, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; simp [ftreeToCircuit] at h
      · intro _; simp [ftreeToCircuit, s1, s2]; omega
      · simp only [ftreeToCircuit, FTree.numLeaves, List.length_append, List.length_map,
          List.length_singleton]
        change s1 + s2 + 1 + 1 = l.numLeaves + r.numLeaves
        omega
      · -- depth
        simp only [Circuit.depth, Circuit.depths, ftreeToCircuit, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        set d1 := c1.gates.foldl
          (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1])
          (List.replicate n 0)
        set d2 := (c2.gates.map (shiftGate n s1)).foldl
          (fun d g => d ++ [(g.inputs.map fun i => d.getD i 0).foldr max 0 + 1]) d1
        have hd1_len : d1.length = n + s1 := by
          rw [depths_len_foldl, List.length_replicate]
        have hd2_len : d2.length = n + s1 + s2 := by
          rw [depths_len_foldl, hd1_len, List.length_map]
        have hd2_c1 : d2.getD c1.output 0 = c1.depth n := by
          exact depths_getD_lt_foldl _ d1 c1.output (by omega)
        have hd2_c2 : d2.getD (shiftWire n s1 c2.output) 0 = c2.depth n := by
          have hsh := shiftGate_foldl_depths n s1 c2.gates hacyc2 d1 (List.replicate n 0)
            (List.length_replicate) hd1_len
            (fun i hi => depths_getD_lt_foldl c1.gates (List.replicate n 0) i (by simp [hi]))
          exact hsh c2.output hc2_out_lt
        have hout : n + s1 + s2 = d2.length := hd2_len.symm
        change (d2 ++ [([c1.output, shiftWire n s1 c2.output].map fun i => d2.getD i 0).foldr max 0 + 1]).getD
          (n + s1 + s2) 0 = max l.depth r.depth + 1
        rw [hout]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some, List.map_cons, List.map_nil,
          List.foldr_cons, List.foldr_nil, Nat.max_zero]
        rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, hd2_c1, hd2_c2, hdep1, hdep2]
      · -- eval
        intro x
        simp only [Circuit.eval, Circuit.wires, ftreeToCircuit, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
        set w1 := c1.gates.foldl
          (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
          (List.ofFn x)
        set w2 := (c2.gates.map (shiftGate n s1)).foldl
          (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w1
        have hw1_len : w1.length = n + s1 := by
          rw [wires_len_foldl, List.length_ofFn]
        have hw2_len : w2.length = n + s1 + s2 := by
          rw [wires_len_foldl, hw1_len, List.length_map]
        have hw2_c1 : w2.getD c1.output false = c1.eval (List.ofFn x) := by
          exact wires_getD_lt_foldl _ w1 c1.output (by omega)
        have hw2_c2 : w2.getD (shiftWire n s1 c2.output) false = c2.eval (List.ofFn x) := by
          have hsh := shiftGate_foldl_wires n s1 c2.gates hacyc2 w1 (List.ofFn x)
            (List.length_ofFn) hw1_len
            (fun i hi => wires_getD_lt_foldl c1.gates (List.ofFn x) i (by simp [hi]))
          exact hsh c2.output hc2_out_lt
        have hout : n + s1 + s2 = w2.length := hw2_len.symm
        change (w2 ++ [(if isAnd then GateOp.and else GateOp.or).eval
          ([c1.output, shiftWire n s1 c2.output].map fun i => w2.getD i false)]).getD
          (n + s1 + s2) false = (FTree.node isAnd l r).eval x
        rw [hout]
        have hlast : (w2 ++ [(if isAnd then GateOp.and else GateOp.or).eval
            ([c1.output, shiftWire n s1 c2.output].map fun i => w2.getD i false)]).getD
            w2.length false =
            (if isAnd then GateOp.and else GateOp.or).eval
            ([c1.output, shiftWire n s1 c2.output].map fun i => w2.getD i false) := by
          simp [List.getD_eq_getElem?_getD]
        rw [hlast]
        simp only [List.map_cons, List.map_nil, hw2_c1, hw2_c2, hev1 x, hev2 x]
        cases isAnd <;> simp [GateOp.eval, FTree.eval]

end PEqualNP.Outside.L_clb_777

theorem PEqualNP.Outside.L_clb_777 :
(∀ (n : ℕ) (ψ : PEqualNP.CircuitLowerBounds.Circuit) (A B : Finset (Fin n → Bool)),
  PEqualNP.MetaComplexity.Monotone2 ψ →
  (∀ g ∈ ψ.gates, g.inputs.length = 2) →
  (∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < n + (j : ℕ)) →
  (∀ v : ℕ, n ≤ v → (ψ.gates.map (fun g => g.inputs.count v)).sum ≤ 1) →
  (ψ.gates.length = 0 → ψ.output < n) →
  (ψ.gates.length ≠ 0 → ψ.output + 1 = n + ψ.gates.length) →
  (∀ x ∈ A, ψ.eval (List.ofFn x) = true) → (∀ y ∈ B, ψ.eval (List.ofFn y) = false) →
  ∃ (d : ℕ) (τ : (Fin n → Bool) → (Fin n → Bool) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ ψ.depth n ∧
  (∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y' : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
      τ x y t = τ x y' t) ∨
    (∀ x x' y : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
      τ x y t = τ x' y t)) ∧
    (∀ x ∈ A, ∀ y ∈ B, x (o (τ x y)) = true ∧ y (o (τ x y)) = false) ∧
    ((A ×ˢ B).image (fun p => τ p.1 p.2)).card ≤ ψ.gates.length + 1) ∧
(∀ (n : ℕ) (ψ : PEqualNP.CircuitLowerBounds.Circuit) (A B : Finset (Fin n → Bool)),
  PEqualNP.MetaComplexity.Monotone2 ψ →
  (∀ g ∈ ψ.gates, g.inputs.length = 2) →
  (∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < 2 * n + (j : ℕ)) →
  (∀ v : ℕ, 2 * n ≤ v → (ψ.gates.map (fun g => g.inputs.count v)).sum ≤ 1) →
  (ψ.gates.length = 0 → ψ.output < 2 * n) →
  (ψ.gates.length ≠ 0 → ψ.output + 1 = 2 * n + ψ.gates.length) →
  (∀ x ∈ A, ψ.eval (List.ofFn x ++ List.ofFn (fun i : Fin n => !x i)) = true) →
  (∀ y ∈ B, ψ.eval (List.ofFn y ++ List.ofFn (fun i : Fin n => !y i)) = false) →
  ∃ (d : ℕ) (τ : (Fin n → Bool) → (Fin n → Bool) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
    d ≤ ψ.depth (2 * n) ∧
  (∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y' : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
      τ x y t = τ x y' t) ∨
    (∀ x x' y : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
      τ x y t = τ x' y t)) ∧
    (∀ x ∈ A, ∀ y ∈ B, x (o (τ x y)) ≠ y (o (τ x y))) ∧
    ((A ×ˢ B).image (fun p => τ p.1 p.2)).card ≤ ψ.gates.length + 1) ∧
(∀ (n d : ℕ) (τ : (Fin n → Bool) → (Fin n → Bool) → Fin d → Bool) (o : (Fin d → Bool) → Fin n)
    (A B : Finset (Fin n → Bool)),
  A.Nonempty → B.Nonempty →
  (∀ t : Fin d, ∀ w : Fin d → Bool,
    (∀ x y y' : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
      τ x y t = τ x y' t) ∨
    (∀ x x' y : Fin n → Bool, (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
      τ x y t = τ x' y t)) →
  (∀ x ∈ A, ∀ y ∈ B, x (o (τ x y)) = true ∧ y (o (τ x y)) = false) →
  ∃ ψ : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 ψ ∧
    (∀ g ∈ ψ.gates, g.inputs.length = 2) ∧
    (∀ j : Fin ψ.gates.length, ∀ a ∈ (ψ.gates.get j).inputs, a < n + (j : ℕ)) ∧
    (∀ v : ℕ, n ≤ v → (ψ.gates.map (fun g => g.inputs.count v)).sum ≤ 1) ∧
    (ψ.gates.length = 0 → ψ.output < n) ∧
    (ψ.gates.length ≠ 0 → ψ.output + 1 = n + ψ.gates.length) ∧
    ψ.gates.length + 1 ≤ ((A ×ˢ B).image (fun p => τ p.1 p.2)).card ∧
    ψ.depth n ≤ d ∧
    (∀ x ∈ A, ψ.eval (List.ofFn x) = true) ∧ (∀ y ∈ B, ψ.eval (List.ofFn y) = false)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1
    intro n ψ A B hM h2 hacyc hfan h0 hne hA hB
    have hout_lt : ψ.output < n + ψ.gates.length := by
      by_cases h : ψ.gates.length = 0
      · have := h0 h; omega
      · have := hne h; omega
    let t := PEqualNP.Outside.L_clb_777.wireTree n ψ h2 hacyc ψ.output hout_lt
    have ht_dep : t.depth = ψ.depth n :=
      PEqualNP.Outside.L_clb_777.wireTree_depth n ψ h2 hacyc ψ.output hout_lt
    have ht_lv : t.numLeaves ≤ ψ.gates.length + 1 := by
      rw [PEqualNP.Outside.L_clb_777.wireTree_leaves_eq n ψ h2 hacyc hfan ψ.output hout_lt]
      have hle : (PEqualNP.Outside.L_clb_777.wireUsed n ψ h2 hacyc ψ.output hout_lt).card ≤
          ψ.gates.length := by
        simpa using Finset.card_le_univ (PEqualNP.Outside.L_clb_777.wireUsed n ψ h2 hacyc ψ.output hout_lt)
      omega
    have ht_ev : ∀ x : Fin n → Bool, t.eval x = ψ.eval (List.ofFn x) := fun x =>
      PEqualNP.Outside.L_clb_777.wireTree_eval n ψ hM h2 hacyc x ψ.output hout_lt
    rcases PEqualNP.Outside.L_clb_777.ftree_to_protocol t with ⟨d, τ, o, hd, hprot, hcorr, hcard⟩
    refine ⟨d, τ, o, by omega, hprot, ?_, ?_⟩
    · intro x hx y hy
      exact hcorr x y (by rw [ht_ev]; exact hA x hx) (by rw [ht_ev]; exact hB y hy)
    · exact (hcard A B (fun x hx => by rw [ht_ev]; exact hA x hx)
        (fun y hy => by rw [ht_ev]; exact hB y hy)).trans ht_lv
  · -- Part 2
    intro n ψ A B hM h2 hacyc hfan h0 hne hA hB
    have hout_lt : ψ.output < 2 * n + ψ.gates.length := by
      by_cases h : ψ.gates.length = 0
      · have := h0 h; omega
      · have := hne h; omega
    let t := PEqualNP.Outside.L_clb_777.wireTree (2 * n) ψ h2 hacyc ψ.output hout_lt
    have ht_dep : t.depth = ψ.depth (2 * n) :=
      PEqualNP.Outside.L_clb_777.wireTree_depth (2 * n) ψ h2 hacyc ψ.output hout_lt
    have ht_lv : t.numLeaves ≤ ψ.gates.length + 1 := by
      rw [PEqualNP.Outside.L_clb_777.wireTree_leaves_eq (2 * n) ψ h2 hacyc hfan ψ.output hout_lt]
      have hle : (PEqualNP.Outside.L_clb_777.wireUsed (2 * n) ψ h2 hacyc ψ.output hout_lt).card ≤
          ψ.gates.length := by
        simpa using Finset.card_le_univ (PEqualNP.Outside.L_clb_777.wireUsed (2 * n) ψ h2 hacyc ψ.output hout_lt)
      omega
    have ht_ev : ∀ z : Fin (2 * n) → Bool, t.eval z = ψ.eval (List.ofFn z) := fun z =>
      PEqualNP.Outside.L_clb_777.wireTree_eval (2 * n) ψ hM h2 hacyc z ψ.output hout_lt
    rcases PEqualNP.Outside.L_clb_777.ftree_to_protocol t with ⟨d, τ2, o2, hd, hprot2, hcorr2, hcard2⟩
    let dbl : (Fin n → Bool) → (Fin (2 * n) → Bool) := fun x i =>
      if h : (i : ℕ) < n then x ⟨(i : ℕ), h⟩ else !x ⟨(i : ℕ) - n, by omega⟩
    have hdbl_list : ∀ x : Fin n → Bool,
        List.ofFn (dbl x) = List.ofFn x ++ List.ofFn (fun i : Fin n => !x i) := by
      intro x
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, dbl]
        by_cases h : i < n
        · rw [dif_pos h, List.getElem_append_left (by simp [h]), List.getElem_ofFn]
        · rw [dif_neg h, List.getElem_append_right (by simp; omega), List.getElem_ofFn]
          simp [List.length_ofFn]
    let τ : (Fin n → Bool) → (Fin n → Bool) → Fin d → Bool := fun x y => τ2 (dbl x) (dbl y)
    let o : (Fin d → Bool) → Fin n := fun s =>
      let j := o2 s
      if h : (j : ℕ) < n then ⟨(j : ℕ), h⟩ else ⟨(j : ℕ) - n, by omega⟩
    refine ⟨d, τ, o, by omega, ?_, ?_, ?_⟩
    · intro t0 w
      rcases hprot2 t0 w with hPA | hPB
      · left; intro x y y' h1 h2; exact hPA (dbl x) (dbl y) (dbl y') h1 h2
      · right; intro x x' y h1 h2; exact hPB (dbl x) (dbl x') (dbl y) h1 h2
    · intro x hx y hy
      have h1 := hcorr2 (dbl x) (dbl y)
        (by rw [ht_ev, hdbl_list]; exact hA x hx)
        (by rw [ht_ev, hdbl_list]; exact hB y hy)
      rcases h1 with ⟨hx1, hy1⟩
      simp only [o, τ]
      set j := o2 (τ2 (dbl x) (dbl y))
      change x (if h : (j : ℕ) < n then ⟨(j : ℕ), h⟩ else ⟨(j : ℕ) - n, by omega⟩) ≠
        y (if h : (j : ℕ) < n then ⟨(j : ℕ), h⟩ else ⟨(j : ℕ) - n, by omega⟩)
      by_cases hjn : (j : ℕ) < n
      · rw [dif_pos hjn]
        simp only [dbl, dif_pos hjn] at hx1 hy1
        rw [hx1, hy1]; exact Bool.noConfusion
      · rw [dif_neg hjn]
        simp only [dbl, dif_neg hjn] at hx1 hy1
        have hx' : x ⟨(j : ℕ) - n, by omega⟩ = false := by
          cases h : x ⟨(j : ℕ) - n, by omega⟩ <;> simp_all
        have hy' : y ⟨(j : ℕ) - n, by omega⟩ = true := by
          cases h : y ⟨(j : ℕ) - n, by omega⟩ <;> simp_all
        rw [hx', hy']; exact Bool.noConfusion
    · classical
      let A' := A.image dbl
      let B' := B.image dbl
      have hsub : (A ×ˢ B).image (fun p => τ p.1 p.2) ⊆
          (A' ×ˢ B').image (fun p => τ2 p.1 p.2) := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨⟨x, y⟩, hxy, rfl⟩
        rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
        exact Finset.mem_image.mpr ⟨(dbl x, dbl y),
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem dbl hx, Finset.mem_image_of_mem dbl hy⟩, rfl⟩
      have hA' : ∀ z ∈ A', t.eval z = true := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        rw [ht_ev, hdbl_list]; exact hA x hx
      have hB' : ∀ z ∈ B', t.eval z = false := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        rw [ht_ev, hdbl_list]; exact hB y hy
      exact ((Finset.card_le_card hsub).trans (hcard2 A' B' hA' hB')).trans ht_lv
  · -- Part 3
    intro n d τ o A B hA hB hprot hcorr
    rcases PEqualNP.Outside.L_clb_777.protocol_to_ftree d τ o A B hA hB hprot hcorr with
      ⟨t, htl, htd, htA, htB⟩
    rcases PEqualNP.Outside.L_clb_777.ftreeToCircuit_props t with
      ⟨hM, h2, hacyc, hfan, h0, hne, hlen, hdep, hev⟩
    refine ⟨PEqualNP.Outside.L_clb_777.ftreeToCircuit t, hM, h2, hacyc, hfan, h0, hne,
      by omega, by omega, fun x hx => by rw [hev]; exact htA x hx,
      fun y hy => by rw [hev]; exact htB y hy⟩
