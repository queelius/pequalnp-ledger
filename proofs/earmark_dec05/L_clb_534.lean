import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_534_aux

open PEqualNP.CircuitLowerBounds

private def edgeAt {m : ℕ} (x : Fin (m * m) → Bool) (u v : Fin m) : Bool :=
  (List.ofFn x).getD ((u : ℕ) * m + (v : ℕ)) false

private lemma edgeAt_eq {m : ℕ} (x : Fin (m * m) → Bool) (u v : Fin m) :
    edgeAt x u v = x ⟨(u : ℕ) * m + (v : ℕ), by
      have hu := u.isLt; have hv := v.isLt
      calc (u : ℕ) * m + (v : ℕ) < (u : ℕ) * m + m := Nat.add_lt_add_left hv _
        _ = ((u : ℕ) + 1) * m := by ring
        _ ≤ m * m := Nat.mul_le_mul_right m hu⟩ := by
  simp only [edgeAt]
  have hlt : (u : ℕ) * m + (v : ℕ) < m * m := by
    have hu := u.isLt; have hv := v.isLt
    calc (u : ℕ) * m + (v : ℕ) < (u : ℕ) * m + m := Nat.add_lt_add_left hv _
      _ = ((u : ℕ) + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m hu
  simp [List.getD_eq_getElem?_getD, hlt]

private lemma card_edges_eq_sum_deg {m : ℕ} (x : Fin (m * m) → Bool) :
    (Finset.univ.filter (fun p : Fin (m * m) => x p = true)).card =
      ∑ u : Fin m, (Finset.univ.filter (fun v : Fin m => edgeAt x u v = true)).card := by
  classical
  by_cases hm : m = 0
  · subst hm; simp
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  let e : Fin m × Fin m ≃ Fin (m * m) :=
    { toFun := fun p => ⟨(p.1 : ℕ) * m + (p.2 : ℕ), by
        have hu := p.1.isLt; have hv := p.2.isLt
        calc (p.1 : ℕ) * m + (p.2 : ℕ) < (p.1 : ℕ) * m + m := Nat.add_lt_add_left hv _
          _ = ((p.1 : ℕ) + 1) * m := by ring
          _ ≤ m * m := Nat.mul_le_mul_right m hu⟩
      invFun := fun k => (⟨k.val / m, Nat.div_lt_of_lt_mul k.isLt⟩, ⟨k.val % m, Nat.mod_lt _ hmpos⟩)
      left_inv := fun ⟨u, v⟩ => by
        ext
        · dsimp only
          rw [mul_comm (u : ℕ) m, Nat.mul_add_div hmpos, Nat.div_eq_of_lt v.isLt, add_zero]
        · dsimp only
          rw [mul_comm (u : ℕ) m, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
      right_inv := fun k => by
        apply Fin.ext
        dsimp only
        rw [mul_comm, Nat.div_add_mod] }
  have h1 : (Finset.univ.filter (fun p : Fin (m * m) => x p = true)).card =
      (Finset.univ.filter (fun p : Fin m × Fin m => edgeAt x p.1 p.2 = true)).card := by
    refine Finset.card_bij (fun p _ => e.symm p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [edgeAt_eq]
      have heq : (⟨((e.symm p).1 : ℕ) * m + ((e.symm p).2 : ℕ), _⟩ : Fin (m * m)) = e (e.symm p) := rfl
      rw [heq, Equiv.apply_symm_apply]
      exact hp
    · intro p1 _ p2 _ h
      exact e.symm.injective h
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨e q, ?_, e.symm_apply_apply q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [edgeAt_eq] at hq
      exact hq
  rw [h1]
  have h2 : (Finset.univ.filter (fun p : Fin m × Fin m => edgeAt x p.1 p.2 = true)).card =
      ∑ u : Fin m, ((Finset.univ.filter (fun p : Fin m × Fin m => edgeAt x p.1 p.2 = true)).filter (fun p => p.1 = u)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro _ _; exact Finset.mem_univ _
  rw [h2]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [← hp.2]
    exact hp.1
  · intro p1 hp1 p2 hp2 h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact Prod.ext (hp1.2.trans hp2.2.symm) h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact ⟨(u, v), by simp [hv], rfl⟩

private lemma minimal_hall_part (m r' : ℕ) (x : Fin (m * m) → Bool) (S : Finset (Fin m))
    (hedge : (Finset.univ.filter (fun p : Fin (m * m) => x p = true)).card = m + r')
    (hdeg1 : ∀ u : Fin m, ∃ v : Fin m, edgeAt x u v = true)
    (hviol : (Finset.univ.filter (fun v : Fin m => ∃ u ∈ S, edgeAt x u v = true)).card < S.card)
    (hmin : ∀ S' : Finset (Fin m), S' ⊂ S →
      S'.card ≤ (Finset.univ.filter (fun v : Fin m => ∃ u ∈ S', edgeAt x u v = true)).card) :
    S.card + (Finset.univ.filter (fun u : Fin m => u ∉ S ∧
        2 ≤ (Finset.univ.filter (fun v : Fin m => edgeAt x u v = true)).card)).card ≤ r' + 2 ∧
    ∀ B : Finset (Fin m), S ⊆ B →
      (∀ u ∈ B, u ∉ S → (Finset.univ.filter (fun v : Fin m => edgeAt x u v = true)).card < 2) →
      (Finset.univ.filter (fun v : Fin m => ∃ u ∈ B, edgeAt x u v = true)).card < B.card := by
  classical
  let N : Finset (Fin m) → Finset (Fin m) :=
    fun A => Finset.univ.filter (fun v : Fin m => ∃ u ∈ A, edgeAt x u v = true)
  let deg : Fin m → ℕ := fun u => (Finset.univ.filter (fun v : Fin m => edgeAt x u v = true)).card
  have hdeg_pos : ∀ u : Fin m, 1 ≤ deg u := by
    intro u
    obtain ⟨v, hv⟩ := hdeg1 u
    exact Finset.card_pos.mpr ⟨v, by simp [hv]⟩
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.card_empty] at hviol
    omega
  have hNS_eq : (N S).card + 1 = S.card := by
    obtain ⟨u0, hu0⟩ := hS_ne
    have hss : S.erase u0 ⊂ S := Finset.erase_ssubset hu0
    have h1 : (S.erase u0).card ≤ (N (S.erase u0)).card := hmin (S.erase u0) hss
    have h2 : (N (S.erase u0)).card ≤ (N S).card := by
      apply Finset.card_le_card
      intro v hv
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rcases hv with ⟨u, hu, huv⟩
      exact ⟨u, Finset.mem_of_mem_erase hu, huv⟩
    have h3 : (S.erase u0).card + 1 = S.card := Finset.card_erase_add_one hu0
    have hviolN : (N S).card < S.card := hviol
    omega
  have hdegS_ge2 : ∀ v ∈ N S, 2 ≤ (S.filter (fun u => edgeAt x u v = true)).card := by
    intro v hv
    by_contra hlt
    have hv' := hv
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hv'
    rcases hv' with ⟨u0, hu0, huv0⟩
    have honly : ∀ u ∈ S, edgeAt x u v = true → u = u0 := by
      intro u hu huv
      by_contra hne
      have hpair : ({u0, u} : Finset (Fin m)) ⊆ S.filter (fun w => edgeAt x w v = true) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · simp [hu0, huv0]
        · simp [hu, huv]
      have hge2 : 2 ≤ (S.filter (fun w => edgeAt x w v = true)).card := by
        calc 2 = ({u0, u} : Finset (Fin m)).card := (Finset.card_pair (Ne.symm hne)).symm
          _ ≤ (S.filter (fun w => edgeAt x w v = true)).card := Finset.card_le_card hpair
      omega
    have hsub : N (S.erase u0) ⊆ (N S).erase v := by
      intro w hw
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨u, hu, huw⟩
      have huS : u ∈ S := Finset.mem_of_mem_erase hu
      have hune : u ≠ u0 := Finset.ne_of_mem_erase hu
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · rintro rfl
        exact hune (honly u huS huw)
      · simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨u, huS, huw⟩
    have hmin0 : (S.erase u0).card ≤ (N (S.erase u0)).card := hmin (S.erase u0) (Finset.erase_ssubset hu0)
    have hcard_le : (N (S.erase u0)).card ≤ ((N S).erase v).card := Finset.card_le_card hsub
    have her1 : ((N S).erase v).card + 1 = (N S).card := Finset.card_erase_add_one hv
    have her2 : (S.erase u0).card + 1 = S.card := Finset.card_erase_add_one hu0
    omega
  have hsumS : 2 * (N S).card ≤ ∑ u ∈ S, deg u := by
    have hdbl : ∑ u ∈ S, deg u = ∑ v ∈ N S, (S.filter (fun u => edgeAt x u v = true)).card := by
      set Eset : Finset (Fin m × Fin m) :=
        (S ×ˢ (Finset.univ : Finset (Fin m))).filter (fun p : Fin m × Fin m => edgeAt x p.1 p.2 = true)
      have hL : ∑ u ∈ S, deg u = Eset.card := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (f := Prod.fst) (s := Eset) (t := S)
          (fun p hp => by
            simp only [Eset, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
            exact hp.1.1)
        rw [hfib]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        refine Finset.card_bij (fun v _ => (u, v)) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          simp [Eset, hu, hv]
        · intro v1 _ v2 _ h; exact (Prod.mk.inj h).2
        · intro p hp
          simp only [Eset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
          refine ⟨p.2, ?_, Prod.ext hp.2.symm rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hp.2]; exact hp.1.2
      have hR : ∑ v ∈ N S, (S.filter (fun u => edgeAt x u v = true)).card = Eset.card := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (f := Prod.snd) (s := Eset) (t := N S)
          (fun p hp => by
            simp only [Eset, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, N, Finset.mem_univ, true_and] at hp ⊢
            exact ⟨p.1, hp.1.1, hp.2⟩)
        rw [hfib]
        refine Finset.sum_congr rfl (fun v hv => ?_)
        refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter] at hu
          simp [Eset, hu.1, hu.2]
        · intro u1 _ u2 _ h; exact (Prod.mk.inj h).1
        · intro p hp
          simp only [Eset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
          refine ⟨p.1, ?_, Prod.ext rfl hp.2.symm⟩
          simp only [Finset.mem_filter]
          exact ⟨hp.1.1, by rw [← hp.2]; exact hp.1.2⟩
      rw [hL, ← hR]
    rw [hdbl]
    calc 2 * (N S).card = ∑ _v ∈ N S, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ N S, (S.filter (fun u => edgeAt x u v = true)).card := Finset.sum_le_sum hdegS_ge2
  constructor
  · set D2 : Finset (Fin m) := Finset.univ.filter (fun u : Fin m => u ∉ S ∧ 2 ≤ deg u)
    set D1 : Finset (Fin m) := Finset.univ.filter (fun u : Fin m => u ∉ S ∧ deg u < 2)
    have hdisj1 : Disjoint S D2 := by
      rw [Finset.disjoint_left]; intro u hu h2; simp only [D2, Finset.mem_filter] at h2; exact h2.2.1 hu
    have hdisj2 : Disjoint (S ∪ D2) D1 := by
      rw [Finset.disjoint_left]; intro u hu h1
      simp only [Finset.mem_union, D2, D1, Finset.mem_filter, Finset.mem_univ, true_and] at hu h1
      rcases hu with hS | ⟨_, hge⟩
      · exact h1.1 hS
      · omega
    have hunion : S ∪ D2 ∪ D1 = Finset.univ := by
      ext u
      simp only [Finset.mem_union, D2, D1, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases hS : u ∈ S
      · left; left; exact hS
      · by_cases h2 : 2 ≤ deg u
        · left; right; exact ⟨hS, h2⟩
        · right; exact ⟨hS, by omega⟩
    have hcards : S.card + D2.card + D1.card = m := by
      have h1 : (S ∪ D2 ∪ D1).card = S.card + D2.card + D1.card := by
        rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
      rw [hunion, Finset.card_univ, Fintype.card_fin] at h1
      exact h1.symm
    have hsum_all : ∑ u : Fin m, deg u = (∑ u ∈ S, deg u) + (∑ u ∈ D2, deg u) + (∑ u ∈ D1, deg u) := by
      rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hsumD2 : 2 * D2.card ≤ ∑ u ∈ D2, deg u := by
      calc 2 * D2.card = ∑ _u ∈ D2, 2 := by simp [mul_comm]
        _ ≤ ∑ u ∈ D2, deg u := Finset.sum_le_sum (fun u hu => by simp only [D2, Finset.mem_filter] at hu; exact hu.2.2)
    have hsumD1 : D1.card ≤ ∑ u ∈ D1, deg u := by
      calc D1.card = ∑ _u ∈ D1, 1 := by simp
        _ ≤ ∑ u ∈ D1, deg u := Finset.sum_le_sum (fun u _ => hdeg_pos u)
    have htotal : ∑ u : Fin m, deg u = m + r' := by
      rw [← card_edges_eq_sum_deg x]; exact hedge
    omega
  · intro B hSB hBdeg
    have hsub : N B ⊆ N S ∪ (B \ S).biUnion (fun u => Finset.univ.filter (fun v : Fin m => edgeAt x u v = true)) := by
      intro v hv
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨u, huB, huv⟩
      rw [Finset.mem_union]
      by_cases huS : u ∈ S
      · left; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨u, huS, huv⟩
      · right; rw [Finset.mem_biUnion]; exact ⟨u, Finset.mem_sdiff.mpr ⟨huB, huS⟩, by simp [huv]⟩
    have hle : (N B).card ≤ (N S).card + ∑ u ∈ B \ S, deg u := by
      calc (N B).card ≤ (N S ∪ (B \ S).biUnion (fun u => Finset.univ.filter (fun v => edgeAt x u v = true))).card :=
            Finset.card_le_card hsub
        _ ≤ (N S).card + ((B \ S).biUnion (fun u => Finset.univ.filter (fun v => edgeAt x u v = true))).card :=
            Finset.card_union_le _ _
        _ ≤ (N S).card + ∑ u ∈ B \ S, deg u := Nat.add_le_add_left Finset.card_biUnion_le _
    have hsum_diff : ∑ u ∈ B \ S, deg u ≤ (B \ S).card := by
      calc ∑ u ∈ B \ S, deg u ≤ ∑ _u ∈ B \ S, 1 := by
            refine Finset.sum_le_sum (fun u hu => ?_)
            rw [Finset.mem_sdiff] at hu
            have hlt : deg u < 2 := hBdeg u hu.1 hu.2
            omega
        _ = (B \ S).card := by simp
    have hBcard : (B \ S).card + S.card = B.card := Finset.card_sdiff_add_card_eq_card hSB
    change (N B).card < B.card
    omega

-- Monotone circuit builder (reused from verified L_clb_508)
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

private structure MonoBuild (n : ℕ) where
  gates : List Gate
  hmono : ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

private def wval {n : ℕ} (b : MonoBuild n) (x : Fin n → Bool) (w : ℕ) : Bool :=
  (evalGates b.gates (List.ofFn x)).getD w false

private def bExtends {n : ℕ} (b1 b2 : MonoBuild n) : Prop :=
  ∃ suf : List Gate, b2.gates = b1.gates ++ suf

private lemma bExtends_refl {n : ℕ} (b : MonoBuild n) : bExtends b b :=
  ⟨[], (List.append_nil _).symm⟩

private lemma bExtends_trans {n : ℕ} {b1 b2 b3 : MonoBuild n}
    (h12 : bExtends b1 b2) (h23 : bExtends b2 b3) : bExtends b1 b3 := by
  rcases h12 with ⟨s1, h1⟩; rcases h23 with ⟨s2, h2⟩
  exact ⟨s1 ++ s2, by rw [h2, h1, List.append_assoc]⟩

private lemma wval_of_extends {n : ℕ} {b1 b2 : MonoBuild n} (hext : bExtends b1 b2)
    (x : Fin n → Bool) (w : ℕ) (hw : w < n + b1.gates.length) :
    wval b2 x w = wval b1 x w := by
  rcases hext with ⟨suf, hsuf⟩
  simp only [wval, hsuf, evalGates_append]
  have hlen : (evalGates b1.gates (List.ofFn x)).length = n + b1.gates.length := by
    rw [evalGates_length, List.length_ofFn]
  exact evalGates_getD_of_lt suf _ w (by omega)

private lemma wval_input {n : ℕ} (b : MonoBuild n) (x : Fin n → Bool) (j : Fin n) :
    wval b x j.val = x j := by
  simp only [wval]
  rw [evalGates_getD_of_lt b.gates (List.ofFn x) j.val (by rw [List.length_ofFn]; exact j.isLt)]
  simp [List.getD_eq_getElem?_getD, j.isLt]

private def addGate {n : ℕ} (b : MonoBuild n) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    MonoBuild n × ℕ :=
  (⟨b.gates ++ [g], by
    intro g' hg'
    rw [List.mem_append, List.mem_singleton] at hg'
    rcases hg' with h | rfl
    · exact b.hmono g' h
    · exact hg⟩, n + b.gates.length)

private lemma addGate_extends {n : ℕ} (b : MonoBuild n) (g : Gate) (hg) :
    bExtends b (addGate b g hg).1 := ⟨[g], rfl⟩

private lemma addGate_len {n : ℕ} (b : MonoBuild n) (g : Gate) (hg) :
    (addGate b g hg).1.gates.length = b.gates.length + 1 := by simp [addGate]

private lemma addGate_wire_lt {n : ℕ} (b : MonoBuild n) (g : Gate) (hg) :
    (addGate b g hg).2 < n + (addGate b g hg).1.gates.length := by simp [addGate]

private lemma addGate_wval {n : ℕ} (b : MonoBuild n) (g : Gate) (hg) (x : Fin n → Bool) :
    wval (addGate b g hg).1 x (addGate b g hg).2 =
      g.op.eval (g.inputs.map fun k => wval b x k) := by
  simp only [wval, addGate]
  have h := evalGates_snoc_eq b.gates g (List.ofFn x)
  rwa [List.length_ofFn] at h

private def addOr {n : ℕ} (b : MonoBuild n) (w1 w2 : ℕ) : MonoBuild n × ℕ :=
  addGate b ⟨GateOp.or, [w1, w2]⟩ ⟨Or.inr rfl, by simp⟩

private def addAnd {n : ℕ} (b : MonoBuild n) (w1 w2 : ℕ) : MonoBuild n × ℕ :=
  addGate b ⟨GateOp.and, [w1, w2]⟩ ⟨Or.inl rfl, by simp⟩

private lemma addOr_extends {n : ℕ} (b : MonoBuild n) (w1 w2 : ℕ) : bExtends b (addOr b w1 w2).1 :=
  addGate_extends _ _ _
private lemma addAnd_extends {n : ℕ} (b : MonoBuild n) (w1 w2 : ℕ) : bExtends b (addAnd b w1 w2).1 :=
  addGate_extends _ _ _
private lemma addOr_len {n : ℕ} (b : MonoBuild n) (w1 w2 : ℕ) : (addOr b w1 w2).1.gates.length = b.gates.length + 1 :=
  addGate_len _ _ _
private lemma addAnd_len {n : ℕ} (b : MonoBuild n) (w1 w2 : ℕ) : (addAnd b w1 w2).1.gates.length = b.gates.length + 1 :=
  addGate_len _ _ _
private lemma addOr_wire_lt {n : ℕ} (b : MonoBuild n) (w1 w2 : ℕ) : (addOr b w1 w2).2 < n + (addOr b w1 w2).1.gates.length :=
  addGate_wire_lt _ _ _
private lemma addAnd_wire_lt {n : ℕ} (b : MonoBuild n) (w1 w2 : ℕ) : (addAnd b w1 w2).2 < n + (addAnd b w1 w2).1.gates.length :=
  addGate_wire_lt _ _ _
private lemma addOr_wval {n : ℕ} (b : MonoBuild n) (w1 w2 : ℕ) (x : Fin n → Bool) :
    wval (addOr b w1 w2).1 x (addOr b w1 w2).2 = (wval b x w1 || wval b x w2) := by
  simp [addOr, addGate_wval, GateOp.eval]
private lemma addAnd_wval {n : ℕ} (b : MonoBuild n) (w1 w2 : ℕ) (x : Fin n → Bool) :
    wval (addAnd b w1 w2).1 x (addAnd b w1 w2).2 = (wval b x w1 && wval b x w2) := by
  simp [addAnd, addGate_wval, GateOp.eval]

private lemma list_any_congr {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

private lemma list_all_congr {α : Type*} (l : List α) {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

private def foldOr {n : ℕ} (b : MonoBuild n) (acc : ℕ) : List ℕ → MonoBuild n × ℕ
  | [] => (b, acc)
  | w :: ws =>
    let p := addOr b acc w
    foldOr p.1 p.2 ws

private lemma foldOr_spec {n : ℕ} (b : MonoBuild n) (acc : ℕ) (ws : List ℕ)
    (hacc : acc < n + b.gates.length) (hws : ∀ w ∈ ws, w < n + b.gates.length) :
    bExtends b (foldOr b acc ws).1 ∧
    (foldOr b acc ws).1.gates.length = b.gates.length + ws.length ∧
    (foldOr b acc ws).2 < n + (foldOr b acc ws).1.gates.length ∧
    ∀ x : Fin n → Bool, wval (foldOr b acc ws).1 x (foldOr b acc ws).2 =
      (wval b x acc || ws.any (fun w => wval b x w)) := by
  induction ws generalizing b acc with
  | nil =>
    refine ⟨bExtends_refl b, by simp [foldOr], hacc, fun x => by simp [foldOr]⟩
  | cons w ws ih =>
    simp only [foldOr]
    set p := addOr b acc w
    have hp_ext : bExtends b p.1 := addOr_extends b acc w
    have hp_len : p.1.gates.length = b.gates.length + 1 := addOr_len b acc w
    have hp_lt : p.2 < n + p.1.gates.length := addOr_wire_lt b acc w
    have hws' : ∀ w' ∈ ws, w' < n + p.1.gates.length := by
      intro w' hw'
      have h1 := hws w' (List.mem_cons_of_mem w hw')
      omega
    obtain ⟨hext, hlen, hlt, hval⟩ := ih p.1 p.2 hp_lt hws'
    refine ⟨bExtends_trans hp_ext hext, by rw [hlen, hp_len, List.length_cons]; omega, hlt, ?_⟩
    intro x
    rw [hval x, addOr_wval]
    have hany : ws.any (fun w' => wval p.1 x w') = ws.any (fun w' => wval b x w') :=
      list_any_congr ws (fun w' hw' => wval_of_extends hp_ext x w' (hws w' (List.mem_cons_of_mem w hw')))
    rw [hany, List.any_cons, Bool.or_assoc]

private def foldAnd {n : ℕ} (b : MonoBuild n) (acc : ℕ) : List ℕ → MonoBuild n × ℕ
  | [] => (b, acc)
  | w :: ws =>
    let p := addAnd b acc w
    foldAnd p.1 p.2 ws

private lemma foldAnd_spec {n : ℕ} (b : MonoBuild n) (acc : ℕ) (ws : List ℕ)
    (hacc : acc < n + b.gates.length) (hws : ∀ w ∈ ws, w < n + b.gates.length) :
    bExtends b (foldAnd b acc ws).1 ∧
    (foldAnd b acc ws).1.gates.length = b.gates.length + ws.length ∧
    (foldAnd b acc ws).2 < n + (foldAnd b acc ws).1.gates.length ∧
    ∀ x : Fin n → Bool, wval (foldAnd b acc ws).1 x (foldAnd b acc ws).2 =
      (wval b x acc && ws.all (fun w => wval b x w)) := by
  induction ws generalizing b acc with
  | nil =>
    refine ⟨bExtends_refl b, by simp [foldAnd], hacc, fun x => by simp [foldAnd]⟩
  | cons w ws ih =>
    simp only [foldAnd]
    set p := addAnd b acc w
    have hp_ext : bExtends b p.1 := addAnd_extends b acc w
    have hp_len : p.1.gates.length = b.gates.length + 1 := addAnd_len b acc w
    have hp_lt : p.2 < n + p.1.gates.length := addAnd_wire_lt b acc w
    have hws' : ∀ w' ∈ ws, w' < n + p.1.gates.length := by
      intro w' hw'
      have h1 := hws w' (List.mem_cons_of_mem w hw')
      omega
    obtain ⟨hext, hlen, hlt, hval⟩ := ih p.1 p.2 hp_lt hws'
    refine ⟨bExtends_trans hp_ext hext, by rw [hlen, hp_len, List.length_cons]; omega, hlt, ?_⟩
    intro x
    rw [hval x, addAnd_wval]
    have hall : ws.all (fun w' => wval p.1 x w') = ws.all (fun w' => wval b x w') :=
      list_all_congr ws (fun w' hw' => wval_of_extends hp_ext x w' (hws w' (List.mem_cons_of_mem w hw')))
    rw [hall, List.all_cons, Bool.and_assoc]

-- Simpler clean DP step via explicit index loop: build new dp[0..L'-1]
private def dpStepLoop {n : ℕ} (b : MonoBuild n) (dp : List ℕ) (y : ℕ) (idx : ℕ) :
    ℕ → MonoBuild n × List ℕ
  | 0 => (b, [])
  | rem + 1 =>
    let stepRes : MonoBuild n × ℕ :=
      if idx = 0 then
        addOr b (dp.getD 0 0) y
      else if idx < dp.length then
        let pa := addAnd b (dp.getD (idx - 1) 0) y
        addOr pa.1 (dp.getD idx 0) pa.2
      else
        addAnd b (dp.getD (idx - 1) 0) y
    let rest := dpStepLoop stepRes.1 dp y (idx + 1) rem
    (rest.1, stepRes.2 :: rest.2)

private lemma dpStepLoop_spec {n : ℕ} (b : MonoBuild n) (dp : List ℕ) (y : ℕ)
    (hy : y < n + b.gates.length) (hdp : ∀ w ∈ dp, w < n + b.gates.length)
    (hdp_pos : 0 < dp.length)
    (cnt : (Fin n → Bool) → ℕ)
    (hinv : ∀ (x : Fin n → Bool) (j : ℕ), j < dp.length →
      wval b x (dp.getD j 0) = decide (j + 1 ≤ cnt x))
    (idx rem : ℕ) (hbound : idx + rem ≤ dp.length + 1)
    (hcnt_le : dp.length < idx + rem → ∀ x : Fin n → Bool, cnt x ≤ dp.length) :
    let res := dpStepLoop b dp y idx rem
    bExtends b res.1 ∧
    res.1.gates.length ≤ b.gates.length + 2 * rem ∧
    res.2.length = rem ∧
    (∀ w ∈ res.2, w < n + res.1.gates.length) ∧
    ∀ (x : Fin n → Bool) (t : ℕ), t < rem →
      wval res.1 x (res.2.getD t 0) =
        decide (idx + t + 1 ≤ cnt x + (if wval b x y then 1 else 0)) := by
  induction rem generalizing b idx with
  | zero =>
    refine ⟨bExtends_refl b, by simp [dpStepLoop], by simp [dpStepLoop], by simp [dpStepLoop], ?_⟩
    intro x t ht; omega
  | succ rem ih =>
    dsimp only [dpStepLoop]
    set stepRes : MonoBuild n × ℕ :=
      if idx = 0 then addOr b (dp.getD 0 0) y
      else if idx < dp.length then
        let pa := addAnd b (dp.getD (idx - 1) 0) y
        addOr pa.1 (dp.getD idx 0) pa.2
      else addAnd b (dp.getD (idx - 1) 0) y
    have hstep_ext : bExtends b stepRes.1 := by
      by_cases h0 : idx = 0
      · simp only [stepRes, if_pos h0]; exact addOr_extends _ _ _
      · by_cases hlt : idx < dp.length
        · simp only [stepRes, if_neg h0, if_pos hlt]
          exact bExtends_trans (addAnd_extends _ _ _) (addOr_extends _ _ _)
        · simp only [stepRes, if_neg h0, if_neg hlt]; exact addAnd_extends _ _ _
    have hstep_len : stepRes.1.gates.length ≤ b.gates.length + 2 := by
      by_cases h0 : idx = 0
      · simp only [stepRes, if_pos h0]; rw [addOr_len]; omega
      · by_cases hlt : idx < dp.length
        · simp only [stepRes, if_neg h0, if_pos hlt]; rw [addOr_len, addAnd_len]
        · simp only [stepRes, if_neg h0, if_neg hlt]; rw [addAnd_len]; omega
    have hstep_lt : stepRes.2 < n + stepRes.1.gates.length := by
      by_cases h0 : idx = 0
      · simp only [stepRes, if_pos h0]; exact addOr_wire_lt _ _ _
      · by_cases hlt : idx < dp.length
        · simp only [stepRes, if_neg h0, if_pos hlt]; exact addOr_wire_lt _ _ _
        · simp only [stepRes, if_neg h0, if_neg hlt]; exact addAnd_wire_lt _ _ _
    have hstep_val : ∀ x : Fin n → Bool,
        wval stepRes.1 x stepRes.2 = decide (idx + 1 ≤ cnt x + (if wval b x y then 1 else 0)) := by
      intro x
      by_cases h0 : idx = 0
      · simp only [stepRes, if_pos h0]
        subst h0
        rw [addOr_wval, hinv x 0 hdp_pos]
        cases hyb : wval b x y <;> simp
      · by_cases hlt : idx < dp.length
        · simp only [stepRes, if_neg h0, if_pos hlt]
          set pa := addAnd b (dp.getD (idx - 1) 0) y
          have hpa_ext : bExtends b pa.1 := addAnd_extends _ _ _
          have hdcur_lt : dp.getD idx 0 < n + b.gates.length := by
            have hmem : dp.getD idx 0 ∈ dp := by
              rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
            exact hdp _ hmem
          rw [addOr_wval, wval_of_extends hpa_ext x _ hdcur_lt, addAnd_wval,
            hinv x idx hlt, hinv x (idx - 1) (by omega)]
          cases hyb : wval b x y
          · simp
          · simp only [Bool.and_true, ↓reduceIte]
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            omega
        · simp only [stepRes, if_neg h0, if_neg hlt]
          have hprev_lt : idx - 1 < dp.length := by omega
          have hcntx : cnt x ≤ dp.length := hcnt_le (by omega) x
          rw [addAnd_wval, hinv x (idx - 1) hprev_lt]
          cases hyb : wval b x y
          · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, add_zero]
            symm; rw [decide_eq_false_iff_not]; omega
          · simp only [Bool.and_true, ↓reduceIte]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq]
            omega
    have hy' : y < n + stepRes.1.gates.length := by
      rcases hstep_ext with ⟨s, hs⟩; rw [hs, List.length_append]; omega
    have hdp' : ∀ w ∈ dp, w < n + stepRes.1.gates.length := by
      intro w hw; rcases hstep_ext with ⟨s, hs⟩; rw [hs, List.length_append]; have := hdp w hw; omega
    have hinv' : ∀ (x : Fin n → Bool) (j : ℕ), j < dp.length →
        wval stepRes.1 x (dp.getD j 0) = decide (j + 1 ≤ cnt x) := by
      intro x j hj
      have hmem : dp.getD j 0 ∈ dp := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      rw [wval_of_extends hstep_ext x _ (hdp _ hmem)]
      exact hinv x j hj
    obtain ⟨hextR, hlenR, hlenL, hwR, hvalR⟩ :=
      ih stepRes.1 hy' hdp' hinv' (idx + 1) (by omega) (fun h => hcnt_le (by omega))
    refine ⟨bExtends_trans hstep_ext hextR, by omega, by simp [hlenL], ?_, ?_⟩
    · intro w hw
      rw [List.mem_cons] at hw
      rcases hw with rfl | hw
      · rcases hextR with ⟨s, hs⟩; rw [hs, List.length_append]; omega
      · exact hwR w hw
    · intro x t ht
      cases t with
      | zero =>
        simp only [List.getD_cons_zero, add_zero]
        rw [wval_of_extends hextR x stepRes.2 hstep_lt, hstep_val x]
      | succ t' =>
        simp only [List.getD_cons_succ]
        rw [hvalR x t' (by omega), wval_of_extends hstep_ext x y hy]
        have : idx + 1 + t' + 1 = idx + (t' + 1) + 1 := by omega
        rw [this]

private def dpBuild {n : ℕ} (b : MonoBuild n) (k : ℕ) (dp : List ℕ) : List ℕ → MonoBuild n × List ℕ
  | [] => (b, dp)
  | y :: ys =>
    let p := dpStepLoop b dp y 0 (min (dp.length + 1) k)
    dpBuild p.1 k p.2 ys

private lemma dpBuild_spec {n : ℕ} (b : MonoBuild n) (k : ℕ) (hk : 1 ≤ k)
    (dp : List ℕ) (ys : List ℕ)
    (hdp_pos : 0 < dp.length) (hdp_le : dp.length ≤ k)
    (hdp : ∀ w ∈ dp, w < n + b.gates.length)
    (hys : ∀ y ∈ ys, y < n + b.gates.length)
    (cnt0 : (Fin n → Bool) → ℕ)
    (hcnt_le : dp.length < k → ∀ x : Fin n → Bool, cnt0 x ≤ dp.length)
    (hinv : ∀ (x : Fin n → Bool) (j : ℕ), j < dp.length →
      wval b x (dp.getD j 0) = decide (j + 1 ≤ cnt0 x)) :
    let res := dpBuild b k dp ys
    bExtends b res.1 ∧
    res.1.gates.length ≤ b.gates.length + 2 * k * ys.length ∧
    res.2.length = min (dp.length + ys.length) k ∧
    (∀ w ∈ res.2, w < n + res.1.gates.length) ∧
    ∀ (x : Fin n → Bool) (j : ℕ), j < res.2.length →
      wval res.1 x (res.2.getD j 0) =
        decide (j + 1 ≤ cnt0 x + (ys.countP (fun y => wval b x y))) := by
  induction ys generalizing b dp cnt0 with
  | nil =>
    refine ⟨bExtends_refl b, by simp [dpBuild], by simp [dpBuild]; omega, hdp, ?_⟩
    intro x j hj
    simp only [dpBuild, List.countP_nil, add_zero]
    exact hinv x j hj
  | cons y ys ih =>
    dsimp only [dpBuild]
    have hy : y < n + b.gates.length := hys y (List.mem_cons_self ..)
    obtain ⟨hext1, hlen1, hlenL1, hw1, hval1⟩ :=
      dpStepLoop_spec b dp y hy hdp hdp_pos cnt0 hinv 0 (min (dp.length + 1) k) (by omega)
        (fun h => hcnt_le (by omega))
    set p := dpStepLoop b dp y 0 (min (dp.length + 1) k)
    have hys' : ∀ y' ∈ ys, y' < n + p.1.gates.length := by
      intro y' hy'
      rcases hext1 with ⟨s, hs⟩; rw [hs, List.length_append]
      have := hys y' (List.mem_cons_of_mem y hy'); omega
    let cnt1 : (Fin n → Bool) → ℕ := fun x => cnt0 x + (if wval b x y then 1 else 0)
    have hcnt1_le : p.2.length < k → ∀ x : Fin n → Bool, cnt1 x ≤ p.2.length := by
      intro hlt x
      rw [hlenL1] at hlt ⊢
      have h0 := hcnt_le (by omega) x
      simp only [cnt1]
      split_ifs <;> omega
    have hinv1 : ∀ (x : Fin n → Bool) (j : ℕ), j < p.2.length →
        wval p.1 x (p.2.getD j 0) = decide (j + 1 ≤ cnt1 x) := by
      intro x j hj
      have hj' : j < min (dp.length + 1) k := by rwa [hlenL1] at hj
      simpa [cnt1] using hval1 x j hj'
    obtain ⟨hext2, hlen2, hlenL2, hw2, hval2⟩ :=
      ih p.1 p.2 (by rw [hlenL1]; omega) (by rw [hlenL1]; omega) hw1 hys' cnt1 hcnt1_le hinv1
    refine ⟨bExtends_trans hext1 hext2, ?_, ?_, hw2, ?_⟩
    · have hmin_le : min (dp.length + 1) k ≤ k := Nat.min_le_right _ _
      rw [List.length_cons]
      calc (dpBuild p.1 k p.2 ys).1.gates.length
          ≤ p.1.gates.length + 2 * k * ys.length := hlen2
        _ ≤ b.gates.length + 2 * min (dp.length + 1) k + 2 * k * ys.length := by omega
        _ ≤ b.gates.length + 2 * k + 2 * k * ys.length := by omega
        _ = b.gates.length + 2 * k * (ys.length + 1) := by ring
    · rw [hlenL2, hlenL1, List.length_cons]
      omega
    · intro x j hj
      rw [hval2 x j hj]
      have hcp : ys.countP (fun y' => wval p.1 x y') = ys.countP (fun y' => wval b x y') := by
        refine List.countP_congr (fun y' hy' => ?_)
        rw [wval_of_extends hext1 x y' (hys y' (List.mem_cons_of_mem y hy'))]
      rw [hcp, List.countP_cons]
      simp only [cnt1]
      have hsum : (cnt0 x + if wval b x y = true then 1 else 0) + List.countP (fun y' => wval b x y') ys =
          cnt0 x + (List.countP (fun y => wval b x y) ys + if wval b x y = true then 1 else 0) := by omega
      rw [hsum]

private def buildThreshold {n : ℕ} (b : MonoBuild n) (ys : List ℕ) (k : ℕ)
    (hk : 1 ≤ k) (hkl : k ≤ ys.length) : MonoBuild n × ℕ :=
  match ys with
  | [] => (b, 0)
  | y0 :: rest =>
    let res := dpBuild b k [y0] rest
    (res.1, res.2.getD (k - 1) 0)

private lemma buildThreshold_spec {n : ℕ} (b : MonoBuild n) (ys : List ℕ) (k : ℕ)
    (hk : 1 ≤ k) (hkl : k ≤ ys.length) (hys : ∀ y ∈ ys, y < n + b.gates.length) :
    let res := buildThreshold b ys k hk hkl
    bExtends b res.1 ∧
    res.1.gates.length ≤ b.gates.length + 2 * k * ys.length ∧
    res.2 < n + res.1.gates.length ∧
    ∀ x : Fin n → Bool, wval res.1 x res.2 = decide (k ≤ ys.countP (fun y => wval b x y)) := by
  cases ys with
  | nil => simp at hkl; omega
  | cons y0 rest =>
    simp only [buildThreshold]
    have hy0 : y0 < n + b.gates.length := hys y0 (List.mem_cons_self ..)
    have hrest : ∀ y ∈ rest, y < n + b.gates.length := fun y hy => hys y (List.mem_cons_of_mem y0 hy)
    let cnt0 : (Fin n → Bool) → ℕ := fun x => if wval b x y0 then 1 else 0
    have hinv0 : ∀ (x : Fin n → Bool) (j : ℕ), j < ([y0] : List ℕ).length →
        wval b x (([y0] : List ℕ).getD j 0) = decide (j + 1 ≤ cnt0 x) := by
      intro x j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simp only [List.getD_cons_zero, cnt0]
      by_cases h : wval b x y0 = true <;> simp [h]
    have hcnt0_le : ([y0] : List ℕ).length < k → ∀ x : Fin n → Bool, cnt0 x ≤ ([y0] : List ℕ).length := by
      intro _ x; simp only [cnt0, List.length_singleton]; split_ifs <;> omega
    obtain ⟨hext, hlen, hlenL, hw, hval⟩ :=
      dpBuild_spec b k hk [y0] rest (by simp) (by simp; omega) (by simp [hy0]) hrest cnt0 hcnt0_le hinv0
    have hlen_eq : (dpBuild b k [y0] rest).2.length = k := by
      rw [hlenL]; simp only [List.length_singleton]
      simp only [List.length_cons] at hkl; omega
    have hk1 : k - 1 < (dpBuild b k [y0] rest).2.length := by rw [hlen_eq]; omega
    refine ⟨hext, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      calc (dpBuild b k [y0] rest).1.gates.length
          ≤ b.gates.length + 2 * k * rest.length := hlen
        _ ≤ b.gates.length + 2 * k * (rest.length + 1) := by
            have : 2 * k * rest.length ≤ 2 * k * (rest.length + 1) := Nat.mul_le_mul_left _ (by omega)
            omega
    · have hmem : (dpBuild b k [y0] rest).2.getD (k - 1) 0 ∈ (dpBuild b k [y0] rest).2 := by
        rw [List.getD_eq_getElem _ _ hk1]; exact List.getElem_mem hk1
      exact hw _ hmem
    · intro x
      rw [hval x (k - 1) hk1]
      have hkeq : k - 1 + 1 = k := by omega
      rw [hkeq, List.countP_cons]
      simp only [cnt0]
      have hsum : (if wval b x y0 = true then 1 else 0) + List.countP (fun y => wval b x y) rest =
          List.countP (fun y => wval b x y) rest + (if wval b x y0 = true then 1 else 0) := by omega
      rw [hsum]

-- Build OR of edges in B × {v} for all v : Fin m, then threshold ≥ |B|
private def buildColOrs {m : ℕ} (b : MonoBuild (m * m)) (u0 : Fin m) (us : List (Fin m)) :
    List (Fin m) → MonoBuild (m * m) × List ℕ
  | [] => (b, [])
  | v :: vs =>
    let p := foldOr b ((u0 : ℕ) * m + (v : ℕ)) (us.map (fun u : Fin m => (u : ℕ) * m + (v : ℕ)))
    let rest := buildColOrs p.1 u0 us vs
    (rest.1, p.2 :: rest.2)

private lemma pair_wire_lt {m : ℕ} (u v : Fin m) : (u : ℕ) * m + (v : ℕ) < m * m := by
  have hu := u.isLt; have hv := v.isLt
  calc (u : ℕ) * m + (v : ℕ) < (u : ℕ) * m + m := Nat.add_lt_add_left hv _
    _ = ((u : ℕ) + 1) * m := by ring
    _ ≤ m * m := Nat.mul_le_mul_right m hu

private lemma buildColOrs_spec {m : ℕ} (b : MonoBuild (m * m)) (u0 : Fin m) (us : List (Fin m))
    (vs : List (Fin m)) :
    let res := buildColOrs b u0 us vs
    bExtends b res.1 ∧
    res.1.gates.length = b.gates.length + vs.length * us.length ∧
    res.2.length = vs.length ∧
    (∀ w ∈ res.2, w < m * m + res.1.gates.length) ∧
    ∀ (x : Fin (m * m) → Bool) (idx : ℕ) (hidx : idx < vs.length),
      wval res.1 x (res.2.getD idx 0) =
        (u0 :: us).any (fun u => edgeAt x u (vs.get ⟨idx, hidx⟩)) := by
  induction vs generalizing b with
  | nil =>
    refine ⟨bExtends_refl b, by simp [buildColOrs], by simp [buildColOrs], by simp [buildColOrs], ?_⟩
    intro _ _ hidx; simp at hidx
  | cons v vs ih =>
    dsimp only [buildColOrs]
    have hu0_lt : (u0 : ℕ) * m + (v : ℕ) < m * m + b.gates.length := by
      have := pair_wire_lt u0 v; omega
    have hus_lt : ∀ w ∈ us.map (fun u : Fin m => (u : ℕ) * m + (v : ℕ)), w < m * m + b.gates.length := by
      intro w hw; rw [List.mem_map] at hw; rcases hw with ⟨u, _, rfl⟩
      have := pair_wire_lt u v; omega
    obtain ⟨hext1, hlen1, hlt1, hval1⟩ :=
      foldOr_spec b ((u0 : ℕ) * m + (v : ℕ)) (us.map (fun u : Fin m => (u : ℕ) * m + (v : ℕ))) hu0_lt hus_lt
    set p := foldOr b ((u0 : ℕ) * m + (v : ℕ)) (us.map (fun u : Fin m => (u : ℕ) * m + (v : ℕ)))
    obtain ⟨hext2, hlen2, hlenL2, hw2, hval2⟩ := ih p.1
    refine ⟨bExtends_trans hext1 hext2, ?_, by simp [hlenL2], ?_, ?_⟩
    · rw [hlen2, hlen1, List.length_map, List.length_cons]; ring
    · intro w hw
      rw [List.mem_cons] at hw
      rcases hw with rfl | hw
      · rcases hext2 with ⟨s, hs⟩; rw [hs, List.length_append]; omega
      · exact hw2 w hw
    · intro x idx hidx
      cases idx with
      | zero =>
        simp only [List.getD_cons_zero, List.get_eq_getElem, List.getElem_cons_zero]
        rw [wval_of_extends hext2 x p.2 hlt1, hval1 x]
        have h0 : wval b x ((u0 : ℕ) * m + (v : ℕ)) = edgeAt x u0 v := by
          have := wval_input b x ⟨(u0 : ℕ) * m + (v : ℕ), pair_wire_lt u0 v⟩
          simpa [edgeAt_eq] using this
        have h1 : (us.map (fun u : Fin m => (u : ℕ) * m + (v : ℕ))).any (fun w => wval b x w) =
            us.any (fun u => edgeAt x u v) := by
          rw [List.any_map]
          refine list_any_congr us (fun u _ => ?_)
          have := wval_input b x ⟨(u : ℕ) * m + (v : ℕ), pair_wire_lt u v⟩
          simpa [Function.comp_apply, edgeAt_eq] using this
        rw [h0, h1, List.any_cons]
      | succ idx' =>
        simp only [List.getD_cons_succ, List.get_eq_getElem, List.getElem_cons_succ]
        simpa [List.get_eq_getElem] using hval2 x idx' (by simp only [List.length_cons] at hidx; omega)

private lemma buildHallCheck {m : ℕ} (hm : 2 ≤ m) (b : MonoBuild (m * m)) (B : Finset (Fin m))
    (hB : B.Nonempty) :
    ∃ (b' : MonoBuild (m * m)) (w : ℕ),
      bExtends b b' ∧
      b'.gates.length ≤ b.gates.length + 3 * m ^ 2 ∧
      w < m * m + b'.gates.length ∧
      ∀ x : Fin (m * m) → Bool,
        wval b' x w = decide (B.card ≤ (Finset.univ.filter (fun v : Fin m => ∃ u ∈ B, edgeAt x u v = true)).card) := by
  classical
  set uList : List (Fin m) := B.toList
  have huLen : uList.length = B.card := Finset.length_toList B
  have huNe : uList ≠ [] := by
    intro h; have := Finset.card_pos.mpr hB; rw [← huLen, h] at this; simp at this
  cases huCase : uList with
  | nil => exact absurd huCase huNe
  | cons u0 us =>
    have husLen : us.length + 1 = B.card := by rw [← huLen, huCase]; simp
    set vs : List (Fin m) := List.finRange m
    have hvsLen : vs.length = m := List.length_finRange
    obtain ⟨hext1, hlen1, hlenY, hwY, hvalY⟩ := buildColOrs_spec b u0 us vs
    set p1 := buildColOrs b u0 us vs
    have hk1 : 1 ≤ B.card := Finset.card_pos.mpr hB
    have hkl : B.card ≤ p1.2.length := by
      rw [hlenY, hvsLen]
      exact (Finset.card_le_univ B).trans (by simp)
    obtain ⟨hext2, hlen2, hw2, hval2⟩ := buildThreshold_spec p1.1 p1.2 B.card hk1 hkl hwY
    set p2 := buildThreshold p1.1 p1.2 B.card hk1 hkl
    refine ⟨p2.1, p2.2, bExtends_trans hext1 hext2, ?_, hw2, ?_⟩
    · have hBk : B.card ≤ m := (Finset.card_le_univ B).trans (by simp)
      have hus_le : us.length ≤ m := by omega
      calc p2.1.gates.length
          ≤ p1.1.gates.length + 2 * B.card * p1.2.length := hlen2
        _ = b.gates.length + m * us.length + 2 * B.card * m := by rw [hlen1, hlenY, hvsLen]
        _ ≤ b.gates.length + m * m + 2 * m * m := by
            have h1 : m * us.length ≤ m * m := Nat.mul_le_mul_left m hus_le
            have h2 : 2 * B.card * m ≤ 2 * m * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hBk)
            omega
        _ = b.gates.length + 3 * m ^ 2 := by ring
    · intro x
      rw [hval2 x]
      have hcount : p1.2.countP (fun y => wval p1.1 x y) =
          (Finset.univ.filter (fun v : Fin m => ∃ u ∈ B, edgeAt x u v = true)).card := by
        have hcp_idx : p1.2.countP (fun y => wval p1.1 x y) =
            (Finset.univ.filter (fun idx : Fin m => wval p1.1 x (p1.2.getD idx.val 0) = true)).card := by
          have hL : p1.2 = List.ofFn (fun idx : Fin m => p1.2.getD idx.val 0) := by
            apply List.ext_getElem (by rw [List.length_ofFn, hlenY, hvsLen])
            intro i hi1 hi2
            simp [List.getD_eq_getElem?_getD, hi1]
          conv_lhs => rw [hL]
          rw [List.countP_ofFn]
        rw [hcp_idx]
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hvlt : v.val < vs.length := by rw [hvsLen]; exact v.isLt
        rw [hvalY x v.val hvlt]
        have hvget : vs.get ⟨v.val, hvlt⟩ = v := by simp [vs]
        rw [hvget, List.any_eq_true]
        constructor
        · rintro ⟨u, hu, huv⟩
          have huB : u ∈ B := by
            have : u ∈ uList := by rw [huCase]; exact hu
            exact (Finset.mem_toList).mp this
          exact ⟨u, huB, huv⟩
        · rintro ⟨u, huB, huv⟩
          have hu : u ∈ u0 :: us := by
            rw [← huCase]; exact (Finset.mem_toList).mpr huB
          exact ⟨u, hu, huv⟩
      rw [hcount]

private lemma buildAllDeg1 {m : ℕ} (hm : 2 ≤ m) :
    ∃ (b : MonoBuild (m * m)) (w : ℕ),
      b.gates.length ≤ m ^ 2 ∧
      w < m * m + b.gates.length ∧
      ∀ x : Fin (m * m) → Bool,
        wval b x w = decide (∀ u : Fin m, ∃ v : Fin m, edgeAt x u v = true) := by
  classical
  let b0 : MonoBuild (m * m) := ⟨[], by simp⟩
  -- For each row u, OR over all v : Fin m
  have hrows : ∀ (us : List (Fin m)) (b : MonoBuild (m * m)),
      ∃ (b' : MonoBuild (m * m)) (ws : List ℕ),
        bExtends b b' ∧
        b'.gates.length = b.gates.length + us.length * (m - 1) ∧
        ws.length = us.length ∧
        (∀ w ∈ ws, w < m * m + b'.gates.length) ∧
        ∀ (x : Fin (m * m) → Bool) (i : ℕ) (hi : i < us.length),
          wval b' x (ws.getD i 0) = decide (∃ v : Fin m, edgeAt x (us.get ⟨i, hi⟩) v = true) := by
    intro us
    induction us with
    | nil =>
      intro b
      exact ⟨b, [], bExtends_refl b, by simp, by simp, by simp, fun _ _ hi => by simp at hi⟩
    | cons u us ih =>
      intro b
      set v0 : Fin m := ⟨0, by omega⟩
      set vRest : List (Fin m) := (List.finRange m).tail
      have hvRest_len : vRest.length = m - 1 := by simp [vRest]
      have hv0_lt : (u : ℕ) * m + (v0 : ℕ) < m * m + b.gates.length := by
        have := pair_wire_lt u v0; omega
      have hvr_lt : ∀ w ∈ vRest.map (fun v : Fin m => (u : ℕ) * m + (v : ℕ)), w < m * m + b.gates.length := by
        intro w hw; rw [List.mem_map] at hw; rcases hw with ⟨v, _, rfl⟩
        have := pair_wire_lt u v; omega
      obtain ⟨hext1, hlen1, hlt1, hval1⟩ :=
        foldOr_spec b ((u : ℕ) * m + (v0 : ℕ)) (vRest.map (fun v : Fin m => (u : ℕ) * m + (v : ℕ))) hv0_lt hvr_lt
      set p := foldOr b ((u : ℕ) * m + (v0 : ℕ)) (vRest.map (fun v : Fin m => (u : ℕ) * m + (v : ℕ)))
      obtain ⟨b', ws, hext2, hlen2, hlenW, hwW, hvalW⟩ := ih p.1
      refine ⟨b', p.2 :: ws, bExtends_trans hext1 hext2, ?_, by simp [hlenW], ?_, ?_⟩
      · rw [hlen2, hlen1, List.length_map, hvRest_len, List.length_cons]; ring
      · intro w hw
        rw [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rcases hext2 with ⟨s, hs⟩; rw [hs, List.length_append]; omega
        · exact hwW w hw
      · intro x i hi
        cases i with
        | zero =>
          simp only [List.getD_cons_zero, List.get_eq_getElem, List.getElem_cons_zero]
          rw [wval_of_extends hext2 x p.2 hlt1, hval1 x]
          have h0 : wval b x ((u : ℕ) * m + (v0 : ℕ)) = edgeAt x u v0 := by
            have := wval_input b x ⟨(u : ℕ) * m + (v0 : ℕ), pair_wire_lt u v0⟩
            simpa [edgeAt_eq] using this
          have h1 : (vRest.map (fun v : Fin m => (u : ℕ) * m + (v : ℕ))).any (fun w => wval b x w) =
              vRest.any (fun v => edgeAt x u v) := by
            rw [List.any_map]
            refine list_any_congr vRest (fun v _ => ?_)
            have := wval_input b x ⟨(u : ℕ) * m + (v : ℕ), pair_wire_lt u v⟩
            simpa [Function.comp_apply, edgeAt_eq] using this
          rw [h0, h1]
          have hfr : List.finRange m = v0 :: vRest := by
            cases hfr' : List.finRange m with
            | nil => have := congrArg List.length hfr'; simp at this; omega
            | cons a tl =>
              have ha : a = v0 := by
                have h0' : (List.finRange m)[0]'(by simp; omega) = v0 := by simp [v0]
                have h0'' : (List.finRange m)[0]'(by simp; omega) = a := by simp [hfr']
                exact h0''.symm.trans h0'
              subst ha
              simp [vRest, hfr']
          have heq_any : (edgeAt x u v0 || vRest.any (fun v => edgeAt x u v)) =
              (List.finRange m).any (fun v => edgeAt x u v) := by
            rw [hfr, List.any_cons]
          rw [heq_any]
          cases hdec : decide (∃ v : Fin m, edgeAt x u v = true) with
          | true =>
            rw [decide_eq_true_eq] at hdec
            rcases hdec with ⟨v, hv⟩
            rw [List.any_eq_true]
            exact ⟨v, List.mem_finRange v, hv⟩
          | false =>
            rw [decide_eq_false_iff_not] at hdec
            rw [Bool.eq_false_iff]
            intro htrue
            rw [List.any_eq_true] at htrue
            rcases htrue with ⟨v, _, hv⟩
            exact hdec ⟨v, hv⟩
        | succ i' =>
          simp only [List.getD_cons_succ, List.get_eq_getElem, List.getElem_cons_succ]
          simpa [List.get_eq_getElem] using hvalW x i' (by simpa using hi)
  obtain ⟨b1, ws, _, hlen1, hlenW, hwW, hvalW⟩ := hrows (List.finRange m) b0
  have hws_len : ws.length = m := by rw [hlenW, List.length_finRange]
  cases hwsCase : ws with
  | nil => rw [hwsCase] at hws_len; simp at hws_len; omega
  | cons w0 ws' =>
    have hws'_len : ws'.length = m - 1 := by rw [hwsCase] at hws_len; simp at hws_len; omega
    have hw0_lt : w0 < m * m + b1.gates.length := hwW w0 (by rw [hwsCase]; exact List.mem_cons_self ..)
    have hws'_lt : ∀ w ∈ ws', w < m * m + b1.gates.length := fun w hw => hwW w (by rw [hwsCase]; exact List.mem_cons_of_mem w0 hw)
    obtain ⟨hext2, hlen2, hlt2, hval2⟩ := foldAnd_spec b1 w0 ws' hw0_lt hws'_lt
    set p := foldAnd b1 w0 ws'
    refine ⟨p.1, p.2, ?_, hlt2, ?_⟩
    · rw [hlen2, hlen1, List.length_finRange, hws'_len]
      simp only [b0, List.length_nil, zero_add]
      have : m * (m - 1) + (m - 1) ≤ m ^ 2 := by
        cases m with
        | zero => omega
        | succ m' => simp only [Nat.add_sub_cancel]; nlinarith
      exact this
    · intro x
      rw [hval2 x]
      have hall : (wval b1 x w0 && ws'.all (fun w => wval b1 x w)) =
          ws.all (fun w => wval b1 x w) := by rw [hwsCase, List.all_cons]
      rw [hall]
      cases hdec : decide (∀ u : Fin m, ∃ v : Fin m, edgeAt x u v = true) with
      | true =>
        rw [decide_eq_true_eq] at hdec
        rw [List.all_eq_true]
        intro w hw
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        have hi' : i < (List.finRange m).length := by rw [List.length_finRange, ← hws_len]; exact hi
        have hv := hvalW x i hi'
        rw [List.getD_eq_getElem _ _ hi] at hv
        rw [hv, decide_eq_true_eq]
        exact hdec _
      | false =>
        rw [decide_eq_false_iff_not] at hdec
        push Not at hdec
        rcases hdec with ⟨u, hu⟩
        rw [Bool.eq_false_iff]
        intro htrue
        rw [List.all_eq_true] at htrue
        have hui : u.val < ws.length := by rw [hws_len]; exact u.isLt
        have hmem : ws[u.val]'hui ∈ ws := List.getElem_mem hui
        have h1 := htrue _ hmem
        have hv := hvalW x u.val (by rw [List.length_finRange]; exact u.isLt)
        rw [List.getD_eq_getElem _ _ hui] at hv
        rw [hv, decide_eq_true_eq] at h1
        have hget : (List.finRange m).get ⟨u.val, by rw [List.length_finRange]; exact u.isLt⟩ = u := by simp
        rw [hget] at h1
        rcases h1 with ⟨v, hv'⟩
        exact hu v hv'

-- Probabilistic covering lemma by pure finite counting
private lemma sum_pow_lt_two_mul (B : ℕ) (hB : 2 ≤ B) :
    ∀ K : ℕ, 2 ≤ K → ∑ k ∈ Finset.Icc 2 K, B ^ k < 2 * B ^ K := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hpos : 0 < B ^ 2 := by positivity
    omega
  | succ K hK ih =>
    have hsplit : Finset.Icc 2 (K + 1) = insert (K + 1) (Finset.Icc 2 K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : K + 1 ∉ Finset.Icc 2 K := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hmul : 2 * B ^ K ≤ B ^ (K + 1) := by
      rw [pow_succ, mul_comm (B ^ K) B]
      exact Nat.mul_le_mul_right (B ^ K) hB
    omega

private lemma bad_pairs_card_lt (m K : ℕ) (hm : 2 ≤ m) (hK : 2 ≤ K) :
    ((Finset.univ : Finset (Finset (Fin m) × Finset (Fin m))).filter
      (fun p => Disjoint p.1 p.2 ∧ 2 ≤ p.1.card ∧ p.1.card + p.2.card ≤ K)).card < (2 * m) ^ K := by
  classical
  set Bad : Finset (Finset (Fin m) × Finset (Fin m)) :=
    Finset.univ.filter (fun p => Disjoint p.1 p.2 ∧ 2 ≤ p.1.card ∧ p.1.card + p.2.card ≤ K)
  have hfib : Bad.card = ∑ k ∈ Finset.Icc 2 K, (Bad.filter (fun p => p.1.card + p.2.card = k)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    simp only [Bad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hp ⊢
    omega
  have hslice : ∀ k ∈ Finset.Icc 2 K,
      (Bad.filter (fun p => p.1.card + p.2.card = k)).card ≤ m.choose k * 2 ^ k := by
    intro k _
    -- Map (S, D) to (S ∪ D, S) where U = S ∪ D has card k and S ⊆ U
    set F := Bad.filter (fun p => p.1.card + p.2.card = k)
    have hfibU : F.card = ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        (F.filter (fun p => p.1 ∪ p.2 = U)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro p hp
      simp only [F, Bad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp ⊢
      rw [Finset.card_union_of_disjoint hp.1.1]
      exact hp.2
    rw [hfibU]
    have hperU : ∀ U ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        (F.filter (fun p => p.1 ∪ p.2 = U)).card ≤ 2 ^ k := by
      intro U hU
      rw [Finset.mem_powersetCard] at hU
      have hinj : (F.filter (fun p => p.1 ∪ p.2 = U)).card ≤ U.powerset.card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hp ⊢
          rw [← hp.2]
          exact Finset.subset_union_left
        · intro p1 hp1 p2 hp2 heq
          simp only [F, Bad, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          have h2 : p1.2 = p2.2 := by
            have h1' : p1.2 = U \ p1.1 := by
              rw [← hp1.2, Finset.union_sdiff_cancel_left hp1.1.1.1]
            have h2' : p2.2 = U \ p2.1 := by
              rw [← hp2.2, Finset.union_sdiff_cancel_left hp2.1.1.1]
            rw [h1', h2', heq]
          exact Prod.ext heq h2
      rw [Finset.card_powerset, hU.2] at hinj
      exact hinj
    calc ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard k, (F.filter (fun p => p.1 ∪ p.2 = U)).card
        ≤ ∑ _U ∈ (Finset.univ : Finset (Fin m)).powersetCard k, 2 ^ k := Finset.sum_le_sum hperU
      _ = ((Finset.univ : Finset (Fin m)).powersetCard k).card * 2 ^ k := by simp
      _ = m.choose k * 2 ^ k := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h2choose : ∀ k : ℕ, 2 ≤ k → 2 * (m.choose k * 2 ^ k) ≤ (2 * m) ^ k := by
    intro k hk
    have hfac : 2 ≤ k.factorial := by
      cases k with
      | zero => omega
      | succ k' =>
        cases k' with
        | zero => omega
        | succ k'' =>
          have h1 : (2 : ℕ).factorial ≤ (k'' + 2).factorial := Nat.factorial_le (by omega)
          simpa using h1
    have hle : 2 * m.choose k ≤ m ^ k := by
      calc 2 * m.choose k ≤ k.factorial * m.choose k := Nat.mul_le_mul_right _ hfac
        _ = m.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose m k).symm
        _ ≤ m ^ k := Nat.descFactorial_le_pow m k
    calc 2 * (m.choose k * 2 ^ k) = (2 * m.choose k) * 2 ^ k := by ring
      _ ≤ m ^ k * 2 ^ k := Nat.mul_le_mul_right _ hle
      _ = (2 * m) ^ k := by rw [mul_comm, ← mul_pow]
  have h2Bad : 2 * Bad.card < 2 * (2 * m) ^ K := by
    calc 2 * Bad.card
        = 2 * ∑ k ∈ Finset.Icc 2 K, (Bad.filter (fun p => p.1.card + p.2.card = k)).card := by rw [hfib]
      _ = ∑ k ∈ Finset.Icc 2 K, 2 * (Bad.filter (fun p => p.1.card + p.2.card = k)).card := by rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.Icc 2 K, 2 * (m.choose k * 2 ^ k) :=
          Finset.sum_le_sum (fun k hk => Nat.mul_le_mul_left 2 (hslice k hk))
      _ ≤ ∑ k ∈ Finset.Icc 2 K, (2 * m) ^ k :=
          Finset.sum_le_sum (fun k hk => h2choose k (Finset.mem_Icc.mp hk).1)
      _ < 2 * (2 * m) ^ K := sum_pow_lt_two_mul (2 * m) (by omega) K hK
  omega

private lemma exists_covering_family (m r : ℕ) (hm : 2 ≤ m) :
    let T := Nat.ceil ((2 : ℝ) ^ (r + 2) * ((r : ℝ) + 2) * Real.log (2 * (m : ℝ)))
    ∃ B : Fin T → Finset (Fin m),
      ∀ S D : Finset (Fin m), Disjoint S D → 2 ≤ S.card → S.card + D.card ≤ r + 2 →
        ∃ t : Fin T, S ⊆ B t ∧ Disjoint (B t) D := by
  classical
  set K : ℕ := r + 2
  set T : ℕ := Nat.ceil ((2 : ℝ) ^ (r + 2) * ((r : ℝ) + 2) * Real.log (2 * (m : ℝ)))
  have hK : 2 ≤ K := by omega
  set Bad : Finset (Finset (Fin m) × Finset (Fin m)) :=
    Finset.univ.filter (fun p => Disjoint p.1 p.2 ∧ 2 ≤ p.1.card ∧ p.1.card + p.2.card ≤ K)
  have hBad_lt : Bad.card < (2 * m) ^ K := bad_pairs_card_lt m K hm hK
  -- Count subsets hitting a fixed (S, D) ∈ Bad
  have hhit_card : ∀ p ∈ Bad,
      (Finset.univ.filter (fun A : Finset (Fin m) => p.1 ⊆ A ∧ Disjoint A p.2)).card =
        2 ^ (m - (p.1.card + p.2.card)) := by
    intro p hp
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    set U : Finset (Fin m) := Finset.univ \ (p.1 ∪ p.2)
    have hU_card : U.card = m - (p.1.card + p.2.card) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint hp.1]
    have hbij : (Finset.univ.filter (fun A : Finset (Fin m) => p.1 ⊆ A ∧ Disjoint A p.2)).card = U.powerset.card := by
      refine Finset.card_bij (fun A _ => A \ p.1) ?_ ?_ ?_
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at hA ⊢
        intro z hz
        rw [Finset.mem_sdiff] at hz
        simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
        exact ⟨hz.2, Finset.disjoint_left.mp hA.2 hz.1⟩
      · intro A1 hA1 A2 hA2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA1 hA2
        rw [← Finset.union_sdiff_of_subset hA1.1, ← Finset.union_sdiff_of_subset hA2.1, heq]
      · intro C hC
        rw [Finset.mem_powerset] at hC
        refine ⟨p.1 ∪ C, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Finset.subset_union_left, ?_⟩
          rw [Finset.disjoint_union_left]
          refine ⟨hp.1, Finset.disjoint_left.mpr (fun z hzC hz2 => ?_)⟩
          have hzU := hC hzC
          simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hzU
          exact hzU.2 hz2
        · apply Finset.union_sdiff_cancel_left
          rw [Finset.disjoint_left]
          intro z hz1 hzC
          have hzU := hC hzC
          simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hzU
          exact hzU.1 hz1
    rw [hbij, Finset.card_powerset, hU_card]
  -- Number of families missing p ∈ Bad
  have hmiss_le : ∀ p ∈ Bad,
      ((Finset.univ.filter (fun B : Fin T → Finset (Fin m) =>
        ∀ t : Fin T, ¬ (p.1 ⊆ B t ∧ Disjoint (B t) p.2))).card : ℝ) ≤
      ((2 : ℝ) ^ m) ^ T * ((2 * (m : ℝ)) ^ K)⁻¹ := by
    intro p hp
    set GoodA : Finset (Finset (Fin m)) :=
      Finset.univ.filter (fun A : Finset (Fin m) => p.1 ⊆ A ∧ Disjoint A p.2)
    set MissA : Finset (Finset (Fin m)) :=
      Finset.univ.filter (fun A : Finset (Fin m) => ¬ (p.1 ⊆ A ∧ Disjoint A p.2))
    have hsumA : GoodA.card + MissA.card = 2 ^ m := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin m))))
        (p := fun A : Finset (Fin m) => p.1 ⊆ A ∧ Disjoint A p.2)
      simpa [GoodA, MissA, Fintype.card_finset, Fintype.card_fin] using h
    have hcard_miss_fam :
        (Finset.univ.filter (fun B : Fin T → Finset (Fin m) =>
          ∀ t : Fin T, ¬ (p.1 ⊆ B t ∧ Disjoint (B t) p.2))).card = MissA.card ^ T := by
      have hpi : Finset.univ.filter (fun B : Fin T → Finset (Fin m) =>
          ∀ t : Fin T, ¬ (p.1 ⊆ B t ∧ Disjoint (B t) p.2)) =
          Fintype.piFinset (fun _ : Fin T => MissA) := by
        ext B; simp [MissA, Fintype.mem_piFinset]
      rw [hpi, Fintype.card_piFinset]
      simp
    rw [hcard_miss_fam]
    have hp' := hp
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
    have hcard_le_m : p.1.card + p.2.card ≤ m := by
      rw [← Finset.card_union_of_disjoint hp'.1]
      exact (Finset.card_le_univ _).trans (by simp)
    have hGood : GoodA.card = 2 ^ (m - (p.1.card + p.2.card)) := hhit_card p hp
    have hMiss_real : (MissA.card : ℝ) ≤ (2 : ℝ) ^ m * (1 - ((2 : ℝ) ^ K)⁻¹) := by
      have hGge : (2 : ℝ) ^ m * ((2 : ℝ) ^ K)⁻¹ ≤ (GoodA.card : ℝ) := by
        rw [hGood]
        have h1 : (2 : ℝ) ^ m * ((2 : ℝ) ^ K)⁻¹ = (2 : ℝ) ^ m / (2 : ℝ) ^ K := by ring
        rw [h1, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
        have hnat : 2 ^ m ≤ 2 ^ (m - (p.1.card + p.2.card)) * 2 ^ K := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast hnat
      have hsumR : (GoodA.card : ℝ) + (MissA.card : ℝ) = (2 : ℝ) ^ m := by exact_mod_cast hsumA
      linarith
    have hMiss_nonneg : (0 : ℝ) ≤ (MissA.card : ℝ) := Nat.cast_nonneg _
    have hpow_le : ((MissA.card : ℝ) ^ T) ≤ ((2 : ℝ) ^ m * (1 - ((2 : ℝ) ^ K)⁻¹)) ^ T :=
      pow_le_pow_left₀ hMiss_nonneg hMiss_real T
    have h1sub : 1 - ((2 : ℝ) ^ K)⁻¹ ≤ Real.exp (-((2 : ℝ) ^ K)⁻¹) := by
      have h := Real.add_one_le_exp (-((2 : ℝ) ^ K)⁻¹)
      linarith
    have h1sub_nn : (0 : ℝ) ≤ 1 - ((2 : ℝ) ^ K)⁻¹ := by
      have h2K : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      have : ((2 : ℝ) ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2K
      linarith
    have hTge : (2 : ℝ) ^ K * (K : ℝ) * Real.log (2 * (m : ℝ)) ≤ (T : ℝ) := by
      have hKcast : (K : ℝ) = (r : ℝ) + 2 := by simp [K]
      rw [hKcast]
      exact Nat.le_ceil ((2 : ℝ) ^ (r + 2) * ((r : ℝ) + 2) * Real.log (2 * (m : ℝ)))
    have hexp_le : Real.exp (-((2 : ℝ) ^ K)⁻¹) ^ T ≤ ((2 * (m : ℝ)) ^ K)⁻¹ := by
      rw [← Real.exp_nat_mul]
      have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
      have hpow_eq : ((2 * (m : ℝ)) ^ K)⁻¹ = Real.exp (-((K : ℝ) * Real.log (2 * (m : ℝ)))) := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log h2m_pos]
      rw [hpow_eq]
      apply Real.exp_le_exp.mpr
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hdiv : (K : ℝ) * Real.log (2 * (m : ℝ)) ≤ (T : ℝ) / (2 : ℝ) ^ K := by
        rw [le_div_iff₀ h2K_pos]
        linarith
      have hmul : (T : ℝ) * -((2 : ℝ) ^ K)⁻¹ = -((T : ℝ) / (2 : ℝ) ^ K) := by ring
      linarith
    push_cast
    calc (MissA.card : ℝ) ^ T
        ≤ ((2 : ℝ) ^ m * (1 - ((2 : ℝ) ^ K)⁻¹)) ^ T := hpow_le
      _ = ((2 : ℝ) ^ m) ^ T * (1 - ((2 : ℝ) ^ K)⁻¹) ^ T := by rw [mul_pow]
      _ ≤ ((2 : ℝ) ^ m) ^ T * Real.exp (-((2 : ℝ) ^ K)⁻¹) ^ T := by
          apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1sub_nn h1sub T) (by positivity)
      _ ≤ ((2 : ℝ) ^ m) ^ T * ((2 * (m : ℝ)) ^ K)⁻¹ := by
          apply mul_le_mul_of_nonneg_left hexp_le (by positivity)
  -- Union bound over all p ∈ Bad
  set BadFams : Finset (Fin T → Finset (Fin m)) :=
    Finset.univ.filter (fun B => ∃ p ∈ Bad, ∀ t : Fin T, ¬ (p.1 ⊆ B t ∧ Disjoint (B t) p.2))
  have hsub_u : BadFams ⊆ Bad.biUnion (fun p =>
      Finset.univ.filter (fun B : Fin T → Finset (Fin m) =>
        ∀ t : Fin T, ¬ (p.1 ⊆ B t ∧ Disjoint (B t) p.2))) := by
    intro B hB
    simp only [BadFams, Finset.mem_filter, Finset.mem_univ, true_and] at hB
    rcases hB with ⟨p, hp, hmiss⟩
    rw [Finset.mem_biUnion]
    exact ⟨p, hp, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hmiss⟩
  have hBadFams_lt : (BadFams.card : ℝ) < ((2 : ℝ) ^ m) ^ T := by
    have h1 : (BadFams.card : ℝ) ≤
        ∑ p ∈ Bad, ((Finset.univ.filter (fun B : Fin T → Finset (Fin m) =>
          ∀ t : Fin T, ¬ (p.1 ⊆ B t ∧ Disjoint (B t) p.2))).card : ℝ) := by
      have hnat : BadFams.card ≤ ∑ p ∈ Bad, (Finset.univ.filter (fun B : Fin T → Finset (Fin m) =>
          ∀ t : Fin T, ¬ (p.1 ⊆ B t ∧ Disjoint (B t) p.2))).card :=
        (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
      exact_mod_cast hnat
    have h2 : ∑ p ∈ Bad, ((Finset.univ.filter (fun B : Fin T → Finset (Fin m) =>
          ∀ t : Fin T, ¬ (p.1 ⊆ B t ∧ Disjoint (B t) p.2))).card : ℝ) ≤
        ∑ _p ∈ Bad, (((2 : ℝ) ^ m) ^ T * ((2 * (m : ℝ)) ^ K)⁻¹) :=
      Finset.sum_le_sum hmiss_le
    have h3 : (Bad.card : ℝ) * (((2 : ℝ) ^ m) ^ T * ((2 * (m : ℝ)) ^ K)⁻¹) < ((2 : ℝ) ^ m) ^ T := by
      have hBadR : (Bad.card : ℝ) < (2 * (m : ℝ)) ^ K := by exact_mod_cast hBad_lt
      have hpos1 : (0 : ℝ) < (2 * (m : ℝ)) ^ K := by positivity
      have hpos2 : (0 : ℝ) < ((2 : ℝ) ^ m) ^ T := by positivity
      have hfrac : (Bad.card : ℝ) * ((2 * (m : ℝ)) ^ K)⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one hpos1]; exact hBadR
      calc (Bad.card : ℝ) * (((2 : ℝ) ^ m) ^ T * ((2 * (m : ℝ)) ^ K)⁻¹)
          = ((Bad.card : ℝ) * ((2 * (m : ℝ)) ^ K)⁻¹) * ((2 : ℝ) ^ m) ^ T := by ring
        _ < 1 * ((2 : ℝ) ^ m) ^ T := mul_lt_mul_of_pos_right hfrac hpos2
        _ = ((2 : ℝ) ^ m) ^ T := one_mul _
    calc (BadFams.card : ℝ)
        ≤ ∑ _p ∈ Bad, (((2 : ℝ) ^ m) ^ T * ((2 * (m : ℝ)) ^ K)⁻¹) := h1.trans h2
      _ = (Bad.card : ℝ) * (((2 : ℝ) ^ m) ^ T * ((2 * (m : ℝ)) ^ K)⁻¹) := by simp
      _ < ((2 : ℝ) ^ m) ^ T := h3
  have hTot : ((Finset.univ : Finset (Fin T → Finset (Fin m))).card : ℝ) = ((2 : ℝ) ^ m) ^ T := by
    have h : (Finset.univ : Finset (Fin T → Finset (Fin m))).card = (2 ^ m) ^ T := by
      simp [Fintype.card_finset, Fintype.card_fin]
    exact_mod_cast h
  have hlt_nat : BadFams.card < (Finset.univ : Finset (Fin T → Finset (Fin m))).card := by
    have : (BadFams.card : ℝ) < ((Finset.univ : Finset (Fin T → Finset (Fin m))).card : ℝ) := by
      rw [hTot]; exact hBadFams_lt
    exact_mod_cast this
  have hne : (Finset.univ \ BadFams).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin T → Finset (Fin m))) ⊆ BadFams := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨B, hB⟩ := hne
  rw [Finset.mem_sdiff] at hB
  refine ⟨B, ?_⟩
  intro S D hdisj hS2 hSD
  by_contra hnone
  push Not at hnone
  apply hB.2
  simp only [BadFams, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨(S, D), by simp [Bad, hdisj, hS2, hSD], fun t h => hnone t h.1 h.2⟩

end PEqualNP.Outside.L_clb_534_aux

theorem PEqualNP.Outside.L_clb_534 :
  (∀ (m r' : ℕ) (x : Fin (m * m) → Bool) (S : Finset (Fin m)),
    (Finset.univ.filter (fun p : Fin (m * m) => x p = true)).card = m + r' →
    ¬ (∃ σ : Equiv.Perm (Fin m), ∀ u : Fin m,
        (List.ofFn x).getD ((u : ℕ) * m + (σ u : ℕ)) false = true) →
    (∀ u : Fin m, ∃ v : Fin m, (List.ofFn x).getD ((u : ℕ) * m + (v : ℕ)) false = true) →
    (Finset.univ.filter (fun v : Fin m =>
        ∃ u ∈ S, (List.ofFn x).getD ((u : ℕ) * m + (v : ℕ)) false = true)).card < S.card →
    (∀ S' : Finset (Fin m), S' ⊂ S →
      S'.card ≤ (Finset.univ.filter (fun v : Fin m =>
        ∃ u ∈ S', (List.ofFn x).getD ((u : ℕ) * m + (v : ℕ)) false = true)).card) →
    S.card + (Finset.univ.filter (fun u : Fin m => u ∉ S ∧
        2 ≤ (Finset.univ.filter (fun v : Fin m =>
          (List.ofFn x).getD ((u : ℕ) * m + (v : ℕ)) false = true)).card)).card ≤ r' + 2 ∧
    ∀ B : Finset (Fin m), S ⊆ B →
      (∀ u ∈ B, u ∉ S → (Finset.univ.filter (fun v : Fin m =>
          (List.ofFn x).getD ((u : ℕ) * m + (v : ℕ)) false = true)).card < 2) →
      (Finset.univ.filter (fun v : Fin m =>
        ∃ u ∈ B, (List.ofFn x).getD ((u : ℕ) * m + (v : ℕ)) false = true)).card < B.card) ∧
  (∀ m r : ℕ, 2 ≤ m →
    ∃ M : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 M ∧
      M.size ≤ (3 * m ^ 2 + 1) *
        Nat.ceil ((2 : ℝ) ^ (r + 2) * ((r : ℝ) + 2) * Real.log (2 * (m : ℝ))) + m ^ 2 ∧
      ∀ x : Fin (m * m) → Bool,
        ((∃ σ : Equiv.Perm (Fin m), ∀ u : Fin m,
            (List.ofFn x).getD ((u : ℕ) * m + (σ u : ℕ)) false = true) →
          M.eval (List.ofFn x) = true) ∧
        (¬ (∃ σ : Equiv.Perm (Fin m), ∀ u : Fin m,
            (List.ofFn x).getD ((u : ℕ) * m + (σ u : ℕ)) false = true) →
          (Finset.univ.filter (fun p : Fin (m * m) => x p = true)).card ≤ m + r →
          M.eval (List.ofFn x) = false)) := by
  classical
  constructor
  · intro m r' x S hedge _ hdeg1 hviol hmin
    exact PEqualNP.Outside.L_clb_534_aux.minimal_hall_part m r' x S hedge hdeg1 hviol hmin
  · intro m r hm
    set T : ℕ := Nat.ceil ((2 : ℝ) ^ (r + 2) * ((r : ℝ) + 2) * Real.log (2 * (m : ℝ)))
    obtain ⟨B, hBcov⟩ := PEqualNP.Outside.L_clb_534_aux.exists_covering_family m r hm
    obtain ⟨b0, w0, hlen0, hw0, hval0⟩ := PEqualNP.Outside.L_clb_534_aux.buildAllDeg1 hm
    -- Fold AND of Hall checks for all t in List.finRange T
    have hfold : ∀ (ts : List (Fin T)) (b : PEqualNP.Outside.L_clb_534_aux.MonoBuild (m * m)) (acc : ℕ),
        acc < m * m + b.gates.length →
        ∃ (b' : PEqualNP.Outside.L_clb_534_aux.MonoBuild (m * m)) (w' : ℕ),
          PEqualNP.Outside.L_clb_534_aux.bExtends b b' ∧
          b'.gates.length ≤ b.gates.length + (3 * m ^ 2 + 1) * ts.length ∧
          w' < m * m + b'.gates.length ∧
          ∀ x : Fin (m * m) → Bool,
            PEqualNP.Outside.L_clb_534_aux.wval b' x w' =
              (PEqualNP.Outside.L_clb_534_aux.wval b x acc &&
               ts.all (fun t => decide ((B t).card ≤
                 (Finset.univ.filter (fun v : Fin m => ∃ u ∈ B t, PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true)).card))) := by
      intro ts
      induction ts with
      | nil =>
        intro b acc hacc
        exact ⟨b, acc, PEqualNP.Outside.L_clb_534_aux.bExtends_refl b, by simp, hacc, fun x => by simp⟩
      | cons t ts ih =>
        intro b acc hacc
        by_cases hne : (B t).Nonempty
        · obtain ⟨b1, w1, hext1, hlen1, hw1, hval1⟩ :=
            PEqualNP.Outside.L_clb_534_aux.buildHallCheck hm b (B t) hne
          set p := PEqualNP.Outside.L_clb_534_aux.addAnd b1 acc w1
          have hp_ext : PEqualNP.Outside.L_clb_534_aux.bExtends b1 p.1 :=
            PEqualNP.Outside.L_clb_534_aux.addAnd_extends b1 acc w1
          have hp_len : p.1.gates.length = b1.gates.length + 1 :=
            PEqualNP.Outside.L_clb_534_aux.addAnd_len b1 acc w1
          have hp_lt : p.2 < m * m + p.1.gates.length :=
            PEqualNP.Outside.L_clb_534_aux.addAnd_wire_lt b1 acc w1
          obtain ⟨b2, w2, hext2, hlen2, hw2, hval2⟩ := ih p.1 p.2 hp_lt
          refine ⟨b2, w2,
            PEqualNP.Outside.L_clb_534_aux.bExtends_trans (PEqualNP.Outside.L_clb_534_aux.bExtends_trans hext1 hp_ext) hext2,
            ?_, hw2, ?_⟩
          · rw [List.length_cons]
            have : p.1.gates.length ≤ b.gates.length + (3 * m ^ 2 + 1) := by omega
            calc b2.gates.length ≤ p.1.gates.length + (3 * m ^ 2 + 1) * ts.length := hlen2
              _ ≤ b.gates.length + (3 * m ^ 2 + 1) + (3 * m ^ 2 + 1) * ts.length := by omega
              _ = b.gates.length + (3 * m ^ 2 + 1) * (ts.length + 1) := by ring
          · intro x
            rw [hval2 x, PEqualNP.Outside.L_clb_534_aux.addAnd_wval,
              PEqualNP.Outside.L_clb_534_aux.wval_of_extends hext1 x acc hacc, hval1 x,
              List.all_cons, Bool.and_assoc]
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          obtain ⟨b2, w2, hext2, hlen2, hw2, hval2⟩ := ih b acc hacc
          refine ⟨b2, w2, hext2, ?_, hw2, ?_⟩
          · rw [List.length_cons]
            calc b2.gates.length ≤ b.gates.length + (3 * m ^ 2 + 1) * ts.length := hlen2
              _ ≤ b.gates.length + (3 * m ^ 2 + 1) * (ts.length + 1) := by
                  have : (3 * m ^ 2 + 1) * ts.length ≤ (3 * m ^ 2 + 1) * (ts.length + 1) :=
                    Nat.mul_le_mul_left _ (by omega)
                  omega
          · intro x
            rw [hval2 x, List.all_cons, hne, Finset.card_empty]
            simp
    obtain ⟨bf, wf, _, hlenf, _, hvalf⟩ := hfold (List.finRange T) b0 w0 hw0
    let M : PEqualNP.CircuitLowerBounds.Circuit :=
      { gates := bf.gates, output := wf }
    refine ⟨M, bf.hmono, ?_, ?_⟩
    · change bf.gates.length ≤ (3 * m ^ 2 + 1) * T + m ^ 2
      rw [List.length_finRange] at hlenf
      omega
    · intro x
      have heval : M.eval (List.ofFn x) = PEqualNP.Outside.L_clb_534_aux.wval bf x wf := rfl
      rw [heval, hvalf x, hval0 x]
      constructor
      · rintro ⟨σ, hσ⟩
        have h1 : decide (∀ u : Fin m, ∃ v : Fin m, PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true) = true := by
          rw [decide_eq_true_eq]
          intro u; exact ⟨σ u, hσ u⟩
        have h2 : (List.finRange T).all (fun t => decide ((B t).card ≤
            (Finset.univ.filter (fun v : Fin m => ∃ u ∈ B t, PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true)).card)) = true := by
          rw [List.all_eq_true]
          intro t _
          rw [decide_eq_true_eq]
          have hsub : (B t).image σ ⊆ Finset.univ.filter (fun v : Fin m => ∃ u ∈ B t, PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true) := by
            intro v hv
            rw [Finset.mem_image] at hv
            rcases hv with ⟨u, hu, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨u, hu, hσ u⟩
          calc (B t).card = ((B t).image σ).card := (Finset.card_image_of_injective _ σ.injective).symm
            _ ≤ _ := Finset.card_le_card hsub
        rw [h1, h2]; rfl
      · intro hnoPM hedge_le
        by_cases hdeg1 : ∀ u : Fin m, ∃ v : Fin m, PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true
        · -- Every vertex has deg ≥ 1, so m ≤ total edges ≤ m + r
          have hedge_ge : m ≤ (Finset.univ.filter (fun p : Fin (m * m) => x p = true)).card := by
            rw [PEqualNP.Outside.L_clb_534_aux.card_edges_eq_sum_deg x]
            calc m = ∑ _u : Fin m, 1 := by simp
              _ ≤ ∑ u : Fin m, (Finset.univ.filter (fun v : Fin m => PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true)).card :=
                  Finset.sum_le_sum (fun u _ => by obtain ⟨v, hv⟩ := hdeg1 u; exact Finset.card_pos.mpr ⟨v, by simp [hv]⟩)
          set r' : ℕ := (Finset.univ.filter (fun p : Fin (m * m) => x p = true)).card - m
          have hr'_eq : (Finset.univ.filter (fun p : Fin (m * m) => x p = true)).card = m + r' := by omega
          have hr'_le : r' ≤ r := by omega
          -- By Hall's theorem, there exists a Hall violator
          have hex_viol : ∃ S : Finset (Fin m),
              (Finset.univ.filter (fun v : Fin m => ∃ u ∈ S, PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true)).card < S.card := by
            by_contra hall
            push Not at hall
            have hhall : ∀ S : Finset (Fin m),
                S.card ≤ (S.biUnion (fun u => Finset.univ.filter (fun v : Fin m => PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true))).card := by
              intro S
              have heq : S.biUnion (fun u => Finset.univ.filter (fun v : Fin m => PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true)) =
                  Finset.univ.filter (fun v : Fin m => ∃ u ∈ S, PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true) := by
                ext v; simp
              rw [heq]; exact hall S
            obtain ⟨f, hfinj, hff⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
              (fun u : Fin m => Finset.univ.filter (fun v : Fin m => PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true))).mp hhall
            have hbij : Function.Bijective f := (Finite.injective_iff_bijective).mp hfinj
            let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f hbij
            apply hnoPM
            refine ⟨σ, fun u => ?_⟩
            have hmem := hff u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            exact hmem
          -- Pick a minimal Hall violator S
          set Viols : Finset (Finset (Fin m)) := Finset.univ.filter (fun S =>
              (Finset.univ.filter (fun v : Fin m => ∃ u ∈ S, PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true)).card < S.card)
          have hViols_ne : Viols.Nonempty := by
            rcases hex_viol with ⟨S0, hS0⟩
            exact ⟨S0, by simp [Viols, hS0]⟩
          obtain ⟨S, hSV, hSmin⟩ := Finset.exists_min_image Viols Finset.card hViols_ne
          have hSviol : (Finset.univ.filter (fun v : Fin m => ∃ u ∈ S, PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true)).card < S.card := by
            simp only [Viols, Finset.mem_filter, Finset.mem_univ, true_and] at hSV; exact hSV
          have hSmin' : ∀ S' : Finset (Fin m), S' ⊂ S →
              S'.card ≤ (Finset.univ.filter (fun v : Fin m => ∃ u ∈ S', PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true)).card := by
            intro S' hss
            by_contra hlt
            push Not at hlt
            have hle := hSmin S' (by simp [Viols, hlt])
            have hltc := Finset.card_lt_card hss
            omega
          obtain ⟨hSD_bound, hB_viol⟩ :=
            PEqualNP.Outside.L_clb_534_aux.minimal_hall_part m r' x S hr'_eq hdeg1 hSviol hSmin'
          set D2 : Finset (Fin m) := Finset.univ.filter (fun u : Fin m => u ∉ S ∧
              2 ≤ (Finset.univ.filter (fun v : Fin m => PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true)).card)
          have hdisj : Disjoint S D2 := by
            rw [Finset.disjoint_left]; intro u hu h2; simp only [D2, Finset.mem_filter] at h2; exact h2.2.1 hu
          have hS2 : 2 ≤ S.card := by
            by_contra hlt2
            have hSpos : 1 ≤ S.card := by omega
            have hScard1 : S.card = 1 := by omega
            obtain ⟨u0, rfl⟩ := Finset.card_eq_one.mp hScard1
            obtain ⟨v0, hv0⟩ := hdeg1 u0
            have hge1 : 1 ≤ (Finset.univ.filter (fun v : Fin m => ∃ u ∈ ({u0} : Finset (Fin m)), PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true)).card :=
              Finset.card_pos.mpr ⟨v0, by simp [hv0]⟩
            simp only [Finset.card_singleton] at hSviol
            omega
          obtain ⟨t, hSt, hdisjt⟩ := hBcov S D2 hdisj hS2 (by omega)
          have hBt_viol : (Finset.univ.filter (fun v : Fin m => ∃ u ∈ B t, PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true)).card < (B t).card := by
            apply hB_viol (B t) hSt
            intro u huB huS
            by_contra hge2
            push Not at hge2
            have huD2 : u ∈ D2 := by simp [D2, huS, hge2]
            exact Finset.disjoint_left.mp hdisjt huB huD2
          have hall_f : (List.finRange T).all (fun t' => decide ((B t').card ≤
              (Finset.univ.filter (fun v : Fin m => ∃ u ∈ B t', PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true)).card)) = false := by
            rw [Bool.eq_false_iff]
            intro htrue
            rw [List.all_eq_true] at htrue
            have h1 := htrue t (List.mem_finRange t)
            rw [decide_eq_true_eq] at h1
            omega
          rw [hall_f, Bool.and_false]
        · have hf : decide (∀ u : Fin m, ∃ v : Fin m, PEqualNP.Outside.L_clb_534_aux.edgeAt x u v = true) = false :=
            decide_eq_false hdeg1
          rw [hf, Bool.false_and]
