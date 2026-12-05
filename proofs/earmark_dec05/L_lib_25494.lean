import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25494_aux

private lemma sum_sub_eq {A B : ℕ} (m : Fin A → ℕ) (hm : ∀ i : Fin A, m i ≤ B) :
    ∑ i : Fin A, (B - m i) = A * B - ∑ i : Fin A, m i := by
  have hsum_le : ∑ i : Fin A, m i ≤ A * B := by
    calc ∑ i : Fin A, m i ≤ ∑ _i : Fin A, B := Finset.sum_le_sum fun i _ => hm i
      _ = A * B := by simp [Finset.sum_const]
  have hadd : (∑ i : Fin A, (B - m i)) + ∑ i : Fin A, m i = A * B := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin A, B - m i + m i = B := fun i => Nat.sub_add_cancel (hm i)
    simp_rw [h1]
    simp [Finset.sum_const]
  omega

private lemma solve :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (A B l t : Nat) (m : Fin A → Nat) (w : Fin A → Nat → Finset (Fin l)),
    let recv := fun a r : Finset (Fin l) => r ⊆ a ∧ a.card ≤ r.card+t
    let before := fun (i j : Fin A) (u v : Nat) => i < j ∨ (i = j ∧ u < v)
    let deficit := A*B - Finset.univ.sum m
    let width := B-deficit
    (∀ i u v, u ≤ v → v < m i → w i u ⊆ w i v) →
    (∀ (s : Nat) (idx : Fin s → Fin A) (pos : Fin s → Nat) (r : Fin s → Finset (Fin l)),
      (∀ q, pos q < m (idx q) ∧ recv (w (idx q) (pos q)) (r q)) →
      (∀ p q, p < q → before (idx p) (idx q) (pos p) (pos q) ∧ r p ⊆ r q) → s ≤ B) →
    (∀ i, m i ≤ B) ∧ (deficit < B →
      ∃ start : Fin A → Nat, (∀ i, start i + width ≤ m i) ∧
        ∀ i j : Fin A, i < j → ∀ u v : Fin width, v ≤ u →
          t < ((w i (start i+u.val)).filter (fun h => h ∉ w j (start j+v.val))).card) := by
  intro A B l t m w recv before deficit width hmono hchain
  have hm_le : ∀ i : Fin A, m i ≤ B := by
    intro i
    exact hchain (m i) (fun _ => i) (fun q => q.val) (fun q => w i q.val)
      (fun q => ⟨q.isLt, Finset.Subset.refl _, Nat.le_add_right _ _⟩)
      (fun p q hpq => ⟨Or.inr ⟨rfl, hpq⟩, hmono i p.val q.val (Nat.le_of_lt hpq) q.isLt⟩)
  refine ⟨hm_le, fun hdef => ?_⟩
  let d : Fin A → ℕ := fun k => B - m k
  have hsum_d : ∑ k : Fin A, d k = deficit := sum_sub_eq m hm_le
  let start : Fin A → ℕ := fun i => ∑ k ∈ Finset.univ.filter (fun k : Fin A => i < k), d k
  refine ⟨start, ?_, ?_⟩
  · intro i
    have hdisj : Disjoint ({i} : Finset (Fin A)) (Finset.univ.filter (fun k : Fin A => i < k)) := by
      simp [Finset.disjoint_singleton_left]
    have hsub : ({i} : Finset (Fin A)) ∪ Finset.univ.filter (fun k : Fin A => i < k) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hle : d i + start i ≤ deficit := by
      rw [← hsum_d]
      calc d i + start i
          = ∑ k ∈ ({i} : Finset (Fin A)) ∪ Finset.univ.filter (fun k : Fin A => i < k), d k := by
            rw [Finset.sum_union hdisj, Finset.sum_singleton]
        _ ≤ ∑ k ∈ Finset.univ, d k := Finset.sum_le_sum_of_subset hsub
    have hmi := hm_le i
    dsimp only [d, width] at *
    omega
  · intro i j hij u v hvu
    by_contra hle_t
    have hcard_le := not_lt.mp hle_t
    have hstart_diff : B - m j + start j ≤ start i := by
      have hdisj : Disjoint ({j} : Finset (Fin A)) (Finset.univ.filter (fun k : Fin A => j < k)) := by
        simp [Finset.disjoint_singleton_left]
      have hsub : ({j} : Finset (Fin A)) ∪ Finset.univ.filter (fun k : Fin A => j < k) ⊆
          Finset.univ.filter (fun k : Fin A => i < k) := by
        intro k hk
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and] at hk ⊢
        rcases hk with rfl | hjk
        · exact hij
        · exact lt_trans hij hjk
      calc B - m j + start j
          = ∑ k ∈ ({j} : Finset (Fin A)) ∪ Finset.univ.filter (fun k : Fin A => j < k), d k := by
            rw [Finset.sum_union hdisj, Finset.sum_singleton]
        _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin A => i < k), d k :=
            Finset.sum_le_sum_of_subset hsub
    have hstart_i_bound : start i + width ≤ m i := by
      have hdisj : Disjoint ({i} : Finset (Fin A)) (Finset.univ.filter (fun k : Fin A => i < k)) := by
        simp [Finset.disjoint_singleton_left]
      have hle : d i + start i ≤ deficit := by
        rw [← hsum_d]
        calc d i + start i
            = ∑ k ∈ ({i} : Finset (Fin A)) ∪ Finset.univ.filter (fun k : Fin A => i < k), d k := by
              rw [Finset.sum_union hdisj, Finset.sum_singleton]
          _ ≤ ∑ k ∈ Finset.univ, d k := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hmi := hm_le i
      dsimp only [d, width] at *
      omega
    have hstart_j_bound : start j + width ≤ m j := by
      have hdisj : Disjoint ({j} : Finset (Fin A)) (Finset.univ.filter (fun k : Fin A => j < k)) := by
        simp [Finset.disjoint_singleton_left]
      have hle : d j + start j ≤ deficit := by
        rw [← hsum_d]
        calc d j + start j
            = ∑ k ∈ ({j} : Finset (Fin A)) ∪ Finset.univ.filter (fun k : Fin A => j < k), d k := by
              rw [Finset.sum_union hdisj, Finset.sum_singleton]
          _ ≤ ∑ k ∈ Finset.univ, d k := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hmj := hm_le j
      dsimp only [d, width] at *
      omega
    let s1 := start i + u.val + 1
    let s2 := m j - (start j + v.val)
    let s := s1 + s2
    have hs_gt : B < s := by
      have hmj := hm_le j
      have hu := u.isLt
      have hv := v.isLt
      have hvu' : v.val ≤ u.val := hvu
      omega
    let Wj := w j (start j + v.val)
    let idx : Fin s → Fin A := fun q => if q.val < s1 then i else j
    let pos : Fin s → ℕ := fun q => if q.val < s1 then q.val else start j + v.val + (q.val - s1)
    let r : Fin s → Finset (Fin l) := fun q =>
      if q.val < s1 then (w i q.val).filter (fun h => h ∈ Wj)
      else w j (start j + v.val + (q.val - s1))
    have hvalid : ∀ q : Fin s, pos q < m (idx q) ∧ recv (w (idx q) (pos q)) (r q) := by
      intro q
      by_cases hq : q.val < s1
      · simp only [idx, pos, r, hq, ↓reduceIte]
        have hq_le : q.val ≤ start i + u.val := by omega
        have hq_lt : q.val < m i := by have := u.isLt; omega
        have hsub_u : w i q.val ⊆ w i (start i + u.val) :=
          hmono i q.val (start i + u.val) hq_le (by have := u.isLt; omega)
        refine ⟨hq_lt, Finset.filter_subset _ _, ?_⟩
        have hpart : ((w i q.val).filter (fun h => h ∈ Wj)).card +
            ((w i q.val).filter (fun h => h ∉ Wj)).card = (w i q.val).card := by
          have hd : Disjoint ((w i q.val).filter (fun h => h ∈ Wj))
              ((w i q.val).filter (fun h => h ∉ Wj)) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hu : (w i q.val).filter (fun h => h ∈ Wj) ∪
              (w i q.val).filter (fun h => h ∉ Wj) = w i q.val := by
            ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          rw [← Finset.card_union_of_disjoint hd, hu]
        have hfilt_sub : (w i q.val).filter (fun h => h ∉ Wj) ⊆
            (w i (start i + u.val)).filter (fun h => h ∉ Wj) := by
          intro x hx
          simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hsub_u hx.1, hx.2⟩
        have hfilt_le : ((w i q.val).filter (fun h => h ∉ Wj)).card ≤ t := by
          have h1 : ((w i q.val).filter (fun h => h ∉ Wj)).card ≤
              ((w i (start i + u.val)).filter (fun h => h ∉ Wj)).card := Finset.card_le_card hfilt_sub
          have h2 : ((w i (start i + u.val)).filter (fun h => h ∉ Wj)).card ≤ t := by
            convert hcard_le
          exact le_trans h1 h2
        omega
      · simp only [idx, pos, r, hq, ↓reduceIte]
        have hpos_lt : start j + v.val + (q.val - s1) < m j := by
          have hqlt := q.isLt
          have hv := v.isLt
          omega
        exact ⟨hpos_lt, Finset.Subset.refl _, Nat.le_add_right _ _⟩
    have hord : ∀ p q : Fin s, p < q → before (idx p) (idx q) (pos p) (pos q) ∧ r p ⊆ r q := by
      intro p q hpq
      have hpq' : p.val < q.val := hpq
      by_cases hp : p.val < s1 <;> by_cases hq : q.val < s1
      · constructor
        · dsimp only [idx, pos, before]; simp only [hp, hq, ↓reduceIte]; exact Or.inr ⟨trivial, hpq'⟩
        · dsimp only [r]; simp only [hp, hq, ↓reduceIte]
          have hsub := hmono i p.val q.val (Nat.le_of_lt hpq') (by have := u.isLt; omega)
          intro x hx
          simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hsub hx.1, hx.2⟩
      · constructor
        · dsimp only [idx, pos, before]; simp only [hp, hq, ↓reduceIte]; exact Or.inl hij
        · dsimp only [r]; simp only [hp, hq, ↓reduceIte]
          have hsub_j : Wj ⊆ w j (start j + v.val + (q.val - s1)) :=
            hmono j (start j + v.val) (start j + v.val + (q.val - s1)) (Nat.le_add_right _ _)
              (by have hqlt := q.isLt; have hv := v.isLt; omega)
          intro x hx
          simp only [Finset.mem_filter] at hx
          exact hsub_j hx.2
      · omega
      · constructor
        · dsimp only [idx, pos, before]; simp only [hp, hq, ↓reduceIte]; exact Or.inr ⟨trivial, by omega⟩
        · dsimp only [r]; simp only [hp, hq, ↓reduceIte]
          exact hmono j (start j + v.val + (p.val - s1)) (start j + v.val + (q.val - s1))
            (by omega) (by have hqlt := q.isLt; have hv := v.isLt; omega)
    have hs_le : s ≤ B := hchain s idx pos r hvalid hord
    omega

end PEqualNP.Outside.L_lib_25494_aux

theorem PEqualNP.Outside.L_lib_25494 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (A B l t : Nat) (m : Fin A → Nat) (w : Fin A → Nat → Finset (Fin l)),
  let recv := fun a r : Finset (Fin l) => r ⊆ a ∧ a.card ≤ r.card+t
  let before := fun (i j : Fin A) (u v : Nat) => i < j ∨ (i = j ∧ u < v)
  let deficit := A*B - Finset.univ.sum m
  let width := B-deficit
  (∀ i u v, u ≤ v → v < m i → w i u ⊆ w i v) →
  (∀ (s : Nat) (idx : Fin s → Fin A) (pos : Fin s → Nat) (r : Fin s → Finset (Fin l)),
    (∀ q, pos q < m (idx q) ∧ recv (w (idx q) (pos q)) (r q)) →
    (∀ p q, p < q → before (idx p) (idx q) (pos p) (pos q) ∧ r p ⊆ r q) → s ≤ B) →
  (∀ i, m i ≤ B) ∧ (deficit < B →
    ∃ start : Fin A → Nat, (∀ i, start i + width ≤ m i) ∧
      ∀ i j : Fin A, i < j → ∀ u v : Fin width, v ≤ u →
        t < ((w i (start i+u.val)).filter (fun h => h ∉ w j (start j+v.val))).card) :=
  PEqualNP.Outside.L_lib_25494_aux.solve
