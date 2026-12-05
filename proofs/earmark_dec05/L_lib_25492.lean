import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25492_aux

private lemma choose_mul_fact_le_pow (n : ℕ) : ∀ i : ℕ, n.choose i * i.factorial ≤ n ^ i
  | 0 => by simp
  | i + 1 => by
    have ih := choose_mul_fact_le_pow n i
    have hrec : n.choose (i + 1) * (i + 1) = n.choose i * (n - i) := Nat.choose_succ_right_eq n i
    have hfact : (i + 1).factorial = (i + 1) * i.factorial := Nat.factorial_succ i
    have h1 : n.choose (i + 1) * (i + 1).factorial = (n.choose i * i.factorial) * (n - i) := by
      rw [hfact]
      calc n.choose (i + 1) * ((i + 1) * i.factorial)
          = (n.choose (i + 1) * (i + 1)) * i.factorial := by ring
        _ = (n.choose i * (n - i)) * i.factorial := by rw [hrec]
        _ = (n.choose i * i.factorial) * (n - i) := by ring
    rw [h1, pow_succ]
    exact Nat.mul_le_mul ih (Nat.sub_le n i)

private lemma two_pow_pred_le_fact : ∀ i : ℕ, 1 ≤ i → 2 ^ (i - 1) ≤ i.factorial
  | 0, h => by omega
  | 1, _ => by simp
  | i + 2, _ => by
    have ih := two_pow_pred_le_fact (i + 1) (by omega)
    have h1 : 2 ^ (i + 2 - 1) = 2 ^ (i + 1 - 1) * 2 := by
      have ha : i + 2 - 1 = (i + 1 - 1) + 1 := by omega
      rw [ha, pow_succ]
    have h2 : (i + 2).factorial = (i + 2) * (i + 1).factorial := Nat.factorial_succ (i + 1)
    rw [h1, h2]
    have hle : 2 ≤ i + 2 := by omega
    calc 2 ^ (i + 1 - 1) * 2 = 2 * 2 ^ (i + 1 - 1) := Nat.mul_comm _ _
      _ ≤ (i + 2) * (i + 1).factorial := Nat.mul_le_mul hle ih

private lemma sum_two_pow_lt (k : ℕ) :
    ∑ i ∈ Finset.range k, 2 ^ (k - i) ≤ 2 * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∀ i ∈ Finset.range k, 2 ^ (k + 1 - (i + 1)) = 2 ^ (k - i) := by
      intro i _; congr 1; omega
    rw [Finset.sum_congr rfl hshift]
    simp only [Nat.sub_zero]
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
    omega

private lemma pow_succ_le_three_mul (k : ℕ) : (k + 1) ^ k ≤ 3 * k ^ k := by
  cases k with
  | zero => simp
  | succ n =>
    set k := n + 1
    have hbin : (k + 1) ^ k = ∑ i ∈ Finset.range (k + 1), k.choose i * k ^ (k - i) := by
      have h := add_pow 1 k k
      simp only [one_pow, one_mul] at h
      rw [add_comm 1 k] at h
      rw [h]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hmul : 2 ^ k * (k + 1) ^ k ≤ 3 * 2 ^ k * k ^ k := by
      rw [hbin, Finset.mul_sum, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul]
      have htail : ∑ i ∈ Finset.range k, 2 ^ k * (k.choose (i + 1) * k ^ (k - (i + 1))) ≤
          2 * 2 ^ k * k ^ k := by
        have hterm : ∀ i ∈ Finset.range k,
            2 ^ k * (k.choose (i + 1) * k ^ (k - (i + 1))) ≤ 2 ^ (k - i) * k ^ k := by
          intro i hi
          rw [Finset.mem_range] at hi
          have hcf := choose_mul_fact_le_pow k (i + 1)
          have h2f := two_pow_pred_le_fact (i + 1) (by omega)
          simp only [Nat.add_sub_cancel] at h2f
          have h2split : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          have hkpow : k ^ (i + 1) * k ^ (k - (i + 1)) = k ^ k := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          calc 2 ^ k * (k.choose (i + 1) * k ^ (k - (i + 1)))
              = 2 ^ (k - i) * (k.choose (i + 1) * 2 ^ i) * k ^ (k - (i + 1)) := by
                rw [h2split]; ring
            _ ≤ 2 ^ (k - i) * (k.choose (i + 1) * (i + 1).factorial) * k ^ (k - (i + 1)) := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2f))
            _ ≤ 2 ^ (k - i) * k ^ (i + 1) * k ^ (k - (i + 1)) := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcf)
            _ = 2 ^ (k - i) * (k ^ (i + 1) * k ^ (k - (i + 1))) := by ring
            _ = 2 ^ (k - i) * k ^ k := by rw [hkpow]
        calc ∑ i ∈ Finset.range k, 2 ^ k * (k.choose (i + 1) * k ^ (k - (i + 1)))
            ≤ ∑ i ∈ Finset.range k, 2 ^ (k - i) * k ^ k := Finset.sum_le_sum hterm
          _ = (∑ i ∈ Finset.range k, 2 ^ (k - i)) * k ^ k := (Finset.sum_mul ..).symm
          _ ≤ (2 * 2 ^ k) * k ^ k := Nat.mul_le_mul_right _ (sum_two_pow_lt k)
      have : 2 ^ k * k ^ k + 2 * 2 ^ k * k ^ k = 3 * 2 ^ k * k ^ k := by ring
      omega
    have hpos : 0 < 2 ^ k := pow_pos (by decide) k
    have hmul' : 2 ^ k * (k + 1) ^ k ≤ 2 ^ k * (3 * k ^ k) := by
      simpa [mul_left_comm, mul_assoc] using hmul
    exact Nat.le_of_mul_le_mul_left hmul' hpos

private lemma pow_le_three_pow_mul_fact : ∀ k : ℕ, k ^ k ≤ 3 ^ k * k.factorial
  | 0 => by simp
  | k + 1 => by
    have ih := pow_le_three_pow_mul_fact k
    have hstep := pow_succ_le_three_mul k
    calc (k + 1) ^ (k + 1)
        = (k + 1) * (k + 1) ^ k := by rw [pow_succ, mul_comm]
      _ ≤ (k + 1) * (3 * k ^ k) := Nat.mul_le_mul_left _ hstep
      _ ≤ (k + 1) * (3 * (3 ^ k * k.factorial)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
      _ = 3 ^ (k + 1) * (k + 1).factorial := by
          rw [pow_succ, Nat.factorial_succ]; ring

private lemma choose_mul_pow_le_three_pow (n k : ℕ) :
    n.choose k * k ^ k ≤ (3 * n) ^ k := by
  have h1 := choose_mul_fact_le_pow n k
  have h2 := pow_le_three_pow_mul_fact k
  have hmul : n.choose k * k ^ k * k.factorial ≤ (3 * n) ^ k * k.factorial := by
    calc n.choose k * k ^ k * k.factorial
        = (n.choose k * k.factorial) * k ^ k := by ring
      _ ≤ n ^ k * (3 ^ k * k.factorial) := Nat.mul_le_mul h1 h2
      _ = (3 * n) ^ k * k.factorial := by rw [mul_pow]; ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos k)

private lemma key_term_bound {n m k : ℕ} (h4m : 3 * n ≤ 4 * m) (hk2 : 2 ≤ k) (h2k : 2 * k ≤ n) :
    2 ^ k * (n.choose k * m.choose (k - 1) * (k - 1) ^ (10 * k)) < m ^ (10 * k) := by
  have hm_pos : 0 < m := by omega
  have hkm1_pos : 0 < k - 1 := by omega
  have h3km1 : 3 * (k - 1) ≤ 2 * m := by omega
  have hc1 : n.choose k * k ^ k ≤ (3 * n) ^ k := choose_mul_pow_le_three_pow n k
  have hc1' : n.choose k * (k - 1) ^ k ≤ (4 * m) ^ k := by
    calc n.choose k * (k - 1) ^ k
        ≤ n.choose k * k ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)
      _ ≤ (3 * n) ^ k := hc1
      _ ≤ (4 * m) ^ k := Nat.pow_le_pow_left h4m k
  have hc2 : m.choose (k - 1) * (k - 1) ^ (k - 1) ≤ (3 * m) ^ (k - 1) :=
    choose_mul_pow_le_three_pow m (k - 1)
  have hsplit_pow : (k - 1) ^ (10 * k) = (k - 1) ^ k * (k - 1) ^ (k - 1) * (k - 1) ^ (8 * k + 1) := by
    rw [← pow_add, ← pow_add]
    congr 1; omega
  have hstep1 : n.choose k * m.choose (k - 1) * (k - 1) ^ (10 * k) ≤
      (4 * m) ^ k * (3 * m) ^ (k - 1) * (k - 1) ^ (8 * k + 1) := by
    rw [hsplit_pow]
    calc n.choose k * m.choose (k - 1) * ((k - 1) ^ k * (k - 1) ^ (k - 1) * (k - 1) ^ (8 * k + 1))
        = (n.choose k * (k - 1) ^ k) * (m.choose (k - 1) * (k - 1) ^ (k - 1)) * (k - 1) ^ (8 * k + 1) := by ring
      _ ≤ (4 * m) ^ k * (3 * m) ^ (k - 1) * (k - 1) ^ (8 * k + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hc1' hc2)
  have hstep2 : 3 ^ (8 * k + 1) * (n.choose k * m.choose (k - 1) * (k - 1) ^ (10 * k)) ≤
      (4 * m) ^ k * (3 * m) ^ (k - 1) * (2 * m) ^ (8 * k + 1) := by
    calc 3 ^ (8 * k + 1) * (n.choose k * m.choose (k - 1) * (k - 1) ^ (10 * k))
        ≤ 3 ^ (8 * k + 1) * ((4 * m) ^ k * (3 * m) ^ (k - 1) * (k - 1) ^ (8 * k + 1)) :=
          Nat.mul_le_mul_left _ hstep1
      _ = (4 * m) ^ k * (3 * m) ^ (k - 1) * (3 * (k - 1)) ^ (8 * k + 1) := by
          rw [mul_pow]; ring
      _ ≤ (4 * m) ^ k * (3 * m) ^ (k - 1) * (2 * m) ^ (8 * k + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3km1 (8 * k + 1))
  have hpow3 : 3 ^ (8 * k + 1) = 3 ^ (k - 1) * 3 ^ (7 * k + 2) := by
    rw [← pow_add]; congr 1; omega
  have hpowm : m ^ k * m ^ (k - 1) * m ^ (8 * k + 1) = m ^ (10 * k) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hstep3 : 3 ^ (7 * k + 2) * (n.choose k * m.choose (k - 1) * (k - 1) ^ (10 * k)) ≤
      2 * 1024 ^ k * m ^ (10 * k) := by
    have hpos3 : 0 < 3 ^ (k - 1) := pow_pos (by decide) (k - 1)
    apply Nat.le_of_mul_le_mul_left _ hpos3
    have hlhs : 3 ^ (k - 1) * (3 ^ (7 * k + 2) * (n.choose k * m.choose (k - 1) * (k - 1) ^ (10 * k))) =
        3 ^ (8 * k + 1) * (n.choose k * m.choose (k - 1) * (k - 1) ^ (10 * k)) := by
      rw [← mul_assoc, ← hpow3]
    have hrhs : (4 * m) ^ k * (3 * m) ^ (k - 1) * (2 * m) ^ (8 * k + 1) =
        3 ^ (k - 1) * (2 * 1024 ^ k * m ^ (10 * k)) := by
      rw [mul_pow, mul_pow, mul_pow, pow_succ (2 : ℕ) (8 * k)]
      have h1024 : (4 : ℕ) ^ k * 2 ^ (8 * k) = 1024 ^ k := by
        rw [show (8 * k) = 8 * k from rfl, pow_mul, ← mul_pow]
        norm_num
      calc 4 ^ k * m ^ k * (3 ^ (k - 1) * m ^ (k - 1)) * (2 ^ (8 * k) * 2 * m ^ (8 * k + 1))
          = 3 ^ (k - 1) * (2 * (4 ^ k * 2 ^ (8 * k)) * (m ^ k * m ^ (k - 1) * m ^ (8 * k + 1))) := by ring
        _ = 3 ^ (k - 1) * (2 * 1024 ^ k * m ^ (10 * k)) := by rw [h1024, hpowm]
    rw [hlhs, ← hrhs]
    exact hstep2
  have hconst : 2 * 2048 ^ k < 3 ^ (7 * k + 2) := by
    have h2187 : 3 ^ (7 * k + 2) = 9 * 2187 ^ k := by
      rw [pow_add, pow_mul]; norm_num; ring
    rw [h2187]
    have hpow_le : 2048 ^ k ≤ 2187 ^ k := Nat.pow_le_pow_left (by decide) k
    have hpow_pos : 0 < 2187 ^ k := pow_pos (by decide) k
    omega
  have hm10_pos : 0 < m ^ (10 * k) := pow_pos hm_pos (10 * k)
  have hfinal : 3 ^ (7 * k + 2) * (2 ^ k * (n.choose k * m.choose (k - 1) * (k - 1) ^ (10 * k))) <
      3 ^ (7 * k + 2) * m ^ (10 * k) := by
    calc 3 ^ (7 * k + 2) * (2 ^ k * (n.choose k * m.choose (k - 1) * (k - 1) ^ (10 * k)))
        = 2 ^ k * (3 ^ (7 * k + 2) * (n.choose k * m.choose (k - 1) * (k - 1) ^ (10 * k))) := by ring
      _ ≤ 2 ^ k * (2 * 1024 ^ k * m ^ (10 * k)) := Nat.mul_le_mul_left _ hstep3
      _ = (2 * (2 * 1024) ^ k) * m ^ (10 * k) := by rw [mul_pow]; ring
      _ = (2 * 2048 ^ k) * m ^ (10 * k) := by norm_num
      _ < 3 ^ (7 * k + 2) * m ^ (10 * k) := Nat.mul_lt_mul_of_pos_right hconst hm10_pos
  exact Nat.lt_of_mul_lt_mul_left hfinal

private lemma sum_two_pow_sub_lt (n : ℕ) :
    ∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k => 2 ≤ k), 2 ^ (n - k) < 2 ^ n := by
  have hsub : (Finset.range (n / 2 + 1)).filter (fun k => 2 ≤ k) ⊆
      (Finset.range (n + 1)).filter (fun k => 1 ≤ k) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    omega
  have hle1 : ∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k => 2 ≤ k), 2 ^ (n - k) ≤
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 1 ≤ k), 2 ^ (n - k) :=
    Finset.sum_le_sum_of_subset hsub
  have hsum : ∑ k ∈ (Finset.range (n + 1)).filter (fun k => 1 ≤ k), 2 ^ (n - k) = 2 ^ n - 1 := by
    clear hsub hle1
    induction n with
    | zero =>
      rw [show (Finset.range (0 + 1)).filter (fun k => 1 ≤ k) = ∅ by decide]
      simp
    | succ d ih =>
      have hset : (Finset.range (d + 1 + 1)).filter (fun k => 1 ≤ k) =
          insert (d + 1) ((Finset.range (d + 1)).filter (fun k => 1 ≤ k)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        omega
      have hnotmem : d + 1 ∉ (Finset.range (d + 1)).filter (fun k => 1 ≤ k) := by
        simp only [Finset.mem_filter, Finset.mem_range, not_and]; intro h; omega
      rw [hset, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero]
      have hdouble : ∑ k ∈ (Finset.range (d + 1)).filter (fun k => 1 ≤ k), 2 ^ (d + 1 - k) =
          2 * ∑ k ∈ (Finset.range (d + 1)).filter (fun k => 1 ≤ k), 2 ^ (d - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        have : d + 1 - k = (d - k) + 1 := by omega
        rw [this, pow_succ, mul_comm]
      rw [hdouble, ih]
      have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      rw [pow_succ]; omega
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  omega

private lemma card_bad_for_ST {n m : ℕ} (S : Finset (Fin n)) (T : Finset (Fin m)) :
    (Finset.univ.filter fun a : Fin n → Fin 10 → Fin m =>
      ∀ x ∈ S, ∀ j : Fin 10, a x j ∈ T).card =
      T.card ^ (10 * S.card) * m ^ (10 * (n - S.card)) := by
  classical
  let A := Finset.univ.filter fun a : Fin n → Fin 10 → Fin m =>
    ∀ x ∈ S, ∀ j : Fin 10, a x j ∈ T
  let F1 := ({x : Fin n // x ∈ S} × Fin 10) → {y : Fin m // y ∈ T}
  let F2 := ({x : Fin n // x ∉ S} × Fin 10) → Fin m
  have hbij : A.card = Fintype.card (F1 × F2) := by
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun a ha =>
      (fun p : {x : Fin n // x ∈ S} × Fin 10 =>
        ⟨a p.1.1 p.2, (Finset.mem_filter.mp ha).2 p.1.1 p.1.2 p.2⟩,
       fun p : {x : Fin n // x ∉ S} × Fin 10 => a p.1.1 p.2))
    · intro _ _; exact Finset.mem_univ _
    · intro a1 _ a2 _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      funext x j
      by_cases hx : x ∈ S
      · exact congrArg Subtype.val (congrFun h1 (⟨x, hx⟩, j))
      · exact congrFun h2 (⟨x, hx⟩, j)
    · rintro ⟨f1, f2⟩ _
      let a : Fin n → Fin 10 → Fin m := fun x j =>
        if hx : x ∈ S then (f1 (⟨x, hx⟩, j)).1 else f2 (⟨x, hx⟩, j)
      refine ⟨a, ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        intro x hx j
        simp only [a, hx, ↓reduceDIte]
        exact (f1 (⟨x, hx⟩, j)).2
      · apply Prod.ext
        · funext p; apply Subtype.ext; simp [a, p.1.2]
        · funext p; simp [a, p.1.2]
  rw [hbij, Fintype.card_prod]
  have hc1 : Fintype.card F1 = T.card ^ (10 * S.card) := by
    simp [F1, Fintype.card_pi, Fintype.card_coe, mul_comm]
  have hc2 : Fintype.card F2 = m ^ (10 * (n - S.card)) := by
    have hcomp : Fintype.card {x : Fin n // x ∉ S} = n - S.card := by
      have h := Finset.card_compl S
      simp only [Fintype.card_fin] at h
      rw [← h, ← Fintype.card_coe Sᶜ]
      apply Fintype.card_congr
      exact
        { toFun := fun x => ⟨x.1, Finset.mem_compl.mpr x.2⟩
          invFun := fun x => ⟨x.1, Finset.mem_compl.mp x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    simp [F2, Fintype.card_pi, hcomp, mul_comm]
  rw [hc1, hc2]

private lemma solve :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ n : Nat, let m := (3*n+3)/4
    ∃ a : Fin n → Fin 10 → Fin m, ∀ S : Finset (Fin n), 2*S.card ≤ n →
      S.card ≤ ((S.product (Finset.univ : Finset (Fin 10))).image
        (fun z => a z.1 z.2)).card := by
  intro n m
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun i => Fin.elim0 i, fun S _ => ?_⟩
    have hS0 : S = ∅ := Finset.eq_empty_of_isEmpty S
    simp [hS0]
  by_cases hn4 : n < 4
  · -- For 1 ≤ n ≤ 3, 2 * S.card ≤ n implies S.card ≤ 1!
    have hm1 : 0 < m := by dsimp only [m]; omega
    refine ⟨fun _ _ => ⟨0, hm1⟩, fun S hS => ?_⟩
    by_cases h0 : S.card = 0
    · omega
    · have hS1 : S.card = 1 := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      rw [hS1]
      apply Finset.card_pos.mpr
      refine ⟨⟨0, hm1⟩, ?_⟩
      rw [@Finset.mem_image _ _ (fun a b => Classical.propDecidable (a = b))]
      exact ⟨(x, 0), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have h4m : 3 * n ≤ 4 * m := by dsimp only [m]; omega
  let Bad := Finset.univ.filter fun a : Fin n → Fin 10 → Fin m =>
    ∃ S : Finset (Fin n), 2 * S.card ≤ n ∧
      ((S.product (Finset.univ : Finset (Fin 10))).image (fun z => a z.1 z.2)).card < S.card
  let All := (Finset.univ : Finset (Fin n → Fin 10 → Fin m))
  have hAll : All.card = m ^ (10 * n) := by
    simp [All, Fintype.card_pi, ← pow_mul, mul_comm]
  -- Every bad a is covered by some k ∈ [2..n/2], S of card k, T of card k-1
  let badK (k : ℕ) : Finset (Fin n → Fin 10 → Fin m) :=
    (Finset.powersetCard k (Finset.univ : Finset (Fin n))).biUnion fun S =>
      (Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin m))).biUnion fun T =>
        Finset.univ.filter fun a : Fin n → Fin 10 → Fin m => ∀ x ∈ S, ∀ j : Fin 10, a x j ∈ T
  have hBad_sub : Bad ⊆
      ((Finset.range (n / 2 + 1)).filter (fun k => 2 ≤ k)).biUnion badK := by
    intro a ha
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨S, h2S, himg_lt⟩
    let img := (S.product (Finset.univ : Finset (Fin 10))).image (fun z => a z.1 z.2)
    have hS_ge2 : 2 ≤ S.card := by
      by_contra hlt2
      have h1 : S.card = 0 ∨ S.card = 1 := by omega
      rcases h1 with h0 | h1
      · omega
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hpos : 0 < img.card := Finset.card_pos.mpr
          ⟨a x 0, Finset.mem_image.mpr ⟨(x, 0), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩⟩
        have hlt' : img.card < S.card := himg_lt
        omega
    have hkm : S.card - 1 ≤ (Finset.univ : Finset (Fin m)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]; omega
    have hexT : ∀ (r : ℕ) (U : Finset (Fin m)), U.card + r ≤ m →
        ∃ T : Finset (Fin m), U ⊆ T ∧ T.card = U.card + r := by
      intro r
      induction r with
      | zero => intro U _; exact ⟨U, Finset.Subset.refl _, rfl⟩
      | succ r ih =>
        intro U hUr
        have hne_diff : ((Finset.univ : Finset (Fin m)) \ U).Nonempty := by
          apply Finset.card_pos.mp
          have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
          simp only [Finset.card_univ, Fintype.card_fin] at hadd
          omega
        obtain ⟨y, hy⟩ := hne_diff
        have hyU : y ∉ U := (Finset.mem_sdiff.mp hy).2
        have hcard_ins : (insert y U).card = U.card + 1 := Finset.card_insert_of_notMem hyU
        obtain ⟨T, hsubT, hTcard⟩ := ih (insert y U) (by omega)
        exact ⟨T, Finset.Subset.trans (Finset.subset_insert y U) hsubT, by omega⟩
    have himg_le : img.card ≤ S.card - 1 := by
      have hlt' : img.card < S.card := himg_lt
      omega
    obtain ⟨T, himgT, hTcard'⟩ := hexT (S.card - 1 - img.card) img (by omega)
    have hTcard : T.card = S.card - 1 := by omega
    rw [Finset.mem_biUnion]
    refine ⟨S.card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hS_ge2⟩, ?_⟩
    simp only [badK, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨S, ⟨Finset.subset_univ _, rfl⟩, T, ⟨Finset.subset_univ _, hTcard⟩, ?_⟩
    intro x hx j
    exact himgT (Finset.mem_image.mpr ⟨(x, j), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩)
  have hbadK_card : ∀ k, 2 ≤ k → 2 * k ≤ n →
      (badK k).card ≤ n.choose k * m.choose (k - 1) * (k - 1) ^ (10 * k) * m ^ (10 * (n - k)) := by
    intro k hk2 h2k
    calc (badK k).card
        ≤ ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            ((Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin m))).biUnion fun T =>
              Finset.univ.filter fun a : Fin n → Fin 10 → Fin m => ∀ x ∈ S, ∀ j : Fin 10, a x j ∈ T).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            ∑ T ∈ Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin m)),
              (Finset.univ.filter fun a : Fin n → Fin 10 → Fin m => ∀ x ∈ S, ∀ j : Fin 10, a x j ∈ T).card :=
          Finset.sum_le_sum fun S _ => Finset.card_biUnion_le
      _ = ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            ∑ T ∈ Finset.powersetCard (k - 1) (Finset.univ : Finset (Fin m)),
              ((k - 1) ^ (10 * k) * m ^ (10 * (n - k))) := by
          refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T hT => ?_
          rw [card_bad_for_ST S T, (Finset.mem_powersetCard.mp hS).2, (Finset.mem_powersetCard.mp hT).2]
      _ = n.choose k * m.choose (k - 1) * (k - 1) ^ (10 * k) * m ^ (10 * (n - k)) := by
          simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
          ring
  have hBad_lt : Bad.card < All.card := by
    have hmul : 2 ^ n * Bad.card < 2 ^ n * All.card := by
      calc 2 ^ n * Bad.card
          ≤ 2 ^ n * (((Finset.range (n / 2 + 1)).filter (fun k => 2 ≤ k)).biUnion badK).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hBad_sub)
        _ ≤ 2 ^ n * ∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k => 2 ≤ k), (badK k).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k => 2 ≤ k), 2 ^ n * (badK k).card :=
            Finset.mul_sum ..
        _ ≤ ∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k => 2 ≤ k), 2 ^ (n - k) * m ^ (10 * n) := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [Finset.mem_filter, Finset.mem_range] at hk
            have hk2 : 2 ≤ k := hk.2
            have h2k : 2 * k ≤ n := by omega
            have hkb := hbadK_card k hk2 h2k
            have hkey := key_term_bound h4m hk2 h2k
            have h2split : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            have hmsplit : m ^ (10 * k) * m ^ (10 * (n - k)) = m ^ (10 * n) := by
              rw [← pow_add]; congr 1; omega
            calc 2 ^ n * (badK k).card
                ≤ 2 ^ n * (n.choose k * m.choose (k - 1) * (k - 1) ^ (10 * k) * m ^ (10 * (n - k))) :=
                  Nat.mul_le_mul_left _ hkb
              _ = 2 ^ (n - k) * (2 ^ k * (n.choose k * m.choose (k - 1) * (k - 1) ^ (10 * k))) *
                    m ^ (10 * (n - k)) := by rw [h2split]; ring
              _ ≤ 2 ^ (n - k) * m ^ (10 * k) * m ^ (10 * (n - k)) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_of_lt hkey))
              _ = 2 ^ (n - k) * m ^ (10 * n) := by rw [mul_assoc, hmsplit]
        _ = (∑ k ∈ (Finset.range (n / 2 + 1)).filter (fun k => 2 ≤ k), 2 ^ (n - k)) * m ^ (10 * n) :=
            (Finset.sum_mul ..).symm
        _ < 2 ^ n * m ^ (10 * n) :=
            Nat.mul_lt_mul_of_pos_right (sum_two_pow_sub_lt n) (pow_pos hm_pos (10 * n))
        _ = 2 ^ n * All.card := by rw [hAll]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hdiff_ne : (All \ Bad).Nonempty := by
    apply Finset.card_pos.mp
    have hsub : Bad ⊆ All := Finset.subset_univ _
    have hadd := Finset.card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨a, ha⟩ := hdiff_ne
  have ha_not_bad : a ∉ Bad := (Finset.mem_sdiff.mp ha).2
  refine ⟨a, fun S hS => ?_⟩
  by_contra hlt
  have hlt' : ((S.product (Finset.univ : Finset (Fin 10))).image (fun z => a z.1 z.2)).card < S.card := by
    convert lt_of_not_ge hlt
  exact ha_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, hS, hlt'⟩)

end PEqualNP.Outside.L_lib_25492_aux

theorem PEqualNP.Outside.L_lib_25492 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, let m := (3*n+3)/4
  ∃ a : Fin n → Fin 10 → Fin m, ∀ S : Finset (Fin n), 2*S.card ≤ n →
    S.card ≤ ((S.product (Finset.univ : Finset (Fin 10))).image
      (fun z => a z.1 z.2)).card :=
  PEqualNP.Outside.L_lib_25492_aux.solve
