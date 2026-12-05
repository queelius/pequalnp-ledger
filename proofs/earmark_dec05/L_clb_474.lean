import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_474_aux

private lemma pow_succ_ge (d : ℕ) : ∀ n : ℕ, 1 ≤ n → d ^ n + n * d ^ (n - 1) ≤ (d + 1) ^ n
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := pow_succ_ge d (n + 1) (by omega)
    have h1 : (d ^ (n + 1) + (n + 1) * d ^ n) * (d + 1) ≤ (d + 1) ^ (n + 1) * (d + 1) :=
      Nat.mul_le_mul_right (d + 1) ih
    have h2 : (d + 1) ^ (n + 2) = (d + 1) ^ (n + 1) * (d + 1) := Nat.pow_succ (d + 1) (n + 1)
    have h3 : d ^ (n + 2) + (n + 2) * d ^ (n + 1) ≤ (d ^ (n + 1) + (n + 1) * d ^ n) * (d + 1) := by
      have hp : d ^ (n + 2) = d ^ (n + 1) * d := Nat.pow_succ d (n + 1)
      have hq : d ^ (n + 1) = d ^ n * d := Nat.pow_succ d n
      have hmul : (d ^ (n + 1) + (n + 1) * d ^ n) * (d + 1) =
          d ^ (n + 2) + (n + 2) * d ^ (n + 1) + (n + 1) * d ^ n := by
        rw [hp, hq]; ring
      omega
    simpa [h2] using le_trans h3 h1

private lemma two_mul_pred_pow_le (c : ℕ) (hc : 2 ≤ c) : 2 * (c - 1) ^ c ≤ c ^ c := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  have hd : 1 ≤ d := by omega
  have h := pow_succ_ge d (d + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h
  have h1 : 2 * d ^ (d + 1) ≤ d ^ (d + 1) + (d + 1) * d ^ d := by
    have hp : d ^ (d + 1) = d ^ d * d := Nat.pow_succ d d
    have heq : d ^ (d + 1) + (d + 1) * d ^ d = 2 * d ^ (d + 1) + d ^ d := by
      rw [hp]; ring
    omega
  exact le_trans h1 h

private lemma choose_le_pow (q : ℕ) : ∀ k : ℕ, q.choose k ≤ q ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := choose_le_pow q k
    have hrec : q.choose (k + 1) * (k + 1) = q.choose k * (q - k) := Nat.choose_succ_right_eq q k
    have h1 : q.choose k * (q - k) ≤ q ^ k * q := Nat.mul_le_mul ih (Nat.sub_le q k)
    have h2 : q ^ (k + 1) = q ^ k * q := Nat.pow_succ q k
    have h3 : q.choose (k + 1) ≤ q.choose (k + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega

private lemma solve : ∀ q q' k c : ℕ, 1 ≤ c →
    2 * c * (k * (Nat.log 2 (q * q') + 1) + 3) ≤ k * (k - 1) →
    8 * (q.choose k * q' ^ k * (c - 1) ^ (k * (k - 1) / 2)) < c ^ (k * (k - 1) / 2) := by
  intro q q' k c hc hcond
  set M := k * (Nat.log 2 (q * q') + 1) + 3
  set E := k * (k - 1) / 2
  have heven : 2 * E = k * (k - 1) := by
    have h2 : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t - 1), by ring⟩
      · exact ⟨(2 * t + 1) * t, by
          have : 2 * t + 1 - 1 = 2 * t := by omega
          rw [this]; ring⟩
    exact Nat.mul_div_cancel' h2
  have hcM : c * M ≤ E := by
    have h2cM : 2 * (c * M) ≤ 2 * E := by
      rw [heven, ← mul_assoc]
      exact hcond
    omega
  have hM3 : 3 ≤ M := by omega
  have hE3 : 3 ≤ E := by nlinarith
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    subst hk'
    simp only [Nat.zero_mul] at heven
    omega
  by_cases hc1 : c = 1
  · subst hc1
    have hpow : (1 - 1) ^ E = 0 := by
      simp only [Nat.sub_self]
      exact zero_pow (by omega)
    rw [hpow]
    simp
  have hc2 : 2 ≤ c := by omega
  by_cases hqq : q * q' = 0
  · have hzero : q.choose k * q' ^ k = 0 := by
      rcases Nat.mul_eq_zero.mp hqq with rfl | rfl
      · have : (0 : ℕ).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [this]
      · simp [zero_pow (by omega : k ≠ 0)]
    rw [hzero]
    simp only [Nat.zero_mul, Nat.mul_zero]
    exact Nat.pow_pos (by omega : 0 < c)
  have hqq_pos : 0 < q * q' := Nat.pos_of_ne_zero hqq
  have hlog : q * q' < 2 ^ (Nat.log 2 (q * q') + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (q * q')
  have hpow_lt : (q * q') ^ k < (2 ^ (Nat.log 2 (q * q') + 1)) ^ k :=
    Nat.pow_lt_pow_left hlog (by omega)
  have hpow_eq : (2 ^ (Nat.log 2 (q * q') + 1)) ^ k = 2 ^ (k * (Nat.log 2 (q * q') + 1)) := by
    rw [← pow_mul, Nat.mul_comm]
  have hcoef_le : q.choose k * q' ^ k ≤ (q * q') ^ k := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right (q' ^ k) (choose_le_pow q k)
  have hcoef_lt : 8 * (q.choose k * q' ^ k) < 2 ^ M := by
    have h1 : 8 * (q.choose k * q' ^ k) < 8 * 2 ^ (k * (Nat.log 2 (q * q') + 1)) := by
      have : q.choose k * q' ^ k < 2 ^ (k * (Nat.log 2 (q * q') + 1)) := by
        calc q.choose k * q' ^ k ≤ (q * q') ^ k := hcoef_le
          _ < (2 ^ (Nat.log 2 (q * q') + 1)) ^ k := hpow_lt
          _ = 2 ^ (k * (Nat.log 2 (q * q') + 1)) := hpow_eq
      omega
    have h2 : 2 ^ M = 8 * 2 ^ (k * (Nat.log 2 (q * q') + 1)) := by
      change 2 ^ (k * (Nat.log 2 (q * q') + 1) + 3) = 8 * 2 ^ (k * (Nat.log 2 (q * q') + 1))
      rw [pow_add]
      norm_num
      ring
    omega
  have hbase : 2 * (c - 1) ^ c ≤ c ^ c := two_mul_pred_pow_le c hc2
  have hbaseM : 2 ^ M * (c - 1) ^ (c * M) ≤ c ^ (c * M) := by
    have h1 : (2 * (c - 1) ^ c) ^ M ≤ (c ^ c) ^ M := Nat.pow_le_pow_left hbase M
    rw [mul_pow, ← pow_mul, ← pow_mul] at h1
    exact h1
  have hrem : (c - 1) ^ (E - c * M) ≤ c ^ (E - c * M) :=
    Nat.pow_le_pow_left (by omega) (E - c * M)
  have hcomb : 2 ^ M * (c - 1) ^ E ≤ c ^ E := by
    have h1 : 2 ^ M * (c - 1) ^ (c * M) * (c - 1) ^ (E - c * M) ≤
        c ^ (c * M) * c ^ (E - c * M) := Nat.mul_le_mul hbaseM hrem
    have hsplit : c * M + (E - c * M) = E := Nat.add_sub_of_le hcM
    rw [mul_assoc, ← pow_add, ← pow_add, hsplit] at h1
    exact h1
  have hcm1_pos : 0 < (c - 1) ^ E := Nat.pow_pos (by omega : 0 < c - 1)
  have hstrict : 8 * (q.choose k * q' ^ k) * (c - 1) ^ E < 2 ^ M * (c - 1) ^ E :=
    Nat.mul_lt_mul_of_pos_right hcoef_lt hcm1_pos
  calc 8 * (q.choose k * q' ^ k * (c - 1) ^ E)
      = 8 * (q.choose k * q' ^ k) * (c - 1) ^ E := by ring
    _ < 2 ^ M * (c - 1) ^ E := hstrict
    _ ≤ c ^ E := hcomb

end PEqualNP.Outside.L_clb_474_aux

theorem PEqualNP.Outside.L_clb_474 : ∀ q q' k c : ℕ, 1 ≤ c →
  2 * c * (k * (Nat.log 2 (q * q') + 1) + 3) ≤ k * (k - 1) →
  8 * (q.choose k * q' ^ k * (c - 1) ^ (k * (k - 1) / 2)) < c ^ (k * (k - 1) / 2) :=
  PEqualNP.Outside.L_clb_474_aux.solve
