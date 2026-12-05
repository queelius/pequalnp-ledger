import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25501_aux

open PEqualNP.UniformTemplate

private lemma pow_eq_pred_mul (n a : ℕ) (ha : 1 ≤ a) : n ^ a = n ^ (a - 1) * n := by
  have h : n ^ ((a - 1) + 1) = n ^ (a - 1) * n := Nat.pow_succ n (a - 1)
  rwa [Nat.sub_add_cancel ha] at h

private lemma dig_decomp (n t a : ℕ) (ha : 1 ≤ a) :
    t = t % n ^ (a - 1) + dig n t a * n ^ (a - 1) + (t / n ^ a) * n ^ a := by
  have hpow : n ^ a = n ^ (a - 1) * n := pow_eq_pred_mul n a ha
  have h1 : t = t % n ^ (a - 1) + n ^ (a - 1) * (t / n ^ (a - 1)) :=
    (Nat.mod_add_div t (n ^ (a - 1))).symm
  have h2 : t / n ^ (a - 1) = (t / n ^ (a - 1)) % n + n * ((t / n ^ (a - 1)) / n) :=
    (Nat.mod_add_div (t / n ^ (a - 1)) n).symm
  have h3 : (t / n ^ (a - 1)) / n = t / n ^ a := by
    rw [Nat.div_div_eq_div_mul, ← hpow]
  rw [h3] at h2
  have h4 : n ^ (a - 1) * (t / n ^ (a - 1)) =
      dig n t a * n ^ (a - 1) + (t / n ^ a) * n ^ a := by
    rw [h2, dig, Nat.mul_add, hpow]
    have hm1 : n ^ (a - 1) * ((t / n ^ (a - 1)) % n) = ((t / n ^ (a - 1)) % n) * n ^ (a - 1) :=
      Nat.mul_comm _ _
    have hm2 : n ^ (a - 1) * (n * (t / (n ^ (a - 1) * n))) =
        (t / (n ^ (a - 1) * n)) * (n ^ (a - 1) * n) := by
      rw [← Nat.mul_assoc, Nat.mul_comm]
    rw [hm1, hm2]
  calc t = t % n ^ (a - 1) + n ^ (a - 1) * (t / n ^ (a - 1)) := h1
    _ = t % n ^ (a - 1) + (dig n t a * n ^ (a - 1) + (t / n ^ a) * n ^ a) := by rw [h4]
    _ = t % n ^ (a - 1) + dig n t a * n ^ (a - 1) + (t / n ^ a) * n ^ a := (Nat.add_assoc ..).symm

private lemma setDig_eq (n t a v : ℕ) (ha : 1 ≤ a) :
    setDig n t a v = t % n ^ (a - 1) + v * n ^ (a - 1) + (t / n ^ a) * n ^ a := by
  unfold setDig
  have hd := dig_decomp n t a ha
  have hsub : t - dig n t a * n ^ (a - 1) = t % n ^ (a - 1) + (t / n ^ a) * n ^ a := by
    apply Nat.sub_eq_of_eq_add
    calc t = t % n ^ (a - 1) + dig n t a * n ^ (a - 1) + (t / n ^ a) * n ^ a := hd
      _ = t % n ^ (a - 1) + (t / n ^ a) * n ^ a + dig n t a * n ^ (a - 1) := by ac_rfl
  rw [hsub]; ac_rfl

private lemma dig_setDig_same (n t a v : ℕ) (ha : 1 ≤ a) (hv : v < n) :
    dig n (setDig n t a v) a = v := by
  have hn : 0 < n := by omega
  rw [dig, setDig_eq n t a v ha]
  have hpow : n ^ a = n ^ (a - 1) * n := pow_eq_pred_mul n a ha
  have hpam1_pos : 0 < n ^ (a - 1) := Nat.pow_pos hn
  have hre : t % n ^ (a - 1) + v * n ^ (a - 1) + (t / n ^ a) * n ^ a =
      t % n ^ (a - 1) + (v + (t / n ^ a) * n) * n ^ (a - 1) := by
    rw [hpow, Nat.add_mul, Nat.add_assoc]
    congr 1; congr 1
    rw [Nat.mul_assoc, Nat.mul_comm n (n ^ (a - 1)), ← Nat.mul_assoc]
  rw [hre, Nat.add_mul_div_right _ _ hpam1_pos, Nat.div_eq_of_lt (Nat.mod_lt t hpam1_pos),
      Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

private lemma dig_eq_of_mod_pow (n x y b : ℕ) (hb : 1 ≤ b) (hn : 0 < n)
    (hmod : x % n ^ b = y % n ^ b) : dig n x b = dig n y b := by
  have haux : ∀ z : ℕ, dig n z b = (z % n ^ b) / n ^ (b - 1) := by
    intro z
    have hpow : n ^ b = n ^ (b - 1) * n := pow_eq_pred_mul n b hb
    have hdiv : z = z % n ^ b + (z / n ^ b) * n ^ b := by
      rw [Nat.mul_comm]; exact (Nat.mod_add_div z (n ^ b)).symm
    have hpbm1 : 0 < n ^ (b - 1) := Nat.pow_pos hn
    have hlt : (z % n ^ b) / n ^ (b - 1) < n := by
      rw [Nat.div_lt_iff_lt_mul hpbm1, Nat.mul_comm, ← hpow]
      exact Nat.mod_lt z (Nat.pow_pos hn)
    have h1 : z / n ^ (b - 1) = (z % n ^ b) / n ^ (b - 1) + (z / n ^ b) * n := by
      conv_lhs => rw [hdiv]
      have hre : (z / n ^ b) * n ^ b = ((z / n ^ b) * n) * n ^ (b - 1) := by
        rw [hpow, Nat.mul_assoc, Nat.mul_comm (n ^ (b - 1)) n, ← Nat.mul_assoc]
      rw [hre, Nat.add_mul_div_right _ _ hpbm1]
    rw [dig, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  rw [haux x, haux y, hmod]

private lemma dig_setDig_ne (n t a b v : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hne : a ≠ b) (hv : v < n) :
    dig n (setDig n t a v) b = dig n t b := by
  have hn : 0 < n := by omega
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : n ^ (b - 1) = n ^ a * n ^ (b - 1 - a) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hdiv_eq : setDig n t a v / n ^ a = t / n ^ a := by
      rw [setDig_eq n t a v ha]
      have hpa : n ^ a = n ^ (a - 1) * n := pow_eq_pred_mul n a ha
      have hpam1_pos : 0 < n ^ (a - 1) := Nat.pow_pos hn
      have hmod : t % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt t hpam1_pos
      have hlow : t % n ^ (a - 1) + v * n ^ (a - 1) < n ^ a := by
        have hv1 : (v + 1) * n ^ (a - 1) ≤ n * n ^ (a - 1) := Nat.mul_le_mul_right _ (by omega)
        have hmul : (v + 1) * n ^ (a - 1) = v * n ^ (a - 1) + n ^ (a - 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        have hcomm : n * n ^ (a - 1) = n ^ a := by rw [hpa, Nat.mul_comm]
        omega
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hn), Nat.div_eq_of_lt hlow, Nat.zero_add]
    rw [dig, dig, hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_eq]
  · apply dig_eq_of_mod_pow n _ _ b hb hn
    rw [setDig_eq n t a v ha]
    have h1 : n ^ (a - 1) = n ^ (a - 1 - b) * n ^ b := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have h2 : n ^ a = n ^ (a - b) * n ^ b := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hre : t % n ^ (a - 1) + v * n ^ (a - 1) + (t / n ^ a) * n ^ a =
        t % n ^ (a - 1) + (v * n ^ (a - 1 - b) + (t / n ^ a) * n ^ (a - b)) * n ^ b := by
      rw [h1, h2, Nat.add_mul, Nat.add_assoc, Nat.mul_assoc, Nat.mul_assoc]
    rw [hre, Nat.add_mul_mod_self_right]
    have hdvd : n ^ b ∣ n ^ (a - 1) := ⟨n ^ (a - 1 - b), by rw [h1, Nat.mul_comm]⟩
    exact Nat.mod_mod_of_dvd t hdvd

private lemma dig_mod_pow (n t r a : ℕ) (ha1 : 1 ≤ a) (har : a ≤ r) (hn : 0 < n) :
    dig n (t % n ^ r) a = dig n t a := by
  apply dig_eq_of_mod_pow n _ _ a ha1 hn
  have hdvd : n ^ a ∣ n ^ r := ⟨n ^ (r - a), by rw [← Nat.pow_add, Nat.add_sub_of_le har]⟩
  exact Nat.mod_mod_of_dvd t hdvd

private lemma place_pebbles {r n : ℕ} {W : ℕ → ℕ → Prop}
    (hne : ∃ s c : ℕ, W s c)
    (hmove : ∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
      ∃ k : ℕ, k < 3 ∧ W (setDig n s a v) (setDig 3 c a k))
    (hnr : n ≤ r) :
    ∀ k, k ≤ n → ∃ s c : ℕ, W s c ∧ ∀ u, u < k → dig n s (u + 1) = u
  | 0, _ => by
    rcases hne with ⟨s, c, hW⟩
    exact ⟨s, c, hW, fun u hu => by omega⟩
  | k + 1, hk => by
    obtain ⟨s, c, hW, hdig⟩ := place_pebbles hne hmove hnr k (by omega)
    obtain ⟨colk, _, hW'⟩ := hmove s c hW (k + 1) k (by omega) (by omega) (by omega)
    refine ⟨setDig n s (k + 1) k, setDig 3 c (k + 1) colk, hW', fun u hu => ?_⟩
    by_cases huk : u = k
    · subst huk
      exact dig_setDig_same n s (u + 1) u (by omega) (by omega)
    · rw [dig_setDig_ne n s (k + 1) (u + 1) k (by omega) (by omega) (by omega) (by omega)]
      exact hdig u (by omega)

private lemma solve :
  let Passes : ℕ → ℕ → ℕ → Prop := fun r n m =>
    ∃ W : ℕ → ℕ → Prop,
      (∃ s c : ℕ, W s c) ∧
      (∀ s c : ℕ, W s c → s < n ^ r ∧ c < 3 ^ r) ∧
      (∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
      (∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
        ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
  ∀ (r n m : ℕ), n ≤ r → Passes r n m → PEqualNP.UniformTemplate.threeCol n m = true := by
  intro Passes r n m hnr ⟨W, hne, _, hok, hmove⟩
  obtain ⟨s, c, hW, hdig⟩ := place_pebbles hne hmove hnr n (le_refl n)
  unfold threeCol
  rw [List.any_eq_true]
  refine ⟨c % 3 ^ n, List.mem_range.mpr (Nat.mod_lt c (Nat.pow_pos (by decide))), ?_⟩
  rw [List.all_eq_true]
  intro u hu
  rw [List.mem_range] at hu
  rw [List.all_eq_true]
  intro v hv
  rw [List.mem_range] at hv
  rw [dig_mod_pow 3 c n (u + 1) (by omega) (by omega) (by decide),
      dig_mod_pow 3 c n (v + 1) (by omega) (by omega) (by decide)]
  cases hadj : adj m u v with
  | false => simp
  | true =>
    have hne_col : dig 3 c (u + 1) ≠ dig 3 c (v + 1) := by
      have := (hok s c hW (u + 1) (v + 1) (by omega) (by omega) (by omega) (by omega)).2
      rw [hdig u hu, hdig v hv] at this
      exact this hadj
    simp [hne_col]

end PEqualNP.Outside.L_lib_25501_aux

theorem PEqualNP.Outside.L_lib_25501 : let Passes : ℕ → ℕ → ℕ → Prop := fun r n m =>
    ∃ W : ℕ → ℕ → Prop,
      (∃ s c : ℕ, W s c) ∧
      (∀ s c : ℕ, W s c → s < n ^ r ∧ c < 3 ^ r) ∧
      (∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
      (∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
        ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
  ∀ (r n m : ℕ), n ≤ r → Passes r n m → PEqualNP.UniformTemplate.threeCol n m = true :=
  PEqualNP.Outside.L_lib_25501_aux.solve
