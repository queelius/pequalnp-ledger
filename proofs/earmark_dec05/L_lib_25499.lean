import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25499_aux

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
  ∀ (r n m : ℕ), 4 ≤ r →
    (∃ x : Fin 4 → ℕ, (∀ i, x i < n) ∧ ∀ i j, i ≠ j → PEqualNP.UniformTemplate.adj m (x i) (x j) = true) →
    ¬ Passes r n m := by
  intro Passes r n m hr ⟨x, hxlt, hxadj⟩ ⟨W, ⟨s0, c0, hW0⟩, _, hok, hmove⟩
  obtain ⟨k1, _, hW1⟩ := hmove s0 c0 hW0 1 (x 0) (by omega) (by omega) (hxlt 0)
  set s1 := setDig n s0 1 (x 0)
  set c1 := setDig 3 c0 1 k1
  obtain ⟨k2, _, hW2⟩ := hmove s1 c1 hW1 2 (x 1) (by omega) (by omega) (hxlt 1)
  set s2 := setDig n s1 2 (x 1)
  set c2 := setDig 3 c1 2 k2
  obtain ⟨k3, _, hW3⟩ := hmove s2 c2 hW2 3 (x 2) (by omega) (by omega) (hxlt 2)
  set s3 := setDig n s2 3 (x 2)
  set c3 := setDig 3 c2 3 k3
  obtain ⟨k4, _, hW4⟩ := hmove s3 c3 hW3 4 (x 3) (by omega) (by omega) (hxlt 3)
  set s4 := setDig n s3 4 (x 3)
  set c4 := setDig 3 c3 4 k4
  have hd1 : dig n s4 1 = x 0 := by
    rw [show s4 = setDig n s3 4 (x 3) from rfl,
        dig_setDig_ne n s3 4 1 (x 3) (by omega) (by omega) (by omega) (hxlt 3),
        show s3 = setDig n s2 3 (x 2) from rfl,
        dig_setDig_ne n s2 3 1 (x 2) (by omega) (by omega) (by omega) (hxlt 2),
        show s2 = setDig n s1 2 (x 1) from rfl,
        dig_setDig_ne n s1 2 1 (x 1) (by omega) (by omega) (by omega) (hxlt 1),
        show s1 = setDig n s0 1 (x 0) from rfl,
        dig_setDig_same n s0 1 (x 0) (by omega) (hxlt 0)]
  have hd2 : dig n s4 2 = x 1 := by
    rw [show s4 = setDig n s3 4 (x 3) from rfl,
        dig_setDig_ne n s3 4 2 (x 3) (by omega) (by omega) (by omega) (hxlt 3),
        show s3 = setDig n s2 3 (x 2) from rfl,
        dig_setDig_ne n s2 3 2 (x 2) (by omega) (by omega) (by omega) (hxlt 2),
        show s2 = setDig n s1 2 (x 1) from rfl,
        dig_setDig_same n s1 2 (x 1) (by omega) (hxlt 1)]
  have hd3 : dig n s4 3 = x 2 := by
    rw [show s4 = setDig n s3 4 (x 3) from rfl,
        dig_setDig_ne n s3 4 3 (x 3) (by omega) (by omega) (by omega) (hxlt 3),
        show s3 = setDig n s2 3 (x 2) from rfl,
        dig_setDig_same n s2 3 (x 2) (by omega) (hxlt 2)]
  have hd4 : dig n s4 4 = x 3 := by
    rw [show s4 = setDig n s3 4 (x 3) from rfl,
        dig_setDig_same n s3 4 (x 3) (by omega) (hxlt 3)]
  let d1 := dig 3 c4 1
  let d2 := dig 3 c4 2
  let d3 := dig 3 c4 3
  let d4 := dig 3 c4 4
  have hlt1 : d1 < 3 := Nat.mod_lt _ (by decide)
  have hlt2 : d2 < 3 := Nat.mod_lt _ (by decide)
  have hlt3 : d3 < 3 := Nat.mod_lt _ (by decide)
  have hlt4 : d4 < 3 := Nat.mod_lt _ (by decide)
  have h12 : d1 ≠ d2 := (hok s4 c4 hW4 1 2 (by omega) (by omega) (by omega) (by omega)).2 (by
    rw [hd1, hd2]; exact hxadj 0 1 (by decide))
  have h13 : d1 ≠ d3 := (hok s4 c4 hW4 1 3 (by omega) (by omega) (by omega) (by omega)).2 (by
    rw [hd1, hd3]; exact hxadj 0 2 (by decide))
  have h14 : d1 ≠ d4 := (hok s4 c4 hW4 1 4 (by omega) (by omega) (by omega) (by omega)).2 (by
    rw [hd1, hd4]; exact hxadj 0 3 (by decide))
  have h23 : d2 ≠ d3 := (hok s4 c4 hW4 2 3 (by omega) (by omega) (by omega) (by omega)).2 (by
    rw [hd2, hd3]; exact hxadj 1 2 (by decide))
  have h24 : d2 ≠ d4 := (hok s4 c4 hW4 2 4 (by omega) (by omega) (by omega) (by omega)).2 (by
    rw [hd2, hd4]; exact hxadj 1 3 (by decide))
  have h34 : d3 ≠ d4 := (hok s4 c4 hW4 3 4 (by omega) (by omega) (by omega) (by omega)).2 (by
    rw [hd3, hd4]; exact hxadj 2 3 (by decide))
  omega

end PEqualNP.Outside.L_lib_25499_aux

theorem PEqualNP.Outside.L_lib_25499 : let Passes : ℕ → ℕ → ℕ → Prop := fun r n m =>
    ∃ W : ℕ → ℕ → Prop,
      (∃ s c : ℕ, W s c) ∧
      (∀ s c : ℕ, W s c → s < n ^ r ∧ c < 3 ^ r) ∧
      (∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
      (∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
        ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
  ∀ (r n m : ℕ), 4 ≤ r →
    (∃ x : Fin 4 → ℕ, (∀ i, x i < n) ∧ ∀ i j, i ≠ j → PEqualNP.UniformTemplate.adj m (x i) (x j) = true) →
    ¬ Passes r n m :=
  PEqualNP.Outside.L_lib_25499_aux.solve
