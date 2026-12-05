import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25500_aux

open PEqualNP.UniformTemplate

private lemma dig_lt (n t a : ℕ) (hn : 0 < n) : dig n t a < n :=
  Nat.mod_lt _ hn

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

private lemma setDig_lt (n r t a v : ℕ) (ha1 : 1 ≤ a) (har : a ≤ r) (ht : t < n ^ r) (hv : v < n) :
    setDig n t a v < n ^ r := by
  have hn : 0 < n := by omega
  rw [setDig_eq n t a v ha1]
  have hpow : n ^ a = n ^ (a - 1) * n := pow_eq_pred_mul n a ha1
  have hpa_pos : 0 < n ^ a := Nat.pow_pos hn
  have hpam1_pos : 0 < n ^ (a - 1) := Nat.pow_pos hn
  have hmod : t % n ^ (a - 1) < n ^ (a - 1) := Nat.mod_lt t hpam1_pos
  have hlow : t % n ^ (a - 1) + v * n ^ (a - 1) < n ^ a := by
    have hv1 : (v + 1) * n ^ (a - 1) ≤ n * n ^ (a - 1) := Nat.mul_le_mul_right _ (by omega)
    have hmul : (v + 1) * n ^ (a - 1) = v * n ^ (a - 1) + n ^ (a - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    have hcomm : n * n ^ (a - 1) = n ^ a := by rw [hpow, Nat.mul_comm]
    omega
  have hsplit : n ^ a * n ^ (r - a) = n ^ r := by
    rw [← Nat.pow_add, Nat.add_sub_of_le har]
  have hdiv : t / n ^ a < n ^ (r - a) := by
    rw [Nat.div_lt_iff_lt_mul hpa_pos]
    rw [Nat.mul_comm, hsplit]
    exact ht
  have hhi : (t / n ^ a + 1) * n ^ a ≤ n ^ (r - a) * n ^ a :=
    Nat.mul_le_mul_right _ (by omega)
  have hhi2 : (t / n ^ a + 1) * n ^ a = (t / n ^ a) * n ^ a + n ^ a := by
    rw [Nat.add_mul, Nat.one_mul]
  have hcomm2 : n ^ (r - a) * n ^ a = n ^ r := by rw [Nat.mul_comm, hsplit]
  omega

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
  · -- a < b, so a ≤ b - 1
    have hpow : n ^ (b - 1) = n ^ a * n ^ (b - 1 - a) := by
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
  · -- b < a, so b ≤ a - 1
    apply dig_eq_of_mod_pow n _ _ b hb hn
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

private def mkTuple (r : ℕ) (col : ℕ → ℕ) (n s : ℕ) : ℕ :=
  match r with
  | 0 => 0
  | r' + 1 => mkTuple r' col n s + col (dig n s (r' + 1)) * 3 ^ r'

private lemma mkTuple_lt (col : ℕ → ℕ) (hcol : ∀ u, col u < 3) (n s : ℕ) :
    ∀ r, mkTuple r col n s < 3 ^ r
  | 0 => by simp [mkTuple]
  | r + 1 => by
    have ih := mkTuple_lt col hcol n s r
    have hc := hcol (dig n s (r + 1))
    have h1 : col (dig n s (r + 1)) * 3 ^ r ≤ 2 * 3 ^ r := Nat.mul_le_mul_right _ (by omega)
    simp only [mkTuple, Nat.pow_succ]
    omega

private lemma dig_mkTuple (col : ℕ → ℕ) (hcol : ∀ u, col u < 3) (n s : ℕ) :
    ∀ r a, 1 ≤ a → a ≤ r → dig 3 (mkTuple r col n s) a = col (dig n s a)
  | 0, a, ha1, har => by omega
  | r + 1, a, ha1, har => by
    by_cases hlast : a = r + 1
    · subst hlast
      simp only [mkTuple, dig, Nat.add_sub_cancel]
      have ih := mkTuple_lt col hcol n s r
      have hpos : 0 < 3 ^ r := Nat.pow_pos (by decide : 0 < 3)
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt ih, Nat.zero_add,
          Nat.mod_eq_of_lt (hcol _)]
    · have har' : a ≤ r := by omega
      have hmod : mkTuple (r + 1) col n s % 3 ^ a = mkTuple r col n s % 3 ^ a := by
        simp only [mkTuple]
        have hpow : 3 ^ r = 3 ^ (r - a) * 3 ^ a := by
          rw [← Nat.pow_add, Nat.sub_add_cancel har']
        rw [hpow, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
      rw [dig_eq_of_mod_pow 3 _ _ a ha1 (by decide) hmod]
      exact dig_mkTuple col hcol n s r a ha1 har'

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
  ∀ (r n m : ℕ), 1 ≤ n → PEqualNP.UniformTemplate.threeCol n m = true → Passes r n m := by
  intro Passes r n m hn h3
  unfold threeCol at h3
  rw [List.any_eq_true] at h3
  rcases h3 with ⟨colCode, hcolMem, hcolValid⟩
  let col : ℕ → ℕ := fun u => dig 3 colCode (u + 1)
  have hcol_lt : ∀ u, col u < 3 := fun u => dig_lt 3 colCode (u + 1) (by decide)
  have hcol_edge : ∀ u v, u < n → v < n → adj m u v = true → col u ≠ col v := by
    intro u v hu hv hadj
    rw [List.all_eq_true] at hcolValid
    have h1 := hcolValid u (List.mem_range.mpr hu)
    rw [List.all_eq_true] at h1
    have h2 := h1 v (List.mem_range.mpr hv)
    intro heq
    simp [col, hadj, heq] at h2
  let W : ℕ → ℕ → Prop := fun s c =>
    s < n ^ r ∧ c < 3 ^ r ∧ ∀ a, 1 ≤ a → a ≤ r → dig 3 c a = col (dig n s a)
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, mkTuple r col n 0, Nat.pow_pos (by omega), mkTuple_lt col hcol_lt n 0 r, ?_⟩
    intro a ha1 har
    exact dig_mkTuple col hcol_lt n 0 r a ha1 har
  · intro s c ⟨hs, hc, _⟩; exact ⟨hs, hc⟩
  · intro s c ⟨_, _, hmatch⟩ a b ha1 har hb1 hbr
    constructor
    · intro hEq
      rw [hmatch a ha1 har, hmatch b hb1 hbr, hEq]
    · intro hadj
      rw [hmatch a ha1 har, hmatch b hb1 hbr]
      exact hcol_edge _ _ (dig_lt n s a (by omega)) (dig_lt n s b (by omega)) hadj
  · intro s c ⟨hs, hc, hmatch⟩ a v ha1 har hv
    refine ⟨col v, hcol_lt v, setDig_lt n r s a v ha1 har hs hv,
      setDig_lt 3 r c a (col v) ha1 har hc (hcol_lt v), ?_⟩
    intro b hb1 hbr
    by_cases hba : b = a
    · subst hba
      rw [dig_setDig_same 3 c b (col v) hb1 (hcol_lt v), dig_setDig_same n s b v hb1 hv]
    · rw [dig_setDig_ne 3 c a b (col v) ha1 hb1 (Ne.symm hba) (hcol_lt v),
          dig_setDig_ne n s a b v ha1 hb1 (Ne.symm hba) hv]
      exact hmatch b hb1 hbr

end PEqualNP.Outside.L_lib_25500_aux

theorem PEqualNP.Outside.L_lib_25500 : let Passes : ℕ → ℕ → ℕ → Prop := fun r n m =>
    ∃ W : ℕ → ℕ → Prop,
      (∃ s c : ℕ, W s c) ∧
      (∀ s c : ℕ, W s c → s < n ^ r ∧ c < 3 ^ r) ∧
      (∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
      (∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
        ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
  ∀ (r n m : ℕ), 1 ≤ n → PEqualNP.UniformTemplate.threeCol n m = true → Passes r n m :=
  PEqualNP.Outside.L_lib_25500_aux.solve
