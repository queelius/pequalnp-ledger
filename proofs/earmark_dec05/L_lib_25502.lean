import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25502_aux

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
    rw [Nat.div_lt_iff_lt_mul hpa_pos, Nat.mul_comm, hsplit]
    exact ht
  have hhi : (t / n ^ a + 1) * n ^ a ≤ n ^ (r - a) * n ^ a :=
    Nat.mul_le_mul_right _ (by omega)
  have hhi2 : (t / n ^ a + 1) * n ^ a = (t / n ^ a) * n ^ a + n ^ a := by
    rw [Nat.add_mul, Nat.one_mul]
  have hcomm2 : n ^ (r - a) * n ^ a = n ^ r := by rw [Nat.mul_comm, hsplit]
  omega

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

private lemma dig_mod_pow (n t r a : ℕ) (ha1 : 1 ≤ a) (har : a ≤ r) (hn : 0 < n) :
    dig n (t % n ^ r) a = dig n t a := by
  apply dig_eq_of_mod_pow n _ _ a ha1 hn
  have hdvd : n ^ a ∣ n ^ r := ⟨n ^ (r - a), by rw [← Nat.pow_add, Nat.add_sub_of_le har]⟩
  exact Nat.mod_mod_of_dvd t hdvd

private lemma setDig_mod_pow (n t r a v : ℕ) (ha1 : 1 ≤ a) (har : a ≤ r) (hv : v < n) :
    setDig n t a v % n ^ r = setDig n (t % n ^ r) a v := by
  have hn : 0 < n := by omega
  have hpr : 0 < n ^ r := Nat.pow_pos hn
  have hpa : 0 < n ^ a := Nat.pow_pos hn
  have hsplit : n ^ r = n ^ (r - a) * n ^ a := by
    rw [← Nat.pow_add, Nat.sub_add_cancel har]
  have hdvd1 : n ^ (a - 1) ∣ n ^ r :=
    ⟨n ^ (r - (a - 1)), by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]⟩
  have hmod1 : (t % n ^ r) % n ^ (a - 1) = t % n ^ (a - 1) := Nat.mod_mod_of_dvd t hdvd1
  have hdiv : t / n ^ a = (t % n ^ r) / n ^ a + (t / n ^ r) * n ^ (r - a) := by
    have hdecomp : t = t % n ^ r + (t / n ^ r) * n ^ r := by
      rw [Nat.mul_comm]; exact (Nat.mod_add_div t (n ^ r)).symm
    conv_lhs => rw [hdecomp]
    rw [hsplit, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ hpa]
  have heq : setDig n t a v = setDig n (t % n ^ r) a v + (t / n ^ r) * n ^ r := by
    rw [setDig_eq n t a v ha1, setDig_eq n (t % n ^ r) a v ha1, hmod1, hdiv, Nat.add_mul,
        Nat.mul_assoc, ← hsplit]
    ac_rfl
  have hlt : setDig n (t % n ^ r) a v < n ^ r :=
    setDig_lt n r (t % n ^ r) a v ha1 har (Nat.mod_lt t hpr) hv
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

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
  ∀ (r n m : ℕ), Passes (r + 1) n m → Passes r n m := by
  intro Passes r n m ⟨W, ⟨s0, c0, hW0⟩, hbd, hok, hmove⟩
  have hs0 : s0 < n ^ (r + 1) := (hbd s0 c0 hW0).1
  have hn : 0 < n := by
    by_contra hn0
    have hn' : n = 0 := by omega
    subst hn'
    simp at hs0
  let W' : ℕ → ℕ → Prop := fun s c =>
    s < n ^ r ∧ c < 3 ^ r ∧ ∃ s' c', W s' c' ∧ s' % n ^ r = s ∧ c' % 3 ^ r = c
  refine ⟨W', ?_, ?_, ?_, ?_⟩
  · exact ⟨s0 % n ^ r, c0 % 3 ^ r, Nat.mod_lt _ (Nat.pow_pos hn),
      Nat.mod_lt _ (Nat.pow_pos (by decide)), s0, c0, hW0, rfl, rfl⟩
  · intro s c ⟨hs, hc, _⟩; exact ⟨hs, hc⟩
  · intro s c ⟨_, _, s', c', hW', hs', hc'⟩ a b ha1 har hb1 hbr
    subst hs' hc'
    rw [dig_mod_pow n s' r a ha1 har hn, dig_mod_pow n s' r b hb1 hbr hn,
        dig_mod_pow 3 c' r a ha1 har (by decide), dig_mod_pow 3 c' r b hb1 hbr (by decide)]
    exact hok s' c' hW' a b ha1 (by omega) hb1 (by omega)
  · intro s c ⟨hs, hc, s', c', hW', hs', hc'⟩ a v ha1 har hv
    obtain ⟨k, hk, hWk⟩ := hmove s' c' hW' a v ha1 (by omega) hv
    refine ⟨k, hk, setDig_lt n r s a v ha1 har hs hv,
      setDig_lt 3 r c a k ha1 har hc hk,
      setDig n s' a v, setDig 3 c' a k, hWk, ?_, ?_⟩
    · rw [setDig_mod_pow n s' r a v ha1 har hv, hs']
    · rw [setDig_mod_pow 3 c' r a k ha1 har hk, hc']

end PEqualNP.Outside.L_lib_25502_aux

theorem PEqualNP.Outside.L_lib_25502 : let Passes : ℕ → ℕ → ℕ → Prop := fun r n m =>
    ∃ W : ℕ → ℕ → Prop,
      (∃ s c : ℕ, W s c) ∧
      (∀ s c : ℕ, W s c → s < n ^ r ∧ c < 3 ^ r) ∧
      (∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
      (∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
        ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
  ∀ (r n m : ℕ), Passes (r + 1) n m → Passes r n m :=
  PEqualNP.Outside.L_lib_25502_aux.solve
