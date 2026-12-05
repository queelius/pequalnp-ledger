import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25516_aux

private def gm : ℕ := 34903520977275493

private lemma grotzsch_tf_fin11 :
    ∀ x y z : Fin 11,
      PEqualNP.UniformTemplate.adj gm x.val y.val = true →
      PEqualNP.UniformTemplate.adj gm y.val z.val = true →
      PEqualNP.UniformTemplate.adj gm x.val z.val = true → False := by
  decide

private lemma dig_lt {n s a : ℕ} (hn : 1 ≤ n) : PEqualNP.UniformTemplate.dig n s a < n :=
  Nat.mod_lt _ (by omega)

private lemma dig_setDig_same {n s a v : ℕ} (hn : 1 ≤ n) (hv : v < n) :
    PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n s a v) a = v := by
  unfold PEqualNP.UniformTemplate.setDig PEqualNP.UniformTemplate.dig
  set k := a - 1
  have hpow : 0 < n ^ k := Nat.pow_pos (by omega)
  have hdiv : s = (s / n ^ k) * n ^ k + s % n ^ k := (Nat.div_add_mod' s (n ^ k)).symm
  have hdiv2 : s / n ^ k = (s / n ^ k / n) * n + (s / n ^ k) % n := (Nat.div_add_mod' _ n).symm
  have hsub : s - ((s / n ^ k) % n) * n ^ k + v * n ^ k =
      n ^ k * ((s / n ^ k / n) * n + v) + s % n ^ k := by
    have h1 : s = ((s / n ^ k / n) * (n * n ^ k) + s % n ^ k) + ((s / n ^ k) % n) * n ^ k := by
      calc s = (s / n ^ k) * n ^ k + s % n ^ k := hdiv
        _ = ((s / n ^ k / n) * n + (s / n ^ k) % n) * n ^ k + s % n ^ k := by rw [← hdiv2]
        _ = ((s / n ^ k / n) * (n * n ^ k) + s % n ^ k) + ((s / n ^ k) % n) * n ^ k := by ring
    have hsub1 : s - ((s / n ^ k) % n) * n ^ k = (s / n ^ k / n) * (n * n ^ k) + s % n ^ k := by
      calc s - ((s / n ^ k) % n) * n ^ k
          = ((s / n ^ k / n) * (n * n ^ k) + s % n ^ k + ((s / n ^ k) % n) * n ^ k) -
              ((s / n ^ k) % n) * n ^ k := congrArg (· - ((s / n ^ k) % n) * n ^ k) h1
        _ = (s / n ^ k / n) * (n * n ^ k) + s % n ^ k := Nat.add_sub_cancel _ _
    rw [hsub1]
    ring
  rw [hsub, Nat.mul_add_div hpow, Nat.div_eq_of_lt (Nat.mod_lt _ hpow), add_zero]
  rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hv]

private lemma dig_setDig_ne {n s a b v : ℕ} (hn : 1 ≤ n) (hv : v < n)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) (hab : b ≠ a) :
    PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n s a v) b =
      PEqualNP.UniformTemplate.dig n s b := by
  unfold PEqualNP.UniformTemplate.setDig PEqualNP.UniformTemplate.dig
  set ka := a - 1
  set kb := b - 1
  have hkab : kb ≠ ka := by omega
  have hpowA : 0 < n ^ ka := Nat.pow_pos (by omega)
  have hpowB : 0 < n ^ kb := Nat.pow_pos (by omega)
  have hdiv : s = (s / n ^ ka) * n ^ ka + s % n ^ ka := (Nat.div_add_mod' s (n ^ ka)).symm
  have hdiv2 : s / n ^ ka = (s / n ^ ka / n) * n + (s / n ^ ka) % n := (Nat.div_add_mod' _ n).symm
  have hsub : s - ((s / n ^ ka) % n) * n ^ ka + v * n ^ ka =
      ((s / n ^ ka / n) * n + v) * n ^ ka + s % n ^ ka := by
    have h1 : s = ((s / n ^ ka / n) * (n * n ^ ka) + s % n ^ ka) + ((s / n ^ ka) % n) * n ^ ka := by
      calc s = (s / n ^ ka) * n ^ ka + s % n ^ ka := hdiv
        _ = ((s / n ^ ka / n) * n + (s / n ^ ka) % n) * n ^ ka + s % n ^ ka := by rw [← hdiv2]
        _ = ((s / n ^ ka / n) * (n * n ^ ka) + s % n ^ ka) + ((s / n ^ ka) % n) * n ^ ka := by ring
    have hsub1 : s - ((s / n ^ ka) % n) * n ^ ka = (s / n ^ ka / n) * (n * n ^ ka) + s % n ^ ka := by
      calc s - ((s / n ^ ka) % n) * n ^ ka
          = ((s / n ^ ka / n) * (n * n ^ ka) + s % n ^ ka + ((s / n ^ ka) % n) * n ^ ka) -
              ((s / n ^ ka) % n) * n ^ ka := congrArg (· - ((s / n ^ ka) % n) * n ^ ka) h1
        _ = (s / n ^ ka / n) * (n * n ^ ka) + s % n ^ ka := Nat.add_sub_cancel _ _
    rw [hsub1]
    ring
  rcases lt_or_gt_of_ne hkab with hlt | hgt
  · have hka_eq : ka = (kb + 1) + (ka - kb - 1) := by omega
    have hpow_fac : n ^ ka = n ^ kb * (n * n ^ (ka - kb - 1)) := by
      conv_lhs => rw [hka_eq]
      rw [pow_add, pow_succ]
      ring
    have h1 : s - ((s / n ^ ka) % n) * n ^ ka + v * n ^ ka =
        n ^ kb * (((s / n ^ ka / n) * n + v) * (n * n ^ (ka - kb - 1))) + s % n ^ ka := by
      rw [hsub, hpow_fac]; ring
    have h2 : s = n ^ kb * ((s / n ^ ka) * (n * n ^ (ka - kb - 1))) + s % n ^ ka := by
      calc s = (s / n ^ ka) * n ^ ka + s % n ^ ka := hdiv
        _ = (s / n ^ ka) * (n ^ kb * (n * n ^ (ka - kb - 1))) + s % n ^ ka := by rw [hpow_fac]
        _ = n ^ kb * ((s / n ^ ka) * (n * n ^ (ka - kb - 1))) + s % n ^ ka := by ring
    rw [h1, Nat.mul_add_div hpowB]
    conv_rhs => rw [h2, Nat.mul_add_div hpowB]
    have hm1 : (((s / n ^ ka / n) * n + v) * (n * n ^ (ka - kb - 1))) % n = 0 := by
      have : ((s / n ^ ka / n) * n + v) * (n * n ^ (ka - kb - 1)) =
          n * (((s / n ^ ka / n) * n + v) * n ^ (ka - kb - 1)) := by ring
      rw [this, Nat.mul_mod_right]
    have hm2 : ((s / n ^ ka) * (n * n ^ (ka - kb - 1))) % n = 0 := by
      have : (s / n ^ ka) * (n * n ^ (ka - kb - 1)) = n * ((s / n ^ ka) * n ^ (ka - kb - 1)) := by ring
      rw [this, Nat.mul_mod_right]
    rw [Nat.add_mod, hm1, zero_add, Nat.mod_mod]
    conv_rhs => rw [Nat.add_mod, hm2, zero_add, Nat.mod_mod]
  · have hkb_eq : kb = (ka + 1) + (kb - ka - 1) := by omega
    have hpow_fac : n ^ kb = (n * n ^ ka) * n ^ (kb - ka - 1) := by
      conv_lhs => rw [hkb_eq]
      rw [pow_add, pow_succ]
      ring
    have hrem1 : v * n ^ ka + s % n ^ ka < n * n ^ ka := by
      have hmlt : s % n ^ ka < n ^ ka := Nat.mod_lt _ hpowA
      have : v + 1 ≤ n := hv
      calc v * n ^ ka + s % n ^ ka < v * n ^ ka + n ^ ka := by omega
        _ = (v + 1) * n ^ ka := by ring
        _ ≤ n * n ^ ka := by gcongr
    have hd1 : (s - ((s / n ^ ka) % n) * n ^ ka + v * n ^ ka) / (n * n ^ ka) = s / n ^ ka / n := by
      rw [hsub]
      have : ((s / n ^ ka / n) * n + v) * n ^ ka + s % n ^ ka =
          (n * n ^ ka) * (s / n ^ ka / n) + (v * n ^ ka + s % n ^ ka) := by ring
      rw [this, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem1, add_zero]
    have hd2 : s / (n * n ^ ka) = s / n ^ ka / n := by
      rw [mul_comm, ← Nat.div_div_eq_div_mul]
    rw [hpow_fac, ← Nat.div_div_eq_div_mul, hd1, ← Nat.div_div_eq_div_mul, hd2]

private lemma adj_symm (m x y : ℕ) :
    PEqualNP.UniformTemplate.adj m x y = PEqualNP.UniformTemplate.adj m y x := by
  simp only [PEqualNP.UniformTemplate.adj, PEqualNP.UniformTemplate.pairIdx]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := fun hy => h hy.symm
    have hx : (x != y) = true := bne_iff_ne.mpr h
    have hy : (y != x) = true := bne_iff_ne.mpr h'
    simp [hx, hy, min_comm, max_comm]

private lemma e01 : PEqualNP.UniformTemplate.adj gm 0 1 = true := by decide
private lemma e12 : PEqualNP.UniformTemplate.adj gm 1 2 = true := by decide
private lemma e23 : PEqualNP.UniformTemplate.adj gm 2 3 = true := by decide
private lemma e34 : PEqualNP.UniformTemplate.adj gm 3 4 = true := by decide
private lemma e40 : PEqualNP.UniformTemplate.adj gm 4 0 = true := by decide
private lemma e51 : PEqualNP.UniformTemplate.adj gm 5 1 = true := by decide
private lemma e54 : PEqualNP.UniformTemplate.adj gm 5 4 = true := by decide
private lemma e5a : PEqualNP.UniformTemplate.adj gm 5 10 = true := by decide
private lemma e60 : PEqualNP.UniformTemplate.adj gm 6 0 = true := by decide
private lemma e62 : PEqualNP.UniformTemplate.adj gm 6 2 = true := by decide
private lemma e6a : PEqualNP.UniformTemplate.adj gm 6 10 = true := by decide
private lemma e71 : PEqualNP.UniformTemplate.adj gm 7 1 = true := by decide
private lemma e73 : PEqualNP.UniformTemplate.adj gm 7 3 = true := by decide
private lemma e7a : PEqualNP.UniformTemplate.adj gm 7 10 = true := by decide
private lemma e82 : PEqualNP.UniformTemplate.adj gm 8 2 = true := by decide
private lemma e84 : PEqualNP.UniformTemplate.adj gm 8 4 = true := by decide
private lemma e8a : PEqualNP.UniformTemplate.adj gm 8 10 = true := by decide
private lemma e90 : PEqualNP.UniformTemplate.adj gm 9 0 = true := by decide
private lemma e93 : PEqualNP.UniformTemplate.adj gm 9 3 = true := by decide
private lemma e9a : PEqualNP.UniformTemplate.adj gm 9 10 = true := by decide

private lemma cyc_edges (i : Fin 5) :
    PEqualNP.UniformTemplate.adj gm i.val ((i + 1 : Fin 5).val) = true ∧
    PEqualNP.UniformTemplate.adj gm ((i + 1 : Fin 5).val) ((i + 2 : Fin 5).val) = true ∧
    PEqualNP.UniformTemplate.adj gm ((i + 2 : Fin 5).val) ((i + 3 : Fin 5).val) = true ∧
    PEqualNP.UniformTemplate.adj gm ((i + 3 : Fin 5).val) ((i + 4 : Fin 5).val) = true ∧
    PEqualNP.UniformTemplate.adj gm ((i + 4 : Fin 5).val) i.val = true ∧
    PEqualNP.UniformTemplate.adj gm ((i + 2 : Fin 5).val + 5) 10 = true ∧
    PEqualNP.UniformTemplate.adj gm ((i + 2 : Fin 5).val + 5) ((i + 1 : Fin 5).val) = true ∧
    PEqualNP.UniformTemplate.adj gm ((i + 2 : Fin 5).val + 5) ((i + 3 : Fin 5).val) = true ∧
    PEqualNP.UniformTemplate.adj gm ((i + 4 : Fin 5).val + 5) 10 = true ∧
    PEqualNP.UniformTemplate.adj gm ((i + 4 : Fin 5).val + 5) i.val = true ∧
    PEqualNP.UniformTemplate.adj gm ((i + 4 : Fin 5).val + 5) ((i + 3 : Fin 5).val) = true ∧
    PEqualNP.UniformTemplate.adj gm ((i + 3 : Fin 5).val + 5) 10 = true ∧
    PEqualNP.UniformTemplate.adj gm ((i + 3 : Fin 5).val + 5) ((i + 2 : Fin 5).val) = true ∧
    PEqualNP.UniformTemplate.adj gm ((i + 3 : Fin 5).val + 5) ((i + 4 : Fin 5).val) = true := by
  fin_cases i
  · exact ⟨e01, e12, e23, e34, e40, e7a, e71, e73, e9a, e90, e93, e8a, e82, e84⟩
  · exact ⟨e12, e23, e34, e40, e01, e8a, e82, e84, e5a, e51, e54, e9a, e93, e90⟩
  · exact ⟨e23, e34, e40, e01, e12, e9a, e93, e90, e6a, e62, e60, e5a, e54, e51⟩
  · exact ⟨e34, e40, e01, e12, e23, e5a, e54, e51, e7a, e73, e71, e6a, e60, e62⟩
  · exact ⟨e40, e01, e12, e23, e34, e6a, e60, e62, e8a, e84, e82, e7a, e71, e73⟩

private lemma exists_other_two (p1 p2 : ℕ) (hp1a : 2 ≤ p1) (hp1b : p1 ≤ 5)
    (hp2a : 2 ≤ p2) (hp2b : p2 ≤ 5) (hp12 : p1 ≠ p2) :
    ∃ q1 q2 : ℕ, 2 ≤ q1 ∧ q1 ≤ 5 ∧ 2 ≤ q2 ∧ q2 ≤ 5 ∧
      q1 ≠ p1 ∧ q1 ≠ p2 ∧ q2 ≠ p1 ∧ q2 ≠ p2 ∧ q1 ≠ q2 := by
  have h : ∀ a b : ℕ, (a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) → (b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) → a ≠ b →
      ∃ q1 q2 : ℕ, 2 ≤ q1 ∧ q1 ≤ 5 ∧ 2 ≤ q2 ∧ q2 ≤ 5 ∧
        q1 ≠ a ∧ q1 ≠ b ∧ q2 ≠ a ∧ q2 ≠ b ∧ q1 ≠ q2 := by
    rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) hab
    · exact absurd rfl hab
    · exact ⟨4, 5, by decide⟩
    · exact ⟨3, 5, by decide⟩
    · exact ⟨3, 4, by decide⟩
    · exact ⟨4, 5, by decide⟩
    · exact absurd rfl hab
    · exact ⟨2, 5, by decide⟩
    · exact ⟨2, 4, by decide⟩
    · exact ⟨3, 5, by decide⟩
    · exact ⟨2, 5, by decide⟩
    · exact absurd rfl hab
    · exact ⟨2, 3, by decide⟩
    · exact ⟨3, 4, by decide⟩
    · exact ⟨2, 4, by decide⟩
    · exact ⟨2, 3, by decide⟩
    · exact absurd rfl hab
  exact h p1 p2 (by omega) (by omega) hp12

private lemma step_move
    (W : ℕ → ℕ → Prop)
    (hstep : ∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ 5 → v < 11 →
      ∃ k : ℕ, k < 3 ∧
        W (PEqualNP.UniformTemplate.setDig 11 s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
    (s c a v : ℕ) (hW : W s c) (ha1 : 1 ≤ a) (ha5 : a ≤ 5) (hv : v < 11) :
    ∃ s' c' k : ℕ, k < 3 ∧ W s' c' ∧
      PEqualNP.UniformTemplate.dig 11 s' a = v ∧
      PEqualNP.UniformTemplate.dig 3 c' a = k ∧
      (∀ b, 1 ≤ b → b ≠ a →
        PEqualNP.UniformTemplate.dig 11 s' b = PEqualNP.UniformTemplate.dig 11 s b ∧
        PEqualNP.UniformTemplate.dig 3 c' b = PEqualNP.UniformTemplate.dig 3 c b) := by
  obtain ⟨k, hk, hWk⟩ := hstep s c hW a v ha1 ha5 hv
  exact ⟨PEqualNP.UniformTemplate.setDig 11 s a v, PEqualNP.UniformTemplate.setDig 3 c a k, k,
    hk, hWk, dig_setDig_same (by omega) hv, dig_setDig_same (by omega) hk,
    fun b hb1 hba => ⟨dig_setDig_ne (by omega) hv ha1 hb1 hba,
      dig_setDig_ne (by omega) hk ha1 hb1 hba⟩⟩

private lemma shadow_eq
    (W : ℕ → ℕ → Prop)
    (hprop : ∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ 5 → 1 ≤ b → b ≤ 5 →
      (PEqualNP.UniformTemplate.dig 11 s a = PEqualNP.UniformTemplate.dig 11 s b →
        PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
      (PEqualNP.UniformTemplate.adj gm (PEqualNP.UniformTemplate.dig 11 s a)
          (PEqualNP.UniformTemplate.dig 11 s b) = true →
        PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b))
    (hstep : ∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ 5 → v < 11 →
      ∃ k : ℕ, k < 3 ∧
        W (PEqualNP.UniformTemplate.setDig 11 s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
    (s c u1 u2 sp sh : ℕ) (hW : W s c)
    (hu1a : 1 ≤ u1) (hu1b : u1 ≤ 5) (hu2a : 1 ≤ u2) (hu2b : u2 ≤ 5)
    (hspa : 1 ≤ sp) (hspb : sp ≤ 5) (hsp1 : sp ≠ 1) (hspu1 : sp ≠ u1) (hspu2 : sp ≠ u2)
    (hshlt : sh < 11)
    (hs1 : PEqualNP.UniformTemplate.dig 11 s 1 = 10)
    (ha0 : PEqualNP.UniformTemplate.adj gm sh 10 = true)
    (ha1 : PEqualNP.UniformTemplate.adj gm sh (PEqualNP.UniformTemplate.dig 11 s u1) = true)
    (ha2 : PEqualNP.UniformTemplate.adj gm sh (PEqualNP.UniformTemplate.dig 11 s u2) = true)
    (hne1 : PEqualNP.UniformTemplate.dig 3 c u1 ≠ PEqualNP.UniformTemplate.dig 3 c 1)
    (hne2 : PEqualNP.UniformTemplate.dig 3 c u2 ≠ PEqualNP.UniformTemplate.dig 3 c 1) :
    PEqualNP.UniformTemplate.dig 3 c u1 = PEqualNP.UniformTemplate.dig 3 c u2 := by
  obtain ⟨s', c', k, hk, hWk, hss, hcs, hne⟩ := step_move W hstep s c sp sh hW hspa hspb hshlt
  have hk0 : k ≠ PEqualNP.UniformTemplate.dig 3 c 1 := by
    have h := (hprop s' c' hWk sp 1 hspa hspb (by omega) (by omega)).2
    rw [hss, (hne 1 (by omega) hsp1.symm).1, hs1, hcs, (hne 1 (by omega) hsp1.symm).2] at h
    exact h ha0
  have hk1 : k ≠ PEqualNP.UniformTemplate.dig 3 c u1 := by
    have h := (hprop s' c' hWk sp u1 hspa hspb hu1a hu1b).2
    rw [hss, (hne u1 hu1a hspu1.symm).1, hcs, (hne u1 hu1a hspu1.symm).2] at h
    exact h ha1
  have hk2 : k ≠ PEqualNP.UniformTemplate.dig 3 c u2 := by
    have h := (hprop s' c' hWk sp u2 hspa hspb hu2a hu2b).2
    rw [hss, (hne u2 hu2a hspu2.symm).1, hcs, (hne u2 hu2a hspu2.symm).2] at h
    exact h ha2
  have hlt0 : PEqualNP.UniformTemplate.dig 3 c 1 < 3 := dig_lt (by omega)
  have hlt1 : PEqualNP.UniformTemplate.dig 3 c u1 < 3 := dig_lt (by omega)
  have hlt2 : PEqualNP.UniformTemplate.dig 3 c u2 < 3 := dig_lt (by omega)
  omega

private lemma kill_adj_core
    (W : ℕ → ℕ → Prop)
    (hprop : ∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ 5 → 1 ≤ b → b ≤ 5 →
      (PEqualNP.UniformTemplate.dig 11 s a = PEqualNP.UniformTemplate.dig 11 s b →
        PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
      (PEqualNP.UniformTemplate.adj gm (PEqualNP.UniformTemplate.dig 11 s a)
          (PEqualNP.UniformTemplate.dig 11 s b) = true →
        PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b))
    (hstep : ∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ 5 → v < 11 →
      ∃ k : ℕ, k < 3 ∧
        W (PEqualNP.UniformTemplate.setDig 11 s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
    (v0 v1 v2 v3 v4 sh2 sh3 sh4 : ℕ)
    (hv2 : v2 < 11) (hv3 : v3 < 11) (hv4 : v4 < 11)
    (hsh2 : sh2 < 11) (hsh3 : sh3 < 11) (hsh4 : sh4 < 11)
    (e01' : PEqualNP.UniformTemplate.adj gm v0 v1 = true)
    (e12' : PEqualNP.UniformTemplate.adj gm v1 v2 = true)
    (e23' : PEqualNP.UniformTemplate.adj gm v2 v3 = true)
    (e34' : PEqualNP.UniformTemplate.adj gm v3 v4 = true)
    (e40' : PEqualNP.UniformTemplate.adj gm v4 v0 = true)
    (es2a : PEqualNP.UniformTemplate.adj gm sh2 10 = true)
    (es2b : PEqualNP.UniformTemplate.adj gm sh2 v1 = true)
    (es2c : PEqualNP.UniformTemplate.adj gm sh2 v3 = true)
    (es4a : PEqualNP.UniformTemplate.adj gm sh4 10 = true)
    (es4b : PEqualNP.UniformTemplate.adj gm sh4 v0 = true)
    (es4c : PEqualNP.UniformTemplate.adj gm sh4 v3 = true)
    (es3a : PEqualNP.UniformTemplate.adj gm sh3 10 = true)
    (es3b : PEqualNP.UniformTemplate.adj gm sh3 v2 = true)
    (es3c : PEqualNP.UniformTemplate.adj gm sh3 v4 = true)
    (s c : ℕ) (hW : W s c)
    (p1 p2 : ℕ) (hp1a : 2 ≤ p1) (hp1b : p1 ≤ 5) (hp2a : 2 ≤ p2) (hp2b : p2 ≤ 5) (hp12 : p1 ≠ p2)
    (hs1 : PEqualNP.UniformTemplate.dig 11 s 1 = 10)
    (hsp1 : PEqualNP.UniformTemplate.dig 11 s p1 = v0)
    (hsp2 : PEqualNP.UniformTemplate.dig 11 s p2 = v1)
    (hc1 : PEqualNP.UniformTemplate.dig 3 c p1 ≠ PEqualNP.UniformTemplate.dig 3 c 1)
    (hc2 : PEqualNP.UniformTemplate.dig 3 c p2 ≠ PEqualNP.UniformTemplate.dig 3 c 1) :
    False := by
  obtain ⟨q1, q2, hq1a, hq1b, hq2a, hq2b, hq1p1, hq1p2, hq2p1, hq2p2, hq12⟩ :=
    exists_other_two p1 p2 hp1a hp1b hp2a hp2b hp12
  let α := PEqualNP.UniformTemplate.dig 3 c 1
  let ca := PEqualNP.UniformTemplate.dig 3 c p1
  let cb := PEqualNP.UniformTemplate.dig 3 c p2
  have hαlt : α < 3 := dig_lt (by omega)
  have hcalt : ca < 3 := dig_lt (by omega)
  have hcblt : cb < 3 := dig_lt (by omega)
  have hcab : ca ≠ cb := by
    have h := (hprop s c hW p1 p2 (by omega) hp1b (by omega) hp2b).2
    rw [hsp1, hsp2] at h
    exact h e01'
  obtain ⟨s2, c2, k2, hk2, hW2, hs2_q1, hc2_q1, h2ne⟩ :=
    step_move W hstep s c q1 v2 hW (by omega) hq1b hv2
  have hs2_1 : PEqualNP.UniformTemplate.dig 11 s2 1 = 10 := by rw [(h2ne 1 (by omega) (by omega)).1, hs1]
  have hs2_p1 : PEqualNP.UniformTemplate.dig 11 s2 p1 = v0 := by rw [(h2ne p1 (by omega) hq1p1.symm).1, hsp1]
  have hs2_p2 : PEqualNP.UniformTemplate.dig 11 s2 p2 = v1 := by rw [(h2ne p2 (by omega) hq1p2.symm).1, hsp2]
  have hc2_1 : PEqualNP.UniformTemplate.dig 3 c2 1 = α := (h2ne 1 (by omega) (by omega)).2
  have hc2_p1 : PEqualNP.UniformTemplate.dig 3 c2 p1 = ca := (h2ne p1 (by omega) hq1p1.symm).2
  have hc2_p2 : PEqualNP.UniformTemplate.dig 3 c2 p2 = cb := (h2ne p2 (by omega) hq1p2.symm).2
  obtain ⟨s3, c3, k3, hk3, hW3, hs3_q2, hc3_q2, h3ne⟩ :=
    step_move W hstep s2 c2 q2 v3 hW2 (by omega) hq2b hv3
  have hs3_1 : PEqualNP.UniformTemplate.dig 11 s3 1 = 10 := by rw [(h3ne 1 (by omega) (by omega)).1, hs2_1]
  have hs3_p1 : PEqualNP.UniformTemplate.dig 11 s3 p1 = v0 := by rw [(h3ne p1 (by omega) hq2p1.symm).1, hs2_p1]
  have hs3_p2 : PEqualNP.UniformTemplate.dig 11 s3 p2 = v1 := by rw [(h3ne p2 (by omega) hq2p2.symm).1, hs2_p2]
  have hs3_q1 : PEqualNP.UniformTemplate.dig 11 s3 q1 = v2 := by rw [(h3ne q1 (by omega) hq12).1, hs2_q1]
  have hc3_1 : PEqualNP.UniformTemplate.dig 3 c3 1 = α := by rw [(h3ne 1 (by omega) (by omega)).2, hc2_1]
  have hc3_p1 : PEqualNP.UniformTemplate.dig 3 c3 p1 = ca := by rw [(h3ne p1 (by omega) hq2p1.symm).2, hc2_p1]
  have hc3_p2 : PEqualNP.UniformTemplate.dig 3 c3 p2 = cb := by rw [(h3ne p2 (by omega) hq2p2.symm).2, hc2_p2]
  have hc3_q1 : PEqualNP.UniformTemplate.dig 3 c3 q1 = k2 := by rw [(h3ne q1 (by omega) hq12).2, hc2_q1]
  have hk3_eq : k3 = α := by
    by_contra hk3ne
    have hcb3 : cb = k3 := by
      have h := shadow_eq W hprop hstep s3 c3 p2 q2 q1 sh2 hW3
        (by omega) hp2b (by omega) hq2b (by omega) hq1b
        (by omega) hq1p2 hq12 hsh2 hs3_1
        es2a (by rw [hs3_p2]; exact es2b) (by rw [hs3_q2]; exact es2c)
        (by rw [hc3_p2, hc3_1]; exact hc2) (by rw [hc3_q2, hc3_1]; exact hk3ne)
      rwa [hc3_p2, hc3_q2] at h
    have hca3 : ca = k3 := by
      have h := shadow_eq W hprop hstep s3 c3 p1 q2 q1 sh4 hW3
        (by omega) hp1b (by omega) hq2b (by omega) hq1b
        (by omega) hq1p1 hq12 hsh4 hs3_1
        es4a (by rw [hs3_p1]; exact es4b) (by rw [hs3_q2]; exact es4c)
        (by rw [hc3_p1, hc3_1]; exact hc1) (by rw [hc3_q2, hc3_1]; exact hk3ne)
      rwa [hc3_p1, hc3_q2] at h
    exact hcab (hca3.trans hcb3.symm)
  have hk2_ne_cb : k2 ≠ cb := by
    have h := (hprop s3 c3 hW3 p2 q1 (by omega) hp2b (by omega) hq1b).2
    rw [hs3_p2, hs3_q1, hc3_p2, hc3_q1] at h
    exact (h e12').symm
  have hk2_ne_α : k2 ≠ α := by
    have h := (hprop s3 c3 hW3 q1 q2 (by omega) hq1b (by omega) hq2b).2
    rw [hs3_q1, hs3_q2, hc3_q1, hc3_q2, hk3_eq] at h
    exact h e23'
  have hk2_eq : k2 = ca := by omega
  obtain ⟨s4, c4, k4, hk4, hW4, hs4_p2, hc4_p2, h4ne⟩ :=
    step_move W hstep s3 c3 p2 v4 hW3 (by omega) hp2b hv4
  have hs4_1 : PEqualNP.UniformTemplate.dig 11 s4 1 = 10 := by rw [(h4ne 1 (by omega) (by omega)).1, hs3_1]
  have hs4_p1 : PEqualNP.UniformTemplate.dig 11 s4 p1 = v0 := by rw [(h4ne p1 (by omega) hp12).1, hs3_p1]
  have hs4_q1 : PEqualNP.UniformTemplate.dig 11 s4 q1 = v2 := by rw [(h4ne q1 (by omega) hq1p2).1, hs3_q1]
  have hs4_q2 : PEqualNP.UniformTemplate.dig 11 s4 q2 = v3 := by rw [(h4ne q2 (by omega) hq2p2).1, hs3_q2]
  have hc4_1 : PEqualNP.UniformTemplate.dig 3 c4 1 = α := by rw [(h4ne 1 (by omega) (by omega)).2, hc3_1]
  have hc4_p1 : PEqualNP.UniformTemplate.dig 3 c4 p1 = ca := by rw [(h4ne p1 (by omega) hp12).2, hc3_p1]
  have hc4_q1 : PEqualNP.UniformTemplate.dig 3 c4 q1 = ca := by rw [(h4ne q1 (by omega) hq1p2).2, hc3_q1, hk2_eq]
  have hc4_q2 : PEqualNP.UniformTemplate.dig 3 c4 q2 = α := by rw [(h4ne q2 (by omega) hq2p2).2, hc3_q2, hk3_eq]
  have hk4_ne_α : k4 ≠ α := by
    have h := (hprop s4 c4 hW4 q2 p2 (by omega) hq2b (by omega) hp2b).2
    rw [hs4_q2, hs4_p2, hc4_q2, hc4_p2] at h
    exact (h e34').symm
  have hk4_ne_ca : k4 ≠ ca := by
    have h := (hprop s4 c4 hW4 p2 p1 (by omega) hp2b (by omega) hp1b).2
    rw [hs4_p2, hs4_p1, hc4_p2, hc4_p1] at h
    exact h e40'
  have hboom := shadow_eq W hprop hstep s4 c4 q1 p2 p1 sh3 hW4
    (by omega) hq1b (by omega) hp2b (by omega) hp1b
    (by omega) hq1p1.symm hp12 hsh3 hs4_1
    es3a (by rw [hs4_q1]; exact es3b) (by rw [hs4_p2]; exact es3c)
    (by rw [hc4_q1, hc4_1]; exact hc1) (by rw [hc4_p2, hc4_1]; exact hk4_ne_α)
  rw [hc4_q1, hc4_p2] at hboom
  exact hk4_ne_ca hboom.symm

private lemma kill_adj_pair
    (W : ℕ → ℕ → Prop)
    (hprop : ∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ 5 → 1 ≤ b → b ≤ 5 →
      (PEqualNP.UniformTemplate.dig 11 s a = PEqualNP.UniformTemplate.dig 11 s b →
        PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
      (PEqualNP.UniformTemplate.adj gm (PEqualNP.UniformTemplate.dig 11 s a)
          (PEqualNP.UniformTemplate.dig 11 s b) = true →
        PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b))
    (hstep : ∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ 5 → v < 11 →
      ∃ k : ℕ, k < 3 ∧
        W (PEqualNP.UniformTemplate.setDig 11 s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
    (i : Fin 5) (s c : ℕ) (hW : W s c)
    (p1 p2 : ℕ) (hp1a : 2 ≤ p1) (hp1b : p1 ≤ 5) (hp2a : 2 ≤ p2) (hp2b : p2 ≤ 5) (hp12 : p1 ≠ p2)
    (hs1 : PEqualNP.UniformTemplate.dig 11 s 1 = 10)
    (hsp1 : PEqualNP.UniformTemplate.dig 11 s p1 = i.val)
    (hsp2 : PEqualNP.UniformTemplate.dig 11 s p2 = (i + 1 : Fin 5).val)
    (hc1 : PEqualNP.UniformTemplate.dig 3 c p1 ≠ PEqualNP.UniformTemplate.dig 3 c 1)
    (hc2 : PEqualNP.UniformTemplate.dig 3 c p2 ≠ PEqualNP.UniformTemplate.dig 3 c 1) :
    False := by
  have he := cyc_edges i
  exact kill_adj_core W hprop hstep i.val (i + 1 : Fin 5).val (i + 2 : Fin 5).val
    (i + 3 : Fin 5).val (i + 4 : Fin 5).val ((i + 2 : Fin 5).val + 5)
    ((i + 3 : Fin 5).val + 5) ((i + 4 : Fin 5).val + 5)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    he.1 he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2.1
    he.2.2.2.2.2.1 he.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.1
    he.2.2.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.2.2.2.1
    he.2.2.2.2.2.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.2.2.2.2.2.2
    s c hW p1 p2 hp1a hp1b hp2a hp2b hp12 hs1 hsp1 hsp2 hc1 hc2

end PEqualNP.Outside.L_lib_25516_aux

theorem PEqualNP.Outside.L_lib_25516 : let Passes : ℕ → ℕ → ℕ → Prop := fun r n m =>
    ∃ W : ℕ → ℕ → Prop,
      (∃ s c : ℕ, W s c) ∧
      (∀ s c : ℕ, W s c → s < n ^ r ∧ c < 3 ^ r) ∧
      (∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
      (∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
        ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k));
  (∀ x y z : ℕ, x < 11 → y < 11 → z < 11 →
    PEqualNP.UniformTemplate.adj 34903520977275493 x y = true → PEqualNP.UniformTemplate.adj 34903520977275493 y z = true →
    PEqualNP.UniformTemplate.adj 34903520977275493 x z = true → False) ∧
  ¬ Passes 5 11 34903520977275493 := by
  intro Passes
  constructor
  · intro x y z hx hy hz hxy hyz hxz
    exact PEqualNP.Outside.L_lib_25516_aux.grotzsch_tf_fin11 ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hxy hyz hxz
  · rintro ⟨W, ⟨s0, c0, hW0⟩, _, hprop, hstep⟩
    have hmove : ∀ (s' c' : ℕ), W s' c' → ∀ (a v : ℕ), 1 ≤ a → a ≤ 5 → v < 11 →
        ∃ s'' c'' k : ℕ, k < 3 ∧ W s'' c'' ∧
          PEqualNP.UniformTemplate.dig 11 s'' a = v ∧
          PEqualNP.UniformTemplate.dig 3 c'' a = k ∧
          (∀ b, 1 ≤ b → b ≠ a →
            PEqualNP.UniformTemplate.dig 11 s'' b = PEqualNP.UniformTemplate.dig 11 s' b ∧
            PEqualNP.UniformTemplate.dig 3 c'' b = PEqualNP.UniformTemplate.dig 3 c' b) := by
      intro s' c' hW' a v ha1 ha5 hv
      obtain ⟨k, hk, hWk⟩ := hstep s' c' hW' a v ha1 ha5 hv
      exact ⟨PEqualNP.UniformTemplate.setDig 11 s' a v, PEqualNP.UniformTemplate.setDig 3 c' a k, k,
        hk, hWk, PEqualNP.Outside.L_lib_25516_aux.dig_setDig_same (by omega) hv,
        PEqualNP.Outside.L_lib_25516_aux.dig_setDig_same (by omega) hk,
        fun b hb1 hba => ⟨PEqualNP.Outside.L_lib_25516_aux.dig_setDig_ne (by omega) hv ha1 hb1 hba,
          PEqualNP.Outside.L_lib_25516_aux.dig_setDig_ne (by omega) hk ha1 hb1 hba⟩⟩
    obtain ⟨s1, c1, k1, hk1, hW1, hs1_1, hc1_1, _⟩ := hmove s0 c0 hW0 1 10 (by omega) (by omega) (by omega)
    obtain ⟨s2, c2, k2, hk2, hW2, hs2_2, hc2_2, h2ne⟩ := hmove s1 c1 hW1 2 0 (by omega) (by omega) (by omega)
    have hs2_1 : PEqualNP.UniformTemplate.dig 11 s2 1 = 10 := by rw [(h2ne 1 (by omega) (by omega)).1, hs1_1]
    have hc2_1 : PEqualNP.UniformTemplate.dig 3 c2 1 = k1 := by rw [(h2ne 1 (by omega) (by omega)).2, hc1_1]
    obtain ⟨s3, c3, k3, hk3, hW3, hs3_3, hc3_3, h3ne⟩ := hmove s2 c2 hW2 3 1 (by omega) (by omega) (by omega)
    have hs3_1 : PEqualNP.UniformTemplate.dig 11 s3 1 = 10 := by rw [(h3ne 1 (by omega) (by omega)).1, hs2_1]
    have hs3_2 : PEqualNP.UniformTemplate.dig 11 s3 2 = 0 := by rw [(h3ne 2 (by omega) (by omega)).1, hs2_2]
    have hc3_1 : PEqualNP.UniformTemplate.dig 3 c3 1 = k1 := by rw [(h3ne 1 (by omega) (by omega)).2, hc2_1]
    have hc3_2 : PEqualNP.UniformTemplate.dig 3 c3 2 = k2 := by rw [(h3ne 2 (by omega) (by omega)).2, hc2_2]
    obtain ⟨s4, c4, k4, hk4, hW4, hs4_4, hc4_4, h4ne⟩ := hmove s3 c3 hW3 4 2 (by omega) (by omega) (by omega)
    have hs4_1 : PEqualNP.UniformTemplate.dig 11 s4 1 = 10 := by rw [(h4ne 1 (by omega) (by omega)).1, hs3_1]
    have hs4_2 : PEqualNP.UniformTemplate.dig 11 s4 2 = 0 := by rw [(h4ne 2 (by omega) (by omega)).1, hs3_2]
    have hs4_3 : PEqualNP.UniformTemplate.dig 11 s4 3 = 1 := by rw [(h4ne 3 (by omega) (by omega)).1, hs3_3]
    have hc4_1 : PEqualNP.UniformTemplate.dig 3 c4 1 = k1 := by rw [(h4ne 1 (by omega) (by omega)).2, hc3_1]
    have hc4_2 : PEqualNP.UniformTemplate.dig 3 c4 2 = k2 := by rw [(h4ne 2 (by omega) (by omega)).2, hc3_2]
    have hc4_3 : PEqualNP.UniformTemplate.dig 3 c4 3 = k3 := by rw [(h4ne 3 (by omega) (by omega)).2, hc3_3]
    obtain ⟨s5, c5, k5, hk5, hW5, hs5_5, hc5_5, h5ne⟩ := hmove s4 c4 hW4 5 3 (by omega) (by omega) (by omega)
    have hs5_1 : PEqualNP.UniformTemplate.dig 11 s5 1 = 10 := by rw [(h5ne 1 (by omega) (by omega)).1, hs4_1]
    have hs5_2 : PEqualNP.UniformTemplate.dig 11 s5 2 = 0 := by rw [(h5ne 2 (by omega) (by omega)).1, hs4_2]
    have hs5_3 : PEqualNP.UniformTemplate.dig 11 s5 3 = 1 := by rw [(h5ne 3 (by omega) (by omega)).1, hs4_3]
    have hs5_4 : PEqualNP.UniformTemplate.dig 11 s5 4 = 2 := by rw [(h5ne 4 (by omega) (by omega)).1, hs4_4]
    have hc5_1 : PEqualNP.UniformTemplate.dig 3 c5 1 = k1 := by rw [(h5ne 1 (by omega) (by omega)).2, hc4_1]
    have hc5_2 : PEqualNP.UniformTemplate.dig 3 c5 2 = k2 := by rw [(h5ne 2 (by omega) (by omega)).2, hc4_2]
    have hc5_3 : PEqualNP.UniformTemplate.dig 3 c5 3 = k3 := by rw [(h5ne 3 (by omega) (by omega)).2, hc4_3]
    have hc5_4 : PEqualNP.UniformTemplate.dig 3 c5 4 = k4 := by rw [(h5ne 4 (by omega) (by omega)).2, hc4_4]
    have h23 : k2 ≠ k3 := by
      have h := (hprop s5 c5 hW5 2 3 (by omega) (by omega) (by omega) (by omega)).2
      rw [hs5_2, hs5_3, hc5_2, hc5_3] at h
      exact h PEqualNP.Outside.L_lib_25516_aux.e01
    have h34 : k3 ≠ k4 := by
      have h := (hprop s5 c5 hW5 3 4 (by omega) (by omega) (by omega) (by omega)).2
      rw [hs5_3, hs5_4, hc5_3, hc5_4] at h
      exact h PEqualNP.Outside.L_lib_25516_aux.e12
    have h45 : k4 ≠ k5 := by
      have h := (hprop s5 c5 hW5 4 5 (by omega) (by omega) (by omega) (by omega)).2
      rw [hs5_4, hs5_5, hc5_4, hc5_5] at h
      exact h PEqualNP.Outside.L_lib_25516_aux.e23
    by_cases h2ne : k2 ≠ k1
    · by_cases h3ne : k3 ≠ k1
      · exact PEqualNP.Outside.L_lib_25516_aux.kill_adj_pair W hprop hstep 0 s5 c5 hW5 2 3
          (by omega) (by omega) (by omega) (by omega) (by omega) hs5_1 hs5_2 hs5_3
          (by rw [hc5_2, hc5_1]; exact h2ne) (by rw [hc5_3, hc5_1]; exact h3ne)
      · -- k3 = k1 -> k4 ≠ k1
        have h3eq : k3 = k1 := not_not.mp h3ne
        have h4ne : k4 ≠ k1 := by rw [← h3eq]; exact h34.symm
        by_cases h5ne : k5 ≠ k1
        · exact PEqualNP.Outside.L_lib_25516_aux.kill_adj_pair W hprop hstep 2 s5 c5 hW5 4 5
            (by omega) (by omega) (by omega) (by omega) (by omega) hs5_1 hs5_4 hs5_5
            (by rw [hc5_4, hc5_1]; exact h4ne) (by rw [hc5_5, hc5_1]; exact h5ne)
        · -- k3 = k1 and k5 = k1 (v1 = α, v3 = α): move pebble 4 (at v2) to v4!
          have h5eq : k5 = k1 := not_not.mp h5ne
          obtain ⟨k6, hk6, hW6⟩ := hstep s5 c5 hW5 4 4 (by omega) (by omega) (by omega)
          set s6 := PEqualNP.UniformTemplate.setDig 11 s5 4 4
          set c6 := PEqualNP.UniformTemplate.setDig 3 c5 4 k6
          have hs6_1 : PEqualNP.UniformTemplate.dig 11 s6 1 = 10 := by
            rw [PEqualNP.Outside.L_lib_25516_aux.dig_setDig_ne (by omega) (by omega) (by omega) (by omega) (by omega), hs5_1]
          have hs6_2 : PEqualNP.UniformTemplate.dig 11 s6 2 = 0 := by
            rw [PEqualNP.Outside.L_lib_25516_aux.dig_setDig_ne (by omega) (by omega) (by omega) (by omega) (by omega), hs5_2]
          have hs6_4 : PEqualNP.UniformTemplate.dig 11 s6 4 = 4 :=
            PEqualNP.Outside.L_lib_25516_aux.dig_setDig_same (by omega) (by omega)
          have hs6_5 : PEqualNP.UniformTemplate.dig 11 s6 5 = 3 := by
            rw [PEqualNP.Outside.L_lib_25516_aux.dig_setDig_ne (by omega) (by omega) (by omega) (by omega) (by omega), hs5_5]
          have hc6_1 : PEqualNP.UniformTemplate.dig 3 c6 1 = k1 := by
            rw [PEqualNP.Outside.L_lib_25516_aux.dig_setDig_ne (by omega) hk6 (by omega) (by omega) (by omega), hc5_1]
          have hc6_2 : PEqualNP.UniformTemplate.dig 3 c6 2 = k2 := by
            rw [PEqualNP.Outside.L_lib_25516_aux.dig_setDig_ne (by omega) hk6 (by omega) (by omega) (by omega), hc5_2]
          have hc6_4 : PEqualNP.UniformTemplate.dig 3 c6 4 = k6 :=
            PEqualNP.Outside.L_lib_25516_aux.dig_setDig_same (by omega) hk6
          have hc6_5 : PEqualNP.UniformTemplate.dig 3 c6 5 = k1 := by
            rw [PEqualNP.Outside.L_lib_25516_aux.dig_setDig_ne (by omega) hk6 (by omega) (by omega) (by omega), hc5_5, h5eq]
          have h6ne : k6 ≠ k1 := by
            have h := (hprop s6 c6 hW6 5 4 (by omega) (by omega) (by omega) (by omega)).2
            rw [hs6_5, hs6_4, hc6_5, hc6_4] at h
            exact (h PEqualNP.Outside.L_lib_25516_aux.e34).symm
          exact PEqualNP.Outside.L_lib_25516_aux.kill_adj_pair W hprop hstep 4 s6 c6 hW6 4 2
            (by omega) (by omega) (by omega) (by omega) (by omega) hs6_1 hs6_4 hs6_2
            (by rw [hc6_4, hc6_1]; exact h6ne) (by rw [hc6_2, hc6_1]; exact h2ne)
    · -- k2 = k1 -> k3 ≠ k1
      have h2eq : k2 = k1 := not_not.mp h2ne
      have h3ne : k3 ≠ k1 := by rw [← h2eq]; exact h23.symm
      by_cases h4ne : k4 ≠ k1
      · exact PEqualNP.Outside.L_lib_25516_aux.kill_adj_pair W hprop hstep 1 s5 c5 hW5 3 4
          (by omega) (by omega) (by omega) (by omega) (by omega) hs5_1 hs5_3 hs5_4
          (by rw [hc5_3, hc5_1]; exact h3ne) (by rw [hc5_4, hc5_1]; exact h4ne)
      · -- k2 = k1 and k4 = k1 (v0 = α, v2 = α) -> k5 ≠ k1; move pebble 3 (at v1) to v4!
        have h4eq : k4 = k1 := not_not.mp h4ne
        have h5ne : k5 ≠ k1 := by rw [← h4eq]; exact h45.symm
        obtain ⟨k6, hk6, hW6⟩ := hstep s5 c5 hW5 3 4 (by omega) (by omega) (by omega)
        set s6 := PEqualNP.UniformTemplate.setDig 11 s5 3 4
        set c6 := PEqualNP.UniformTemplate.setDig 3 c5 3 k6
        have hs6_1 : PEqualNP.UniformTemplate.dig 11 s6 1 = 10 := by
          rw [PEqualNP.Outside.L_lib_25516_aux.dig_setDig_ne (by omega) (by omega) (by omega) (by omega) (by omega), hs5_1]
        have hs6_2 : PEqualNP.UniformTemplate.dig 11 s6 2 = 0 := by
          rw [PEqualNP.Outside.L_lib_25516_aux.dig_setDig_ne (by omega) (by omega) (by omega) (by omega) (by omega), hs5_2]
        have hs6_3 : PEqualNP.UniformTemplate.dig 11 s6 3 = 4 :=
          PEqualNP.Outside.L_lib_25516_aux.dig_setDig_same (by omega) (by omega)
        have hs6_5 : PEqualNP.UniformTemplate.dig 11 s6 5 = 3 := by
          rw [PEqualNP.Outside.L_lib_25516_aux.dig_setDig_ne (by omega) (by omega) (by omega) (by omega) (by omega), hs5_5]
        have hc6_1 : PEqualNP.UniformTemplate.dig 3 c6 1 = k1 := by
          rw [PEqualNP.Outside.L_lib_25516_aux.dig_setDig_ne (by omega) hk6 (by omega) (by omega) (by omega), hc5_1]
        have hc6_2 : PEqualNP.UniformTemplate.dig 3 c6 2 = k1 := by
          rw [PEqualNP.Outside.L_lib_25516_aux.dig_setDig_ne (by omega) hk6 (by omega) (by omega) (by omega), hc5_2, h2eq]
        have hc6_3 : PEqualNP.UniformTemplate.dig 3 c6 3 = k6 :=
          PEqualNP.Outside.L_lib_25516_aux.dig_setDig_same (by omega) hk6
        have hc6_5 : PEqualNP.UniformTemplate.dig 3 c6 5 = k5 := by
          rw [PEqualNP.Outside.L_lib_25516_aux.dig_setDig_ne (by omega) hk6 (by omega) (by omega) (by omega), hc5_5]
        have h6ne : k6 ≠ k1 := by
          have h := (hprop s6 c6 hW6 3 2 (by omega) (by omega) (by omega) (by omega)).2
          rw [hs6_3, hs6_2, hc6_3, hc6_2] at h
          exact h PEqualNP.Outside.L_lib_25516_aux.e40
        exact PEqualNP.Outside.L_lib_25516_aux.kill_adj_pair W hprop hstep 3 s6 c6 hW6 5 3
          (by omega) (by omega) (by omega) (by omega) (by omega) hs6_1 hs6_5 hs6_3
          (by rw [hc6_5, hc6_1]; exact h5ne) (by rw [hc6_3, hc6_1]; exact h6ne)
