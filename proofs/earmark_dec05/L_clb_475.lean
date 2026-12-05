import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_475_aux

private lemma telescope_le {L : ℕ} (f : ℕ → ℕ) (hmono : ∀ m, m < L → f m ≤ f (m + 1)) :
    ∀ k, k ≤ L →
      f 0 + ∑ m ∈ Finset.range k, (if f m < f (m + 1) then 1 else 0) ≤ f k
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := telescope_le f hmono k (by omega)
    rw [Finset.sum_range_succ]
    have hm : f k ≤ f (k + 1) := hmono k (by omega)
    split_ifs with hlt <;> omega

private lemma solve : ∀ (L q c R K : ℕ) (r : ℕ → (Fin L → Fin q → Fin c) → ℕ)
    (E : (Fin L → Fin q → Fin c) → Bool),
    1 ≤ L → 1 ≤ c →
    (∀ m : ℕ, m < L → ∀ ω : Fin L → Fin q → Fin c, r m ω ≤ r (m + 1) ω) →
    (∀ ω : Fin L → Fin q → Fin c, r L ω ≤ R) →
    (Finset.univ.filter (fun ω : Fin L → Fin q → Fin c => E ω = true)).card ≤ K →
    ∃ m : ℕ, m < L ∧ ∃ ω : Fin L → Fin q → Fin c,
      (Finset.univ.filter (fun χ : Fin q → Fin c =>
        r m (fun i : Fin L => if (i : ℕ) = m then χ else ω i) <
            r (m + 1) (fun i : Fin L => if (i : ℕ) = m then χ else ω i) ∨
          E (fun i : Fin L => if (i : ℕ) = m then χ else ω i) = true)).card * L * (c ^ q) ^ L ≤
        (R * (c ^ q) ^ L + L * K) * c ^ q := by
  intro L q c R K r E hL hc hmono hR hK
  let Ω := Fin L → Fin q → Fin c
  let B := Fin q → Fin c
  let upd : Fin L → Ω → B → Ω := fun m ω χ i => if (i : ℕ) = (m : ℕ) then χ else ω i
  let bad : Fin L → Ω → Prop := fun m ω => r (m : ℕ) ω < r ((m : ℕ) + 1) ω ∨ E ω = true
  let cnt : Fin L × Ω → ℕ := fun p =>
    (Finset.univ.filter (fun χ : B =>
      r (p.1 : ℕ) (upd p.1 p.2 χ) < r ((p.1 : ℕ) + 1) (upd p.1 p.2 χ) ∨
        E (upd p.1 p.2 χ) = true)).card
  have hcardB : Fintype.card B = c ^ q := by
    simp [B]
  have hcardΩ : Fintype.card Ω = (c ^ q) ^ L := by
    simp [Ω]
  have hrow : ∀ m : Fin L,
      ∑ ω : Ω, cnt (m, ω) = (∑ ω : Ω, (if bad m ω then 1 else 0)) * c ^ q := by
    intro m
    have h1 : ∑ ω : Ω, cnt (m, ω) =
        ∑ p : Ω × B, (if bad m (upd m p.1 p.2) then 1 else 0) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ => ?_
      change (Finset.univ.filter (fun χ : B => bad m (upd m ω χ))).card = _
      rw [Finset.card_filter]
    let e : Ω × B ≃ Ω × B :=
      { toFun := fun p => (upd m p.1 p.2, p.1 m)
        invFun := fun p => (upd m p.1 p.2, p.1 m)
        left_inv := by
          rintro ⟨ω, χ⟩
          ext i j
          · by_cases hi : (i : ℕ) = (m : ℕ)
            · have him : i = m := Fin.ext hi
              subst him
              simp [upd]
            · simp [upd, hi]
          · simp [upd]
        right_inv := by
          rintro ⟨ω, χ⟩
          ext i j
          · by_cases hi : (i : ℕ) = (m : ℕ)
            · have him : i = m := Fin.ext hi
              subst him
              simp [upd]
            · simp [upd, hi]
          · simp [upd] }
    have h2 : ∑ p : Ω × B, (if bad m (upd m p.1 p.2) then 1 else 0) =
        ∑ p : Ω × B, (if bad m p.1 then 1 else 0) :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    have h3 : ∑ p : Ω × B, (if bad m p.1 then 1 else 0) =
        (∑ ω : Ω, (if bad m ω then 1 else 0)) * c ^ q := by
      rw [Fintype.sum_prod_type]
      have hconst : ∀ ω : Ω, (∑ _χ : B, (if bad m ω then 1 else 0)) =
          c ^ q * (if bad m ω then 1 else 0) := by
        intro ω
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardB]
      simp_rw [hconst]
      rw [← Finset.mul_sum, Nat.mul_comm]
    rw [h1, h2, h3]
  have hsum_bad : ∑ p : Fin L × Ω, (if bad p.1 p.2 then 1 else 0) ≤
      R * (c ^ q) ^ L + L * K := by
    have hsplit : ∑ p : Fin L × Ω, (if bad p.1 p.2 then 1 else 0) ≤
        (∑ ω : Ω, ∑ m : Fin L, (if r (m : ℕ) ω < r ((m : ℕ) + 1) ω then 1 else 0)) +
        (∑ m : Fin L, ∑ ω : Ω, (if E ω = true then 1 else 0)) := by
      have hcomm : (∑ ω : Ω, ∑ m : Fin L, (if r (m : ℕ) ω < r ((m : ℕ) + 1) ω then 1 else 0)) =
          ∑ m : Fin L, ∑ ω : Ω, (if r (m : ℕ) ω < r ((m : ℕ) + 1) ω then 1 else 0) :=
        Finset.sum_comm
      rw [Fintype.sum_prod_type, hcomm, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      dsimp only [bad]
      by_cases h1 : r (m : ℕ) ω < r ((m : ℕ) + 1) ω <;> by_cases h2 : E ω = true <;> simp [h1, h2]
    have hpart1 : ∑ ω : Ω, ∑ m : Fin L, (if r (m : ℕ) ω < r ((m : ℕ) + 1) ω then 1 else 0) ≤
        R * (c ^ q) ^ L := by
      calc ∑ ω : Ω, ∑ m : Fin L, (if r (m : ℕ) ω < r ((m : ℕ) + 1) ω then 1 else 0)
          ≤ ∑ _ω : Ω, R := by
            refine Finset.sum_le_sum fun ω _ => ?_
            have ht := telescope_le (fun k => r k ω) (fun m hm => hmono m hm ω) L (le_refl L)
            have hfin : ∑ m : Fin L, (if r (m : ℕ) ω < r ((m : ℕ) + 1) ω then 1 else 0) =
                ∑ m ∈ Finset.range L, (if r m ω < r (m + 1) ω then 1 else 0) :=
              Fin.sum_univ_eq_sum_range (fun m => if r m ω < r (m + 1) ω then 1 else 0) L
            have hRω := hR ω
            omega
        _ = R * (c ^ q) ^ L := by
            simp [Finset.sum_const, hcardΩ, Nat.mul_comm]
    have hpart2 : ∑ m : Fin L, ∑ ω : Ω, (if E ω = true then 1 else 0) ≤ L * K := by
      have hinner : ∑ ω : Ω, (if E ω = true then 1 else 0) ≤ K := by
        rw [← Finset.card_filter]
        exact hK
      calc ∑ _m : Fin L, ∑ ω : Ω, (if E ω = true then 1 else 0)
          = L * ∑ ω : Ω, (if E ω = true then 1 else 0) := by
            simp [Finset.sum_const]
        _ ≤ L * K := Nat.mul_le_mul_left L hinner
    exact le_trans hsplit (Nat.add_le_add hpart1 hpart2)
  have hsum_cnt : ∑ p : Fin L × Ω, cnt p ≤ (R * (c ^ q) ^ L + L * K) * c ^ q := by
    rw [Fintype.sum_prod_type]
    have h1 : ∑ m : Fin L, ∑ ω : Ω, cnt (m, ω) =
        (∑ m : Fin L, ∑ ω : Ω, (if bad m ω then 1 else 0)) * c ^ q := by
      simp_rw [hrow]
      rw [← Finset.sum_mul]
    rw [h1]
    rw [Fintype.sum_prod_type] at hsum_bad
    exact Nat.mul_le_mul_right (c ^ q) hsum_bad
  have hne : (Finset.univ : Finset (Fin L × Ω)).Nonempty := by
    refine ⟨(⟨0, by omega⟩, fun _ _ => ⟨0, by omega⟩), Finset.mem_univ _⟩
  obtain ⟨⟨m, ω⟩, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin L × Ω)) cnt hne
  refine ⟨m.1, m.2, ω, ?_⟩
  have hmin_sum : cnt (m, ω) * (L * (c ^ q) ^ L) ≤ ∑ p : Fin L × Ω, cnt p := by
    have hcardP : (Finset.univ : Finset (Fin L × Ω)).card = L * (c ^ q) ^ L := by
      simp [hcardΩ]
    calc cnt (m, ω) * (L * (c ^ q) ^ L)
        = ∑ _p : Fin L × Ω, cnt (m, ω) := by
          rw [Finset.sum_const, smul_eq_mul, hcardP, Nat.mul_comm]
      _ ≤ ∑ p : Fin L × Ω, cnt p :=
          Finset.sum_le_sum fun p hp => hmin p hp
  have hgoal : cnt (m, ω) * L * (c ^ q) ^ L ≤ (R * (c ^ q) ^ L + L * K) * c ^ q := by
    calc cnt (m, ω) * L * (c ^ q) ^ L
        = cnt (m, ω) * (L * (c ^ q) ^ L) := by ring
      _ ≤ ∑ p : Fin L × Ω, cnt p := hmin_sum
      _ ≤ (R * (c ^ q) ^ L + L * K) * c ^ q := hsum_cnt
  exact hgoal

end PEqualNP.Outside.L_clb_475_aux

theorem PEqualNP.Outside.L_clb_475 : ∀ (L q c R K : ℕ) (r : ℕ → (Fin L → Fin q → Fin c) → ℕ) (E : (Fin L → Fin q → Fin c) → Bool),
  1 ≤ L → 1 ≤ c →
  (∀ m : ℕ, m < L → ∀ ω : Fin L → Fin q → Fin c, r m ω ≤ r (m + 1) ω) →
  (∀ ω : Fin L → Fin q → Fin c, r L ω ≤ R) →
  (Finset.univ.filter (fun ω : Fin L → Fin q → Fin c => E ω = true)).card ≤ K →
  ∃ m : ℕ, m < L ∧ ∃ ω : Fin L → Fin q → Fin c,
    (Finset.univ.filter (fun χ : Fin q → Fin c =>
      r m (fun i : Fin L => if (i : ℕ) = m then χ else ω i) <
          r (m + 1) (fun i : Fin L => if (i : ℕ) = m then χ else ω i) ∨
        E (fun i : Fin L => if (i : ℕ) = m then χ else ω i) = true)).card * L * (c ^ q) ^ L ≤
      (R * (c ^ q) ^ L + L * K) * c ^ q :=
  PEqualNP.Outside.L_clb_475_aux.solve
