import Mathlib

namespace RescaleBlocks

lemma finset_gcd_mul_left {α : Type*} [DecidableEq α] (s : Finset α) (c : ℕ) (f : α → ℕ) :
    (s.gcd fun x => c * f x) = c * s.gcd f := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp [Finset.gcd_insert, ih, Nat.gcd_mul_left]

lemma finset_gcd_mul_right {α : Type*} [DecidableEq α] (s : Finset α) (c : ℕ) (f : α → ℕ) :
    (s.gcd fun x => f x * c) = s.gcd f * c := by
  simp_rw [mul_comm (f _) c]
  rw [finset_gcd_mul_left, mul_comm]

lemma finset_gcd_prod_mul {α β : Type*} [Fintype α] [Fintype β] (f : α → ℕ) (g : β → ℕ) :
    (Finset.univ.gcd fun ij : α × β => f ij.1 * g ij.2) =
      (Finset.univ.gcd f) * (Finset.univ.gcd g) := by
  classical
  apply Nat.dvd_antisymm
  · have h1 : ∀ i : α, (Finset.univ.gcd fun ij : α × β => f ij.1 * g ij.2) ∣
        f i * Finset.univ.gcd g := by
      intro i
      rw [← finset_gcd_mul_left]
      exact Finset.dvd_gcd fun j _ => Finset.gcd_dvd (Finset.mem_univ (i, j))
    rw [← finset_gcd_mul_right]
    exact Finset.dvd_gcd fun i _ => h1 i
  · exact Finset.dvd_gcd fun ij _ =>
      mul_dvd_mul (Finset.gcd_dvd (Finset.mem_univ ij.1)) (Finset.gcd_dvd (Finset.mem_univ ij.2))

lemma finset_gcd_prod_eq_gcd_gcd {α β : Type*} [Fintype α] [Fintype β] (h : α → β → ℕ) :
    (Finset.univ.gcd fun ij : α × β => h ij.1 ij.2) =
      Finset.univ.gcd (fun j : β => Finset.univ.gcd fun i : α => h i j) := by
  apply Nat.dvd_antisymm
  · exact Finset.dvd_gcd fun j _ => Finset.dvd_gcd fun i _ => Finset.gcd_dvd (Finset.mem_univ (i, j))
  · exact Finset.dvd_gcd fun ij _ =>
      dvd_trans (Finset.gcd_dvd (Finset.mem_univ ij.2)) (Finset.gcd_dvd (Finset.mem_univ ij.1))

lemma div_gcd_dvd_iff {a b m : ℕ} (ha : 0 < a) :
    a / Nat.gcd a b ∣ m ↔ a ∣ m * b := by
  set d := Nat.gcd a b
  have hd_dvd_a : d ∣ a := Nat.gcd_dvd_left a b
  have hd_dvd_b : d ∣ b := Nat.gcd_dvd_right a b
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_a ha
  have hcop : Nat.Coprime (a / d) (b / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have ha_eq : d * (a / d) = a := Nat.mul_div_cancel' hd_dvd_a
  have hb_eq : d * (b / d) = b := Nat.mul_div_cancel' hd_dvd_b
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k * (b / d), ?_⟩
    calc a / d * k * b = a / d * k * (d * (b / d)) := by rw [hb_eq]
      _ = d * (a / d) * (k * (b / d)) := by ring
      _ = a * (k * (b / d)) := by rw [ha_eq]
  · intro h
    have h1 : d * (a / d) ∣ d * (m * (b / d)) := by
      have hmb : d * (m * (b / d)) = m * b := by
        calc d * (m * (b / d)) = m * (d * (b / d)) := by ring
          _ = m * b := by rw [hb_eq]
      rw [ha_eq, hmb]; exact h
    have h2 : a / d ∣ m * (b / d) := Nat.dvd_of_mul_dvd_mul_left hd_pos h1
    exact hcop.dvd_of_dvd_mul_right h2

lemma rat_mul_int_eq_int {a b : ℤ} {z : ℚ} (h : (a : ℚ) * z = (b : ℚ)) :
    a.natAbs * z.num.natAbs = b.natAbs * z.den := by
  have hden_ne : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
  have h1 : (a : ℚ) * ((z.num : ℚ) / (z.den : ℚ)) = (b : ℚ) := by
    rwa [Rat.num_div_den]
  have h2 : ((a * z.num : ℤ) : ℚ) = ((b * (z.den : ℤ) : ℤ) : ℚ) := by
    push_cast
    have := congrArg (fun x => x * (z.den : ℚ)) h1
    rw [mul_assoc, div_mul_cancel₀ _ hden_ne] at this
    exact this
  have h3 : a * z.num = b * (z.den : ℤ) := Int.cast_injective h2
  have h4 := congrArg Int.natAbs h3
  simpa [Int.natAbs_mul] using h4

lemma integral_mul_iff_den_dvd (m : ℕ) (z : ℚ) :
    (∃ a : ℤ, (m : ℚ) * z = (a : ℚ)) ↔ z.den ∣ m := by
  constructor
  · rintro ⟨a, ha⟩
    have h1 : ((m : ℤ) : ℚ) * z = (a : ℚ) := by simpa using ha
    have h2 := rat_mul_int_eq_int h1
    simp only [Int.natAbs_natCast] at h2
    have hdvd : z.den ∣ m * z.num.natAbs := ⟨a.natAbs, by rw [h2, mul_comm]⟩
    exact z.reduced.symm.dvd_of_dvd_mul_right hdvd
  · rintro ⟨k, hk⟩
    refine ⟨(k : ℤ) * z.num, ?_⟩
    have hden_ne : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.den_nz
    conv_lhs => rw [← Rat.num_div_den z, hk]
    push_cast
    field_simp [hden_ne]

lemma integral_of_den_eq_one {z : ℚ} (h : z.den = 1) : ∃ a : ℤ, z = (a : ℚ) :=
  ⟨z.num, by rw [← Rat.num_div_den z, h]; simp⟩

end RescaleBlocks

theorem OG.S0b3fc55a37645fdea594e27c5c11015b : ∀ (U V S T : Type) [Fintype U] [Fintype V] [Fintype S] [Fintype T]
  (D : U → V → ℤ) (P : U → T → ℤ) (Q : S → V → ℤ)
  (u : U → ℚ) (v : V → ℚ) (s : S → ℚ) (t : T → ℚ),
  let g := Finset.univ.gcd fun ij : U × V => (D ij.1 ij.2).natAbs
  let p := Finset.univ.gcd fun ij : U × T => (P ij.1 ij.2).natAbs
  let q := Finset.univ.gcd fun ij : S × V => (Q ij.1 ij.2).natAbs
  let step := g / Nat.gcd g (p*q)
  let integral := fun z : ℚ => ∃ a : ℤ, z = (a : ℚ)
  let realizable := fun m : ℕ =>
    ∃ (a : U → ℤ) (b : V → ℤ) (c : S → ℤ) (d : T → ℤ),
      (∀ i j, (m : ℤ) * D i j = a i * b j) ∧
      (∀ i j, (m : ℤ) * P i j = a i * d j) ∧
      (∀ i j, (m : ℤ) * Q i j = c i * b j)
  0 < g → (∀ i j, (D i j : ℚ) = u i * v j) →
  (∀ i j, (P i j : ℚ) = u i * t j) →
  (∀ i j, (Q i j : ℚ) = s i * v j) →
  ∃ r : ℚ, r ≠ 0 ∧ (∀ i, integral (r * u i)) ∧ (∀ i, integral (r * s i)) ∧
    ∀ m : ℕ, 0 < m →
      (step ∣ m ↔ (∀ j, integral ((m : ℚ) * v j / r)) ∧
                  (∀ j, integral ((m : ℚ) * t j / r))) ∧
      (step ∣ m ↔ realizable m) := by
  classical
  intro U V S T _ _ _ _ D P Q u v s t
  dsimp only
  intro hg hD hP hQ
  set g := Finset.univ.gcd fun ij : U × V => (D ij.1 ij.2).natAbs
  set p := Finset.univ.gcd fun ij : U × T => (P ij.1 ij.2).natAbs
  set q := Finset.univ.gcd fun ij : S × V => (Q ij.1 ij.2).natAbs
  set step := g / Nat.gcd g (p * q)
  have hex : ∃ ij : U × V, D ij.1 ij.2 ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hg0 : g = 0 := by
      change (Finset.univ.gcd fun ij : U × V => (D ij.1 ij.2).natAbs) = 0
      rw [Finset.gcd_eq_zero_iff]
      intro ij _
      simp [hall ij]
    omega
  obtain ⟨⟨i0, j0⟩, hD0⟩ := hex
  have hD0_q : (D i0 j0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD0
  have hv0 : v j0 ≠ 0 := by
    intro hv; rw [hD i0 j0, hv, mul_zero] at hD0_q; exact hD0_q rfl
  have hu0 : u i0 ≠ 0 := by
    intro hu; rw [hD i0 j0, hu, zero_mul] at hD0_q; exact hD0_q rfl
  let hDcol := Finset.univ.gcd fun i : U => (D i j0).natAbs
  let hQcol := Finset.univ.gcd fun k : S => (Q k j0).natAbs
  let h := Nat.gcd hDcol hQcol
  have hhD_pos : 0 < hDcol := by
    by_contra h0
    have hz : hDcol = 0 := Nat.eq_zero_of_not_pos h0
    have hd : hDcol ∣ (D i0 j0).natAbs := Finset.gcd_dvd (Finset.mem_univ i0)
    rw [hz, zero_dvd_iff, Int.natAbs_eq_zero] at hd
    exact hD0 hd
  have hh_pos : 0 < h := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left hDcol hQcol) hhD_pos
  have hh_ne : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hh_pos)
  let a0 : U → ℤ := fun i => D i j0 / (h : ℤ)
  let c0 : S → ℤ := fun k => Q k j0 / (h : ℤ)
  have ha0_mul : ∀ i : U, (h : ℤ) * a0 i = D i j0 := by
    intro i
    have hd1 : h ∣ (D i j0).natAbs :=
      dvd_trans (Nat.gcd_dvd_left hDcol hQcol) (Finset.gcd_dvd (Finset.mem_univ i))
    have hd2 : (h : ℤ) ∣ D i j0 := Int.ofNat_dvd_left.mpr hd1
    exact Int.mul_ediv_cancel' hd2
  have hc0_mul : ∀ k : S, (h : ℤ) * c0 k = Q k j0 := by
    intro k
    have hd1 : h ∣ (Q k j0).natAbs :=
      dvd_trans (Nat.gcd_dvd_right hDcol hQcol) (Finset.gcd_dvd (Finset.mem_univ k))
    have hd2 : (h : ℤ) ∣ Q k j0 := Int.ofNat_dvd_left.mpr hd1
    exact Int.mul_ediv_cancel' hd2
  let ga := Finset.univ.gcd fun i : U => (a0 i).natAbs
  let gc := Finset.univ.gcd fun k : S => (c0 k).natAbs
  have hga_pos : 0 < ga := by
    by_contra h0
    have hz : ga = 0 := Nat.eq_zero_of_not_pos h0
    have hd : ga ∣ (a0 i0).natAbs := Finset.gcd_dvd (Finset.mem_univ i0)
    rw [hz, zero_dvd_iff, Int.natAbs_eq_zero] at hd
    have := ha0_mul i0; rw [hd, mul_zero] at this; exact hD0 this.symm
  have hga_mul : h * ga = hDcol := by
    rw [← RescaleBlocks.finset_gcd_mul_left]
    apply Finset.gcd_congr rfl
    intro i _
    have := congrArg Int.natAbs (ha0_mul i)
    simpa [Int.natAbs_mul] using this
  have hgc_mul : h * gc = hQcol := by
    rw [← RescaleBlocks.finset_gcd_mul_left]
    apply Finset.gcd_congr rfl
    intro k _
    have := congrArg Int.natAbs (hc0_mul k)
    simpa [Int.natAbs_mul] using this
  have hcop_ac : Nat.Coprime ga gc := by
    unfold Nat.Coprime
    apply Nat.eq_of_mul_eq_mul_left hh_pos
    rw [mul_one, ← Nat.gcd_mul_left, hga_mul, hgc_mul]
  let r : ℚ := v j0 / (h : ℚ)
  have hr_ne : r ≠ 0 := div_ne_zero hv0 hh_ne
  have hru : ∀ i : U, r * u i = (a0 i : ℚ) := by
    intro i
    have h1 : (h : ℚ) * (a0 i : ℚ) = (D i j0 : ℚ) := by exact_mod_cast ha0_mul i
    rw [hD i j0] at h1
    change v j0 / (h : ℚ) * u i = (a0 i : ℚ)
    rw [div_mul_eq_mul_div, div_eq_iff hh_ne, mul_comm (v j0), ← h1, mul_comm]
  have hrs : ∀ k : S, r * s k = (c0 k : ℚ) := by
    intro k
    have h1 : (h : ℚ) * (c0 k : ℚ) = (Q k j0 : ℚ) := by exact_mod_cast hc0_mul k
    rw [hQ k j0] at h1
    change v j0 / (h : ℚ) * s k = (c0 k : ℚ)
    rw [div_mul_eq_mul_div, div_eq_iff hh_ne, mul_comm (v j0), ← h1, mul_comm]
  let y : V → ℚ := fun j => v j / r
  let w : T → ℚ := fun l => t l / r
  have hD_ay : ∀ i j, (a0 i : ℚ) * y j = (D i j : ℚ) := by
    intro i j
    rw [← hru i, hD i j]
    change (r * u i) * (v j / r) = u i * v j
    field_simp [hr_ne]
  have hP_aw : ∀ i l, (a0 i : ℚ) * w l = (P i l : ℚ) := by
    intro i l
    rw [← hru i, hP i l]
    change (r * u i) * (t l / r) = u i * t l
    field_simp [hr_ne]
  have hQ_cy : ∀ k j, (c0 k : ℚ) * y j = (Q k j : ℚ) := by
    intro k j
    rw [← hrs k, hQ k j]
    change (r * s k) * (v j / r) = s k * v j
    field_simp [hr_ne]
  have hy_den : ∀ j : V, (y j).den = 1 := by
    intro j
    have hd_a : (y j).den ∣ ga := by
      apply Finset.dvd_gcd
      intro i _
      have h1 := RescaleBlocks.rat_mul_int_eq_int (hD_ay i j)
      have hdvd : (y j).den ∣ (a0 i).natAbs * (y j).num.natAbs := ⟨(D i j).natAbs, by rw [h1, mul_comm]⟩
      exact (y j).reduced.symm.dvd_of_dvd_mul_right hdvd
    have hd_c : (y j).den ∣ gc := by
      apply Finset.dvd_gcd
      intro k _
      have h1 := RescaleBlocks.rat_mul_int_eq_int (hQ_cy k j)
      have hdvd : (y j).den ∣ (c0 k).natAbs * (y j).num.natAbs := ⟨(Q k j).natAbs, by rw [h1, mul_comm]⟩
      exact (y j).reduced.symm.dvd_of_dvd_mul_right hdvd
    have hd1 : (y j).den ∣ Nat.gcd ga gc := Nat.dvd_gcd hd_a hd_c
    rw [hcop_ac] at hd1
    exact Nat.dvd_one.mp hd1
  let b0 : V → ℤ := fun j => (y j).num
  have hy_eq : ∀ j : V, y j = (b0 j : ℚ) := by
    intro j
    rw [← Rat.num_div_den (y j), hy_den j]; simp [b0]
  have hD_int : ∀ i j, D i j = a0 i * b0 j := by
    intro i j
    apply Int.cast_injective (α := ℚ)
    push_cast; rw [← hy_eq j, hD_ay i j]
  have hQ_int : ∀ k j, Q k j = c0 k * b0 j := by
    intro k j
    apply Int.cast_injective (α := ℚ)
    push_cast; rw [← hy_eq j, hQ_cy k j]
  let gb := Finset.univ.gcd fun j : V => (b0 j).natAbs
  have hg_eq : g = ga * gb := by
    rw [← RescaleBlocks.finset_gcd_prod_mul]
    apply Finset.gcd_congr rfl
    intro ij _
    rw [hD_int ij.1 ij.2, Int.natAbs_mul]
  have hq_eq : q = gc * gb := by
    rw [← RescaleBlocks.finset_gcd_prod_mul]
    apply Finset.gcd_congr rfl
    intro kj _
    rw [hQ_int kj.1 kj.2, Int.natAbs_mul]
  have hgb_pos : 0 < gb := by
    by_contra h0
    have hz : gb = 0 := Nat.eq_zero_of_not_pos h0
    rw [hz, mul_zero] at hg_eq; omega
  have hstep_eq : step = ga / Nat.gcd ga p := by
    change g / Nat.gcd g (p * q) = ga / Nat.gcd ga p
    rw [hg_eq, hq_eq]
    have hmul_assoc : p * (gc * gb) = (p * gc) * gb := by ring
    rw [hmul_assoc, Nat.gcd_mul_right]
    have hcop_rev : Nat.gcd ga (p * gc) = Nat.gcd ga p := by
      rw [mul_comm p gc]
      exact hcop_ac.symm.gcd_mul_left_cancel_right p
    rw [hcop_rev, Nat.mul_div_mul_right _ _ hgb_pos]
  have hw_col : ∀ (m : ℕ) (l : T),
      (∃ a : ℤ, (m : ℚ) * t l / r = (a : ℚ)) ↔
        ga ∣ m * (Finset.univ.gcd fun i : U => (P i l).natAbs) := by
    intro m l
    have hrew : (m : ℚ) * t l / r = (m : ℚ) * w l := by
      change (m : ℚ) * t l / r = (m : ℚ) * (t l / r); ring
    rw [hrew, RescaleBlocks.integral_mul_iff_den_dvd]
    set pl := Finset.univ.gcd fun i : U => (P i l).natAbs
    have hprod_eq : ga * (w l).num.natAbs = pl * (w l).den := by
      rw [← RescaleBlocks.finset_gcd_mul_right, ← RescaleBlocks.finset_gcd_mul_right]
      apply Finset.gcd_congr rfl
      intro i _
      exact RescaleBlocks.rat_mul_int_eq_int (hP_aw i l)
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k * (w l).num.natAbs, ?_⟩
      calc m * pl = (w l).den * k * pl := by rw [hk]
        _ = k * (pl * (w l).den) := by ring
        _ = k * (ga * (w l).num.natAbs) := by rw [hprod_eq]
        _ = ga * (k * (w l).num.natAbs) := by ring
    · rintro ⟨k, hk⟩
      have h1 : ga * ((w l).den * k) = ga * (m * (w l).num.natAbs) := by
        calc ga * ((w l).den * k) = (w l).den * (ga * k) := by ring
          _ = (w l).den * (m * pl) := by rw [← hk]
          _ = m * (pl * (w l).den) := by ring
          _ = m * (ga * (w l).num.natAbs) := by rw [hprod_eq]
          _ = ga * (m * (w l).num.natAbs) := by ring
      have h2 : (w l).den * k = m * (w l).num.natAbs := Nat.eq_of_mul_eq_mul_left hga_pos h1
      have hdvd : (w l).den ∣ m * (w l).num.natAbs := ⟨k, h2.symm⟩
      exact (w l).reduced.symm.dvd_of_dvd_mul_right hdvd
  refine ⟨r, hr_ne, fun i => ⟨a0 i, hru i⟩, fun k => ⟨c0 k, hrs k⟩, ?_⟩
  intro m hm
  have hfirst : step ∣ m ↔ (∀ j : V, ∃ a : ℤ, (m : ℚ) * v j / r = (a : ℚ)) ∧
      (∀ l : T, ∃ a : ℤ, (m : ℚ) * t l / r = (a : ℚ)) := by
    rw [hstep_eq, RescaleBlocks.div_gcd_dvd_iff hga_pos]
    constructor
    · intro hdiv
      refine ⟨?_, ?_⟩
      · intro j
        refine ⟨(m : ℤ) * b0 j, ?_⟩
        have : (m : ℚ) * v j / r = (m : ℚ) * y j := by change _ = (m : ℚ) * (v j / r); ring
        rw [this, hy_eq j]; push_cast; ring
      · intro l
        rw [hw_col m l]
        have hp_dvd : p ∣ Finset.univ.gcd fun i : U => (P i l).natAbs :=
          Finset.dvd_gcd fun i _ => Finset.gcd_dvd (Finset.mem_univ (i, l))
        exact dvd_trans hdiv (mul_dvd_mul_left m hp_dvd)
    · rintro ⟨_, hT⟩
      have hall : ∀ l : T, ga ∣ m * (Finset.univ.gcd fun i : U => (P i l).natAbs) :=
        fun l => (hw_col m l).mp (hT l)
      have hp_eq : p = Finset.univ.gcd (fun l : T => Finset.univ.gcd fun i : U => (P i l).natAbs) :=
        RescaleBlocks.finset_gcd_prod_eq_gcd_gcd (fun i l => (P i l).natAbs)
      rw [hp_eq, ← RescaleBlocks.finset_gcd_mul_left]
      exact Finset.dvd_gcd fun l _ => hall l
  refine ⟨hfirst, ?_⟩
  constructor
  · intro hdiv
    obtain ⟨hv_int, ht_int⟩ := hfirst.mp hdiv
    choose b hb using hv_int
    choose d hd using ht_int
    refine ⟨a0, b, c0, d, ?_, ?_, ?_⟩
    · intro i j
      apply Int.cast_injective (α := ℚ)
      push_cast; rw [← hru i, ← hb j, hD i j]; field_simp [hr_ne]
    · intro i l
      apply Int.cast_injective (α := ℚ)
      push_cast; rw [← hru i, ← hd l, hP i l]; field_simp [hr_ne]
    · intro k j
      apply Int.cast_injective (α := ℚ)
      push_cast; rw [← hrs k, ← hb j, hQ k j]; field_simp [hr_ne]
  · rintro ⟨a, b, c, d, hDm, hPm, hQm⟩
    let A := Finset.univ.gcd fun i : U => (a i).natAbs
    let B := Finset.univ.gcd fun j : V => (b j).natAbs
    let C := Finset.univ.gcd fun k : S => (c k).natAbs
    let E := Finset.univ.gcd fun l : T => (d l).natAbs
    have hmg : m * g = A * B := by
      rw [← RescaleBlocks.finset_gcd_mul_left, ← RescaleBlocks.finset_gcd_prod_mul]
      apply Finset.gcd_congr rfl
      intro ij _
      have := congrArg Int.natAbs (hDm ij.1 ij.2)
      simpa [Int.natAbs_mul] using this
    have hmp : m * p = A * E := by
      rw [← RescaleBlocks.finset_gcd_mul_left, ← RescaleBlocks.finset_gcd_prod_mul]
      apply Finset.gcd_congr rfl
      intro il _
      have := congrArg Int.natAbs (hPm il.1 il.2)
      simpa [Int.natAbs_mul] using this
    have hmq : m * q = C * B := by
      rw [← RescaleBlocks.finset_gcd_mul_left, ← RescaleBlocks.finset_gcd_prod_mul]
      apply Finset.gcd_congr rfl
      intro kj _
      have := congrArg Int.natAbs (hQm kj.1 kj.2)
      simpa [Int.natAbs_mul] using this
    have hmul : m * (m * (p * q)) = m * (g * (C * E)) := by
      calc m * (m * (p * q)) = (m * p) * (m * q) := by ring
        _ = (A * E) * (C * B) := by rw [hmp, hmq]
        _ = (A * B) * (C * E) := by ring
        _ = (m * g) * (C * E) := by rw [← hmg]
        _ = m * (g * (C * E)) := by ring
    have hcancel : m * (p * q) = g * (C * E) := Nat.eq_of_mul_eq_mul_left hm hmul
    have hdvd : g ∣ m * (p * q) := ⟨C * E, hcancel⟩
    exact (RescaleBlocks.div_gcd_dvd_iff hg).mpr hdvd
