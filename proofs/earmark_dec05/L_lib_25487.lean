import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25487_aux

private lemma card_dvd_of_free_action {α G : Type*} [Fintype α] [Fintype G] [Group G]
    (A : Finset α) (act : G → α → α)
    (h1 : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (hmem : ∀ g, ∀ x ∈ A, act g x ∈ A)
    (hfree : ∀ g, ∀ x ∈ A, act g x = x → g = 1) :
    Fintype.card G ∣ A.card := by
  classical
  letI : MulAction G {x // x ∈ A} :=
    { smul := fun g x => ⟨act g x.1, hmem g x.1 x.2⟩
      one_smul := fun x => Subtype.ext (h1 x.1)
      mul_smul := fun g h x => Subtype.ext (hmul g h x.1) }
  have hstab : ∀ x : {x // x ∈ A}, ∀ g : G, g • x = x → g = 1 := by
    intro x g hg
    exact hfree g x.1 x.2 (congrArg Subtype.val hg)
  let r : Setoid {x // x ∈ A} := MulAction.orbitRel G {x // x ∈ A}
  have hfib : ∀ q : Quotient r,
      (Finset.univ.filter (fun x : {x // x ∈ A} => Quotient.mk r x = q)).card = Fintype.card G := by
    intro q
    obtain ⟨x0, rfl⟩ := Quotient.exists_rep q
    let f : G → {x : {x // x ∈ A} // Quotient.mk r x = Quotient.mk r x0} :=
      fun g => ⟨g • x0, Quotient.sound ⟨g, rfl⟩⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · intro g1 g2 heq
        have hval : g1 • x0 = g2 • x0 := congrArg Subtype.val heq
        have hinv : (g2⁻¹ * g1) • x0 = x0 := by
          rw [mul_smul, hval, inv_smul_smul]
        have h1' : g2⁻¹ * g1 = 1 := hstab x0 (g2⁻¹ * g1) hinv
        exact inv_mul_eq_one.mp h1' |>.symm
      · rintro ⟨x, hx⟩
        obtain ⟨g, hg⟩ := Quotient.exact hx
        exact ⟨g, Subtype.ext hg⟩
    have hcard_eq : Fintype.card G =
        Fintype.card {x : {x // x ∈ A} // Quotient.mk r x = Quotient.mk r x0} :=
      Fintype.card_of_bijective hf_bij
    rw [Fintype.card_subtype] at hcard_eq
    exact hcard_eq.symm
  have hsum : A.card = ∑ q : Quotient r,
      (Finset.univ.filter (fun x : {x // x ∈ A} => Quotient.mk r x = q)).card := by
    rw [← Fintype.card_coe A, ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := Quotient.mk r) (fun _ _ => Finset.mem_univ _)
  rw [hsum]
  simp_rw [hfib]
  rw [Finset.sum_const, smul_eq_mul]
  exact dvd_mul_left _ _

private def validCols (V : Type*) [Fintype V] [DecidableEq V] (adj : V → V → Bool) : Finset (V → Fin 3) :=
  Finset.univ.filter fun c : V → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v

private lemma three_dvd_colorings {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (hne : Nonempty V) :
    3 ∣ (validCols V adj).card := by
  let A := validCols V adj
  have hcard : Fintype.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have hdvd : Fintype.card (Multiplicative (ZMod 3)) ∣ A.card := by
    apply card_dvd_of_free_action A (fun g c v => c v + Multiplicative.toAdd g)
    · intro c; funext v; simp
    · intro g h c; funext v; simp only [toAdd_mul]; abel
    · intro g c hc
      simp only [A, validCols, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      intro u v hadj heq
      exact hc u v hadj (add_right_cancel heq)
    · intro g c _ hfix
      obtain ⟨v0⟩ := hne
      have hv : c v0 + Multiplicative.toAdd g = c v0 := congrFun hfix v0
      have h0 : Multiplicative.toAdd g = (0 : ZMod 3) := by
        have h1 : c v0 + Multiplicative.toAdd g = c v0 + 0 := by simpa using hv
        exact add_left_cancel h1
      exact Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)
  rwa [hcard] at hdvd

private lemma six_dvd_colorings {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Bool) (u0 v0 : V) (hedge : adj u0 v0 = true) :
    6 ∣ (validCols V adj).card := by
  let A := validCols V adj
  have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  rw [← hcard]
  apply card_dvd_of_free_action A (fun σ c v => σ (c v))
  · intro c; ext v; rfl
  · intro σ τ c; ext v; rfl
  · intro σ c hc
    simp only [A, validCols, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    intro u v hadj heq
    exact hc u v hadj (σ.injective heq)
  · intro σ c hc hfix
    simp only [A, validCols, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have hne : c u0 ≠ c v0 := hc u0 v0 hedge
    have hfu : σ (c u0) = c u0 := congrFun hfix u0
    have hfv : σ (c v0) = c v0 := congrFun hfix v0
    apply Equiv.ext
    intro x
    change σ x = x
    by_cases h1 : x = c u0
    · subst h1; exact hfu
    · by_cases h2 : x = c v0
      · subst h2; exact hfv
      · have hne1 : σ x ≠ c u0 := fun h => h1 (σ.injective (h.trans hfu.symm))
        have hne2 : σ x ≠ c v0 := fun h => h2 (σ.injective (h.trans hfv.symm))
        have h3 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∀ d : Fin 3, d ≠ b → d ≠ c → d = a := by
          decide
        exact h3 x (c u0) (c v0) h1 h2 hne (σ x) hne1 hne2

private lemma solve : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)),
    (∃ v, v ∈ S) → (∃ v, v ∉ S) →
    (∀ u v, u ∈ S → v ∉ S → adj u v = false ∧ adj v u = false) →
    (∃ u v, adj u v = true) →
    18 ∣ (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v).card := by
  intro n adj S ⟨vS, hvS⟩ ⟨vC, hvC⟩ hno ⟨u0, v0, hedge⟩
  let V1 := {x : Fin n // x ∈ S}
  let V2 := {x : Fin n // x ∉ S}
  let adj1 : V1 → V1 → Bool := fun u v => adj u.1 v.1
  let adj2 : V2 → V2 → Bool := fun u v => adj u.1 v.1
  let A := Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v
  let A1 := validCols V1 adj1
  let A2 := validCols V2 adj2
  have hprod : A.card = A1.card * A2.card := by
    rw [← Finset.card_product]
    apply Finset.card_bij (fun c _ => (fun u : V1 => c u.1, fun v : V2 => c v.1))
    · intro c hc
      simp only [A, A1, A2, validCols, adj1, adj2, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product] at hc ⊢
      exact ⟨fun u v h => hc u.1 v.1 h, fun u v h => hc u.1 v.1 h⟩
    · intro c1 _ c2 _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      funext x
      by_cases hx : x ∈ S
      · exact congrFun h1 ⟨x, hx⟩
      · exact congrFun h2 ⟨x, hx⟩
    · rintro ⟨c1, c2⟩ hmem
      simp only [A1, A2, validCols, adj1, adj2, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and] at hmem
      let c : Fin n → Fin 3 := fun x => if hx : x ∈ S then c1 ⟨x, hx⟩ else c2 ⟨x, hx⟩
      refine ⟨c, ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        intro u v hadj
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · simp only [c, hu, hv, ↓reduceDIte]
          exact hmem.1 ⟨u, hu⟩ ⟨v, hv⟩ hadj
        · have := (hno u v hu hv).1
          rw [this] at hadj; cases hadj
        · have := (hno v u hv hu).2
          rw [this] at hadj; cases hadj
        · simp only [c, hu, hv, ↓reduceDIte]
          exact hmem.2 ⟨u, hu⟩ ⟨v, hv⟩ hadj
      · ext u
        · simp [c, u.2]
        · simp [c, u.2]
  change 18 ∣ A.card
  rw [hprod]
  have hne1 : Nonempty V1 := ⟨⟨vS, hvS⟩⟩
  have hne2 : Nonempty V2 := ⟨⟨vC, hvC⟩⟩
  by_cases hu0 : u0 ∈ S
  · have hv0 : v0 ∈ S := by
      by_contra hnv0
      have := (hno u0 v0 hu0 hnv0).1
      rw [this] at hedge; cases hedge
    have h6 : 6 ∣ A1.card := six_dvd_colorings adj1 ⟨u0, hu0⟩ ⟨v0, hv0⟩ hedge
    have h3 : 3 ∣ A2.card := three_dvd_colorings adj2 hne2
    exact mul_dvd_mul h6 h3
  · have hv0 : v0 ∉ S := by
      intro hv0'
      have := (hno v0 u0 hv0' hu0).2
      rw [this] at hedge; cases hedge
    have h3 : 3 ∣ A1.card := three_dvd_colorings adj1 hne1
    have h6 : 6 ∣ A2.card := six_dvd_colorings adj2 ⟨u0, hu0⟩ ⟨v0, hv0⟩ hedge
    have h18 : 3 * 6 ∣ A1.card * A2.card := mul_dvd_mul h3 h6
    exact h18

end PEqualNP.Outside.L_lib_25487_aux

theorem PEqualNP.Outside.L_lib_25487 : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)),
  (∃ v, v ∈ S) → (∃ v, v ∉ S) →
  (∀ u v, u ∈ S → v ∉ S → adj u v = false ∧ adj v u = false) →
  (∃ u v, adj u v = true) →
  18 ∣ (Finset.univ.filter fun c : Fin n → Fin 3 => ∀ u v, adj u v = true → c u ≠ c v).card :=
  PEqualNP.Outside.L_lib_25487_aux.solve
