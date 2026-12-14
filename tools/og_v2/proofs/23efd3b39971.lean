import Mathlib

private lemma linearIndependent_insert_finset
    {α : Type*} [DecidableEq α] {E : Type*} [AddCommGroup E] [Module ℚ E]
    (v : α → E) (S : Finset α) (x : α)
    (hSli : LinearIndependent ℚ (fun u : S => v u.val))
    (hnot : v x ∉ Submodule.span ℚ (Set.range fun u : S => v u.val)) :
    LinearIndependent ℚ (fun u : (insert x S : Finset α) => v u.val) := by
  have hxnotS : x ∉ S := fun hxS => hnot (Submodule.subset_span ⟨⟨x, hxS⟩, rfl⟩)
  rw [Fintype.linearIndependent_iff] at hSli ⊢
  intro g hsum
  let x0 : (insert x S : Finset α) := ⟨x, Finset.mem_insert_self x S⟩
  have hgx0 : g x0 = 0 := by
    by_contra hne
    have hsplit : g x0 • v x + ∑ u ∈ Finset.univ.erase x0, g u • v u.val = 0 := by
      simpa [x0] using (Finset.add_sum_erase Finset.univ (fun u : (insert x S : Finset α) => g u • v u.val) (Finset.mem_univ x0)).trans hsum
    have hvx : v x = (g x0)⁻¹ • (- ∑ u ∈ Finset.univ.erase x0, g u • v u.val) := by
      have : g x0 • v x = - ∑ u ∈ Finset.univ.erase x0, g u • v u.val := eq_neg_of_add_eq_zero_left hsplit
      rw [← this, inv_smul_smul₀ hne]
    apply hnot
    rw [hvx]
    refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ ?_))
    intro u hu
    have hne_u : u ≠ x0 := (Finset.mem_erase.mp hu).1
    have hne_val : u.val ≠ x := fun h => hne_u (Subtype.ext h)
    have huS : u.val ∈ S := (Finset.mem_insert.mp u.property).resolve_left hne_val
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨u.val, huS⟩, rfl⟩)
  have hsumS : ∑ u : S, g ⟨u.val, Finset.mem_insert_of_mem u.property⟩ • v u.val = 0 := by
    have h1 : ∑ u ∈ Finset.univ.erase x0, g u • v u.val = 0 := by
      have := Finset.add_sum_erase Finset.univ (fun u : (insert x S : Finset α) => g u • v u.val) (Finset.mem_univ x0)
      rw [hgx0, zero_smul, zero_add] at this
      exact this.trans hsum
    rw [← h1]
    refine Finset.sum_bij (fun (u : S) _ => (⟨u.val, Finset.mem_insert_of_mem u.property⟩ : (insert x S : Finset α))) ?_ ?_ ?_ ?_
    · intro u _
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hux : u.val = x := congrArg Subtype.val heq
      exact hxnotS (hux ▸ u.property)
    · intro u1 _ u2 _ heq
      exact Subtype.ext (by simpa using congrArg Subtype.val heq)
    · intro u hu
      have hne_val : u.val ≠ x := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
      exact ⟨⟨u.val, (Finset.mem_insert.mp u.property).resolve_left hne_val⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    · intro u _; rfl
  have hS0 := hSli (fun u : S => g ⟨u.val, Finset.mem_insert_of_mem u.property⟩) hsumS
  intro u
  by_cases hux : u.val = x
  · have : u = x0 := Subtype.ext hux
    rw [this]; exact hgx0
  · have huS : u.val ∈ S := (Finset.mem_insert.mp u.property).resolve_left hux
    simpa using hS0 ⟨u.val, huS⟩

private lemma exists_finset_basis_of_finrank_le
    {α : Type*} [DecidableEq α] {E : Type*} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    (P : α → Prop) (v : α → E) (K : Submodule ℚ E)
    (hsub : ∀ x, P x → v x ∈ K)
    (hK : Module.finrank ℚ K ≤ 3) :
    ∃ (S : Finset α), S.card ≤ 3 ∧ (∀ x ∈ S, P x) ∧
      LinearIndependent ℚ (fun x : S => v x.val) ∧
      ∀ x, P x → v x ∈ Submodule.span ℚ (Set.range fun u : S => v u.val) := by
  suffices h : ∀ (d : ℕ) (S : Finset α),
      (∀ x ∈ S, P x) →
      LinearIndependent ℚ (fun x : S => v x.val) →
      S.card + d = 3 →
      ∃ (S' : Finset α), S'.card ≤ 3 ∧ (∀ x ∈ S', P x) ∧
        LinearIndependent ℚ (fun x : S' => v x.val) ∧
        ∀ x, P x → v x ∈ Submodule.span ℚ (Set.range fun u : S' => v u.val) by
    exact h 3 ∅ (by simp) (by simp [linearIndependent_empty_type]) (by simp)
  intro d
  induction d with
  | zero =>
    intro S hSP hSli hcard
    refine ⟨S, by omega, hSP, hSli, ?_⟩
    intro x hxP
    by_contra hnot
    have hnotS : x ∉ S := fun hxS => hnot (Submodule.subset_span ⟨⟨x, hxS⟩, rfl⟩)
    let S1 : Finset α := insert x S
    have hS1_li : LinearIndependent ℚ (fun u : S1 => v u.val) :=
      linearIndependent_insert_finset v S x hSli hnot
    have hS1P : ∀ u : S1, P u.val := by
      intro u
      rcases Finset.mem_insert.mp u.property with hux | huS
      · rw [hux]; exact hxP
      · exact hSP u.val huS
    have hS1_liK : LinearIndependent ℚ (fun u : S1 => (⟨v u.val, hsub u.val (hS1P u)⟩ : K)) := by
      refine LinearIndependent.of_comp K.subtype ?_
      exact hS1_li
    have hle : Fintype.card S1 ≤ Module.finrank ℚ K := hS1_liK.fintype_card_le_finrank
    have hcard4 : Fintype.card S1 = 4 := by
      rw [Fintype.card_coe, Finset.card_insert_of_notMem hnotS]; omega
    omega
  | succ d ih =>
    intro S hSP hSli hcard
    by_cases hall : ∀ x, P x → v x ∈ Submodule.span ℚ (Set.range fun u : S => v u.val)
    · exact ⟨S, by omega, hSP, hSli, hall⟩
    · push_neg at hall
      rcases hall with ⟨x, hxP, hnot⟩
      have hnotS : x ∉ S := fun hxS => hnot (Submodule.subset_span ⟨⟨x, hxS⟩, rfl⟩)
      have hS1P : ∀ u ∈ insert x S, P u := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huS
        · exact hxP
        · exact hSP u huS
      have hS1li : LinearIndependent ℚ (fun u : (insert x S : Finset α) => v u.val) :=
        linearIndependent_insert_finset v S x hSli hnot
      have hS1card : (insert x S).card + d = 3 := by
        rw [Finset.card_insert_of_notMem hnotS]; omega
      exact ih (insert x S) hS1P hS1li hS1card

theorem OG.S8fc4e15380ce9726d6c064e8fe8ad667 : let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let proj := fun (p : V) (i : I) (x : V) (a : I) => p i*x a - p a*x i
let ok := fun (w : List L) (c : I) => ∀ e ∈ w, e.2 = true ∨ e.1 = some c
let test := fun (w : List L) (c : I) =>
  (w.filter fun e => e.1.isNone).length ≤ 1 ∧ w.length ≤ 26 ∧ (w.length ≤ 3 ∨ ¬ ok w c)
let cut := fun (U W : List L → V) (c : I) (n : ℕ) =>
  ∃ (p q : V) (i j : I) (S : Finset (List L)),
  let v := fun (w : List L) (a : I × I) => ((proj p i (U w) a.1 * proj q j (W w) a.2 : ℤ) : ℚ);
  p i ≠ 0 ∧ q j ≠ 0 ∧ S.card = n ∧ (∀ w ∈ S, test w c ∧ ¬ ok w c) ∧
    LinearIndependent ℚ (fun w : S => v w.val) ∧
    ∀ w, test w c → (v w ∉ Submodule.span ℚ (Set.range fun u : S => v u.val) ↔ ok w c);
∀ U W : List L → V,
  (∀ c, ∃ (p q : V) (i j : I) (D : M), p i ≠ 0 ∧ q j ≠ 0 ∧ ∀ w, test w c →
    let x := U w; let y := W w; (∑ a, ∑ b, D a b * proj p i x a * proj q j y b) ≠ 0 ↔ ok w c) →
  ∃ n : I → ℕ, (∀ c, n c ≤ 3) ∧ ∀ c, cut U W c (n c) := by
  dsimp only
  intro U W h
  have hper : ∀ c : Fin 3, ∃ n : ℕ, n ≤ 3 ∧
      ∃ (p q : Fin 3 → ℤ) (i j : Fin 3) (S : Finset (List (Option (Fin 3) × Bool))),
        let v := fun (w : List (Option (Fin 3) × Bool)) (a : Fin 3 × Fin 3) =>
          (((p i * U w a.1 - p a.1 * U w i) * (q j * W w a.2 - q a.2 * W w j) : ℤ) : ℚ)
        p i ≠ 0 ∧ q j ≠ 0 ∧ S.card = n ∧
        (∀ w ∈ S, ((w.filter fun e => e.1.isNone).length ≤ 1 ∧ w.length ≤ 26 ∧ (w.length ≤ 3 ∨ ¬ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) ∧ ¬ ∀ e ∈ w, e.2 = true ∨ e.1 = some c) ∧
        LinearIndependent ℚ (fun w : S => v w.val) ∧
        ∀ w, ((w.filter fun e => e.1.isNone).length ≤ 1 ∧ w.length ≤ 26 ∧ (w.length ≤ 3 ∨ ¬ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) →
          (v w ∉ Submodule.span ℚ (Set.range fun u : S => v u.val) ↔ ∀ e ∈ w, e.2 = true ∨ e.1 = some c) := by
    intro c
    rcases h c with ⟨p, q, i, j, D, hpi, hqj, hD⟩
    let v : List (Option (Fin 3) × Bool) → (Fin 3 × Fin 3 → ℚ) := fun w a =>
      (((p i * U w a.1 - p a.1 * U w i) * (q j * W w a.2 - q a.2 * W w j) : ℤ) : ℚ)
    let φ : (Fin 3 × Fin 3 → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun f => ∑ a : Fin 3, ∑ b : Fin 3, (D a b : ℚ) * f (a, b)
        map_add' := fun f g => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r f => by simp [Finset.mul_sum, mul_left_comm] }
    have hφv : ∀ w, φ (v w) = ((∑ a : Fin 3, ∑ b : Fin 3, D a b * (p i * U w a - p a * U w i) * (q j * W w b - q b * W w j) : ℤ) : ℚ) := by
      intro w
      simp only [φ, v, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum, Int.cast_mul, mul_assoc]
    let T : Finset (Fin 3 × Fin 3) := Finset.univ.filter (fun a : Fin 3 × Fin 3 => a.1 ≠ i ∧ a.2 ≠ j)
    let K : Submodule ℚ (Fin 3 × Fin 3 → ℚ) :=
      { carrier := {f | ∀ a : Fin 3 × Fin 3, a ∉ T → f a = 0}
        add_mem' := fun ha hb a hna => by simp [ha a hna, hb a hna]
        zero_mem' := fun a _ => rfl
        smul_mem' := fun r f hf a hna => by simp [hf a hna] }
    have hvK : ∀ w, v w ∈ K := by
      intro w a hna
      have hor : a.1 = i ∨ a.2 = j := by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hna
        exact hna
      rcases hor with h1 | h2
      · simp [v, h1]
      · simp [v, h2]
    let K0 : Submodule ℚ (Fin 3 × Fin 3 → ℚ) := K ⊓ LinearMap.ker φ
    have hK_le : Module.finrank ℚ K ≤ 4 := by
      let res : K →ₗ[ℚ] (T → ℚ) :=
        { toFun := fun f a => f.val a.val
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective res := by
        intro f g hfg
        ext a
        by_cases ha : a ∈ T
        · exact congrFun hfg ⟨a, ha⟩
        · rw [f.property a ha, g.property a ha]
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      have hcardT : Fintype.card T = 4 := by
        rw [Fintype.card_coe]
        have hT : T = Finset.univ.erase i ×ˢ Finset.univ.erase j := by
          ext ⟨a, b⟩; simp [T]
        rw [hT, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp
      rw [Module.finrank_fintype_fun_eq_card, hcardT] at hle
      exact hle
    have hK0_lt : K0 < K := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro heq
      have hnil_mem : v [] ∈ K0 := by rw [heq]; exact hvK []
      have hnil_ker : φ (v []) = 0 := hnil_mem.2
      have hnil_ok : (∑ a : Fin 3, ∑ b : Fin 3, D a b * (p i * U [] a - p a * U [] i) * (q j * W [] b - q b * W [] j)) ≠ 0 :=
        (hD [] (by simp)).mpr (by simp)
      rw [hφv] at hnil_ker
      exact hnil_ok (Int.cast_eq_zero.mp hnil_ker)
    have hK0_le3 : Module.finrank ℚ K0 ≤ 3 := by
      have hlt : Module.finrank ℚ K0 < Module.finrank ℚ K := Submodule.finrank_lt_finrank_of_lt hK0_lt
      omega
    let Pbad : List (Option (Fin 3) × Bool) → Prop := fun w =>
      ((w.filter fun e => e.1.isNone).length ≤ 1 ∧ w.length ≤ 26 ∧ (w.length ≤ 3 ∨ ¬ ∀ e ∈ w, e.2 = true ∨ e.1 = some c)) ∧
      ¬ ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    have hbad_sub : ∀ w, Pbad w → v w ∈ K0 := by
      intro w ⟨htw, hnok⟩
      refine ⟨hvK w, ?_⟩
      change φ (v w) = 0
      rw [hφv]
      have h0 : (∑ a : Fin 3, ∑ b : Fin 3, D a b * (p i * U w a - p a * U w i) * (q j * W w b - q b * W w j)) = 0 := by
        by_contra hne
        exact hnok ((hD w htw).mp hne)
      simp [h0]
    rcases exists_finset_basis_of_finrank_le Pbad v K0 hbad_sub hK0_le3 with ⟨S, hScard, hSP, hSli, hSspan⟩
    refine ⟨S.card, hScard, p, q, i, j, S, hpi, hqj, rfl, hSP, hSli, ?_⟩
    intro w htw
    constructor
    · intro hnot
      by_contra hnok
      exact hnot (hSspan w ⟨htw, hnok⟩)
    · intro hok hmem
      have hle_ker : Submodule.span ℚ (Set.range fun u : S => v u.val) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro _ ⟨u, rfl⟩
        exact (hbad_sub u.val (hSP u.val u.property)).2
      have h0 : φ (v w) = 0 := hle_ker hmem
      rw [hφv] at h0
      exact (hD w htw).mpr hok (Int.cast_eq_zero.mp h0)
  choose n hn_le hcut using hper
  exact ⟨n, hn_le, hcut⟩
