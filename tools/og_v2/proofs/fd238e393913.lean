import Mathlib

private lemma exists_functional_avoid_one
    {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : Submodule ℚ E) (x : E) (hx : x ∉ B) :
    ∃ ψ : E →ₗ[ℚ] ℚ, B ≤ LinearMap.ker ψ ∧ ψ x ≠ 0 := by
  let q := B.mkQ
  have hqx : q x ≠ 0 := by
    intro h0
    exact hx ((Submodule.Quotient.mk_eq_zero B).mp h0)
  let b := Module.Basis.ofVectorSpace ℚ (E ⧸ B)
  have hrep : b.repr (q x) ≠ 0 := by
    intro h0
    exact hqx (b.repr.injective (by simpa using h0))
  obtain ⟨i, hi⟩ : ∃ i, b.repr (q x) i ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hrep
    ext i
    exact hall i
  refine ⟨(Finsupp.lapply i).comp (b.repr.toLinearMap.comp q), ?_, hi⟩
  intro y hy
  change b.repr (q y) i = 0
  have hqy : q y = 0 := (Submodule.Quotient.mk_eq_zero B).mpr hy
  simp [hqy]

private lemma exists_functional_avoid_finset
    {E : Type*} [AddCommGroup E] [Module ℚ E]
    (B : Submodule ℚ E) (F : Finset E) (hF : ∀ x ∈ F, x ∉ B) :
    ∃ φ : E →ₗ[ℚ] ℚ, B ≤ LinearMap.ker φ ∧ ∀ x ∈ F, φ x ≠ 0 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, by simp⟩
  | @insert x s hx ih =>
    have hs : ∀ y ∈ s, y ∉ B := fun y hy => hF y (Finset.mem_insert_of_mem hy)
    obtain ⟨φ1, hB1, hne1⟩ := ih hs
    obtain ⟨φ2, hB2, hne2⟩ := exists_functional_avoid_one B x (hF x (Finset.mem_insert_self x s))
    let bad : Finset ℚ := (insert x s).image (fun y => -(φ1 y) / (φ2 y))
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨φ1 + t • φ2, ?_, ?_⟩
    · intro y hy
      change φ1 y + t * φ2 y = 0
      have h1 : φ1 y = 0 := hB1 hy
      have h2 : φ2 y = 0 := hB2 hy
      simp [h1, h2]
    · intro y hy hzero
      change φ1 y + t * φ2 y = 0 at hzero
      by_cases h2 : φ2 y = 0
      · have hne_xy : y ≠ x := fun h => hne2 (h ▸ h2)
        have hys : y ∈ s := (Finset.mem_insert.mp hy).resolve_left hne_xy
        have h1 : φ1 y = 0 := by simpa [h2] using hzero
        exact hne1 y hys h1
      · have ht_eq : t = -(φ1 y) / (φ2 y) := by
          field_simp [h2]
          linarith
        exact ht (ht_eq ▸ Finset.mem_image_of_mem _ hy)

theorem OG.S8ccff00fd54579ed30806eaa1ad7ef4b : let I := Fin 3
let L := Option (Fin 3) × Bool
let valid := fun (w : List L) => (w.filter fun e => e.1.isNone).length ≤ 1 ∧ w.length ≤ 3
let good := fun (c : I) (w : List L) => ∀ e ∈ w, e.2 = true ∨ e.1 = some c
let X:=I → I → ℚ
∀ v:List L→X,
let K:=Submodule.span ℚ (v '' {w | valid w ∧ ∀c,¬good c w})
let axis:=fun c:Fin 3=>Submodule.span ℚ (Set.range fun i:{i:Fin 3 // i≠c}=>v [(some i.val,false)])
let sees:=fun H:Submodule ℚ X=>∀w,valid w → ∀c,(v w ∉ H ⊔ axis c ↔ good c w);
¬ (∃ (c:Fin 3) (w:List L),valid w ∧ good c w ∧
 v w ∈ Submodule.span ℚ (v '' {u | valid u ∧ ¬good c u})) → (Module.finrank ℚ K < 6 ∧ ∃ H:Submodule ℚ X,
 K ≤ H ∧ Module.finrank ℚ H = 6 ∧ sees H) ∨ (Module.finrank ℚ K = 6 ∧ sees K) := by
  classical
  dsimp only
  intro v hnot
  let L := Option (Fin 3) × Bool
  let valid : List L → Prop := fun w => (w.filter fun e => e.1.isNone).length ≤ 1 ∧ w.length ≤ 3
  let good : Fin 3 → List L → Prop := fun c w => ∀ e ∈ w, e.2 = true ∨ e.1 = some c
  let X := Fin 3 → Fin 3 → ℚ
  let B : Fin 3 → Submodule ℚ X := fun c => Submodule.span ℚ (v '' {u | valid u ∧ ¬ good c u})
  have hdisj : ∀ (c : Fin 3) (w : List L), valid w → good c w → v w ∉ B c := by
    intro c w hv hg hmem
    exact hnot ⟨c, w, hv, hg, hmem⟩
  let W0 : Finset (List L) := {[]}
  let W1 : Finset (List L) := Finset.univ.image (fun a : L => [a])
  let W2 : Finset (List L) := (Finset.univ : Finset (L × L)).image (fun p => [p.1, p.2])
  let W3 : Finset (List L) := (Finset.univ : Finset (L × L × L)).image (fun p => [p.1, p.2.1, p.2.2])
  let Wall : Finset (List L) := W0 ∪ W1 ∪ W2 ∪ W3
  have hWall : ∀ w : List L, w.length ≤ 3 → w ∈ Wall := by
    intro w hw
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
    · simp [Wall, W0]
    · simp [Wall, W1]
    · simp [Wall, W2]
    · simp [Wall, W3]
    · simp at hw; omega
  have hφ_ex : ∀ c : Fin 3, ∃ φ : X →ₗ[ℚ] ℚ,
      B c ≤ LinearMap.ker φ ∧ ∀ w, valid w → good c w → φ (v w) ≠ 0 := by
    intro c
    let G : Finset (List L) := Wall.filter (fun w => valid w ∧ good c w)
    let F : Finset X := G.image v
    have hF : ∀ x ∈ F, x ∉ B c := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
      have hwg := (Finset.mem_filter.mp hw).2
      exact hdisj c w hwg.1 hwg.2
    obtain ⟨φ, hB, hne⟩ := exists_functional_avoid_finset (B c) F hF
    refine ⟨φ, hB, ?_⟩
    intro w hv hg
    apply hne (v w)
    refine Finset.mem_image_of_mem v ?_
    exact Finset.mem_filter.mpr ⟨hWall w hv.2, hv, hg⟩
  choose φ hBφ hgoodφ using hφ_ex
  let e : Fin 3 → X := fun c => v [(some c, false)]
  have he_diag : ∀ c : Fin 3, φ c (e c) ≠ 0 := by
    intro c
    apply hgoodφ c [(some c, false)]
    · constructor <;> simp
    · intro a ha; simp at ha; subst ha; right; rfl
  have he_off : ∀ c i : Fin 3, i ≠ c → φ c (e i) = 0 := by
    intro c i hne
    have hmem : e i ∈ B c := by
      refine Submodule.subset_span ⟨[(some i, false)], ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
      · simp
      · simp
      · intro hg
        have := hg (some i, false) (by simp)
        simp [hne] at this
    exact hBφ c hmem
  let Φ : X →ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun x c => φ c x
      map_add' := fun x y => by ext c; exact (φ c).map_add x y
      map_smul' := fun r x => by ext c; exact (φ c).map_smul r x }
  let H : Submodule ℚ X := LinearMap.ker Φ
  have hΦ_surj : LinearMap.range Φ = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨∑ i : Fin 3, (y i / φ i (e i)) • e i, ?_⟩
    ext c
    change φ c (∑ i : Fin 3, (y i / φ i (e i)) • e i) = y c
    rw [map_sum]
    have hterm : ∀ i : Fin 3, φ c ((y i / φ i (e i)) • e i) = if i = c then y c else 0 := by
      intro i
      rw [map_smul, smul_eq_mul]
      by_cases hic : i = c
      · subst hic
        rw [if_pos rfl, div_mul_cancel₀ _ (he_diag i)]
      · rw [if_neg hic, he_off c i hic, mul_zero]
    simp [hterm]
  have hH_dim : Module.finrank ℚ H = 6 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hΦ_surj, finrank_top] at hrn
    have hX : Module.finrank ℚ X = 9 := by
      simp [X, Module.finrank_pi_fintype]
    have h3 : Module.finrank ℚ (Fin 3 → ℚ) = 3 := by
      simp [Module.finrank_pi_fintype]
    rw [hX, h3] at hrn
    change 3 + Module.finrank ℚ H = 9 at hrn
    omega
  let K : Submodule ℚ X := Submodule.span ℚ (v '' {w | valid w ∧ ∀ c, ¬ good c w})
  have hKH : K ≤ H := by
    rw [Submodule.span_le]
    rintro _ ⟨w, ⟨hv, hbad⟩, rfl⟩
    change Φ (v w) = 0
    ext c
    change φ c (v w) = 0
    exact hBφ c (Submodule.subset_span ⟨w, ⟨hv, hbad c⟩, rfl⟩)
  let axis : Fin 3 → Submodule ℚ X := fun c =>
    Submodule.span ℚ (Set.range fun i : {i : Fin 3 // i ≠ c} => v [(some i.val, false)])
  have hsup_eq : ∀ c : Fin 3, H ⊔ axis c = LinearMap.ker (φ c) := by
    intro c
    apply le_antisymm
    · refine sup_le ?_ ?_
      · intro x hx
        change φ c x = 0
        exact congrFun hx c
      · rw [Submodule.span_le]
        rintro _ ⟨⟨i, hi⟩, rfl⟩
        change φ c (e i) = 0
        exact he_off c i hi
    · intro x hx
      change φ c x = 0 at hx
      let z : X := ∑ i ∈ Finset.univ.erase c, (φ i x / φ i (e i)) • e i
      have hz_axis : z ∈ axis c := by
        refine Submodule.sum_mem _ fun i hi => ?_
        have hne : i ≠ c := (Finset.mem_erase.mp hi).1
        refine Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span ⟨⟨i, hne⟩, rfl⟩
      have hxz_H : x - z ∈ H := by
        change Φ (x - z) = 0
        ext j
        change φ j (x - z) = 0
        rw [map_sub, map_sum]
        by_cases hjc : j = c
        · subst hjc
          have hsum0 : ∑ i ∈ Finset.univ.erase j, φ j ((φ i x / φ i (e i)) • e i) = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hne : i ≠ j := (Finset.mem_erase.mp hi).1
            rw [map_smul, smul_eq_mul, he_off j i hne, mul_zero]
          rw [hx, hsum0, sub_zero]
        · have hmem : j ∈ Finset.univ.erase c := Finset.mem_erase.mpr ⟨hjc, Finset.mem_univ j⟩
          have hsum : ∑ i ∈ Finset.univ.erase c, φ j ((φ i x / φ i (e i)) • e i) = φ j x := by
            rw [Finset.sum_eq_single j]
            · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (he_diag j)]
            · intro i hi hne
              rw [map_smul, smul_eq_mul, he_off j i hne, mul_zero]
            · intro hnotmem; exact absurd hmem hnotmem
          rw [hsum, sub_self]
      have hdecomp : x = (x - z) + z := (sub_add_cancel x z).symm
      rw [hdecomp]
      exact Submodule.add_mem_sup hxz_H hz_axis
  have hseesH : ∀ w, valid w → ∀ c, (v w ∉ H ⊔ axis c ↔ good c w) := by
    intro w hv c
    rw [hsup_eq c]
    change φ c (v w) ≠ 0 ↔ good c w
    constructor
    · intro hne
      by_contra hng
      exact hne (hBφ c (Submodule.subset_span ⟨w, ⟨hv, hng⟩, rfl⟩))
    · intro hg
      exact hgoodφ c w hv hg
  have hK_le : Module.finrank ℚ K ≤ 6 := by
    have := Submodule.finrank_mono hKH
    omega
  rcases lt_or_eq_of_le hK_le with hlt | heq
  · left
    exact ⟨hlt, H, hKH, hH_dim, hseesH⟩
  · right
    have hKH_eq : K = H := Submodule.eq_of_le_of_finrank_eq hKH (heq.trans hH_dim.symm)
    refine ⟨heq, ?_⟩
    change ∀ w, valid w → ∀ c, (v w ∉ K ⊔ axis c ↔ good c w)
    rw [hKH_eq]
    exact hseesH
