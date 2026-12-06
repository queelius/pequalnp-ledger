import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_546_aux

-- Reuse component-coloring bijection and edge bound from our verified L_clb_519
private lemma card_colorings_eq (q c : ℕ) (E : Finset (Sym2 (Fin q))) :
    {χ : Fin q → Fin c | ∀ i j : Fin q, Sym2.mk i j ∈ E → χ i = χ j}.ncard =
      c ^ Nat.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin q)))).ConnectedComponent := by
  classical
  set G : SimpleGraph (Fin q) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin q)))
  set S : Set (Fin q → Fin c) := {χ : Fin q → Fin c | ∀ i j : Fin q, Sym2.mk i j ∈ E → χ i = χ j}
  have hreach : ∀ (χ : Fin q → Fin c), χ ∈ S → ∀ u v : Fin q, G.Reachable u v → χ u = χ v := by
    intro χ hχ u v hr
    obtain ⟨w⟩ := hr
    induction w with
    | nil => rfl
    | @cons a b d hab _ ih =>
      have he : Sym2.mk a b ∈ E := hab.1
      exact (hχ a b he).trans ih
  let e : S ≃ (G.ConnectedComponent → Fin c) :=
    { toFun := fun χ cc =>
        Quot.lift (fun u => χ.1 u) (fun u v h => hreach χ.1 χ.2 u v h) cc
      invFun := fun f =>
        ⟨fun u => f (G.connectedComponentMk u), by
          intro i j hij
          by_cases hne : i = j
          · subst hne; rfl
          · have hadj : G.Adj i j := ⟨hij, hne⟩
            exact congrArg f (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable)⟩
      left_inv := fun χ => by ext u; rfl
      right_inv := fun f => by funext cc; refine Quot.inductionOn cc (fun u => rfl) }
  rw [Set.ncard_eq_toFinset_card' S]
  have h1 : S.toFinset.card = Nat.card S := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card' S]
  rw [h1, Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, f i * f i ≤ (∑ i ∈ s, f i) * (∑ i ∈ s, f i) := by
  calc
    ∑ i ∈ s, f i * f i
      ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) :=
        Finset.sum_le_sum (fun i hi => Nat.mul_le_mul_left (f i) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi))
    _ = (∑ i ∈ s, f i) * (∑ j ∈ s, f j) := by rw [Finset.sum_mul]

private lemma edge_bound_components (q : ℕ) (E : Finset (Sym2 (Fin q)))
    (hloopless : ∀ e ∈ E, ¬ e.IsDiag) :
    Nat.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin q)))).ConnectedComponent ≤ q ∧
    E.card ≤ (q - Nat.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin q)))).ConnectedComponent + 1).choose 2 := by
  classical
  set G : SimpleGraph (Fin q) := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin q)))
  have : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk Quot.exists_rep
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  set C : ℕ := Fintype.card G.ConnectedComponent
  have hC_eq : Nat.card G.ConnectedComponent = C := Nat.card_eq_fintype_card
  rw [hC_eq]
  let V : G.ConnectedComponent → Finset (Fin q) :=
    fun cc => Finset.univ.filter (fun u : Fin q => G.connectedComponentMk u = cc)
  have hV_pos : ∀ cc : G.ConnectedComponent, 1 ≤ (V cc).card := by
    intro cc
    obtain ⟨u, hu⟩ := Quot.exists_rep cc
    have huV : u ∈ V cc := by
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hu
    exact Finset.card_pos.mpr ⟨u, huV⟩
  have hV_sum : ∑ cc : G.ConnectedComponent, (V cc).card = q := by
    have hpart : (Finset.univ : Finset (Fin q)).card =
        ∑ cc ∈ (Finset.univ : Finset G.ConnectedComponent), (V cc).card := by
      simpa [V] using Finset.card_eq_sum_card_fiberwise
        (f := fun u : Fin q => G.connectedComponentMk u)
        (s := (Finset.univ : Finset (Fin q)))
        (t := (Finset.univ : Finset G.ConnectedComponent))
        (fun _ _ => Finset.mem_univ _)
    simpa [Fintype.card_fin] using hpart.symm
  have hC_le_q : C ≤ q := by
    have h1 : ∑ _cc : G.ConnectedComponent, (1 : ℕ) ≤ ∑ cc : G.ConnectedComponent, (V cc).card :=
      Finset.sum_le_sum (fun cc _ => hV_pos cc)
    simpa [C, hV_sum] using h1
  have hsum_pred : ∑ cc : G.ConnectedComponent, ((V cc).card - 1) = q - C := by
    have h1 : (∑ cc : G.ConnectedComponent, ((V cc).card - 1)) +
        (∑ _cc : G.ConnectedComponent, (1 : ℕ)) = ∑ cc : G.ConnectedComponent, (V cc).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun cc _ => ?_)
      have hp := hV_pos cc; omega
    have h2 : ∑ _cc : G.ConnectedComponent, (1 : ℕ) = C := by simp [C]
    rw [h2, hV_sum] at h1; omega
  refine ⟨hC_le_q, ?_⟩
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  let P : Finset (Fin q × Fin q) :=
    Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ Sym2.mk p.1 p.2 ∈ E)
  have hP_card : P.card = E.card * 2 := by
    have hfib : P.card = ∑ e ∈ E, (P.filter (fun p => Sym2.mk p.1 p.2 = e)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro p hp
      simp only [P, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact hp.2
    rw [hfib]
    have h2 : ∀ e ∈ E, (P.filter (fun p => Sym2.mk p.1 p.2 = e)).card = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by
          intro h; apply hloopless (Sym2.mk u v) he; subst h; exact Sym2.mk_isDiag_iff.mpr rfl
        have hset : P.filter (fun p => Sym2.mk p.1 p.2 = Sym2.mk u v) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
          constructor
          · rintro ⟨⟨_, _⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
            · left; exact ⟨rfl, rfl⟩
            · right; exact ⟨rfl, rfl⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨huv, he⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨huv.symm, by simpa [Sym2.eq_swap] using he⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hset, Finset.card_pair]
        intro hpair; exact huv (Prod.mk.inj hpair).1
    rw [Finset.sum_congr rfl h2]; simp
  have hP_sub : P ⊆ (Finset.univ : Finset G.ConnectedComponent).biUnion (fun cc => (V cc).offDiag) := by
    intro ⟨u, v⟩ hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_biUnion]
    refine ⟨G.connectedComponentMk u, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_offDiag]
    have hadj : G.Adj u v := ⟨hp.2, hp.1⟩
    refine ⟨by simp [V], ?_, hp.1⟩
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).symm
  have hP_le : P.card ≤ ∑ cc : G.ConnectedComponent, ((V cc).card * ((V cc).card - 1)) := by
    calc P.card ≤ ((Finset.univ : Finset G.ConnectedComponent).biUnion (fun cc => (V cc).offDiag)).card :=
          Finset.card_le_card hP_sub
      _ ≤ ∑ cc : G.ConnectedComponent, ((V cc).offDiag).card := Finset.card_biUnion_le
      _ = ∑ cc : G.ConnectedComponent, ((V cc).card * ((V cc).card - 1)) := by
        refine Finset.sum_congr rfl (fun cc _ => ?_)
        rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hsum_le : ∑ cc : G.ConnectedComponent, ((V cc).card * ((V cc).card - 1)) ≤ (q - C + 1) * (q - C) := by
    let a : G.ConnectedComponent → ℕ := fun cc => (V cc).card - 1
    have hrew : ∑ cc : G.ConnectedComponent, ((V cc).card * ((V cc).card - 1)) =
        (∑ cc : G.ConnectedComponent, a cc * a cc) + (∑ cc : G.ConnectedComponent, a cc) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun cc _ => ?_)
      have hp := hV_pos cc
      have hVeq : (V cc).card = a cc + 1 := by simp only [a]; omega
      change (V cc).card * a cc = a cc * a cc + a cc
      rw [hVeq, Nat.add_mul, Nat.one_mul]
    rw [hrew]
    have hsq := sum_sq_le_sq_sum (Finset.univ : Finset G.ConnectedComponent) a
    have ha : ∑ cc : G.ConnectedComponent, a cc = q - C := hsum_pred
    rw [ha] at hsq ⊢
    calc (∑ cc : G.ConnectedComponent, a cc * a cc) + (q - C)
        ≤ (q - C) * (q - C) + (q - C) := Nat.add_le_add_right hsq _
      _ = (q - C + 1) * (q - C) := by ring
  omega

-- Core counting lemma for independent non-injective events on pairwise-disjoint petals Ys outside C
private lemma card_bad_single_petal {q c l : ℕ} (C Y : Finset (Fin q))
    (hdisj : Disjoint C Y) (hcard : (C ∪ Y).card ≤ l)
    (χ₀ : Fin q → Fin c) (hinjC : ∀ u ∈ C, ∀ v ∈ C, χ₀ u = χ₀ v → u = v) :
    (Finset.univ.filter (fun φ : Y → Fin c =>
      let f : Fin q → Fin c := fun x => if h : x ∈ Y then φ ⟨x, h⟩ else χ₀ x
      ∃ u ∈ C ∪ Y, ∃ v ∈ C ∪ Y, u ≠ v ∧ f u = f v)).card * c ≤ l.choose 2 * c ^ Y.card := by
  classical
  set Bad := Finset.univ.filter (fun φ : Y → Fin c =>
    let f : Fin q → Fin c := fun x => if h : x ∈ Y then φ ⟨x, h⟩ else χ₀ x
    ∃ u ∈ C ∪ Y, ∃ v ∈ C ∪ Y, u ≠ v ∧ f u = f v)
  -- Cover Bad by unordered pairs p ∈ (C ∪ Y).powersetCard 2
  set Pairs := (C ∪ Y).powersetCard 2
  have hsub : Bad ⊆ Pairs.biUnion (fun p =>
      Finset.univ.filter (fun φ : Y → Fin c =>
        let f : Fin q → Fin c := fun x => if h : x ∈ Y then φ ⟨x, h⟩ else χ₀ x
        ∃ u ∈ p, ∃ v ∈ p, u ≠ v ∧ f u = f v)) := by
    intro φ hφ
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hφ
    rcases hφ with ⟨u, hu, v, hv, huv, heq⟩
    rw [Finset.mem_biUnion]
    refine ⟨{u, v}, ?_, ?_⟩
    · simp only [Pairs, Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair huv⟩
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u, by simp, v, by simp, huv, heq⟩
  have hperPair : ∀ p ∈ Pairs,
      (Finset.univ.filter (fun φ : Y → Fin c =>
        let f : Fin q → Fin c := fun x => if h : x ∈ Y then φ ⟨x, h⟩ else χ₀ x
        ∃ u ∈ p, ∃ v ∈ p, u ≠ v ∧ f u = f v)).card * c ≤ c ^ Y.card := by
    intro p hp
    simp only [Pairs, Finset.mem_powersetCard] at hp
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hp.2
    have huCY : u ∈ C ∪ Y := hp.1 (by simp)
    have hvCY : v ∈ C ∪ Y := hp.1 (by simp)
    by_cases huY : u ∈ Y
    · -- Force φ ⟨u, huY⟩ = f v; project φ to (Y.erase u → Fin c)
      have hinj : (Finset.univ.filter (fun φ : Y → Fin c =>
          let f : Fin q → Fin c := fun x => if h : x ∈ Y then φ ⟨x, h⟩ else χ₀ x
          ∃ a ∈ ({u, v} : Finset (Fin q)), ∃ b ∈ ({u, v} : Finset (Fin q)), a ≠ b ∧ f a = f b)).card ≤
          (Finset.univ : Finset (↑(Y.erase u) → Fin c)).card := by
        refine Finset.card_le_card_of_injOn (fun φ (x : ↑(Y.erase u)) => φ ⟨x.1, Finset.mem_of_mem_erase x.2⟩)
          (fun _ _ => Finset.mem_univ _) ?_
        intro φ1 h1 φ2 h2 heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hval : ∀ φ : Y → Fin c,
            (∃ a ∈ ({u, v} : Finset (Fin q)), ∃ b ∈ ({u, v} : Finset (Fin q)), a ≠ b ∧
              (if h : a ∈ Y then φ ⟨a, h⟩ else χ₀ a) = (if h : b ∈ Y then φ ⟨b, h⟩ else χ₀ b)) →
            φ ⟨u, huY⟩ = (if h : v ∈ Y then φ ⟨v, h⟩ else χ₀ v) := by
          intro φ h
          rcases h with ⟨a, ha, b, hb, hab, hf⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · simpa [huY] using hf
          · simpa [huY] using hf.symm
          · exact absurd rfl hab
        funext ⟨x, hx⟩
        by_cases hxu : x = u
        · subst hxu
          rw [hval φ1 h1, hval φ2 h2]
          by_cases hvY : v ∈ Y
          · simp only [dif_pos hvY]
            have hvEr : v ∈ Y.erase x := Finset.mem_erase.mpr ⟨huv.symm, hvY⟩
            exact congrFun heq ⟨v, hvEr⟩
          · simp only [dif_neg hvY]
        · have hxEr : x ∈ Y.erase u := Finset.mem_erase.mpr ⟨hxu, hx⟩
          exact congrFun heq ⟨x, hxEr⟩
      have hcardE : (Finset.univ : Finset (↑(Y.erase u) → Fin c)).card = c ^ (Y.erase u).card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      have her : (Y.erase u).card + 1 = Y.card := Finset.card_erase_add_one huY
      calc _ * c ≤ c ^ (Y.erase u).card * c := Nat.mul_le_mul_right c (hinj.trans_eq hcardE)
        _ = c ^ ((Y.erase u).card + 1) := (pow_succ c _).symm
        _ = c ^ Y.card := by rw [her]
    · by_cases hvY : v ∈ Y
      · -- Symmetric: v ∈ Y, project to Y.erase v
        have hinj : (Finset.univ.filter (fun φ : Y → Fin c =>
            let f : Fin q → Fin c := fun x => if h : x ∈ Y then φ ⟨x, h⟩ else χ₀ x
            ∃ a ∈ ({u, v} : Finset (Fin q)), ∃ b ∈ ({u, v} : Finset (Fin q)), a ≠ b ∧ f a = f b)).card ≤
            (Finset.univ : Finset (↑(Y.erase v) → Fin c)).card := by
          refine Finset.card_le_card_of_injOn (fun φ (x : ↑(Y.erase v)) => φ ⟨x.1, Finset.mem_of_mem_erase x.2⟩)
            (fun _ _ => Finset.mem_univ _) ?_
          intro φ1 h1 φ2 h2 heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          have hval : ∀ φ : Y → Fin c,
              (∃ a ∈ ({u, v} : Finset (Fin q)), ∃ b ∈ ({u, v} : Finset (Fin q)), a ≠ b ∧
                (if h : a ∈ Y then φ ⟨a, h⟩ else χ₀ a) = (if h : b ∈ Y then φ ⟨b, h⟩ else χ₀ b)) →
              φ ⟨v, hvY⟩ = χ₀ u := by
            intro φ h
            rcases h with ⟨a, ha, b, hb, hab, hf⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hab
            · simpa [huY, hvY] using hf.symm
            · simpa [huY, hvY] using hf
            · exact absurd rfl hab
          funext ⟨x, hx⟩
          by_cases hxv : x = v
          · subst hxv; rw [hval φ1 h1, hval φ2 h2]
          · exact congrFun heq ⟨x, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩
        have hcardE : (Finset.univ : Finset (↑(Y.erase v) → Fin c)).card = c ^ (Y.erase v).card := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
        have her : (Y.erase v).card + 1 = Y.card := Finset.card_erase_add_one hvY
        calc _ * c ≤ c ^ (Y.erase v).card * c := Nat.mul_le_mul_right c (hinj.trans_eq hcardE)
          _ = c ^ ((Y.erase v).card + 1) := (pow_succ c _).symm
          _ = c ^ Y.card := by rw [her]
      · -- Both u, v ∈ C: impossible since χ₀ is injective on C
        have huC : u ∈ C := by rw [Finset.mem_union] at huCY; exact huCY.resolve_right huY
        have hvC : v ∈ C := by rw [Finset.mem_union] at hvCY; exact hvCY.resolve_right hvY
        have hemp : Finset.univ.filter (fun φ : Y → Fin c =>
            let f : Fin q → Fin c := fun x => if h : x ∈ Y then φ ⟨x, h⟩ else χ₀ x
            ∃ a ∈ ({u, v} : Finset (Fin q)), ∃ b ∈ ({u, v} : Finset (Fin q)), a ≠ b ∧ f a = f b) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro φ hφ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
          rcases hφ with ⟨a, ha, b, hb, hab, hf⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact hab rfl
          · simp only [dif_neg huY, dif_neg hvY] at hf; exact hab (hinjC a huC b hvC hf)
          · simp only [dif_neg huY, dif_neg hvY] at hf; exact hab (hinjC a hvC b huC hf)
          · exact hab rfl
        rw [hemp, Finset.card_empty, zero_mul]
        exact Nat.zero_le _
  have hle1 : Bad.card * c ≤ Pairs.card * c ^ Y.card := by
    calc Bad.card * c
        ≤ (Pairs.biUnion (fun p => Finset.univ.filter (fun φ : Y → Fin c =>
            let f : Fin q → Fin c := fun x => if h : x ∈ Y then φ ⟨x, h⟩ else χ₀ x
            ∃ u ∈ p, ∃ v ∈ p, u ≠ v ∧ f u = f v))).card * c := Nat.mul_le_mul_right c (Finset.card_le_card hsub)
      _ ≤ (∑ p ∈ Pairs, (Finset.univ.filter (fun φ : Y → Fin c =>
            let f : Fin q → Fin c := fun x => if h : x ∈ Y then φ ⟨x, h⟩ else χ₀ x
            ∃ u ∈ p, ∃ v ∈ p, u ≠ v ∧ f u = f v)).card) * c := Nat.mul_le_mul_right c Finset.card_biUnion_le
      _ = ∑ p ∈ Pairs, (Finset.univ.filter (fun φ : Y → Fin c =>
            let f : Fin q → Fin c := fun x => if h : x ∈ Y then φ ⟨x, h⟩ else χ₀ x
            ∃ u ∈ p, ∃ v ∈ p, u ≠ v ∧ f u = f v)).card * c := by rw [Finset.sum_mul]
      _ ≤ ∑ _p ∈ Pairs, c ^ Y.card := Finset.sum_le_sum hperPair
      _ = Pairs.card * c ^ Y.card := by simp
  have hPairs : Pairs.card ≤ l.choose 2 := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_le_choose 2 hcard
  exact hle1.trans (Nat.mul_le_mul_right _ hPairs)

private lemma card_all_noninjective_le {q c l : ℕ} (C : Finset (Fin q)) :
    ∀ (Ys : List (Finset (Fin q))),
      Ys.Pairwise Disjoint →
      (∀ Y ∈ Ys, Disjoint C Y) →
      (∀ Y ∈ Ys, (C ∪ Y).card ≤ l) →
      (Finset.univ.filter (fun χ : Fin q → Fin c =>
        (∀ u ∈ C, ∀ v ∈ C, χ u = χ v → u = v) ∧
        ∀ Y ∈ Ys, ∃ u ∈ C ∪ Y, ∃ v ∈ C ∪ Y, u ≠ v ∧ χ u = χ v)).card * c ^ Ys.length ≤
        (l.choose 2) ^ Ys.length * c ^ q := by
  classical
  intro Ys
  induction Ys with
  | nil =>
    intro _ _ _
    simp only [List.length_nil, pow_zero, mul_one, one_mul]
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin q → Fin c)).card := Finset.card_filter_le _ _
      _ = c ^ q := by simp [Fintype.card_fin]
  | cons Y Ys ih =>
    intro hpw hdisj hcard
    rw [List.pairwise_cons] at hpw
    have hdisjY : Disjoint C Y := hdisj Y (List.mem_cons_self ..)
    have hcardY : (C ∪ Y).card ≤ l := hcard Y (List.mem_cons_self ..)
    have hdisjRest : ∀ Z ∈ Ys, Disjoint C Z := fun Z hZ => hdisj Z (List.mem_cons_of_mem Y hZ)
    have hcardRest : ∀ Z ∈ Ys, (C ∪ Z).card ≤ l := fun Z hZ => hcard Z (List.mem_cons_of_mem Y hZ)
    have hIH := ih hpw.2 hdisjRest hcardRest
    -- Partition by restriction outside Y: map χ ↦ (fun x => if x ∈ Y then 0 else χ x) vs restrict to (univ \ Y)
    set U : Finset (Fin q) := Finset.univ \ Y
    let GoodU : Finset (U → Fin c) :=
      Finset.univ.filter (fun ψ : U → Fin c =>
        (∀ (u : Fin q) (hu : u ∈ C) (v : Fin q) (hv : v ∈ C),
          ψ ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hdisjY hu⟩⟩ =
          ψ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hdisjY hv⟩⟩ → u = v) ∧
        ∀ (Z : Finset (Fin q)) (hZ : Z ∈ Ys), ∃ (u : Fin q) (hu : u ∈ C ∪ Z) (v : Fin q) (hv : v ∈ C ∪ Z), u ≠ v ∧
          ψ ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by
              rw [Finset.mem_union] at hu
              rcases hu with huC | huZ
              · exact Finset.disjoint_left.mp hdisjY huC
              · exact Finset.disjoint_right.mp (hpw.1 Z hZ) huZ⟩⟩ =
          ψ ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, by
              rw [Finset.mem_union] at hv
              rcases hv with hvC | hvZ
              · exact Finset.disjoint_left.mp hdisjY hvC
              · exact Finset.disjoint_right.mp (hpw.1 Z hZ) hvZ⟩⟩)
    -- Step 1: GoodU.card * c^Y.card = (filter for Ys).card
    have hU_card : GoodU.card * c ^ Y.card =
        (Finset.univ.filter (fun χ : Fin q → Fin c =>
          (∀ u ∈ C, ∀ v ∈ C, χ u = χ v → u = v) ∧
          ∀ Z ∈ Ys, ∃ u ∈ C ∪ Z, ∃ v ∈ C ∪ Z, u ≠ v ∧ χ u = χ v)).card := by
      have hprod : (GoodU ×ˢ (Finset.univ : Finset (Y → Fin c))).card =
          (Finset.univ.filter (fun χ : Fin q → Fin c =>
            (∀ u ∈ C, ∀ v ∈ C, χ u = χ v → u = v) ∧
            ∀ Z ∈ Ys, ∃ u ∈ C ∪ Z, ∃ v ∈ C ∪ Z, u ≠ v ∧ χ u = χ v)).card := by
        refine Finset.card_bij
          (fun p _ x => if h : x ∈ Y then p.2 ⟨x, h⟩ else p.1 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, h⟩⟩)
          ?_ ?_ ?_
        · intro ⟨ψ, φ⟩ hp
          simp only [Finset.mem_product, Finset.mem_univ, and_true, GoodU, Finset.mem_filter, true_and] at hp ⊢
          constructor
          · intro u hu v hv heq
            have huY : u ∉ Y := Finset.disjoint_left.mp hdisjY hu
            have hvY : v ∉ Y := Finset.disjoint_left.mp hdisjY hv
            simp only [dif_neg huY, dif_neg hvY] at heq
            exact hp.1 u hu v hv heq
          · intro Z hZ
            rcases hp.2 Z hZ with ⟨u, hu, v, hv, huv, heq⟩
            have huY : u ∉ Y := by
              rw [Finset.mem_union] at hu; rcases hu with h | h
              · exact Finset.disjoint_left.mp hdisjY h
              · exact Finset.disjoint_right.mp (hpw.1 Z hZ) h
            have hvY : v ∉ Y := by
              rw [Finset.mem_union] at hv; rcases hv with h | h
              · exact Finset.disjoint_left.mp hdisjY h
              · exact Finset.disjoint_right.mp (hpw.1 Z hZ) h
            exact ⟨u, hu, v, hv, huv, by simpa [huY, hvY] using heq⟩
        · intro ⟨ψ1, φ1⟩ _ ⟨ψ2, φ2⟩ _ heq
          apply Prod.ext
          · funext ⟨x, hx⟩
            have hxY : x ∉ Y := (Finset.mem_sdiff.mp hx).2
            have := congrFun heq x
            simpa [hxY] using this
          · funext ⟨x, hx⟩
            have := congrFun heq x
            simpa [hx] using this
        · intro χ hχ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
          refine ⟨(fun x => χ x.1, fun x => χ x.1), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, and_true, GoodU, Finset.mem_filter, true_and]
            exact ⟨fun u hu v hv heq => hχ.1 u hu v hv heq,
                   fun Z hZ => by rcases hχ.2 Z hZ with ⟨u, hu, v, hv, huv, heq⟩; exact ⟨u, hu, v, hv, huv, heq⟩⟩
          · funext x; by_cases hx : x ∈ Y <;> simp [hx]
      rw [← hprod, Finset.card_product]
      simp [Fintype.card_fin]
    -- Step 2: fiberwise over GoodU for (Y :: Ys)
    set All := Finset.univ.filter (fun χ : Fin q → Fin c =>
      (∀ u ∈ C, ∀ v ∈ C, χ u = χ v → u = v) ∧
      ∀ Z ∈ Y :: Ys, ∃ u ∈ C ∪ Z, ∃ v ∈ C ∪ Z, u ≠ v ∧ χ u = χ v)
    have hfib : All.card = ∑ ψ ∈ GoodU, (All.filter (fun χ => (fun x : U => χ x.1) = ψ)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro χ hχ
      simp only [All, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, GoodU] at hχ ⊢
      refine ⟨fun u hu v hv heq => hχ.1 u hu v hv heq, fun Z hZ => ?_⟩
      rcases hχ.2 Z (List.mem_cons_of_mem Y hZ) with ⟨u, hu, v, hv, huv, heq⟩
      exact ⟨u, hu, v, hv, huv, heq⟩
    have hperU : ∀ ψ ∈ GoodU,
        (All.filter (fun χ => (fun x : U => χ x.1) = ψ)).card * c ≤ l.choose 2 * c ^ Y.card := by
      intro ψ hψ
      simp only [GoodU, Finset.mem_filter, Finset.mem_univ, true_and] at hψ
      by_cases hc0 : c = 0
      · subst hc0; simp
      have hcpos : 0 < c := Nat.pos_of_ne_zero hc0
      let χ₀ : Fin q → Fin c := fun x =>
        if h : x ∈ U then ψ ⟨x, h⟩ else ⟨0, hcpos⟩
      have hinjC : ∀ u ∈ C, ∀ v ∈ C, χ₀ u = χ₀ v → u = v := by
        intro u hu v hv heq
        have huU : u ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hdisjY hu⟩
        have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, Finset.disjoint_left.mp hdisjY hv⟩
        simp only [χ₀, dif_pos huU, dif_pos hvU] at heq
        exact hψ.1 u hu v hv heq
      have hcard_le : (All.filter (fun χ => (fun x : U => χ x.1) = ψ)).card ≤
          (Finset.univ.filter (fun φ : Y → Fin c =>
            let f : Fin q → Fin c := fun x => if h : x ∈ Y then φ ⟨x, h⟩ else χ₀ x
            ∃ u ∈ C ∪ Y, ∃ v ∈ C ∪ Y, u ≠ v ∧ f u = f v)).card := by
        refine Finset.card_le_card_of_injOn (fun χ (x : Y) => χ x.1) ?_ ?_
        · intro χ hχ
          simp only [All, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
          rcases hχ.1.2 Y (List.mem_cons_self ..) with ⟨u, hu, v, hv, huv, heq⟩
          refine ⟨u, hu, v, hv, huv, ?_⟩
          have hf : ∀ z : Fin q, (if h : z ∈ Y then χ z else χ₀ z) = χ z := by
            intro z
            by_cases hz : z ∈ Y
            · simp [hz]
            · have hzU : z ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩
              simp only [dif_neg hz, χ₀, dif_pos hzU]
              exact (congrFun hχ.2 ⟨z, hzU⟩).symm
          simpa [hf] using heq
        · intro χ1 h1 χ2 h2 heq
          simp only [All, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          funext x
          by_cases hx : x ∈ Y
          · exact congrFun heq ⟨x, hx⟩
          · have hxU : x ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
            have e1 := congrFun h1.2 ⟨x, hxU⟩
            have e2 := congrFun h2.2 ⟨x, hxU⟩
            exact e1.trans e2.symm
      exact (Nat.mul_le_mul_right c hcard_le).trans (card_bad_single_petal C Y hdisjY hcardY χ₀ hinjC)
    have hAll_c : All.card * c ≤ GoodU.card * (l.choose 2 * c ^ Y.card) := by
      calc All.card * c
          = (∑ ψ ∈ GoodU, (All.filter (fun χ => (fun x : U => χ x.1) = ψ)).card) * c := by rw [hfib]
        _ = ∑ ψ ∈ GoodU, (All.filter (fun χ => (fun x : U => χ x.1) = ψ)).card * c := by rw [Finset.sum_mul]
        _ ≤ ∑ _ψ ∈ GoodU, (l.choose 2 * c ^ Y.card) := Finset.sum_le_sum hperU
        _ = GoodU.card * (l.choose 2 * c ^ Y.card) := by simp
    simp only [List.length_cons, pow_succ]
    calc All.card * (c ^ Ys.length * c)
        = (All.card * c) * c ^ Ys.length := by ring
      _ ≤ (GoodU.card * (l.choose 2 * c ^ Y.card)) * c ^ Ys.length := Nat.mul_le_mul_right _ hAll_c
      _ = l.choose 2 * ((GoodU.card * c ^ Y.card) * c ^ Ys.length) := by ring
      _ = l.choose 2 * ((Finset.univ.filter (fun χ : Fin q → Fin c =>
            (∀ u ∈ C, ∀ v ∈ C, χ u = χ v → u = v) ∧
            ∀ Z ∈ Ys, ∃ u ∈ C ∪ Z, ∃ v ∈ C ∪ Z, u ≠ v ∧ χ u = χ v)).card * c ^ Ys.length) := by rw [hU_card]
      _ ≤ l.choose 2 * ((l.choose 2) ^ Ys.length * c ^ q) := Nat.mul_le_mul_left _ hIH
      _ = (l.choose 2) ^ Ys.length * l.choose 2 * c ^ q := by ring

-- Maximal pairwise-disjoint subcollection in a finset of nonempty finsets
private lemma exists_max_disjoint_ne {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α))
    (hneF : ∀ X ∈ ℱ, X.Nonempty) :
    ∃ ℳ : Finset (Finset α), ℳ ⊆ ℱ ∧ (ℳ : Set (Finset α)).PairwiseDisjoint id ∧
      ∀ X ∈ ℱ, ∃ M ∈ ℳ, (X ∩ M).Nonempty := by
  classical
  set Valid : Finset (Finset (Finset α)) :=
    ℱ.powerset.filter (fun ℳ => (ℳ : Set (Finset α)).PairwiseDisjoint id)
  have hne : Valid.Nonempty := ⟨∅, by simp [Valid]⟩
  obtain ⟨ℳ, hℳV, hℳmax⟩ := Finset.exists_max_image Valid Finset.card hne
  simp only [Valid, Finset.mem_filter, Finset.mem_powerset] at hℳV
  refine ⟨ℳ, hℳV.1, hℳV.2, ?_⟩
  intro X hX
  by_contra hno
  have hdisj : ∀ M ∈ ℳ, Disjoint X M := by
    intro M hM
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hneI
    exact hno ⟨M, hM, Finset.nonempty_iff_ne_empty.mpr hneI⟩
  have hXnot : X ∉ ℳ := by
    intro hXm
    have hd := hdisj X hXm
    rw [disjoint_self] at hd
    exact (hneF X hX).ne_empty hd
  have hinsV : insert X ℳ ∈ Valid := by
    simp only [Valid, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hX hℳV.1, ?_⟩
    rw [Finset.coe_insert]
    exact hℳV.2.insert (fun M hM _ => hdisj M hM)
  have hle := hℳmax (insert X ℳ) hinsV
  rw [Finset.card_insert_of_notMem hXnot] at hle
  omega

private lemma card_ksets_superset_mul {q k s : ℕ} (S : Finset (Fin q))
    (hS : S.card = s) (hsk : s ≤ k) (hkq : k ≤ q) :
    {K : Finset (Fin q) | K.card = k ∧ S ⊆ K}.ncard = (q - s).choose (k - s) := by
  classical
  set A : Finset (Finset (Fin q)) := Finset.univ.filter (fun K : Finset (Fin q) => K.card = k ∧ S ⊆ K)
  have hnc : {K : Finset (Fin q) | K.card = k ∧ S ⊆ K}.ncard = A.card := by
    rw [← Set.ncard_coe_finset A]
    congr 1; ext K; simp [A]
  rw [hnc]
  set U : Finset (Fin q) := Finset.univ \ S
  have hU : U.card = q - s := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  have hbij : A.card = (U.powersetCard (k - s)).card := by
    refine Finset.card_bij (fun K _ => K \ S) ?_ ?_ ?_
    · intro K hK
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hK ⊢
      refine ⟨fun z hz => ?_, ?_⟩
      · simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and] at hz ⊢
        exact hz.2
      · rw [Finset.card_sdiff_of_subset hK.2, hK.1, hS]
    · intro K1 h1 K2 h2 heq
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [← Finset.union_sdiff_of_subset h1.2, ← Finset.union_sdiff_of_subset h2.2, heq]
    · intro B hB
      rw [Finset.mem_powersetCard] at hB
      have hdisj : Disjoint S B := Finset.disjoint_left.mpr (fun z hzS hzB => (Finset.mem_sdiff.mp (hB.1 hzB)).2 hzS)
      refine ⟨S ∪ B, ?_, Finset.union_sdiff_cancel_left hdisj⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hS, hB.2]; omega
  rw [hbij, Finset.card_powersetCard, hU]

private lemma choose_sub_two_mul (q k : ℕ) (hk : 2 ≤ k) (hkq : k ≤ q) :
    (q - 2).choose (k - 2) * (q * (q - 1)) = k * (k - 1) * q.choose k := by
  have h1 : (q - 1) * (q - 2).choose (k - 2) = (k - 1) * (q - 1).choose (k - 1) := by
    have := Nat.add_one_mul_choose_eq (q - 2) (k - 2)
    have hq2 : q - 2 + 1 = q - 1 := by omega
    have hk2 : k - 2 + 1 = k - 1 := by omega
    rw [hq2, hk2] at this
    linarith
  have h2 : q * (q - 1).choose (k - 1) = k * q.choose k := by
    have := Nat.add_one_mul_choose_eq (q - 1) (k - 1)
    have hq1 : q - 1 + 1 = q := by omega
    have hk1 : k - 1 + 1 = k := by omega
    rw [hq1, hk1] at this
    linarith
  calc (q - 2).choose (k - 2) * (q * (q - 1))
      = q * ((q - 1) * (q - 2).choose (k - 2)) := by ring
    _ = q * ((k - 1) * (q - 1).choose (k - 1)) := by rw [h1]
    _ = (k - 1) * (q * (q - 1).choose (k - 1)) := by ring
    _ = (k - 1) * (k * q.choose k) := by rw [h2]
    _ = k * (k - 1) * q.choose k := by ring

private lemma choose_sub_three_mul (q k : ℕ) (hk : 3 ≤ k) (hkq : k ≤ q) :
    (q - 3).choose (k - 3) * (q * (q - 1) * (q - 2)) = k * (k - 1) * (k - 2) * q.choose k := by
  have h0 : (q - 2) * (q - 3).choose (k - 3) = (k - 2) * (q - 2).choose (k - 2) := by
    have := Nat.add_one_mul_choose_eq (q - 3) (k - 3)
    have hq3 : q - 3 + 1 = q - 2 := by omega
    have hk3 : k - 3 + 1 = k - 2 := by omega
    rw [hq3, hk3] at this
    linarith
  calc (q - 3).choose (k - 3) * (q * (q - 1) * (q - 2))
      = ((q - 2) * (q - 3).choose (k - 3)) * (q * (q - 1)) := by ring
    _ = ((k - 2) * (q - 2).choose (k - 2)) * (q * (q - 1)) := by rw [h0]
    _ = (k - 2) * ((q - 2).choose (k - 2) * (q * (q - 1))) := by ring
    _ = (k - 2) * (k * (k - 1) * q.choose k) := by rw [choose_sub_two_mul q k (by omega) hkq]
    _ = k * (k - 1) * (k - 2) * q.choose k := by ring

private lemma ncard_biUnion_le_sum {α β : Type*} [Finite α] (s : Finset β) (f : β → Set α) :
    (⋃ b ∈ s, f b).ncard ≤ ∑ b ∈ s, (f b).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    have hun : (⋃ x ∈ insert b s, f x) = f b ∪ (⋃ x ∈ s, f x) := by ext a; simp
    rw [hun, Finset.sum_insert hb]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma build_hitting_T {q l r' : ℕ} (hl : 2 ≤ l) (hr'_pos : 1 ≤ r')
    (𝔽 : Finset (Finset (Fin q))) (h𝔽_le : ∀ X ∈ 𝔽, X.card ≤ l)
    (hno_r_plus_1 : ∀ (C : Finset (Fin q)), C.card ≤ 1 → ∀ (ℳ : Finset (Finset (Fin q))),
      (ℳ : Set (Finset (Fin q))).PairwiseDisjoint id →
      (∀ Y ∈ ℳ, Disjoint C Y ∧ C ∪ Y ∈ 𝔽) → ℳ.card ≤ r') :
    ∃ T : Finset (Fin q), T.card ≤ (r' * l) ^ 2 ∧
      ∀ X ∈ 𝔽, 3 ≤ X.card → 2 ≤ (X ∩ T).card := by
  classical
  set 𝔽₃ : Finset (Finset (Fin q)) := 𝔽.filter (fun X => 3 ≤ X.card)
  have h𝔽₃_ne : ∀ X ∈ 𝔽₃, X.Nonempty := fun X hX => by
    simp only [𝔽₃, Finset.mem_filter] at hX; exact Finset.card_pos.mp (by omega)
  obtain ⟨ℳ₁, hℳ₁sub, hℳ₁pw, hℳ₁hit⟩ := exists_max_disjoint_ne 𝔽₃ h𝔽₃_ne
  have hℳ₁_card : ℳ₁.card ≤ r' :=
    hno_r_plus_1 ∅ (by simp) ℳ₁ hℳ₁pw (fun Y hY => ⟨by simp, by
      have := hℳ₁sub hY; simp only [𝔽₃, Finset.mem_filter] at this; simpa using this.1⟩)
  set U₁ : Finset (Fin q) := ℳ₁.biUnion id
  have hU₁_card : U₁.card ≤ r' * l := by
    calc U₁.card ≤ ∑ M ∈ ℳ₁, M.card := Finset.card_biUnion_le
      _ ≤ ∑ _M ∈ ℳ₁, l := Finset.sum_le_sum (fun M hM => h𝔽_le M (Finset.mem_filter.mp (hℳ₁sub hM)).1)
      _ = ℳ₁.card * l := by simp
      _ ≤ r' * l := Nat.mul_le_mul_right l hℳ₁_card
  have hU₂_ex : ∀ u : Fin q, ∃ U₂ : Finset (Fin q), U₂.card ≤ r' * (l - 1) ∧
      ∀ X ∈ 𝔽₃, u ∈ X → ∃ w ∈ U₂, w ∈ X ∧ w ≠ u := by
    intro u
    set ℱu : Finset (Finset (Fin q)) := (𝔽₃.filter (fun X => u ∈ X)).image (fun X => X.erase u)
    have hℱu_ne : ∀ Y ∈ ℱu, Y.Nonempty := by
      intro Y hY
      simp only [ℱu, Finset.mem_image, Finset.mem_filter] at hY
      rcases hY with ⟨X, ⟨hX3, huX⟩, rfl⟩
      simp only [𝔽₃, Finset.mem_filter] at hX3
      have := Finset.card_erase_add_one huX
      exact Finset.card_pos.mp (by omega)
    obtain ⟨ℳu, hℳusub, hℳupw, hℳuhit⟩ := exists_max_disjoint_ne ℱu hℱu_ne
    have hℳu_card : ℳu.card ≤ r' := by
      refine hno_r_plus_1 {u} (by simp) ℳu hℳupw (fun Y hY => ?_)
      have hY' := hℳusub hY
      simp only [ℱu, Finset.mem_image, Finset.mem_filter] at hY'
      rcases hY' with ⟨X, ⟨hX3, huX⟩, rfl⟩
      refine ⟨Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u X), ?_⟩
      have hun : {u} ∪ X.erase u = X := by rw [Finset.singleton_union, Finset.insert_erase huX]
      rw [hun]; exact (Finset.mem_filter.mp hX3).1
    refine ⟨ℳu.biUnion id, ?_, ?_⟩
    · calc (ℳu.biUnion id).card ≤ ∑ Y ∈ ℳu, Y.card := Finset.card_biUnion_le
        _ ≤ ∑ _Y ∈ ℳu, (l - 1) := Finset.sum_le_sum (fun Y hY => by
            have hY' := hℳusub hY
            simp only [ℱu, Finset.mem_image, Finset.mem_filter] at hY'
            rcases hY' with ⟨X, ⟨hX3, huX⟩, rfl⟩
            have hXl := h𝔽_le X (Finset.mem_filter.mp hX3).1
            have := Finset.card_erase_add_one huX; omega)
        _ = ℳu.card * (l - 1) := by simp
        _ ≤ r' * (l - 1) := Nat.mul_le_mul_right _ hℳu_card
    · intro X hX3 huX
      have hmem : X.erase u ∈ ℱu := by
        simp only [ℱu, Finset.mem_image, Finset.mem_filter]; exact ⟨X, ⟨hX3, huX⟩, rfl⟩
      obtain ⟨M, hM, ⟨w, hw⟩⟩ := hℳuhit (X.erase u) hmem
      rw [Finset.mem_inter, Finset.mem_erase] at hw
      exact ⟨w, Finset.mem_biUnion.mpr ⟨M, hM, hw.2⟩, hw.1.2, hw.1.1⟩
  choose U₂ hU₂_card hU₂_hit using hU₂_ex
  set T : Finset (Fin q) := U₁ ∪ U₁.biUnion U₂
  refine ⟨T, ?_, ?_⟩
  · have h1 : T.card ≤ U₁.card + U₁.card * (r' * (l - 1)) := by
      calc T.card ≤ U₁.card + (U₁.biUnion U₂).card := Finset.card_union_le _ _
        _ ≤ U₁.card + ∑ u ∈ U₁, (U₂ u).card := Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ U₁.card + ∑ _u ∈ U₁, (r' * (l - 1)) := Nat.add_le_add_left (Finset.sum_le_sum (fun u _ => hU₂_card u)) _
        _ = U₁.card + U₁.card * (r' * (l - 1)) := by simp
    have h2 : 1 + r' * (l - 1) ≤ r' * l := by
      have : r' * (l - 1) + r' = r' * l := by
        cases l with
        | zero => omega
        | succ l' => simp only [Nat.add_sub_cancel]; ring
      omega
    calc T.card ≤ U₁.card * (1 + r' * (l - 1)) := by linarith
      _ ≤ (r' * l) * (r' * l) := Nat.mul_le_mul hU₁_card h2
      _ = (r' * l) ^ 2 := by ring
  · intro X hXF hX3c
    have hX3 : X ∈ 𝔽₃ := Finset.mem_filter.mpr ⟨hXF, hX3c⟩
    obtain ⟨M, hM, ⟨u, hu⟩⟩ := hℳ₁hit X hX3
    rw [Finset.mem_inter] at hu
    have huU₁ : u ∈ U₁ := Finset.mem_biUnion.mpr ⟨M, hM, hu.2⟩
    obtain ⟨w, hwU₂, hwX, hwu⟩ := hU₂_hit u X hX3 hu.1
    have huT : u ∈ T := Finset.mem_union_left _ huU₁
    have hwT : w ∈ T := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huU₁, hwU₂⟩)
    have hsub : ({u, w} : Finset (Fin q)) ⊆ X ∩ T := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [hu.1, huT, hwX, hwT]
    calc 2 = ({u, w} : Finset (Fin q)).card := (Finset.card_pair hwu.symm).symm
      _ ≤ (X ∩ T).card := Finset.card_le_card hsub

private lemma bound_P2All_card {q c l b e t D R : ℕ}
    (hq_pos : 0 < q) (hc2 : 2 ≤ c) (hl2_pos : 1 ≤ l.choose 2) (hl2_lt_c : l.choose 2 < c)
    (hb : 0 < b) (he_pos : 0 < e) (ht_pos : 1 ≤ t)
    (hD : D = ⌊Real.log (2 * (t : ℝ) ^ 2 * e / b) / Real.log ((c : ℝ) / l.choose 2)⌋₊ + 1)
    (hR : R = ⌊Real.log (2 * (e : ℝ) / b) / Real.log (c : ℝ)⌋₊)
    (RejF : Finset (Fin q → Fin c)) (hrej : b * c ^ q ≤ RejF.card * e)
    (𝔽 : Finset (Finset (Fin q))) (h𝔽_le : ∀ X ∈ 𝔽, X.card ≤ l)
    (hnot_inj_of_Rej : ∀ χ ∈ RejF, ∀ X ∈ 𝔽, ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ χ u = χ v)
    (T : Finset (Fin q)) (hT_card : T.card ≤ t)
    (ℳp : Finset (Fin q) → Finset (Finset (Fin q)))
    (hℳp_prop : ∀ p Y, Y ∈ ℳp p → Disjoint p Y ∧ p ∪ Y ∈ 𝔽)
    (hℳp_pw : ∀ p, (ℳp p : Set (Finset (Fin q))).PairwiseDisjoint id) :
    ((𝔽.filter (fun X => X.card = 2)) ∪ ((T.powersetCard 2).filter (fun p => D ≤ (ℳp p).card))).card ≤
      (R + 1).choose 2 := by
  classical
  set P2T : Finset (Finset (Fin q)) := T.powersetCard 2
  set P2Heavy : Finset (Finset (Fin q)) := P2T.filter (fun p => D ≤ (ℳp p).card)
  set P2All : Finset (Finset (Fin q)) := (𝔽.filter (fun X => X.card = 2)) ∪ P2Heavy
  let toEdge (p : Finset (Fin q)) : Sym2 (Fin q) :=
    if h : p.card = 2 then
      let u := (Finset.card_eq_two.mp h).choose
      let v := (Finset.card_eq_two.mp h).choose_spec.choose
      Sym2.mk u v
    else Sym2.mk ⟨0, hq_pos⟩ ⟨0, hq_pos⟩
  have htoEdge_eq : ∀ p : Finset (Fin q), p.card = 2 →
      ∀ u v : Fin q, p = {u, v} → u ≠ v → toEdge p = Sym2.mk u v := by
    intro p hp u v hpuv huv
    simp only [toEdge, dif_pos hp]
    set a := (Finset.card_eq_two.mp hp).choose
    set b' := (Finset.card_eq_two.mp hp).choose_spec.choose
    have hab : a ≠ b' ∧ p = {a, b'} := (Finset.card_eq_two.mp hp).choose_spec.choose_spec
    have heq : ({a, b'} : Finset (Fin q)) = {u, v} := hab.2.symm.trans hpuv
    have ha : a = u ∨ a = v := by
      have : a ∈ ({u, v} : Finset (Fin q)) := by rw [← heq]; simp
      simpa using this
    have hb' : b' = u ∨ b' = v := by
      have : b' ∈ ({u, v} : Finset (Fin q)) := by rw [← heq]; simp
      simpa using this
    rcases ha with rfl | rfl <;> rcases hb' with h | h
    · exact absurd h.symm hab.1
    · rw [h]
    · rw [h, Sym2.eq_swap]
    · exact absurd h.symm hab.1
  set E : Finset (Sym2 (Fin q)) := P2All.image toEdge
  have hP2All_card2 : ∀ p ∈ P2All, p.card = 2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact (Finset.mem_filter.mp h1).2
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
  have hE_loopless : ∀ e ∈ E, ¬ e.IsDiag := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hP2All_card2 p hp)
    rw [htoEdge_eq {u, v} (Finset.card_pair huv) u v rfl huv, Sym2.mk_isDiag_iff]
    exact huv
  have hP2All_card_eq_E : P2All.card = E.card := by
    symm
    apply Finset.card_image_of_injOn
    intro p1 h1 p2 h2 heq
    obtain ⟨u1, v1, h1ne, rfl⟩ := Finset.card_eq_two.mp (hP2All_card2 p1 h1)
    obtain ⟨u2, v2, h2ne, rfl⟩ := Finset.card_eq_two.mp (hP2All_card2 p2 h2)
    rw [htoEdge_eq _ (Finset.card_pair h1ne) u1 v1 rfl h1ne,
        htoEdge_eq _ (Finset.card_pair h2ne) u2 v2 rfl h2ne, Sym2.eq, Sym2.rel_iff',
        Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [Finset.pair_comm]
  set MonoE : Finset (Fin q → Fin c) :=
    Finset.univ.filter (fun χ : Fin q → Fin c => ∀ i j : Fin q, Sym2.mk i j ∈ E → χ i = χ j)
  have hRej_split : RejF ⊆ MonoE ∪ P2Heavy.biUnion (fun p =>
      Finset.univ.filter (fun χ : Fin q → Fin c =>
        χ ∈ RejF ∧ ∀ u ∈ p, ∀ v ∈ p, χ u = χ v → u = v)) := by
    intro χ hχ
    by_cases hmonoE : ∀ i j : Fin q, Sym2.mk i j ∈ E → χ i = χ j
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmonoE⟩)
    · push Not at hmonoE
      rcases hmonoE with ⟨i, j, hijE, hne⟩
      rcases Finset.mem_image.mp hijE with ⟨p, hpAll, hpEq⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hP2All_card2 p hpAll)
      rw [htoEdge_eq _ (Finset.card_pair huv) u v rfl huv, Sym2.eq, Sym2.rel_iff',
          Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at hpEq
      have hχuv : χ u ≠ χ v := by
        rcases hpEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne
        · exact hne.symm
      have hpHeavy : ({u, v} : Finset (Fin q)) ∈ P2Heavy := by
        rcases Finset.mem_union.mp hpAll with hF | hH
        · exfalso
          rcases hnot_inj_of_Rej χ hχ {u, v} (Finset.mem_filter.mp hF).1 with ⟨a, ha, b', hb', hab, hχab⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb'
          rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl
          · exact hab rfl
          · exact hχuv hχab
          · exact hχuv hχab.symm
          · exact hab rfl
        · exact hH
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨{u, v}, hpHeavy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ, ?_⟩⟩
      intro a ha b' hb' hχab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb'
      rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl
      · rfl
      · exact absurd hχab hχuv
      · exact absurd hχab.symm hχuv
      · rfl
  have hHeavy_bound : ∀ p ∈ P2Heavy,
      (Finset.univ.filter (fun χ : Fin q → Fin c =>
        χ ∈ RejF ∧ ∀ u ∈ p, ∀ v ∈ p, χ u = χ v → u = v)).card * c ^ D ≤
        (l.choose 2) ^ D * c ^ q := by
    intro p hp
    have hpD : D ≤ (ℳp p).card := (Finset.mem_filter.mp hp).2
    obtain ⟨ℳ', hℳ'sub, hℳ'card⟩ := Finset.exists_subset_card_eq hpD
    set Ys : List (Finset (Fin q)) := ℳ'.toList
    have hYs_len : Ys.length = D := by rw [Finset.length_toList, hℳ'card]
    have hYs_pw : Ys.Pairwise Disjoint := by
      have hnd : Ys.Nodup := Finset.nodup_toList ℳ'
      rw [List.pairwise_iff_forall_sublist]
      intro a b' hab
      have ha : a ∈ ℳ' := Finset.mem_toList.mp (hab.subset (by simp))
      have hb' : b' ∈ ℳ' := Finset.mem_toList.mp (hab.subset (by simp))
      exact hℳp_pw p (hℳ'sub ha) (hℳ'sub hb') (List.pairwise_iff_forall_sublist.mp hnd hab)
    have hYs_disj : ∀ Y ∈ Ys, Disjoint p Y := fun Y hY => (hℳp_prop p Y (hℳ'sub (Finset.mem_toList.mp hY))).1
    have hYs_card : ∀ Y ∈ Ys, (p ∪ Y).card ≤ l := fun Y hY => h𝔽_le _ (hℳp_prop p Y (hℳ'sub (Finset.mem_toList.mp hY))).2
    have hsub : Finset.univ.filter (fun χ : Fin q → Fin c =>
          χ ∈ RejF ∧ ∀ u ∈ p, ∀ v ∈ p, χ u = χ v → u = v) ⊆
        Finset.univ.filter (fun χ : Fin q → Fin c =>
          (∀ u ∈ p, ∀ v ∈ p, χ u = χ v → u = v) ∧
          ∀ Y ∈ Ys, ∃ u ∈ p ∪ Y, ∃ v ∈ p ∪ Y, u ≠ v ∧ χ u = χ v) := by
      intro χ hχ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ ⊢
      exact ⟨hχ.2, fun Y hY => hnot_inj_of_Rej χ hχ.1 (p ∪ Y) (hℳp_prop p Y (hℳ'sub (Finset.mem_toList.mp hY))).2⟩
    rw [← hYs_len]
    exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans
      (card_all_noninjective_le (c := c) p Ys hYs_pw hYs_disj hYs_card)
  set Comp : ℕ := Nat.card (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin q)))).ConnectedComponent
  have hE_bound_comp := edge_bound_components q E hE_loopless
  have hComp_le_q : Comp ≤ q := hE_bound_comp.1
  have hMonoE_card : MonoE.card = c ^ Comp := by
    have hnc := card_colorings_eq q c E
    rw [← Set.ncard_coe_finset MonoE]
    have hset : (MonoE : Set (Fin q → Fin c)) = {χ : Fin q → Fin c | ∀ i j : Fin q, Sym2.mk i j ∈ E → χ i = χ j} := by
      ext χ; simp [MonoE]
    rw [hset]; exact hnc
  have hP2Heavy_card : P2Heavy.card ≤ t ^ 2 := by
    calc P2Heavy.card ≤ P2T.card := Finset.card_filter_le _ _
      _ = T.card.choose 2 := Finset.card_powersetCard 2 T
      _ ≤ t.choose 2 := Nat.choose_le_choose 2 hT_card
      _ = t * (t - 1) / 2 := Nat.choose_two_right t
      _ ≤ t * (t - 1) := Nat.div_le_self _ 2
      _ ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
      _ = t ^ 2 := by ring
  have hratio_gt1 : (1 : ℝ) < (c : ℝ) / (l.choose 2 : ℝ) := by
    rw [one_lt_div (by positivity : (0 : ℝ) < (l.choose 2 : ℝ))]; exact_mod_cast hl2_lt_c
  have hlog_den_pos : 0 < Real.log ((c : ℝ) / (l.choose 2 : ℝ)) := Real.log_pos hratio_gt1
  have hD_strict : (2 * (t : ℝ) ^ 2 * (e : ℝ) / (b : ℝ)) < ((c : ℝ) / (l.choose 2 : ℝ)) ^ D := by
    have hfl : Real.log (2 * (t : ℝ) ^ 2 * e / b) / Real.log ((c : ℝ) / l.choose 2) < (D : ℝ) := by
      rw [hD]; push_cast; exact Nat.lt_floor_add_one _
    have h1 : Real.log (2 * (t : ℝ) ^ 2 * e / b) < (D : ℝ) * Real.log ((c : ℝ) / l.choose 2) :=
      (div_lt_iff₀ hlog_den_pos).mp hfl
    have hpos1 : (0 : ℝ) < 2 * (t : ℝ) ^ 2 * e / b := by positivity
    have hpos2 : (0 : ℝ) < (c : ℝ) / l.choose 2 := by positivity
    rw [← Real.exp_log hpos1]
    have hpow : ((c : ℝ) / l.choose 2) ^ D = Real.exp ((D : ℝ) * Real.log ((c : ℝ) / l.choose 2)) := by
      rw [Real.exp_nat_mul, Real.exp_log hpos2]
    rw [hpow]; exact Real.exp_lt_exp.mpr h1
  have hqComp_le_R : q - Comp ≤ R := by
    have h1 : RejF.card ≤ MonoE.card + ∑ p ∈ P2Heavy,
        (Finset.univ.filter (fun χ : Fin q → Fin c =>
          χ ∈ RejF ∧ ∀ u ∈ p, ∀ v ∈ p, χ u = χ v → u = v)).card :=
      (Finset.card_le_card hRej_split).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    have hsum_nat : (∑ p ∈ P2Heavy,
        (Finset.univ.filter (fun χ : Fin q → Fin c =>
          χ ∈ RejF ∧ ∀ u ∈ p, ∀ v ∈ p, χ u = χ v → u = v)).card) * c ^ D ≤
        t ^ 2 * ((l.choose 2) ^ D * c ^ q) := by
      calc _ = ∑ p ∈ P2Heavy, (Finset.univ.filter (fun χ : Fin q → Fin c =>
            χ ∈ RejF ∧ ∀ u ∈ p, ∀ v ∈ p, χ u = χ v → u = v)).card * c ^ D := by rw [Finset.sum_mul]
        _ ≤ ∑ _p ∈ P2Heavy, ((l.choose 2) ^ D * c ^ q) := Finset.sum_le_sum hHeavy_bound
        _ = P2Heavy.card * ((l.choose 2) ^ D * c ^ q) := by simp
        _ ≤ t ^ 2 * ((l.choose 2) ^ D * c ^ q) := Nat.mul_le_mul_right _ hP2Heavy_card
    have h1R : (RejF.card : ℝ) ≤ (c : ℝ) ^ Comp + (∑ p ∈ P2Heavy,
        ((Finset.univ.filter (fun χ : Fin q → Fin c =>
          χ ∈ RejF ∧ ∀ u ∈ p, ∀ v ∈ p, χ u = χ v → u = v)).card : ℝ)) := by
      rw [hMonoE_card] at h1; exact_mod_cast h1
    have hsumR : (∑ p ∈ P2Heavy,
        ((Finset.univ.filter (fun χ : Fin q → Fin c =>
          χ ∈ RejF ∧ ∀ u ∈ p, ∀ v ∈ p, χ u = χ v → u = v)).card : ℝ)) ≤
        (t : ℝ) ^ 2 * ((l.choose 2 : ℝ) / (c : ℝ)) ^ D * (c : ℝ) ^ q := by
      have hcD_pos : (0 : ℝ) < (c : ℝ) ^ D := by positivity
      have hcast : (∑ p ∈ P2Heavy,
          ((Finset.univ.filter (fun χ : Fin q → Fin c =>
            χ ∈ RejF ∧ ∀ u ∈ p, ∀ v ∈ p, χ u = χ v → u = v)).card : ℝ)) * (c : ℝ) ^ D ≤
          (t : ℝ) ^ 2 * ((l.choose 2 : ℝ) ^ D * (c : ℝ) ^ q) := by exact_mod_cast hsum_nat
      rw [div_pow]
      have hrew : (t : ℝ) ^ 2 * ((l.choose 2 : ℝ) ^ D / (c : ℝ) ^ D) * (c : ℝ) ^ q =
          ((t : ℝ) ^ 2 * ((l.choose 2 : ℝ) ^ D * (c : ℝ) ^ q)) / (c : ℝ) ^ D := by ring
      rw [hrew, le_div_iff₀ hcD_pos]; exact hcast
    have hD_term : (t : ℝ) ^ 2 * ((l.choose 2 : ℝ) / (c : ℝ)) ^ D < (b : ℝ) / (2 * (e : ℝ)) := by
      have hinv : ((l.choose 2 : ℝ) / (c : ℝ)) ^ D = (((c : ℝ) / (l.choose 2 : ℝ)) ^ D)⁻¹ := by
        rw [← inv_pow, inv_div]
      rw [hinv]
      have hpos3 : (0 : ℝ) < ((c : ℝ) / (l.choose 2 : ℝ)) ^ D := by positivity
      rw [← div_eq_mul_inv, div_lt_div_iff₀ hpos3 (by positivity : (0 : ℝ) < 2 * (e : ℝ))]
      have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < (b : ℝ))).mp hD_strict
      linarith
    have hrejR : (b : ℝ) / (e : ℝ) * (c : ℝ) ^ q ≤ (RejF.card : ℝ) := by
      have hcast : (b : ℝ) * (c : ℝ) ^ q ≤ (RejF.card : ℝ) * (e : ℝ) := by exact_mod_cast hrej
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (e : ℝ))]; exact hcast
    have hComp_gt : (b : ℝ) / (2 * (e : ℝ)) * (c : ℝ) ^ q < (c : ℝ) ^ Comp := by
      have hcqR : (0 : ℝ) < (c : ℝ) ^ q := by positivity
      have h2 := mul_lt_mul_of_pos_right hD_term hcqR
      have hhalf : (b : ℝ) / (e : ℝ) * (c : ℝ) ^ q - (b : ℝ) / (2 * (e : ℝ)) * (c : ℝ) ^ q =
          (b : ℝ) / (2 * (e : ℝ)) * (c : ℝ) ^ q := by ring
      linarith
    have hpow_lt : (c : ℝ) ^ (q - Comp) < 2 * (e : ℝ) / (b : ℝ) := by
      have hcq_split : (c : ℝ) ^ q = (c : ℝ) ^ (q - Comp) * (c : ℝ) ^ Comp := by
        rw [← pow_add, Nat.sub_add_cancel hComp_le_q]
      rw [hcq_split] at hComp_gt
      have hComp_pos : (0 : ℝ) < (c : ℝ) ^ Comp := by positivity
      have hlt1 : (b : ℝ) / (2 * (e : ℝ)) * (c : ℝ) ^ (q - Comp) < 1 := by
        have : ((b : ℝ) / (2 * (e : ℝ)) * (c : ℝ) ^ (q - Comp)) * (c : ℝ) ^ Comp < 1 * (c : ℝ) ^ Comp := by linarith
        exact lt_of_mul_lt_mul_right this (le_of_lt hComp_pos)
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (e : ℝ))] at hlt1
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (b : ℝ))]
      linarith
    have hR_strict : 2 * (e : ℝ) / (b : ℝ) < (c : ℝ) ^ (R + 1) := by
      have hlogc : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
      have hfl : Real.log (2 * (e : ℝ) / b) / Real.log (c : ℝ) < (R : ℝ) + 1 := by
        rw [hR]; exact Nat.lt_floor_add_one _
      have h1' : Real.log (2 * (e : ℝ) / b) < ((R + 1 : ℕ) : ℝ) * Real.log (c : ℝ) := by
        push_cast; exact (div_lt_iff₀ hlogc).mp hfl
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * (e : ℝ) / b)]
      have hpow : (c : ℝ) ^ (R + 1) = Real.exp (((R + 1 : ℕ) : ℝ) * Real.log (c : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      rw [hpow]; exact Real.exp_lt_exp.mpr h1'
    have hpow_nat : c ^ (q - Comp) < c ^ (R + 1) := by
      have : ((c ^ (q - Comp) : ℕ) : ℝ) < ((c ^ (R + 1) : ℕ) : ℝ) := by
        push_cast; exact hpow_lt.trans hR_strict
      exact_mod_cast this
    have hlt_exp : q - Comp < R + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < c)).mp hpow_nat
    omega
  rw [hP2All_card_eq_E]
  exact hE_bound_comp.2.trans (Nat.choose_le_choose 2 (by omega))

private lemma build_3cover_card {q l t D : ℕ}
    (T : Finset (Fin q)) (hT_card : T.card ≤ t)
    (𝔽 : Finset (Finset (Fin q))) (h𝔽_le : ∀ X ∈ 𝔽, X.card ≤ l)
    (ℳp : Finset (Fin q) → Finset (Finset (Fin q)))
    (hℳp_prop : ∀ p Y, Y ∈ ℳp p → Disjoint p Y ∧ p ∪ Y ∈ 𝔽) :
    let P2Light := (T.powersetCard 2).filter (fun p => (ℳp p).card < D)
    let 𝒯 := T.powersetCard 3 ∪ P2Light.biUnion (fun p => ((ℳp p).biUnion id).image (fun w => insert w p))
    (∀ S ∈ 𝒯, S.card = 3) ∧
    𝒯.card ≤ t.choose 3 + t.choose 2 * (D - 1) * (l - 2) := by
  classical
  set P2T := T.powersetCard 2
  set P2Light := P2T.filter (fun p => (ℳp p).card < D)
  set 𝒯₁ := T.powersetCard 3
  set 𝒯₂ := P2Light.biUnion (fun p => ((ℳp p).biUnion id).image (fun w => insert w p))
  set 𝒯 := 𝒯₁ ∪ 𝒯₂
  constructor
  · intro S hS
    rcases Finset.mem_union.mp hS with hS1 | hS2
    · exact (Finset.mem_powersetCard.mp hS1).2
    · rcases Finset.mem_biUnion.mp hS2 with ⟨p, hpL, hS2'⟩
      rcases Finset.mem_image.mp hS2' with ⟨w, hw, rfl⟩
      have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpL).1).2
      rcases Finset.mem_biUnion.mp hw with ⟨M, hM, hwM⟩
      have hdisj : Disjoint p M := (hℳp_prop p M hM).1
      have hwNot : w ∉ p := Finset.disjoint_right.mp hdisj hwM
      rw [Finset.card_insert_of_notMem hwNot, hp2]
  · have h1 : 𝒯₁.card ≤ t.choose 3 := by
      rw [Finset.card_powersetCard]; exact Nat.choose_le_choose 3 hT_card
    have h2 : 𝒯₂.card ≤ t.choose 2 * (D - 1) * (l - 2) := by
      have hper : ∀ p ∈ P2Light, (((ℳp p).biUnion id).image (fun w => insert w p)).card ≤ (D - 1) * (l - 2) := by
        intro p hpL
        have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpL).1).2
        have hltD : (ℳp p).card < D := (Finset.mem_filter.mp hpL).2
        calc (((ℳp p).biUnion id).image (fun w => insert w p)).card
            ≤ ((ℳp p).biUnion id).card := Finset.card_image_le
          _ ≤ ∑ M ∈ ℳp p, M.card := Finset.card_biUnion_le
          _ ≤ ∑ _M ∈ ℳp p, (l - 2) := Finset.sum_le_sum (fun M hM => by
              have ⟨hdisj, hF⟩ := hℳp_prop p M hM
              have hle := h𝔽_le _ hF
              have hcu := Finset.card_union_of_disjoint hdisj
              omega)
          _ = (ℳp p).card * (l - 2) := by simp
          _ ≤ (D - 1) * (l - 2) := Nat.mul_le_mul_right _ (by omega)
      calc 𝒯₂.card ≤ ∑ p ∈ P2Light, (((ℳp p).biUnion id).image (fun w => insert w p)).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ P2Light, ((D - 1) * (l - 2)) := Finset.sum_le_sum hper
        _ = P2Light.card * ((D - 1) * (l - 2)) := by simp
        _ ≤ t.choose 2 * ((D - 1) * (l - 2)) := Nat.mul_le_mul_right _
            ((Finset.card_filter_le _ _).trans ((Finset.card_powersetCard 2 T).le.trans (Nat.choose_le_choose 2 hT_card)))
        _ = t.choose 2 * (D - 1) * (l - 2) := by ring
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)

end PEqualNP.Outside.L_clb_546_aux

theorem PEqualNP.Outside.L_clb_546 :
  ∀ (q c k l b e r' t D R : ℕ) (g : (Fin q → Fin q → Bool) → Bool),
    (∀ G H : Fin q → Fin q → Bool, (∀ i j : Fin q, G i j ≤ H i j) → g G ≤ g H) →
    2 ≤ l → 3 ≤ k → l * (l - 1) < 2 * c → 0 < b →
    b * c ^ q ≤ {χ : Fin q → Fin c | g (fun i j => decide (χ i ≠ χ j)) = false}.ncard * e →
    r' = ⌊Real.log ((e : ℝ) / b) / Real.log ((c : ℝ) / l.choose 2)⌋₊ →
    t = (r' * l) ^ 2 →
    D = ⌊Real.log (2 * (t : ℝ) ^ 2 * e / b) / Real.log ((c : ℝ) / l.choose 2)⌋₊ + 1 →
    R = ⌊Real.log (2 * (e : ℝ) / b) / Real.log (c : ℝ)⌋₊ →
    {K : Finset (Fin q) | K.card = k ∧ ∃ X : Finset (Fin q), X ⊆ K ∧ 2 ≤ X.card ∧ X.card ≤ l ∧
        g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true}.ncard * (q * (q - 1) * (q - 2)) ≤
      ((R + 1).choose 2 * (k * (k - 1) * (q - 2)) +
        (t.choose 3 + t.choose 2 * (D - 1) * (l - 2)) * (k * (k - 1) * (k - 2))) * q.choose k := by
  classical
  intro q c k l b e r' t D R g hmono hl hk hlc hb hrej hr' ht hD hR
  by_cases hkq : k ≤ q
  swap
  · have hemp : {K : Finset (Fin q) | K.card = k ∧ ∃ X : Finset (Fin q), X ⊆ K ∧ 2 ≤ X.card ∧ X.card ≤ l ∧
        g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true} = ∅ := by
      ext K
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hKc _
      have : K.card ≤ q := (Finset.card_le_univ K).trans (by simp)
      omega
    rw [hemp, Set.ncard_empty, zero_mul]
    exact Nat.zero_le _
  have hl2_pos : 1 ≤ l.choose 2 := by
    rw [Nat.choose_two_right]
    have h1 : 1 ≤ l - 1 := by omega
    have h2 : 2 ≤ l * (l - 1) := by
      calc 2 = 2 * 1 := by ring
        _ ≤ l * (l - 1) := Nat.mul_le_mul hl h1
    omega
  have hl2_lt_c : l.choose 2 < c := by rw [Nat.choose_two_right]; omega
  have hc2 : 2 ≤ c := by omega
  have hcq_pos : 0 < c ^ q := by positivity
  set RejF : Finset (Fin q → Fin c) :=
    Finset.univ.filter (fun χ : Fin q → Fin c => g (fun i j => decide (χ i ≠ χ j)) = false)
  have hRej_nc : {χ : Fin q → Fin c | g (fun i j => decide (χ i ≠ χ j)) = false}.ncard = RejF.card := by
    rw [← Set.ncard_coe_finset RejF]; congr 1; ext χ; simp [RejF]
  rw [hRej_nc] at hrej
  have hRej_le : RejF.card ≤ c ^ q :=
    (Finset.card_filter_le _ _).trans_eq (by simp [Fintype.card_fin])
  have hbe : b ≤ e := by
    have : b * c ^ q ≤ c ^ q * e := hrej.trans (Nat.mul_le_mul_right e hRej_le)
    nlinarith
  have he_pos : 0 < e := by omega
  set 𝔽 : Finset (Finset (Fin q)) :=
    Finset.univ.filter (fun X : Finset (Fin q) =>
      2 ≤ X.card ∧ X.card ≤ l ∧ g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true)
  have h𝔽_le : ∀ X ∈ 𝔽, X.card ≤ l := fun X hX => (Finset.mem_filter.mp hX).2.2.1
  have hnot_inj_of_Rej : ∀ χ ∈ RejF, ∀ X ∈ 𝔽, ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ χ u = χ v := by
    intro χ hχ X hX
    have hχ' := (Finset.mem_filter.mp hχ).2
    have hX' := (Finset.mem_filter.mp hX).2
    by_contra hall
    push Not at hall
    have hle : ∀ i j : Fin q, decide (i ∈ X ∧ j ∈ X ∧ i ≠ j) ≤ decide (χ i ≠ χ j) := by
      intro i j
      by_cases h : i ∈ X ∧ j ∈ X ∧ i ≠ j
      · have hne : χ i ≠ χ j := hall i h.1 j h.2.1 h.2.2; simp [h, hne]
      · simp [h]
    have hg := hmono _ _ hle
    rw [hX'.2.2, hχ'] at hg
    exact absurd hg (by decide)
  have hratio_gt1 : (1 : ℝ) < (c : ℝ) / (l.choose 2 : ℝ) := by
    rw [one_lt_div (by positivity : (0 : ℝ) < (l.choose 2 : ℝ))]; exact_mod_cast hl2_lt_c
  have hlog_den_pos : 0 < Real.log ((c : ℝ) / (l.choose 2 : ℝ)) := Real.log_pos hratio_gt1
  have hr'_strict : ((e : ℝ) / (b : ℝ)) < ((c : ℝ) / (l.choose 2 : ℝ)) ^ (r' + 1) := by
    have hfl : Real.log ((e : ℝ) / b) / Real.log ((c : ℝ) / l.choose 2) < (r' : ℝ) + 1 := by
      rw [hr']; exact Nat.lt_floor_add_one _
    have h1 : Real.log ((e : ℝ) / b) < ((r' + 1 : ℕ) : ℝ) * Real.log ((c : ℝ) / l.choose 2) := by
      push_cast; exact (div_lt_iff₀ hlog_den_pos).mp hfl
    have hpos_eb : (0 : ℝ) < (e : ℝ) / b := by positivity
    have hpos_rat : (0 : ℝ) < (c : ℝ) / l.choose 2 := by positivity
    rw [← Real.exp_log hpos_eb]
    have hpow : ((c : ℝ) / l.choose 2) ^ (r' + 1) = Real.exp (((r' + 1 : ℕ) : ℝ) * Real.log ((c : ℝ) / l.choose 2)) := by
      rw [Real.exp_nat_mul, Real.exp_log hpos_rat]
    rw [hpow]; exact Real.exp_lt_exp.mpr h1
  have hno_r_plus_1 : ∀ (C : Finset (Fin q)), C.card ≤ 1 → ∀ (ℳ : Finset (Finset (Fin q))),
      (ℳ : Set (Finset (Fin q))).PairwiseDisjoint id →
      (∀ Y ∈ ℳ, Disjoint C Y ∧ C ∪ Y ∈ 𝔽) → ℳ.card ≤ r' := by
    intro C hC1 ℳ hpw hℳ
    by_contra hgt
    have hge : r' + 1 ≤ ℳ.card := by omega
    obtain ⟨ℳ', hℳ'sub, hℳ'card⟩ := Finset.exists_subset_card_eq hge
    set Ys : List (Finset (Fin q)) := ℳ'.toList
    have hYs_len : Ys.length = r' + 1 := by rw [Finset.length_toList, hℳ'card]
    have hYs_pw : Ys.Pairwise Disjoint := by
      have hnd : Ys.Nodup := Finset.nodup_toList ℳ'
      rw [List.pairwise_iff_forall_sublist]
      intro a b' hab
      have ha : a ∈ ℳ' := Finset.mem_toList.mp (hab.subset (by simp))
      have hb' : b' ∈ ℳ' := Finset.mem_toList.mp (hab.subset (by simp))
      exact hpw (hℳ'sub ha) (hℳ'sub hb') (List.pairwise_iff_forall_sublist.mp hnd hab)
    have hYs_disj : ∀ Y ∈ Ys, Disjoint C Y := fun Y hY => (hℳ Y (hℳ'sub (Finset.mem_toList.mp hY))).1
    have hYs_card : ∀ Y ∈ Ys, (C ∪ Y).card ≤ l := fun Y hY => h𝔽_le _ (hℳ Y (hℳ'sub (Finset.mem_toList.mp hY))).2
    have hbound := PEqualNP.Outside.L_clb_546_aux.card_all_noninjective_le (c := c) C Ys hYs_pw hYs_disj hYs_card
    have hRej_sub : RejF ⊆ Finset.univ.filter (fun χ : Fin q → Fin c =>
        (∀ u ∈ C, ∀ v ∈ C, χ u = χ v → u = v) ∧
        ∀ Y ∈ Ys, ∃ u ∈ C ∪ Y, ∃ v ∈ C ∪ Y, u ≠ v ∧ χ u = χ v) := by
      intro χ hχ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun u hu v hv _ => Finset.card_le_one.mp hC1 u hu v hv,
             fun Y hY => hnot_inj_of_Rej χ hχ (C ∪ Y) (hℳ Y (hℳ'sub (Finset.mem_toList.mp hY))).2⟩
    have hnat : RejF.card * c ^ (r' + 1) ≤ (l.choose 2) ^ (r' + 1) * c ^ q := by
      rw [← hYs_len]; exact (Nat.mul_le_mul_right _ (Finset.card_le_card hRej_sub)).trans hbound
    have hcomb : b * c ^ q * c ^ (r' + 1) ≤ (l.choose 2) ^ (r' + 1) * c ^ q * e := by
      calc b * c ^ q * c ^ (r' + 1)
          ≤ (RejF.card * e) * c ^ (r' + 1) := Nat.mul_le_mul_right _ hrej
        _ = (RejF.card * c ^ (r' + 1)) * e := by ring
        _ ≤ ((l.choose 2) ^ (r' + 1) * c ^ q) * e := Nat.mul_le_mul_right _ hnat
    have hbc : b * c ^ (r' + 1) ≤ (l.choose 2) ^ (r' + 1) * e := by
      have : (b * c ^ (r' + 1)) * c ^ q ≤ ((l.choose 2) ^ (r' + 1) * e) * c ^ q := by linarith
      exact Nat.le_of_mul_le_mul_right this hcq_pos
    have hbcR : (b : ℝ) * (c : ℝ) ^ (r' + 1) ≤ (l.choose 2 : ℝ) ^ (r' + 1) * (e : ℝ) := by exact_mod_cast hbc
    have hdiv_le : ((c : ℝ) / (l.choose 2 : ℝ)) ^ (r' + 1) ≤ (e : ℝ) / (b : ℝ) := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  by_cases hr'0 : r' = 0
  · have h𝔽_emp : 𝔽 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro X hX
      have h1 := hno_r_plus_1 ∅ (by simp) {X} (by simp)
        (fun Y hY => by simp at hY; subst hY; exact ⟨by simp, by simpa using hX⟩)
      simp [hr'0] at h1
    have hemp : {K : Finset (Fin q) | K.card = k ∧ ∃ X : Finset (Fin q), X ⊆ K ∧ 2 ≤ X.card ∧ X.card ≤ l ∧
        g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true} = ∅ := by
      ext K
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      intro _ X _ h2 hl' hg'
      have hXF : X ∈ 𝔽 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hl', hg'⟩
      rw [h𝔽_emp] at hXF; simp at hXF
    rw [hemp, Set.ncard_empty, zero_mul]
    exact Nat.zero_le _
  have hr'_pos : 1 ≤ r' := Nat.pos_of_ne_zero hr'0
  have ht_pos : 1 ≤ t := by rw [ht]; exact Nat.one_le_pow 2 _ (Nat.mul_pos hr'_pos (by omega))
  obtain ⟨T, hT_card', hT_hit2⟩ := PEqualNP.Outside.L_clb_546_aux.build_hitting_T hl hr'_pos 𝔽 h𝔽_le hno_r_plus_1
  have hT_card : T.card ≤ t := by rwa [ht]
  have hPet_ex : ∀ p : Finset (Fin q),
      ∃ ℳp : Finset (Finset (Fin q)),
        (∀ Y ∈ ℳp, Disjoint p Y ∧ p ∪ Y ∈ 𝔽) ∧
        (ℳp : Set (Finset (Fin q))).PairwiseDisjoint id ∧
        ∀ X ∈ 𝔽, 3 ≤ X.card → p ⊆ X → p.card = 2 → ∃ M ∈ ℳp, ((X \ p) ∩ M).Nonempty := by
    intro p
    set ℱp : Finset (Finset (Fin q)) := (𝔽.filter (fun X => 3 ≤ X.card ∧ p ⊆ X ∧ p.card = 2)).image (fun X => X \ p)
    have hℱp_ne : ∀ Y ∈ ℱp, Y.Nonempty := by
      intro Y hY
      rcases Finset.mem_image.mp hY with ⟨X, hXf, rfl⟩
      have ⟨_, h3, hpX, hp2⟩ := Finset.mem_filter.mp hXf
      have hcardS := Finset.card_sdiff_of_subset hpX
      exact Finset.card_pos.mp (by omega)
    obtain ⟨ℳp, hℳpsub, hℳppw, hℳphit⟩ := PEqualNP.Outside.L_clb_546_aux.exists_max_disjoint_ne ℱp hℱp_ne
    refine ⟨ℳp, ?_, hℳppw, ?_⟩
    · intro Y hY
      rcases Finset.mem_image.mp (hℳpsub hY) with ⟨X, hXf, rfl⟩
      have ⟨hXF, _, hpX, _⟩ := Finset.mem_filter.mp hXf
      exact ⟨Finset.disjoint_sdiff, by rw [Finset.union_sdiff_of_subset hpX]; exact hXF⟩
    · intro X hXF h3 hpX hp2
      exact hℳphit (X \ p) (Finset.mem_image.mpr ⟨X, Finset.mem_filter.mpr ⟨hXF, h3, hpX, hp2⟩, rfl⟩)
  choose ℳp hℳp_prop hℳp_pw hℳp_hit using hPet_ex
  set P2T := T.powersetCard 2
  set P2Heavy := P2T.filter (fun p => D ≤ (ℳp p).card)
  set P2Light := P2T.filter (fun p => (ℳp p).card < D)
  set P2All := (𝔽.filter (fun X => X.card = 2)) ∪ P2Heavy
  set 𝒯 := T.powersetCard 3 ∪ P2Light.biUnion (fun p => ((ℳp p).biUnion id).image (fun w => insert w p))
  have hP2All_card2 : ∀ p ∈ P2All, p.card = 2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact (Finset.mem_filter.mp h1).2
    · exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).2
  have hP2All_bound : P2All.card ≤ (R + 1).choose 2 :=
    PEqualNP.Outside.L_clb_546_aux.bound_P2All_card (by omega) hc2 hl2_pos hl2_lt_c hb he_pos ht_pos
      hD hR RejF hrej 𝔽 h𝔽_le hnot_inj_of_Rej T hT_card ℳp hℳp_prop hℳp_pw
  have ⟨h𝒯_card3, h𝒯_card⟩ :=
    PEqualNP.Outside.L_clb_546_aux.build_3cover_card (D := D) T hT_card 𝔽 h𝔽_le ℳp hℳp_prop
  have hcover : {K : Finset (Fin q) | K.card = k ∧ ∃ X : Finset (Fin q), X ⊆ K ∧ 2 ≤ X.card ∧ X.card ≤ l ∧
      g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true} ⊆
      (⋃ p ∈ P2All, {K : Finset (Fin q) | K.card = k ∧ p ⊆ K}) ∪
      (⋃ S ∈ 𝒯, {K : Finset (Fin q) | K.card = k ∧ S ⊆ K}) := by
    intro K hK
    rcases hK with ⟨hKc, X, hXK, hX2, hXl, hXg⟩
    have hXF : X ∈ 𝔽 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX2, hXl, hXg⟩
    by_cases hXeq2 : X.card = 2
    · left
      rw [Set.mem_iUnion₂]
      exact ⟨X, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hXF, hXeq2⟩), hKc, hXK⟩
    · have hX3c : 3 ≤ X.card := by omega
      have hXT2 : 2 ≤ (X ∩ T).card := hT_hit2 X hXF hX3c
      by_cases hXT3 : 3 ≤ (X ∩ T).card
      · right
        obtain ⟨S, hSsub, hS3⟩ := Finset.exists_subset_card_eq hXT3
        rw [Set.mem_iUnion₂]
        exact ⟨S, Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨hSsub.trans Finset.inter_subset_right, hS3⟩),
          hKc, hSsub.trans (Finset.inter_subset_left.trans hXK)⟩
      · have hXT_eq2 : (X ∩ T).card = 2 := by omega
        set p : Finset (Fin q) := X ∩ T
        have hpP2T : p ∈ P2T := Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hXT_eq2⟩
        by_cases hpH : D ≤ (ℳp p).card
        · left
          rw [Set.mem_iUnion₂]
          exact ⟨p, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpP2T, hpH⟩),
            hKc, Finset.inter_subset_left.trans hXK⟩
        · right
          have hpL : p ∈ P2Light := Finset.mem_filter.mpr ⟨hpP2T, by omega⟩
          obtain ⟨M, hM, ⟨w, hw⟩⟩ := hℳp_hit p X hXF hX3c Finset.inter_subset_left hXT_eq2
          rw [Finset.mem_inter, Finset.mem_sdiff] at hw
          rw [Set.mem_iUnion₂]
          refine ⟨insert w p, Finset.mem_union_right _ ?_, hKc, Finset.insert_subset (hXK hw.1.1) (Finset.inter_subset_left.trans hXK)⟩
          exact Finset.mem_biUnion.mpr ⟨p, hpL, Finset.mem_image.mpr ⟨w, Finset.mem_biUnion.mpr ⟨M, hM, hw.2⟩, rfl⟩⟩
  have hnc_le : {K : Finset (Fin q) | K.card = k ∧ ∃ X : Finset (Fin q), X ⊆ K ∧ 2 ≤ X.card ∧ X.card ≤ l ∧
      g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true}.ncard ≤
      P2All.card * (q - 2).choose (k - 2) + 𝒯.card * (q - 3).choose (k - 3) := by
    have h1 := Set.ncard_le_ncard hcover (Set.toFinite _)
    have h2 := Set.ncard_union_le
      (⋃ p ∈ P2All, {K : Finset (Fin q) | K.card = k ∧ p ⊆ K})
      (⋃ S ∈ 𝒯, {K : Finset (Fin q) | K.card = k ∧ S ⊆ K})
    have h3 : (⋃ p ∈ P2All, {K : Finset (Fin q) | K.card = k ∧ p ⊆ K}).ncard ≤ P2All.card * (q - 2).choose (k - 2) := by
      calc _ ≤ ∑ p ∈ P2All, {K : Finset (Fin q) | K.card = k ∧ p ⊆ K}.ncard :=
            PEqualNP.Outside.L_clb_546_aux.ncard_biUnion_le_sum P2All _
        _ = ∑ _p ∈ P2All, (q - 2).choose (k - 2) := Finset.sum_congr rfl (fun p hp =>
            PEqualNP.Outside.L_clb_546_aux.card_ksets_superset_mul p (hP2All_card2 p hp) (by omega) hkq)
        _ = P2All.card * (q - 2).choose (k - 2) := by simp
    have h4 : (⋃ S ∈ 𝒯, {K : Finset (Fin q) | K.card = k ∧ S ⊆ K}).ncard ≤ 𝒯.card * (q - 3).choose (k - 3) := by
      calc _ ≤ ∑ S ∈ 𝒯, {K : Finset (Fin q) | K.card = k ∧ S ⊆ K}.ncard :=
            PEqualNP.Outside.L_clb_546_aux.ncard_biUnion_le_sum 𝒯 _
        _ = ∑ _S ∈ 𝒯, (q - 3).choose (k - 3) := Finset.sum_congr rfl (fun S hS =>
            PEqualNP.Outside.L_clb_546_aux.card_ksets_superset_mul S (h𝒯_card3 S hS) hk hkq)
        _ = 𝒯.card * (q - 3).choose (k - 3) := by simp
    exact h1.trans (h2.trans (Nat.add_le_add h3 h4))
  have hid2 : (q - 2).choose (k - 2) * (q * (q - 1) * (q - 2)) = k * (k - 1) * (q - 2) * q.choose k := by
    calc (q - 2).choose (k - 2) * (q * (q - 1) * (q - 2))
        = ((q - 2).choose (k - 2) * (q * (q - 1))) * (q - 2) := by ring
      _ = (k * (k - 1) * q.choose k) * (q - 2) := by rw [PEqualNP.Outside.L_clb_546_aux.choose_sub_two_mul q k (by omega) hkq]
      _ = k * (k - 1) * (q - 2) * q.choose k := by ring
  have hid3 := PEqualNP.Outside.L_clb_546_aux.choose_sub_three_mul q k hk hkq
  calc {K : Finset (Fin q) | K.card = k ∧ ∃ X : Finset (Fin q), X ⊆ K ∧ 2 ≤ X.card ∧ X.card ≤ l ∧
        g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true}.ncard * (q * (q - 1) * (q - 2))
      ≤ (P2All.card * (q - 2).choose (k - 2) + 𝒯.card * (q - 3).choose (k - 3)) * (q * (q - 1) * (q - 2)) :=
        Nat.mul_le_mul_right _ hnc_le
    _ = P2All.card * ((q - 2).choose (k - 2) * (q * (q - 1) * (q - 2))) +
        𝒯.card * ((q - 3).choose (k - 3) * (q * (q - 1) * (q - 2))) := by ring
    _ = P2All.card * (k * (k - 1) * (q - 2) * q.choose k) +
        𝒯.card * (k * (k - 1) * (k - 2) * q.choose k) := by rw [hid2, hid3]
    _ = (P2All.card * (k * (k - 1) * (q - 2)) + 𝒯.card * (k * (k - 1) * (k - 2))) * q.choose k := by ring
    _ ≤ ((R + 1).choose 2 * (k * (k - 1) * (q - 2)) +
        (t.choose 3 + t.choose 2 * (D - 1) * (l - 2)) * (k * (k - 1) * (k - 2))) * q.choose k := by
      refine Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ hP2All_bound) (Nat.mul_le_mul_right _ h𝒯_card))
