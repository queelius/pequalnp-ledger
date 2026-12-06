import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_566_aux

-- Component-coloring bijection and edge bound (reused from verified L_clb_519/546)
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
    · have hinj : (Finset.univ.filter (fun φ : Y → Fin c =>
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
            exact congrFun heq ⟨v, Finset.mem_erase.mpr ⟨huv.symm, hvY⟩⟩
          · simp only [dif_neg hvY]
        · exact congrFun heq ⟨x, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩
      have hcardE : (Finset.univ : Finset (↑(Y.erase u) → Fin c)).card = c ^ (Y.erase u).card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      have her : (Y.erase u).card + 1 = Y.card := Finset.card_erase_add_one huY
      calc _ * c ≤ c ^ (Y.erase u).card * c := Nat.mul_le_mul_right c (hinj.trans_eq hcardE)
        _ = c ^ ((Y.erase u).card + 1) := (pow_succ c _).symm
        _ = c ^ Y.card := by rw [her]
    · by_cases hvY : v ∈ Y
      · have hinj : (Finset.univ.filter (fun φ : Y → Fin c =>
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
      · have huC : u ∈ C := (Finset.mem_union.mp huCY).resolve_right huY
        have hvC : v ∈ C := (Finset.mem_union.mp hvCY).resolve_right hvY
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
    rw [Finset.card_powersetCard]; exact Nat.choose_le_choose 2 hcard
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
    have hIH := ih hpw.2 (fun Z hZ => hdisj Z (List.mem_cons_of_mem Y hZ)) (fun Z hZ => hcard Z (List.mem_cons_of_mem Y hZ))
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
            simpa [hxY] using congrFun heq x
          · funext ⟨x, hx⟩
            simpa [hx] using congrFun heq x
        · intro χ hχ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
          refine ⟨(fun x => χ x.1, fun x => χ x.1), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, and_true, GoodU, Finset.mem_filter, true_and]
            exact ⟨fun u hu v hv heq => hχ.1 u hu v hv heq,
                   fun Z hZ => by rcases hχ.2 Z hZ with ⟨u, hu, v, hv, huv, heq⟩; exact ⟨u, hu, v, hv, huv, heq⟩⟩
          · funext x; by_cases hx : x ∈ Y <;> simp [hx]
      rw [← hprod, Finset.card_product]; simp [Fintype.card_fin]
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
      let χ₀ : Fin q → Fin c := fun x => if h : x ∈ U then ψ ⟨x, h⟩ else ⟨0, hcpos⟩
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
            exact (congrFun h1.2 ⟨x, hxU⟩).trans (congrFun h2.2 ⟨x, hxU⟩).symm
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

private lemma card_ksets_superset {q k s : ℕ} (S : Finset (Fin q))
    (hS : S.card = s) (hsk : s ≤ k) :
    {K : Finset (Fin q) | K.card = k ∧ S ⊆ K}.ncard = (q - s).choose (k - s) := by
  classical
  set A : Finset (Finset (Fin q)) := Finset.univ.filter (fun K : Finset (Fin q) => K.card = k ∧ S ⊆ K)
  have hnc : {K : Finset (Fin q) | K.card = k ∧ S ⊆ K}.ncard = A.card := by
    rw [← Set.ncard_coe_finset A]; congr 1; ext K; simp [A]
  rw [hnc]
  set U : Finset (Fin q) := Finset.univ \ S
  have hU : U.card = q - s := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  have hbij : A.card = (U.powersetCard (k - s)).card := by
    refine Finset.card_bij (fun K _ => K \ S) ?_ ?_ ?_
    · intro K hK
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hK ⊢
      refine ⟨fun z hz => by simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and] at hz ⊢; exact hz.2, ?_⟩
      rw [Finset.card_sdiff_of_subset hK.2, hK.1, hS]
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
    rw [hq2, hk2] at this; linarith
  have h2 : q * (q - 1).choose (k - 1) = k * q.choose k := by
    have := Nat.add_one_mul_choose_eq (q - 1) (k - 1)
    have hq1 : q - 1 + 1 = q := by omega
    have hk1 : k - 1 + 1 = k := by omega
    rw [hq1, hk1] at this; linarith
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
    rw [hq3, hk3] at this; linarith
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

-- Build compact pair cover P2_small of size ≤ (r' * l)^2 hitting every X ∈ 𝔽₃
private lemma build_small_pair_cover {q l r' : ℕ}
    (𝔽 : Finset (Finset (Fin q))) (h𝔽_le : ∀ X ∈ 𝔽, X.card ≤ l)
    (hno_r_plus_1 : ∀ (C : Finset (Fin q)), C.card ≤ 1 → ∀ (ℳ : Finset (Finset (Fin q))),
      (ℳ : Set (Finset (Fin q))).PairwiseDisjoint id →
      (∀ Y ∈ ℳ, Disjoint C Y ∧ C ∪ Y ∈ 𝔽) → ℳ.card ≤ r') :
    ∃ P2 : Finset (Finset (Fin q)),
      (∀ p ∈ P2, p.card = 2) ∧
      P2.card ≤ (r' * l) ^ 2 ∧
      ∀ X ∈ 𝔽, 3 ≤ X.card → ∃ p ∈ P2, p ⊆ X := by
  classical
  set 𝔽₃ : Finset (Finset (Fin q)) := 𝔽.filter (fun X => 3 ≤ X.card)
  have h𝔽₃_ne : ∀ X ∈ 𝔽₃, X.Nonempty := fun X hX => by
    have := (Finset.mem_filter.mp hX).2; exact Finset.card_pos.mp (by omega)
  obtain ⟨ℳ₁, hℳ₁sub, hℳ₁pw, hℳ₁hit⟩ := exists_max_disjoint_ne 𝔽₃ h𝔽₃_ne
  have hℳ₁_card : ℳ₁.card ≤ r' :=
    hno_r_plus_1 ∅ (by simp) ℳ₁ hℳ₁pw (fun Y hY => ⟨by simp, by simpa using (Finset.mem_filter.mp (hℳ₁sub hY)).1⟩)
  set U₁ : Finset (Fin q) := ℳ₁.biUnion id
  have hU₁_card : U₁.card ≤ r' * l := by
    calc U₁.card ≤ ∑ M ∈ ℳ₁, M.card := Finset.card_biUnion_le
      _ ≤ ∑ _M ∈ ℳ₁, l := Finset.sum_le_sum (fun M hM => h𝔽_le M (Finset.mem_filter.mp (hℳ₁sub hM)).1)
      _ = ℳ₁.card * l := by simp
      _ ≤ r' * l := Nat.mul_le_mul_right l hℳ₁_card
  have hU₂_ex : ∀ u : Fin q, ∃ U₂ : Finset (Fin q), U₂.card ≤ r' * l ∧ (∀ w ∈ U₂, w ≠ u) ∧
      ∀ X ∈ 𝔽₃, u ∈ X → ∃ w ∈ U₂, w ∈ X := by
    intro u
    set ℱu : Finset (Finset (Fin q)) := (𝔽₃.filter (fun X => u ∈ X)).image (fun X => X.erase u)
    have hℱu_ne : ∀ Y ∈ ℱu, Y.Nonempty := by
      intro Y hY
      rcases Finset.mem_image.mp hY with ⟨X, hXf, rfl⟩
      have ⟨hX3, huX⟩ := Finset.mem_filter.mp hXf
      have h3 := (Finset.mem_filter.mp hX3).2
      have := Finset.card_erase_add_one huX
      exact Finset.card_pos.mp (by omega)
    obtain ⟨ℳu, hℳusub, hℳupw, hℳuhit⟩ := exists_max_disjoint_ne ℱu hℱu_ne
    have hℳu_card : ℳu.card ≤ r' := by
      refine hno_r_plus_1 {u} (by simp) ℳu hℳupw (fun Y hY => ?_)
      rcases Finset.mem_image.mp (hℳusub hY) with ⟨X, hXf, rfl⟩
      have ⟨hX3, huX⟩ := Finset.mem_filter.mp hXf
      refine ⟨Finset.disjoint_singleton_left.mpr (Finset.notMem_erase u X), ?_⟩
      have hun : {u} ∪ X.erase u = X := by rw [Finset.singleton_union, Finset.insert_erase huX]
      rw [hun]; exact (Finset.mem_filter.mp hX3).1
    refine ⟨ℳu.biUnion id, ?_, ?_, ?_⟩
    · calc (ℳu.biUnion id).card ≤ ∑ Y ∈ ℳu, Y.card := Finset.card_biUnion_le
        _ ≤ ∑ _Y ∈ ℳu, l := Finset.sum_le_sum (fun Y hY => by
            rcases Finset.mem_image.mp (hℳusub hY) with ⟨X, hXf, rfl⟩
            have hXl := h𝔽_le X (Finset.mem_filter.mp (Finset.mem_filter.mp hXf).1).1
            exact (Finset.card_erase_le).trans hXl)
        _ = ℳu.card * l := by simp
        _ ≤ r' * l := Nat.mul_le_mul_right l hℳu_card
    · intro w hw
      rcases Finset.mem_biUnion.mp hw with ⟨M, hM, hwM⟩
      rcases Finset.mem_image.mp (hℳusub hM) with ⟨X, _, rfl⟩
      exact Finset.ne_of_mem_erase hwM
    · intro X hX3 huX
      obtain ⟨M, hM, ⟨w, hw⟩⟩ := hℳuhit (X.erase u) (Finset.mem_image.mpr ⟨X, Finset.mem_filter.mpr ⟨hX3, huX⟩, rfl⟩)
      rw [Finset.mem_inter, Finset.mem_erase] at hw
      exact ⟨w, Finset.mem_biUnion.mpr ⟨M, hM, hw.2⟩, hw.1.2⟩
  choose U₂ hU₂_card hU₂_ne hU₂_hit using hU₂_ex
  set P2 : Finset (Finset (Fin q)) := U₁.biUnion (fun u => (U₂ u).image (fun w => ({u, w} : Finset (Fin q))))
  refine ⟨P2, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨u, _, hp'⟩
    rcases Finset.mem_image.mp hp' with ⟨w, hw, rfl⟩
    exact Finset.card_pair (hU₂_ne u w hw).symm
  · calc P2.card ≤ ∑ u ∈ U₁, ((U₂ u).image (fun w => ({u, w} : Finset (Fin q)))).card := Finset.card_biUnion_le
      _ ≤ ∑ u ∈ U₁, (U₂ u).card := Finset.sum_le_sum (fun u _ => Finset.card_image_le)
      _ ≤ ∑ _u ∈ U₁, (r' * l) := Finset.sum_le_sum (fun u _ => hU₂_card u)
      _ = U₁.card * (r' * l) := by simp
      _ ≤ (r' * l) * (r' * l) := Nat.mul_le_mul_right _ hU₁_card
      _ = (r' * l) ^ 2 := by ring
  · intro X hXF hX3c
    have hX3 : X ∈ 𝔽₃ := Finset.mem_filter.mpr ⟨hXF, hX3c⟩
    obtain ⟨M, hM, ⟨u, hu⟩⟩ := hℳ₁hit X hX3
    rw [Finset.mem_inter] at hu
    have huU₁ : u ∈ U₁ := Finset.mem_biUnion.mpr ⟨M, hM, hu.2⟩
    obtain ⟨w, hwU₂, hwX⟩ := hU₂_hit u X hX3 hu.1
    refine ⟨{u, w}, Finset.mem_biUnion.mpr ⟨u, huU₁, Finset.mem_image.mpr ⟨w, hwU₂, rfl⟩⟩, ?_⟩
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hu.1
    · exact hwX

-- Pure-ℕ bound on P2All.card ≤ (R + 1).choose 2
private lemma bound_P2All_nat {q c l B D R P2lim : ℕ}
    (hq_pos : 0 < q) (hc2 : 2 ≤ c)
    (hD_ineq : 2 * P2lim * q ^ B * (l.choose 2) ^ D < c ^ D)
    (hR_ineq : 2 * q ^ B < c ^ (R + 1))
    (RejF : Finset (Fin q → Fin c)) (hrej : c ^ q ≤ RejF.card * q ^ B)
    (𝔽 : Finset (Finset (Fin q))) (h𝔽_le : ∀ X ∈ 𝔽, X.card ≤ l)
    (hnot_inj_of_Rej : ∀ χ ∈ RejF, ∀ X ∈ 𝔽, ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ χ u = χ v)
    (P2 : Finset (Finset (Fin q))) (hP2_card2 : ∀ p ∈ P2, p.card = 2) (hP2_le : P2.card ≤ P2lim)
    (ℳp : Finset (Fin q) → Finset (Finset (Fin q)))
    (hℳp_prop : ∀ p Y, Y ∈ ℳp p → Disjoint p Y ∧ p ∪ Y ∈ 𝔽)
    (hℳp_pw : ∀ p, (ℳp p : Set (Finset (Fin q))).PairwiseDisjoint id) :
    ((𝔽.filter (fun X => X.card = 2)) ∪ (P2.filter (fun p => D ≤ (ℳp p).card))).card ≤
      (R + 1).choose 2 := by
  classical
  set P2Heavy := P2.filter (fun p => D ≤ (ℳp p).card)
  set P2All := (𝔽.filter (fun X => X.card = 2)) ∪ P2Heavy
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
    · exact hP2_card2 p (Finset.mem_filter.mp h2).1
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
  -- Pure-ℕ arithmetic: 2 * c^q * c^D ≤ 2 * RejF.card * q^B * c^D ≤ 2 * MonoE.card * q^B * c^D + 2 * P2Heavy * q^B * (l.choose 2)^D * c^q
  -- Since 2 * P2lim * q^B * (l.choose 2)^D < c^D, we get c^q * c^D < 2 * c^Comp * q^B * c^D, so c^(q - Comp) < 2 * q^B < c^(R + 1)!
  have hsplit_card : RejF.card ≤ c ^ Comp + ∑ p ∈ P2Heavy,
      (Finset.univ.filter (fun χ : Fin q → Fin c =>
        χ ∈ RejF ∧ ∀ u ∈ p, ∀ v ∈ p, χ u = χ v → u = v)).card := by
    rw [← hMonoE_card]
    exact (Finset.card_le_card hRej_split).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hsum_nat : (∑ p ∈ P2Heavy,
      (Finset.univ.filter (fun χ : Fin q → Fin c =>
        χ ∈ RejF ∧ ∀ u ∈ p, ∀ v ∈ p, χ u = χ v → u = v)).card) * c ^ D ≤
      P2lim * ((l.choose 2) ^ D * c ^ q) := by
    calc _ = ∑ p ∈ P2Heavy, (Finset.univ.filter (fun χ : Fin q → Fin c =>
          χ ∈ RejF ∧ ∀ u ∈ p, ∀ v ∈ p, χ u = χ v → u = v)).card * c ^ D := by rw [Finset.sum_mul]
      _ ≤ ∑ _p ∈ P2Heavy, ((l.choose 2) ^ D * c ^ q) := Finset.sum_le_sum hHeavy_bound
      _ = P2Heavy.card * ((l.choose 2) ^ D * c ^ q) := by simp
      _ ≤ P2lim * ((l.choose 2) ^ D * c ^ q) := Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hP2_le)
  have hcq_pos : 0 < c ^ q := by positivity
  have hcD_pos : 0 < c ^ D := by positivity
  have hcComp_pos : 0 < c ^ Comp := by positivity
  have hstep1 : 2 * c ^ q * c ^ D ≤ 2 * c ^ Comp * q ^ B * c ^ D + (2 * P2lim * q ^ B * (l.choose 2) ^ D) * c ^ q := by
    calc 2 * c ^ q * c ^ D
        ≤ 2 * (RejF.card * q ^ B) * c ^ D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hrej)
      _ = 2 * q ^ B * (RejF.card * c ^ D) := by ring
      _ ≤ 2 * q ^ B * ((c ^ Comp + ∑ p ∈ P2Heavy,
            (Finset.univ.filter (fun χ : Fin q → Fin c =>
              χ ∈ RejF ∧ ∀ u ∈ p, ∀ v ∈ p, χ u = χ v → u = v)).card) * c ^ D) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hsplit_card)
      _ = 2 * c ^ Comp * q ^ B * c ^ D + 2 * q ^ B * ((∑ p ∈ P2Heavy,
            (Finset.univ.filter (fun χ : Fin q → Fin c =>
              χ ∈ RejF ∧ ∀ u ∈ p, ∀ v ∈ p, χ u = χ v → u = v)).card) * c ^ D) := by ring
      _ ≤ 2 * c ^ Comp * q ^ B * c ^ D + 2 * q ^ B * (P2lim * ((l.choose 2) ^ D * c ^ q)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hsum_nat) _
      _ = 2 * c ^ Comp * q ^ B * c ^ D + (2 * P2lim * q ^ B * (l.choose 2) ^ D) * c ^ q := by ring
  have hstep2 : (2 * P2lim * q ^ B * (l.choose 2) ^ D) * c ^ q < c ^ D * c ^ q :=
    Nat.mul_lt_mul_of_pos_right hD_ineq hcq_pos
  have hstep3 : c ^ q * c ^ D < 2 * c ^ Comp * q ^ B * c ^ D := by
    have hcomm : c ^ D * c ^ q = c ^ q * c ^ D := mul_comm _ _
    have h2x : 2 * c ^ q * c ^ D = c ^ q * c ^ D + c ^ q * c ^ D := by ring
    omega
  have hstep4 : c ^ q < 2 * c ^ Comp * q ^ B := Nat.lt_of_mul_lt_mul_right hstep3
  have hsplit_q : c ^ q = c ^ (q - Comp) * c ^ Comp := by rw [← pow_add, Nat.sub_add_cancel hComp_le_q]
  have hstep5 : c ^ (q - Comp) < 2 * q ^ B := by
    have : c ^ (q - Comp) * c ^ Comp < (2 * q ^ B) * c ^ Comp := by
      calc c ^ (q - Comp) * c ^ Comp = c ^ q := hsplit_q.symm
        _ < 2 * c ^ Comp * q ^ B := hstep4
        _ = (2 * q ^ B) * c ^ Comp := by ring
    exact Nat.lt_of_mul_lt_mul_right this
  have hlt_exp : q - Comp < R + 1 :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < c)).mp (hstep5.trans hR_ineq)
  rw [hP2All_card_eq_E]
  exact hE_bound_comp.2.trans (Nat.choose_le_choose 2 (by omega))

private lemma two_mul_add_two_pow_lt (B c : ℕ) (hB : 1 ≤ B) (hc6 : 6 ≤ c) (hcB : 6 * B ≤ c) :
    2 * (c + 2) ^ (3 * B) < c ^ (3 * B + 1) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have h1 : ((c : ℝ) + 2) / (c : ℝ) ≤ Real.exp (2 / (c : ℝ)) := by
    have hdiv : ((c : ℝ) + 2) / (c : ℝ) = 1 + 2 / (c : ℝ) := by field_simp
    rw [hdiv]
    linarith [Real.add_one_le_exp (2 / (c : ℝ))]
  have hpow : (((c : ℝ) + 2) / (c : ℝ)) ^ (3 * B) ≤ Real.exp (1 : ℝ) := by
    calc (((c : ℝ) + 2) / (c : ℝ)) ^ (3 * B)
        ≤ Real.exp (2 / (c : ℝ)) ^ (3 * B) := pow_le_pow_left₀ (by positivity) h1 (3 * B)
      _ = Real.exp ((3 * B : ℕ) * (2 / (c : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (1 : ℝ) := by
          apply Real.exp_le_exp.mpr
          have hle : (6 * (B : ℝ)) ≤ (c : ℝ) := by exact_mod_cast hcB
          have hrew : ((3 * B : ℕ) : ℝ) * (2 / (c : ℝ)) = (6 * (B : ℝ)) / (c : ℝ) := by push_cast; ring
          rw [hrew, div_le_one hc_pos]
          exact hle
  have hexp3 : Real.exp (1 : ℝ) < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hltR : 2 * ((c : ℝ) + 2) ^ (3 * B) < (c : ℝ) ^ (3 * B + 1) := by
    have hmul : ((c : ℝ) + 2) ^ (3 * B) < 3 * (c : ℝ) ^ (3 * B) := by
      have h3 : (((c : ℝ) + 2) / (c : ℝ)) ^ (3 * B) < 3 := lt_of_le_of_lt hpow hexp3
      rw [div_pow, div_lt_iff₀ (by positivity : (0 : ℝ) < (c : ℝ) ^ (3 * B))] at h3
      linarith
    have hc6R : (6 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc6
    rw [pow_succ]
    have hpos : (0 : ℝ) < (c : ℝ) ^ (3 * B) := by positivity
    nlinarith
  have hcast : ((2 * (c + 2) ^ (3 * B) : ℕ) : ℝ) < ((c ^ (3 * B + 1) : ℕ) : ℝ) := by
    push_cast; exact hltR
  exact_mod_cast hcast

end PEqualNP.Outside.L_clb_566_aux

theorem PEqualNP.Outside.L_clb_566 :
  ∀ B N : ℕ, 1 ≤ B → 3 ≤ N → ∃ q0 : ℕ,
    ∀ (q k c l : ℕ) (g : (Fin q → Fin q → Bool) → Bool),
    q0 ≤ q → k ^ 3 ≤ q → q < (k + 1) ^ 3 → c = k - 1 → 2 ≤ l → l ^ (2 * N) ≤ c ^ (N - 2) →
    (∀ G H : Fin q → Fin q → Bool, (∀ i j : Fin q, G i j ≤ H i j) → g G ≤ g H) →
    c ^ q ≤ {χ : Fin q → Fin c | g (fun i j => decide (χ i ≠ χ j)) = false}.ncard * q ^ B →
    {K : Finset (Fin q) | K.card = k ∧ ∃ X : Finset (Fin q), X ⊆ K ∧ 2 ≤ X.card ∧ X.card ≤ l ∧
        g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true}.ncard * (q * (q - 1)) ≤
      2 * (3 * B + 1).choose 2 * (k * (k - 1)) * q.choose k := by
  classical
  intro B N hB hN
  set r' : ℕ := 2 * B * N
  set D : ℕ := (2 * B + 1) * N
  set R : ℕ := 3 * B
  set c0 : ℕ := max 10 (max (6 * B) (max (2 * r' ^ 2 + 1) ((r' ^ 2 * D) ^ 2)))
  refine ⟨(c0 + 2) ^ 3, ?_⟩
  intro q k c l g hq0 hkq_lo hkq_hi hc hl hlN hmono hrej
  -- Deduce c0 < c, k ≥ 11, q ≥ k, q ≥ 3
  have hk_gt : c0 + 1 < k := by
    by_contra hle
    have h1 : k + 1 ≤ c0 + 2 := by omega
    have h2 : (k + 1) ^ 3 ≤ (c0 + 2) ^ 3 := Nat.pow_le_pow_left h1 3
    omega
  have hc_ge : c0 ≤ c := by omega
  have hc10 : 10 ≤ c := le_trans (le_max_left _ _) hc_ge
  have hc6B : 6 * B ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc_ge
  have hc_r2 : 2 * r' ^ 2 + 1 ≤ c :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hc_ge
  have hc_D2 : (r' ^ 2 * D) ^ 2 ≤ c :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hc_ge
  have hk3 : 3 ≤ k := by omega
  have hkq : k ≤ q := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ q := hkq_lo
  have hq_lt_c4 : q < c ^ 4 := by
    have h1 : k + 1 = c + 2 := by omega
    have h2 : (c + 2) ^ 3 < c ^ 4 := by
      have hc2' : 10 ≤ c := hc10
      have hexp : (c + 2) ^ 3 = c ^ 3 + 6 * c ^ 2 + 12 * c + 8 := by ring
      have hc4 : c ^ 4 = c * c ^ 3 := by ring
      have h10c : 10 * c ^ 3 ≤ c * c ^ 3 := Nat.mul_le_mul_right _ hc2'
      have hmid : c ^ 3 + 6 * c ^ 2 + 12 * c + 8 < 10 * c ^ 3 := by
        have h12c : 12 * c ≤ 2 * c ^ 2 := by
          have : 12 * c ≤ 20 * c := by omega
          have h2 : 20 * c ≤ 2 * c ^ 2 := by
            calc 20 * c = 2 * 10 * c := by ring
              _ ≤ 2 * c * c := Nat.mul_le_mul_right c (Nat.mul_le_mul_left 2 hc2')
              _ = 2 * c ^ 2 := by ring
          omega
        have h8 : 8 < c ^ 2 := by
          calc 8 < 10 ^ 2 := by norm_num
            _ ≤ c ^ 2 := Nat.pow_le_pow_left hc2' 2
        have hsq : 9 * c ^ 2 ≤ 9 * c ^ 3 := by
          apply Nat.mul_le_mul_left 9
          calc c ^ 2 = c ^ 2 * 1 := by ring
            _ ≤ c ^ 2 * c := Nat.mul_le_mul_left _ (by omega)
            _ = c ^ 3 := by ring
        omega
      omega
    rw [h1] at hkq_hi; omega
  -- Key pure-ℕ inequalities from l^(2*N) ≤ c^(N-2)
  have hl2_le_c : l ^ 2 ≤ c := by
    have hpow : (l ^ 2) ^ N ≤ c ^ N := by
      rw [← pow_mul]
      exact hlN.trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact (Nat.pow_le_pow_iff_left (by omega : N ≠ 0)).mp hpow
  have hch_le_l2 : l.choose 2 ≤ l ^ 2 := by
    rw [Nat.choose_two_right]
    calc l * (l - 1) / 2 ≤ l * (l - 1) := Nat.div_le_self _ 2
      _ ≤ l * l := Nat.mul_le_mul_left l (Nat.sub_le l 1)
      _ = l ^ 2 := by ring
  have hchN : c ^ 2 * (l.choose 2) ^ N ≤ c ^ N := by
    have h1 : (l.choose 2) ^ N ≤ c ^ (N - 2) :=
      (Nat.pow_le_pow_left hch_le_l2 N).trans (by rw [← pow_mul]; exact hlN)
    calc c ^ 2 * (l.choose 2) ^ N ≤ c ^ 2 * c ^ (N - 2) := Nat.mul_le_mul_left _ h1
      _ = c ^ (2 + (N - 2)) := (pow_add c 2 (N - 2)).symm
      _ = c ^ N := by congr 1; omega
  have hr'_ineq : q ^ B * (l.choose 2) ^ (r' + 1) < c ^ (r' + 1) := by
    have hpow : c ^ (4 * B) * (l.choose 2) ^ (2 * B * N) ≤ c ^ (2 * B * N) := by
      have h := Nat.pow_le_pow_left hchN (2 * B)
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h
      have e1 : 2 * (2 * B) = 4 * B := by ring
      have e2 : N * (2 * B) = 2 * B * N := by ring
      rwa [e1, e2] at h
    have hqB : q ^ B < c ^ (4 * B) := by
      have h := Nat.pow_lt_pow_left hq_lt_c4 (by omega : B ≠ 0)
      rwa [← pow_mul] at h
    have hch_pos : 0 < (l.choose 2) ^ (r' + 1) := by
      have h1 : 1 ≤ l.choose 2 := by
        rw [Nat.choose_two_right]
        have hlm : 1 ≤ l - 1 := by omega
        have h2l : 2 ≤ l * (l - 1) := by
          calc 2 = 2 * 1 := by ring
            _ ≤ l * (l - 1) := Nat.mul_le_mul hl hlm
        omega
      positivity
    have hch_le_c : l.choose 2 ≤ c := hch_le_l2.trans hl2_le_c
    calc q ^ B * (l.choose 2) ^ (r' + 1)
        < c ^ (4 * B) * (l.choose 2) ^ (r' + 1) := Nat.mul_lt_mul_of_pos_right hqB hch_pos
      _ = (c ^ (4 * B) * (l.choose 2) ^ (2 * B * N)) * l.choose 2 := by
          simp only [r', pow_succ]; ring
      _ ≤ c ^ (2 * B * N) * c := Nat.mul_le_mul hpow hch_le_c
      _ = c ^ (r' + 1) := by simp only [r', pow_succ]
  have hD_ineq : 2 * (r' * l) ^ 2 * q ^ B * (l.choose 2) ^ D < c ^ D := by
    have hpow : c ^ (4 * B + 2) * (l.choose 2) ^ D ≤ c ^ D := by
      have h := Nat.pow_le_pow_left hchN (2 * B + 1)
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at h
      have e1 : 2 * (2 * B + 1) = 4 * B + 2 := by ring
      have e2 : N * (2 * B + 1) = D := by simp only [D]; ring
      rwa [e1, e2] at h
    have hqB : q ^ B < c ^ (4 * B) := by
      have h := Nat.pow_lt_pow_left hq_lt_c4 (by omega : B ≠ 0)
      rwa [← pow_mul] at h
    have hpre : 2 * (r' * l) ^ 2 * q ^ B < c ^ (4 * B + 2) := by
      have h1 : 2 * (r' * l) ^ 2 ≤ c * c := by
        calc 2 * (r' * l) ^ 2 = (2 * r' ^ 2) * l ^ 2 := by ring
          _ ≤ c * c := Nat.mul_le_mul (by omega) hl2_le_c
      have hpos : 0 < 2 * (r' * l) ^ 2 := by positivity
      calc 2 * (r' * l) ^ 2 * q ^ B < 2 * (r' * l) ^ 2 * c ^ (4 * B) := Nat.mul_lt_mul_of_pos_left hqB hpos
        _ ≤ (c * c) * c ^ (4 * B) := Nat.mul_le_mul_right _ h1
        _ = c ^ (4 * B + 2) := by ring
    have hch_pos : 0 < (l.choose 2) ^ D := by
      have h1 : 1 ≤ l.choose 2 := by
        rw [Nat.choose_two_right]
        have hlm : 1 ≤ l - 1 := by omega
        have h2l : 2 ≤ l * (l - 1) := by
          calc 2 = 2 * 1 := by ring
            _ ≤ l * (l - 1) := Nat.mul_le_mul hl hlm
        omega
      positivity
    calc 2 * (r' * l) ^ 2 * q ^ B * (l.choose 2) ^ D
        < c ^ (4 * B + 2) * (l.choose 2) ^ D := Nat.mul_lt_mul_of_pos_right hpre hch_pos
      _ ≤ c ^ D := hpow
  have hR_ineq : 2 * q ^ B < c ^ (R + 1) := by
    have h1 : k + 1 = c + 2 := by omega
    have hqlt : q < (c + 2) ^ 3 := by rwa [h1] at hkq_hi
    have hqB : q ^ B < (c + 2) ^ (3 * B) := by
      have h := Nat.pow_lt_pow_left hqlt (by omega : B ≠ 0)
      rwa [← pow_mul] at h
    have h2 := PEqualNP.Outside.L_clb_566_aux.two_mul_add_two_pow_lt B c hB (by omega) hc6B
    have h3 : 2 * q ^ B < 2 * (c + 2) ^ (3 * B) := Nat.mul_lt_mul_of_pos_left hqB (by norm_num)
    exact h3.trans h2
  -- Setup RejF and 𝔽
  set RejF : Finset (Fin q → Fin c) :=
    Finset.univ.filter (fun χ : Fin q → Fin c => g (fun i j => decide (χ i ≠ χ j)) = false)
  have hRej_nc : {χ : Fin q → Fin c | g (fun i j => decide (χ i ≠ χ j)) = false}.ncard = RejF.card := by
    rw [← Set.ncard_coe_finset RejF]; congr 1; ext χ; simp [RejF]
  rw [hRej_nc] at hrej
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
  -- No C (|C| ≤ 1) has r'+1 disjoint petals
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
    have hbound := PEqualNP.Outside.L_clb_566_aux.card_all_noninjective_le (c := c) C Ys hYs_pw
      (fun Y hY => (hℳ Y (hℳ'sub (Finset.mem_toList.mp hY))).1)
      (fun Y hY => h𝔽_le _ (hℳ Y (hℳ'sub (Finset.mem_toList.mp hY))).2)
    have hRej_sub : RejF ⊆ Finset.univ.filter (fun χ : Fin q → Fin c =>
        (∀ u ∈ C, ∀ v ∈ C, χ u = χ v → u = v) ∧
        ∀ Y ∈ Ys, ∃ u ∈ C ∪ Y, ∃ v ∈ C ∪ Y, u ≠ v ∧ χ u = χ v) := by
      intro χ hχ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun u hu v hv _ => Finset.card_le_one.mp hC1 u hu v hv,
             fun Y hY => hnot_inj_of_Rej χ hχ (C ∪ Y) (hℳ Y (hℳ'sub (Finset.mem_toList.mp hY))).2⟩
    have hnat : RejF.card * c ^ (r' + 1) ≤ (l.choose 2) ^ (r' + 1) * c ^ q := by
      rw [← hYs_len]; exact (Nat.mul_le_mul_right _ (Finset.card_le_card hRej_sub)).trans hbound
    have hcomb : c ^ (r' + 1) * c ^ q ≤ (q ^ B * (l.choose 2) ^ (r' + 1)) * c ^ q := by
      calc c ^ (r' + 1) * c ^ q = c ^ q * c ^ (r' + 1) := by ring
        _ ≤ (RejF.card * q ^ B) * c ^ (r' + 1) := Nat.mul_le_mul_right _ hrej
        _ = (RejF.card * c ^ (r' + 1)) * q ^ B := by ring
        _ ≤ ((l.choose 2) ^ (r' + 1) * c ^ q) * q ^ B := Nat.mul_le_mul_right _ hnat
        _ = (q ^ B * (l.choose 2) ^ (r' + 1)) * c ^ q := by ring
    have hcq_pos : 0 < c ^ q := by positivity
    have hle := Nat.le_of_mul_le_mul_right hcomb hcq_pos
    omega
  -- Build compact pair cover P2 of size ≤ (r' * l)^2
  obtain ⟨P2, hP2_card2, hP2_le, hP2_hit⟩ :=
    PEqualNP.Outside.L_clb_566_aux.build_small_pair_cover 𝔽 h𝔽_le hno_r_plus_1
  -- For each p, maximal disjoint petal family ℳp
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
      have := Finset.card_sdiff_of_subset hpX
      exact Finset.card_pos.mp (by omega)
    obtain ⟨ℳp, hℳpsub, hℳppw, hℳphit⟩ := PEqualNP.Outside.L_clb_566_aux.exists_max_disjoint_ne ℱp hℱp_ne
    refine ⟨ℳp, ?_, hℳppw, ?_⟩
    · intro Y hY
      rcases Finset.mem_image.mp (hℳpsub hY) with ⟨X, hXf, rfl⟩
      have ⟨hXF, _, hpX, _⟩ := Finset.mem_filter.mp hXf
      exact ⟨Finset.disjoint_sdiff, by rw [Finset.union_sdiff_of_subset hpX]; exact hXF⟩
    · intro X hXF h3 hpX hp2
      exact hℳphit (X \ p) (Finset.mem_image.mpr ⟨X, Finset.mem_filter.mpr ⟨hXF, h3, hpX, hp2⟩, rfl⟩)
  choose ℳp hℳp_prop hℳp_pw hℳp_hit using hPet_ex
  set P2Heavy := P2.filter (fun p => D ≤ (ℳp p).card)
  set P2Light := P2.filter (fun p => (ℳp p).card < D)
  set P2All := (𝔽.filter (fun X => X.card = 2)) ∪ P2Heavy
  set 𝒯 := P2Light.biUnion (fun p => ((ℳp p).biUnion id).image (fun w => insert w p))
  have hP2All_card2 : ∀ p ∈ P2All, p.card = 2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact (Finset.mem_filter.mp h1).2
    · exact hP2_card2 p (Finset.mem_filter.mp h2).1
  have hP2All_bound : P2All.card ≤ (3 * B + 1).choose 2 :=
    PEqualNP.Outside.L_clb_566_aux.bound_P2All_nat (by omega) (by omega) hD_ineq hR_ineq
      RejF hrej 𝔽 h𝔽_le hnot_inj_of_Rej P2 hP2_card2 hP2_le ℳp hℳp_prop hℳp_pw
  have h𝒯_card3 : ∀ S ∈ 𝒯, S.card = 3 := by
    intro S hS
    rcases Finset.mem_biUnion.mp hS with ⟨p, hpL, hS'⟩
    rcases Finset.mem_image.mp hS' with ⟨w, hw, rfl⟩
    have hp2 : p.card = 2 := hP2_card2 p (Finset.mem_filter.mp hpL).1
    rcases Finset.mem_biUnion.mp hw with ⟨M, hM, hwM⟩
    have hwNot : w ∉ p := Finset.disjoint_right.mp (hℳp_prop p M hM).1 hwM
    rw [Finset.card_insert_of_notMem hwNot, hp2]
  have h𝒯_card : 𝒯.card ≤ (r' ^ 2 * D) * l ^ 3 := by
    have hper : ∀ p ∈ P2Light, (((ℳp p).biUnion id).image (fun w => insert w p)).card ≤ D * l := by
      intro p hpL
      have hltD : (ℳp p).card < D := (Finset.mem_filter.mp hpL).2
      calc (((ℳp p).biUnion id).image (fun w => insert w p)).card
          ≤ ((ℳp p).biUnion id).card := Finset.card_image_le
        _ ≤ ∑ M ∈ ℳp p, M.card := Finset.card_biUnion_le
        _ ≤ ∑ _M ∈ ℳp p, l := Finset.sum_le_sum (fun M hM => by
            have ⟨hdisj, hF⟩ := hℳp_prop p M hM
            have hle := h𝔽_le _ hF
            have := Finset.card_union_of_disjoint hdisj; omega)
        _ = (ℳp p).card * l := by simp
        _ ≤ D * l := Nat.mul_le_mul_right l (by omega)
    calc 𝒯.card ≤ ∑ p ∈ P2Light, (((ℳp p).biUnion id).image (fun w => insert w p)).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P2Light, (D * l) := Finset.sum_le_sum hper
      _ = P2Light.card * (D * l) := by simp
      _ ≤ (r' * l) ^ 2 * (D * l) := Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans hP2_le)
      _ = (r' ^ 2 * D) * l ^ 3 := by ring
  -- Cover every accepted k-set K by P2All (size 2) or 𝒯 (size 3)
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
      obtain ⟨p, hpP2, hpX⟩ := hP2_hit X hXF hX3c
      by_cases hpH : D ≤ (ℳp p).card
      · left
        rw [Set.mem_iUnion₂]
        exact ⟨p, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpP2, hpH⟩), hKc, hpX.trans hXK⟩
      · right
        have hpL : p ∈ P2Light := Finset.mem_filter.mpr ⟨hpP2, by omega⟩
        obtain ⟨M, hM, ⟨w, hw⟩⟩ := hℳp_hit p X hXF hX3c hpX (hP2_card2 p hpP2)
        rw [Finset.mem_inter, Finset.mem_sdiff] at hw
        rw [Set.mem_iUnion₂]
        refine ⟨insert w p, ?_, hKc, Finset.insert_subset (hXK hw.1.1) (hpX.trans hXK)⟩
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
            PEqualNP.Outside.L_clb_566_aux.ncard_biUnion_le_sum P2All _
        _ = ∑ _p ∈ P2All, (q - 2).choose (k - 2) := Finset.sum_congr rfl (fun p hp =>
            PEqualNP.Outside.L_clb_566_aux.card_ksets_superset p (hP2All_card2 p hp) (by omega))
        _ = P2All.card * (q - 2).choose (k - 2) := by simp
    have h4 : (⋃ S ∈ 𝒯, {K : Finset (Fin q) | K.card = k ∧ S ⊆ K}).ncard ≤ 𝒯.card * (q - 3).choose (k - 3) := by
      calc _ ≤ ∑ S ∈ 𝒯, {K : Finset (Fin q) | K.card = k ∧ S ⊆ K}.ncard :=
            PEqualNP.Outside.L_clb_566_aux.ncard_biUnion_le_sum 𝒯 _
        _ = ∑ _S ∈ 𝒯, (q - 3).choose (k - 3) := Finset.sum_congr rfl (fun S hS =>
            PEqualNP.Outside.L_clb_566_aux.card_ksets_superset S (h𝒯_card3 S hS) hk3)
        _ = 𝒯.card * (q - 3).choose (k - 3) := by simp
    exact h1.trans (h2.trans (Nat.add_le_add h3 h4))
  -- Show 𝒯.card * (k - 2) ≤ q - 2 by squaring
  have h𝒯_small : 𝒯.card * (k - 2) ≤ q - 2 := by
    have hsq : (𝒯.card * (k - 2)) ^ 2 ≤ (q - 2) ^ 2 := by
      have hl6 : (l ^ 3) ^ 2 ≤ c ^ 3 := by
        calc (l ^ 3) ^ 2 = (l ^ 2) ^ 3 := by ring
          _ ≤ c ^ 3 := Nat.pow_le_pow_left hl2_le_c 3
      have hkc : (k - 2) ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hcq2 : c ^ 3 ≤ q - 2 := by
        have hk_eq : k = c + 1 := by omega
        have h1 : (c + 1) ^ 3 ≤ q := by rwa [← hk_eq]
        have h2 : (c + 1) ^ 3 = c ^ 3 + 3 * c ^ 2 + 3 * c + 1 := by ring
        omega
      calc (𝒯.card * (k - 2)) ^ 2
          ≤ ((r' ^ 2 * D) * l ^ 3 * (k - 2)) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h𝒯_card) 2
        _ = (r' ^ 2 * D) ^ 2 * (l ^ 3) ^ 2 * (k - 2) ^ 2 := by ring
        _ ≤ c * c ^ 3 * c ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul hc_D2 hl6) hkc
        _ = (c ^ 3) ^ 2 := by ring
        _ ≤ (q - 2) ^ 2 := Nat.pow_le_pow_left hcq2 2
    exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq
  have hR_pos : 1 ≤ (3 * B + 1).choose 2 := by
    rw [Nat.choose_two_right]
    have h1 : 4 * 3 ≤ (3 * B + 1) * (3 * B) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : (3 * B + 1) - 1 = 3 * B := by omega
    rw [h2]; omega
  -- Multiply by (q - 2) > 0, combine, then cancel (q - 2)
  have hq2_pos : 0 < q - 2 := by omega
  have hid2 : (q - 2).choose (k - 2) * (q * (q - 1) * (q - 2)) = k * (k - 1) * (q - 2) * q.choose k := by
    calc (q - 2).choose (k - 2) * (q * (q - 1) * (q - 2))
        = ((q - 2).choose (k - 2) * (q * (q - 1))) * (q - 2) := by ring
      _ = (k * (k - 1) * q.choose k) * (q - 2) := by rw [PEqualNP.Outside.L_clb_566_aux.choose_sub_two_mul q k (by omega) hkq]
      _ = k * (k - 1) * (q - 2) * q.choose k := by ring
  have hid3 := PEqualNP.Outside.L_clb_566_aux.choose_sub_three_mul q k hk3 hkq
  have hmul : {K : Finset (Fin q) | K.card = k ∧ ∃ X : Finset (Fin q), X ⊆ K ∧ 2 ≤ X.card ∧ X.card ≤ l ∧
        g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true}.ncard * (q * (q - 1)) * (q - 2) ≤
      (2 * (3 * B + 1).choose 2 * (k * (k - 1)) * q.choose k) * (q - 2) := by
    calc {K : Finset (Fin q) | K.card = k ∧ ∃ X : Finset (Fin q), X ⊆ K ∧ 2 ≤ X.card ∧ X.card ≤ l ∧
          g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true}.ncard * (q * (q - 1)) * (q - 2)
        = {K : Finset (Fin q) | K.card = k ∧ ∃ X : Finset (Fin q), X ⊆ K ∧ 2 ≤ X.card ∧ X.card ≤ l ∧
          g (fun i j => decide (i ∈ X ∧ j ∈ X ∧ i ≠ j)) = true}.ncard * (q * (q - 1) * (q - 2)) := by ring
      _ ≤ (P2All.card * (q - 2).choose (k - 2) + 𝒯.card * (q - 3).choose (k - 3)) * (q * (q - 1) * (q - 2)) :=
          Nat.mul_le_mul_right _ hnc_le
      _ = P2All.card * ((q - 2).choose (k - 2) * (q * (q - 1) * (q - 2))) +
          𝒯.card * ((q - 3).choose (k - 3) * (q * (q - 1) * (q - 2))) := by ring
      _ = P2All.card * (k * (k - 1) * (q - 2) * q.choose k) +
          𝒯.card * (k * (k - 1) * (k - 2) * q.choose k) := by rw [hid2, hid3]
      _ = (P2All.card * (q - 2) + 𝒯.card * (k - 2)) * (k * (k - 1) * q.choose k) := by ring
      _ ≤ ((3 * B + 1).choose 2 * (q - 2) + (3 * B + 1).choose 2 * (q - 2)) * (k * (k - 1) * q.choose k) := by
          refine Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ hP2All_bound) ?_)
          calc 𝒯.card * (k - 2) ≤ 1 * (q - 2) := by simpa using h𝒯_small
            _ ≤ (3 * B + 1).choose 2 * (q - 2) := Nat.mul_le_mul_right _ hR_pos
      _ = (2 * (3 * B + 1).choose 2 * (k * (k - 1)) * q.choose k) * (q - 2) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hq2_pos
