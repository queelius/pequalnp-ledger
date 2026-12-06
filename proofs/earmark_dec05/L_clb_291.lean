import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_291

lemma two_mul_tri (m : ℕ) : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
  rcases Nat.even_mul_pred_self m with ⟨t, ht⟩; omega

lemma edge_lt_choose2 {i j v : ℕ} (hij : i < j) (hjv : j < v) :
    j * (j - 1) / 2 + i < v * (v - 1) / 2 := by
  have h1 := two_mul_tri j
  have h2 := two_mul_tri v
  have hprod : (j + 1) * j ≤ v * (v - 1) := Nat.mul_le_mul hjv (by omega)
  have hstep : j * (j - 1) + 2 * j = (j + 1) * j := by
    cases j with
    | zero => omega
    | succ n => simp only [Nat.add_sub_cancel]; ring
  omega

lemma pair_edge_inj {i1 j1 i2 j2 : ℕ} (h1 : i1 < j1) (h2 : i2 < j2)
    (heq : j1 * (j1 - 1) / 2 + i1 = j2 * (j2 - 1) / 2 + i2) : i1 = i2 ∧ j1 = j2 := by
  have ht1 := two_mul_tri j1
  have ht2 := two_mul_tri j2
  have hstep : ∀ m : ℕ, 1 ≤ m → m * (m - 1) + 2 * m = (m + 1) * m := by
    intro m hm; cases m with | zero => omega | succ n => simp only [Nat.add_sub_cancel]; ring
  have hj : j1 = j2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hprod : (j1 + 1) * j1 ≤ j2 * (j2 - 1) := Nat.mul_le_mul hlt (by omega)
      have hs := hstep j1 (by omega)
      omega
    · have hprod : (j2 + 1) * j2 ≤ j1 * (j1 - 1) := Nat.mul_le_mul hgt (by omega)
      have hs := hstep j2 (by omega)
      omega
  subst hj; exact ⟨by omega, rfl⟩

lemma m_eq_4r (r : ℕ) : (4 * r) * (4 * r - 1) / 2 = 2 * r * (4 * r - 1) := by
  have h : (4 * r) * (4 * r - 1) = 2 * (2 * r * (4 * r - 1)) := by ring
  rw [h, Nat.mul_div_right _ (by norm_num)]

lemma half_m_eq_4r (r : ℕ) : ((4 * r) * (4 * r - 1) / 2) / 2 = r * (4 * r - 1) := by
  rw [m_eq_4r]
  have h : 2 * r * (4 * r - 1) = 2 * (r * (4 * r - 1)) := by ring
  rw [h, Nat.mul_div_right _ (by norm_num)]

lemma pairs_lt_card {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (hf : Function.Injective f) :
    ((S ×ˢ S).filter (fun p => f p.1 < f p.2)).card = S.card.choose 2 := by
  rw [Nat.choose_two_right]
  have h2 : 2 * ((S ×ˢ S).filter (fun p => f p.1 < f p.2)).card = S.card * (S.card - 1) := by
    let A := (S ×ˢ S).filter (fun p => f p.1 < f p.2)
    let B := (S ×ˢ S).filter (fun p => f p.2 < f p.1)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [A, B, Finset.mem_filter] at h1 h2; omega
    have hAB : A.card = B.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
      · intro p hp; simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
    have hunion : A ∪ B = (S ×ˢ S).filter (fun p => p.1 ≠ p.2) := by
      ext ⟨i, j⟩
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨h, hlt⟩ | ⟨h, hgt⟩)
        · exact ⟨h, fun heq => by rw [heq] at hlt; omega⟩
        · exact ⟨h, fun heq => by rw [heq] at hgt; omega⟩
      · rintro ⟨h, hne⟩
        rcases lt_or_gt_of_ne (fun hval => hne (hf hval)) with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hgt⟩
    have hdiag : ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card + S.card = (S ×ˢ S).card := by
      have hd : Disjoint ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)) (S.image (fun u => (u, u))) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter, Finset.mem_image] at h1 h2
        rcases h2 with ⟨u, _, rfl⟩; exact h1.2 rfl
      have hu : (S ×ˢ S).filter (fun p => p.1 ≠ p.2) ∪ S.image (fun u => (u, u)) = S ×ˢ S := by
        ext ⟨i, j⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      have himg : (S.image (fun u => (u, u))).card = S.card :=
        Finset.card_image_of_injective S (fun u1 u2 heq => (Prod.mk.inj heq).1)
      rw [← himg, ← Finset.card_union_of_disjoint hd, hu]
    have hprod : (S ×ˢ S).card = S.card * S.card := Finset.card_product S S
    have hunion_card : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hunion_card
    have hkk : S.card * S.card = S.card * (S.card - 1) + S.card := by
      cases hS : S.card with | zero => simp | succ n => simp only [Nat.add_sub_cancel]; ring
    dsimp only [A] at hunion_card hAB
    omega
  omega

end PEqualNP.Outside.L_clb_291

theorem PEqualNP.Outside.L_clb_291 :
  (∀ (m q : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin q → Nat)
      (V : Fin q → Finset (Fin m)),
    let F := fun (j : Fin q) (x : Fin m → Bool) =>
      (C.wires (List.ofFn x)).getD (o j) false
    let same := fun (j : Fin q) (i : Fin m) (x y : Fin m → Bool) =>
      ∀ t ∈ V j, t ≠ i → y t = x t
    PEqualNP.MetaComplexity.FanInTwo C →
    (∀ j k, j ≠ k → Disjoint (V j) (V k)) →
    (∀ j, ∀ i ∈ V j, ∀ (x : Fin m → Bool), ∃ y, same j i x y ∧
      F j (Function.update y i true) ≠ F j (Function.update y i false)) →
    (∀ j, ∀ i ∈ V j, ∀ (x : Fin m → Bool) (s : Bool), ∃ y,
      same j i x y ∧ F j y ≠ (s ^^ y i)) →
    (∀ j, ∀ i ∈ V j, ∀ k, k ≠ j → ∀ x : Fin m → Bool,
      F k (Function.update x i true) = F k (Function.update x i false)) →
    (Finset.univ.sum (fun j => 2*(V j).card-1)) + PEqualNP.NotBracket.notCount C ≤ C.size) →
  let accepts := fun (v k l m : ℕ) (x : Fin m → Bool) =>
    let w := (Finset.univ.filter (fun t : Fin m => x t = true)).card
    if w<l then False else if l<w then True else
      ∃ S : Finset (Fin v), S.card=k ∧ ∀ i∈S, ∀ j∈S, (i : ℕ)<(j : ℕ) →
        (List.ofFn x).getD ((j : ℕ)*((j : ℕ)-1)/2+(i : ℕ)) false=true
  (∀ r k : ℕ, 3≤k → k≤2*r → k.choose 2+1≤r →
    let v := 4*r
    let m := v*(v-1)/2
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : Fin m → Bool, C.eval (List.ofFn x)=true ↔ accepts v k (m/2) m x) →
      m+1+PEqualNP.NotBracket.notCount C≤C.size) ∧
  (∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
    (∀ x : Fin 120 → Bool, C.eval (List.ofFn x)=true ↔ accepts 16 3 60 120 x) →
    121+PEqualNP.NotBracket.notCount C≤C.size) := by
  intro hpriv accepts
  have hmain : ∀ r k : ℕ, 3 ≤ k → k ≤ 2 * r → k.choose 2 + 1 ≤ r →
      let v := 4 * r
      let m := v * (v - 1) / 2
      ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
        (∀ x : Fin m → Bool, C.eval (List.ofFn x) = true ↔ accepts v k (m / 2) m x) →
        m + 1 + PEqualNP.NotBracket.notCount C ≤ C.size := by
    intro r k hk3 hk2r hkr v m C hfan hC
    have hch3 : 3 ≤ k.choose 2 := by
      rw [Nat.choose_two_right]
      have h1 : 3 * 2 ≤ k * (k - 1) := Nat.mul_le_mul hk3 (by omega)
      omega
    have hr4 : 4 ≤ r := by omega
    have hm_eq : m = 2 * r * (4 * r - 1) := PEqualNP.Outside.L_clb_291.m_eq_4r r
    have hhalf_eq : m / 2 = r * (4 * r - 1) := PEqualNP.Outside.L_clb_291.half_m_eq_4r r
    have h2half : 2 * (m / 2) = m := by rw [hhalf_eq, hm_eq]; ring
    have h4r2 : 4 * r * r = m / 2 + r := by
      rw [hhalf_eq]
      have : r * (4 * r - 1) + r = r * (4 * r - 1 + 1) := by ring
      rw [this, show 4 * r - 1 + 1 = 4 * r by omega]; ring
    have hm_ge : 120 ≤ m := by
      rw [hm_eq]
      have h1 : 8 ≤ 2 * r := by omega
      have h2 : 15 ≤ 4 * r - 1 := by omega
      exact Nat.mul_le_mul h1 h2
    -- Construct the complete bipartite edge set Bip = E([0, 2r), [2r, 4r)) ⊆ Fin m
    let BipPairs : Finset (ℕ × ℕ) := Finset.Ico 0 (2 * r) ×ˢ Finset.Ico (2 * r) (4 * r)
    let Bip : Finset (Fin m) := BipPairs.attach.image (fun p =>
      ⟨p.1.2 * (p.1.2 - 1) / 2 + p.1.1, by
        have hp := p.2
        simp only [BipPairs, Finset.mem_product, Finset.mem_Ico] at hp
        exact PEqualNP.Outside.L_clb_291.edge_lt_choose2 (by omega) (by omega)⟩)
    have hBip_card : Bip.card = 4 * r * r := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_product, Nat.card_Ico, Nat.card_Ico]
        have : 4 * r - 2 * r = 2 * r := by omega
        rw [this, Nat.sub_zero]; ring
      · intro p1 p2 heq
        have hp1 := p1.2; have hp2 := p2.2
        simp only [BipPairs, Finset.mem_product, Finset.mem_Ico] at hp1 hp2
        have hval : p1.1.2 * (p1.1.2 - 1) / 2 + p1.1.1 = p2.1.2 * (p2.1.2 - 1) / 2 + p2.1.1 :=
          congrArg Fin.val heq
        have ⟨hi, hj⟩ := PEqualNP.Outside.L_clb_291.pair_edge_inj (by omega) (by omega) hval
        exact Subtype.ext (Prod.ext hi hj)
    -- Pick V0 ⊆ Bip of size m/2 + 1!
    have hV0_le : m / 2 + 1 ≤ Bip.card := by rw [hBip_card, h4r2]; omega
    rcases Finset.exists_subset_card_eq hV0_le with ⟨V0, hV0_sub, hV0_card⟩
    let U : Finset (Fin m) := Finset.univ \ V0
    have hU_card : U.card = m / 2 - 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hV0_card]; omega
    let BipRem : Finset (Fin m) := Bip \ V0
    have hBipRem_sub_U : BipRem ⊆ U := by
      intro e he; simp only [BipRem, U, Finset.mem_sdiff, Finset.mem_univ, true_and] at he ⊢; exact he.2
    have hBipRem_card : BipRem.card = r - 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hV0_sub, hBip_card, hV0_card, h4r2]; omega
    -- Construct the k-clique edge set Kedges on {0, ..., k-1} ⊆ [0, 2r)
    let KPairs : Finset (ℕ × ℕ) := (Finset.range k ×ˢ Finset.range k).filter (fun p => p.1 < p.2)
    let Kedges : Finset (Fin m) := KPairs.attach.image (fun p =>
      ⟨p.1.2 * (p.1.2 - 1) / 2 + p.1.1, by
        have hp := p.2
        simp only [KPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        exact PEqualNP.Outside.L_clb_291.edge_lt_choose2 hp.2 (by omega)⟩)
    have hKedges_card : Kedges.card = k.choose 2 := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_attach]
        have := PEqualNP.Outside.L_clb_291.pairs_lt_card (Finset.range k) id Function.injective_id
        simpa [KPairs, Finset.card_range] using this
      · intro p1 p2 heq
        have hp1 := p1.2; have hp2 := p2.2
        simp only [KPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
        have hval : p1.1.2 * (p1.1.2 - 1) / 2 + p1.1.1 = p2.1.2 * (p2.1.2 - 1) / 2 + p2.1.1 :=
          congrArg Fin.val heq
        have ⟨hi, hj⟩ := PEqualNP.Outside.L_clb_291.pair_edge_inj hp1.2 hp2.2 hval
        exact Subtype.ext (Prod.ext hi hj)
    have hKedges_disj_Bip : Disjoint Kedges Bip := by
      rw [Finset.disjoint_left]; intro e heK heB
      simp only [Kedges, Bip, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at heK heB
      rcases heK with ⟨⟨i1, j1⟩, hp1, rfl⟩
      rcases heB with ⟨⟨i2, j2⟩, hp2, heq⟩
      simp only [KPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1
      simp only [BipPairs, Finset.mem_product, Finset.mem_Ico] at hp2
      have hval : j2 * (j2 - 1) / 2 + i2 = j1 * (j1 - 1) / 2 + i1 := congrArg Fin.val heq
      have ⟨_, hj⟩ := PEqualNP.Outside.L_clb_291.pair_edge_inj (by omega) hp1.2 hval
      omega
    have hKedges_sub_U : Kedges ⊆ U := by
      intro e he
      simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and]
      intro hmemV0
      exact Finset.disjoint_left.mp hKedges_disj_Bip he (hV0_sub hmemV0)
    -- Key lemma 1: Any graph supported inside Bip has NO k-clique (since k >= 3)!
    have hBip_no_clique : ∀ y : Fin m → Bool, (∀ e, y e = true → e ∈ Bip) →
        ¬ (∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true) := by
      rintro y hyBip ⟨S, hScard, hSedge⟩
      let S1 := S.filter (fun u : Fin v => u.val < 2 * r)
      let S2 := S.filter (fun u : Fin v => ¬ (u.val < 2 * r))
      have hsum : S1.card + S2.card = k := by
        rw [Finset.card_filter_add_card_filter_not, hScard]
      have hex_pair : ∃ i j : Fin v, i ∈ S ∧ j ∈ S ∧ i.val < j.val ∧
          ((i.val < 2 * r ∧ j.val < 2 * r) ∨ (2 * r ≤ i.val ∧ 2 * r ≤ j.val)) := by
        by_cases h1 : 1 < S1.card
        · rcases Finset.one_lt_card.mp h1 with ⟨a, ha, b, hb, hab⟩
          simp only [S1, Finset.mem_filter] at ha hb
          rcases lt_or_gt_of_ne (fun hval => hab (Fin.ext hval)) with hlt | hgt
          · exact ⟨a, b, ha.1, hb.1, hlt, Or.inl ⟨ha.2, hb.2⟩⟩
          · exact ⟨b, a, hb.1, ha.1, hgt, Or.inl ⟨hb.2, ha.2⟩⟩
        · have h2 : 1 < S2.card := by omega
          rcases Finset.one_lt_card.mp h2 with ⟨a, ha, b, hb, hab⟩
          simp only [S2, Finset.mem_filter] at ha hb
          rcases lt_or_gt_of_ne (fun hval => hab (Fin.ext hval)) with hlt | hgt
          · exact ⟨a, b, ha.1, hb.1, hlt, Or.inr ⟨by omega, by omega⟩⟩
          · exact ⟨b, a, hb.1, ha.1, hgt, Or.inr ⟨by omega, by omega⟩⟩
      rcases hex_pair with ⟨i, j, hiS, hjS, hij, hsame⟩
      have hget := hSedge i hiS j hjS hij
      have hltm : j.val * (j.val - 1) / 2 + i.val < m :=
        PEqualNP.Outside.L_clb_291.edge_lt_choose2 hij j.isLt
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hltm), List.getElem_ofFn] at hget
      have hmemB := hyBip ⟨j.val * (j.val - 1) / 2 + i.val, hltm⟩ hget
      simp only [Bip, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hmemB
      rcases hmemB with ⟨⟨i', j'⟩, hp, heq⟩
      simp only [BipPairs, Finset.mem_product, Finset.mem_Ico] at hp
      have hval : j' * (j' - 1) / 2 + i' = j.val * (j.val - 1) / 2 + i.val := congrArg Fin.val heq
      have ⟨hi_eq, hj_eq⟩ := PEqualNP.Outside.L_clb_291.pair_edge_inj (by omega) hij hval
      rcases hsame with ⟨_, hj2⟩ | ⟨hi2, _⟩ <;> omega
    -- Key lemma 2: Any graph containing Kedges HAS a k-clique!
    have hKedges_has_clique : ∀ y : Fin m → Bool, (∀ e ∈ Kedges, y e = true) →
        ∃ S : Finset (Fin v), S.card = k ∧ ∀ i ∈ S, ∀ j ∈ S, (i : ℕ) < (j : ℕ) →
          (List.ofFn y).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true := by
      intro y hyK
      let S : Finset (Fin v) := Finset.univ.filter (fun u : Fin v => u.val < k)
      have hScard : S.card = k := by
        refine (Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_).trans (Finset.card_range k)
        · intro u hu; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact Finset.mem_range.mpr hu
        · intro u1 _ u2 _ heq; exact Fin.ext heq
        · intro t ht; rw [Finset.mem_range] at ht
          exact ⟨⟨t, by omega⟩, by simp [S, ht], rfl⟩
      refine ⟨S, hScard, ?_⟩
      intro i hi j hj hij
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hltm : j.val * (j.val - 1) / 2 + i.val < m :=
        PEqualNP.Outside.L_clb_291.edge_lt_choose2 hij j.isLt
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hltm), List.getElem_ofFn]
      apply hyK
      simp only [Kedges, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨(i.val, j.val), by simp [KPairs, hi, hj, hij], rfl⟩
    -- Helper to evaluate C.eval from accepts
    have hC_true : ∀ y : Fin m → Bool, accepts v k (m / 2) m y → C.eval (List.ofFn y) = true :=
      fun y hy => (hC y).mpr hy
    have hC_false : ∀ y : Fin m → Bool, ¬ accepts v k (m / 2) m y → C.eval (List.ofFn y) = false := by
      intro y hny
      cases hval : C.eval (List.ofFn y)
      · rfl
      · exact absurd ((hC y).mp hval) hny
    -- Helper: build a graph y agreeing with x on V0 \ {i}, setting y i = b, and y on U = indicator of R
    let mkY (x : Fin m → Bool) (i : Fin m) (b : Bool) (R : Finset (Fin m)) : Fin m → Bool :=
      fun t => if t = i then b else if t ∈ V0 then x t else decide (t ∈ R)
    have hmkY_same : ∀ x i b R, ∀ t ∈ V0, t ≠ i → mkY x i b R t = x t := by
      intro x i b R t ht hne; simp [mkY, hne, ht]
    have hmkY_i : ∀ x i b R, mkY x i b R i = b := by
      intro x i b R; simp [mkY]
    have hmkY_upd : ∀ x i b b' R, Function.update (mkY x i b R) i b' = mkY x i b' R := by
      intro x i b b' R; funext t
      by_cases ht : t = i
      · subst ht; simp [mkY]
      · simp [Function.update, mkY, ht]
    have hmkY_filter : ∀ x i (hi : i ∈ V0) b (R : Finset (Fin m)) (hRU : R ⊆ U),
        Finset.univ.filter (fun t : Fin m => mkY x i b R t = true) =
          (if b then {i} else ∅) ∪ ((V0.erase i).filter (fun t => x t = true) ∪ R) := by
      intro x i hi b R hRU
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_erase]
      by_cases hti : t = i
      · subst hti
        have hnotR : t ∉ R := fun h => by
          have := hRU h; simp only [U, Finset.mem_sdiff] at this; exact this.2 hi
        cases b <;> simp [mkY, hnotR]
      · by_cases htV : t ∈ V0
        · have hnotR : t ∉ R := fun h => by
            have := hRU h; simp only [U, Finset.mem_sdiff] at this; exact this.2 htV
          cases b <;> simp [mkY, hti, htV, hnotR]
        · cases b <;> simp [mkY, hti, htV]
    have hmkY_card : ∀ x i (hi : i ∈ V0) b (R : Finset (Fin m)) (hRU : R ⊆ U),
        (Finset.univ.filter (fun t : Fin m => mkY x i b R t = true)).card =
          (if b then 1 else 0) + ((V0.erase i).filter (fun t => x t = true)).card + R.card := by
      intro x i hi b R hRU
      rw [hmkY_filter x i hi b R hRU]
      have hd1 : Disjoint (if b then {i} else ∅) ((V0.erase i).filter (fun t => x t = true) ∪ R) := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        cases b
        · simp at ht1
        · simp only [↓reduceIte, Finset.mem_singleton] at ht1; subst ht1
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase] at ht2
          rcases ht2 with ⟨⟨hne, _⟩, _⟩ | hR
          · exact hne rfl
          · have := hRU hR; simp only [U, Finset.mem_sdiff] at this; exact this.2 hi
      have hd2 : Disjoint ((V0.erase i).filter (fun t => x t = true)) R := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        simp only [Finset.mem_filter, Finset.mem_erase] at ht1
        have := hRU ht2; simp only [U, Finset.mem_sdiff] at this; exact this.2 ht1.1.2
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
      cases b <;> simp <;> omega
    -- Apply hpriv with q = 1, o = fun _ => C.output, V = fun _ => V0!
    have hbound := hpriv m 1 C (fun _ => C.output) (fun _ => V0) hfan
      (by intro j k hne; exact absurd (Subsingleton.elim j k) hne)
      (by
        intro j i hi x
        let X0 := (V0.erase i).filter (fun t => x t = true)
        have hX0_eq : ((V0.erase i).filter (fun t => x t = true)).card = X0.card := rfl
        have hw0_le : X0.card ≤ m / 2 := by
          calc X0.card ≤ (V0.erase i).card := Finset.card_filter_le _ _
            _ = m / 2 := by rw [Finset.card_erase_of_mem hi, hV0_card]; omega
        by_cases hlow : X0.card + k.choose 2 + 1 ≤ m / 2
        · -- Case 1: fill U with Kedges ∪ R so update true hits m/2 with a k-clique, update false hits m/2 - 1!
          have hrem_le : m / 2 - 1 - X0.card - Kedges.card ≤ (U \ Kedges).card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKedges_sub_U, hU_card, hKedges_card]; omega
          rcases Finset.exists_subset_card_eq hrem_le with ⟨R0, hR0_sub, hR0_card⟩
          let R := Kedges ∪ R0
          have hR_sub_U : R ⊆ U := Finset.union_subset hKedges_sub_U (hR0_sub.trans Finset.sdiff_subset)
          have hR_card : R.card = m / 2 - 1 - X0.card := by
            have hd : Disjoint Kedges R0 := Finset.disjoint_of_subset_right hR0_sub Finset.disjoint_sdiff
            rw [Finset.card_union_of_disjoint hd, hR0_card, hKedges_card]; omega
          refine ⟨mkY x i false R, hmkY_same x i false R, ?_⟩
          rw [hmkY_upd, hmkY_upd]
          have hT : C.eval (List.ofFn (mkY x i true R)) = true := by
            apply hC_true
            dsimp only [accepts]
            have hwt : (Finset.univ.filter (fun t : Fin m => mkY x i true R t = true)).card = m / 2 := by
              rw [hmkY_card x i hi true R hR_sub_U, hX0_eq, hR_card]; simp; omega
            rw [hwt]; simp only [lt_self_iff_false, ↓reduceIte]
            apply hKedges_has_clique
            intro e heK
            have heU := hKedges_sub_U heK
            simp only [U, Finset.mem_sdiff] at heU
            have hne : e ≠ i := fun heq => heU.2 (heq ▸ hi)
            simp [mkY, hne, heU.2, R, heK]
          have hF : C.eval (List.ofFn (mkY x i false R)) = false := by
            apply hC_false
            dsimp only [accepts]
            have hwt : (Finset.univ.filter (fun t : Fin m => mkY x i false R t = true)).card = m / 2 - 1 := by
              rw [hmkY_card x i hi false R hR_sub_U, hX0_eq, hR_card]; simp; omega
            rw [hwt]
            have hlt : m / 2 - 1 < m / 2 := by omega
            simp [hlt]
          change C.eval (List.ofFn (mkY x i true R)) ≠ C.eval (List.ofFn (mkY x i false R))
          rw [hT, hF]; decide
        · -- Case 2: pick c = m/2 - X0.card edges from BipRem so update false hits m/2 inside Bip (no clique), update true hits m/2 + 1!
          have hc_le : m / 2 - X0.card ≤ BipRem.card := by
            rw [hBipRem_card]; omega
          rcases Finset.exists_subset_card_eq hc_le with ⟨R, hR_sub, hR_card⟩
          have hR_sub_U : R ⊆ U := hR_sub.trans hBipRem_sub_U
          refine ⟨mkY x i false R, hmkY_same x i false R, ?_⟩
          rw [hmkY_upd, hmkY_upd]
          have hT : C.eval (List.ofFn (mkY x i true R)) = true := by
            apply hC_true
            dsimp only [accepts]
            have hwt : (Finset.univ.filter (fun t : Fin m => mkY x i true R t = true)).card = m / 2 + 1 := by
              rw [hmkY_card x i hi true R hR_sub_U, hX0_eq, hR_card]; simp; omega
            rw [hwt]
            have h1 : ¬ (m / 2 + 1 < m / 2) := by omega
            have h2 : m / 2 < m / 2 + 1 := by omega
            simp [h1, h2]
          have hF : C.eval (List.ofFn (mkY x i false R)) = false := by
            apply hC_false
            dsimp only [accepts]
            have hwt : (Finset.univ.filter (fun t : Fin m => mkY x i false R t = true)).card = m / 2 := by
              rw [hmkY_card x i hi false R hR_sub_U, hX0_eq, hR_card]; simp; omega
            rw [hwt]; simp only [lt_self_iff_false, ↓reduceIte]
            apply hBip_no_clique
            intro e he
            by_cases hei : e = i
            · subst hei; simp [mkY] at he
            · by_cases heV : e ∈ V0
              · exact hV0_sub heV
              · simp only [mkY, hei, heV, ↓reduceIte, decide_eq_true_eq] at he
                exact (Finset.mem_sdiff.mp (hR_sub he)).1
          change C.eval (List.ofFn (mkY x i true R)) ≠ C.eval (List.ofFn (mkY x i false R))
          rw [hT, hF]; decide)
      (by
        intro j i hi x s
        let X0 := (V0.erase i).filter (fun t => x t = true)
        have hX0_eq : ((V0.erase i).filter (fun t => x t = true)).card = X0.card := rfl
        have hw0_le : X0.card ≤ m / 2 := by
          calc X0.card ≤ (V0.erase i).card := Finset.card_filter_le _ _
            _ = m / 2 := by rw [Finset.card_erase_of_mem hi, hV0_card]; omega
        by_cases hlt : X0.card < m / 2
        · cases s
          · -- s = false: y i = true, R = ∅ => wt = X0.card + 1 <= m/2, supported in Bip => F y = false != true
            refine ⟨mkY x i true ∅, hmkY_same x i true ∅, ?_⟩
            change C.eval (List.ofFn (mkY x i true ∅)) ≠ (false ^^ mkY x i true ∅ i)
            rw [hmkY_i]
            have hF : C.eval (List.ofFn (mkY x i true ∅)) = false := by
              apply hC_false
              dsimp only [accepts]
              have hwt : (Finset.univ.filter (fun t : Fin m => mkY x i true ∅ t = true)).card = X0.card + 1 := by
                rw [hmkY_card x i hi true ∅ (Finset.empty_subset U), hX0_eq]; simp; omega
              rw [hwt]
              split_ifs with h1 h2
              · exact id
              · omega
              · apply hBip_no_clique
                intro e he
                by_cases hei : e = i
                · subst hei; exact hV0_sub hi
                · by_cases heV : e ∈ V0
                  · exact hV0_sub heV
                  · simp [mkY, hei, heV] at he
            rw [hF]; decide
          · -- s = true: y i = false, R = ∅ => wt = X0.card < m/2 => F y = false != true
            refine ⟨mkY x i false ∅, hmkY_same x i false ∅, ?_⟩
            change C.eval (List.ofFn (mkY x i false ∅)) ≠ (true ^^ mkY x i false ∅ i)
            rw [hmkY_i]
            have hF : C.eval (List.ofFn (mkY x i false ∅)) = false := by
              apply hC_false
              dsimp only [accepts]
              have hwt : (Finset.univ.filter (fun t : Fin m => mkY x i false ∅ t = true)).card = X0.card := by
                rw [hmkY_card x i hi false ∅ (Finset.empty_subset U), hX0_eq]; simp
              rw [hwt]; simp [hlt]
            rw [hF]; decide
        · have hweq : X0.card = m / 2 := by omega
          cases s
          · -- s = false: y i = false, R = U => wt = m/2 + (m/2 - 1) = m - 1 > m/2 => F y = true != false
            refine ⟨mkY x i false U, hmkY_same x i false U, ?_⟩
            change C.eval (List.ofFn (mkY x i false U)) ≠ (false ^^ mkY x i false U i)
            rw [hmkY_i]
            have hT : C.eval (List.ofFn (mkY x i false U)) = true := by
              apply hC_true
              dsimp only [accepts]
              have hwt : (Finset.univ.filter (fun t : Fin m => mkY x i false U t = true)).card = m - 1 := by
                rw [hmkY_card x i hi false U (Finset.Subset.refl U), hX0_eq, hU_card]; simp; omega
              rw [hwt]
              have h1 : ¬ (m - 1 < m / 2) := by omega
              have h2 : m / 2 < m - 1 := by omega
              simp [h1, h2]
            rw [hT]; decide
          · -- s = true: y i = true, R = ∅ => wt = m/2 + 1 > m/2 => F y = true != false
            refine ⟨mkY x i true ∅, hmkY_same x i true ∅, ?_⟩
            change C.eval (List.ofFn (mkY x i true ∅)) ≠ (true ^^ mkY x i true ∅ i)
            rw [hmkY_i]
            have hT : C.eval (List.ofFn (mkY x i true ∅)) = true := by
              apply hC_true
              dsimp only [accepts]
              have hwt : (Finset.univ.filter (fun t : Fin m => mkY x i true ∅ t = true)).card = m / 2 + 1 := by
                rw [hmkY_card x i hi true ∅ (Finset.empty_subset U), hX0_eq]; simp; omega
              rw [hwt]
              have h1 : ¬ (m / 2 + 1 < m / 2) := by omega
              have h2 : m / 2 < m / 2 + 1 := by omega
              simp [h1, h2]
            rw [hT]; decide)
      (by intro j _ _ k hne; exact absurd (Subsingleton.elim k j) hne)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, hV0_card] at hbound
    omega
  refine ⟨hmain, ?_⟩
  intro C hfan hC
  exact hmain 4 3 (by decide) (by decide) (by decide) C hfan hC
