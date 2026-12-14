import Mathlib

namespace AG25_edeb

def M_ag : List ℕ :=
  [34636833,35719234,37884036,42213640,50872848,
   69345793,71581730,76022852,83921032,68227344,
   138938625,142643714,151068708,135413832,136578192,
   276906113,285345026,269748740,271061032,272670800,
   553914433,538452098,539017476,541132296,545392688]

def okP (p : Fin 25) (j : Fin 30) : Prop :=
  (M_ag.getD p.val 0).testBit j.val = false

instance (p : Fin 25) (j : Fin 30) : Decidable (okP p j) := by
  unfold okP; infer_instance

def markS : Finset (Fin 30) := {1, 6, 11, 16, 21}

def typesL : List (ℕ × ℕ × ℕ) :=
  [(10,4,2),(10,5,2),(11,4,2),(12,3,2),(13,3,2),(16,2,2),
   (7,5,3),(7,6,3),(7,7,3),(8,5,3),(8,6,3),(9,4,3),(9,5,3),
   (10,4,3),(12,3,3),(6,5,4),(6,6,4),(6,7,4),(7,5,4),(8,4,4)]

def pop5 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3 | 12 => 2 | 13 => 3 | 14 => 3 | 15 => 4
  | 16 => 1 | 17 => 2 | 18 => 2 | 19 => 3 | 20 => 2 | 21 => 3 | 22 => 3 | 23 => 4
  | 24 => 2 | 25 => 3 | 26 => 3 | 27 => 4 | 28 => 3 | 29 => 4 | 30 => 4 | 31 => 5
  | _ => 0

def pop25 (n : ℕ) : ℕ :=
  pop5 (n &&& 31) + pop5 ((n >>> 5) &&& 31) + pop5 ((n >>> 10) &&& 31) +
  pop5 ((n >>> 15) &&& 31) + pop5 ((n >>> 20) &&& 31)

lemma pop5_eq_card : ∀ n : Fin 32, pop5 n.val = (Finset.univ.filter (fun k : Fin 5 => n.val.testBit k.val = true)).card := by
  decide

lemma pop5_shift (n s : ℕ) :
    pop5 ((n >>> s) &&& 31) = (Finset.univ.filter (fun k : Fin 5 => n.testBit (s + k.val) = true)).card := by
  have hlt : ((n >>> s) &&& 31) < 32 := Nat.and_lt_two_pow _ (by decide : 31 < 2 ^ 5)
  have h := pop5_eq_card ⟨(n >>> s) &&& 31, hlt⟩
  rw [h]
  congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, Nat.testBit_shiftRight]
  have hk : (31 : ℕ).testBit k.val = true := by revert k; decide
  simp [hk]

lemma pop25_eq_card (n : ℕ) :
    pop25 n = (Finset.univ.filter (fun i : Fin 25 => n.testBit i.val = true)).card := by
  unfold pop25
  rw [show (n &&& 31) = ((n >>> 0) &&& 31) by simp]
  rw [pop5_shift, pop5_shift, pop5_shift, pop5_shift, pop5_shift]
  let f : Fin 5 → Finset (Fin 25) := fun b =>
    Finset.univ.filter (fun i : Fin 25 => i.val / 5 = b.val ∧ n.testBit i.val = true)
  have hpart : (Finset.univ.filter (fun i : Fin 25 => n.testBit i.val = true)) = Finset.univ.biUnion f := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, f]
    constructor
    · intro hi; exact ⟨⟨i.val / 5, by have := i.isLt; omega⟩, rfl, hi⟩
    · rintro ⟨_, _, hi⟩; exact hi
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 5)) f := by
    intro b1 _ b2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i h1 h2
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (Fin.ext (h1.1.symm.trans h2.1))
  rw [hpart, Finset.card_biUnion hdisj, Fin.sum_univ_five]
  have hblock : ∀ b : Fin 5, (f b).card = (Finset.univ.filter (fun k : Fin 5 => n.testBit (5 * b.val + k.val) = true)).card := by
    intro b
    refine Finset.card_bij (fun (i : Fin 25) _ => ⟨i.val % 5, by omega⟩) ?_ ?_ ?_
    · intro i hi; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [show 5 * b.val + i.val % 5 = i.val by omega]; exact hi.2
    · intro i1 h1 i2 h2 heq; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have := congrArg Fin.val heq; simp only [Fin.val_mk] at this; apply Fin.ext; omega
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨⟨5 * b.val + k.val, by have := b.isLt; have := k.isLt; omega⟩, ?_, ?_⟩
      · simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by have := k.isLt; omega, hk⟩
      · apply Fin.ext; simp only [Fin.val_mk]; have := k.isLt; omega
  simp only [hblock]; rfl

def mark_pairs : List (ℕ × ℕ) :=
  [(1, 31389629), (6, 31973245), (11, 16644861), (16, 25128445), (21, 29081565)]

def other_pairs : List (ℕ × ℕ) :=
  [(2, 29224827), (3, 24895223), (4, 16236015), (7, 31407867), (8, 29293047),
   (9, 25032655), (12, 32241147), (13, 30928855), (14, 29319087), (17, 16703451),
   (18, 32358327), (19, 31193967), (22, 24640443), (23, 16742263), (24, 32435951),
   (26, 33553439), (27, 33522687), (28, 32538623), (29, 1048575)]

def minH (t : ℕ) : ℕ :=
  if t = 2 then 10 else if t = 3 then 7 else if t = 4 then 6 else 5

def dfsOther (t mh : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], curPts, u =>
      let h := pop25 curPts
      if h < mh then true else typesL.any (· == (h, u, t))
  | (_, rm) :: rest, curPts, u =>
      if pop25 curPts < mh then true
      else dfsOther t mh rest (curPts &&& rm) (u + 1) && dfsOther t mh rest curPts u

def dfsMark : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], curPts, t =>
      if t < 2 then true else dfsOther t (minH t) other_pairs curPts t
  | (_, rm) :: rest, curPts, t =>
      dfsMark rest (curPts &&& rm) (t + 1) && dfsMark rest curPts t

theorem dfs_verified : dfsMark mark_pairs 33554431 0 = true := by
  decide +kernel

lemma dfsOther_sound (t mh : ℕ) : ∀ (rem : List (ℕ × ℕ)) (curPts u : ℕ) (V_acc V_rem : Finset (Fin 30)),
    dfsOther t mh rem curPts u = true →
    (rem.map Prod.fst).Nodup →
    (∀ p ∈ rem, ∃ h : p.1 < 30, ∀ i : Fin 25, p.2.testBit i.val = decide (okP i ⟨p.1, h⟩)) →
    (∀ i : Fin 25, curPts.testBit i.val = decide (∀ k ∈ V_acc, okP i k)) →
    u = V_acc.card →
    (∀ k ∈ V_acc, k.val ∉ rem.map Prod.fst) →
    (∀ k ∈ V_rem, k.val ∈ rem.map Prod.fst) →
    (Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ V_acc ∪ V_rem, okP i k)).card < mh ∨
    ((Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ V_acc ∪ V_rem, okP i k)).card, (V_acc ∪ V_rem).card, t) ∈ typesL := by
  intro rem
  induction rem with
  | nil =>
    intro curPts u V_acc V_rem h _ _ hcur hu _ hrem
    have hVrem : V_rem = ∅ := by
      ext k; simp only [Finset.notMem_empty, iff_false]
      intro hk; exact absurd (hrem k hk) (by simp)
    subst hVrem
    simp only [Finset.union_empty]
    simp only [dfsOther] at h
    have hcard : pop25 curPts = (Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ V_acc, okP i k)).card := by
      rw [pop25_eq_card]; apply congrArg Finset.card; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcur i, decide_eq_true_eq]
    by_cases hlt : pop25 curPts < mh
    · left; omega
    · right
      simp only [hlt, ↓reduceIte] at h
      rcases List.any_eq_true.mp h with ⟨x, hx, heq⟩
      rw [beq_iff_eq] at heq
      rw [hcard, hu] at heq
      exact heq ▸ hx
  | cons hd rest ih =>
    rcases hd with ⟨j, rm⟩
    intro curPts u V_acc V_rem h hnodup hprops hcur hu hdisj hrem
    simp only [dfsOther] at h
    by_cases hlt : pop25 curPts < mh
    · left
      have hsub : Finset.univ.filter (fun i : Fin 25 => ∀ k ∈ V_acc ∪ V_rem, okP i k) ⊆
          Finset.univ.filter (fun i : Fin 25 => curPts.testBit i.val = true) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [hcur i, decide_eq_true_iff]
        exact fun k hk => hi k (Finset.mem_union_left _ hk)
      have hle := Finset.card_le_card hsub
      rw [← pop25_eq_card] at hle
      omega
    · simp only [hlt, ↓reduceIte, Bool.and_eq_true] at h
      rcases hprops (j, rm) (by simp) with ⟨hj30, hrm⟩
      have hrest_props : ∀ p ∈ rest, ∃ h : p.1 < 30, ∀ i : Fin 25, p.2.testBit i.val = decide (okP i ⟨p.1, h⟩) :=
        fun p hp => hprops p (List.mem_cons_of_mem _ hp)
      have hnodup' : j ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by
        simpa [List.nodup_cons] using hnodup
      let jF : Fin 30 := ⟨j, hj30⟩
      by_cases hjmem : jF ∈ V_rem
      · have hjnotAcc : jF ∉ V_acc := fun hmem => hdisj jF hmem (by simp [jF])
        have hcur' : ∀ i : Fin 25, (curPts &&& rm).testBit i.val = decide (∀ k ∈ insert jF V_acc, okP i k) := by
          intro i
          rw [Nat.testBit_and, hcur i, hrm i]
          by_cases h1 : ∀ k ∈ V_acc, okP i k <;> by_cases h2 : okP i jF <;> simp [h1, h2, jF]
        have hu' : u + 1 = (insert jF V_acc).card := by rw [Finset.card_insert_of_notMem hjnotAcc, hu]
        have hdisj' : ∀ k ∈ insert jF V_acc, k.val ∉ rest.map Prod.fst := by
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hkA
          · exact hnodup'.1
          · exact fun hm => hdisj k hkA (List.mem_cons_of_mem _ hm)
        have hrem' : ∀ k ∈ V_rem.erase jF, k.val ∈ rest.map Prod.fst := by
          intro k hk
          rcases Finset.mem_erase.mp hk with ⟨hne, hkv⟩
          have hmem := hrem k hkv
          simp only [List.map_cons, List.mem_cons] at hmem
          rcases hmem with heq | hrest
          · exact absurd (Fin.ext heq) hne
          · exact hrest
        have hunion : insert jF V_acc ∪ V_rem.erase jF = V_acc ∪ V_rem := by
          ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hk : k = jF
          · subst hk; simp [hjmem]
          · simp [hk]
        rw [← hunion]
        exact ih (curPts &&& rm) (u + 1) (insert jF V_acc) (V_rem.erase jF)
          h.1 hnodup'.2 hrest_props hcur' hu' hdisj' hrem'
      · have hdisj' : ∀ k ∈ V_acc, k.val ∉ rest.map Prod.fst :=
          fun k hk hm => hdisj k hk (List.mem_cons_of_mem _ hm)
        have hrem' : ∀ k ∈ V_rem, k.val ∈ rest.map Prod.fst := by
          intro k hk
          have hmem := hrem k hk
          simp only [List.map_cons, List.mem_cons] at hmem
          rcases hmem with heq | hrest
          · have hjk : k = jF := Fin.ext heq
            exact absurd (hjk ▸ hk) hjmem
          · exact hrest
        exact ih curPts u V_acc V_rem h.2 hnodup'.2 hrest_props hcur hu hdisj' hrem'

lemma dfsMark_sound : ∀ (rem : List (ℕ × ℕ)) (curPts t : ℕ) (M_acc M_rem : Finset (Fin 30)),
    dfsMark rem curPts t = true →
    (rem.map Prod.fst).Nodup →
    (∀ p ∈ rem, ∃ h : p.1 < 30, ∀ i : Fin 25, p.2.testBit i.val = decide (okP i ⟨p.1, h⟩)) →
    (∀ i : Fin 25, curPts.testBit i.val = decide (∀ k ∈ M_acc, okP i k)) →
    t = M_acc.card →
    (∀ k ∈ M_acc, k.val ∉ rem.map Prod.fst) →
    (∀ k ∈ M_rem, k.val ∈ rem.map Prod.fst) →
    (M_acc ∪ M_rem).card < 2 ∨
    ∃ curPts',
      (∀ i : Fin 25, curPts'.testBit i.val = decide (∀ k ∈ M_acc ∪ M_rem, okP i k)) ∧
      dfsOther (M_acc ∪ M_rem).card (minH (M_acc ∪ M_rem).card) other_pairs curPts' (M_acc ∪ M_rem).card = true := by
  intro rem
  induction rem with
  | nil =>
    intro curPts t M_acc M_rem h _ _ hcur ht _ hrem
    have hMrem : M_rem = ∅ := by
      ext k; simp only [Finset.notMem_empty, iff_false]
      intro hk; exact absurd (hrem k hk) (by simp)
    subst hMrem
    simp only [Finset.union_empty]
    simp only [dfsMark] at h
    by_cases hlt : t < 2
    · left; omega
    · right
      simp only [hlt, ↓reduceIte] at h
      exact ⟨curPts, hcur, by simpa [ht] using h⟩
  | cons hd rest ih =>
    rcases hd with ⟨j, rm⟩
    intro curPts t M_acc M_rem h hnodup hprops hcur ht hdisj hrem
    simp only [dfsMark, Bool.and_eq_true] at h
    rcases hprops (j, rm) (by simp) with ⟨hj30, hrm⟩
    have hrest_props : ∀ p ∈ rest, ∃ h : p.1 < 30, ∀ i : Fin 25, p.2.testBit i.val = decide (okP i ⟨p.1, h⟩) :=
      fun p hp => hprops p (List.mem_cons_of_mem _ hp)
    have hnodup' : j ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by
      simpa [List.nodup_cons] using hnodup
    let jF : Fin 30 := ⟨j, hj30⟩
    by_cases hjmem : jF ∈ M_rem
    · have hjnotAcc : jF ∉ M_acc := fun hmem => hdisj jF hmem (by simp [jF])
      have hcur' : ∀ i : Fin 25, (curPts &&& rm).testBit i.val = decide (∀ k ∈ insert jF M_acc, okP i k) := by
        intro i
        rw [Nat.testBit_and, hcur i, hrm i]
        by_cases h1 : ∀ k ∈ M_acc, okP i k <;> by_cases h2 : okP i jF <;> simp [h1, h2, jF]
      have ht' : t + 1 = (insert jF M_acc).card := by rw [Finset.card_insert_of_notMem hjnotAcc, ht]
      have hdisj' : ∀ k ∈ insert jF M_acc, k.val ∉ rest.map Prod.fst := by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hkA
        · exact hnodup'.1
        · exact fun hm => hdisj k hkA (List.mem_cons_of_mem _ hm)
      have hrem' : ∀ k ∈ M_rem.erase jF, k.val ∈ rest.map Prod.fst := by
        intro k hk
        rcases Finset.mem_erase.mp hk with ⟨hne, hkv⟩
        have hmem := hrem k hkv
        simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with heq | hrest
        · exact absurd (Fin.ext heq) hne
        · exact hrest
      have hunion : insert jF M_acc ∪ M_rem.erase jF = M_acc ∪ M_rem := by
        ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        by_cases hk : k = jF
        · subst hk; simp [hjmem]
        · simp [hk]
      rw [← hunion]
      exact ih (curPts &&& rm) (t + 1) (insert jF M_acc) (M_rem.erase jF)
        h.1 hnodup'.2 hrest_props hcur' ht' hdisj' hrem'
    · have hdisj' : ∀ k ∈ M_acc, k.val ∉ rest.map Prod.fst :=
        fun k hk hm => hdisj k hk (List.mem_cons_of_mem _ hm)
      have hrem' : ∀ k ∈ M_rem, k.val ∈ rest.map Prod.fst := by
        intro k hk
        have hmem := hrem k hk
        simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with heq | hrest
        · have hjk : k = jF := Fin.ext heq
          exact absurd (hjk ▸ hk) hjmem
        · exact hrest
      exact ih curPts t M_acc M_rem h.2 hnodup'.2 hrest_props hcur ht hdisj' hrem'

lemma mark_nodup : (mark_pairs.map Prod.fst).Nodup := by decide
lemma mark_props : ∀ p ∈ mark_pairs, ∃ h : p.1 < 30, ∀ i : Fin 25, p.2.testBit i.val = decide (okP i ⟨p.1, h⟩) := by decide
lemma other_nodup : (other_pairs.map Prod.fst).Nodup := by decide
lemma other_props : ∀ p ∈ other_pairs, ∃ h : p.1 < 30, ∀ i : Fin 25, p.2.testBit i.val = decide (okP i ⟨p.1, h⟩) := by decide
lemma mark_mem_iff : ∀ k : Fin 30, k ∈ markS → k.val ∈ mark_pairs.map Prod.fst := by decide
lemma mark_not_other : ∀ k : Fin 30, k ∈ markS → k.val ∉ other_pairs.map Prod.fst := by decide
lemma other_covers : ∀ k : Fin 30, okP 0 k → k ∉ markS → k.val ∈ other_pairs.map Prod.fst := by decide
lemma all25_testBit : ∀ i : Fin 25, (33554431 : ℕ).testBit i.val = true := by decide

theorem main_theorem (U : Finset (Fin 30))
    (h0 : (0 : Fin 25) ∈ Finset.univ.filter fun i : Fin 25 => ∀ j ∈ U, okP i j)
    (ht2 : 2 ≤ (U ∩ markS).card)
    (hh : minH (U ∩ markS).card ≤ (Finset.univ.filter fun i : Fin 25 => ∀ j ∈ U, okP i j).card) :
    ((Finset.univ.filter fun i : Fin 25 => ∀ j ∈ U, okP i j).card, U.card, (U ∩ markS).card) ∈ typesL := by
  have h0all : ∀ j ∈ U, okP 0 j := (Finset.mem_filter.mp h0).2
  let UM := U ∩ markS
  let UO := U \ markS
  have hUM_mem : ∀ k ∈ UM, k.val ∈ mark_pairs.map Prod.fst :=
    fun k hk => mark_mem_iff k (Finset.mem_inter.mp hk).2
  have hresM := dfsMark_sound mark_pairs 33554431 0 ∅ UM dfs_verified mark_nodup mark_props
    (fun i => by simp [all25_testBit i]) rfl (fun _ hk => absurd hk (by simp)) hUM_mem
  simp only [Finset.empty_union] at hresM
  rcases hresM with hlt2 | ⟨curPts', hcur', hother⟩
  · dsimp only [UM] at hlt2; omega
  · have hUM_not_other : ∀ k ∈ UM, k.val ∉ other_pairs.map Prod.fst :=
      fun k hk => mark_not_other k (Finset.mem_inter.mp hk).2
    have hUO_in_other : ∀ k ∈ UO, k.val ∈ other_pairs.map Prod.fst := by
      intro k hk
      rcases Finset.mem_sdiff.mp hk with ⟨hkU, hkNM⟩
      exact other_covers k (h0all k hkU) hkNM
    have hresO := dfsOther_sound UM.card (minH UM.card) other_pairs curPts' UM.card UM UO
      hother other_nodup other_props hcur' rfl hUM_not_other hUO_in_other
    have hunion : UM ∪ UO = U := by
      ext k; simp only [UM, UO, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hk : k ∈ markS <;> simp [hk]
    rw [hunion] at hresO
    rcases hresO with hlt | hmem
    · dsimp only [UM] at hlt; omega
    · exact hmem

end AG25_edeb

theorem OG.Sae7b4595a19d4f58a11900579f4f1215 : open Finset in let rows : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]; let ok (p : Fin 25) (j : Fin 30) := (rows.getD p.val 0).testBit j.val = false; let family (U : Finset (Fin 30)) := univ.filter fun i : Fin 25 => ∀ j ∈ U, ok i j; let mark : Finset (Fin 30) := {1,6,11,16,21}; let triple (U : Finset (Fin 30)) := ((family U).card, U.card, (U ∩ mark).card); let types : List (ℕ × ℕ × ℕ) := [(10,4,2),(10,5,2),(11,4,2),(12,3,2),(13,3,2),(16,2,2), (7,5,3),(7,6,3),(7,7,3),(8,5,3),(8,6,3),(9,4,3),(9,5,3), (10,4,3),(12,3,3),(6,5,4),(6,6,4),(6,7,4),(7,5,4),(8,4,4)]; ∀ U : Finset (Fin 30), 0 ∈ family U → let t := (U ∩ mark).card; 2 ≤ t → (if t = 2 then 10 else if t = 3 then 7 else if t = 4 then 6 else 5) ≤ (family U).card → triple U ∈ types := by
  dsimp only
  intro U h0 ht2 hh
  exact AG25_edeb.main_theorem U h0 ht2 hh
