import Mathlib

namespace AG25_2f12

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

def familyP (U : Finset (Fin 30)) : Finset (Fin 25) :=
  Finset.univ.filter fun i : Fin 25 => ∀ j ∈ U, okP i j

def markS : Finset (Fin 30) := {1, 6, 11, 16, 21}

def typesL : List (ℕ × ℕ × ℕ) :=
  [(10,4,2),(10,5,2),(11,4,2),(12,3,2),(13,3,2),(16,2,2),
   (7,5,3),(7,6,3),(7,7,3),(8,5,3),(8,6,3),(9,4,3),(9,5,3),
   (10,4,3),(12,3,3),(6,5,4),(6,6,4),(6,7,4),(7,5,4),(8,4,4)]

def adjustN (h w t : ℕ) : ℕ :=
  if h = 13 then 779
  else if h = 11 then 251
  else if h = 10 ∧ w = 4 ∧ t ≤ 2 then 8367
  else if h = 9 then (if t ≤ 2 then 3287 else 1748)
  else if h ≤ 8 then 4468
  else 0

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
    (familyP (V_acc ∪ V_rem)).card < mh ∨
    ((familyP (V_acc ∪ V_rem)).card, (V_acc ∪ V_rem).card, t) ∈ typesL := by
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
    have hcard : pop25 curPts = (familyP V_acc).card := by
      rw [pop25_eq_card]; apply congrArg Finset.card; ext i
      simp only [familyP, Finset.mem_filter, Finset.mem_univ, true_and, hcur i, decide_eq_true_eq]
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
      have hsub : familyP (V_acc ∪ V_rem) ⊆ Finset.univ.filter (fun i : Fin 25 => curPts.testBit i.val = true) := by
        intro i hi
        simp only [familyP, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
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
lemma line_ok_card : ∀ j : Fin 30, (Finset.univ.filter (fun p : Fin 25 => okP p j)).card = 20 := by decide
lemma line_bad_card : ∀ j : Fin 30, (Finset.univ.filter (fun p : Fin 25 => ¬ okP p j)).card = 5 := by decide
lemma line_inter_bad_le : ∀ j1 j2 : Fin 30, j1 ≠ j2 → (Finset.univ.filter (fun p : Fin 25 => ¬ okP p j1 ∧ ¬ okP p j2)).card ≤ 1 := by decide +kernel
lemma pt1_iff_mark : ∀ j : Fin 30, okP 0 j → (¬ okP 1 j ↔ j ∈ markS) := by decide
lemma card_markS : markS.card = 5 := by decide

lemma adjustN_le (h w t : ℕ) : adjustN h w t ≤ 8367 := by
  unfold adjustN; split_ifs <;> omega

lemma adjustN_le_of_le9 (h w t : ℕ) (hh : h ≤ 9) : adjustN h w t ≤ 4468 := by
  unfold adjustN; split_ifs <;> omega

lemma classify_triple (U : Finset (Fin 30)) (h0 : (0 : Fin 25) ∈ familyP U)
    (ht2 : 2 ≤ (U ∩ markS).card) (hh : minH (U ∩ markS).card ≤ (familyP U).card) :
    ((familyP U).card, U.card, (U ∩ markS).card) ∈ typesL := by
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

lemma sum_bad_eq (U : Finset (Fin 30)) :
    ∑ p : Fin 25, (U.filter fun j => ¬ okP p j).card = 5 * U.card := by
  have h1 : ∀ p : Fin 25, (U.filter fun j => ¬ okP p j).card = ∑ j ∈ U, if ¬ okP p j then 1 else 0 :=
    fun p => Finset.card_filter _ _
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ j ∈ U, (∑ p : Fin 25, if ¬ okP p j then 1 else 0) = 5 := by
    intro j _
    rw [← Finset.card_filter]
    exact line_bad_card j
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

lemma sum_bad_sq_le (U : Finset (Fin 30)) :
    ∑ p : Fin 25, ((U.filter fun j => ¬ okP p j).card) ^ 2 ≤ 5 * U.card + U.card * (U.card - 1) := by
  have h1 : ∀ p : Fin 25, ((U.filter fun j => ¬ okP p j).card) ^ 2 =
      ∑ j1 ∈ U, ∑ j2 ∈ U, if ¬ okP p j1 ∧ ¬ okP p j2 then 1 else 0 := by
    intro p
    rw [sq, Finset.card_filter]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j2 _ => ?_
    by_cases h1 : ¬ okP p j1 <;> by_cases h2 : ¬ okP p j2 <;> simp [h1, h2]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hswap : ∑ j1 ∈ U, ∑ p : Fin 25, ∑ j2 ∈ U, (if ¬ okP p j1 ∧ ¬ okP p j2 then 1 else 0) =
      ∑ j1 ∈ U, ∑ j2 ∈ U, (Finset.univ.filter fun p : Fin 25 => ¬ okP p j1 ∧ ¬ okP p j2).card := by
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j2 _ => ?_
    exact (Finset.card_filter _ _).symm
  rw [hswap]
  have hbound : ∑ j1 ∈ U, ∑ j2 ∈ U, (Finset.univ.filter fun p : Fin 25 => ¬ okP p j1 ∧ ¬ okP p j2).card ≤
      ∑ j1 ∈ U, ∑ j2 ∈ U, (if j1 = j2 then 5 else 1) := by
    refine Finset.sum_le_sum fun j1 _ => Finset.sum_le_sum fun j2 _ => ?_
    by_cases h12 : j1 = j2
    · subst h12; simp only [↓reduceIte, and_self]; exact (line_bad_card j1).le
    · simp only [h12, ↓reduceIte]; exact line_inter_bad_le j1 j2 h12
  have hsum_val : ∑ j1 ∈ U, ∑ j2 ∈ U, (if j1 = j2 then 5 else 1) = 5 * U.card + U.card * (U.card - 1) := by
    have hinner : ∀ j1 ∈ U, (∑ j2 ∈ U, if j1 = j2 then 5 else 1) = 5 + (U.card - 1) := by
      intro j1 hj1
      rw [← Finset.add_sum_erase _ _ hj1]
      simp only [↓reduceIte]
      have hrest : ∑ j2 ∈ U.erase j1, (if j1 = j2 then 5 else 1) = (U.erase j1).card := by
        rw [Finset.sum_congr rfl fun j2 hj2 => if_neg (Finset.mem_erase.mp hj2).1.symm]
        simp
      rw [hrest, Finset.card_erase_of_mem hj1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    ring
  omega

lemma sum_v_sq_le (U : Finset (Fin 30)) :
    let v : Fin 25 → ℚ := fun p => 205 * U.card - 1000 * (U.filter fun j => ¬ okP p j).card + (if p ∈ familyP U then 350 else 0)
    let h : ℚ := (familyP U).card
    let w : ℚ := U.card
    ∑ p : Fin 25, (v p) ^ 2 ≤
      h * (205 * w + 350) ^ 2 + (25 - h) * (205 * w) ^ 2 - 410000 * w * (5 * w) +
      1000000 * (5 * w + w * (w - 1)) := by
  intro v h w
  have hterm : ∀ p : Fin 25, (v p) ^ 2 =
      (if p ∈ familyP U then (205 * w + 350) ^ 2 else (205 * w) ^ 2) -
      410000 * w * ((U.filter fun j => ¬ okP p j).card : ℚ) +
      1000000 * (((U.filter fun j => ¬ okP p j).card : ℚ) ^ 2) := by
    intro p
    by_cases hp : p ∈ familyP U
    · have hb0 : (U.filter fun j => ¬ okP p j) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
        exact fun hj => (Finset.mem_filter.mp hp).2 j hj
      simp only [v, hp, ↓reduceIte, hb0, Finset.card_empty, Nat.cast_zero, w]
      ring
    · simp only [v, hp, ↓reduceIte, w]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsplit : ∑ p : Fin 25, (if p ∈ familyP U then (205 * w + 350) ^ 2 else (205 * w) ^ 2) =
      h * (205 * w + 350) ^ 2 + (25 - h) * (205 * w) ^ 2 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 : (Finset.univ.filter fun p : Fin 25 => p ∈ familyP U).card = (familyP U).card := by
      apply congrArg Finset.card; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h2 : (Finset.univ.filter fun p : Fin 25 => p ∉ familyP U).card = 25 - (familyP U).card := by
      have hun : (Finset.univ.filter fun p : Fin 25 => p ∈ familyP U) ∪
          (Finset.univ.filter fun p : Fin 25 => p ∉ familyP U) = Finset.univ := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      have hdj : Disjoint (Finset.univ.filter fun p : Fin 25 => p ∈ familyP U)
          (Finset.univ.filter fun p : Fin 25 => p ∉ familyP U) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
      have htot := Finset.card_union_of_disjoint hdj
      rw [hun, h1, Finset.card_univ, Fintype.card_fin] at htot
      omega
    have hle25 : (familyP U).card ≤ 25 := by
      calc (familyP U).card ≤ (Finset.univ : Finset (Fin 25)).card := Finset.card_le_univ _
        _ = 25 := by simp
    rw [h1, h2, Nat.cast_sub hle25]; simp only [Nat.cast_ofNat, h]
  have hs1 : (∑ p : Fin 25, ((U.filter fun j => ¬ okP p j).card : ℚ)) = 5 * w := by
    have := sum_bad_eq U
    have hq : ((∑ p : Fin 25, (U.filter fun j => ¬ okP p j).card : ℕ) : ℚ) = ((5 * U.card : ℕ) : ℚ) := by
      exact_mod_cast this
    rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at hq
    exact hq
  have hs2 : (∑ p : Fin 25, (((U.filter fun j => ¬ okP p j).card : ℚ) ^ 2)) ≤ 5 * w + w * (w - 1) := by
    have := sum_bad_sq_le U
    have hq : ((∑ p : Fin 25, ((U.filter fun j => ¬ okP p j).card) ^ 2 : ℕ) : ℚ) ≤
        ((5 * U.card + U.card * (U.card - 1) : ℕ) : ℚ) := by
      exact_mod_cast this
    by_cases hw0 : U.card = 0
    · simp only [Nat.cast_sum, Nat.cast_pow, hw0, Nat.cast_zero, mul_zero, zero_add] at hq ⊢
      have : w = 0 := by simp only [w, hw0, Nat.cast_zero]
      norm_num at hq; rw [this]; linarith
    · have hw1 : 1 ≤ U.card := Nat.pos_of_ne_zero hw0
      rw [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hw1, Nat.cast_ofNat, Nat.cast_one] at hq
      simp only [Nat.cast_pow] at hq
      exact hq
  rw [hsplit, hs1]
  linarith

def sumSqUb (h w : ℚ) : ℚ :=
  h * (205 * w + 350) ^ 2 + (25 - h) * (205 * w) ^ 2 - 410000 * w * (5 * w) +
  1000000 * (5 * w + w * (w - 1))

lemma triple_numeric_bound (h w t : ℕ) (d : ℚ) (htriple : (h, w, t) ∈ typesL)
    (hd : d = 31847954746 / 146991 ∨
      ((¬ (h = 16 ∧ w = 2) ∧ (h, w, t) ≠ (12, 3, 3)) ∧ d ≤ 1013125984900 / 4449809)) :
    0 < sumSqUb (h : ℚ) (w : ℚ) ∧
    d ≤ 1000000 / (h : ℚ) - (adjustN h w t : ℚ) + 48118 * ((5 - t : ℕ) : ℚ) +
      (199000 * (205 * (w : ℚ) + 350) ^ 2 + 99500 * (205 * (w : ℚ) - 1000 * (t : ℚ)) ^ 2) /
      sumSqUb (h : ℚ) (w : ℚ) := by
  have hd_hi : d ≤ 1013125984900 / 4449809 := by
    rcases hd with rfl | ⟨_, hle⟩
    · norm_num
    · exact hle
  simp only [typesL, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at htriple
  rcases htriple with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · constructor <;> [norm_num [sumSqUb]; (norm_num [sumSqUb, adjustN]; linarith)]
  · constructor <;> [norm_num [sumSqUb]; (norm_num [sumSqUb, adjustN]; linarith)]
  · constructor <;> [norm_num [sumSqUb]; (norm_num [sumSqUb, adjustN]; linarith)]
  · constructor <;> [norm_num [sumSqUb]; (norm_num [sumSqUb, adjustN]; linarith)]
  · constructor <;> [norm_num [sumSqUb]; (norm_num [sumSqUb, adjustN]; linarith)]
  · rcases hd with rfl | ⟨⟨hreg1, _⟩, _⟩
    · constructor <;> norm_num [sumSqUb, adjustN]
    · exact absurd ⟨rfl, rfl⟩ hreg1
  · constructor <;> [norm_num [sumSqUb]; (norm_num [sumSqUb, adjustN]; linarith)]
  · constructor <;> [norm_num [sumSqUb]; (norm_num [sumSqUb, adjustN]; linarith)]
  · constructor <;> [norm_num [sumSqUb]; (norm_num [sumSqUb, adjustN]; linarith)]
  · constructor <;> [norm_num [sumSqUb]; (norm_num [sumSqUb, adjustN]; linarith)]
  · constructor <;> [norm_num [sumSqUb]; (norm_num [sumSqUb, adjustN]; linarith)]
  · constructor <;> [norm_num [sumSqUb]; (norm_num [sumSqUb, adjustN]; linarith)]
  · constructor <;> [norm_num [sumSqUb]; (norm_num [sumSqUb, adjustN]; linarith)]
  · constructor <;> [norm_num [sumSqUb]; (norm_num [sumSqUb, adjustN]; linarith)]
  · rcases hd with rfl | ⟨⟨_, hreg2⟩, _⟩
    · constructor <;> norm_num [sumSqUb, adjustN]
    · exact absurd rfl hreg2
  · constructor <;> [norm_num [sumSqUb]; (norm_num [sumSqUb, adjustN]; linarith)]
  · constructor <;> [norm_num [sumSqUb]; (norm_num [sumSqUb, adjustN]; linarith)]
  · constructor <;> [norm_num [sumSqUb]; (norm_num [sumSqUb, adjustN]; linarith)]
  · constructor <;> [norm_num [sumSqUb]; (norm_num [sumSqUb, adjustN]; linarith)]
  · constructor <;> [norm_num [sumSqUb]; (norm_num [sumSqUb, adjustN]; linarith)]

theorem main_theorem (U : Finset (Fin 30)) (b : Bool)
    (h0 : (0 : Fin 25) ∈ familyP U) (hne : U.Nonempty)
    (d : ℚ)
    (hd : d = 31847954746 / 146991 ∨
      ((¬ ((familyP U).card = 16 ∧ U.card = 2) ∧ ((familyP U).card, U.card, (U ∩ markS).card) ≠ (12, 3, 3)) ∧
       d ≤ 1013125984900 / 4449809)) :
    let v : Fin 25 → ℚ := fun p => 205 * U.card - 1000 * (U.filter fun j => ¬ okP p j).card + (if p ∈ familyP U then 350 else 0)
    let bonus : ℚ := (199000 * (v 0)^2 + 99500 * (v 1)^2) / (∑ p, (v p)^2)
    let cost : ℚ := 1000000 / ((familyP U).card : ℚ) - (if b then 0 else (adjustN (familyP U).card U.card (U ∩ markS).card : ℚ))
    d ≤ cost + 48118 * ((markS \ U).card : ℚ) + bonus := by
  intro v bonus cost
  set h := (familyP U).card
  set w := U.card
  set t := (U ∩ markS).card
  have hh_pos : 1 ≤ h := Finset.card_pos.mpr ⟨0, h0⟩
  have hh_le20 : h ≤ 20 := by
    rcases hne with ⟨j0, hj0⟩
    have hsub : familyP U ⊆ Finset.univ.filter (fun p : Fin 25 => okP p j0) := by
      intro p hp; simp only [familyP, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp j0 hj0
    have hle := Finset.card_le_card hsub
    rw [line_ok_card j0] at hle; exact hle
  have ht_le5 : t ≤ 5 := by
    calc t = (U ∩ markS).card := rfl
      _ ≤ markS.card := Finset.card_le_card Finset.inter_subset_right
      _ = 5 := card_markS
  have hsdiff : (markS \ U).card = 5 - t := by
    have h1 := Finset.card_sdiff_add_card_inter markS U
    rw [Finset.inter_comm, card_markS] at h1
    omega
  have hcost_ge : 1000000 / (h : ℚ) - (adjustN h w t : ℚ) ≤ cost := by
    simp only [cost]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, h, w, t, le_refl]
    · simp only [↓reduceIte, sub_zero, h, w, t]
      have : (0 : ℚ) ≤ (adjustN (familyP U).card U.card (U ∩ markS).card : ℚ) := Nat.cast_nonneg _
      linarith
  have hbonus_nonneg : 0 ≤ bonus := by
    apply div_nonneg
    · positivity
    · exact Finset.sum_nonneg fun p _ => sq_nonneg _
  have hd_le_hi : d ≤ 1013125984900 / 4449809 := by
    rcases hd with rfl | ⟨_, hle⟩
    · norm_num
    · exact hle
  have hh_qpos : (0 : ℚ) < (h : ℚ) := by exact_mod_cast hh_pos
  have hbase_done : (1013125984900 / 4449809 : ℚ) ≤ 1000000 / (h : ℚ) - (adjustN h w t : ℚ) + 48118 * ((5 - t : ℕ) : ℚ) →
      d ≤ cost + 48118 * ((markS \ U).card : ℚ) + bonus := by
    intro hle; rw [hsdiff]; linarith
  by_cases ht2 : t < 2
  · apply hbase_done
    have hadj : (adjustN h w t : ℚ) ≤ 8367 := by exact_mod_cast adjustN_le h w t
    have h1 : (50000 : ℚ) ≤ 1000000 / (h : ℚ) := by
      rw [le_div_iff₀ hh_qpos]; have : (h : ℚ) ≤ 20 := by exact_mod_cast hh_le20
      linarith
    have h5t : (4 : ℚ) ≤ ((5 - t : ℕ) : ℚ) := by
      have : 4 ≤ 5 - t := by omega
      exact_mod_cast this
    linarith
  · push_neg at ht2
    by_cases hh_lt : h < minH t
    · apply hbase_done
      have hh_le9 : h ≤ 9 := by unfold minH at hh_lt; split_ifs at hh_lt <;> omega
      have hadj : (adjustN h w t : ℚ) ≤ 4468 := by exact_mod_cast adjustN_le_of_le9 h w t hh_le9
      have ht_cases : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
      rcases ht_cases with ht | ht | ht | ht
      · have hh9 : (h : ℚ) ≤ 9 := by exact_mod_cast hh_le9
        have h1 : (1000000 / 9 : ℚ) ≤ 1000000 / (h : ℚ) := by
          rw [div_le_div_iff₀ (by norm_num) hh_qpos]; linarith
        have h5t : ((5 - t : ℕ) : ℚ) = 3 := by rw [ht]; norm_num
        rw [h5t]; linarith
      · have hh6 : h ≤ 6 := by rw [ht] at hh_lt; unfold minH at hh_lt; split_ifs at hh_lt <;> omega
        have hh6q : (h : ℚ) ≤ 6 := by exact_mod_cast hh6
        have h1 : (1000000 / 6 : ℚ) ≤ 1000000 / (h : ℚ) := by
          rw [div_le_div_iff₀ (by norm_num) hh_qpos]; linarith
        have h5t : ((5 - t : ℕ) : ℚ) = 2 := by rw [ht]; norm_num
        rw [h5t]; linarith
      · have hh5 : h ≤ 5 := by rw [ht] at hh_lt; unfold minH at hh_lt; split_ifs at hh_lt <;> omega
        have hh5q : (h : ℚ) ≤ 5 := by exact_mod_cast hh5
        have h1 : (1000000 / 5 : ℚ) ≤ 1000000 / (h : ℚ) := by
          rw [div_le_div_iff₀ (by norm_num) hh_qpos]; linarith
        have h5t : ((5 - t : ℕ) : ℚ) = 1 := by rw [ht]; norm_num
        rw [h5t]; linarith
      · have hh4 : h ≤ 4 := by rw [ht] at hh_lt; unfold minH at hh_lt; split_ifs at hh_lt <;> omega
        have hh4q : (h : ℚ) ≤ 4 := by exact_mod_cast hh4
        have h1 : (1000000 / 4 : ℚ) ≤ 1000000 / (h : ℚ) := by
          rw [div_le_div_iff₀ (by norm_num) hh_qpos]; linarith
        have h5t : ((5 - t : ℕ) : ℚ) = 0 := by rw [ht]; norm_num
        rw [h5t]; linarith
    · push_neg at hh_lt
      have h0all : ∀ j ∈ U, okP 0 j := (Finset.mem_filter.mp h0).2
      have htriple : (h, w, t) ∈ typesL := classify_triple U h0 ht2 hh_lt
      have hv0_eq : v 0 = 205 * (w : ℚ) + 350 := by
        have hf0 : (U.filter fun j => ¬ okP 0 j) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
          exact fun hj => h0all j hj
        simp only [v, hf0, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, h0, ↓reduceIte, w]
      have hv1_eq : v 1 = 205 * (w : ℚ) - 1000 * (t : ℚ) := by
        have hf1 : (U.filter fun j => ¬ okP 1 j) = U ∩ markS := by
          ext j; simp only [Finset.mem_filter, Finset.mem_inter]
          constructor
          · rintro ⟨hjU, h1⟩; exact ⟨hjU, (pt1_iff_mark j (h0all j hjU)).mp h1⟩
          · rintro ⟨hjU, hjM⟩; exact ⟨hjU, (pt1_iff_mark j (h0all j hjU)).mpr hjM⟩
        have h1not : (1 : Fin 25) ∉ familyP U := by
          intro h1in
          have hneM : (U ∩ markS).Nonempty := Finset.card_pos.mp (by omega)
          rcases hneM with ⟨j, hj⟩
          have hjU : j ∈ U := (Finset.mem_inter.mp hj).1
          have hjM : j ∈ markS := (Finset.mem_inter.mp hj).2
          exact (pt1_iff_mark j (h0all j hjU)).mpr hjM ((Finset.mem_filter.mp h1in).2 j hjU)
        simp only [v, hf1, h1not, ↓reduceIte, add_zero, w, t]
      have hss_pos : (0 : ℚ) < ∑ p : Fin 25, (v p) ^ 2 := by
        have hge : (v 0) ^ 2 ≤ ∑ p : Fin 25, (v p) ^ 2 :=
          Finset.single_le_sum (fun p _ => sq_nonneg (v p)) (Finset.mem_univ 0)
        have hv0p : (0 : ℚ) < v 0 := by rw [hv0_eq]; positivity
        have : 0 < (v 0) ^ 2 := sq_pos_of_pos hv0p
        linarith
      have hss_ub : (∑ p : Fin 25, (v p) ^ 2) ≤ sumSqUb (h : ℚ) (w : ℚ) := sum_v_sq_le U
      have hnum := triple_numeric_bound h w t d htriple hd
      have hbon_ge : (199000 * (205 * (w : ℚ) + 350) ^ 2 + 99500 * (205 * (w : ℚ) - 1000 * (t : ℚ)) ^ 2) /
          sumSqUb (h : ℚ) (w : ℚ) ≤ bonus := by
        simp only [bonus, hv0_eq, hv1_eq]
        exact div_le_div_of_nonneg_left (by positivity) hss_pos hss_ub
      rw [hsdiff]
      linarith

end AG25_2f12

theorem OG.S7325d067257c2b5acde4806f34b9eaf6 : let rows : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]; let ok (p : Fin 25) (j : Fin 30) := (rows.getD p.val 0).testBit j.val = false; let family (U : Finset (Fin 30)) := Finset.univ.filter fun i : Fin 25 => ∀ j ∈ U, ok i j; let mark : Finset (Fin 30) := {1,6,11,16,21}; let adjust (h w t : ℕ) : ℕ := if h = 13 then 779 else if h = 11 then 251 else if h = 10 ∧ w = 4 ∧ t ≤ 2 then 8367 else if h = 9 then (if t ≤ 2 then 3287 else 1748) else if h ≤ 8 then 4468 else 0; let cost (U : Finset (Fin 30)) (b : Bool) : ℚ := 1000000 / ((family U).card : ℚ) - (if b then 0 else (adjust (family U).card U.card (U ∩ mark).card : ℚ)); let good (U : Finset (Fin 30)) (b : Bool) : Prop := 0 ∈ family U ∧ U.Nonempty ∧ (b = true → (family U).card = 13 ∧ U.card = 3 ∧ ((family U).filter fun p => ¬ ok p 25).card ≤ 3); let regular (U : Finset (Fin 30)) : Prop := ¬ ((family U).card = 16 ∧ U.card = 2) ∧ ((family U).card, U.card, (U ∩ mark).card) ≠ (12,3,3); let v (U : Finset (Fin 30)) (p : Fin 25) : ℚ := 205 * U.card - 1000 * (U.filter fun j => ¬ ok p j).card + (if p ∈ family U then 350 else 0); let bonus (f : Fin 25 → ℚ) : ℚ := (199000 * (f 0)^2 + 99500 * (f 1)^2) / (∑ p, (f p)^2); ∀ (U : Finset (Fin 30)) (b : Bool), good U b → ∀ d : ℚ, (d = 31847954746 / 146991 ∨ (regular U ∧ d ≤ 1013125984900 / 4449809)) → d ≤ cost U b + 48118 * ((mark \ U).card : ℚ) + bonus (v U) := by
  dsimp only
  intro U b hgood d hd
  exact AG25_2f12.main_theorem U b hgood.1 hgood.2.1 d hd
