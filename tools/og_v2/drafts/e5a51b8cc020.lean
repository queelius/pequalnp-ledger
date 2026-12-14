import Mathlib

namespace AG25_e5a5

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

def adjustP (h w t : ℕ) : ℕ :=
  if h = 13 then 779
  else if h = 11 then 251
  else if h = 10 ∧ w = 4 ∧ t ≤ 2 then 8367
  else if h = 9 then (if t ≤ 2 then 3287 else 1748)
  else if h ≤ 8 then 4468
  else 0

def costP (U : Finset (Fin 30)) (b : Bool) : ℚ :=
  1000000 / ((familyP U).card : ℚ) -
    (if b then 0 else (adjustP (familyP U).card U.card (U ∩ markS).card : ℚ))

def goodP (U : Finset (Fin 30)) (b : Bool) : Prop :=
  0 ∈ familyP U ∧ U.Nonempty ∧
    (b = true → (familyP U).card = 13 ∧ U.card = 3 ∧
      ((familyP U).filter fun p => ¬ okP p 25).card ≤ 3)

def regularP (U : Finset (Fin 30)) : Prop :=
  ¬ ((familyP U).card = 16 ∧ U.card = 2) ∧
    ((familyP U).card, U.card, (U ∩ markS).card) ≠ (12, 3, 3)

def vP (U : Finset (Fin 30)) (p : Fin 25) : ℚ :=
  205 * U.card - 1000 * (U.filter fun j => ¬ okP p j).card +
    (if p ∈ familyP U then 350 else 0)

def bonusP (f : Fin 25 → ℚ) : ℚ :=
  (199000 * (f 0)^2 + 99500 * (f 1)^2) / (∑ p, (f p)^2)

-- Types for t ∈ {2, 3}
def types23 : List (ℕ × ℕ × ℕ) :=
  [(10,4,2),(10,5,2),(11,4,2),(12,3,2),(13,3,2),(16,2,2),
   (7,5,3),(7,6,3),(7,7,3),(8,5,3),(8,6,3),(9,4,3),(9,5,3),
   (10,4,3),(12,3,3)]

-- Stab(0, 1) in AGL(2, 5): order 20, acts 2-transitively on markS and fixes point 0, point 1, line 25
def aVal (a : Fin 4) : ℕ := a.val + 1

def aInvVal (a : Fin 4) : ℕ :=
  match a.val with
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | _ => 4

def pMap (a : Fin 4) (c : Fin 5) (p : Fin 25) : Fin 25 :=
  ⟨5 * ((aVal a * (p.val / 5)) % 5) + ((c.val * (p.val / 5) + p.val % 5) % 5), by omega⟩

def pInv (a : Fin 4) (c : Fin 5) (p : Fin 25) : Fin 25 :=
  let x' := (aInvVal a * (p.val / 5)) % 5
  let y' := (p.val % 5 + 5 * c.val - c.val * x') % 5
  ⟨5 * x' + y', by omega⟩

def lMap (a : Fin 4) (c : Fin 5) (j : Fin 30) : Fin 30 :=
  if j.val < 25 then
    ⟨5 * (((j.val / 5 + c.val) * aInvVal a) % 5) + j.val % 5, by omega⟩
  else
    ⟨25 + (aVal a * (j.val - 25)) % 5, by omega⟩

def lInv (a : Fin 4) (c : Fin 5) (j : Fin 30) : Fin 30 :=
  if j.val < 25 then
    ⟨5 * ((aVal a * (j.val / 5) + 5 - c.val) % 5) + j.val % 5, by omega⟩
  else
    ⟨25 + (aInvVal a * (j.val - 25)) % 5, by omega⟩

lemma pMap_left_inv : ∀ a c p, pInv a c (pMap a c p) = p := by decide
lemma pMap_right_inv : ∀ a c p, pMap a c (pInv a c p) = p := by decide
lemma lMap_left_inv : ∀ a c j, lInv a c (lMap a c j) = j := by decide
lemma lMap_right_inv : ∀ a c j, lMap a c (lInv a c j) = j := by decide
lemma okP_map : ∀ a c p j, okP (pMap a c p) (lMap a c j) ↔ okP p j := by decide +kernel
lemma pMap_zero : ∀ a c, pMap a c 0 = 0 := by decide
lemma lMap_mark : ∀ a c j, lMap a c j ∈ markS ↔ j ∈ markS := by decide
lemma lMap_25 : ∀ a c, lMap a c 25 = 25 := by decide

lemma mark_orbit_16 : ∀ m1 m2 : Fin 30, m1 ∈ markS → m2 ∈ markS → m1 ≠ m2 →
    ∃ a c, lMap a c m1 = 1 ∧ lMap a c m2 = 6 := by decide

lemma mark_orbit_1621 : ∀ m1 m2 : Fin 30, m1 ∈ markS → m2 ∈ markS → m1 ≠ m2 →
    ∃ a c, lMap a c m1 = 16 ∧ lMap a c m2 = 21 := by decide

def pEquiv (a : Fin 4) (c : Fin 5) : Equiv.Perm (Fin 25) where
  toFun := pMap a c
  invFun := pInv a c
  left_inv := pMap_left_inv a c
  right_inv := pMap_right_inv a c

def lEquiv (a : Fin 4) (c : Fin 5) : Equiv.Perm (Fin 30) where
  toFun := lMap a c
  invFun := lInv a c
  left_inv := lMap_left_inv a c
  right_inv := lMap_right_inv a c

lemma familyP_map (a : Fin 4) (c : Fin 5) (U : Finset (Fin 30)) :
    familyP (U.image (lMap a c)) = (familyP U).image (pMap a c) := by
  ext p
  simp only [familyP, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hp
    refine ⟨pInv a c p, ?_, pMap_right_inv a c p⟩
    intro j hj
    have h1 := hp (lMap a c j) ⟨j, hj, rfl⟩
    rw [← pMap_right_inv a c p, okP_map] at h1
    exact h1
  · rintro ⟨q, hq, rfl⟩ k ⟨j, hj, rfl⟩
    rw [okP_map]
    exact hq j hj

lemma card_familyP_map (a : Fin 4) (c : Fin 5) (U : Finset (Fin 30)) :
    (familyP (U.image (lMap a c))).card = (familyP U).card := by
  rw [familyP_map, Finset.card_image_of_injective _ (pEquiv a c).injective]

lemma card_image_lMap (a : Fin 4) (c : Fin 5) (U : Finset (Fin 30)) :
    (U.image (lMap a c)).card = U.card :=
  Finset.card_image_of_injective _ (lEquiv a c).injective

lemma inter_mark_map (a : Fin 4) (c : Fin 5) (U : Finset (Fin 30)) :
    (U.image (lMap a c)) ∩ markS = (U ∩ markS).image (lMap a c) := by
  ext j
  simp only [Finset.mem_inter, Finset.mem_image]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, hm⟩
    exact ⟨k, ⟨hk, (lMap_mark a c k).mp hm⟩, rfl⟩
  · rintro ⟨k, ⟨hk, hm⟩, rfl⟩
    exact ⟨⟨k, hk, rfl⟩, (lMap_mark a c k).mpr hm⟩

lemma zero_mem_familyP_map (a : Fin 4) (c : Fin 5) (U : Finset (Fin 30))
    (h0 : 0 ∈ familyP U) : 0 ∈ familyP (U.image (lMap a c)) := by
  rw [familyP_map]
  exact Finset.mem_image.mpr ⟨0, h0, pMap_zero a c⟩

lemma card_bad25_map (a : Fin 4) (c : Fin 5) (U : Finset (Fin 30)) :
    ((familyP (U.image (lMap a c))).filter fun p => ¬ okP p 25).card =
    ((familyP U).filter fun p => ¬ okP p 25).card := by
  rw [familyP_map]
  have h : ((familyP U).image (pMap a c)).filter (fun p => ¬ okP p 25) =
      ((familyP U).filter (fun p => ¬ okP p 25)).image (pMap a c) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, h25⟩
      refine ⟨q, ⟨hq, ?_⟩, rfl⟩
      rw [← lMap_25 a c, okP_map] at h25
      exact h25
    · rintro ⟨q, ⟨hq, h25⟩, rfl⟩
      refine ⟨⟨q, hq, rfl⟩, ?_⟩
      rw [← lMap_25 a c, okP_map]
      exact h25
  rw [h, Finset.card_image_of_injective _ (pEquiv a c).injective]

lemma sum_b_sq_map (a : Fin 4) (c : Fin 5) (U : Finset (Fin 30)) :
    (∑ p : Fin 25, ((U.image (lMap a c)).filter fun j => ¬ okP p j).card ^ 2) =
    ∑ p : Fin 25, (U.filter fun j => ¬ okP p j).card ^ 2 := by
  rw [← Equiv.sum_comp (pEquiv a c)]
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only [pEquiv, Equiv.coe_fn_mk]
  have h : (U.image (lMap a c)).filter (fun j => ¬ okP (pMap a c p) j) =
      (U.filter (fun j => ¬ okP p j)).image (lMap a c) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hnok⟩
      exact ⟨j, ⟨hj, by rwa [okP_map] at hnok⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hnok⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, by rwa [okP_map]⟩
  rw [h, Finset.card_image_of_injective _ (lEquiv a c).injective]

-- Fast popcount + orbit-reduced DFS classifier (only 1,725 + 3,133 = 4,858 nodes total!)
def pop5 : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2 | 6 => 2 | 7 => 3
  | 8 => 1 | 9 => 2 | 10 => 2 | 11 => 3 | 12 => 2 | 13 => 3 | 14 => 3 | 15 => 4
  | 16 => 1 | 17 => 2 | 18 => 2 | 19 => 3 | 20 => 2 | 21 => 3 | 22 => 3 | 23 => 4
  | 24 => 2 | 25 => 3 | 26 => 3 | 27 => 4 | 28 => 3 | 29 => 4 | 30 => 4 | 31 => 5
  | _ => 0

def pop25 (n : ℕ) : ℕ :=
  pop5 (n &&& 31) + pop5 ((n >>> 5) &&& 31) + pop5 ((n >>> 10) &&& 31) +
  pop5 ((n >>> 15) &&& 31) + pop5 ((n >>> 20) &&& 31)

lemma pop5_eq_card : ∀ n : Fin 32,
    pop5 n.val = (Finset.univ.filter (fun k : Fin 5 => n.val.testBit k.val = true)).card := by
  decide

lemma pop5_shift (n s : ℕ) :
    pop5 ((n >>> s) &&& 31) =
      (Finset.univ.filter (fun k : Fin 5 => n.testBit (s + k.val) = true)).card := by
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
  have hpart : (Finset.univ.filter (fun i : Fin 25 => n.testBit i.val = true)) =
      Finset.univ.biUnion f := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, f]
    constructor
    · intro hi; exact ⟨⟨i.val / 5, by have := i.isLt; omega⟩, rfl, hi⟩
    · rintro ⟨_, _, hi⟩; exact hi
  rw [hpart, Finset.card_biUnion]
  · rw [Fin.sum_univ_five]
    have hblock : ∀ b : Fin 5, (f b).card =
        (Finset.univ.filter (fun k : Fin 5 => n.testBit (5 * b.val + k.val) = true)).card := by
      intro b
      refine Finset.card_bij (fun i _ => ⟨i.val % 5, by omega⟩) ?_ ?_ ?_
      · intro i hi; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [show 5 * b.val + i.val % 5 = i.val by omega]; exact hi.2
      · intro i1 h1 i2 h2 heq; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have := congrArg Fin.val heq; simp only [Fin.val_mk] at this; apply Fin.ext; omega
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨⟨5 * b.val + k.val, by have := b.isLt; have := k.isLt; omega⟩, ?_, ?_⟩
        · simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by have := k.isLt; omega, hk⟩
        · apply Fin.ext; simp only [Fin.val_mk]; have := k.isLt; omega
    simp only [hblock]; rfl
  · intro b1 _ b2 _ hne
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (Fin.ext (by omega))

def other_pairs : List (ℕ × ℕ) :=
  [(2, 29224827), (3, 24895223), (4, 16236015), (7, 31407867), (8, 29293047),
   (9, 25032655), (12, 32241147), (13, 30928855), (14, 29319087), (17, 16703451),
   (18, 32358327), (19, 31193967), (22, 24640443), (23, 16742263), (24, 32435951),
   (26, 33553439), (27, 33522687), (28, 32538623), (29, 1048575)]

def dfsOther (t mh : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], curPts, u =>
      let h := pop25 curPts
      if h < mh then true else types23.any (· == (h, u, t))
  | (_, rm) :: rest, curPts, u =>
      if pop25 curPts < mh then true
      else dfsOther t mh rest (curPts &&& rm) (u + 1) && dfsOther t mh rest curPts u

-- Only 1,725 nodes and 3,133 nodes!
theorem dfs2_verified : dfsOther 2 10 other_pairs (31389629 &&& 31973245) 2 = true := by
  decide +kernel

theorem dfs3_verified : dfsOther 3 7 other_pairs (31389629 &&& 31973245 &&& 16644861) 3 = true := by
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
    ((familyP (V_acc ∪ V_rem)).card, (V_acc ∪ V_rem).card, t) ∈ types23 := by
  intro rem
  induction rem with
  | nil =>
    intro curPts u V_acc V_rem h _ _ hcur hu _ hrem
    have hVrem : V_rem = ∅ := by
      ext k; simp only [Finset.notMem_empty, iff_false]
      intro hk; exact absurd (hrem k hk) (by simp)
    subst hVrem; simp only [Finset.union_empty]
    have hpop : pop25 curPts = (familyP V_acc).card := by
      rw [pop25_eq_card]; apply congrArg Finset.card; ext i
      simp only [familyP, Finset.mem_filter, Finset.mem_univ, true_and, hcur i, decide_eq_true_eq]
    simp only [dfsOther, hpop, hu] at h
    split_ifs at h with hlt
    · left; exact hlt
    · right
      rw [List.any_eq_true] at h
      rcases h with ⟨x, hx, hbeq⟩
      rw [beq_iff_eq] at hbeq; subst hbeq; exact hx
  | cons hd rest ih =>
    rcases hd with ⟨j, rm⟩
    intro curPts u V_acc V_rem h hnodup hprops hcur hu hdisj hrem
    simp only [dfsOther] at h
    split_ifs at h with hlt
    · left
      have hsub : familyP (V_acc ∪ V_rem) ⊆ Finset.univ.filter (fun i : Fin 25 => curPts.testBit i.val = true) := by
        intro i hi
        simp only [familyP, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [hcur i, decide_eq_true_iff]
        intro k hk; exact hi k (Finset.mem_union_left _ hk)
      calc (familyP (V_acc ∪ V_rem)).card
          ≤ (Finset.univ.filter (fun i : Fin 25 => curPts.testBit i.val = true)).card := Finset.card_le_card hsub
        _ = pop25 curPts := (pop25_eq_card curPts).symm
        _ < mh := hlt
    · rw [Bool.and_eq_true] at h
      have hhd := hprops (j, rm) (by simp)
      rcases hhd with ⟨hjlt, hrm⟩
      let jF : Fin 30 := ⟨j, hjlt⟩
      have hrest_props : ∀ p ∈ rest, ∃ h : p.1 < 30, ∀ i : Fin 25, p.2.testBit i.val = decide (okP i ⟨p.1, h⟩) :=
        fun p hp => hprops p (List.mem_cons_of_mem _ hp)
      have hnodup' : j ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by
        simpa [List.map_cons, List.nodup_cons] using hnodup
      by_cases hjmem : jF ∈ V_rem
      · have hjnotacc : jF ∉ V_acc := fun hmem => hdisj jF hmem (by simp [jF])
        have hcur' : ∀ i : Fin 25, (curPts &&& rm).testBit i.val = decide (∀ k ∈ insert jF V_acc, okP i k) := by
          intro i
          rw [Nat.testBit_and, hcur i, hrm i]
          by_cases h1 : okP i jF <;> by_cases h2 : ∀ k ∈ V_acc, okP i k <;> simp [h1, h2]
        have hu' : u + 1 = (insert jF V_acc).card := by rw [Finset.card_insert_of_notMem hjnotacc, hu]
        have hdisj' : ∀ k ∈ insert jF V_acc, k.val ∉ rest.map Prod.fst := by
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact hnodup'.1
          · intro hm; exact hdisj k hk' (List.mem_cons_of_mem _ hm)
        have hrem' : ∀ k ∈ V_rem.erase jF, k.val ∈ rest.map Prod.fst := by
          intro k hk
          rcases Finset.mem_erase.mp hk with ⟨hkne, hkmem⟩
          have hmem := hrem k hkmem
          simp only [List.map_cons, List.mem_cons] at hmem
          rcases hmem with heq | hrest
          · exact absurd (Fin.ext heq) hkne
          · exact hrest
        have hunion : insert jF V_acc ∪ V_rem.erase jF = V_acc ∪ V_rem := by
          ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hk : k = jF
          · subst hk; simp [hjmem]
          · simp [hk]
        have hres := ih (curPts &&& rm) (u + 1) (insert jF V_acc) (V_rem.erase jF)
          h.1 hnodup'.2 hrest_props hcur' hu' hdisj' hrem'
        rwa [hunion] at hres
      · have hdisj' : ∀ k ∈ V_acc, k.val ∉ rest.map Prod.fst :=
          fun k hk hm => hdisj k hk (List.mem_cons_of_mem _ hm)
        have hrem' : ∀ k ∈ V_rem, k.val ∈ rest.map Prod.fst := by
          intro k hk
          have hmem := hrem k hk
          simp only [List.map_cons, List.mem_cons] at hmem
          rcases hmem with heq | hrest
          · exact absurd (Fin.ext heq ▸ hk) hjmem
          · exact hrest
        exact ih curPts u V_acc V_rem h.2 hnodup'.2 hrest_props hcur hu hdisj' hrem'

lemma other_nodup : (other_pairs.map Prod.fst).Nodup := by decide
lemma other_props : ∀ p ∈ other_pairs, ∃ h : p.1 < 30, ∀ i : Fin 25, p.2.testBit i.val = decide (okP i ⟨p.1, h⟩) := by decide
lemma mark_not_other : ∀ k : Fin 30, k ∈ markS → k.val ∉ other_pairs.map Prod.fst := by decide
lemma other_covers : ∀ k : Fin 30, okP 0 k → k ∉ markS → k.val ∈ other_pairs.map Prod.fst := by decide
lemma rep2_testBit : ∀ i : Fin 25, (31389629 &&& 31973245 : ℕ).testBit i.val = decide (∀ k ∈ ({1, 6} : Finset (Fin 30)), okP i k) := by decide
lemma rep3_testBit : ∀ i : Fin 25, (31389629 &&& 31973245 &&& 16644861 : ℕ).testBit i.val = decide (∀ k ∈ ({1, 6, 11} : Finset (Fin 30)), okP i k) := by decide

lemma classify_t2 (U : Finset (Fin 30)) (h0 : 0 ∈ familyP U) (ht : (U ∩ markS).card = 2) :
    (familyP U).card < 10 ∨ ((familyP U).card, U.card, 2) ∈ types23 := by
  rcases Finset.card_eq_two.mp ht with ⟨m1, m2, hne, heq⟩
  have hm1 : m1 ∈ markS := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self m1 {m2})).2
  have hm2 : m2 ∈ markS := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m2))).2
  rcases mark_orbit_16 m1 m2 hm1 hm2 hne with ⟨a, c, h1, h2⟩
  let U' := U.image (lMap a c)
  have hUM' : U' ∩ markS = {1, 6} := by
    rw [inter_mark_map, heq, Finset.image_insert, Finset.image_singleton, h1, h2]
  have h0' : 0 ∈ familyP U' := zero_mem_familyP_map a c U h0
  have h0all : ∀ j ∈ U', okP 0 j := (Finset.mem_filter.mp h0').2
  let UO := U' \ markS
  have hunion : ({1, 6} : Finset (Fin 30)) ∪ UO = U' := by
    rw [← hUM']
    ext k; simp only [UO, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hk : k ∈ markS <;> simp [hk]
  have hUO_mem : ∀ k ∈ UO, k.val ∈ other_pairs.map Prod.fst := by
    intro k hk; rcases Finset.mem_sdiff.mp hk with ⟨hkU, hkNM⟩
    exact other_covers k (h0all k hkU) hkNM
  have hrep_not : ∀ k ∈ ({1, 6} : Finset (Fin 30)), k.val ∉ other_pairs.map Prod.fst := by
    intro k hk; exact mark_not_other k (by rw [← hUM'] at hk; exact (Finset.mem_inter.mp hk).2)
  have hres := dfsOther_sound 2 10 other_pairs (31389629 &&& 31973245) 2 {1, 6} UO
    dfs2_verified other_nodup other_props rep2_testBit (by decide) hrep_not hUO_mem
  rw [hunion, card_familyP_map, card_image_lMap] at hres
  exact hres

lemma classify_t3 (U : Finset (Fin 30)) (h0 : 0 ∈ familyP U) (ht : (U ∩ markS).card = 3) :
    (familyP U).card < 7 ∨ ((familyP U).card, U.card, 3) ∈ types23 := by
  have hcomp_card : (markS \ (U ∩ markS)).card = 2 := by
    have hsub : U ∩ markS ⊆ markS := Finset.inter_subset_right
    have h5 : markS.card = 5 := by decide
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, h5, ht]
  rcases Finset.card_eq_two.mp hcomp_card with ⟨m1, m2, hne, heq⟩
  have hm1 : m1 ∈ markS := (Finset.mem_sdiff.mp (heq ▸ Finset.mem_insert_self m1 {m2})).1
  have hm2 : m2 ∈ markS := (Finset.mem_sdiff.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m2))).1
  rcases mark_orbit_1621 m1 m2 hm1 hm2 hne with ⟨a, c, h1, h2⟩
  let U' := U.image (lMap a c)
  have hUM' : U' ∩ markS = {1, 6, 11} := by
    rw [inter_mark_map]
    ext k
    constructor
    · rintro hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      have hjm : j ∈ markS := (Finset.mem_inter.mp hj).2
      have hjne1 : j ≠ m1 := by
        intro he; subst he
        exact (Finset.mem_sdiff.mp (heq ▸ Finset.mem_insert_self j {m2})).2 hj
      have hjne2 : j ≠ m2 := by
        intro he; subst he
        exact (Finset.mem_sdiff.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j))).2 hj
      have hk_in : lMap a c j ∈ markS := (lMap_mark a c j).mpr hjm
      have hkne16 : lMap a c j ≠ 16 := fun h => hjne1 ((lEquiv a c).injective (h.trans h1.symm))
      have hkne21 : lMap a c j ≠ 21 := fun h => hjne2 ((lEquiv a c).injective (h.trans h2.symm))
      revert hk_in hkne16 hkne21; generalize lMap a c j = x; revert x; decide
    · intro hk
      have hkm : k ∈ markS := by revert hk; revert k; decide
      have hkne16 : k ≠ 16 := by revert hk; revert k; decide
      have hkne21 : k ≠ 21 := by revert hk; revert k; decide
      let j := lInv a c k
      have hjk : lMap a c j = k := lMap_right_inv a c k
      have hjm : j ∈ markS := (lMap_mark a c j).mp (hjk.symm ▸ hkm)
      have hjne1 : j ≠ m1 := fun h => hkne16 (by rw [← hjk, h, h1])
      have hjne2 : j ≠ m2 := fun h => hkne21 (by rw [← hjk, h, h2])
      have hj_in : j ∈ U ∩ markS := by
        by_contra hnot
        have hsd : j ∈ markS \ (U ∩ markS) := Finset.mem_sdiff.mpr ⟨hjm, hnot⟩
        rw [heq] at hsd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsd
        rcases hsd with rfl | rfl
        · exact hjne1 rfl
        · exact hjne2 rfl
      exact Finset.mem_image.mpr ⟨j, hj_in, hjk⟩
  have h0' : 0 ∈ familyP U' := zero_mem_familyP_map a c U h0
  have h0all : ∀ j ∈ U', okP 0 j := (Finset.mem_filter.mp h0').2
  let UO := U' \ markS
  have hunion : ({1, 6, 11} : Finset (Fin 30)) ∪ UO = U' := by
    rw [← hUM']
    ext k; simp only [UO, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hk : k ∈ markS <;> simp [hk]
  have hUO_mem : ∀ k ∈ UO, k.val ∈ other_pairs.map Prod.fst := by
    intro k hk; rcases Finset.mem_sdiff.mp hk with ⟨hkU, hkNM⟩
    exact other_covers k (h0all k hkU) hkNM
  have hrep_not : ∀ k ∈ ({1, 6, 11} : Finset (Fin 30)), k.val ∉ other_pairs.map Prod.fst := by
    intro k hk; exact mark_not_other k (by rw [← hUM'] at hk; exact (Finset.mem_inter.mp hk).2)
  have hres := dfsOther_sound 3 7 other_pairs (31389629 &&& 31973245 &&& 16644861) 3 {1, 6, 11} UO
    dfs3_verified other_nodup other_props rep3_testBit (by decide) hrep_not hUO_mem
  rw [hunion, card_familyP_map, card_image_lMap] at hres
  exact hres

-- Basic incidence lemmas
lemma line_bad_card : ∀ j : Fin 30, (Finset.univ.filter fun p : Fin 25 => ¬ okP p j).card = 5 := by decide
lemma line_inter_bad_le : ∀ j1 j2 : Fin 30, j1 ≠ j2 →
    (Finset.univ.filter fun p : Fin 25 => ¬ okP p j1 ∧ ¬ okP p j2).card ≤ 1 := by decide +kernel
lemma pt1_iff_mark : ∀ j : Fin 30, okP 0 j → (¬ okP 1 j ↔ j ∈ markS) := by decide
lemma card_markS : markS.card = 5 := by decide
lemma fam_mark_sub_bad25 : ∀ p : Fin 25, (∀ j ∈ markS, okP p j) → ¬ okP p 25 := by decide
lemma fam_mark_card : (familyP markS).card = 4 := by decide
lemma fam_mark4_card : ∀ m : Fin 30, m ∈ markS → (familyP (markS.erase m)).card = 8 := by decide

-- Special exact lemmas via Stab(0, 1)
def bad3 (j : Fin 30) (p : Fin 25) : ℕ :=
  (if okP p 1 then 0 else 1) + (if okP p 6 then 0 else 1) + (if okP p j then 0 else 1)

lemma type1232_fast : ∀ j : Fin 30, okP 0 j → j ∉ markS →
    (Finset.univ.filter fun p : Fin 25 => okP p 1 ∧ okP p 6 ∧ okP p j).card = 12 →
    (∑ p : Fin 25, (bad3 j p) ^ 2) = 19 ∧
    (Finset.univ.filter fun p : Fin 25 => okP p 1 ∧ okP p 6 ∧ okP p j ∧ ¬ okP p 25).card ≤ 3 := by
  decide

lemma type1232_canonical (j : Fin 30) (hjok : okP 0 j) (hjNM : j ∉ markS)
    (hh : (familyP {1, 6, j}).card = 12) :
    (∑ p : Fin 25, (({1, 6, j} : Finset (Fin 30)).filter fun k => ¬ okP p k).card ^ 2) = 19 ∧
    ((familyP {1, 6, j}).filter fun p => ¬ okP p 25).card ≤ 3 := by
  have h16 : (1 : Fin 30) ≠ 6 := by decide
  have hj1 : j ≠ 1 := fun h => hjNM (by rw [h]; decide)
  have hj6 : j ≠ 6 := fun h => hjNM (by rw [h]; decide)
  have hfam_eq : familyP {1, 6, j} = Finset.univ.filter (fun p : Fin 25 => okP p 1 ∧ okP p 6 ∧ okP p j) := by
    ext p; simp only [familyP, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h; exact ⟨h 1 (Or.inl rfl), h 6 (Or.inr (Or.inl rfl)), h j (Or.inr (Or.inr rfl))⟩
    · rintro ⟨h1, h2, h3⟩ k (rfl | rfl | rfl) <;> assumption
  have hcnt : (Finset.univ.filter fun p : Fin 25 => okP p 1 ∧ okP p 6 ∧ okP p j).card = 12 := by
    rw [← hfam_eq, hh]
  have hres := type1232_fast j hjok hjNM hcnt
  constructor
  · rw [← hres.1]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [Finset.card_filter, Finset.sum_insert (by simp [h16, hj1.symm]),
        Finset.sum_insert (by simp [hj6.symm]), Finset.sum_singleton]
    unfold bad3
    by_cases h1 : okP p 1 <;> by_cases h2 : okP p 6 <;> by_cases h3 : okP p j <;> simp [h1, h2, h3]
  · have hfilt : (familyP {1, 6, j}).filter (fun p => ¬ okP p 25) =
        Finset.univ.filter (fun p : Fin 25 => okP p 1 ∧ okP p 6 ∧ okP p j ∧ ¬ okP p 25) := by
      rw [hfam_eq]; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hfilt]
    exact hres.2

lemma type1232_props (U : Finset (Fin 30)) (h0 : 0 ∈ familyP U)
    (hh : (familyP U).card = 12) (hw : U.card = 3) (ht : (U ∩ markS).card = 2) :
    (∑ p : Fin 25, (U.filter fun j => ¬ okP p j).card ^ 2) = 19 ∧
    ((familyP U).filter fun p => ¬ okP p 25).card ≤ 3 := by
  rcases Finset.card_eq_two.mp ht with ⟨m1, m2, hne, heq⟩
  have hm1 : m1 ∈ markS := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self m1 {m2})).2
  have hm2 : m2 ∈ markS := (Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m2))).2
  rcases mark_orbit_16 m1 m2 hm1 hm2 hne with ⟨a, c, h1, h2⟩
  let U' := U.image (lMap a c)
  have hUM' : U' ∩ markS = {1, 6} := by
    rw [inter_mark_map, heq, Finset.image_insert, Finset.image_singleton, h1, h2]
  have hsub : ({1, 6} : Finset (Fin 30)) ⊆ U' := hUM' ▸ Finset.inter_subset_left
  have hsdiff_card : (U' \ {1, 6}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    dsimp only [U']
    rw [card_image_lMap, hw]
    have : ({1, 6} : Finset (Fin 30)).card = 2 := by decide
    omega
  rcases Finset.card_eq_one.mp hsdiff_card with ⟨j, hj⟩
  have hjU' : j ∈ U' := (Finset.mem_sdiff.mp (hj ▸ Finset.mem_singleton_self j)).1
  have hjNM : j ∉ markS := by
    intro hjm
    have hj_in : j ∈ U' ∩ markS := Finset.mem_inter.mpr ⟨hjU', hjm⟩
    rw [hUM'] at hj_in
    exact (Finset.mem_sdiff.mp (hj ▸ Finset.mem_singleton_self j)).2 hj_in
  have hU'_eq : U' = {1, 6, j} := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hk
      by_cases h16 : k ∈ ({1, 6} : Finset (Fin 30))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h16; tauto
      · have hk' : k ∈ U' \ {1, 6} := Finset.mem_sdiff.mpr ⟨hk, h16⟩
        rw [hj, Finset.mem_singleton] at hk'; tauto
    · rintro (rfl | rfl | rfl)
      · exact hsub (by simp)
      · exact hsub (by simp)
      · exact hjU'
  have h0' : 0 ∈ familyP U' := zero_mem_familyP_map a c U h0
  have hjok : okP 0 j := (Finset.mem_filter.mp h0').2 j hjU'
  have hh' : (familyP {1, 6, j}).card = 12 := by
    rw [← hU'_eq]; dsimp only [U']; rw [card_familyP_map, hh]
  have hcan := type1232_canonical j hjok hjNM hh'
  rw [← sum_b_sq_map a c U, ← card_bad25_map a c U]
  change (∑ p : Fin 25, (U'.filter fun j => ¬ okP p j).card ^ 2) = 19 ∧
    ((familyP U').filter fun p => ¬ okP p 25).card ≤ 3
  rw [hU'_eq]
  exact hcan

lemma ov_zero_canonical : ∀ j : Fin 30, okP 0 j → j ∉ markS →
    (familyP {16, 21, j}).card = 13 →
    ((familyP {16, 21, j}).filter fun p => ¬ okP p 25).card ≤ 3 →
    (familyP {1, 6, 11, j}).card ≤ 9 ∧
    ∀ j2 : Fin 30, okP 0 j2 → j2 ∉ markS → j2 ≠ j → (familyP {1, 6, 11, j, j2}).card ≤ 8 := by
  decide +kernel

lemma ov_zero_of_1332 (U V : Finset (Fin 30))
    (h0U : 0 ∈ familyP U) (hgV : goodP V true)
    (htU : (U ∩ markS).card = 3) (htV : (V ∩ markS).card = 2)
    (hk : ((markS \ U) ∩ V).card = 2)
    (hUtype : ((familyP U).card = 10 ∧ U.card = 4) ∨ ((familyP U).card = 9 ∧ U.card = 5)) :
    (U ∩ V).card = 0 := by
  by_contra hne0
  have hpos : (U ∩ V).Nonempty := Finset.card_pos.mp (by omega)
  rcases hpos with ⟨x, hx⟩
  rcases Finset.mem_inter.mp hx with ⟨hxU, hxV⟩
  rcases Finset.card_eq_two.mp htV with ⟨m1, m2, hmne, hVm⟩
  have hm1 : m1 ∈ markS := (Finset.mem_inter.mp (hVm ▸ Finset.mem_insert_self m1 {m2})).2
  have hm2 : m2 ∈ markS := (Finset.mem_inter.mp (hVm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self m2))).2
  rcases mark_orbit_1621 m1 m2 hm1 hm2 hmne with ⟨a, c, h1, h2⟩
  let U' := U.image (lMap a c)
  let V' := V.image (lMap a c)
  have hVM' : V' ∩ markS = {16, 21} := by
    rw [inter_mark_map, hVm, Finset.image_insert, Finset.image_singleton, h1, h2]
  have hdisj_mark : Disjoint (U ∩ markS) (V ∩ markS) := by
    have hsub : (markS \ U) ∩ V ⊆ V ∩ markS := by
      intro k hk; simp only [Finset.mem_inter, Finset.mem_sdiff] at hk ⊢; exact ⟨hk.2, hk.1.1⟩
    have heq : (markS \ U) ∩ V = V ∩ markS := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [Finset.disjoint_left]
    intro k hkU hkV
    rw [← heq] at hkV
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hkV).1).2 (Finset.mem_inter.mp hkU).1
  have hUM' : U' ∩ markS = {1, 6, 11} := by
    have hdisj' : Disjoint (U' ∩ markS) {16, 21} := by
      rw [← hVM', inter_mark_map, inter_mark_map, Finset.disjoint_left]
      intro k hk1 hk2
      rcases Finset.mem_image.mp hk1 with ⟨j1, hj1, rfl⟩
      rcases Finset.mem_image.mp hk2 with ⟨j2, hj2, heq⟩
      have := (lEquiv a c).injective heq
      subst this
      exact Finset.disjoint_left.mp hdisj_mark hj1 hj2
    have hsub : U' ∩ markS ⊆ {1, 6, 11} := by
      intro k hk
      have hkm : k ∈ markS := (Finset.mem_inter.mp hk).2
      have hkne : k ∉ ({16, 21} : Finset (Fin 30)) := Finset.disjoint_left.mp hdisj' hk
      revert hkm hkne; revert k; decide
    have hcard : (U' ∩ markS).card = 3 := by
      rw [inter_mark_map, Finset.card_image_of_injective _ (lEquiv a c).injective, htU]
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
  rcases hgV with ⟨h0V, _, htrueV⟩
  rcases htrueV rfl with ⟨hhV, hwV, h25V⟩
  let j := lMap a c x
  have hjU' : j ∈ U' := Finset.mem_image.mpr ⟨x, hxU, rfl⟩
  have hjV' : j ∈ V' := Finset.mem_image.mpr ⟨x, hxV, rfl⟩
  have hjNM : j ∉ markS := by
    intro hjm
    have hj1 : j ∈ U' ∩ markS := Finset.mem_inter.mpr ⟨hjU', hjm⟩
    have hj2 : j ∈ V' ∩ markS := Finset.mem_inter.mpr ⟨hjV', hjm⟩
    rw [hUM'] at hj1; rw [hVM'] at hj2
    revert hj1 hj2; generalize j = k; revert k; decide
  have hV'_eq : V' = {16, 21, j} := by
    have hsub : ({16, 21, j} : Finset (Fin 30)) ⊆ V' := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · exact (Finset.mem_inter.mp (hVM' ▸ (by simp : (16 : Fin 30) ∈ ({16, 21} : Finset (Fin 30))))).1
      · exact (Finset.mem_inter.mp (hVM' ▸ (by simp : (21 : Fin 30) ∈ ({16, 21} : Finset (Fin 30))))).1
      · exact hjV'
    have hcard3 : ({16, 21, j} : Finset (Fin 30)).card = 3 := by
      have h1621 : (16 : Fin 30) ≠ 21 := by decide
      have hj16 : j ≠ 16 := fun h => hjNM (by rw [h]; decide)
      have hj21 : j ≠ 21 := fun h => hjNM (by rw [h]; decide)
      rw [Finset.card_insert_of_notMem (by simp [h1621, hj16.symm]),
          Finset.card_insert_of_notMem (by simp [hj21.symm]), Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [card_image_lMap, hwV, hcard3])).symm
  have h0U' : 0 ∈ familyP U' := zero_mem_familyP_map a c U h0U
  have hjok : okP 0 j := (Finset.mem_filter.mp h0U').2 j hjU'
  have hhV' : (familyP {16, 21, j}).card = 13 := by rw [← hV'_eq, card_familyP_map, hhV]
  have h25V' : ((familyP {16, 21, j}).filter fun p => ¬ okP p 25).card ≤ 3 := by
    rw [← hV'_eq, card_bad25_map]; exact h25V
  have hcan := ov_zero_canonical j hjok hjNM hhV' h25V'
  have hsub4 : ({1, 6, 11, j} : Finset (Fin 30)) ⊆ U' := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact (Finset.mem_inter.mp (hUM' ▸ (by simp : (1 : Fin 30) ∈ ({1, 6, 11} : Finset (Fin 30))))).1
    · exact (Finset.mem_inter.mp (hUM' ▸ (by simp : (6 : Fin 30) ∈ ({1, 6, 11} : Finset (Fin 30))))).1
    · exact (Finset.mem_inter.mp (hUM' ▸ (by simp : (11 : Fin 30) ∈ ({1, 6, 11} : Finset (Fin 30))))).1
    · exact hjU'
  rcases hUtype with ⟨hhU, _⟩ | ⟨hhU, hwU⟩
  · have hle : (familyP U').card ≤ (familyP {1, 6, 11, j}).card := by
      apply Finset.card_le_card; intro p hp
      simp only [familyP, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro k hk; exact hp k (hsub4 hk)
    rw [card_familyP_map, hhU] at hle; omega
  · have hcard4 : ({1, 6, 11, j} : Finset (Fin 30)).card ≤ 4 := by
      exact le_trans (Finset.card_insert_le _ _) (by
        have : ({6, 11, j} : Finset (Fin 30)).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _) (by
            have : ({11, j} : Finset (Fin 30)).card ≤ 2 := Finset.card_le_two
            omega)
        omega)
    have hdiff_ne : (U' \ {1, 6, 11, j}).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub4, card_image_lMap, hwU]; omega
    rcases hdiff_ne with ⟨j2, hj2⟩
    rcases Finset.mem_sdiff.mp hj2 with ⟨hj2U', hj2not⟩
    have hj2NM : j2 ∉ markS := by
      intro hjm
      have hj2_in : j2 ∈ U' ∩ markS := Finset.mem_inter.mpr ⟨hj2U', hjm⟩
      rw [hUM'] at hj2_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj2_in hj2not
      tauto
    have hj2ne : j2 ≠ j := by
      intro h; exact hj2not (by simp [h])
    have hj2ok : okP 0 j2 := (Finset.mem_filter.mp h0U').2 j2 hj2U'
    have hsub5 : ({1, 6, 11, j, j2} : Finset (Fin 30)) ⊆ U' := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · exact hsub4 (by simp)
      · exact hsub4 (by simp)
      · exact hsub4 (by simp)
      · exact hsub4 (by simp)
      · exact hj2U'
    have hle : (familyP U').card ≤ (familyP {1, 6, 11, j, j2}).card := by
      apply Finset.card_le_card; intro p hp
      simp only [familyP, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro k hk; exact hp k (hsub5 hk)
    have h8 := hcan.2 j2 hj2ok hj2NM hj2ne
    rw [card_familyP_map, hhU] at hle; omega

-- Incidence double-counting bounds for ∑ (v U p)^2 and ∑ (v U p)*(v V p)
lemma sum_b_eq (U : Finset (Fin 30)) :
    (∑ p : Fin 25, ((U.filter fun j => ¬ okP p j).card : ℚ)) = 5 * (U.card : ℚ) := by
  have hnat : (∑ p : Fin 25, (U.filter fun j => ¬ okP p j).card) = 5 * U.card := by
    calc (∑ p : Fin 25, (U.filter fun j => ¬ okP p j).card)
        = ∑ p : Fin 25, ∑ j ∈ U, if ¬ okP p j then 1 else 0 := by
            refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.card_filter]
      _ = ∑ j ∈ U, ∑ p : Fin 25, if ¬ okP p j then 1 else 0 := Finset.sum_comm
      _ = ∑ j ∈ U, (Finset.univ.filter fun p : Fin 25 => ¬ okP p j).card := by
            refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.card_filter]
      _ = ∑ _j ∈ U, 5 := Finset.sum_congr rfl fun j _ => line_bad_card j
      _ = 5 * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact_mod_cast hnat

lemma sum_b_mul_le (U V : Finset (Fin 30)) :
    (∑ p : Fin 25, ((U.filter fun j => ¬ okP p j).card : ℚ) * ((V.filter fun j => ¬ okP p j).card : ℚ)) ≤
    (U.card : ℚ) * (V.card : ℚ) + 4 * ((U ∩ V).card : ℚ) := by
  have hnat : (∑ p : Fin 25, (U.filter fun j => ¬ okP p j).card * (V.filter fun j => ¬ okP p j).card) ≤
      U.card * V.card + 4 * (U ∩ V).card := by
    have h1 : (∑ p : Fin 25, (U.filter fun j => ¬ okP p j).card * (V.filter fun j => ¬ okP p j).card) =
        ∑ j1 ∈ U, ∑ j2 ∈ V, (Finset.univ.filter fun p : Fin 25 => ¬ okP p j1 ∧ ¬ okP p j2).card := by
      calc (∑ p : Fin 25, (U.filter fun j => ¬ okP p j).card * (V.filter fun j => ¬ okP p j).card)
          = ∑ p : Fin 25, ∑ j1 ∈ U, ∑ j2 ∈ V, if ¬ okP p j1 ∧ ¬ okP p j2 then 1 else 0 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.card_filter, Finset.card_filter, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j1 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j2 _ => ?_
              by_cases h1 : ¬ okP p j1 <;> by_cases h2 : ¬ okP p j2 <;> simp [h1, h2]
        _ = ∑ j1 ∈ U, ∑ p : Fin 25, ∑ j2 ∈ V, if ¬ okP p j1 ∧ ¬ okP p j2 then 1 else 0 := Finset.sum_comm
        _ = ∑ j1 ∈ U, ∑ j2 ∈ V, ∑ p : Fin 25, if ¬ okP p j1 ∧ ¬ okP p j2 then 1 else 0 := by
              refine Finset.sum_congr rfl fun j1 _ => Finset.sum_comm
        _ = ∑ j1 ∈ U, ∑ j2 ∈ V, (Finset.univ.filter fun p : Fin 25 => ¬ okP p j1 ∧ ¬ okP p j2).card := by
              refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => ?_
              rw [Finset.card_filter]
    rw [h1]
    have hbound : ∀ j1 ∈ U, ∀ j2 ∈ V,
        (Finset.univ.filter fun p : Fin 25 => ¬ okP p j1 ∧ ¬ okP p j2).card ≤
          if j1 = j2 then 5 else 1 := by
      intro j1 _ j2 _
      split_ifs with h
      · subst h; simp only [and_self]; exact le_of_eq (line_bad_card j1)
      · exact line_inter_bad_le j1 j2 h
    calc (∑ j1 ∈ U, ∑ j2 ∈ V, (Finset.univ.filter fun p : Fin 25 => ¬ okP p j1 ∧ ¬ okP p j2).card)
        ≤ ∑ j1 ∈ U, ∑ j2 ∈ V, (if j1 = j2 then 5 else 1) :=
            Finset.sum_le_sum fun j1 hj1 => Finset.sum_le_sum fun j2 hj2 => hbound j1 hj1 j2 hj2
      _ = ∑ j1 ∈ U, ∑ j2 ∈ V, (1 + if j1 = j2 then 4 else 0) := by
            refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun j2 _ => ?_
            split_ifs <;> omega
      _ = (∑ j1 ∈ U, ∑ _j2 ∈ V, (1 : ℕ)) + ∑ j1 ∈ U, ∑ j2 ∈ V, (if j1 = j2 then 4 else 0) := by
            simp only [Finset.sum_add_distrib]
      _ = U.card * V.card + 4 * (U ∩ V).card := by
            congr 1
            · simp [Finset.sum_const, smul_eq_mul]
            · have hdiag : ∀ j1 ∈ U, (∑ j2 ∈ V, if j1 = j2 then (4 : ℕ) else 0) = if j1 ∈ V then 4 else 0 := by
                intro j1 _; simp [Finset.sum_ite_eq]
              rw [Finset.sum_congr rfl hdiag]
              have : (∑ j1 ∈ U, if j1 ∈ V then 4 else 0) = 4 * (U.filter (· ∈ V)).card := by
                rw [Finset.card_filter, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j1 _ => ?_; split_ifs <;> omega
              rw [this]; congr 1; apply congrArg Finset.card; ext k; simp [Finset.mem_inter]
  have hq : ((∑ p : Fin 25, (U.filter fun j => ¬ okP p j).card * (V.filter fun j => ¬ okP p j).card : ℕ) : ℚ) ≤
      ((U.card * V.card + 4 * (U ∩ V).card : ℕ) : ℚ) := Nat.cast_le.mpr hnat
  push_cast at hq
  exact hq

lemma sum_b_sq_le (U : Finset (Fin 30)) :
    (∑ p : Fin 25, ((U.filter fun j => ¬ okP p j).card : ℚ) ^ 2) ≤
      (U.card * U.card + 4 * U.card : ℕ) := by
  have h := sum_b_mul_le U U
  simp only [Finset.inter_self, ← sq] at h
  push_cast
  linarith

def ssUbZ (h w s2 : ℕ) : ℤ :=
  25 * (205 * (w : ℤ)) ^ 2 - 2050000 * (w : ℤ) * w + 143500 * (w : ℤ) * h +
    1000000 * (s2 : ℤ) + 122500 * (h : ℤ)

def dotUbZ (hU wU hV wV ov fcap : ℕ) : ℤ :=
  25 * (205 * (wU : ℤ)) * (205 * (wV : ℤ)) - 2050000 * (wU : ℤ) * wV +
    71750 * ((wU : ℤ) * hV + (wV : ℤ) * hU) +
    1000000 * ((wU : ℤ) * wV + 4 * (ov : ℤ)) -
    350000 * ((hU : ℤ) + hV) + 822500 * (fcap : ℤ)

lemma sum_v_sq_le (U : Finset (Fin 30)) (s2 : ℕ)
    (hs2 : (∑ p : Fin 25, ((U.filter fun j => ¬ okP p j).card : ℚ) ^ 2) ≤ (s2 : ℚ)) :
    (∑ p : Fin 25, (vP U p) ^ 2) ≤ (ssUbZ (familyP U).card U.card s2 : ℚ) := by
  let b : Fin 25 → ℚ := fun p => ((U.filter fun j => ¬ okP p j).card : ℚ)
  let f : Fin 25 → ℚ := fun p => if p ∈ familyP U then 1 else 0
  have hbf : ∀ p : Fin 25, b p * f p = 0 := by
    intro p; dsimp only [b, f]; split_ifs with hp
    · have hall := (Finset.mem_filter.mp hp).2
      have hempty : (U.filter fun j => ¬ okP p j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro j hj; exact not_not.mpr (hall j hj)
      rw [hempty, Finset.card_empty]; simp
    · simp
  have hf2 : ∀ p : Fin 25, (f p) ^ 2 = f p := by intro p; dsimp only [f]; split_ifs <;> norm_num
  have hsum_f : (∑ p : Fin 25, f p) = ((familyP U).card : ℚ) := by
    dsimp only [f]; rw [Finset.sum_boole]
    have : (Finset.univ.filter fun p : Fin 25 => p ∈ familyP U) = familyP U := by ext p; simp
    rw [this]
  have hsum_b : (∑ p : Fin 25, b p) = 5 * (U.card : ℚ) := sum_b_eq U
  have hexp : ∀ p : Fin 25, (vP U p) ^ 2 =
      (205 * (U.card : ℚ)) ^ 2 - 410000 * (U.card : ℚ) * b p + 143500 * (U.card : ℚ) * f p +
      1000000 * (b p) ^ 2 + 122500 * f p := by
    intro p
    have hv : vP U p = 205 * (U.card : ℚ) - 1000 * b p + 350 * f p := by
      unfold vP; dsimp only [b, f]; split_ifs <;> ring
    rw [hv]
    have h1 := hbf p; have h2 := hf2 p
    calc (205 * (U.card : ℚ) - 1000 * b p + 350 * f p) ^ 2
        = (205 * (U.card : ℚ)) ^ 2 - 410000 * (U.card : ℚ) * b p + 143500 * (U.card : ℚ) * f p +
          1000000 * (b p) ^ 2 - 700000 * (b p * f p) + 122500 * (f p) ^ 2 := by ring
      _ = _ := by rw [h1, h2]; ring
  have hsum : (∑ p : Fin 25, (vP U p) ^ 2) =
      25 * (205 * (U.card : ℚ)) ^ 2 - 2050000 * (U.card : ℚ) * (U.card : ℚ) +
      143500 * (U.card : ℚ) * ((familyP U).card : ℚ) +
      1000000 * (∑ p : Fin 25, (b p) ^ 2) + 122500 * ((familyP U).card : ℚ) := by
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
             Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, hsum_b, hsum_f]
    ring
  rw [hsum]
  unfold ssUbZ; push_cast
  linarith

lemma sum_v_dot_le (U V : Finset (Fin 30)) (ov fcap : ℕ)
    (hov : (U ∩ V).card ≤ ov) (hfcap : (familyP U ∩ familyP V).card ≤ fcap) :
    (∑ p : Fin 25, vP U p * vP V p) ≤
      (dotUbZ (familyP U).card U.card (familyP V).card V.card ov fcap : ℚ) := by
  let bU : Fin 25 → ℚ := fun p => ((U.filter fun j => ¬ okP p j).card : ℚ)
  let bV : Fin 25 → ℚ := fun p => ((V.filter fun j => ¬ okP p j).card : ℚ)
  let fU : Fin 25 → ℚ := fun p => if p ∈ familyP U then 1 else 0
  let fV : Fin 25 → ℚ := fun p => if p ∈ familyP V then 1 else 0
  have hsum_fU : (∑ p : Fin 25, fU p) = ((familyP U).card : ℚ) := by
    dsimp only [fU]; rw [Finset.sum_boole]
    have : (Finset.univ.filter fun p : Fin 25 => p ∈ familyP U) = familyP U := by ext p; simp
    rw [this]
  have hsum_fV : (∑ p : Fin 25, fV p) = ((familyP V).card : ℚ) := by
    dsimp only [fV]; rw [Finset.sum_boole]
    have : (Finset.univ.filter fun p : Fin 25 => p ∈ familyP V) = familyP V := by ext p; simp
    rw [this]
  have hsum_fUV : (∑ p : Fin 25, fU p * fV p) = ((familyP U ∩ familyP V).card : ℚ) := by
    have h1 : ∀ p : Fin 25, fU p * fV p = if p ∈ familyP U ∩ familyP V then 1 else 0 := by
      intro p; dsimp only [fU, fV]; simp only [Finset.mem_inter]; split_ifs <;> norm_num
    simp_rw [h1]; rw [Finset.sum_boole]
    have : (Finset.univ.filter fun p : Fin 25 => p ∈ familyP U ∩ familyP V) = familyP U ∩ familyP V := by ext p; simp
    rw [this]
  have hsum_bUfV : ((familyP V).card : ℚ) - ((familyP U ∩ familyP V).card : ℚ) ≤ ∑ p : Fin 25, bU p * fV p := by
    have hpt : ∀ p : Fin 25, (if p ∈ familyP V \ familyP U then (1 : ℚ) else 0) ≤ bU p * fV p := by
      intro p; dsimp only [bU, fV]
      by_cases hp : p ∈ familyP V \ familyP U
      · rcases Finset.mem_sdiff.mp hp with ⟨hpV, hpNU⟩
        simp only [hp, hpV, ↓reduceIte, mul_one]
        have hex : ∃ j ∈ U, ¬ okP p j := by
          by_contra hall; push_neg at hall
          exact hpNU (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hall⟩)
        rcases hex with ⟨j, hjU, hnok⟩
        have hpos : 1 ≤ (U.filter fun j => ¬ okP p j).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjU, hnok⟩⟩
        exact_mod_cast hpos
      · simp only [hp, ↓reduceIte]
        positivity
    have hle := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hpt p
    rw [Finset.sum_boole] at hle
    have hfilt : (Finset.univ.filter fun p : Fin 25 => p ∈ familyP V \ familyP U) = familyP V \ familyP U := by ext p; simp
    rw [hfilt] at hle
    have hcard : (familyP V \ familyP U).card = (familyP V).card - (familyP U ∩ familyP V).card := by
      rw [Finset.card_sdiff]
    have hsub : (familyP U ∩ familyP V).card ≤ (familyP V).card := Finset.card_le_card Finset.inter_subset_right
    have hq : ((familyP V \ familyP U).card : ℚ) = ((familyP V).card : ℚ) - ((familyP U ∩ familyP V).card : ℚ) := by
      rw [hcard, Nat.cast_sub hsub]
    linarith
  have hsum_bVfU : ((familyP U).card : ℚ) - ((familyP U ∩ familyP V).card : ℚ) ≤ ∑ p : Fin 25, bV p * fU p := by
    have hpt : ∀ p : Fin 25, (if p ∈ familyP U \ familyP V then (1 : ℚ) else 0) ≤ bV p * fU p := by
      intro p; dsimp only [bV, fU]
      by_cases hp : p ∈ familyP U \ familyP V
      · rcases Finset.mem_sdiff.mp hp with ⟨hpU, hpNV⟩
        simp only [hp, hpU, ↓reduceIte, mul_one]
        have hex : ∃ j ∈ V, ¬ okP p j := by
          by_contra hall; push_neg at hall
          exact hpNV (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hall⟩)
        rcases hex with ⟨j, hjV, hnok⟩
        have hpos : 1 ≤ (V.filter fun j => ¬ okP p j).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjV, hnok⟩⟩
        exact_mod_cast hpos
      · simp only [hp, ↓reduceIte]
        positivity
    have hle := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hpt p
    rw [Finset.sum_boole] at hle
    have hfilt : (Finset.univ.filter fun p : Fin 25 => p ∈ familyP U \ familyP V) = familyP U \ familyP V := by ext p; simp
    rw [hfilt] at hle
    have hcard : (familyP U \ familyP V).card = (familyP U).card - (familyP U ∩ familyP V).card := by
      rw [Finset.card_sdiff, Finset.inter_comm]
    have hsub : (familyP U ∩ familyP V).card ≤ (familyP U).card := Finset.card_le_card Finset.inter_subset_left
    have hq : ((familyP U \ familyP V).card : ℚ) = ((familyP U).card : ℚ) - ((familyP U ∩ familyP V).card : ℚ) := by
      rw [hcard, Nat.cast_sub hsub]
    linarith
  have hsum_bU := sum_b_eq U
  have hsum_bV := sum_b_eq V
  have hsum_bUV := sum_b_mul_le U V
  have hexp : ∀ p : Fin 25, vP U p * vP V p =
      (205 * (U.card : ℚ)) * (205 * (V.card : ℚ)) -
      205000 * (U.card : ℚ) * bV p - 205000 * (V.card : ℚ) * bU p +
      71750 * (U.card : ℚ) * fV p + 71750 * (V.card : ℚ) * fU p +
      1000000 * (bU p * bV p) - 350000 * (bU p * fV p) - 350000 * (bV p * fU p) +
      122500 * (fU p * fV p) := by
    intro p
    have h1 : vP U p = 205 * (U.card : ℚ) - 1000 * bU p + 350 * fU p := by
      unfold vP; dsimp only [bU, fU]; split_ifs <;> ring
    have h2 : vP V p = 205 * (V.card : ℚ) - 1000 * bV p + 350 * fV p := by
      unfold vP; dsimp only [bV, fV]; split_ifs <;> ring
    rw [h1, h2]; ring
  have hsum : (∑ p : Fin 25, vP U p * vP V p) =
      25 * (205 * (U.card : ℚ)) * (205 * (V.card : ℚ)) -
      2050000 * (U.card : ℚ) * (V.card : ℚ) +
      71750 * ((U.card : ℚ) * ((familyP V).card : ℚ) + (V.card : ℚ) * ((familyP U).card : ℚ)) +
      1000000 * (∑ p : Fin 25, bU p * bV p) -
      350000 * (∑ p : Fin 25, bU p * fV p) -
      350000 * (∑ p : Fin 25, bV p * fU p) +
      122500 * ((familyP U ∩ familyP V).card : ℚ) := by
    simp_rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
             Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, hsum_bU, hsum_bV,
             hsum_fU, hsum_fV, hsum_fUV]
    ring
  rw [hsum]
  have hovQ : ((U ∩ V).card : ℚ) ≤ (ov : ℚ) := by exact_mod_cast hov
  have hfcapQ : ((familyP U ∩ familyP V).card : ℚ) ≤ (fcap : ℚ) := by exact_mod_cast hfcap
  unfold dotUbZ; push_cast
  linarith

-- Values of vP at points 0 and 1
lemma vP_zero (U : Finset (Fin 30)) (h0 : 0 ∈ familyP U) :
    vP U 0 = 205 * (U.card : ℚ) + 350 := by
  unfold vP
  have hall := (Finset.mem_filter.mp h0).2
  have hempty : (U.filter fun j => ¬ okP 0 j) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro j hj; exact not_not.mpr (hall j hj)
  rw [hempty, Finset.card_empty, if_pos h0]; norm_num

lemma vP_one (U : Finset (Fin 30)) (h0 : 0 ∈ familyP U) (ht : 1 ≤ (U ∩ markS).card) :
    vP U 1 = 205 * (U.card : ℚ) - 1000 * ((U ∩ markS).card : ℚ) := by
  unfold vP
  have hall := (Finset.mem_filter.mp h0).2
  have hfilt : (U.filter fun j => ¬ okP 1 j) = U ∩ markS := by
    ext j; simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨hjU, h1⟩; exact ⟨hjU, (pt1_iff_mark j (hall j hjU)).mp h1⟩
    · rintro ⟨hjU, hjm⟩; exact ⟨hjU, (pt1_iff_mark j (hall j hjU)).mpr hjm⟩
  have h1not : (1 : Fin 25) ∉ familyP U := by
    intro h1
    rcases Finset.card_pos.mp (by omega : 0 < (U ∩ markS).card) with ⟨j, hj⟩
    rcases Finset.mem_inter.mp hj with ⟨hjU, hjm⟩
    exact ((pt1_iff_mark j (hall j hjU)).mpr hjm) ((Finset.mem_filter.mp h1).2 j hjU)
  rw [hfilt, if_neg h1not]; ring

lemma bonus_nonneg (f : Fin 25 → ℚ) : 0 ≤ bonusP f := by
  unfold bonusP
  apply div_nonneg <;> positivity

lemma bonus_ge_of_den_le (f : Fin 25 → ℚ) (num den : ℚ)
    (hnum_eq : 199000 * (f 0) ^ 2 + 99500 * (f 1) ^ 2 = num)
    (hf0 : f 0 ≠ 0) (hden_le : (∑ p : Fin 25, (f p) ^ 2) ≤ den) :
    num / den ≤ bonusP f := by
  unfold bonusP
  rw [hnum_eq]
  have hsum_pos : 0 < ∑ p : Fin 25, (f p) ^ 2 := by
    have h0pos : 0 < (f 0) ^ 2 := sq_pos_of_ne_zero hf0
    have hle : (f 0) ^ 2 ≤ ∑ p : Fin 25, (f p) ^ 2 :=
      Finset.single_le_sum (fun p _ => sq_nonneg (f p)) (Finset.mem_univ 0)
    linarith
  have hnum_nn : 0 ≤ num := by rw [← hnum_eq]; positivity
  exact div_le_div_of_nonneg_left hnum_nn hsum_pos hden_le

-- Exact integer decision checker for ALL 193 (types23 x types23) cases!
def regB (h w t : ℕ) : Bool :=
  !(h == 16 && w == 2) && !(h == 12 && w == 3 && t == 3)

def costNumZ (h w t : ℕ) (b : Bool) : ℤ :=
  1000000 - (if b then 0 else (adjustP h w t : ℤ)) * (h : ℤ)

def bonusNumSingleZ (w t : ℕ) : ℤ :=
  let f0 : ℤ := 205 * (w : ℤ) + 350
  let f1 : ℤ := 205 * (w : ℤ) - 1000 * (t : ℤ)
  199000 * f0 * f0 + 99500 * f1 * f1

def bonusNumPairZ (wU tU wV tV : ℕ) : ℤ :=
  let f0 : ℤ := 205 * ((wU : ℤ) + (wV : ℤ)) + 700
  let f1 : ℤ := 205 * ((wU : ℤ) + (wV : ℤ)) - 1000 * ((tU : ℤ) + (tV : ℤ))
  199000 * f0 * f0 + 99500 * f1 * f1

def s2Of (h w t : ℕ) : ℕ :=
  if h == 12 && w == 3 && t == 2 then 19 else w * w + 4 * w

def ovOf (hU wU tU hV wV tV k : ℕ) (c : Bool) : ℕ :=
  if tU == 3 && tV == 2 && k == 2 &&
     ((hU == 9 && wU == 5) || (hU == 10 && wU == 4)) &&
     (hV == 13 && wV == 3 && c) then 0
  else min (wU - (tU + k - tV)) (wV - k)

def fcapOf (hU wU tU hV wV tV k : ℕ) (b c : Bool) : ℕ :=
  let fcap0 : ℕ :=
    if tU + k == 5 then
      if b || c || (hU == 12 && wU == 3 && tU == 2) || (hV == 12 && wV == 3 && tV == 2) then 3 else 4
    else 8
  min fcap0 (min hU hV)

def checkOneBound (dNum dDen : ℤ) (hU wU tU hV wV tV k : ℕ) (b c : Bool) : Bool :=
  let rem : ℤ := 5 - ((tU : ℤ) + (k : ℤ))
  let baseNum : ℤ := costNumZ hU wU tU b * (hV : ℤ) + costNumZ hV wV tV c * (hU : ℤ) +
                     48118 * rem * (hU : ℤ) * (hV : ℤ)
  let baseDen : ℤ := (hU : ℤ) * (hV : ℤ)
  let s2U : ℕ := s2Of hU wU tU
  let s2V : ℕ := s2Of hV wV tV
  let ov : ℕ := ovOf hU wU tU hV wV tV k c
  let fcap : ℕ := fcapOf hU wU tU hV wV tV k b c
  let denU : ℤ := ssUbZ hU wU s2U
  let denV : ℤ := ssUbZ hV wV s2V
  let denUV : ℤ := denU + denV + 2 * dotUbZ hU wU hV wV ov fcap
  let okU := denU > 0 && dNum * baseDen * denU ≤ (baseNum * denU + bonusNumSingleZ wU tU * baseDen) * dDen
  let okV := denV > 0 && dNum * baseDen * denV ≤ (baseNum * denV + bonusNumSingleZ wV tV * baseDen) * dDen
  let okUV := denUV > 0 && dNum * baseDen * denUV ≤ (baseNum * denUV + bonusNumPairZ wU tU wV tV * baseDen) * dDen
  okU || okV || okUV

def checkAllPairs : Bool :=
  types23.all fun ⟨hU, wU, tU⟩ =>
    types23.all fun ⟨hV, wV, tV⟩ =>
      if tV > tU then true
      else ([2, 3] : List ℕ).all fun k =>
        if k > tV || tU + k > 5 then true
        else ([false, true] : List Bool).all fun b =>
          if b && !(hU == 13 && wU == 3) then true
          else ([false, true] : List Bool).all fun c =>
            if c && !(hV == 13 && wV == 3) then true
            else
              let c1 := checkOneBound 31847954746 146991 hU wU tU hV wV tV k b c
              let c2 := !(regB hU wU tU && regB hV wV tV) ||
                        checkOneBound 1186346184369 5452889 hU wU tU hV wV tV k b c
              let c3 := !(regB hU wU tU && regB hV wV tV && ((hU != 13 && hV != 13) || b || c)) ||
                        checkOneBound 1013125984900 4449809 hU wU tU hV wV tV k b c
              c1 && c2 && c3

lemma checkAllPairs_ok : checkAllPairs = true := by decide +kernel

-- Also check U in types23, V low (using single bonus(v U))
def checkULowV : Bool :=
  types23.all fun ⟨hU, wU, tU⟩ =>
    let s2U : ℕ := wU * wU + 4 * wU
    let denU : ℤ := ssUbZ hU wU s2U
    let numU : ℤ := bonusNumSingleZ wU tU
    let cU_num : ℤ := costNumZ hU wU tU false
    ([2, 3] : List ℕ).all fun tV =>
      if tV > tU then true
      else ([2, 3] : List ℕ).all fun k =>
        if k > tV || tU + k > 5 then true
        else
          let rem : ℤ := 5 - ((tU : ℤ) + (k : ℤ))
          let hVmax : ℕ := if tV == 2 then 9 else 6
          (List.range hVmax).all fun hV0 =>
            let hV : ℕ := hV0 + 1
            -- worst adjust for hV <= 9, tV >= 2: if hV = 9 then 3287 else 4468
            let adjV : ℤ := if hV == 9 then 3287 else 4468
            let cV_num : ℤ := 1000000 - adjV * (hV : ℤ)
            let baseNum : ℤ := cU_num * (hV : ℤ) + cV_num * (hU : ℤ) + 48118 * rem * (hU : ℤ) * (hV : ℤ)
            let baseDen : ℤ := (hU : ℤ) * (hV : ℤ)
            let c1 := denU > 0 && 31847954746 * baseDen * denU ≤ (baseNum * denU + numU * baseDen) * 146991
            let c3 := !regB hU wU tU || (denU > 0 && 1013125984900 * baseDen * denU ≤ (baseNum * denU + numU * baseDen) * 4449809)
            c1 && c3

lemma checkULowV_ok : checkULowV = true := by decide +kernel

-- Helper: lower bound on costP for low h
lemma costP_ge_low (U : Finset (Fin 30)) (b : Bool)
    (hpos : 0 < (familyP U).card) (hlt : (familyP U).card ≤ 9) :
    (1000000 - (if (familyP U).card = 9 then (3287 : ℚ) else 4468) * ((familyP U).card : ℚ)) / ((familyP U).card : ℚ) ≤
    costP U b := by
  unfold costP adjustP
  have hposQ : (0 : ℚ) < ((familyP U).card : ℚ) := by exact_mod_cast hpos
  rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hposQ)]
  have hadj : (if b then (0 : ℚ) else (if (familyP U).card = 13 then 779
      else if (familyP U).card = 11 then 251
      else if (familyP U).card = 10 ∧ U.card = 4 ∧ (U ∩ markS).card ≤ 2 then 8367
      else if (familyP U).card = 9 then (if (U ∩ markS).card ≤ 2 then 3287 else 1748)
      else if (familyP U).card ≤ 8 then 4468 else 0 : ℕ)) ≤
      if (familyP U).card = 9 then 3287 else 4468 := by
    by_cases h9 : (familyP U).card = 9
    · cases b <;> simp only [h9, ↓reduceIte, show (9 : ℕ) ≠ 13 by omega, show (9 : ℕ) ≠ 11 by omega,
        show (9 : ℕ) ≠ 10 by omega, false_and] <;> (try split_ifs) <;> norm_num
    · have h8 : (familyP U).card ≤ 8 := by omega
      cases b <;> simp only [h9, h8, ↓reduceIte, show (familyP U).card ≠ 13 by omega,
        show (familyP U).card ≠ 11 by omega, show (familyP U).card ≠ 10 by omega, false_and] <;> norm_num
  linarith

lemma cost_div_aux (h a : ℕ) (b : Bool) (hpos : 0 < h) :
    (1000000 : ℚ) / (h : ℚ) - (if b then 0 else (a : ℚ)) =
      ((1000000 - (if b then 0 else (a : ℤ)) * (h : ℤ) : ℤ) : ℚ) / (h : ℚ) := by
  have hposQ : (h : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hpos)
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> push_cast <;> field_simp [hposQ]

lemma costP_eq_div (U : Finset (Fin 30)) (b : Bool) (hpos : 0 < (familyP U).card) :
    costP U b = (costNumZ (familyP U).card U.card (U ∩ markS).card b : ℚ) / ((familyP U).card : ℚ) :=
  cost_div_aux (familyP U).card (adjustP (familyP U).card U.card (U ∩ markS).card) b hpos

lemma costP_ge_false (U : Finset (Fin 30)) (b : Bool) : costP U false ≤ costP U b := by
  unfold costP; cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
  · linarith
  · have : (0 : ℚ) ≤ (adjustP (familyP U).card U.card (U ∩ markS).card : ℚ) := Nat.cast_nonneg _
    linarith

lemma rat_bound_of_int (dNum dDen baseNum baseDen bonNum bonDen : ℤ)
    (hdDen : 0 < dDen) (hbDen : 0 < baseDen) (hbonDen : 0 < bonDen)
    (h : dNum * baseDen * bonDen ≤ (baseNum * bonDen + bonNum * baseDen) * dDen) :
    (dNum : ℚ) / (dDen : ℚ) ≤ (baseNum : ℚ) / (baseDen : ℚ) + (bonNum : ℚ) / (bonDen : ℚ) := by
  have hdQ : (0 : ℚ) < (dDen : ℚ) := by exact_mod_cast hdDen
  have hbQ : (0 : ℚ) < (baseDen : ℚ) := by exact_mod_cast hbDen
  have hbonQ : (0 : ℚ) < (bonDen : ℚ) := by exact_mod_cast hbonDen
  have hQ : (dNum : ℚ) * (baseDen : ℚ) * (bonDen : ℚ) ≤
      ((baseNum : ℚ) * (bonDen : ℚ) + (bonNum : ℚ) * (baseDen : ℚ)) * (dDen : ℚ) := by
    exact_mod_cast h
  rw [div_add_div _ _ (ne_of_gt hbQ) (ne_of_gt hbonQ), div_le_div_iff₀ hdQ (mul_pos hbQ hbonQ)]
  linarith

-- Split helpers for Subcase 2b (small, fast kernel checks!)
lemma bound_s2Of (U : Finset (Fin 30)) (hU wU tU : ℕ)
    (h0U : 0 ∈ familyP U)
    (hhU : (familyP U).card = hU) (hwU : U.card = wU) (htU : (U ∩ markS).card = tU) :
    (∑ p : Fin 25, ((U.filter fun j => ¬ okP p j).card : ℚ) ^ 2) ≤ (s2Of hU wU tU : ℚ) := by
  unfold s2Of
  split_ifs with h12
  · simp only [Bool.and_eq_true, beq_iff_eq] at h12
    have h19 := (type1232_props U h0U (hhU.trans h12.1.1) (hwU.trans h12.1.2) (htU.trans h12.2)).1
    have hq : ((∑ p : Fin 25, (U.filter fun j => ¬ okP p j).card ^ 2 : ℕ) : ℚ) ≤ ((19 : ℕ) : ℚ) :=
      Nat.cast_le.mpr (le_of_eq h19)
    push_cast at hq; exact hq
  · simpa [hwU] using sum_b_sq_le U

lemma bound_ovOf (U V : Finset (Fin 30)) (c : Bool)
    (hU wU tU hV wV tV k : ℕ)
    (h0U : 0 ∈ familyP U) (hgV : goodP V c)
    (hhU : (familyP U).card = hU) (hwU : U.card = wU) (htU : (U ∩ markS).card = tU)
    (hwV : V.card = wV) (htV : (V ∩ markS).card = tV)
    (hk_eq : ((markS \ U) ∩ V).card = k) :
    (U ∩ V).card ≤ ovOf hU wU tU hV wV tV k c := by
  unfold ovOf
  split_ifs with hsp
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsp
    rcases hsp with ⟨⟨⟨⟨htU3, htV2⟩, hk2'⟩, hU910⟩, ⟨⟨_, _⟩, hcT⟩⟩
    subst hcT
    have h00 := ov_zero_of_1332 U V h0U hgV (htU.trans htU3) (htV.trans htV2) (hk_eq.trans hk2')
      (by rcases hU910 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · right; exact ⟨hhU.trans h1, hwU.trans h2⟩
          · left; exact ⟨hhU.trans h1, hwU.trans h2⟩)
    omega
  · apply le_min
    · have hsub1 : (U ∩ markS) \ V ⊆ U \ V := by
        intro j hj; simp only [Finset.mem_sdiff, Finset.mem_inter] at hj ⊢; exact ⟨hj.1.1, hj.2⟩
      have hcard1 : ((U ∩ markS) \ V).card ≥ tU + k - tV := by
        have hdisj : Disjoint ((U ∩ markS) ∩ V) ((markS \ U) ∩ V) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).1
        have hun : ((U ∩ markS) ∩ V) ∪ ((markS \ U) ∩ V) = V ∩ markS := by
          ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases hjU : j ∈ U <;> by_cases hjV : j ∈ V <;> by_cases hjm : j ∈ markS <;> simp [hjU, hjV, hjm]
        have hsum : ((U ∩ markS) ∩ V).card + k = tV := by
          rw [← hk_eq, ← htV, ← Finset.card_union_of_disjoint hdisj, hun]
        have hsdiff : ((U ∩ markS) \ V).card = tU - ((U ∩ markS) ∩ V).card := by
          rw [← htU, Finset.card_sdiff, Finset.inter_comm V (U ∩ markS)]
        omega
      have hle1 : ((U ∩ markS) \ V).card ≤ (U \ V).card := Finset.card_le_card hsub1
      have hsdiffU : (U \ V).card = wU - (U ∩ V).card := by
        rw [← hwU, Finset.card_sdiff, Finset.inter_comm]
      have huv_le : (U ∩ V).card ≤ wU := hwU ▸ Finset.card_le_card Finset.inter_subset_left
      omega
    · have hsub2 : (markS \ U) ∩ V ⊆ V \ U := by
        intro j hj; simp only [Finset.mem_inter, Finset.mem_sdiff] at hj ⊢; exact ⟨hj.2, hj.1.2⟩
      have hle2 : k ≤ (V \ U).card := hk_eq ▸ Finset.card_le_card hsub2
      have hsdiffV : (V \ U).card = wV - (U ∩ V).card := by rw [← hwV, Finset.card_sdiff]
      have huv_le : (U ∩ V).card ≤ wV := hwV ▸ Finset.card_le_card Finset.inter_subset_right
      omega

lemma bound_fcapOf (U V : Finset (Fin 30)) (b c : Bool)
    (hU wU tU hV wV tV k : ℕ)
    (hgU : goodP U b) (hgV : goodP V c)
    (hhU : (familyP U).card = hU) (hwU : U.card = wU) (htU : (U ∩ markS).card = tU)
    (hhV : (familyP V).card = hV) (hwV : V.card = wV) (htV : (V ∩ markS).card = tV)
    (htle : tV ≤ tU) (hk2 : 2 ≤ k) (hk_le_tV : k ≤ tV)
    (htUk_eq : tU + k = ((U ∪ V) ∩ markS).card) (htUk_le5 : tU + k ≤ 5) :
    (familyP U ∩ familyP V).card ≤ fcapOf hU wU tU hV wV tV k b c := by
  unfold fcapOf
  apply le_min
  · split_ifs with h5 h3
    · have hmark_sub : markS ⊆ U ∪ V := by
        have heq : (U ∪ V) ∩ markS = markS :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [card_markS, ← htUk_eq]; simp only [beq_iff_eq] at h5; omega)
        rw [← heq]; exact Finset.inter_subset_left
      have hsub_bad25 : ∀ p ∈ familyP U ∩ familyP V, ¬ okP p 25 := by
        intro p hp
        apply fam_mark_sub_bad25 p
        intro j hjm
        rcases Finset.mem_union.mp (hmark_sub hjm) with hjU | hjV
        · exact (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2 j hjU
        · exact (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2 j hjV
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h3
      rcases h3 with ((hbT | hcT) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
      · have hsub : familyP U ∩ familyP V ⊆ (familyP U).filter (fun p => ¬ okP p 25) :=
          fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hp).1, hsub_bad25 p hp⟩
        exact le_trans (Finset.card_le_card hsub) (hgU.2.2 hbT).2.2
      · have hsub : familyP U ∩ familyP V ⊆ (familyP V).filter (fun p => ¬ okP p 25) :=
          fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hp).2, hsub_bad25 p hp⟩
        exact le_trans (Finset.card_le_card hsub) (hgV.2.2 hcT).2.2
      · have hsub : familyP U ∩ familyP V ⊆ (familyP U).filter (fun p => ¬ okP p 25) :=
          fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hp).1, hsub_bad25 p hp⟩
        exact le_trans (Finset.card_le_card hsub) (type1232_props U hgU.1 (hhU.trans h1) (hwU.trans h2) (htU.trans h3)).2
      · have hsub : familyP U ∩ familyP V ⊆ (familyP V).filter (fun p => ¬ okP p 25) :=
          fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hp).2, hsub_bad25 p hp⟩
        exact le_trans (Finset.card_le_card hsub) (type1232_props V hgV.1 (hhV.trans h1) (hwV.trans h2) (htV.trans h3)).2
    · have hmark_sub : markS ⊆ U ∪ V := by
        have heq : (U ∪ V) ∩ markS = markS :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [card_markS, ← htUk_eq]; simp only [beq_iff_eq] at h5; omega)
        rw [← heq]; exact Finset.inter_subset_left
      have hsub : familyP U ∩ familyP V ⊆ familyP markS := by
        intro p hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun j hjm => ?_⟩
        rcases Finset.mem_union.mp (hmark_sub hjm) with hjU | hjV
        · exact (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2 j hjU
        · exact (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2 j hjV
      exact le_trans (Finset.card_le_card hsub) (le_of_eq fam_mark_card)
    · have hcard4 : ((U ∪ V) ∩ markS).card = 4 := by
        simp only [beq_iff_eq] at h5; omega
      have hdiff1 : (markS \ ((U ∪ V) ∩ markS)).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, card_markS, hcard4]
      rcases Finset.card_eq_one.mp hdiff1 with ⟨m, hm⟩
      have hm_in : m ∈ markS := (Finset.mem_sdiff.mp (hm ▸ Finset.mem_singleton_self m)).1
      have herase_sub : markS.erase m ⊆ U ∪ V := by
        intro j hj
        rcases Finset.mem_erase.mp hj with ⟨hjne, hjm⟩
        by_contra hnot
        have hsd : j ∈ markS \ ((U ∪ V) ∩ markS) := by
          simp only [Finset.mem_sdiff, Finset.mem_inter]; exact ⟨hjm, fun h => hnot h.1⟩
        rw [hm, Finset.mem_singleton] at hsd
        exact hjne hsd
      have hsub : familyP U ∩ familyP V ⊆ familyP (markS.erase m) := by
        intro p hp
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun j hj => ?_⟩
        rcases Finset.mem_union.mp (herase_sub hj) with hjU | hjV
        · exact (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2 j hjU
        · exact (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2 j hjV
      exact le_trans (Finset.card_le_card hsub) (le_of_eq (fam_mark4_card m hm_in))
  · exact le_min (hhU ▸ Finset.card_le_card Finset.inter_subset_left) (hhV ▸ Finset.card_le_card Finset.inter_subset_right)

lemma from_checkOneBound (U V : Finset (Fin 30)) (b c : Bool)
    (hU wU tU hV wV tV k : ℕ)
    (h0U : 0 ∈ familyP U) (h0V : 0 ∈ familyP V)
    (hhU : (familyP U).card = hU) (hwU : U.card = wU) (htU : (U ∩ markS).card = tU)
    (hhV : (familyP V).card = hV) (hwV : V.card = wV) (htV : (V ∩ markS).card = tV)
    (htU1 : 1 ≤ tU) (htV1 : 1 ≤ tV) (htUk_le5 : tU + k ≤ 5)
    (hrem_eq : (markS \ (U ∪ V)).card = 5 - (tU + k))
    (hs2U : (∑ p : Fin 25, ((U.filter fun j => ¬ okP p j).card : ℚ) ^ 2) ≤ (s2Of hU wU tU : ℚ))
    (hs2V : (∑ p : Fin 25, ((V.filter fun j => ¬ okP p j).card : ℚ) ^ 2) ≤ (s2Of hV wV tV : ℚ))
    (hov : (U ∩ V).card ≤ ovOf hU wU tU hV wV tV k c)
    (hfcap : (familyP U ∩ familyP V).card ≤ fcapOf hU wU tU hV wV tV k b c)
    (dNum dDen : ℤ) (hdDen : 0 < dDen)
    (hchk : checkOneBound dNum dDen hU wU tU hV wV tV k b c = true) :
    (dNum : ℚ) / (dDen : ℚ) ≤ costP U b + costP V c + 48118 * ((markS \ (U ∪ V)).card : ℚ) +
      max (bonusP (vP U)) (max (bonusP (vP V)) (bonusP (fun p => vP U p + vP V p))) := by
  have hhU_pos : 0 < hU := hhU ▸ Finset.card_pos.mpr ⟨0, h0U⟩
  have hhV_pos : 0 < hV := hhV ▸ Finset.card_pos.mpr ⟨0, h0V⟩
  unfold checkOneBound at hchk
  dsimp only at hchk
  have hrem_cast : ((markS \ (U ∪ V)).card : ℚ) = ((5 - ((tU : ℤ) + (k : ℤ)) : ℤ) : ℚ) := by
    rw [hrem_eq, Nat.cast_sub htUk_le5]; push_cast; ring
  have hcU_div : costP U b = (costNumZ hU wU tU b : ℚ) / (hU : ℚ) := by
    rw [← hhU, ← hwU, ← htU]; exact costP_eq_div U b (hhU.symm ▸ hhU_pos)
  have hcV_div : costP V c = (costNumZ hV wV tV c : ℚ) / (hV : ℚ) := by
    rw [← hhV, ← hwV, ← htV]; exact costP_eq_div V c (hhV.symm ▸ hhV_pos)
  have hbase_eq : costP U b + costP V c + 48118 * ((markS \ (U ∪ V)).card : ℚ) =
      ((costNumZ hU wU tU b * (hV : ℤ) + costNumZ hV wV tV c * (hU : ℤ) +
        48118 * (5 - ((tU : ℤ) + (k : ℤ))) * (hU : ℤ) * (hV : ℤ) : ℤ) : ℚ) / (((hU : ℤ) * (hV : ℤ) : ℤ) : ℚ) := by
    rw [hcU_div, hcV_div, hrem_cast]
    have hposU : (hU : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hhU_pos)
    have hposV : (hV : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hhV_pos)
    push_cast; field_simp [hposU, hposV]
  have hbDen_pos : (0 : ℤ) < (hU : ℤ) * (hV : ℤ) := by positivity
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with (⟨hdenU, hineq⟩ | ⟨hdenV, hineq⟩) | ⟨hdenUV, hineq⟩
  · have hrat := rat_bound_of_int dNum dDen _ ((hU : ℤ) * (hV : ℤ))
      (bonusNumSingleZ wU tU) (ssUbZ hU wU (s2Of hU wU tU)) hdDen hbDen_pos hdenU hineq
    have hbon : (bonusNumSingleZ wU tU : ℚ) / (ssUbZ hU wU (s2Of hU wU tU) : ℚ) ≤ bonusP (vP U) := by
      apply bonus_ge_of_den_le
      · rw [vP_zero U h0U, vP_one U h0U (by omega), hwU, htU]; unfold bonusNumSingleZ; push_cast; ring
      · rw [vP_zero U h0U]; have : (0 : ℚ) ≤ (U.card : ℚ) := Nat.cast_nonneg _; linarith
      · simpa [hhU, hwU] using sum_v_sq_le U (s2Of hU wU tU) hs2U
    have hm : bonusP (vP U) ≤ max (bonusP (vP U)) (max (bonusP (vP V)) (bonusP (fun p => vP U p + vP V p))) := le_max_left _ _
    rw [← hbase_eq] at hrat; linarith
  · have hrat := rat_bound_of_int dNum dDen _ ((hU : ℤ) * (hV : ℤ))
      (bonusNumSingleZ wV tV) (ssUbZ hV wV (s2Of hV wV tV)) hdDen hbDen_pos hdenV hineq
    have hbon : (bonusNumSingleZ wV tV : ℚ) / (ssUbZ hV wV (s2Of hV wV tV) : ℚ) ≤ bonusP (vP V) := by
      apply bonus_ge_of_den_le
      · rw [vP_zero V h0V, vP_one V h0V (by omega), hwV, htV]; unfold bonusNumSingleZ; push_cast; ring
      · rw [vP_zero V h0V]; have : (0 : ℚ) ≤ (V.card : ℚ) := Nat.cast_nonneg _; linarith
      · simpa [hhV, hwV] using sum_v_sq_le V (s2Of hV wV tV) hs2V
    have hm : bonusP (vP V) ≤ max (bonusP (vP U)) (max (bonusP (vP V)) (bonusP (fun p => vP U p + vP V p))) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    rw [← hbase_eq] at hrat; linarith
  · have hrat := rat_bound_of_int dNum dDen _ ((hU : ℤ) * (hV : ℤ))
      (bonusNumPairZ wU tU wV tV)
      (ssUbZ hU wU (s2Of hU wU tU) + ssUbZ hV wV (s2Of hV wV tV) + 2 * dotUbZ hU wU hV wV (ovOf hU wU tU hV wV tV k c) (fcapOf hU wU tU hV wV tV k b c))
      hdDen hbDen_pos hdenUV hineq
    have hbon : (bonusNumPairZ wU tU wV tV : ℚ) /
        ((ssUbZ hU wU (s2Of hU wU tU) + ssUbZ hV wV (s2Of hV wV tV) + 2 * dotUbZ hU wU hV wV (ovOf hU wU tU hV wV tV k c) (fcapOf hU wU tU hV wV tV k b c) : ℤ) : ℚ) ≤
        bonusP (fun p => vP U p + vP V p) := by
      apply bonus_ge_of_den_le
      · rw [vP_zero U h0U, vP_zero V h0V, vP_one U h0U (by omega), vP_one V h0V (by omega), hwU, hwV, htU, htV]
        unfold bonusNumPairZ; push_cast; ring
      · rw [vP_zero U h0U, vP_zero V h0V]; have : (0 : ℚ) ≤ (U.card : ℚ) := Nat.cast_nonneg _; have : (0 : ℚ) ≤ (V.card : ℚ) := Nat.cast_nonneg _; linarith
      · have hsum_sq : (∑ p : Fin 25, (vP U p + vP V p) ^ 2) =
            (∑ p : Fin 25, (vP U p) ^ 2) + (∑ p : Fin 25, (vP V p) ^ 2) +
            2 * (∑ p : Fin 25, vP U p * vP V p) := by
          have hexp : ∀ p : Fin 25, (vP U p + vP V p) ^ 2 = (vP U p) ^ 2 + (vP V p) ^ 2 + 2 * (vP U p * vP V p) :=
            fun p => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hsum_sq]
        have h1 : (∑ p : Fin 25, (vP U p) ^ 2) ≤ (ssUbZ hU wU (s2Of hU wU tU) : ℚ) := by simpa [hhU, hwU] using sum_v_sq_le U (s2Of hU wU tU) hs2U
        have h2 : (∑ p : Fin 25, (vP V p) ^ 2) ≤ (ssUbZ hV wV (s2Of hV wV tV) : ℚ) := by simpa [hhV, hwV] using sum_v_sq_le V (s2Of hV wV tV) hs2V
        have h3 : (∑ p : Fin 25, vP U p * vP V p) ≤ (dotUbZ hU wU hV wV (ovOf hU wU tU hV wV tV k c) (fcapOf hU wU tU hV wV tV k b c) : ℚ) := by
          simpa [hhU, hwU, hhV, hwV] using sum_v_dot_le U V (ovOf hU wU tU hV wV tV k c) (fcapOf hU wU tU hV wV tV k b c) hov hfcap
        push_cast; linarith
    have hm : bonusP (fun p => vP U p + vP V p) ≤
        max (bonusP (vP U)) (max (bonusP (vP V)) (bonusP (fun p => vP U p + vP V p))) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    rw [← hbase_eq] at hrat; linarith

lemma subcase_both_types23 (U V : Finset (Fin 30)) (b c : Bool)
    (hU wU tU hV wV tV k : ℕ)
    (hhU : (familyP U).card = hU) (hwU : U.card = wU) (htU : (U ∩ markS).card = tU)
    (hhV : (familyP V).card = hV) (hwV : V.card = wV) (htV : (V ∩ markS).card = tV)
    (hk_eq : ((markS \ U) ∩ V).card = k)
    (hgU : goodP U b) (hgV : goodP V c)
    (hUin : (hU, wU, tU) ∈ types23) (hVin : (hV, wV, tV) ∈ types23)
    (htle : tV ≤ tU) (hk2 : 2 ≤ k) (hk_le_tV : k ≤ tV)
    (htUk_eq : tU + k = ((U ∪ V) ∩ markS).card) (htUk_le5 : tU + k ≤ 5)
    (hrem_eq : (markS \ (U ∪ V)).card = 5 - (tU + k))
    (d : ℚ)
    (hd : d = 31847954746 / 146991 ∨
      (regularP U ∧ regularP V ∧
        (d = 1186346184369 / 5452889 ∨
          (d = 1013125984900 / 4449809 ∧ ((hU ≠ 13 ∧ hV ≠ 13) ∨ b = true ∨ c = true))))) :
    d ≤ costP U b + costP V c + 48118 * ((markS \ (U ∪ V)).card : ℚ) +
      max (bonusP (vP U)) (max (bonusP (vP V)) (bonusP (fun p => vP U p + vP V p))) := by
  have hk_cases : k = 2 ∨ k = 3 := by omega
  have hmem1 := (List.all_eq_true.mp checkAllPairs_ok) (hU, wU, tU) hUin
  dsimp only at hmem1
  have hmem2 := (List.all_eq_true.mp hmem1) (hV, wV, tV) hVin
  dsimp only at hmem2
  simp only [show ¬(tV > tU) by omega, ↓reduceIte] at hmem2
  have hmem3 := (List.all_eq_true.mp hmem2) k (by rcases hk_cases with rfl | rfl <;> simp)
  simp only [show ¬(k > tV || tU + k > 5) by simp; omega, ↓reduceIte] at hmem3
  have hmem4 := (List.all_eq_true.mp hmem3) b (by cases b <;> simp)
  have hb_ok : ¬(b && !(hU == 13 && wU == 3)) = true := by
    cases b with
    | false => simp
    | true =>
      rcases hgU.2.2 rfl with ⟨h13, hw3, _⟩
      rw [hhU] at h13; rw [hwU] at hw3; simp [h13, hw3]
  simp only [hb_ok, ↓reduceIte] at hmem4
  have hmem5 := (List.all_eq_true.mp hmem4) c (by cases c <;> simp)
  have hc_ok : ¬(c && !(hV == 13 && wV == 3)) = true := by
    cases c with
    | false => simp
    | true =>
      rcases hgV.2.2 rfl with ⟨h13, hw3, _⟩
      rw [hhV] at h13; rw [hwV] at hw3; simp [h13, hw3]
  simp only [hc_ok, ↓reduceIte] at hmem5
  have hs2U := bound_s2Of U hU wU tU hgU.1 hhU hwU htU
  have hs2V := bound_s2Of V hV wV tV hgV.1 hhV hwV htV
  have hov := bound_ovOf U V c hU wU tU hV wV tV k hgU.1 hgV hhU hwU htU hwV htV hk_eq
  have hfcap := bound_fcapOf U V b c hU wU tU hV wV tV k hgU hgV hhU hwU htU hhV hwV htV htle hk2 hk_le_tV htUk_eq htUk_le5
  have hfrom := fun dNum dDen hdDen hchk =>
    from_checkOneBound U V b c hU wU tU hV wV tV k hgU.1 hgV.1 hhU hwU htU hhV hwV htV
      (by omega) (by omega) htUk_le5 hrem_eq hs2U hs2V hov hfcap dNum dDen hdDen hchk
  have hmem5' :
      checkOneBound 31847954746 146991 hU wU tU hV wV tV k b c = true ∧
      (!(regB hU wU tU && regB hV wV tV) ||
        checkOneBound 1186346184369 5452889 hU wU tU hV wV tV k b c) = true ∧
      (!(regB hU wU tU && regB hV wV tV && ((hU != 13 && hV != 13) || b || c)) ||
        checkOneBound 1013125984900 4449809 hU wU tU hV wV tV k b c) = true :=
    let h12_3 := (Bool.and_eq_true _ _).mp hmem5
    let h1_2 := (Bool.and_eq_true _ _).mp h12_3.1
    ⟨h1_2.1, h1_2.2, h12_3.2⟩
  rcases hd with rfl | ⟨hregU, hregV, hd23⟩
  · simpa using hfrom 31847954746 146991 (by norm_num) hmem5'.1
  · have hregBU : regB hU wU tU = true := by
      rcases hregU with ⟨h16, h12⟩; rw [hhU, hwU] at h16; rw [hhU, hwU, htU] at h12
      unfold regB; simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      constructor
      · by_cases h1 : hU = 16
        · right; intro h2; exact h16 ⟨h1, h2⟩
        · left; exact h1
      · by_cases h1 : hU = 12
        · by_cases h2 : wU = 3
          · right; intro h3; exact h12 (by simp [h1, h2, h3])
          · left; right; exact h2
        · left; left; exact h1
    have hregBV : regB hV wV tV = true := by
      rcases hregV with ⟨h16, h12⟩; rw [hhV, hwV] at h16; rw [hhV, hwV, htV] at h12
      unfold regB; simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      constructor
      · by_cases h1 : hV = 16
        · right; intro h2; exact h16 ⟨h1, h2⟩
        · left; exact h1
      · by_cases h1 : hV = 12
        · by_cases h2 : wV = 3
          · right; intro h3; exact h12 (by simp [h1, h2, h3])
          · left; right; exact h2
        · left; left; exact h1
    rcases hd23 with rfl | ⟨rfl, hcond3⟩
    · have hc2 := hmem5'.2.1
      simp only [hregBU, hregBV, Bool.and_self, Bool.not_true, Bool.false_or] at hc2
      simpa using hfrom 1186346184369 5452889 (by norm_num) hc2
    · have hc3 := hmem5'.2.2
      have hcondB : ((hU != 13 && hV != 13) || b || c) = true := by
        rcases hcond3 with ⟨h1, h2⟩ | rfl | rfl
        · simp [h1, h2]
        · simp
        · simp
      simp only [hregBU, hregBV, hcondB, Bool.and_self, Bool.not_true, Bool.false_or] at hc3
      simpa using hfrom 1013125984900 4449809 (by norm_num) hc3

-- Helper for Subcase 2a (plain ℕ variables so isDefEq is instant!)
lemma subcase_U_types23_V_low (U V : Finset (Fin 30)) (b c : Bool)
    (hU wU tU hV tV k : ℕ)
    (hhU : (familyP U).card = hU) (hwU : U.card = wU) (htU : (U ∩ markS).card = tU)
    (hhV : (familyP V).card = hV) (htV : (V ∩ markS).card = tV)
    (hgU : goodP U b) (hgV : goodP V c)
    (hUin : (hU, wU, tU) ∈ types23)
    (htU_cases : tU = 2 ∨ tU = 3) (htV_cases : tV = 2 ∨ tV = 3) (hk_cases : k = 2 ∨ k = 3)
    (htle : tV ≤ tU) (hk_le_tV : k ≤ tV) (htUk_le5 : tU + k ≤ 5)
    (hrem_eq : (markS \ (U ∪ V)).card = 5 - (tU + k))
    (hVlow : hV < (if tV = 2 then 10 else 7))
    (d : ℚ)
    (hd : d = 31847954746 / 146991 ∨
      (regularP U ∧ regularP V ∧
        (d = 1186346184369 / 5452889 ∨
          (d = 1013125984900 / 4449809 ∧ ((hU ≠ 13 ∧ hV ≠ 13) ∨ b = true ∨ c = true))))) :
    d ≤ costP U b + costP V c + 48118 * ((markS \ (U ∪ V)).card : ℚ) +
      max (bonusP (vP U)) (max (bonusP (vP V)) (bonusP (fun p => vP U p + vP V p))) := by
  have h0U : 0 ∈ familyP U := hgU.1
  have h0V : 0 ∈ familyP V := hgV.1
  have hhU_pos : 0 < hU := hhU ▸ Finset.card_pos.mpr ⟨0, h0U⟩
  have hhV_pos : 0 < hV := hhV ▸ Finset.card_pos.mpr ⟨0, h0V⟩
  have hV_range : hV - 1 ∈ List.range (if tV == 2 then 9 else 6) := by
    rw [List.mem_range]
    rcases htV_cases with h2 | h3
    · simp [h2] at hVlow ⊢; omega
    · simp [h3] at hVlow ⊢; omega
  have hmem1 := (List.all_eq_true.mp checkULowV_ok) (hU, wU, tU) hUin
  dsimp only at hmem1
  have hmem2 := (List.all_eq_true.mp hmem1) tV (by rcases htV_cases with rfl | rfl <;> simp)
  simp only [show ¬(tV > tU) by omega, ↓reduceIte] at hmem2
  have hmem3 := (List.all_eq_true.mp hmem2) k (by rcases hk_cases with rfl | rfl <;> simp)
  simp only [show ¬(k > tV || tU + k > 5) by simp; omega, ↓reduceIte] at hmem3
  have hmem4 := (List.all_eq_true.mp hmem3) (hV - 1) hV_range
  have hhV_eq : hV - 1 + 1 = hV := by omega
  simp only [hhV_eq, Bool.and_eq_true] at hmem4
  have hcU_ge : (costNumZ hU wU tU false : ℚ) / (hU : ℚ) ≤ costP U b := by
    have h1 : costP U false = (costNumZ hU wU tU false : ℚ) / (hU : ℚ) := by
      rw [← hhU, ← hwU, ← htU]; exact costP_eq_div U false (hhU.symm ▸ hhU_pos)
    rw [← h1]; exact costP_ge_false U b
  have h9V : hV ≤ 9 := by split_ifs at hVlow <;> omega
  have hcV_ge : (1000000 - (if hV = 9 then (3287 : ℚ) else 4468) * (hV : ℚ)) / (hV : ℚ) ≤ costP V c := by
    rw [← hhV]; exact costP_ge_low V c (hhV.symm ▸ hhV_pos) (hhV.symm ▸ h9V)
  have hbonU_ge : (bonusNumSingleZ wU tU : ℚ) / (ssUbZ hU wU (wU * wU + 4 * wU) : ℚ) ≤ bonusP (vP U) := by
    apply bonus_ge_of_den_le
    · rw [vP_zero U h0U, vP_one U h0U (by omega), hwU, htU]; unfold bonusNumSingleZ; push_cast; ring
    · rw [vP_zero U h0U]; have : (0 : ℚ) ≤ (U.card : ℚ) := Nat.cast_nonneg _; linarith
    · have h1 := sum_v_sq_le U (wU * wU + 4 * wU) (by simpa [hwU] using sum_b_sq_le U)
      simpa [hhU, hwU] using h1
  have hbon_le_max : bonusP (vP U) ≤
      max (bonusP (vP U)) (max (bonusP (vP V)) (bonusP (fun p => vP U p + vP V p))) := le_max_left _ _
  have hrem_cast : ((markS \ (U ∪ V)).card : ℚ) = ((5 - ((tU : ℤ) + (k : ℤ)) : ℤ) : ℚ) := by
    rw [hrem_eq, Nat.cast_sub htUk_le5]; push_cast; ring
  have hbase_eq : (costNumZ hU wU tU false : ℚ) / (hU : ℚ) +
      (1000000 - (if hV = 9 then (3287 : ℚ) else 4468) * (hV : ℚ)) / (hV : ℚ) +
      48118 * ((markS \ (U ∪ V)).card : ℚ) =
      (((costNumZ hU wU tU false * (hV : ℤ) +
        (1000000 - (if hV == 9 then 3287 else 4468) * (hV : ℤ)) * (hU : ℤ) +
        48118 * (5 - ((tU : ℤ) + (k : ℤ))) * (hU : ℤ) * (hV : ℤ)) : ℤ) : ℚ) / (((hU : ℤ) * (hV : ℤ) : ℤ) : ℚ) := by
    have hposU : (hU : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hhU_pos)
    have hposV : (hV : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hhV_pos)
    rw [hrem_cast]
    by_cases h9 : hV = 9 <;> simp only [h9, beq_iff_eq, ↓reduceIte] <;> push_cast <;> field_simp [hposU, hposV] <;> ring
  have hbDen_pos : (0 : ℤ) < (hU : ℤ) * (hV : ℤ) := by positivity
  rcases hd with rfl | ⟨hregU, _, hd23⟩
  · have hc1 := hmem4.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
    have hrat := rat_bound_of_int 31847954746 146991 _ ((hU : ℤ) * (hV : ℤ))
      (bonusNumSingleZ wU tU) (ssUbZ hU wU (wU * wU + 4 * wU)) (by norm_num) hbDen_pos hc1.1 hc1.2
    have hnum : ((31847954746 : ℤ) : ℚ) / ((146991 : ℤ) : ℚ) = 31847954746 / 146991 := by norm_num
    rw [hnum, ← hbase_eq] at hrat
    linarith
  · have hregB : regB hU wU tU = true := by
      rcases hregU with ⟨h16, h12⟩; rw [hhU, hwU] at h16; rw [hhU, hwU, htU] at h12
      unfold regB; simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      constructor
      · by_cases h1 : hU = 16
        · right; intro h2; exact h16 ⟨h1, h2⟩
        · left; exact h1
      · by_cases h1 : hU = 12
        · by_cases h2 : wU = 3
          · right; intro h3; exact h12 (by simp [h1, h2, h3])
          · left; right; exact h2
        · left; left; exact h1
    have hc3 := hmem4.2
    simp only [hregB, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc3
    have hrat := rat_bound_of_int 1013125984900 4449809 _ ((hU : ℤ) * (hV : ℤ))
      (bonusNumSingleZ wU tU) (ssUbZ hU wU (wU * wU + 4 * wU)) (by norm_num) hbDen_pos hc3.1 hc3.2
    have hd_le : d ≤ 1013125984900 / 4449809 := by
      rcases hd23 with rfl | ⟨rfl, _⟩ <;> norm_num
    have hnum : ((1013125984900 : ℤ) : ℚ) / ((4449809 : ℤ) : ℚ) = 1013125984900 / 4449809 := by norm_num
    rw [hnum, ← hbase_eq] at hrat
    linarith

-- Helper for Subcase 1b (plain ℕ variables so isDefEq is instant!)
lemma subcase_U_low_V_types23 (U V : Finset (Fin 30)) (b c : Bool)
    (tU hV wV tV k : ℕ)
    (htU : (U ∩ markS).card = tU)
    (hhV : (familyP V).card = hV) (hwV : V.card = wV) (htV : (V ∩ markS).card = tV)
    (hgV : goodP V c) (hVin : (hV, wV, tV) ∈ types23)
    (htU_cases : tU = 2 ∨ tU = 3) (htle : tV ≤ tU) (hk2 : 2 ≤ k) (hk_le_tV : k ≤ tV) (htUk_le5 : tU + k ≤ 5)
    (hrem_eq : (markS \ (U ∪ V)).card = 5 - (tU + k))
    (hcU : (if tU = 2 then (1000000 / 9 - 3287 : ℚ) else 1000000 / 6 - 4468) ≤ costP U b)
    (hbon_nn : 0 ≤ max (bonusP (vP U)) (max (bonusP (vP V)) (bonusP (fun p => vP U p + vP V p))))
    (d : ℚ)
    (hd : d = 31847954746 / 146991 ∨
      (regularP U ∧ regularP V ∧
        (d = 1186346184369 / 5452889 ∨
          (d = 1013125984900 / 4449809 ∧ (((familyP U).card ≠ 13 ∧ hV ≠ 13) ∨ b = true ∨ c = true))))) :
    d ≤ costP U b + costP V c + 48118 * ((markS \ (U ∪ V)).card : ℚ) +
      max (bonusP (vP U)) (max (bonusP (vP V)) (bonusP (fun p => vP U p + vP V p))) := by
  have hhV_pos : 0 < hV := hhV ▸ Finset.card_pos.mpr ⟨0, hgV.1⟩
  have hcV_ge : (costNumZ hV wV tV false : ℚ) / (hV : ℚ) ≤ costP V c := by
    have h1 : costP V false = (costNumZ hV wV tV false : ℚ) / (hV : ℚ) := by
      rw [← hhV, ← hwV, ← htV]; exact costP_eq_div V false (hhV.symm ▸ hhV_pos)
    rw [← h1]; exact costP_ge_false V c
  have hcV_all : (62500 : ℚ) ≤ costP V c := by
    have hcheck : types23.all (fun ⟨h, w, t⟩ => 62500 * (h : ℤ) ≤ costNumZ h w t false) = true := by decide
    have hmem := (List.all_eq_true.mp hcheck) (hV, wV, tV) hVin
    dsimp only at hmem; rw [decide_eq_true_eq] at hmem
    have hposQ : (0 : ℚ) < (hV : ℚ) := by exact_mod_cast hhV_pos
    have hV_lb : (62500 : ℚ) ≤ (costNumZ hV wV tV false : ℚ) / (hV : ℚ) := by
      rw [le_div_iff₀ hposQ]; exact_mod_cast hmem
    linarith
  have hcV_reg : regularP V → (76144 : ℚ) ≤ costP V c := by
    intro hregV
    have hregB : regB hV wV tV = true := by
      rcases hregV with ⟨h16, h12⟩; rw [hhV, hwV] at h16; rw [hhV, hwV, htV] at h12
      unfold regB; simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      constructor
      · by_cases h1 : hV = 16
        · right; intro h2; exact h16 ⟨h1, h2⟩
        · left; exact h1
      · by_cases h1 : hV = 12
        · by_cases h2 : wV = 3
          · right; intro h3; exact h12 (by simp [h1, h2, h3])
          · left; right; exact h2
        · left; left; exact h1
    have hcheck : types23.all (fun ⟨h, w, t⟩ => !regB h w t || 76144 * (h : ℤ) ≤ costNumZ h w t false) = true := by decide
    have hmem := (List.all_eq_true.mp hcheck) (hV, wV, tV) hVin
    dsimp only at hmem; simp only [hregB, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hmem
    have hposQ : (0 : ℚ) < (hV : ℚ) := by exact_mod_cast hhV_pos
    have hV_lb : (76144 : ℚ) ≤ (costNumZ hV wV tV false : ℚ) / (hV : ℚ) := by
      rw [le_div_iff₀ hposQ]; exact_mod_cast hmem
    linarith
  have hrem_nn : (0 : ℚ) ≤ 48118 * ((markS \ (U ∪ V)).card : ℚ) := by positivity
  rcases hd with rfl | ⟨_, hregV, hd23⟩
  · rcases htU_cases with h2 | h3
    · have hrem1 : (markS \ (U ∪ V)).card = 1 := by rw [hrem_eq]; omega
      simp only [h2, ↓reduceIte] at hcU; rw [hrem1]; simp only [Nat.cast_one]; linarith
    · simp only [h3, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at hcU; linarith
  · have hcr := hcV_reg hregV
    have hd_le : d ≤ 1013125984900 / 4449809 := by
      rcases hd23 with rfl | ⟨rfl, _⟩ <;> norm_num
    rcases htU_cases with h2 | h3
    · have hrem1 : (markS \ (U ∪ V)).card = 1 := by rw [hrem_eq]; omega
      simp only [h2, ↓reduceIte] at hcU; rw [hrem1]; simp only [Nat.cast_one]; linarith
    · simp only [h3, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at hcU; linarith

-- Main theorem proof
theorem main_theorem (U V : Finset (Fin 30)) (b c : Bool)
    (hgU : goodP U b) (hgV : goodP V c)
    (htle : (V ∩ markS).card ≤ (U ∩ markS).card)
    (hk2 : 2 ≤ ((markS \ U) ∩ V).card)
    (d : ℚ)
    (hd : d = 31847954746 / 146991 ∨
      (regularP U ∧ regularP V ∧
        (d = 1186346184369 / 5452889 ∨
          (d = 1013125984900 / 4449809 ∧ (((familyP U).card ≠ 13 ∧ (familyP V).card ≠ 13) ∨ b = true ∨ c = true))))) :
    d ≤ costP U b + costP V c + 48118 * ((markS \ (U ∪ V)).card : ℚ) +
      max (bonusP (vP U)) (max (bonusP (vP V)) (bonusP (fun p => vP U p + vP V p))) := by
  set hU := (familyP U).card
  set wU := U.card
  set tU := (U ∩ markS).card
  set hV := (familyP V).card
  set wV := V.card
  set tV := (V ∩ markS).card
  set k := ((markS \ U) ∩ V).card
  have h0U : 0 ∈ familyP U := hgU.1
  have h0V : 0 ∈ familyP V := hgV.1
  have hhU_pos : 0 < hU := Finset.card_pos.mpr ⟨0, h0U⟩
  have hhV_pos : 0 < hV := Finset.card_pos.mpr ⟨0, h0V⟩
  -- Relations between tU, tV, k, and rem := |markS \ (U ∪ V)|
  have hk_le_tV : k ≤ tV := by
    apply Finset.card_le_card; intro j hj
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hj ⊢; exact ⟨hj.2, hj.1.1⟩
  have hdisj_uk : Disjoint (U ∩ markS) ((markS \ U) ∩ V) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
  have hunion_mark : (U ∩ markS) ∪ ((markS \ U) ∩ V) = (U ∪ V) ∩ markS := by
    ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hjU : j ∈ U <;> by_cases hjV : j ∈ V <;> by_cases hjm : j ∈ markS <;> simp [hjU, hjV, hjm]
  have htUk_eq : tU + k = ((U ∪ V) ∩ markS).card := by
    rw [← Finset.card_union_of_disjoint hdisj_uk, hunion_mark]
  have htUk_le5 : tU + k ≤ 5 := by
    rw [htUk_eq, ← card_markS]; exact Finset.card_le_card Finset.inter_subset_right
  have hrem_eq : (markS \ (U ∪ V)).card = 5 - (tU + k) := by
    have h1 : markS \ (U ∪ V) = markS \ ((U ∪ V) ∩ markS) := by
      ext j; simp only [Finset.mem_sdiff, Finset.mem_inter]
      by_cases hj : j ∈ U ∪ V <;> by_cases hm : j ∈ markS <;> simp [hj, hm]
    rw [h1, Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, card_markS, htUk_eq]
  have htU_cases : tU = 2 ∨ tU = 3 := by omega
  have htV_cases : tV = 2 ∨ tV = 3 := by omega
  have hk_cases : k = 2 ∨ k = 3 := by omega
  -- Helper: d ≤ d3 always (d1 < d2 < d3)
  have hd_le_d3 : d ≤ 1013125984900 / 4449809 := by
    rcases hd with rfl | ⟨_, _, rfl | ⟨rfl, _⟩⟩ <;> norm_num
  have hbon_nn : 0 ≤ max (bonusP (vP U)) (max (bonusP (vP V)) (bonusP (fun p => vP U p + vP V p))) :=
    le_trans (bonus_nonneg (vP U)) (le_max_left _ _)
  -- Classify U and V using orbit-reduced DFS
  have hclassU : hU < (if tU = 2 then 10 else 7) ∨ (hU, wU, tU) ∈ types23 := by
    rcases htU_cases with h2 | h3
    · simpa [h2] using classify_t2 U h0U h2
    · simpa [h3] using classify_t3 U h0U h3
  have hclassV : hV < (if tV = 2 then 10 else 7) ∨ (hV, wV, tV) ∈ types23 := by
    rcases htV_cases with h2 | h3
    · simpa [h2] using classify_t2 V h0V h2
    · simpa [h3] using classify_t3 V h0V h3
  rcases hclassU with hUlow | hUin
  · -- Case 1: U is low (no bonus needed!)
    have hcU : (if tU = 2 then (1000000 / 9 - 3287 : ℚ) else 1000000 / 6 - 4468) ≤ costP U b := by
      have h9 : hU ≤ 9 := by split_ifs at hUlow <;> omega
      have h1 : (1000000 - (if hU = 9 then (3287 : ℚ) else 4468) * (hU : ℚ)) / (hU : ℚ) ≤ costP U b :=
        costP_ge_low U b hhU_pos h9
      rcases htU_cases with h2 | h3
      · simp only [h2, ↓reduceIte] at hUlow ⊢
        have hUle : hU ≤ 9 := by omega
        by_cases heq9 : hU = 9
        · simp only [heq9, ↓reduceIte] at h1; norm_num at h1 ⊢; linarith
        · have hUle8 : (hU : ℚ) ≤ 8 := by exact_mod_cast (show hU ≤ 8 by omega)
          have hposQ : (0 : ℚ) < (hU : ℚ) := by exact_mod_cast hhU_pos
          simp only [heq9, ↓reduceIte] at h1
          have hdiv : (1000000 : ℚ) / 8 ≤ 1000000 / (hU : ℚ) :=
            div_le_div_of_nonneg_left (by norm_num) hposQ hUle8
          rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hposQ)] at h1
          linarith
      · simp only [h3, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at hUlow ⊢
        have hUle6 : (hU : ℚ) ≤ 6 := by exact_mod_cast (show hU ≤ 6 by omega)
        have hne9 : hU ≠ 9 := by omega
        have hposQ : (0 : ℚ) < (hU : ℚ) := by exact_mod_cast hhU_pos
        simp only [hne9, ↓reduceIte] at h1
        have hdiv : (1000000 : ℚ) / 6 ≤ 1000000 / (hU : ℚ) :=
          div_le_div_of_nonneg_left (by norm_num) hposQ hUle6
        rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hposQ)] at h1
        linarith
    rcases hclassV with hVlow | hVin
    · -- Subcase 1a: U low, V low
      have h9V : hV ≤ 9 := by split_ifs at hVlow <;> omega
      have h1V : (1000000 - (if hV = 9 then (3287 : ℚ) else 4468) * (hV : ℚ)) / (hV : ℚ) ≤ costP V c :=
        costP_ge_low V c hhV_pos h9V
      have hcV : (1000000 / 9 - 3287 : ℚ) ≤ costP V c := by
        by_cases heq9 : hV = 9
        · simp only [heq9, ↓reduceIte] at h1V; norm_num at h1V ⊢; linarith
        · have hVle8 : (hV : ℚ) ≤ 8 := by exact_mod_cast (show hV ≤ 8 by omega)
          have hposQ : (0 : ℚ) < (hV : ℚ) := by exact_mod_cast hhV_pos
          simp only [heq9, ↓reduceIte] at h1V
          have hdiv : (1000000 : ℚ) / 8 ≤ 1000000 / (hV : ℚ) :=
            div_le_div_of_nonneg_left (by norm_num) hposQ hVle8
          rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hposQ)] at h1V
          linarith
      have hcU_min : (1000000 / 9 - 3287 : ℚ) ≤ costP U b := by
        rcases htU_cases with h2 | h3
        · simp only [h2, ↓reduceIte] at hcU; linarith
        · simp only [h3, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at hcU; linarith
      have hrem_nn : (0 : ℚ) ≤ 48118 * ((markS \ (U ∪ V)).card : ℚ) := by positivity
      -- Wait: 2*(1000000/9 - 3287) = 215648.22; if tU=2 then rem = 5 - 4 = 1 (+48118 = 263766!),
      -- if tU=3 then hcU >= 1000000/6 - 4468 = 162198.67 (+ 107824 = 270022!)
      rcases htU_cases with h2 | h3
      · have hrem1 : (markS \ (U ∪ V)).card = 1 := by rw [hrem_eq]; omega
        rw [hrem1]; simp only [Nat.cast_one]; linarith
      · simp only [h3, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte] at hcU
        linarith
    · -- Subcase 1b: U low, V in types23 -> dispatch to factored helper!
      exact subcase_U_low_V_types23 U V b c tU hV wV tV k rfl rfl rfl rfl
        hgV hVin htU_cases htle hk2 hk_le_tV htUk_le5 hrem_eq hcU hbon_nn d hd
  · -- Case 2: U in types23
    rcases hclassV with hVlow | hVin
    · -- Subcase 2a: U in types23, V low -> dispatch to factored helper!
      exact subcase_U_types23_V_low U V b c hU wU tU hV tV k rfl rfl rfl rfl rfl
        hgU hgV hUin htU_cases htV_cases hk_cases htle hk_le_tV htUk_le5 hrem_eq hVlow d hd
    · -- Subcase 2b: BOTH U, V in types23 -> dispatch to factored helper!
      exact subcase_both_types23 U V b c hU wU tU hV wV tV k rfl rfl rfl rfl rfl rfl rfl
        hgU hgV hUin hVin htle hk2 hk_le_tV htUk_eq htUk_le5 hrem_eq d hd

end AG25_e5a5

theorem OG.S28e47cc259f8d92fe395348630307b9f : let rows : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]; let ok (p : Fin 25) (j : Fin 30) := (rows.getD p.val 0).testBit j.val = false; let family (U : Finset (Fin 30)) := Finset.univ.filter fun i : Fin 25 => ∀ j ∈ U, ok i j; let mark : Finset (Fin 30) := {1,6,11,16,21}; let adjust (h w t : ℕ) : ℕ := if h = 13 then 779 else if h = 11 then 251 else if h = 10 ∧ w = 4 ∧ t ≤ 2 then 8367 else if h = 9 then (if t ≤ 2 then 3287 else 1748) else if h ≤ 8 then 4468 else 0; let cost (U : Finset (Fin 30)) (b : Bool) : ℚ := 1000000 / ((family U).card : ℚ) - (if b then 0 else (adjust (family U).card U.card (U ∩ mark).card : ℚ)); let good (U : Finset (Fin 30)) (b : Bool) : Prop := 0 ∈ family U ∧ U.Nonempty ∧ (b = true → (family U).card = 13 ∧ U.card = 3 ∧ ((family U).filter fun p => ¬ ok p 25).card ≤ 3); let regular (U : Finset (Fin 30)) : Prop := ¬ ((family U).card = 16 ∧ U.card = 2) ∧ ((family U).card, U.card, (U ∩ mark).card) ≠ (12,3,3); let v (U : Finset (Fin 30)) (p : Fin 25) : ℚ := 205 * U.card - 1000 * (U.filter fun j => ¬ ok p j).card + (if p ∈ family U then 350 else 0); let bonus (f : Fin 25 → ℚ) : ℚ := (199000 * (f 0)^2 + 99500 * (f 1)^2) / (∑ p, (f p)^2); ∀ (U V : Finset (Fin 30)) (b c : Bool), good U b → good V c → (V ∩ mark).card ≤ (U ∩ mark).card → 2 ≤ ((mark \ U) ∩ V).card → ∀ d : ℚ, (d = 31847954746 / 146991 ∨ (regular U ∧ regular V ∧ (d = 1186346184369 / 5452889 ∨ (d = 1013125984900 / 4449809 ∧ (((family U).card ≠ 13 ∧ (family V).card ≠ 13) ∨ b = true ∨ c = true))))) → d ≤ cost U b + cost V c + 48118 * ((mark \ (U ∪ V)).card : ℚ) + max (bonus (v U)) (max (bonus (v V)) (bonus (fun p => v U p + v V p))) := by
  dsimp only
  intro U V b c hgU hgV htle hk2 d hd
  exact AG25_e5a5.main_theorem U V b c hgU hgV htle hk2 d hd
