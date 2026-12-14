import Mathlib

namespace NotGates_08e0

abbrev V9 := Fin 9 × Bool × Bool
abbrev Ext := Fin 3 × Bool × Bool

def G9 (u v : Fin 9) : Prop :=
  (u.val / 3 = v.val / 3 ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
  (u ≠ v ∧ u.val % 3 = v.val % 3 ∧ u.val % 3 ≠ 1)

instance (u v : Fin 9) : Decidable (G9 u v) := by
  unfold G9; infer_instance

-- Part 1: ¬ cycle
lemma not_cycle : ¬ ∃ f : Equiv.Perm (Fin 9), (∀ i, G9 i (f i)) ∧ ∀ i j, ∃ k : ℕ, (f^[k]) i = j := by
  rintro ⟨f, hf, htrans⟩
  have hno2 : ∀ i : Fin 9, f (f i) ≠ i := by
    intro i h2
    have horb : ∀ k : ℕ, (f^[k]) i = i ∨ (f^[k]) i = f i := by
      intro k
      induction k with
      | zero => left; rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h
        · right; rw [h]
        · left; rw [h, h2]
    have hex : ∃ j : Fin 9, j ≠ i ∧ j ≠ f i := by
      have hsub : ({i, f i} : Finset (Fin 9)).card ≤ 2 := Finset.card_le_two
      have hne : (Finset.univ \ ({i, f i} : Finset (Fin 9))).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
      rcases hne with ⟨j, hj⟩
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      exact ⟨j, hj.1, hj.2⟩
    rcases hex with ⟨j, hj1, hj2⟩
    rcases htrans i j with ⟨k, hk⟩
    rcases horb k with h | h <;> rw [hk] at h
    · exact hj1 h
    · exact hj2 h
  have hG_symm : ∀ u v : Fin 9, G9 u v → G9 v u := by decide
  have hmid_nb : ∀ r : Fin 3, ∀ u : Fin 9, G9 ⟨3 * r.val + 1, by omega⟩ u →
      u = ⟨3 * r.val, by omega⟩ ∨ u = ⟨3 * r.val + 2, by omega⟩ := by decide
  have hL_nb : ∀ u v : Fin 9, u.val % 3 = 0 → G9 u v → v.val % 3 = 0 ∨ v.val = u.val + 1 := by decide
  have hM_to_L : ∀ u v : Fin 9, u.val % 3 ≠ 0 → v.val % 3 = 0 → G9 u v → u.val = v.val + 1 := by decide
  let L : Finset (Fin 9) := Finset.univ.filter fun u => u.val % 3 = 0
  let outL : Finset (Fin 9) := L.filter fun u => f u ∉ L
  let inL : Finset (Fin 9) := (Finset.univ \ L).filter fun u => f u ∈ L
  have hbal : outL.card = inL.card := by
    have h1 : (L.filter fun u => f u ∈ L).card + outL.card = L.card := by
      have hun : (L.filter fun u => f u ∈ L) ∪ outL = L := by
        ext u; simp only [outL, Finset.mem_union, Finset.mem_filter]; by_cases h : f u ∈ L <;> simp [h]
      have hdj : Disjoint (L.filter fun u => f u ∈ L) outL := by
        rw [Finset.disjoint_left]; intro u h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdj, hun]
    have h2 : (L.filter fun u => f u ∈ L).card + inL.card = L.card := by
      have hun : (L.filter fun u => f u ∈ L) ∪ inL = Finset.univ.filter fun u => f u ∈ L := by
        ext u; simp only [inL, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases h : u ∈ L <;> simp [h]
      have hdj : Disjoint (L.filter fun u => f u ∈ L) inL := by
        rw [Finset.disjoint_left]; intro u h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
      rw [← Finset.card_union_of_disjoint hdj, hun]
      refine Finset.card_bij (fun u _ => f u) ?_ ?_ ?_
      · intro u hu; exact (Finset.mem_filter.mp hu).2
      · intro u1 _ u2 _ heq; exact f.injective heq
      · intro v hv; exact ⟨f.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩, by simp⟩
    omega
  let fwd : Finset (Fin 3) := Finset.univ.filter fun r => f ⟨3 * r.val, by omega⟩ = ⟨3 * r.val + 1, by omega⟩
  let bwd : Finset (Fin 3) := Finset.univ.filter fun r => f ⟨3 * r.val + 1, by omega⟩ = ⟨3 * r.val, by omega⟩
  have hfwd_out : fwd.card = outL.card := by
    refine Finset.card_bij (fun r _ => ⟨3 * r.val, by omega⟩) ?_ ?_ ?_
    · intro r hr
      have hfr := (Finset.mem_filter.mp hr).2
      simp only [outL, L, Finset.mem_filter, Finset.mem_univ, true_and, hfr]
      omega
    · intro r1 _ r2 _ heq
      have := congrArg Fin.val heq; simp only [Fin.val_mk] at this; exact Fin.ext (by omega)
    · intro u hu
      simp only [outL, L, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hnb := hL_nb u (f u) hu.1 (hf u)
      rcases hnb with h0 | h1
      · exact absurd h0 hu.2
      · refine ⟨⟨u.val / 3, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
        simp only [fwd, Finset.mem_filter, Finset.mem_univ, true_and]
        have hu3 : (⟨3 * (u.val / 3), by omega⟩ : Fin 9) = u := Fin.ext (by simp; omega)
        rw [hu3]; apply Fin.ext; simp; omega
  have hbwd_in : bwd.card = inL.card := by
    refine Finset.card_bij (fun r _ => ⟨3 * r.val + 1, by omega⟩) ?_ ?_ ?_
    · intro r hr
      have hfr := (Finset.mem_filter.mp hr).2
      simp only [inL, L, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, hfr]
      omega
    · intro r1 _ r2 _ heq
      have := congrArg Fin.val heq; simp only [Fin.val_mk] at this; exact Fin.ext (by omega)
    · intro u hu
      simp only [inL, L, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu
      have hmuv := hM_to_L u (f u) hu.1 hu.2 (hf u)
      refine ⟨⟨(f u).val / 3, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
      simp only [bwd, Finset.mem_filter, Finset.mem_univ, true_and]
      have hu1 : (⟨3 * ((f u).val / 3) + 1, by omega⟩ : Fin 9) = u := Fin.ext (by simp; omega)
      rw [hu1]; apply Fin.ext; simp; omega
  have hdisj_fb : Disjoint fwd bwd := by
    rw [Finset.disjoint_left]; intro r h1 h2
    have hf1 := (Finset.mem_filter.mp h1).2
    have hb1 := (Finset.mem_filter.mp h2).2
    have := hno2 ⟨3 * r.val, by omega⟩
    rw [hf1, hb1] at this
    exact this rfl
  have hun_fb : fwd ∪ bwd = Finset.univ := by
    ext r
    simp only [fwd, bwd, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    let m : Fin 9 := ⟨3 * r.val + 1, by omega⟩
    let l : Fin 9 := ⟨3 * r.val, by omega⟩
    let rgt : Fin 9 := ⟨3 * r.val + 2, by omega⟩
    have hfm : f m = l ∨ f m = rgt := hmid_nb r (f m) (hf m)
    have hpre : G9 m (f.symm m) := hG_symm (f.symm m) m (by simpa using hf (f.symm m))
    have hpm : f.symm m = l ∨ f.symm m = rgt := hmid_nb r (f.symm m) hpre
    have hne : f.symm m ≠ f m := by
      intro heq
      have := hno2 (f.symm m)
      rw [Equiv.apply_symm_apply, ← heq] at this
      exact this rfl
    rcases hfm with hfm | hfm
    · right; exact hfm
    · rcases hpm with hpm | hpm
      · left; have := congrArg f hpm; simpa using this.symm
      · exact absurd (hpm.trans hfm.symm) hne
  have hsum3 : fwd.card + bwd.card = 3 := by
    rw [← Finset.card_union_of_disjoint hdisj_fb, hun_fb, Finset.card_univ, Fintype.card_fin]
  omega

-- Part 2: triple
lemma has_triple : ∃ (P : Fin 3 → List (Fin 9)) (a b : Fin 3 → Fin 9),
    (List.ofFn P).flatten.Nodup ∧ (∀ v, ∃ i, v ∈ P i) ∧
    (∀ i, (P i).head? = some (a i) ∧ (P i).reverse.head? = some (b i)) ∧
    (∀ i j, i ≠ j → G9 (a i) (a j) ∧ G9 (b i) (b j)) ∧
    (∀ (i : Fin 3) (k : ℕ) (u v : Fin 9), (P i)[k]? = some u → (P i)[k + 1]? = some v → G9 u v) := by
  let P : Fin 3 → List (Fin 9) := fun i =>
    match i with | 0 => [0, 1, 2] | 1 => [3, 4, 5] | 2 => [6, 7, 8]
  let a : Fin 3 → Fin 9 := fun i => match i with | 0 => 0 | 1 => 3 | 2 => 6
  let b : Fin 3 → Fin 9 := fun i => match i with | 0 => 2 | 1 => 5 | 2 => 8
  refine ⟨P, a, b, by decide, by decide, by decide, by decide, ?_⟩
  intro i k u v h1 h2
  fin_cases i <;> (rcases k with _ | _ | _ | k <;> simp [P] at h1 h2)
  · subst h1; subst h2; decide
  · subst h1; subst h2; decide
  · subst h1; subst h2; decide
  · subst h1; subst h2; decide
  · subst h1; subst h2; decide
  · subst h1; subst h2; decide

-- Part 3: explicit legal matchings p, q and tensor contraction proof of `two`
def pFn : V9 → V9
  | (⟨0, _⟩, false, false) => (0, false, true)
  | (⟨0, _⟩, false, true)  => (1, false, false)
  | (⟨0, _⟩, true,  false) => (0, true,  true)
  | (⟨0, _⟩, true,  true)  => (1, true,  false)
  | (⟨1, _⟩, false, false) => (1, false, true)
  | (⟨1, _⟩, false, true)  => (2, false, false)
  | (⟨1, _⟩, true,  false) => (1, true,  true)
  | (⟨1, _⟩, true,  true)  => (2, true,  false)
  | (⟨3, _⟩, false, false) => (3, false, true)
  | (⟨3, _⟩, false, true)  => (4, false, false)
  | (⟨3, _⟩, true,  false) => (3, true,  true)
  | (⟨3, _⟩, true,  true)  => (4, true,  false)
  | (⟨4, _⟩, false, false) => (4, false, true)
  | (⟨4, _⟩, false, true)  => (5, false, false)
  | (⟨4, _⟩, true,  false) => (4, true,  true)
  | (⟨4, _⟩, true,  true)  => (5, true,  false)
  | (⟨6, _⟩, false, false) => (6, false, true)
  | (⟨6, _⟩, false, true)  => (7, false, false)
  | (⟨6, _⟩, true,  false) => (6, true,  true)
  | (⟨6, _⟩, true,  true)  => (7, true,  false)
  | (⟨7, _⟩, false, false) => (7, false, true)
  | (⟨7, _⟩, false, true)  => (8, false, false)
  | (⟨7, _⟩, true,  false) => (7, true,  true)
  | (⟨7, _⟩, true,  true)  => (8, true,  false)
  -- Left triangle edges (shared by p and q):
  | (⟨2, _⟩, false, false) => (0, false, false)
  | (⟨2, _⟩, false, true)  => (3, false, false)
  | (⟨2, _⟩, true,  false) => (0, true,  false)
  | (⟨2, _⟩, true,  true)  => (6, false, false)
  | (⟨5, _⟩, false, false) => (3, true,  false)
  | (⟨5, _⟩, false, true)  => (6, true,  false)
  -- Right triangle edges for p:
  | (⟨5, _⟩, true,  false) => (2, false, true)
  | (⟨5, _⟩, true,  true)  => (5, false, true)
  | (⟨8, _⟩, false, false) => (2, true,  true)
  | (⟨8, _⟩, false, true)  => (8, false, true)
  | (⟨8, _⟩, true,  false) => (5, true,  true)
  | (⟨8, _⟩, true,  true)  => (8, true,  true)

def qFn : V9 → V9
  | (⟨5, _⟩, true,  false) => (2, false, true)
  | (⟨5, _⟩, true,  true)  => (8, true,  true)
  | (⟨8, _⟩, false, false) => (2, true,  true)
  | (⟨8, _⟩, false, true)  => (5, true,  true)
  | (⟨8, _⟩, true,  false) => (5, false, true)
  | (⟨8, _⟩, true,  true)  => (8, false, true)
  | x => pFn x

lemma pFn_bij : Function.Bijective pFn := by decide
lemma qFn_bij : Function.Bijective qFn := by decide

noncomputable def pPerm : Equiv.Perm V9 := Equiv.ofBijective pFn pFn_bij
noncomputable def qPerm : Equiv.Perm V9 := Equiv.ofBijective qFn qFn_bij

lemma pPerm_apply (x : V9) : pPerm x = pFn x := rfl
lemma qPerm_apply (x : V9) : qPerm x = qFn x := rfl

lemma pPerm_legal : ∀ (i : Fin 9) (r : Bool), (pPerm (i, r, false)).1 = (pPerm (i, r, true)).1 ∨ G9 (pPerm (i, r, false)).1 (pPerm (i, r, true)).1 := by
  simp only [pPerm_apply]; decide

lemma qPerm_legal : ∀ (i : Fin 9) (r : Bool), (qPerm (i, r, false)).1 = (qPerm (i, r, true)).1 ∨ G9 (qPerm (i, r, false)).1 (qPerm (i, r, true)).1 := by
  simp only [qPerm_apply]; decide

-- Domain split: Ext (12 ports) ⊕ Int (3 × 8 ports) ≃ V9 (36 ports)
def splitTo : Ext ⊕ (Fin 3 × Fin 8) → V9
  | Sum.inl (s, r, false) => (⟨3 * s.val, by omega⟩, r, false)
  | Sum.inl (s, r, true)  => (⟨3 * s.val + 2, by omega⟩, r, true)
  | Sum.inr (s, ⟨0, _⟩)   => (⟨3 * s.val, by omega⟩, false, true)
  | Sum.inr (s, ⟨1, _⟩)   => (⟨3 * s.val, by omega⟩, true,  true)
  | Sum.inr (s, ⟨2, _⟩)   => (⟨3 * s.val + 1, by omega⟩, false, false)
  | Sum.inr (s, ⟨3, _⟩)   => (⟨3 * s.val + 1, by omega⟩, true,  false)
  | Sum.inr (s, ⟨4, _⟩)   => (⟨3 * s.val + 1, by omega⟩, false, true)
  | Sum.inr (s, ⟨5, _⟩)   => (⟨3 * s.val + 1, by omega⟩, true,  true)
  | Sum.inr (s, ⟨6, _⟩)   => (⟨3 * s.val + 2, by omega⟩, false, false)
  | Sum.inr (s, ⟨7, _⟩)   => (⟨3 * s.val + 2, by omega⟩, true,  false)

def splitInv (v : V9) : Ext ⊕ (Fin 3 × Fin 8) :=
  let s : Fin 3 := ⟨v.1.val / 3, by omega⟩
  match v.1.val % 3, v.2.1, v.2.2 with
  | 0, r, false => Sum.inl (s, r, false)
  | 0, false, true => Sum.inr (s, 0)
  | 0, true,  true => Sum.inr (s, 1)
  | 1, false, false => Sum.inr (s, 2)
  | 1, true,  false => Sum.inr (s, 3)
  | 1, false, true  => Sum.inr (s, 4)
  | 1, true,  true  => Sum.inr (s, 5)
  | 2, false, false => Sum.inr (s, 6)
  | 2, true,  false => Sum.inr (s, 7)
  | 2, r, true => Sum.inl (s, r, true)
  | _, _, _ => Sum.inl (s, false, false)

def splitDom : (Ext ⊕ (Fin 3 × Fin 8)) ≃ V9 where
  toFun := splitTo
  invFun := splitInv
  left_inv := by decide
  right_inv := by decide

-- Assignment equivalence: (V9 → Fin 2) ≃ (Ext → Fin 2) × (Fin 3 → Fin 8 → Fin 2)
def pack (p : (Ext → Fin 2) × (Fin 3 → Fin 8 → Fin 2)) (v : V9) : Fin 2 :=
  match splitDom.symm v with
  | Sum.inl e => p.1 e
  | Sum.inr ⟨s, k⟩ => p.2 s k

def unpack (a : V9 → Fin 2) : (Ext → Fin 2) × (Fin 3 → Fin 8 → Fin 2) :=
  (fun e => a (splitDom (Sum.inl e)), fun s k => a (splitDom (Sum.inr (s, k))))

def assignEquiv : ((Ext → Fin 2) × (Fin 3 → Fin 8 → Fin 2)) ≃ (V9 → Fin 2) where
  toFun := pack
  invFun := unpack
  left_inv := by
    rintro ⟨e, iv⟩
    ext x
    · simp [unpack, pack]
    · simp [unpack, pack]
  right_inv := by
    intro a
    funext v
    simp only [pack, unpack]
    cases h : splitDom.symm v with
    | inl e =>
      dsimp only
      have hv : splitDom (Sum.inl e) = v := by rw [← h]; exact splitDom.apply_symm_apply v
      rw [hv]
    | inr sk =>
      rcases sk with ⟨s, k⟩
      dsimp only
      have hv : splitDom (Sum.inr (s, k)) = v := by rw [← h]; exact splitDom.apply_symm_apply v
      rw [hv]

-- Vertex factor and path tensor (integer + rational)
def vfZ (x : Bool) (a00 a01 a10 a11 : Fin 2) : ℤ :=
  if x then ((a00.val : ℤ) - a10.val) * ((a01.val : ℤ) - a11.val)
  else ((a00.val : ℤ) - a01.val) * ((a10.val : ℤ) - a11.val)

def pathTermZ (x0 x1 x2 : Bool) (l0 l1 r0 r1 : Fin 2) (iv : Fin 8 → Fin 2) : ℤ :=
  vfZ x0 l0 (iv 0) l1 (iv 1) *
  vfZ x1 (iv 2) (iv 4) (iv 3) (iv 5) *
  vfZ x2 (iv 6) r0 (iv 7) r1 *
  (((iv 0).val : ℤ) - (iv 2).val) * (((iv 1).val : ℤ) - (iv 3).val) *
  (((iv 4).val : ℤ) - (iv 6).val) * (((iv 5).val : ℤ) - (iv 7).val)

def pathTensorFactZ (x0 x1 x2 : Bool) (l0 l1 r0 r1 : Fin 2) : ℤ :=
  ∑ m0 : Fin 2, ∑ m1 : Fin 2, vfZ x0 l0 m0 l1 m1 *
    (∑ u0 : Fin 2, ∑ u1 : Fin 2, ((m0.val : ℤ) - u0.val) * ((m1.val : ℤ) - u1.val) *
      (∑ v0 : Fin 2, ∑ v1 : Fin 2, vfZ x1 u0 v0 u1 v1 *
        (∑ w0 : Fin 2, ∑ w1 : Fin 2, ((v0.val : ℤ) - w0.val) * ((v1.val : ℤ) - w1.val) *
          vfZ x2 w0 r0 w1 r1)))

def pathScaleZ (x0 x1 x2 : Bool) : ℤ :=
  if x0 = false ∧ x1 = false ∧ x2 = false then 1
  else 2 ^ ((if x0 then 1 else 0) + (if x1 then 1 else 0) + (if x2 then 1 else 0) - 1)

def reducedPathZ (y : Bool) (l0 l1 r0 r1 : Fin 2) : ℤ :=
  if y then ((l0.val : ℤ) - l1.val) * ((r0.val : ℤ) - r1.val)
  else ((l0.val : ℤ) - r0.val) * ((l1.val : ℤ) - r1.val)

lemma pathTensorFactZ_eq : ∀ (x0 x1 x2 : Bool) (l0 l1 r0 r1 : Fin 2),
    pathTensorFactZ x0 x1 x2 l0 l1 r0 r1 = pathScaleZ x0 x1 x2 * reducedPathZ (x0 || x1 || x2) l0 l1 r0 r1 := by
  decide

-- Reindex Fin 8 → Fin 2 to 8-tuple of Fin 2
def tuple8Equiv : (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 8 → Fin 2) where
  toFun := fun ⟨m0, m1, u0, u1, v0, v1, w0, w1⟩ k =>
    match k with
    | 0 => m0 | 1 => m1 | 2 => u0 | 3 => u1 | 4 => v0 | 5 => v1 | 6 => w0 | 7 => w1
  invFun := fun f => (f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7)
  left_inv := by rintro ⟨m0, m1, u0, u1, v0, v1, w0, w1⟩; rfl
  right_inv := by intro f; funext k; fin_cases k <;> rfl

lemma sum_pathTermZ_eq (x0 x1 x2 : Bool) (l0 l1 r0 r1 : Fin 2) :
    (∑ iv : Fin 8 → Fin 2, pathTermZ x0 x1 x2 l0 l1 r0 r1 iv) = pathTensorFactZ x0 x1 x2 l0 l1 r0 r1 := by
  rw [← Fintype.sum_equiv tuple8Equiv _ _ (fun _ => rfl)]
  simp only [Fintype.sum_prod_type, pathTermZ, pathTensorFactZ, tuple8Equiv, Equiv.coe_fn_mk]
  refine Finset.sum_congr rfl fun m0 _ => Finset.sum_congr rfl fun m1 _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u0 _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u1 _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun v0 _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun v1 _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun w0 _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun w1 _ => ?_
  ring

-- External factors for p and q
def extProdPZ (e : Ext → Fin 2) : ℤ :=
  ((e (0, false, false)).val - (e (1, false, false)).val) *
  ((e (0, true,  false)).val - (e (2, false, false)).val) *
  ((e (1, true,  false)).val - (e (2, true,  false)).val) *
  ((e (0, false, true)).val  - (e (1, false, true)).val) *
  ((e (0, true,  true)).val  - (e (2, false, true)).val) *
  ((e (1, true,  true)).val  - (e (2, true,  true)).val)

def extProdQZ (e : Ext → Fin 2) : ℤ :=
  ((e (0, false, false)).val - (e (1, false, false)).val) *
  ((e (0, true,  false)).val - (e (2, false, false)).val) *
  ((e (1, true,  false)).val - (e (2, true,  false)).val) *
  ((e (0, false, true)).val  - (e (2, true,  true)).val) *
  ((e (0, true,  true)).val  - (e (1, true,  true)).val) *
  ((e (1, false, true)).val  - (e (2, false, true)).val)

-- Collapse 4-port reducedPath sum to 2-bit sum
def flip2 : Fin 2 → Fin 2
  | 0 => 1
  | 1 => 0

def pairVal (y : Bool) (a b : Fin 2) : Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
  if y then (a, flip2 a, b, flip2 b) else (a, b, flip2 a, flip2 b)

def pairSign (a b : Fin 2) : ℤ :=
  (if a = 0 then -1 else 1) * (if b = 0 then -1 else 1)

lemma sum_reducedPath_collapse (y : Bool) (g : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℤ) :
    (∑ l0 : Fin 2, ∑ l1 : Fin 2, ∑ r0 : Fin 2, ∑ r1 : Fin 2, reducedPathZ y l0 l1 r0 r1 * g l0 l1 r0 r1) =
    ∑ a : Fin 2, ∑ b : Fin 2,
      let t := pairVal y a b
      pairSign a b * g t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  cases y <;> simp only [Fin.sum_univ_two, reducedPathZ, pairVal, pairSign, flip2,
    Fin.val_zero, Fin.val_one, Bool.false_eq_true, ↓reduceIte, one_ne_zero] <;> norm_num <;> ring

-- 64-term exact external sum
def mkExtFrom6 (y0 y1 y2 : Bool) (a0 b0 a1 b1 a2 b2 : Fin 2) : Ext → Fin 2 := fun ⟨s, r, side⟩ =>
  let t := match s with
    | 0 => pairVal y0 a0 b0
    | 1 => pairVal y1 a1 b1
    | 2 => pairVal y2 a2 b2
  match r, side with
  | false, false => t.1
  | true,  false => t.2.1
  | false, true  => t.2.2.1
  | true,  true  => t.2.2.2

def extSum6 (y0 y1 y2 : Bool) : ℤ :=
  ∑ a0 : Fin 2, ∑ b0 : Fin 2, ∑ a1 : Fin 2, ∑ b1 : Fin 2, ∑ a2 : Fin 2, ∑ b2 : Fin 2,
    pairSign a0 b0 * pairSign a1 b1 * pairSign a2 b2 *
      (extProdPZ (mkExtFrom6 y0 y1 y2 a0 b0 a1 b1 a2 b2) + extProdQZ (mkExtFrom6 y0 y1 y2 a0 b0 a1 b1 a2 b2))

lemma extSum6_eq : ∀ y0 y1 y2 : Bool,
    extSum6 y0 y1 y2 = if y0 = false ∧ y1 = false ∧ y2 = false then 6 else 0 := by
  decide

-- Reindex Ext → Fin 2 to 3 × 4 bits
def extTupleEquiv :
    ((Fin 2 × Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2 × Fin 2)) ≃ (Ext → Fin 2) where
  toFun := fun ⟨t0, t1, t2⟩ ⟨s, r, side⟩ =>
    let t := match s with | 0 => t0 | 1 => t1 | 2 => t2
    match r, side with
    | false, false => t.1
    | true,  false => t.2.1
    | false, true  => t.2.2.1
    | true,  true  => t.2.2.2
  invFun := fun e =>
    ((e (0, false, false), e (0, true, false), e (0, false, true), e (0, true, true)),
     (e (1, false, false), e (1, true, false), e (1, false, true), e (1, true, true)),
     (e (2, false, false), e (2, true, false), e (2, false, true), e (2, true, true)))
  left_inv := by rintro ⟨⟨_,_,_,_⟩, ⟨_,_,_,_⟩, ⟨_,_,_,_⟩⟩; rfl
  right_inv := by
    intro e; funext ⟨s, r, side⟩
    fin_cases s <;> cases r <;> cases side <;> rfl

lemma sum_prod4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (g : α × β × γ × δ → ℤ) :
    (∑ x : α × β × γ × δ, g x) = ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, g (a, b, c, d) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type]

lemma extSum_full_eq (y0 y1 y2 : Bool) :
    (∑ e : Ext → Fin 2,
      (extProdPZ e + extProdQZ e) *
      reducedPathZ y0 (e (0, false, false)) (e (0, true, false)) (e (0, false, true)) (e (0, true, true)) *
      reducedPathZ y1 (e (1, false, false)) (e (1, true, false)) (e (1, false, true)) (e (1, true, true)) *
      reducedPathZ y2 (e (2, false, false)) (e (2, true, false)) (e (2, false, true)) (e (2, true, true))) =
    extSum6 y0 y1 y2 := by
  rw [← Fintype.sum_equiv extTupleEquiv _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ t0 : Fin 2 × Fin 2 × Fin 2 × Fin 2,
      (∑ y : (Fin 2 × Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2 × Fin 2),
        (extProdPZ (extTupleEquiv (t0, y)) + extProdQZ (extTupleEquiv (t0, y))) *
        reducedPathZ y0 (extTupleEquiv (t0, y) (0, false, false)) (extTupleEquiv (t0, y) (0, true, false))
          (extTupleEquiv (t0, y) (0, false, true)) (extTupleEquiv (t0, y) (0, true, true)) *
        reducedPathZ y1 (extTupleEquiv (t0, y) (1, false, false)) (extTupleEquiv (t0, y) (1, true, false))
          (extTupleEquiv (t0, y) (1, false, true)) (extTupleEquiv (t0, y) (1, true, true)) *
        reducedPathZ y2 (extTupleEquiv (t0, y) (2, false, false)) (extTupleEquiv (t0, y) (2, true, false))
          (extTupleEquiv (t0, y) (2, false, true)) (extTupleEquiv (t0, y) (2, true, true))) =
      ∑ t1 : Fin 2 × Fin 2 × Fin 2 × Fin 2, ∑ t2 : Fin 2 × Fin 2 × Fin 2 × Fin 2,
        (extProdPZ (extTupleEquiv (t0, t1, t2)) + extProdQZ (extTupleEquiv (t0, t1, t2))) *
        reducedPathZ y0 t0.1 t0.2.1 t0.2.2.1 t0.2.2.2 *
        reducedPathZ y1 t1.1 t1.2.1 t1.2.2.1 t1.2.2.2 *
        reducedPathZ y2 t2.1 t2.2.1 t2.2.2.1 t2.2.2.2 := fun t0 => Fintype.sum_prod_type _
  rw [Finset.sum_congr rfl (fun t0 _ => hsplit t0)]
  rw [sum_prod4]
  have hrw : ∀ l00 l01 r00 r01 : Fin 2,
      (∑ t1 : Fin 2 × Fin 2 × Fin 2 × Fin 2, ∑ t2 : Fin 2 × Fin 2 × Fin 2 × Fin 2,
        (extProdPZ (extTupleEquiv ((l00, l01, r00, r01), t1, t2)) +
         extProdQZ (extTupleEquiv ((l00, l01, r00, r01), t1, t2))) *
        reducedPathZ y0 l00 l01 r00 r01 *
        reducedPathZ y1 t1.1 t1.2.1 t1.2.2.1 t1.2.2.2 *
        reducedPathZ y2 t2.1 t2.2.1 t2.2.2.1 t2.2.2.2) =
      reducedPathZ y0 l00 l01 r00 r01 *
        (∑ l10 : Fin 2, ∑ l11 : Fin 2, ∑ r10 : Fin 2, ∑ r11 : Fin 2,
          reducedPathZ y1 l10 l11 r10 r11 *
            (∑ l20 : Fin 2, ∑ l21 : Fin 2, ∑ r20 : Fin 2, ∑ r21 : Fin 2,
              reducedPathZ y2 l20 l21 r20 r21 *
                (extProdPZ (extTupleEquiv ((l00, l01, r00, r01), (l10, l11, r10, r11), (l20, l21, r20, r21))) +
                 extProdQZ (extTupleEquiv ((l00, l01, r00, r01), (l10, l11, r10, r11), (l20, l21, r20, r21)))))) := by
    intro l00 l01 r00 r01
    rw [sum_prod4]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l10 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l11 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r10 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r11 _ => ?_
    rw [sum_prod4]
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l20 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l21 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r20 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r21 _ => ?_
    ring
  trans (∑ l00 : Fin 2, ∑ l01 : Fin 2, ∑ r00 : Fin 2, ∑ r01 : Fin 2,
    reducedPathZ y0 l00 l01 r00 r01 *
      (∑ l10 : Fin 2, ∑ l11 : Fin 2, ∑ r10 : Fin 2, ∑ r11 : Fin 2,
        reducedPathZ y1 l10 l11 r10 r11 *
          (∑ l20 : Fin 2, ∑ l21 : Fin 2, ∑ r20 : Fin 2, ∑ r21 : Fin 2,
            reducedPathZ y2 l20 l21 r20 r21 *
              (extProdPZ (extTupleEquiv ((l00, l01, r00, r01), (l10, l11, r10, r11), (l20, l21, r20, r21))) +
               extProdQZ (extTupleEquiv ((l00, l01, r00, r01), (l10, l11, r10, r11), (l20, l21, r20, r21)))))))
  · refine Finset.sum_congr rfl fun l00 _ => Finset.sum_congr rfl fun l01 _ =>
      Finset.sum_congr rfl fun r00 _ => Finset.sum_congr rfl fun r01 _ => ?_
    exact hrw l00 l01 r00 r01
  rw [sum_reducedPath_collapse y0]
  simp only [sum_reducedPath_collapse y1, sum_reducedPath_collapse y2]
  unfold extSum6
  refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun b0 _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a1 _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a2 _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b2 _ => ?_
  have heq : extTupleEquiv (pairVal y0 a0 b0, pairVal y1 a1 b1, pairVal y2 a2 b2) =
      mkExtFrom6 y0 y1 y2 a0 b0 a1 b1 a2 b2 := by
    funext ⟨s, r, side⟩; fin_cases s <;> cases r <;> cases side <;> rfl
  rw [heq]; ring

-- Connect W_def to factored integer form
def W_def (x : Fin 9 → Bool) (p : Equiv.Perm V9) : ℚ :=
  ∑ a : V9 → Fin 2,
    (∏ i : Fin 9, ∏ b : Bool,
      if x i then ((a (i, false, b)).val : ℚ) - (a (i, true, b)).val
      else ((a (i, b, false)).val : ℚ) - (a (i, b, true)).val) *
    ∏ i : Fin 9, ∏ b : Bool, (((a (p (i, b, false))).val : ℚ) - (a (p (i, b, true))).val)

lemma prod_univ_nine {α : Type*} [CommMonoid α] (f : Fin 9 → α) :
    ∏ i : Fin 9, f i = f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 := by
  have h : (Finset.univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [h]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ac_rfl

lemma prod_bool_vf (x : Bool) (a : Bool → Bool → Fin 2) :
    (∏ b : Bool, if x then ((a false b).val : ℚ) - (a true b).val else ((a b false).val : ℚ) - (a b true).val) =
    ((vfZ x (a false false) (a false true) (a true false) (a true true) : ℤ) : ℚ) := by
  cases x <;> simp only [Fintype.prod_bool, vfZ, Bool.false_eq_true, ↓reduceIte, Int.cast_mul, Int.cast_sub, Int.cast_natCast] <;> ring

lemma W_p_factored (x : Fin 9 → Bool) :
    W_def x pPerm =
      ((∑ e : Ext → Fin 2, extProdPZ e *
        ∏ s : Fin 3, pathTensorFactZ (x ⟨3 * s.val, by omega⟩) (x ⟨3 * s.val + 1, by omega⟩) (x ⟨3 * s.val + 2, by omega⟩)
          (e (s, false, false)) (e (s, true, false)) (e (s, false, true)) (e (s, true, true)) : ℤ) : ℚ) := by
  unfold W_def
  rw [← Fintype.sum_equiv assignEquiv _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hterm : ∀ iv : Fin 3 → Fin 8 → Fin 2,
      (∏ i : Fin 9, ∏ b : Bool,
        if x i then (((assignEquiv (e, iv) (i, false, b)).val : ℚ) - (assignEquiv (e, iv) (i, true, b)).val)
        else (((assignEquiv (e, iv) (i, b, false)).val : ℚ) - (assignEquiv (e, iv) (i, b, true)).val)) *
      (∏ i : Fin 9, ∏ b : Bool, (((assignEquiv (e, iv) (pPerm (i, b, false))).val : ℚ) - (assignEquiv (e, iv) (pPerm (i, b, true))).val)) =
      ((extProdPZ e : ℤ) : ℚ) *
      ∏ s : Fin 3, ((pathTermZ (x ⟨3 * s.val, by omega⟩) (x ⟨3 * s.val + 1, by omega⟩) (x ⟨3 * s.val + 2, by omega⟩)
        (e (s, false, false)) (e (s, true, false)) (e (s, false, true)) (e (s, true, true)) (iv s) : ℤ) : ℚ) := by
    intro iv
    have hvf : ∀ i : Fin 9,
        (∏ b : Bool, if x i then (((assignEquiv (e, iv) (i, false, b)).val : ℚ) - (assignEquiv (e, iv) (i, true, b)).val)
          else (((assignEquiv (e, iv) (i, b, false)).val : ℚ) - (assignEquiv (e, iv) (i, b, true)).val)) =
        ((vfZ (x i) (assignEquiv (e, iv) (i, false, false)) (assignEquiv (e, iv) (i, false, true))
          (assignEquiv (e, iv) (i, true, false)) (assignEquiv (e, iv) (i, true, true)) : ℤ) : ℚ) :=
      fun i => prod_bool_vf (x i) (fun r c => assignEquiv (e, iv) (i, r, c))
    simp_rw [hvf]
    rw [prod_univ_nine, prod_univ_nine, Fin.prod_univ_three]
    simp only [Fintype.prod_bool]
    change ((((vfZ (x 0) (e (0, false, false)) (iv 0 0) (e (0, true, false)) (iv 0 1) : ℤ) : ℚ) *
            ((vfZ (x 1) (iv 0 2) (iv 0 4) (iv 0 3) (iv 0 5) : ℤ) : ℚ) *
            ((vfZ (x 2) (iv 0 6) (e (0, false, true)) (iv 0 7) (e (0, true, true)) : ℤ) : ℚ) *
            ((vfZ (x 3) (e (1, false, false)) (iv 1 0) (e (1, true, false)) (iv 1 1) : ℤ) : ℚ) *
            ((vfZ (x 4) (iv 1 2) (iv 1 4) (iv 1 3) (iv 1 5) : ℤ) : ℚ) *
            ((vfZ (x 5) (iv 1 6) (e (1, false, true)) (iv 1 7) (e (1, true, true)) : ℤ) : ℚ) *
            ((vfZ (x 6) (e (2, false, false)) (iv 2 0) (e (2, true, false)) (iv 2 1) : ℤ) : ℚ) *
            ((vfZ (x 7) (iv 2 2) (iv 2 4) (iv 2 3) (iv 2 5) : ℤ) : ℚ) *
            ((vfZ (x 8) (iv 2 6) (e (2, false, true)) (iv 2 7) (e (2, true, true)) : ℤ) : ℚ)) *
           (((((iv 0 1).val : ℚ) - (iv 0 3).val) * (((iv 0 0).val : ℚ) - (iv 0 2).val)) *
            ((((iv 0 5).val : ℚ) - (iv 0 7).val) * (((iv 0 4).val : ℚ) - (iv 0 6).val)) *
            ((((e (0, true, false)).val : ℚ) - (e (2, false, false)).val) * (((e (0, false, false)).val : ℚ) - (e (1, false, false)).val)) *
            ((((iv 1 1).val : ℚ) - (iv 1 3).val) * (((iv 1 0).val : ℚ) - (iv 1 2).val)) *
            ((((iv 1 5).val : ℚ) - (iv 1 7).val) * (((iv 1 4).val : ℚ) - (iv 1 6).val)) *
            ((((e (0, false, true)).val : ℚ) - (e (1, false, true)).val) * (((e (1, true, false)).val : ℚ) - (e (2, true, false)).val)) *
            ((((iv 2 1).val : ℚ) - (iv 2 3).val) * (((iv 2 0).val : ℚ) - (iv 2 2).val)) *
            ((((iv 2 5).val : ℚ) - (iv 2 7).val) * (((iv 2 4).val : ℚ) - (iv 2 6).val)) *
            ((((e (1, true, true)).val : ℚ) - (e (2, true, true)).val) * (((e (0, true, true)).val : ℚ) - (e (2, false, true)).val)))) =
           ((extProdPZ e : ℤ) : ℚ) *
           (((pathTermZ (x 0) (x 1) (x 2) (e (0, false, false)) (e (0, true, false)) (e (0, false, true)) (e (0, true, true)) (iv 0) : ℤ) : ℚ) *
            ((pathTermZ (x 3) (x 4) (x 5) (e (1, false, false)) (e (1, true, false)) (e (1, false, true)) (e (1, true, true)) (iv 1) : ℤ) : ℚ) *
            ((pathTermZ (x 6) (x 7) (x 8) (e (2, false, false)) (e (2, true, false)) (e (2, false, true)) (e (2, true, true)) (iv 2) : ℤ) : ℚ))
    simp only [extProdPZ, pathTermZ, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    ac_rfl
  let f : Fin 3 → (Fin 8 → Fin 2) → ℚ := fun s v =>
    ((pathTermZ (x ⟨3 * s.val, by omega⟩) (x ⟨3 * s.val + 1, by omega⟩) (x ⟨3 * s.val + 2, by omega⟩)
      (e (s, false, false)) (e (s, true, false)) (e (s, false, true)) (e (s, true, true)) v : ℤ) : ℚ)
  trans ((extProdPZ e : ℤ) : ℚ) * ∑ iv : Fin 3 → Fin 8 → Fin 2, ∏ s : Fin 3, f s (iv s)
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun iv _ => hterm iv
  rw [← Fintype.prod_sum f, Int.cast_mul, Int.cast_prod]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  dsimp only [f]; rw [← Int.cast_sum, sum_pathTermZ_eq]

lemma W_q_factored (x : Fin 9 → Bool) :
    W_def x qPerm =
      ((∑ e : Ext → Fin 2, extProdQZ e *
        ∏ s : Fin 3, pathTensorFactZ (x ⟨3 * s.val, by omega⟩) (x ⟨3 * s.val + 1, by omega⟩) (x ⟨3 * s.val + 2, by omega⟩)
          (e (s, false, false)) (e (s, true, false)) (e (s, false, true)) (e (s, true, true)) : ℤ) : ℚ) := by
  unfold W_def
  rw [← Fintype.sum_equiv assignEquiv _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hterm : ∀ iv : Fin 3 → Fin 8 → Fin 2,
      (∏ i : Fin 9, ∏ b : Bool,
        if x i then (((assignEquiv (e, iv) (i, false, b)).val : ℚ) - (assignEquiv (e, iv) (i, true, b)).val)
        else (((assignEquiv (e, iv) (i, b, false)).val : ℚ) - (assignEquiv (e, iv) (i, b, true)).val)) *
      (∏ i : Fin 9, ∏ b : Bool, (((assignEquiv (e, iv) (qPerm (i, b, false))).val : ℚ) - (assignEquiv (e, iv) (qPerm (i, b, true))).val)) =
      ((extProdQZ e : ℤ) : ℚ) *
      ∏ s : Fin 3, ((pathTermZ (x ⟨3 * s.val, by omega⟩) (x ⟨3 * s.val + 1, by omega⟩) (x ⟨3 * s.val + 2, by omega⟩)
        (e (s, false, false)) (e (s, true, false)) (e (s, false, true)) (e (s, true, true)) (iv s) : ℤ) : ℚ) := by
    intro iv
    have hvf : ∀ i : Fin 9,
        (∏ b : Bool, if x i then (((assignEquiv (e, iv) (i, false, b)).val : ℚ) - (assignEquiv (e, iv) (i, true, b)).val)
          else (((assignEquiv (e, iv) (i, b, false)).val : ℚ) - (assignEquiv (e, iv) (i, b, true)).val)) =
        ((vfZ (x i) (assignEquiv (e, iv) (i, false, false)) (assignEquiv (e, iv) (i, false, true))
          (assignEquiv (e, iv) (i, true, false)) (assignEquiv (e, iv) (i, true, true)) : ℤ) : ℚ) :=
      fun i => prod_bool_vf (x i) (fun r c => assignEquiv (e, iv) (i, r, c))
    simp_rw [hvf]
    rw [prod_univ_nine, prod_univ_nine, Fin.prod_univ_three]
    simp only [Fintype.prod_bool]
    change ((((vfZ (x 0) (e (0, false, false)) (iv 0 0) (e (0, true, false)) (iv 0 1) : ℤ) : ℚ) *
            ((vfZ (x 1) (iv 0 2) (iv 0 4) (iv 0 3) (iv 0 5) : ℤ) : ℚ) *
            ((vfZ (x 2) (iv 0 6) (e (0, false, true)) (iv 0 7) (e (0, true, true)) : ℤ) : ℚ) *
            ((vfZ (x 3) (e (1, false, false)) (iv 1 0) (e (1, true, false)) (iv 1 1) : ℤ) : ℚ) *
            ((vfZ (x 4) (iv 1 2) (iv 1 4) (iv 1 3) (iv 1 5) : ℤ) : ℚ) *
            ((vfZ (x 5) (iv 1 6) (e (1, false, true)) (iv 1 7) (e (1, true, true)) : ℤ) : ℚ) *
            ((vfZ (x 6) (e (2, false, false)) (iv 2 0) (e (2, true, false)) (iv 2 1) : ℤ) : ℚ) *
            ((vfZ (x 7) (iv 2 2) (iv 2 4) (iv 2 3) (iv 2 5) : ℤ) : ℚ) *
            ((vfZ (x 8) (iv 2 6) (e (2, false, true)) (iv 2 7) (e (2, true, true)) : ℤ) : ℚ)) *
           (((((iv 0 1).val : ℚ) - (iv 0 3).val) * (((iv 0 0).val : ℚ) - (iv 0 2).val)) *
            ((((iv 0 5).val : ℚ) - (iv 0 7).val) * (((iv 0 4).val : ℚ) - (iv 0 6).val)) *
            ((((e (0, true, false)).val : ℚ) - (e (2, false, false)).val) * (((e (0, false, false)).val : ℚ) - (e (1, false, false)).val)) *
            ((((iv 1 1).val : ℚ) - (iv 1 3).val) * (((iv 1 0).val : ℚ) - (iv 1 2).val)) *
            ((((iv 1 5).val : ℚ) - (iv 1 7).val) * (((iv 1 4).val : ℚ) - (iv 1 6).val)) *
            ((((e (0, false, true)).val : ℚ) - (e (2, true, true)).val) * (((e (1, true, false)).val : ℚ) - (e (2, true, false)).val)) *
            ((((iv 2 1).val : ℚ) - (iv 2 3).val) * (((iv 2 0).val : ℚ) - (iv 2 2).val)) *
            ((((iv 2 5).val : ℚ) - (iv 2 7).val) * (((iv 2 4).val : ℚ) - (iv 2 6).val)) *
            ((((e (1, false, true)).val : ℚ) - (e (2, false, true)).val) * (((e (0, true, true)).val : ℚ) - (e (1, true, true)).val)))) =
           ((extProdQZ e : ℤ) : ℚ) *
           (((pathTermZ (x 0) (x 1) (x 2) (e (0, false, false)) (e (0, true, false)) (e (0, false, true)) (e (0, true, true)) (iv 0) : ℤ) : ℚ) *
            ((pathTermZ (x 3) (x 4) (x 5) (e (1, false, false)) (e (1, true, false)) (e (1, false, true)) (e (1, true, true)) (iv 1) : ℤ) : ℚ) *
            ((pathTermZ (x 6) (x 7) (x 8) (e (2, false, false)) (e (2, true, false)) (e (2, false, true)) (e (2, true, true)) (iv 2) : ℤ) : ℚ))
    simp only [extProdQZ, pathTermZ, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    ac_rfl
  let f : Fin 3 → (Fin 8 → Fin 2) → ℚ := fun s v =>
    ((pathTermZ (x ⟨3 * s.val, by omega⟩) (x ⟨3 * s.val + 1, by omega⟩) (x ⟨3 * s.val + 2, by omega⟩)
      (e (s, false, false)) (e (s, true, false)) (e (s, false, true)) (e (s, true, true)) v : ℤ) : ℚ)
  trans ((extProdQZ e : ℤ) : ℚ) * ∑ iv : Fin 3 → Fin 8 → Fin 2, ∏ s : Fin 3, f s (iv s)
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun iv _ => hterm iv
  rw [← Fintype.prod_sum f, Int.cast_mul, Int.cast_prod]
  congr 1
  refine Finset.prod_congr rfl fun s _ => ?_
  dsimp only [f]; rw [← Int.cast_sum, sum_pathTermZ_eq]

lemma has_two : ∃ (p q : Equiv.Perm V9) (u v : ℚ),
    (∀ i r, (p (i, r, false)).1 = (p (i, r, true)).1 ∨ G9 (p (i, r, false)).1 (p (i, r, true)).1) ∧
    (∀ i r, (q (i, r, false)).1 = (q (i, r, true)).1 ∨ G9 (q (i, r, false)).1 (q (i, r, true)).1) ∧
    u ≠ 0 ∧ v ≠ 0 ∧
    ∀ x, u * W_def x p + v * W_def x q = if x = (fun _ => false) then 1 else 0 := by
  refine ⟨pPerm, qPerm, 1 / 6, 1 / 6, pPerm_legal, qPerm_legal, by norm_num, by norm_num, ?_⟩
  intro x
  rw [W_p_factored x, W_q_factored x, ← mul_add, ← Int.cast_add, ← Finset.sum_add_distrib]
  set y0 := x 0 || x 1 || x 2
  set y1 := x 3 || x 4 || x 5
  set y2 := x 6 || x 7 || x 8
  set c0 := pathScaleZ (x 0) (x 1) (x 2)
  set c1 := pathScaleZ (x 3) (x 4) (x 5)
  set c2 := pathScaleZ (x 6) (x 7) (x 8)
  have hsum_eq : (∑ e : Ext → Fin 2,
      (extProdPZ e * ∏ s : Fin 3, pathTensorFactZ (x ⟨3 * s.val, by omega⟩) (x ⟨3 * s.val + 1, by omega⟩) (x ⟨3 * s.val + 2, by omega⟩)
          (e (s, false, false)) (e (s, true, false)) (e (s, false, true)) (e (s, true, true)) +
       extProdQZ e * ∏ s : Fin 3, pathTensorFactZ (x ⟨3 * s.val, by omega⟩) (x ⟨3 * s.val + 1, by omega⟩) (x ⟨3 * s.val + 2, by omega⟩)
          (e (s, false, false)) (e (s, true, false)) (e (s, false, true)) (e (s, true, true)))) =
      c0 * c1 * c2 * extSum6 y0 y1 y2 := by
    rw [← extSum_full_eq y0 y1 y2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pathTensorFactZ_eq]
    have h0 : (⟨3 * 0, by omega⟩ : Fin 9) = 0 := rfl
    have h1 : (⟨3 * 0 + 1, by omega⟩ : Fin 9) = 1 := rfl
    have h2 : (⟨3 * 0 + 2, by omega⟩ : Fin 9) = 2 := rfl
    have h3 : (⟨3 * 1, by omega⟩ : Fin 9) = 3 := rfl
    have h4 : (⟨3 * 1 + 1, by omega⟩ : Fin 9) = 4 := rfl
    have h5 : (⟨3 * 1 + 2, by omega⟩ : Fin 9) = 5 := rfl
    have h6 : (⟨3 * 2, by omega⟩ : Fin 9) = 6 := rfl
    have h7 : (⟨3 * 2 + 1, by omega⟩ : Fin 9) = 7 := rfl
    have h8 : (⟨3 * 2 + 2, by omega⟩ : Fin 9) = 8 := rfl
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    dsimp only [y0, y1, y2, c0, c1, c2]
    ring
  rw [hsum_eq, extSum6_eq]
  by_cases hx : x = fun _ => false
  · subst hx
    simp only [↓reduceIte, y0, y1, y2, c0, c1, c2, pathScaleZ, Bool.false_or, and_self]
    norm_num
  · have hy : ¬ (y0 = false ∧ y1 = false ∧ y2 = false) := by
      intro ⟨h0, h1, h2⟩
      apply hx; funext i
      simp only [y0, y1, y2, Bool.or_eq_false_iff] at h0 h1 h2
      fin_cases i <;> tauto
    simp only [hx, hy, ↓reduceIte, mul_zero, Int.cast_zero, mul_zero]

end NotGates_08e0

theorem OG.Scef7bd5ad75fc1e32230b4c9da34d730 : let m := 9
let G (u v : Fin m) := (u.val / 3 = v.val / 3 ∧ (u.val+1 = v.val ∨ v.val+1 = u.val)) ∨
    (u ≠ v ∧ u.val % 3 = v.val % 3 ∧ u.val % 3 ≠ 1)
 let cycle := ∃ f : Equiv.Perm (Fin m), (∀ i, G i (f i)) ∧ ∀ i j, ∃ k : ℕ, (f^[k]) i = j
 let triple := ∃ (P : Fin 3 → List (Fin m)) (a b : Fin 3 → Fin m),
   (List.ofFn P).flatten.Nodup ∧ (∀ v, ∃ i, v ∈ P i) ∧
   (∀ i, (P i).head? = some (a i) ∧ (P i).reverse.head? = some (b i)) ∧
   (∀ i j, i ≠ j → G (a i) (a j) ∧ G (b i) (b j)) ∧
   (∀ (i : Fin 3) (k : ℕ) (u v : Fin m), (P i)[k]? = some u → (P i)[k+1]? = some v → G u v)
 let W := fun (x : Fin m → Bool) (p : Equiv.Perm (Fin m × Bool × Bool)) => ∑ a : Fin m × Bool × Bool → Fin 2, (∏ i : Fin m, ∏ b : Bool, if x i then ((a (i,false,b)).val : ℚ) - (a (i,true,b)).val else ((a (i,b,false)).val : ℚ) - (a (i,b,true)).val) * ∏ i : Fin m, ∏ b : Bool, (((a (p (i,b,false))).val : ℚ) - (a (p (i,b,true))).val)
 let Matching := Equiv.Perm (Fin m × Bool × Bool)
 let legal (p : Matching) := ∀ i r, (p (i,r,false)).1 = (p (i,r,true)).1 ∨ G (p (i,r,false)).1 (p (i,r,true)).1
 let two := ∃ (p q : Matching) (u v : ℚ), legal p ∧ legal q ∧ u ≠ 0 ∧ v ≠ 0 ∧
   ∀ x, u * W x p + v * W x q = if x = (fun _ => false) then 1 else 0
 ¬ cycle ∧ triple ∧ two := by
  exact ⟨NotGates_08e0.not_cycle, NotGates_08e0.has_triple, NotGates_08e0.has_two⟩
