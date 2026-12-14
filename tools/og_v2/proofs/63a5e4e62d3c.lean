import Mathlib

namespace Transfers63a5

abbrev N := Fin 17
abbrev M := Matrix N N ℤ

def E (r c : N) (v : ℤ) : M := Matrix.single r c v

def fixed (es : List (N × N × ℤ)) : M :=
  (es.map fun t => E t.1 t.2.1 t.2.2).sum

def evalEdges (es : List (N × N × ℤ)) (i j : N) : ℤ :=
  (es.map fun t => if t.1 = i ∧ t.2.1 = j then t.2.2 else 0).sum

lemma E_apply (r c : N) (v : ℤ) (i j : N) :
    E r c v i j = if r = i ∧ c = j then v else 0 := by
  unfold E
  by_cases h1 : r = i <;> by_cases h2 : c = j
  · subst h1; subst h2; simp [Matrix.single]
  · subst h1; simp [Matrix.single, Ne.symm h2]
  · simp [Matrix.single, Ne.symm h1]
  · simp [Matrix.single, Ne.symm h1]

lemma fixed_apply (es : List (N × N × ℤ)) (i j : N) :
    fixed es i j = evalEdges es i j := by
  unfold fixed evalEdges
  induction es with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.add_apply, ih, E_apply]

lemma pow_strict_lower (D : M) (hlow : ∀ i j : N, D i j ≠ 0 → j.val < i.val) :
    ∀ (k : ℕ) (i j : N), (D ^ k) i j ≠ 0 → j.val + k ≤ i.val := by
  intro k
  induction k with
  | zero =>
    intro i j h
    rw [pow_zero] at h
    by_cases hij : i = j
    · subst hij; omega
    · exact absurd (Matrix.one_apply_ne hij) h
  | succ k ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply] at h
    have hex : ∃ m : N, (D ^ k) i m * D m j ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact h (Finset.sum_eq_zero fun m _ => hall m)
    rcases hex with ⟨m, hm⟩
    have h1 : (D ^ k) i m ≠ 0 := left_ne_zero_of_mul hm
    have h2 : D m j ≠ 0 := right_ne_zero_of_mul hm
    have hk := ih i m h1
    have hd := hlow m j h2
    omega

lemma pow17_eq_zero (D : M) (hlow : ∀ i j : N, D i j ≠ 0 → j.val < i.val) :
    D ^ 17 = 0 := by
  ext i j
  by_contra h
  have := pow_strict_lower D hlow 17 i j h
  omega

lemma geom_mul_one_sub (D : M) (h17 : D ^ 17 = 0) :
    (∑ k ∈ Finset.range 17, D ^ k) * (1 - D) = 1 := by
  rw [mul_sub, mul_one, Finset.sum_mul]
  have hshift : (∑ k ∈ Finset.range 17, D ^ k * D) = ∑ k ∈ Finset.range 17, D ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]
  rw [hshift]
  have htel : ∀ n : ℕ, (∑ k ∈ Finset.range n, D ^ k) - (∑ k ∈ Finset.range n, D ^ (k + 1)) = 1 - D ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc ((∑ k ∈ Finset.range n, D ^ k) + D ^ n) - ((∑ k ∈ Finset.range n, D ^ (k + 1)) + D ^ (n + 1))
          = ((∑ k ∈ Finset.range n, D ^ k) - (∑ k ∈ Finset.range n, D ^ (k + 1))) + D ^ n - D ^ (n + 1) := by abel
        _ = (1 - D ^ n) + D ^ n - D ^ (n + 1) := by rw [ih]
        _ = 1 - D ^ (n + 1) := by abel
  rw [htel 17, h17, sub_zero]

lemma mulVec_geom_eq (D : M) (hlow : ∀ i j : N, D i j ≠ 0 → j.val < i.val)
    (u0 u1 : N → ℤ)
    (h0 : ∀ i : N, u0 i - ∑ j : N, D i j * u0 j = if i = 0 then 1 else 0)
    (h1 : ∀ i : N, u1 i - ∑ j : N, D i j * u1 j = if i = 1 then 1 else 0)
    (x y : ℤ) :
    (∑ k ∈ Finset.range 17, D ^ k).mulVec (fun i => if i = 0 then x else if i = 1 then y else 0) =
    fun i => x * u0 i + y * u1 i := by
  let u : N → ℤ := fun i => x * u0 i + y * u1 i
  have hlin : (1 - D).mulVec u = fun i => if i = 0 then x else if i = 1 then y else 0 := by
    ext i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    simp only [Matrix.mulVec, dotProduct, u]
    have hsplit : (∑ j : N, D i j * (x * u0 j + y * u1 j)) =
        x * (∑ j : N, D i j * u0 j) + y * (∑ j : N, D i j * u1 j) := by
      have : ∀ j : N, D i j * (x * u0 j + y * u1 j) = x * (D i j * u0 j) + y * (D i j * u1 j) :=
        fun j => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hi0 := h0 i
    have hi1 := h1 i
    have hcalc : (x * u0 i + y * u1 i) - (x * (∑ j : N, D i j * u0 j) + y * (∑ j : N, D i j * u1 j)) =
        x * (u0 i - ∑ j : N, D i j * u0 j) + y * (u1 i - ∑ j : N, D i j * u1 j) := by ring
    rw [hcalc, hi0, hi1]
    by_cases hiz : i = 0
    · subst hiz; simp
    · by_cases hio : i = 1
      · subst hio; simp
      · simp [hiz, hio]
  rw [← hlin, Matrix.mulVec_mulVec, geom_mul_one_sub D (pow17_eq_zero D hlow), Matrix.one_mulVec]

-- Explicit edge lists matching the theorem
def esA : List (N × N × ℤ) :=
  [(2,0,1),(4,0,1),(4,1,-1),(6,0,1),(6,5,-1),(8,7,-1),
   (14,3,1),(14,7,1),(14,9,1),(15,14,1),(15,7,1),(16,14,1),(16,5,1)]

def esB : List (N × N × ℤ) :=
  [(4,0,1),(5,1,1),(6,0,1),(6,4,1),(6,1,-1),
   (8,0,1),(8,1,-1),(8,5,-1),(8,7,-1),(12,0,1),(12,9,1),(13,4,1),(13,12,1),
   (14,1,1),(14,5,1),(14,7,1),(15,13,1),(15,12,1),(15,9,1),
   (16,14,1),(16,7,1),(16,0,-1),(16,9,1)]

def es1 : List (N × N × ℤ) := esA ++ [(5,4,1)]
def es2 : List (N × N × ℤ) := esA ++ [(5,4,1),(7,6,1)]
def es3 : List (N × N × ℤ) := esB ++ [(9,8,1)]
def es4 : List (N × N × ℤ) := esB ++ [(9,8,1),(7,6,1)]

lemma fixed_append (l1 l2 : List (N × N × ℤ)) :
    fixed (l1 ++ l2) = fixed l1 + fixed l2 := by
  unfold fixed; simp [List.map_append, List.sum_append]

lemma D1_eq : fixed esA + E 5 4 1 = fixed es1 := by
  unfold es1; rw [fixed_append]; unfold fixed; simp

lemma D2_eq : fixed esA + E 5 4 1 + E 7 6 1 = fixed es2 := by
  unfold es2; rw [fixed_append]; unfold fixed; simp [add_assoc]

lemma D3_eq : fixed esB + E 9 8 1 = fixed es3 := by
  unfold es3; rw [fixed_append]; unfold fixed; simp

lemma D4_eq : fixed esB + E 9 8 1 + E 7 6 1 = fixed es4 := by
  unfold es4; rw [fixed_append]; unfold fixed; simp [add_assoc]

-- Exact inverse columns u0, u1 for each of the 4 strictly lower-triangular matrices
def u1_0 : N → ℤ := ![1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def u1_1 : N → ℤ := ![0, 1, 0, 0, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]

def u2_0 : N → ℤ := ![1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
def u2_1 : N → ℤ := ![0, 1, 0, 0, -1, -1, 1, 1, -1, 0, 0, 0, 0, 0, 1, 2, 0]

def u3_0 : N → ℤ := ![1, 0, 0, 0, 1, 0, 2, 0, 1, 1, 0, 0, 2, 3, 0, 6, 0]
def u3_1 : N → ℤ := ![0, 1, 0, 0, 0, 1, -1, 0, -2, -2, 0, 0, -2, -2, 2, -6, 0]

def u4_0 : N → ℤ := ![1, 0, 0, 0, 1, 0, 2, 2, -1, -1, 0, 0, 0, 1, 2, 0, 2]
def u4_1 : N → ℤ := ![0, 1, 0, 0, 0, 1, -1, -1, -1, -1, 0, 0, -1, -1, 1, -3, -1]

-- Fast pure-decide verification on evalEdges (zero decide +kernel!)
lemma es_low (es : List (N × N × ℤ)) (h : es.all fun t => decide (t.2.1.val < t.1.val)) :
    ∀ i j : N, evalEdges es i j ≠ 0 → j.val < i.val := by
  intro i j hne
  by_contra hge
  apply hne
  unfold evalEdges
  have hz : ∀ t ∈ es, (if t.1 = i ∧ t.2.1 = j then t.2.2 else 0) = 0 := by
    intro t ht
    have hlt : t.2.1.val < t.1.val := of_decide_eq_true ((List.all_eq_true.mp h) t ht)
    split_ifs with heq
    · rcases heq with ⟨rfl, rfl⟩; exact absurd hlt hge
    · rfl
  exact List.sum_eq_zero (fun z hz' => by
    rcases List.mem_map.mp hz' with ⟨t, ht, rfl⟩
    exact hz t ht)

lemma sum_evalEdges_mul (es : List (N × N × ℤ)) (u : N → ℤ) (i : N) :
    (∑ j : N, evalEdges es i j * u j) = (es.map fun t => if t.1 = i then t.2.2 * u t.2.1 else 0).sum := by
  unfold evalEdges
  induction es with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    by_cases h1 : hd.1 = i
    · subst h1
      simp only [true_and, if_true]
      rw [Finset.sum_eq_single hd.2.1]
      · simp
      · intro j _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp [h1]

lemma check_case (es : List (N × N × ℤ)) (u0 u1 : N → ℤ) (o15_0 o15_1 o16_0 o16_1 : ℤ)
    (hlow_b : es.all fun t => decide (t.2.1.val < t.1.val))
    (h0_b : ∀ i : N, u0 i - (es.map fun t => if t.1 = i then t.2.2 * u0 t.2.1 else 0).sum = if i = 0 then 1 else 0)
    (h1_b : ∀ i : N, u1 i - (es.map fun t => if t.1 = i then t.2.2 * u1 t.2.1 else 0).sum = if i = 1 then 1 else 0)
    (h15_0 : u0 15 = o15_0) (h15_1 : u1 15 = o15_1)
    (h16_0 : u0 16 = o16_0) (h16_1 : u1 16 = o16_1)
    (x y : ℤ) :
    let out := (∑ k ∈ Finset.range 17, (fixed es) ^ k).mulVec
      (fun i => if i = 0 then x else if i = 1 then y else 0)
    (out 15, out 16) = (x * o15_0 + y * o15_1, x * o16_0 + y * o16_1) := by
  have hlow : ∀ i j : N, fixed es i j ≠ 0 → j.val < i.val := by
    intro i j h; rw [fixed_apply] at h; exact es_low es hlow_b i j h
  have h0 : ∀ i : N, u0 i - ∑ j : N, fixed es i j * u0 j = if i = 0 then 1 else 0 := by
    intro i; simp_rw [fixed_apply]; rw [sum_evalEdges_mul]; exact h0_b i
  have h1 : ∀ i : N, u1 i - ∑ j : N, fixed es i j * u1 j = if i = 1 then 1 else 0 := by
    intro i; simp_rw [fixed_apply]; rw [sum_evalEdges_mul]; exact h1_b i
  dsimp only
  rw [mulVec_geom_eq (fixed es) hlow u0 u1 h0 h1 x y]
  dsimp only
  rw [h15_0, h15_1, h16_0, h16_1]

lemma case1 (x y : ℤ) :
    let out := (∑ k ∈ Finset.range 17, (fixed es1) ^ k).mulVec
      (fun i => if i = 0 then x else if i = 1 then y else 0)
    (out 15, out 16) = (0, x - y) := by
  have h := check_case es1 u1_0 u1_1 0 0 1 (-1) (by decide) (by decide) (by decide) rfl rfl rfl rfl x y
  dsimp only at h ⊢; rw [h]; ext <;> ring

lemma case2 (x y : ℤ) :
    let out := (∑ k ∈ Finset.range 17, (fixed es2) ^ k).mulVec
      (fun i => if i = 0 then x else if i = 1 then y else 0)
    (out 15, out 16) = (2 * y, x) := by
  have h := check_case es2 u2_0 u2_1 0 2 1 0 (by decide) (by decide) (by decide) rfl rfl rfl rfl x y
  dsimp only at h ⊢; rw [h]; ext <;> ring

lemma case3 (x y : ℤ) :
    let out := (∑ k ∈ Finset.range 17, (fixed es3) ^ k).mulVec
      (fun i => if i = 0 then x else if i = 1 then y else 0)
    (out 15, out 16) = (6 * x - 6 * y, 0) := by
  have h := check_case es3 u3_0 u3_1 6 (-6) 0 0 (by decide) (by decide) (by decide) rfl rfl rfl rfl x y
  dsimp only at h ⊢; rw [h]; ext <;> ring

lemma case4 (x y : ℤ) :
    let out := (∑ k ∈ Finset.range 17, (fixed es4) ^ k).mulVec
      (fun i => if i = 0 then x else if i = 1 then y else 0)
    (out 15, out 16) = (-3 * y, 2 * x - y) := by
  have h := check_case es4 u4_0 u4_1 0 (-3) 2 (-1) (by decide) (by decide) (by decide) rfl rfl rfl rfl x y
  dsimp only at h ⊢; rw [h]; ext <;> ring

end Transfers63a5

theorem OG.S27a2618d5edd28fd516df326bc4ed7d9 : let N := Fin 17
let M := Matrix N N ℤ
let E : N → N → ℤ → M := Matrix.single
let fixed := fun es : List (N × N × ℤ) => (es.map fun t => E t.1 t.2.1 t.2.2).sum
let A : M := fixed [(2,0,1),(4,0,1),(4,1,-1),(6,0,1),(6,5,-1),(8,7,-1),
  (14,3,1),(14,7,1),(14,9,1),(15,14,1),(15,7,1),(16,14,1),(16,5,1)]
let B : M := fixed [(4,0,1),(5,1,1),(6,0,1),(6,4,1),(6,1,-1),
  (8,0,1),(8,1,-1),(8,5,-1),(8,7,-1),(12,0,1),(12,9,1),(13,4,1),(13,12,1),
  (14,1,1),(14,5,1),(14,7,1),(15,13,1),(15,12,1),(15,9,1),
  (16,14,1),(16,7,1),(16,0,-1),(16,9,1)]
let ports := fun (D : M) (x y : ℤ) =>
  let out := (∑ k ∈ Finset.range 17, D ^ k).mulVec
    (fun i => if i = 0 then x else if i = 1 then y else 0)
  (out 15, out 16)
∀ x y : ℤ,
  ports (A + E 5 4 1) x y = (0,x-y) ∧
  ports (A + E 5 4 1 + E 7 6 1) x y = (2*y,x) ∧
  ports (B + E 9 8 1) x y = (6*x-6*y,0) ∧
  ports (B + E 9 8 1 + E 7 6 1) x y = (-3*y,2*x-y) := by
  dsimp only
  intro x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := Transfers63a5.case1 x y
    rw [← Transfers63a5.D1_eq] at h
    exact h
  · have h := Transfers63a5.case2 x y
    rw [← Transfers63a5.D2_eq] at h
    exact h
  · have h := Transfers63a5.case3 x y
    rw [← Transfers63a5.D3_eq] at h
    exact h
  · have h := Transfers63a5.case4 x y
    rw [← Transfers63a5.D4_eq] at h
    exact h
