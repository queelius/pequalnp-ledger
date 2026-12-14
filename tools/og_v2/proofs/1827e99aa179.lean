import Mathlib

theorem OG.S2138f98e3894eb16cce6f2afbd21c80f : let I := Fin 3
let V := I → ℤ
let M := I → I → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (A : L → M) (r p : Fin 3 → ℕ) =>
  ∃ u v : V, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun t e i => ∑ j, A e i j * t j) x
let out := fun (P : I → Fin 2 → V) (c : I) (u : V) (k : Fin 2) => ∑ i, P c k i * u i
¬ ∃ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
  fit A ![1,1,1] ![1,1,0] ∧ fit B ![1,1,1] ![0,0,1] ∧ (∀ w : List L, (w.filter fun e => e.1.isNone).length ≤ 1 → ∀ c : Fin 3,
    let clean := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
    let score := ∑ k : Fin 2, out P c (run A x w) k * out Q c (run B y w) k
    (¬ clean → score = 0) ∧ (w.length ≤ 3 → clean → score ≠ 0)) ∧ A (none,false) = 0 ∧ B (none,false) = 0 := by
  dsimp only
  rintro ⟨A, B, x, y, P, Q, ⟨uA, vA, hA_nt, _⟩, ⟨uB, vB, hB_nt, _⟩, h, hA0, hB0⟩
  have hA1 : ∀ i j, A (none, true) i j = uA i * vA j := by
    intro i j; simpa [hA0] using hA_nt i j
  have hB1 : ∀ i j, B (none, true) i j = uB i * vB j := by
    intro i j; simpa [hB0] using hB_nt i j
  have hrank1 : ∀ (u v w P_c : Fin 3 → ℤ),
      (∑ i : Fin 3, P_c i * (∑ j : Fin 3, (u i * v j) * w j)) =
      (∑ j : Fin 3, v j * w j) * (∑ i : Fin 3, P_c i * u i) := by
    intro u v w P_c
    calc (∑ i : Fin 3, P_c i * (∑ j : Fin 3, (u i * v j) * w j))
      _ = ∑ i : Fin 3, P_c i * (u i * ∑ j : Fin 3, v j * w j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ j : Fin 3, v j * w j) * (∑ i : Fin 3, P_c i * u i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
  have hfactor : ∀ (d c : Fin 3),
      (∑ k : Fin 2,
        (∑ i : Fin 3, P c k i * (∑ j : Fin 3, A (none, true) i j * (∑ j' : Fin 3, A (some d, false) j j' * x j'))) *
        (∑ i : Fin 3, Q c k i * (∑ j : Fin 3, B (none, true) i j * (∑ j' : Fin 3, B (some d, false) j j' * y j')))) =
      (∑ j : Fin 3, vA j * (∑ j' : Fin 3, A (some d, false) j j' * x j')) *
      (∑ j : Fin 3, vB j * (∑ j' : Fin 3, B (some d, false) j j' * y j')) *
      (∑ k : Fin 2, (∑ i : Fin 3, P c k i * uA i) * (∑ i : Fin 3, Q c k i * uB i)) := by
    intro d c
    simp only [hA1, hB1, hrank1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h00 := (h [(some 0, false), (none, true)] (by decide) 0).2 (by decide) (by decide)
  have h11 := (h [(some 1, false), (none, true)] (by decide) 1).2 (by decide) (by decide)
  have h01 := (h [(some 0, false), (none, true)] (by decide) 1).1 (by decide)
  dsimp only [List.foldl] at h00 h11 h01
  rw [hfactor 0 0] at h00
  rw [hfactor 1 1] at h11
  rw [hfactor 0 1] at h01
  have hα0 : (∑ j : Fin 3, vA j * (∑ j' : Fin 3, A (some 0, false) j j' * x j')) ≠ 0 := by
    intro hz; rw [hz, zero_mul, zero_mul] at h00; exact h00 rfl
  have hβ0 : (∑ j : Fin 3, vB j * (∑ j' : Fin 3, B (some 0, false) j j' * y j')) ≠ 0 := by
    intro hz; rw [hz, mul_zero, zero_mul] at h00; exact h00 rfl
  have hS1 : (∑ k : Fin 2, (∑ i : Fin 3, P 1 k i * uA i) * (∑ i : Fin 3, Q 1 k i * uB i)) ≠ 0 := by
    intro hz; rw [hz, mul_zero] at h11; exact h11 rfl
  exact mul_ne_zero (mul_ne_zero hα0 hβ0) hS1 h01
