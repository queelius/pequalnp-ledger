import Mathlib

theorem OG.S5169b0b357406470d61e923392cec594 : let n : ℕ := 10
let k : ℕ := 5
let t : ℕ := 16
let A := ℕ × ℕ
let D := ((Finset.range (n+1)).product (Finset.range (n+1))).filter fun a => a.1+a.2 ≤ n
let score := fun a : A => a.1+k*a.2
let lo := D.filter fun a => score a < t
let hi := D.filter fun a => t ≤ score a
let cnt := fun a : A => n.choose a.2 * (n-a.2).choose a.1 * 2^a.1
let mass := fun (S : Finset A) (f : A → ℕ) => ∑ a ∈ S, cnt a * (f a)^2
let edge := fun (f g : A → ℕ) =>
  ∑ a ∈ lo, cnt a * f a *
    ((if score a + 1 = t then 2*(n-a.1-a.2)*g (a.1+1,a.2) else 0) +
     (if t ≤ score a + (k-1) then a.1*g (a.1-1,a.2+1) else 0))
let bound := fun U : ℕ => ∀ a ∈ lo,
  let x := 2*(n-a.1-a.2)*(a.1+1)
  let y := 2*a.1*(a.2+1)
  let z := 2*(a.1+2)*a.2
  (t ≤ score a + (k-1) → y ≤ U) ∧
  (score a + 1 = t → a.1+a.2 < n →
    x+y ≤ U ∧ z ≤ U ∧ (x+y+z)*U ≤ U^2+y*z)
∃ d : ℕ, d ≤ 12 ∧ bound (2^d) ∧
  ∃ f g : A → ℕ, (∀ a ∈ lo, f a ≤ 15) ∧ (∀ a ∈ hi, g a ≤ 15) ∧
    2^d * mass lo f * mass hi g < 2 * (edge f g)^2 := by
  dsimp only
  let D : Finset (ℕ × ℕ) :=
    ((Finset.range 11).product (Finset.range 11)).filter fun a => a.1 + a.2 ≤ 10
  let lo : Finset (ℕ × ℕ) := D.filter fun a => a.1 + 5 * a.2 < 16
  let hi : Finset (ℕ × ℕ) := D.filter fun a => 16 ≤ a.1 + 5 * a.2
  let f : ℕ × ℕ → ℕ := fun a => if a = (5, 2) then 15 else if a = (7, 1) then 11 else 0
  let g : ℕ × ℕ → ℕ := fun a => if a = (4, 3) then 10 else if a = (6, 2) then 15 else 0
  refine ⟨7, by norm_num, by decide, f, g, ?_, ?_, ?_⟩
  · intro a _
    dsimp only [f]
    split_ifs <;> norm_num
  · intro a _
    dsimp only [g]
    split_ifs <;> norm_num
  · have hlo_sub : ({(5, 2), (7, 1)} : Finset (ℕ × ℕ)) ⊆ lo := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp [lo, D]
    have hhi_sub : ({(4, 3), (6, 2)} : Finset (ℕ × ℕ)) ⊆ hi := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp [hi, D]
    have hmlo : (∑ a ∈ lo, Nat.choose 10 a.2 * (10 - a.2).choose a.1 * 2 ^ a.1 * f a ^ 2) =
        ∑ a ∈ ({(5, 2), (7, 1)} : Finset (ℕ × ℕ)),
          Nat.choose 10 a.2 * (10 - a.2).choose a.1 * 2 ^ a.1 * f a ^ 2 := by
      symm
      apply Finset.sum_subset hlo_sub
      intro a _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [f, hnot.1, hnot.2]
    have hmhi : (∑ a ∈ hi, Nat.choose 10 a.2 * (10 - a.2).choose a.1 * 2 ^ a.1 * g a ^ 2) =
        ∑ a ∈ ({(4, 3), (6, 2)} : Finset (ℕ × ℕ)),
          Nat.choose 10 a.2 * (10 - a.2).choose a.1 * 2 ^ a.1 * g a ^ 2 := by
      symm
      apply Finset.sum_subset hhi_sub
      intro a _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [g, hnot.1, hnot.2]
    have hedge : (∑ a ∈ lo, Nat.choose 10 a.2 * (10 - a.2).choose a.1 * 2 ^ a.1 * f a *
          ((if a.1 + 5 * a.2 + 1 = 16 then 2 * (10 - a.1 - a.2) * g (a.1 + 1, a.2) else 0) +
           (if 16 ≤ a.1 + 5 * a.2 + (5 - 1) then a.1 * g (a.1 - 1, a.2 + 1) else 0))) =
        ∑ a ∈ ({(5, 2), (7, 1)} : Finset (ℕ × ℕ)),
          Nat.choose 10 a.2 * (10 - a.2).choose a.1 * 2 ^ a.1 * f a *
            ((if a.1 + 5 * a.2 + 1 = 16 then 2 * (10 - a.1 - a.2) * g (a.1 + 1, a.2) else 0) +
             (if 16 ≤ a.1 + 5 * a.2 + (5 - 1) then a.1 * g (a.1 - 1, a.2 + 1) else 0)) := by
      symm
      apply Finset.sum_subset hlo_sub
      intro a _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [f, hnot.1, hnot.2]
    change 2 ^ 7 *
        (∑ a ∈ lo, Nat.choose 10 a.2 * (10 - a.2).choose a.1 * 2 ^ a.1 * f a ^ 2) *
        (∑ a ∈ hi, Nat.choose 10 a.2 * (10 - a.2).choose a.1 * 2 ^ a.1 * g a ^ 2) <
      2 * (∑ a ∈ lo, Nat.choose 10 a.2 * (10 - a.2).choose a.1 * 2 ^ a.1 * f a *
        ((if a.1 + 5 * a.2 + 1 = 16 then 2 * (10 - a.1 - a.2) * g (a.1 + 1, a.2) else 0) +
         (if 16 ≤ a.1 + 5 * a.2 + (5 - 1) then a.1 * g (a.1 - 1, a.2 + 1) else 0))) ^ 2
    rw [hmlo, hmhi, hedge]
    decide
