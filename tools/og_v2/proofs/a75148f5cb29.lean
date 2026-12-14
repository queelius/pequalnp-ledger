import Mathlib

theorem OG.S2b4791a57b82cd4747b55ea5bbdb191c : ¬ ((let V := fun n : ℕ => Fin n → ℤ
let M := fun n : ℕ => Fin n → Fin n → ℤ
let L := Option (Fin 3) × Bool
let fit := fun (n : ℕ) (A : L → M n) (r p : Fin 3 → ℕ) =>
  ∃ u v : V n, (∀ i j, A (none,true) i j = A (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → V n) (h : Fin 2 → ℤ), ∀ i j,
    A (some c,false) i j = A (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    A (some c,true) i j = A (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)
let run := fun (n : ℕ) (A : L → M n) (x : V n) (w : List L) =>
  w.foldl (fun t e i => ∑ j, A e i j * t j) x
¬ ∃ (m n : ℕ) (A : L → M m) (B : L → M n) (x : V m) (y : V n) (C : Fin 3 → Fin m → Fin n → ℤ),
  fit m A ![1,1,1] ![1,1,0] ∧ fit n B ![1,1,1] ![1,0,1] ∧
  ∀ w ∈ ([[(some 0,false)], [(some 0,false),(some 1,false)]] : List (List L)), ∀ c : Fin 3,
    ((∑ i : Fin m, ∑ j : Fin n, C c i j * run m A x w i * run n B y w j) ≠ 0 ↔
      ∀ e ∈ w, e.2 = true ∨ e.1 = some c))) := by
  intro h
  apply h
  refine ⟨1, 1,
    fun e _ _ => if e.1 = some 0 then 1 else 0,
    fun _ _ _ => 1,
    fun _ => 1,
    fun _ => 1,
    fun c _ _ => if c = 0 then 1 else 0,
    ?_, ?_, ?_⟩
  · refine ⟨fun _ => 0, fun _ => 0, ?_, ?_⟩
    · intro i j; simp
    · intro c
      fin_cases c
      · refine ⟨fun _ _ => 1, fun _ _ => 1, fun _ => 0, ?_⟩
        intro i j; simp [Fin.sum_univ_two]
      · refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ => 0, ?_⟩
        intro i j; simp [Fin.sum_univ_two]
      · refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ => 0, ?_⟩
        intro i j; simp [Fin.sum_univ_two]
  · refine ⟨fun _ => 0, fun _ => 0, ?_, ?_⟩
    · intro i j; simp
    · intro c
      refine ⟨fun _ _ => 0, fun _ _ => 0, fun _ => 0, ?_⟩
      intro i j; simp [Fin.sum_univ_two]
  · intro w hw c
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · fin_cases c <;> simp
    · fin_cases c <;> simp
