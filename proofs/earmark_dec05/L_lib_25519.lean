import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25519_aux

private lemma fin3_eq_of_ne_ne {a b c d : Fin 3} (hbc : b ≠ c) (hab : a ≠ b) (hac : a ≠ c)
    (hdb : d ≠ b) (hdc : d ≠ c) : a = d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private lemma fin3_exists_ne_ne (a b : Fin 3) : ∃ w : Fin 3, w ≠ a ∧ w ≠ b := by
  fin_cases a <;> fin_cases b
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

private lemma fin3_perm_of_inj (f : Fin 3 → Fin 3) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ a, f a = σ a := by
  have hbij : Function.Bijective f := (Finite.injective_iff_bijective).mp hf
  exact ⟨Equiv.ofBijective f hbij, fun _ => rfl⟩

private lemma case_one (c : (Fin 1 → Fin 3) → Fin 3)
    (hc : ∀ p q : Fin 1 → Fin 3, (∀ i : Fin 1, p i ≠ q i) → c p ≠ c q) :
    ∃ (i : Fin 1) (σ : Equiv.Perm (Fin 3)), c = fun p => σ (p i) := by
  let f : Fin 3 → Fin 3 := fun a => c (fun _ => a)
  have hf : Function.Injective f := by
    intro a b hab
    by_contra hne
    exact hc (fun _ => a) (fun _ => b) (fun _ => hne) hab
  obtain ⟨σ, hσ⟩ := fin3_perm_of_inj f hf
  refine ⟨0, σ, ?_⟩
  funext p
  have hp : p = fun _ => p 0 := by funext j; fin_cases j; rfl
  rw [hp]
  exact hσ (p 0)

private lemma fin3_eq_of_ne_other (f : Fin 3 → Fin 3) (hinj : Function.Injective f)
    (x y : Fin 3) (h : ∀ z : Fin 3, z ≠ x → y ≠ f z) : y = f x := by
  have hbij := (Finite.injective_iff_bijective).mp hinj
  obtain ⟨z, hz⟩ := hbij.2 y
  by_cases hzx : z = x
  · subst hzx; exact hz.symm
  · exact absurd hz.symm (h z hzx)

private lemma case_two_grid (g : Fin 3 → Fin 3 → Fin 3)
    (hg : ∀ a1 b1 a2 b2 : Fin 3, a1 ≠ a2 → b1 ≠ b2 → g a1 b1 ≠ g a2 b2) :
    (∃ σ : Equiv.Perm (Fin 3), ∀ a b, g a b = σ a) ∨
    (∃ σ : Equiv.Perm (Fin 3), ∀ a b, g a b = σ b) := by
  have hrow_full : ∀ a0, Function.Injective (g a0) →
      ∃ σ : Equiv.Perm (Fin 3), ∀ a b, g a b = σ b := by
    intro a0 hinj
    obtain ⟨σ, hσ⟩ := fin3_perm_of_inj (g a0) hinj
    refine ⟨σ, fun a b => ?_⟩
    by_cases ha : a = a0
    · subst ha; exact hσ b
    · rw [← hσ b]
      exact fin3_eq_of_ne_other (g a0) hinj b (g a b) (fun b' hb' => hg a b a0 b' ha hb'.symm)
  have hcol_full : ∀ b0, Function.Injective (fun a => g a b0) →
      ∃ σ : Equiv.Perm (Fin 3), ∀ a b, g a b = σ a := by
    intro b0 hinj
    obtain ⟨σ, hσ⟩ := fin3_perm_of_inj (fun a => g a b0) hinj
    refine ⟨σ, fun a b => ?_⟩
    by_cases hb : b = b0
    · subst hb; exact hσ a
    · rw [← hσ a]
      exact fin3_eq_of_ne_other (fun a' => g a' b0) hinj a (g a b)
        (fun a' ha' => hg a b a' b0 ha'.symm hb)
  have hdiag01 : g 0 0 ≠ g 1 1 := hg 0 0 1 1 (by decide) (by decide)
  have hdiag02 : g 0 0 ≠ g 2 2 := hg 0 0 2 2 (by decide) (by decide)
  have hdiag12 : g 1 1 ≠ g 2 2 := hg 1 1 2 2 (by decide) (by decide)
  have h01_ne_22 : g 0 1 ≠ g 2 2 := hg 0 1 2 2 (by decide) (by decide)
  by_cases h01_00 : g 0 1 = g 0 0
  · -- Then col 0 is injective: g 1 0 = g 1 1 and g 2 0 = g 2 2
    have h10_ne_01 : g 1 0 ≠ g 0 0 := by rw [← h01_00]; exact hg 1 0 0 1 (by decide) (by decide)
    have h10_ne_22 : g 1 0 ≠ g 2 2 := hg 1 0 2 2 (by decide) (by decide)
    have h10 : g 1 0 = g 1 1 := fin3_eq_of_ne_ne hdiag02 h10_ne_01 h10_ne_22 hdiag01.symm hdiag12
    have h20_ne_01 : g 2 0 ≠ g 0 0 := by rw [← h01_00]; exact hg 2 0 0 1 (by decide) (by decide)
    have h20_ne_11 : g 2 0 ≠ g 1 1 := hg 2 0 1 1 (by decide) (by decide)
    have h20 : g 2 0 = g 2 2 := fin3_eq_of_ne_ne hdiag01 h20_ne_01 h20_ne_11 hdiag02.symm hdiag12.symm
    left
    apply hcol_full 0
    intro a1 a2 heq
    fin_cases a1 <;> fin_cases a2 <;> simp_all
  · -- Since g 0 1 ≠ g 0 0 and g 0 1 ≠ g 2 2, we must have g 0 1 = g 1 1
    have h01_11 : g 0 1 = g 1 1 := fin3_eq_of_ne_ne hdiag02 h01_00 h01_ne_22 hdiag01.symm hdiag12
    -- Then g 1 0 ≠ g 0 1 (= g 1 1) and g 1 0 ≠ g 2 2, so g 1 0 = g 0 0
    have h10_ne_11 : g 1 0 ≠ g 1 1 := by rw [← h01_11]; exact hg 1 0 0 1 (by decide) (by decide)
    have h10_ne_22 : g 1 0 ≠ g 2 2 := hg 1 0 2 2 (by decide) (by decide)
    have h10 : g 1 0 = g 0 0 := fin3_eq_of_ne_ne hdiag12 h10_ne_11 h10_ne_22 hdiag01 hdiag02
    -- Then g 0 2 ≠ g 1 0 (= g 0 0) and g 0 2 ≠ g 1 1, so g 0 2 = g 2 2
    have h02_ne_00 : g 0 2 ≠ g 0 0 := by rw [← h10]; exact hg 0 2 1 0 (by decide) (by decide)
    have h02_ne_11 : g 0 2 ≠ g 1 1 := hg 0 2 1 1 (by decide) (by decide)
    have h02 : g 0 2 = g 2 2 := fin3_eq_of_ne_ne hdiag01 h02_ne_00 h02_ne_11 hdiag02.symm hdiag12.symm
    right
    apply hrow_full 0
    intro b1 b2 heq
    fin_cases b1 <;> fin_cases b2 <;> simp_all

private lemma case_two (c : (Fin 2 → Fin 3) → Fin 3)
    (hc : ∀ p q : Fin 2 → Fin 3, (∀ i : Fin 2, p i ≠ q i) → c p ≠ c q) :
    ∃ (i : Fin 2) (σ : Equiv.Perm (Fin 3)), c = fun p => σ (p i) := by
  let g : Fin 3 → Fin 3 → Fin 3 := fun a b => c (fun i => if i = 0 then a else b)
  have hg : ∀ a1 b1 a2 b2 : Fin 3, a1 ≠ a2 → b1 ≠ b2 → g a1 b1 ≠ g a2 b2 := by
    intro a1 b1 a2 b2 ha hb
    apply hc
    intro i; fin_cases i <;> simp [ha, hb]
  rcases case_two_grid g hg with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · refine ⟨0, σ, ?_⟩
    funext p
    have hp : p = fun i => if i = 0 then p 0 else p 1 := by
      funext i; fin_cases i <;> rfl
    rw [hp]
    exact hσ (p 0) (p 1)
  · refine ⟨1, σ, ?_⟩
    funext p
    have hp : p = fun i => if i = 0 then p 0 else p 1 := by
      funext i; fin_cases i <;> rfl
    rw [hp]
    exact hσ (p 0) (p 1)

private lemma extend_from_diag {n : ℕ} (c : (Fin n → Fin 3) → Fin 3)
    (hc : ∀ p q : Fin n → Fin 3, (∀ i : Fin n, p i ≠ q i) → c p ≠ c q)
    (u v i0 : Fin n) (hiu : i0 ≠ u) (hiv : i0 ≠ v) (σ : Equiv.Perm (Fin 3))
    (hdiag : ∀ p : Fin n → Fin 3, p u = p v → c p = σ (p i0)) :
    c = fun p => σ (p i0) := by
  funext q
  have hforb : ∀ a' : Fin 3, a' ≠ q i0 → c q ≠ σ a' := by
    intro a' ha'
    obtain ⟨w, hwu, hwv⟩ := fin3_exists_ne_ne (q u) (q v)
    let r : Fin n → Fin 3 := fun t =>
      if t = i0 then a'
      else if t = u ∨ t = v then w
      else q t + 1
    have hru : r u = w := by simp [r, hiu.symm]
    have hrv : r v = w := by simp [r, hiv.symm]
    have hri0 : r i0 = a' := by simp [r]
    have hrdiag : c r = σ a' := by rw [hdiag r (hru.trans hrv.symm), hri0]
    have hdiff : ∀ t : Fin n, q t ≠ r t := by
      intro t
      by_cases ht0 : t = i0
      · subst ht0; simp [r, ha'.symm]
      · by_cases htuv : t = u ∨ t = v
        · rcases htuv with rfl | rfl
          · simp [r, ht0, hwu.symm]
          · simp [r, ht0, hwv.symm]
        · simp only [r, ht0, htuv, ↓reduceIte]
          intro heq
          have hne_step : ∀ a : Fin 3, a ≠ a + 1 := by decide
          exact hne_step (q t) heq
    rw [← hrdiag]
    exact hc q r hdiff
  exact fin3_eq_of_ne_other σ σ.injective (q i0) (c q) hforb

private lemma diag_dictator {m : ℕ}
    (ih : ∀ c : (Fin (m + 2) → Fin 3) → Fin 3,
      (∀ p q, (∀ i, p i ≠ q i) → c p ≠ c q) →
      ∃ (i : Fin (m + 2)) (σ : Equiv.Perm (Fin 3)), c = fun p => σ (p i))
    (c : (Fin (m + 3) → Fin 3) → Fin 3)
    (hc : ∀ p q, (∀ i, p i ≠ q i) → c p ≠ c q)
    (u v : Fin (m + 3)) (huv : u ≠ v) :
    ∃ (i0 : Fin (m + 3)) (σ : Equiv.Perm (Fin 3)),
      ∀ p : Fin (m + 3) → Fin 3, p u = p v → c p = σ (p i0) := by
  let emb : Fin (m + 2) ↪ Fin (m + 3) := Fin.succAboveEmb v
  have hv_notin : ∀ j, emb j ≠ v := fun j => Fin.succAbove_ne v j
  have hu_in : ∃ ju : Fin (m + 2), emb ju = u := by
    obtain ⟨ju, hju⟩ := Fin.exists_succAbove_eq huv
    exact ⟨ju, hju⟩
  obtain ⟨ju, hju⟩ := hu_in
  let lift : (Fin (m + 2) → Fin 3) → (Fin (m + 3) → Fin 3) := fun x t =>
    if ht : t = v then x ju
    else x (Classical.choose (Fin.exists_succAbove_eq ht))
  have hlift_emb : ∀ x j, lift x (emb j) = x j := by
    intro x j
    have hne : emb j ≠ v := hv_notin j
    simp only [lift, hne, ↓reduceDIte]
    have hspec := Classical.choose_spec (Fin.exists_succAbove_eq hne)
    have : Classical.choose (Fin.exists_succAbove_eq hne) = j := Fin.succAbove_right_injective hspec
    rw [this]
  have hlift_v : ∀ x, lift x v = x ju := by intro x; simp [lift]
  have hlift_u : ∀ x, lift x u = x ju := by intro x; rw [← hju, hlift_emb]
  let c' : (Fin (m + 2) → Fin 3) → Fin 3 := fun x => c (lift x)
  have hc' : ∀ x y, (∀ j, x j ≠ y j) → c' x ≠ c' y := by
    intro x y hxy
    apply hc
    intro t
    by_cases ht : t = v
    · subst ht; rw [hlift_v, hlift_v]; exact hxy ju
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ht
      change lift x (emb j) ≠ lift y (emb j)
      rw [hlift_emb, hlift_emb]
      exact hxy j
  obtain ⟨j0, σ, hσ⟩ := ih c' hc'
  refine ⟨emb j0, σ, fun p hpuv => ?_⟩
  let x : Fin (m + 2) → Fin 3 := fun j => p (emb j)
  have hpx : lift x = p := by
    funext t
    by_cases ht : t = v
    · subst ht; rw [hlift_v]; simp [x, hju, hpuv]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ht
      change lift x (emb j) = p (emb j)
      rw [hlift_emb]
  have hval := congrFun hσ x
  dsimp only [c'] at hval
  rw [hpx] at hval
  exact hval

private lemma solve_all : ∀ (k : ℕ), 1 ≤ k →
    ∀ c : (Fin k → Fin 3) → Fin 3,
      (∀ p q : Fin k → Fin 3, (∀ i : Fin k, p i ≠ q i) → c p ≠ c q) →
      ∃ (i : Fin k) (σ : Equiv.Perm (Fin 3)), c = fun p => σ (p i)
  | 0, hk, _, _ => by omega
  | 1, _, c, hc => case_one c hc
  | 2, _, c, hc => case_two c hc
  | m + 3, _, c, hc => by
    have ih := solve_all (m + 2) (by omega)
    let e0 : Fin (m + 3) := ⟨0, by omega⟩
    let e1 : Fin (m + 3) := ⟨1, by omega⟩
    let e2 : Fin (m + 3) := ⟨2, by omega⟩
    obtain ⟨i1, σ1, h1⟩ := diag_dictator ih c hc e0 e1 (by simp [e0, e1, Fin.ext_iff])
    by_cases h1out : i1 ≠ e0 ∧ i1 ≠ e1
    · exact ⟨i1, σ1, extend_from_diag c hc e0 e1 i1 h1out.1 h1out.2 σ1 h1⟩
    obtain ⟨i2, σ2, h2⟩ := diag_dictator ih c hc e0 e2 (by simp [e0, e2, Fin.ext_iff])
    by_cases h2out : i2 ≠ e0 ∧ i2 ≠ e2
    · exact ⟨i2, σ2, extend_from_diag c hc e0 e2 i2 h2out.1 h2out.2 σ2 h2⟩
    obtain ⟨i3, σ3, h3⟩ := diag_dictator ih c hc e1 e2 (by simp [e1, e2, Fin.ext_iff])
    by_cases h3out : i3 ≠ e1 ∧ i3 ≠ e2
    · exact ⟨i3, σ3, extend_from_diag c hc e1 e2 i3 h3out.1 h3out.2 σ3 h3⟩
    -- All three diagonals depend on their merged pair!
    have h1' : ∀ p, p e0 = p e1 → c p = σ1 (p e0) := by
      intro p hp
      have := h1 p hp
      by_cases hi : i1 = e0
      · rwa [hi] at this
      · have hi' : i1 = e1 := by tauto
        rw [hi', ← hp] at this; exact this
    have h2' : ∀ p, p e0 = p e2 → c p = σ2 (p e0) := by
      intro p hp
      have := h2 p hp
      by_cases hi : i2 = e0
      · rwa [hi] at this
      · have hi' : i2 = e2 := by tauto
        rw [hi', ← hp] at this; exact this
    have h3' : ∀ p, p e1 = p e2 → c p = σ3 (p e1) := by
      intro p hp
      have := h3 p hp
      by_cases hi : i3 = e1
      · rwa [hi] at this
      · have hi' : i3 = e2 := by tauto
        rw [hi', ← hp] at this; exact this
    have hσ12 : ∀ a : Fin 3, σ1 a = σ2 a := by
      intro a
      have ha1 := h1' (fun _ => a) rfl
      have ha2 := h2' (fun _ => a) rfl
      exact ha1.symm.trans ha2
    have hσ13 : ∀ a : Fin 3, σ1 a = σ3 a := by
      intro a
      have ha1 := h1' (fun _ => a) rfl
      have ha3 := h3' (fun _ => a) rfl
      exact ha1.symm.trans ha3
    let q : Fin (m + 3) → Fin 3 := fun t =>
      if t = e0 then 0 else if t = e1 then 1 else if t = e2 then 2 else 0
    let r1 : Fin (m + 3) → Fin 3 := fun t =>
      if t = e0 then 2 else if t = e1 then 2 else if t = e2 then 0 else 1
    let r2 : Fin (m + 3) → Fin 3 := fun t =>
      if t = e0 then 1 else if t = e1 then 0 else if t = e2 then 1 else 1
    let r3 : Fin (m + 3) → Fin 3 := fun t =>
      if t = e0 then 1 else if t = e1 then 0 else if t = e2 then 0 else 1
    have hne01 : e0 ≠ e1 := by simp [e0, e1, Fin.ext_iff]
    have hne02 : e0 ≠ e2 := by simp [e0, e2, Fin.ext_iff]
    have hne12 : e1 ≠ e2 := by simp [e1, e2, Fin.ext_iff]
    have hc1 : c q ≠ σ1 2 := by
      have hr1 : c r1 = σ1 2 := by
        have hp : r1 e0 = r1 e1 := by simp [r1, hne01, hne01.symm]
        simpa [r1] using h1' r1 hp
      rw [← hr1]
      apply hc
      intro t
      by_cases h0 : t = e0
      · subst h0; simp [q, r1]
      · by_cases h1t : t = e1
        · subst h1t; simp [q, r1, h0]
        · by_cases h2t : t = e2
          · subst h2t; simp [q, r1, h0, h1t]
          · simp [q, r1, h0, h1t, h2t]
    have hc2 : c q ≠ σ1 1 := by
      have hr2 : c r2 = σ1 1 := by
        have hp : r2 e0 = r2 e2 := by simp [r2, hne02, hne02.symm, hne12.symm]
        have := h2' r2 hp
        rw [← hσ12] at this
        simpa [r2] using this
      rw [← hr2]
      apply hc
      intro t
      by_cases h0 : t = e0
      · subst h0; simp [q, r2]
      · by_cases h1t : t = e1
        · subst h1t; simp [q, r2, h0]
        · by_cases h2t : t = e2
          · subst h2t; simp [q, r2, h0, h1t]
          · simp [q, r2, h0, h1t, h2t]
    have hc3 : c q ≠ σ1 0 := by
      have hr3 : c r3 = σ1 0 := by
        have hp : r3 e1 = r3 e2 := by simp [r3, hne01.symm, hne02.symm, hne12, hne12.symm]
        have := h3' r3 hp
        rw [← hσ13] at this
        simpa [r3, hne01.symm] using this
      rw [← hr3]
      apply hc
      intro t
      by_cases h0 : t = e0
      · subst h0; simp [q, r3]
      · by_cases h1t : t = e1
        · subst h1t; simp [q, r3, h0]
        · by_cases h2t : t = e2
          · subst h2t; simp [q, r3, h0, h1t]
          · simp [q, r3, h0, h1t, h2t]
    exfalso
    have hall3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases hall3 (σ1.symm (c q)) with h | h | h
    · exact hc3 (by rw [← h, Equiv.apply_symm_apply])
    · exact hc2 (by rw [← h, Equiv.apply_symm_apply])
    · exact hc1 (by rw [← h, Equiv.apply_symm_apply])

end PEqualNP.Outside.L_lib_25519_aux

theorem PEqualNP.Outside.L_lib_25519 : ∀ (m l : ℕ) (r : Fin m → Fin l → Fin 3) (t : Fin l → Fin 3),
  (∃ c : (Fin m → Fin 3) → Fin 3,
      (∀ x y : Fin m → Fin 3, (∀ i, x i ≠ y i) → c x ≠ c y) ∧
      ∀ j : Fin l, c (fun i => r i j) = t j) ↔
    ∃ (i : Fin m) (π : Equiv.Perm (Fin 3)), ∀ j : Fin l, t j = π (r i j) := by
  intro m l r t
  constructor
  · rintro ⟨c, hc, ht⟩
    cases m with
    | zero =>
      have hne : c (fun i : Fin 0 => Fin.elim0 i) ≠ c (fun i : Fin 0 => Fin.elim0 i) :=
        hc _ _ (fun i => Fin.elim0 i)
      exact (hne rfl).elim
    | succ m' =>
      obtain ⟨i, σ, rfl⟩ := PEqualNP.Outside.L_lib_25519_aux.solve_all (m' + 1) (Nat.succ_pos m') c hc
      exact ⟨i, σ, fun j => (ht j).symm⟩
  · rintro ⟨i, π, ht⟩
    refine ⟨fun x => π (x i), fun x y hxy h => hxy i (π.injective h), fun j => (ht j).symm⟩
