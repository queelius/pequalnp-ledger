import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25505_aux

private lemma solve :
  let Passes : ℕ → ℕ → ℕ → Prop := fun r n m =>
    ∃ W : ℕ → ℕ → Prop,
      (∃ s c : ℕ, W s c) ∧
      (∀ s c : ℕ, W s c → s < n ^ r ∧ c < 3 ^ r) ∧
      (∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
      (∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
        ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
  let Step : ℕ → ℕ → ℕ → (ℕ → ℕ → Prop) → ℕ → ℕ → Prop := fun r n m W s c =>
    s < n ^ r ∧ c < 3 ^ r ∧
    (∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
      (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
    (∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
      ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
  ∀ (r n m : ℕ),
    (∀ W W' : ℕ → ℕ → Prop, (∀ s c, W s c → W' s c) → ∀ s c, Step r n m W s c → Step r n m W' s c) ∧
    ∃ G : ℕ → ℕ → Prop,
      (∀ s c, G s c → Step r n m G s c) ∧
      (∀ W : ℕ → ℕ → Prop, (∀ s c, W s c → Step r n m W s c) → ∀ s c, W s c → G s c) ∧
      (∀ s c, Step r n m G s c ↔ G s c) ∧
      ((∃ s c, G s c) ↔ Passes r n m) := by
  intro Passes Step r n m
  have hmono : ∀ W W' : ℕ → ℕ → Prop, (∀ s c, W s c → W' s c) →
      ∀ s c, Step r n m W s c → Step r n m W' s c := by
    intro W W' hsub s c ⟨hs, hc, hok, hmove⟩
    refine ⟨hs, hc, hok, fun a v ha1 har hv => ?_⟩
    obtain ⟨k, hk, hW⟩ := hmove a v ha1 har hv
    exact ⟨k, hk, hsub _ _ hW⟩
  refine ⟨hmono, ?_⟩
  let G : ℕ → ℕ → Prop := fun s c => ∃ W : ℕ → ℕ → Prop, (∀ s' c', W s' c' → Step r n m W s' c') ∧ W s c
  have hG_max : ∀ W : ℕ → ℕ → Prop, (∀ s c, W s c → Step r n m W s c) → ∀ s c, W s c → G s c :=
    fun W hW s c hsc => ⟨W, hW, hsc⟩
  have hG_post : ∀ s c, G s c → Step r n m G s c := by
    rintro s c ⟨W, hW, hsc⟩
    exact hmono W G (hG_max W hW) s c (hW s c hsc)
  have hG_fix : ∀ s c, Step r n m G s c ↔ G s c := by
    intro s c
    constructor
    · intro hSG
      refine ⟨Step r n m G, ?_, hSG⟩
      intro s' c' hs'
      exact hmono G (Step r n m G) hG_post s' c' hs'
    · exact hG_post s c
  refine ⟨G, hG_post, hG_max, hG_fix, ?_⟩
  constructor
  · intro hne
    refine ⟨G, hne, ?_, ?_, ?_⟩
    · intro s c hG; exact ⟨(hG_post s c hG).1, (hG_post s c hG).2.1⟩
    · intro s c hG; exact (hG_post s c hG).2.2.1
    · intro s c hG; exact (hG_post s c hG).2.2.2
  · rintro ⟨W, ⟨s0, c0, hW0⟩, hbd, hok, hmove⟩
    have hWpost : ∀ s c, W s c → Step r n m W s c := fun s c hW =>
      ⟨(hbd s c hW).1, (hbd s c hW).2, hok s c hW, hmove s c hW⟩
    exact ⟨s0, c0, hG_max W hWpost s0 c0 hW0⟩

end PEqualNP.Outside.L_lib_25505_aux

theorem PEqualNP.Outside.L_lib_25505 : let Passes : ℕ → ℕ → ℕ → Prop := fun r n m =>
    ∃ W : ℕ → ℕ → Prop,
      (∃ s c : ℕ, W s c) ∧
      (∀ s c : ℕ, W s c → s < n ^ r ∧ c < 3 ^ r) ∧
      (∀ s c : ℕ, W s c → ∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
        (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
        (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
      (∀ s c : ℕ, W s c → ∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
        ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
  let Step : ℕ → ℕ → ℕ → (ℕ → ℕ → Prop) → ℕ → ℕ → Prop := fun r n m W s c =>
    s < n ^ r ∧ c < 3 ^ r ∧
    (∀ a b : ℕ, 1 ≤ a → a ≤ r → 1 ≤ b → b ≤ r →
      (PEqualNP.UniformTemplate.dig n s a = PEqualNP.UniformTemplate.dig n s b → PEqualNP.UniformTemplate.dig 3 c a = PEqualNP.UniformTemplate.dig 3 c b) ∧
      (PEqualNP.UniformTemplate.adj m (PEqualNP.UniformTemplate.dig n s a) (PEqualNP.UniformTemplate.dig n s b) = true → PEqualNP.UniformTemplate.dig 3 c a ≠ PEqualNP.UniformTemplate.dig 3 c b)) ∧
    (∀ a v : ℕ, 1 ≤ a → a ≤ r → v < n →
      ∃ k : ℕ, k < 3 ∧ W (PEqualNP.UniformTemplate.setDig n s a v) (PEqualNP.UniformTemplate.setDig 3 c a k))
  ∀ (r n m : ℕ),
    (∀ W W' : ℕ → ℕ → Prop, (∀ s c, W s c → W' s c) → ∀ s c, Step r n m W s c → Step r n m W' s c) ∧
    ∃ G : ℕ → ℕ → Prop,
      (∀ s c, G s c → Step r n m G s c) ∧
      (∀ W : ℕ → ℕ → Prop, (∀ s c, W s c → Step r n m W s c) → ∀ s c, W s c → G s c) ∧
      (∀ s c, Step r n m G s c ↔ G s c) ∧
      ((∃ s c, G s c) ↔ Passes r n m) :=
  PEqualNP.Outside.L_lib_25505_aux.solve
