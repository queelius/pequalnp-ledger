import Mathlib

namespace BoolCycleCount

def comp {n : ℕ} (p : Fin n → Fin n) (g : Fin n → Bool → Bool) : ℕ → Fin n → Bool → Bool
  | 0, _, b => b
  | k + 1, i, b => g i (comp p g k (p i) b)

lemma iterate_F_apply {n : ℕ} (p : Fin n → Fin n) (g : Fin n → Bool → Bool)
    (k : ℕ) (x : Fin n → Bool) (i : Fin n) :
    ((fun y : Fin n → Bool => fun j => g j (y (p j)))^[k] x) i =
      comp p g k i (x (p^[k] i)) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    exact congrArg (g i) (ih (p i))

lemma iterate_mod_period {α : Type*} (p : α → α) (x : α) (m : ℕ) (hm : p^[m] x = x) (k : ℕ) :
    p^[k] x = p^[k % m] x := by
  have hmul : ∀ q : ℕ, p^[m * q] x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hm]
  conv_lhs => rw [← Nat.div_add_mod k m, add_comm, Function.iterate_add_apply, hmul (k / m)]

lemma minimalPeriod_iterate_eq {α : Type*} (p : α → α) (x : α) (hx : 0 < Function.minimalPeriod p x)
    (t : ℕ) : Function.minimalPeriod p (p^[t] x) = Function.minimalPeriod p x := by
  set m := Function.minimalPeriod p x
  have hpm : p^[m] x = x := Function.iterate_minimalPeriod
  have hper1 : Function.IsPeriodicPt p m (p^[t] x) := by
    change p^[m] (p^[t] x) = p^[t] x
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hpm]
  have hdvd1 : Function.minimalPeriod p (p^[t] x) ∣ m := hper1.minimalPeriod_dvd
  have hpos1 : 0 < Function.minimalPeriod p (p^[t] x) := hper1.minimalPeriod_pos hx
  set m' := Function.minimalPeriod p (p^[t] x)
  have hpm' : p^[m'] (p^[t] x) = p^[t] x := Function.iterate_minimalPeriod
  let u := m - t % m
  have hu : p^[u] (p^[t] x) = x := by
    rw [← Function.iterate_add_apply, iterate_mod_period p x m hpm (u + t)]
    have hmod : (u + t) % m = 0 := by
      have hlt : t % m < m := Nat.mod_lt t hx
      have hle : t % m ≤ t := Nat.mod_le t m
      have h1 : u + t = m + (t - t % m) := by omega
      rw [h1, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
      have h2 : t - t % m = m * (t / m) := by
        have := Nat.div_add_mod t m; omega
      rw [h2, Nat.mul_mod_right]
    rw [hmod]; rfl
  have hper2 : Function.IsPeriodicPt p m' x := by
    change p^[m'] x = x
    calc p^[m'] x = p^[m'] (p^[u] (p^[t] x)) := by rw [hu]
      _ = p^[u] (p^[m'] (p^[t] x)) := by
            rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
      _ = p^[u] (p^[t] x) := by rw [hpm']
      _ = x := hu
  have hdvd2 : m ∣ m' := hper2.minimalPeriod_dvd
  exact Nat.dvd_antisymm hdvd1 hdvd2

lemma exists_hit_R {n : ℕ} (p : Fin n → Fin n) (i : Fin n) :
    ∃ k : ℕ, p^[k] i ∈ Finset.univ.filter
      (fun j => 0 < Function.minimalPeriod p j ∧
        ∀ t ∈ Finset.range (Function.minimalPeriod p j), j ≤ p^[t] j) := by
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨a, b, hab, hfab⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) => p^[k.val] i) hcard
  have hex : ∃ c d : ℕ, 0 < d ∧ p^[c + d] i = p^[c] i := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a.val, b.val - a.val, by omega, by rw [Nat.add_sub_of_le (le_of_lt hlt)]; exact hfab.symm⟩
    · exact ⟨b.val, a.val - b.val, by omega, by rw [Nat.add_sub_of_le (le_of_lt hgt)]; exact hfab⟩
  obtain ⟨c, d, hdpos, hcd⟩ := hex
  let u := p^[c] i
  have hper : Function.IsPeriodicPt p d u := by
    change p^[d] (p^[c] i) = p^[c] i
    rw [← Function.iterate_add_apply, add_comm, hcd]
  have hmpos : 0 < Function.minimalPeriod p u := hper.minimalPeriod_pos hdpos
  set m := Function.minimalPeriod p u
  have hpm : p^[m] u = u := Function.iterate_minimalPeriod
  let S : Finset (Fin n) := (Finset.range m).image (fun t => p^[t] u)
  have hSne : S.Nonempty := ⟨p^[0] u, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hmpos, rfl⟩⟩
  let r := S.min' hSne
  have hrS : r ∈ S := Finset.min'_mem S hSne
  obtain ⟨t0, _, ht0⟩ := Finset.mem_image.mp hrS
  have hpt : p^[t0 + c] i = r := by rw [Function.iterate_add_apply]; exact ht0
  refine ⟨t0 + c, ?_⟩
  rw [hpt, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · rw [← ht0, minimalPeriod_iterate_eq p u hmpos t0]; exact hmpos
  · intro t _
    have hstep : p^[t] r = p^[(t + t0) % m] u := by
      rw [← ht0, ← Function.iterate_add_apply, iterate_mod_period p u m hpm (t + t0)]
    rw [hstep]
    exact Finset.min'_le S _ (Finset.mem_image.mpr ⟨(t + t0) % m, Finset.mem_range.mpr (Nat.mod_lt _ hmpos), rfl⟩)

lemma not_mem_R_of_lt_period {n : ℕ} (p : Fin n → Fin n) (i : Fin n)
    (hi : i ∈ Finset.univ.filter (fun j => 0 < Function.minimalPeriod p j ∧
      ∀ t ∈ Finset.range (Function.minimalPeriod p j), j ≤ p^[t] j))
    (t : ℕ) (ht0 : 0 < t) (htm : t < Function.minimalPeriod p i) :
    p^[t] i ∉ Finset.univ.filter (fun j => 0 < Function.minimalPeriod p j ∧
      ∀ s ∈ Finset.range (Function.minimalPeriod p j), j ≤ p^[s] j) := by
  intro hmem
  rw [Finset.mem_filter] at hi hmem
  obtain ⟨_, hmpos, himin⟩ := hi
  obtain ⟨_, _, hjmin⟩ := hmem
  set m := Function.minimalPeriod p i
  have hmeq : Function.minimalPeriod p (p^[t] i) = m := minimalPeriod_iterate_eq p i hmpos t
  have hle1 : i ≤ p^[t] i := himin t (Finset.mem_range.mpr htm)
  have hle2 : p^[t] i ≤ i := by
    have h1 := hjmin (m - t) (Finset.mem_range.mpr (by rw [hmeq]; omega))
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt htm)] at h1
    have hpm : p^[m] i = i := Function.iterate_minimalPeriod
    rwa [hpm] at h1
  have heq : p^[t] i = i := le_antisymm hle2 hle1
  have hdvd : m ∣ t := Function.IsPeriodicPt.minimalPeriod_dvd heq
  have hle : m ≤ t := Nat.le_of_dvd ht0 hdvd
  omega

lemma bool_fixed_card_neg (f : Bool → Bool) (h : ∀ b, f b = !b) :
    (Finset.univ.filter fun b : Bool => f b = b).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _; rw [h b]; cases b <;> decide

lemma bool_fixed_card_id (f : Bool → Bool) (h : ∀ b, f b = b) :
    (Finset.univ.filter fun b : Bool => f b = b).card = 2 := by
  have : (Finset.univ.filter fun b : Bool => f b = b) = Finset.univ := by
    ext b; simp [h b]
  rw [this]; decide

lemma bool_fixed_card_const (f : Bool → Bool)
    (h1 : ¬ ∀ b, f b = !b) (h2 : ¬ ∀ b, f b = b) :
    (Finset.univ.filter fun b : Bool => f b = b).card = 1 := by
  have hf : f false = false ∨ f false = true := by cases f false <;> simp
  have ht : f true = false ∨ f true = true := by cases f true <;> simp
  rcases hf with hf0 | hf1 <;> rcases ht with ht0 | ht1
  · have : (Finset.univ.filter fun b : Bool => f b = b) = {false} := by
      ext b; cases b <;> simp [hf0, ht0]
    rw [this]; rfl
  · exfalso; apply h2; intro b; cases b <;> assumption
  · exfalso; apply h1; intro b; cases b <;> assumption
  · have : (Finset.univ.filter fun b : Bool => f b = b) = {true} := by
      ext b; cases b <;> simp [hf1, ht1]
    rw [this]; rfl

lemma prod_bool_fixed_points {α : Type*} [DecidableEq α] (R : Finset α) (M : α → Bool → Bool) :
    (∏ i ∈ R, (Finset.univ.filter fun b : Bool => M i b = b).card) =
      if ∃ i ∈ R, ∀ b, M i b = !b then 0
      else 2 ^ (R.filter fun i => ∀ b, M i b = b).card := by
  by_cases hneg : ∃ i ∈ R, ∀ b, M i b = !b
  · rw [if_pos hneg]
    obtain ⟨i, hiR, hi⟩ := hneg
    exact Finset.prod_eq_zero hiR (bool_fixed_card_neg (M i) hi)
  · rw [if_neg hneg]
    have hval : ∀ i ∈ R, (Finset.univ.filter fun b : Bool => M i b = b).card =
        if ∀ b, M i b = b then 2 else 1 := by
      intro i hiR
      by_cases hid : ∀ b, M i b = b
      · rw [if_pos hid]; exact bool_fixed_card_id (M i) hid
      · rw [if_neg hid]
        apply bool_fixed_card_const (M i)
        · intro h; exact hneg ⟨i, hiR, h⟩
        · exact hid
    rw [Finset.prod_congr rfl hval, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const]

end BoolCycleCount

theorem OG.S0b959c085ab95625e28f263581fdea05 : ∀ (n : ℕ) (p : Fin n → Fin n) (g : Fin n → Bool → Bool),
    let F := fun x : Fin n → Bool => fun i => g i (x (p i))
    let m := Function.minimalPeriod p
    let R := Finset.univ.filter fun i => 0 < m i ∧ ∀ t ∈ Finset.range (m i), i ≤ p^[t] i
    let M := fun i b => (F^[m i] (fun _ => b)) i
    let s := (Finset.univ.filter fun x => F x = x).card
    s = ∏ i ∈ R, (Finset.univ.filter fun b => M i b = b).card ∧
    s = if ∃ i ∈ R, ∀ b, M i b = !b then 0 else 2^(R.filter fun i => ∀ b, M i b = b).card := by
  classical
  intro n p g
  dsimp only
  set F : (Fin n → Bool) → (Fin n → Bool) := fun x i => g i (x (p i))
  set m : Fin n → ℕ := Function.minimalPeriod p
  set R : Finset (Fin n) := Finset.univ.filter fun i => 0 < m i ∧ ∀ t ∈ Finset.range (m i), i ≤ p^[t] i
  set M : Fin n → Bool → Bool := fun i b => (F^[m i] (fun _ => b)) i
  have hM_comp : ∀ i b, M i b = BoolCycleCount.comp p g (m i) i b := by
    intro i b
    exact BoolCycleCount.iterate_F_apply p g (m i) (fun _ => b) i
  have hhit : ∀ i : Fin n, ∃ k : ℕ, p^[k] i ∈ R := fun i => BoolCycleCount.exists_hit_R p i
  let τ : Fin n → ℕ := fun i => Nat.find (hhit i)
  let ρ : Fin n → Fin n := fun i => p^[τ i] i
  have hρ_mem : ∀ i : Fin n, ρ i ∈ R := fun i => Nat.find_spec (hhit i)
  have hτ_min : ∀ i k, k < τ i → p^[k] i ∉ R := fun i k hk => Nat.find_min (hhit i) hk
  have hτ_mem : ∀ i, i ∈ R → τ i = 0 := by
    intro i hi
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (hhit i) (by simpa using hi))
  have hτ_not_mem : ∀ i, i ∉ R → τ i = τ (p i) + 1 := by
    intro i hi
    have hpos : 0 < τ i := by
      by_contra h0
      have hz : τ i = 0 := Nat.eq_zero_of_not_pos h0
      have hspec : p^[τ i] i ∈ R := hρ_mem i
      rw [hz] at hspec
      exact hi hspec
    have hle1 : τ (p i) ≤ τ i - 1 := by
      apply Nat.find_min' (hhit (p i))
      have hspec : p^[τ i] i ∈ R := hρ_mem i
      rw [← Function.iterate_succ_apply, show (τ i - 1).succ = τ i by omega]
      exact hspec
    have hle2 : τ i ≤ τ (p i) + 1 := by
      apply Nat.find_min' (hhit i)
      rw [Function.iterate_succ_apply]
      exact hρ_mem (p i)
    omega
  have hτ_succ_mem : ∀ i, i ∈ R → τ (p i) = m i - 1 := by
    intro i hi
    have hmpos : 0 < m i := ((Finset.mem_filter.mp hi).2).1
    have hle : τ (p i) ≤ m i - 1 := by
      apply Nat.find_min' (hhit (p i))
      rw [← Function.iterate_succ_apply, show (m i - 1).succ = m i by omega]
      have hpm : p^[m i] i = i := Function.iterate_minimalPeriod
      rwa [hpm]
    by_contra hne
    have hlt : τ (p i) < m i - 1 := lt_of_le_of_ne hle hne
    have hspec : p^[τ (p i)] (p i) ∈ R := hρ_mem (p i)
    rw [← Function.iterate_succ_apply] at hspec
    exact BoolCycleCount.not_mem_R_of_lt_period p i hi (τ (p i) + 1) (Nat.succ_pos _) (by change τ (p i) + 1 < m i; omega) hspec
  have hF_fix : ∀ x, F x = x → ∀ k i, x i = BoolCycleCount.comp p g k i (x (p^[k] i)) := by
    intro x hx k i
    have hit : F^[k] x = x := Function.IsFixedPt.iterate hx k
    have h1 := BoolCycleCount.iterate_F_apply p g k x i
    change (F^[k] x) i = _ at h1
    rw [hit] at h1
    exact h1
  let e : {x : Fin n → Bool // F x = x} ≃ ∀ i : R, {b : Bool // M i.1 b = b} :=
    { toFun := fun x i => ⟨x.1 i.1, by
        rw [hM_comp]
        have h1 := hF_fix x.1 x.2 (m i.1) i.1
        have hpm : p^[m i.1] i.1 = i.1 := Function.iterate_minimalPeriod
        rw [hpm] at h1
        exact h1.symm⟩
      invFun := fun y => ⟨fun i => BoolCycleCount.comp p g (τ i) i (y ⟨ρ i, hρ_mem i⟩).1, by
        ext i
        change g i (BoolCycleCount.comp p g (τ (p i)) (p i) (y ⟨ρ (p i), hρ_mem (p i)⟩).1) =
          BoolCycleCount.comp p g (τ i) i (y ⟨ρ i, hρ_mem i⟩).1
        by_cases hi : i ∈ R
        · have hτ0 : τ i = 0 := hτ_mem i hi
          have hρ0 : ρ i = i := by simp [ρ, hτ0]
          have hτp : τ (p i) = m i - 1 := hτ_succ_mem i hi
          have hmpos : 0 < m i := ((Finset.mem_filter.mp hi).2).1
          have hρp : ρ (p i) = i := by
            change p^[τ (p i)] (p i) = i
            rw [hτp, ← Function.iterate_succ_apply, show (m i - 1).succ = m i by omega]
            exact Function.iterate_minimalPeriod
          have hyeq : (⟨ρ (p i), hρ_mem (p i)⟩ : R) = ⟨i, hi⟩ := Subtype.ext hρp
          have hyeq0 : (⟨ρ i, hρ_mem i⟩ : R) = ⟨i, hi⟩ := Subtype.ext hρ0
          rw [hyeq, hyeq0, hτ0, hτp]
          have hcomp : g i (BoolCycleCount.comp p g (m i - 1) (p i) (y ⟨i, hi⟩).1) =
              BoolCycleCount.comp p g (m i) i (y ⟨i, hi⟩).1 := by
            conv_rhs => rw [← Nat.sub_add_cancel hmpos]
            rfl
          rw [hcomp, ← hM_comp]
          exact (y ⟨i, hi⟩).2
        · have hτ1 : τ i = τ (p i) + 1 := hτ_not_mem i hi
          have hρ1 : ρ (p i) = ρ i := by
            change p^[τ (p i)] (p i) = p^[τ i] i
            rw [hτ1, Function.iterate_succ_apply]
          have hyeq : (⟨ρ (p i), hρ_mem (p i)⟩ : R) = ⟨ρ i, hρ_mem i⟩ := Subtype.ext hρ1
          rw [hyeq, hτ1]
          rfl⟩
      left_inv := fun x => by
        ext i
        exact (hF_fix x.1 x.2 (τ i) i).symm
      right_inv := fun y => by
        ext i
        have hτ0 : τ i.1 = 0 := hτ_mem i.1 i.2
        have hρ0 : ρ i.1 = i.1 := by simp [ρ, hτ0]
        have hyeq : (⟨ρ i.1, hρ_mem i.1⟩ : R) = i := Subtype.ext hρ0
        change BoolCycleCount.comp p g (τ i.1) i.1 (y ⟨ρ i.1, hρ_mem i.1⟩).1 = (y i).1
        rw [hτ0, hyeq]
        rfl }
  have hcard : (Finset.univ.filter fun x => F x = x).card =
      ∏ i ∈ R, (Finset.univ.filter fun b => M i b = b).card := by
    rw [← Fintype.card_subtype]
    rw [Fintype.card_congr e]
    rw [Fintype.card_pi]
    rw [← Finset.prod_coe_sort R (fun i => (Finset.univ.filter fun b => M i b = b).card)]
    apply Finset.prod_congr rfl
    intro i _
    exact Fintype.card_subtype (fun b => M i.1 b = b)
  refine ⟨hcard, ?_⟩
  rw [hcard, BoolCycleCount.prod_bool_fixed_points]
  split_ifs <;> rfl
