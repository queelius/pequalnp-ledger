import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3443

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl step w

def andG (a b : ℕ) : Gate := ⟨GateOp.and, [a, b]⟩
def orG (a b : ℕ) : Gate := ⟨GateOp.or, [a, b]⟩
def notG (a : ℕ) : Gate := ⟨GateOp.not, [a]⟩

def fan2 (gs : List Gate) : Prop :=
  FanInTwo ⟨gs, 0⟩

def notCnt (gs : List Gate) : ℕ :=
  (gs.filter (fun g => g.op.eval [true] = false)).length

theorem wires_eq_run (gs : List Gate) (w : List Bool) :
    Circuit.wires ⟨gs, 0⟩ w = run gs w := rfl

theorem run_nil (w : List Bool) : run [] w = w := rfl

theorem run_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    run (g :: gs) w = run gs (step w g) := rfl

theorem run_append (gs1 gs2 : List Gate) (w : List Bool) :
    run (gs1 ++ gs2) w = run gs2 (run gs1 w) := by
  simp [run, List.foldl_append]

theorem run_length (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [run]
  | cons g gs ih =>
    simp only [run_cons, ih, step, List.length_append, List.length_cons, List.length_nil]
    omega

theorem getD_append_left (w t : List Bool) (i : ℕ) (hi : i < w.length) :
    (w ++ t).getD i false = w.getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem step_getD_lt (w : List Bool) (g : Gate) (i : ℕ) (hi : i < w.length) :
    (step w g).getD i false = w.getD i false :=
  getD_append_left w _ i hi

theorem getD_append_self (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (le_refl w.length)]
  simp

theorem run_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [run_cons]
    have hlt : i < (step w g).length := by
      simp only [step, List.length_append, List.length_cons, List.length_nil]
      omega
    rw [ih (step w g) hlt]
    exact getD_append_left w _ i hi

theorem step_and_eval (w : List Bool) (a b : ℕ) :
    (step w (andG a b)).getD w.length false = (w.getD a false && w.getD b false) := by
  rw [step, getD_append_self]
  simp [andG, GateOp.eval]

theorem step_or_eval (w : List Bool) (a b : ℕ) :
    (step w (orG a b)).getD w.length false = (w.getD a false || w.getD b false) := by
  rw [step, getD_append_self]
  simp [orG, GateOp.eval]

theorem step_not_eval (w : List Bool) (a : ℕ) :
    (step w (notG a)).getD w.length false = !(w.getD a false) := by
  rw [step, getD_append_self]
  simp [notG, GateOp.eval]

theorem fan2_nil : fan2 [] := by
  intro g hg; simp at hg

theorem fan2_append {gs1 gs2 : List Gate} (h1 : fan2 gs1) (h2 : fan2 gs2) : fan2 (gs1 ++ gs2) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact h1 g hg
  · exact h2 g hg

theorem fan2_and (a b : ℕ) : fan2 [andG a b] := by
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [andG]

theorem fan2_or (a b : ℕ) : fan2 [orG a b] := by
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [orG]

theorem fan2_not (a : ℕ) : fan2 [notG a] := by
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [notG]

theorem notCnt_nil : notCnt [] = 0 := rfl

theorem notCnt_append (gs1 gs2 : List Gate) : notCnt (gs1 ++ gs2) = notCnt gs1 + notCnt gs2 := by
  simp [notCnt, List.filter_append, List.length_append]

theorem notCnt_and (a b : ℕ) : notCnt [andG a b] = 0 := by
  simp [notCnt, andG, GateOp.eval]

theorem notCnt_or (a b : ℕ) : notCnt [orG a b] = 0 := by
  simp [notCnt, orG, GateOp.eval]

theorem notCnt_not (a : ℕ) : notCnt [notG a] = 1 := by
  simp [notCnt, notG, GateOp.eval]

def insertBit (next x : ℕ) : List ℕ → List Gate × List ℕ
  | [] => ([], [x])
  | u :: us =>
    let r := insertBit (next + 2) (next + 1) us
    ([orG u x, andG u x] ++ r.1, next :: r.2)

theorem insertBit_props (ws : List ℕ) (next x : ℕ) (hx : x < next) (hws : ∀ u ∈ ws, u < next) :
    (insertBit next x ws).1.length = 2 * ws.length ∧
    fan2 (insertBit next x ws).1 ∧
    notCnt (insertBit next x ws).1 = 0 ∧
    (insertBit next x ws).2.length = ws.length + 1 ∧
    (∀ u ∈ (insertBit next x ws).2, u < next + 2 * ws.length) := by
  induction ws generalizing next x with
  | nil =>
    refine ⟨by simp [insertBit], fan2_nil, rfl, rfl, ?_⟩
    intro u hu; simp only [insertBit, List.mem_singleton] at hu; subst hu; omega
  | cons u us ih =>
    have hu : u < next := hws u List.mem_cons_self
    have hus : ∀ v ∈ us, v < next + 2 := fun v hv => by have := hws v (List.mem_cons_of_mem _ hv); omega
    obtain ⟨hlen, hfan, hnot, houtlen, houtlt⟩ := ih (next + 2) (next + 1) (by omega) hus
    simp only [insertBit]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, hlen]; omega
    · exact fan2_append (fan2_append (fan2_or u x) (fan2_and u x)) hfan
    · have h2 : [orG u x, andG u x] = [orG u x] ++ [andG u x] := rfl
      rw [notCnt_append, h2, notCnt_append, notCnt_or, notCnt_and, hnot]
    · simp only [List.length_cons, houtlen]
    · intro v hv
      simp only [List.length_cons]
      rcases List.mem_cons.mp hv with rfl | hv
      · omega
      · have := houtlt v hv; omega

theorem insertBit_eval (ws : List ℕ) (next x : ℕ) (w0 : List Bool) (c : ℕ)
    (hlen : w0.length = next) (hx : x < next) (hws : ∀ u ∈ ws, u < next) (hc : c ≤ ws.length)
    (hsort : ∀ j < ws.length, w0.getD (ws.getD j 0) false = decide (j < c)) :
    ∀ j < ws.length + 1,
      (run (insertBit next x ws).1 w0).getD ((insertBit next x ws).2.getD j 0) false =
        decide (j < c + (w0.getD x false).toNat) := by
  induction ws generalizing next x w0 c with
  | nil =>
    intro j hj
    simp only [List.length_nil] at hj hc
    have hj0 : j = 0 := by omega
    have hc0 : c = 0 := by omega
    subst hj0; subst hc0
    simp only [insertBit, run_nil, List.getD_cons_zero]
    cases w0.getD x false <;> rfl
  | cons u us ih =>
    have hu : u < next := hws u List.mem_cons_self
    have hus : ∀ v ∈ us, v < next + 2 := fun v hv => by have := hws v (List.mem_cons_of_mem _ hv); omega
    set b := w0.getD x false
    set w_or := step w0 (orG u x)
    set w_mid := step w_or (andG u x)
    have hwor_len : w_or.length = next + 1 := by simp [w_or, step, hlen]
    have hwmid_len : w_mid.length = next + 2 := by simp [w_mid, step, hwor_len]
    have hrun_eq : run (insertBit next x (u :: us)).1 w0 = run (insertBit (next + 2) (next + 1) us).1 w_mid := by
      simp [insertBit, run_append, run_cons, run_nil, w_or, w_mid]
    have hwu : w0.getD u false = decide (0 < c) := by
      have := hsort 0 (by simp)
      simpa using this
    have hnext_val : w_mid.getD next false = (w0.getD u false || b) := by
      have h1 : w_mid.getD next false = w_or.getD next false :=
        step_getD_lt w_or (andG u x) next (by omega)
      rw [h1, ← hlen]
      exact step_or_eval w0 u x
    have hnext1_val : w_mid.getD (next + 1) false = (w0.getD u false && b) := by
      have h1 : w_mid.getD (next + 1) false = (w_or.getD u false && w_or.getD x false) := by
        rw [← hwor_len]; exact step_and_eval w_or u x
      rw [h1, step_getD_lt w0 (orG u x) u (by omega), step_getD_lt w0 (orG u x) x (by omega)]
    have hsort_us : ∀ j < us.length, w_mid.getD (us.getD j 0) false = decide (j < c - 1) := by
      intro j hj
      have hj_lt : us.getD j 0 < next := by
        have hmem : us.getD j 0 ∈ us := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          exact List.getElem_mem hj
        exact hws _ (List.mem_cons_of_mem _ hmem)
      rw [step_getD_lt w_or (andG u x) _ (by omega), step_getD_lt w0 (orG u x) _ (by omega)]
      have hprev := hsort (j + 1) (by simp; omega)
      simp only [List.getD_cons_succ] at hprev
      rw [hprev]
      by_cases h1 : j + 1 < c
      · have h2 : j < c - 1 := by omega
        simp [h1, h2]
      · have h2 : ¬ (j < c - 1) := by omega
        simp [h1, h2]
    have hih := ih (next + 2) (next + 1) w_mid (c - 1) hwmid_len (by omega) hus (by simp at hc; omega) hsort_us
    intro j hj
    rw [hrun_eq]
    cases j with
    | zero =>
      simp only [insertBit, List.getD_cons_zero]
      rw [run_getD_lt _ w_mid next (by omega), hnext_val, hwu]
      cases b <;> by_cases hc0 : 0 < c <;> simp [hc0] <;> omega
    | succ j' =>
      simp only [insertBit, List.getD_cons_succ]
      rw [hih j' (by simp at hj; omega), hnext1_val, hwu]
      have heq : (c - 1) + (decide (0 < c) && b).toNat = (c + b.toNat) - 1 := by
        cases b <;> by_cases hc0 : 0 < c <;> simp [hc0] <;> omega
      rw [heq]
      by_cases h1 : j' + 1 < c + b.toNat
      · have h2 : j' < (c + b.toNat) - 1 := by omega
        simp [h1, h2]
      · have h2 : ¬ (j' < (c + b.toNat) - 1) := by omega
        simp [h1, h2]

def sortNet (m : ℕ) : ℕ → List Gate × List ℕ
  | 0 => ([], [])
  | d + 1 =>
    let r1 := sortNet m d
    let r2 := insertBit (m + r1.1.length) d r1.2
    (r1.1 ++ r2.1, r2.2)

theorem sortNet_props (m d : ℕ) (hd : d ≤ m) :
    (sortNet m d).1.length = d * (d - 1) ∧
    fan2 (sortNet m d).1 ∧
    notCnt (sortNet m d).1 = 0 ∧
    (sortNet m d).2.length = d ∧
    (∀ u ∈ (sortNet m d).2, u < m + (sortNet m d).1.length) := by
  induction d with
  | zero =>
    refine ⟨rfl, fan2_nil, rfl, rfl, by intro u hu; simp [sortNet] at hu⟩
  | succ d ih =>
    obtain ⟨hl1, hf1, hn1, ho1, hlt1⟩ := ih (by omega)
    obtain ⟨hl2, hf2, hn2, ho2, hlt2⟩ :=
      insertBit_props (sortNet m d).2 (m + (sortNet m d).1.length) d (by omega) hlt1
    simp only [sortNet]
    refine ⟨?_, fan2_append hf1 hf2, ?_, ?_, ?_⟩
    · rw [List.length_append, hl2, hl1, ho1]
      cases d with
      | zero => simp
      | succ d' => simp only [Nat.add_sub_cancel]; ring
    · rw [notCnt_append, hn1, hn2]
    · rw [ho2, ho1]
    · intro u hu
      have h := hlt2 u hu
      rw [List.length_append, hl2, ho1]
      omega

def popPrefix {m : ℕ} (x : Fin m → Bool) (d : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => i.val < d ∧ x i = true)).card

theorem popPrefix_zero {m : ℕ} (x : Fin m → Bool) : popPrefix x 0 = 0 := by
  simp [popPrefix]

theorem popPrefix_succ {m : ℕ} (x : Fin m → Bool) (d : ℕ) (hd : d < m) :
    popPrefix x (d + 1) = popPrefix x d + (x ⟨d, hd⟩).toNat := by
  unfold popPrefix
  set S1 := Finset.univ.filter (fun i : Fin m => i.val < d ∧ x i = true)
  set S2 := Finset.univ.filter (fun i : Fin m => i.val < d + 1 ∧ x i = true)
  cases hx : x ⟨d, hd⟩
  · have hEq : S2 = S1 := by
      ext i
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hxi⟩
        refine ⟨?_, hxi⟩
        by_contra hge
        have hid : i = ⟨d, hd⟩ := Fin.ext (by simp; omega)
        rw [hid, hx] at hxi
        exact Bool.noConfusion hxi
      · rintro ⟨hlt, hxi⟩; exact ⟨by omega, hxi⟩
    rw [hEq]; simp
  · have hnot : (⟨d, hd⟩ : Fin m) ∉ S1 := by simp [S1]
    have hEq : S2 = insert ⟨d, hd⟩ S1 := by
      ext i
      simp only [S1, S2, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hxi⟩
        by_cases h : i.val = d
        · left; exact Fin.ext h
        · right; exact ⟨by omega, hxi⟩
      · rintro (rfl | ⟨hlt, hxi⟩)
        · exact ⟨by simp, hx⟩
        · exact ⟨by omega, hxi⟩
    rw [hEq, Finset.card_insert_of_notMem hnot]
    simp

theorem popPrefix_le {m : ℕ} (x : Fin m → Bool) (d : ℕ) : popPrefix x d ≤ d := by
  induction d with
  | zero => simp [popPrefix_zero]
  | succ d ih =>
    by_cases hd : d < m
    · rw [popPrefix_succ x d hd]; cases x ⟨d, hd⟩ <;> simp <;> omega
    · have hEq : popPrefix x (d + 1) = popPrefix x d := by
        unfold popPrefix; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := i.isLt; constructor <;> rintro ⟨_, h⟩ <;> exact ⟨by omega, h⟩
      rw [hEq]; omega

theorem popPrefix_full {m : ℕ} (x : Fin m → Bool) :
    popPrefix x m = (Finset.univ.filter (fun i : Fin m => x i = true)).card := by
  unfold popPrefix; congr 1; ext i; simp [i.isLt]

theorem sortNet_eval {m : ℕ} (x : Fin m → Bool) (d : ℕ) (hd : d ≤ m) :
    ∀ j < d,
      (run (sortNet m d).1 (List.ofFn x)).getD ((sortNet m d).2.getD j 0) false =
        decide (j < popPrefix x d) := by
  induction d with
  | zero => intro j hj; omega
  | succ d ih =>
    obtain ⟨hl1, _, _, ho1, hlt1⟩ := sortNet_props m d (by omega)
    set w1 := run (sortNet m d).1 (List.ofFn x)
    have hw1_len : w1.length = m + (sortNet m d).1.length := by
      simp [w1, run_length]
    have hsort1 : ∀ j < (sortNet m d).2.length, w1.getD ((sortNet m d).2.getD j 0) false = decide (j < popPrefix x d) := by
      rw [ho1]; exact ih (by omega)
    have hxd : w1.getD d false = x ⟨d, by omega⟩ := by
      rw [run_getD_lt _ (List.ofFn x) d (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, show d < m by omega]
    have hev := insertBit_eval (sortNet m d).2 (m + (sortNet m d).1.length) d w1 (popPrefix x d)
      hw1_len (by omega) hlt1 (by rw [ho1]; exact popPrefix_le x d) hsort1
    intro j hj
    simp only [sortNet, run_append]
    rw [hev j (by rw [ho1]; exact hj), hxd, popPrefix_succ x d (by omega)]

def foldHalf (cur notMsb : ℕ) (u : List ℕ) (half : ℕ) : ℕ → List Gate × List ℕ
  | 0 => ([], [])
  | i + 1 =>
    let r := foldHalf cur notMsb u half i
    let c := cur + r.1.length
    let ui := u.getD i 0
    if i + half < u.length then
      let uh := u.getD (i + half) 0
      (r.1 ++ [andG notMsb ui, orG uh c], r.2 ++ [c + 1])
    else
      (r.1 ++ [andG notMsb ui], r.2 ++ [c])

theorem foldHalf_props (cur notMsb : ℕ) (u : List ℕ) (half k : ℕ) (hhu : half ≤ u.length) :
    (foldHalf cur notMsb u half k).1.length = k + min k (u.length - half) ∧
    fan2 (foldHalf cur notMsb u half k).1 ∧
    notCnt (foldHalf cur notMsb u half k).1 = 0 ∧
    (foldHalf cur notMsb u half k).2.length = k ∧
    (∀ w ∈ (foldHalf cur notMsb u half k).2, w < cur + (foldHalf cur notMsb u half k).1.length) := by
  induction k with
  | zero =>
    refine ⟨by simp [foldHalf], fan2_nil, rfl, rfl, by intro w hw; simp [foldHalf] at hw⟩
  | succ i ih =>
    obtain ⟨hl, hf, hn, ho, hlt⟩ := ih
    simp only [foldHalf]
    split_ifs with h
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, hl]; simp; omega
      · exact fan2_append hf (fan2_append (fan2_and _ _) (fan2_or _ _))
      · have h2 : [andG notMsb (u.getD i 0), orG (u.getD (i + half) 0) (cur + (foldHalf cur notMsb u half i).1.length)] =
            [andG notMsb (u.getD i 0)] ++ [orG (u.getD (i + half) 0) (cur + (foldHalf cur notMsb u half i).1.length)] := rfl
        rw [notCnt_append, h2, notCnt_append, notCnt_and, notCnt_or, hn]
      · rw [List.length_append, ho]; simp
      · intro w hw
        rw [List.length_append]; simp only [List.length_cons, List.length_nil]
        rcases List.mem_append.mp hw with hw | hw
        · have := hlt w hw; omega
        · simp only [List.mem_singleton] at hw; subst hw; omega
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, hl]; simp; omega
      · exact fan2_append hf (fan2_and _ _)
      · rw [notCnt_append, notCnt_and, hn]
      · rw [List.length_append, ho]; simp
      · intro w hw
        rw [List.length_append]; simp only [List.length_cons, List.length_nil]
        rcases List.mem_append.mp hw with hw | hw
        · have := hlt w hw; omega
        · simp only [List.mem_singleton] at hw; subst hw; omega

theorem foldHalf_eval (cur notMsb : ℕ) (u : List ℕ) (half k : ℕ) (w0 : List Bool) (b : ℕ)
    (hlen : w0.length = cur) (hnm : notMsb < cur) (hu : ∀ w ∈ u, w < cur)
    (hhu : half ≤ u.length) (hu2 : u.length < 2 * half) (hku : k ≤ half) (hb : b ≤ u.length)
    (hnm_val : w0.getD notMsb false = !decide (half ≤ b))
    (hu_val : ∀ j < u.length, w0.getD (u.getD j 0) false = decide (j < b)) :
    ∀ j < k,
      (run (foldHalf cur notMsb u half k).1 w0).getD ((foldHalf cur notMsb u half k).2.getD j 0) false =
        decide (j < b % half) := by
  induction k with
  | zero => intro j hj; omega
  | succ i ih =>
    obtain ⟨hl, _, _, ho, hlt⟩ := foldHalf_props cur notMsb u half i hhu
    set r := foldHalf cur notMsb u half i
    set w1 := run r.1 w0
    have hw1_len : w1.length = cur + r.1.length := by simp [w1, run_length, hlen]
    have hnm1 : w1.getD notMsb false = !decide (half ≤ b) := by
      rw [run_getD_lt _ w0 notMsb (by omega), hnm_val]
    have hui_lt : u.getD i 0 < cur := by
      have hi : i < u.length := by omega
      have hmem : u.getD i 0 ∈ u := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      exact hu _ hmem
    have hui1 : w1.getD (u.getD i 0) false = decide (i < b) := by
      rw [run_getD_lt _ w0 _ (by omega), hu_val i (by omega)]
    intro j hj
    simp only [foldHalf]
    split_ifs with h
    · have huh_lt : u.getD (i + half) 0 < cur := by
        have hmem : u.getD (i + half) 0 ∈ u := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
          exact List.getElem_mem h
        exact hu _ hmem
      have huh1 : w1.getD (u.getD (i + half) 0) false = decide (i + half < b) := by
        rw [run_getD_lt _ w0 _ (by omega), hu_val (i + half) h]
      by_cases hjlt : j < i
      · have hget : (r.2 ++ [cur + r.1.length + 1]).getD j 0 = r.2.getD j 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ho]; exact hjlt)]
        rw [hget, run_append]
        have hmem : r.2.getD j 0 < w1.length := by
          rw [hw1_len]
          have hm : r.2.getD j 0 ∈ r.2 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ho]; exact hjlt), Option.getD_some]
            exact List.getElem_mem _
          exact hlt _ hm
        rw [run_getD_lt _ w1 _ hmem]
        exact ih (by omega) j hjlt
      · have hjeq : j = i := by omega
        subst j
        have hget : (r.2 ++ [cur + r.1.length + 1]).getD i 0 = cur + r.1.length + 1 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show r.2.length ≤ i by rw [ho]), ho, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [hget, run_append, run_cons, run_cons, run_nil]
        set w_and := step w1 (andG notMsb (u.getD i 0))
        have hwand_len : w_and.length = cur + r.1.length + 1 := by simp [w_and, step, hw1_len]
        rw [← hwand_len, step_or_eval]
        have h1 : w_and.getD (u.getD (i + half) 0) false = decide (i + half < b) := by
          rw [step_getD_lt w1 _ _ (by omega), huh1]
        have h2 : w_and.getD (cur + r.1.length) false = (!decide (half ≤ b) && decide (i < b)) := by
          rw [← hw1_len, step_and_eval, hnm1, hui1]
        rw [h1, h2]
        by_cases hbh : half ≤ b
        · have hmod : b % half = b - half := by
            rw [Nat.mod_eq_sub_mod hbh, Nat.mod_eq_of_lt (by omega)]
          simp [hbh, hmod]
          by_cases h3 : i + half < b <;> by_cases h4 : i < b - half <;> simp [h3, h4] <;> omega
        · have hmod : b % half = b := Nat.mod_eq_of_lt (by omega)
          have hno : ¬ (i + half < b) := by omega
          simp [hbh, hmod, hno]
    · by_cases hjlt : j < i
      · have hget : (r.2 ++ [cur + r.1.length]).getD j 0 = r.2.getD j 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ho]; exact hjlt)]
        rw [hget, run_append]
        have hmem : r.2.getD j 0 < w1.length := by
          rw [hw1_len]
          have hm : r.2.getD j 0 ∈ r.2 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [ho]; exact hjlt), Option.getD_some]
            exact List.getElem_mem _
          exact hlt _ hm
        rw [run_getD_lt _ w1 _ hmem]
        exact ih (by omega) j hjlt
      · have hjeq : j = i := by omega
        subst j
        have hget : (r.2 ++ [cur + r.1.length]).getD i 0 = cur + r.1.length := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (show r.2.length ≤ i by rw [ho]), ho, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [hget, run_append, run_cons, run_nil, ← hw1_len, step_and_eval, hnm1, hui1]
        by_cases hbh : half ≤ b
        · have hno : ¬ (i < b % half) := by
            have : b % half ≤ b - half := by
              rw [Nat.mod_eq_sub_mod hbh]
              exact Nat.mod_le (b - half) half
            omega
          simp [hbh, hno]
        · have hmod : b % half = b := Nat.mod_eq_of_lt (by omega)
          simp [hbh, hmod]

def markovInv : ℕ → ℕ → List ℕ → List Gate × List ℕ
  | 0, _, _ => ([], [])
  | t + 1, next, u =>
    let half := 2 ^ t
    if half ≤ u.length then
      let msb := u.getD (half - 1) 0
      let notMsb := next
      let f := foldHalf (next + 1) notMsb u half (half - 1)
      let rc := markovInv t (next + 1 + f.1.length) f.2
      ([notG msb] ++ f.1 ++ rc.1, rc.2 ++ [notMsb])
    else
      markovInv t next u

theorem markovInv_bits_full (t next : ℕ) (u : List ℕ) (hu : u.length = 2 ^ t - 1) :
    (markovInv t next u).2.length = t := by
  induction t generalizing next u with
  | zero => rfl
  | succ t ih =>
    have hpow : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
    have hge : 2 ^ t ≤ u.length := by
      have : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; omega
      omega
    simp only [markovInv, hge, ite_true, List.length_append, List.length_cons, List.length_nil]
    have hv : (foldHalf (next + 1) next u (2 ^ t) (2 ^ t - 1)).2.length = 2 ^ t - 1 :=
      (foldHalf_props (next + 1) next u (2 ^ t) (2 ^ t - 1) hge).2.2.2.1
    rw [ih _ _ hv]

theorem markovInv_props (t next : ℕ) (u : List ℕ) (hult : u.length < 2 ^ t) (hmem : ∀ w ∈ u, w < next) :
    fan2 (markovInv t next u).1 ∧
    notCnt (markovInv t next u).1 ≤ t ∧
    (markovInv t next u).1.length ≤ 2 * (2 ^ (markovInv t next u).2.length - 1) ∧
    ((markovInv t next u).2.length = 0 → u.length = 0) ∧
    (0 < (markovInv t next u).2.length → 2 ^ ((markovInv t next u).2.length - 1) ≤ u.length) ∧
    (∀ w ∈ (markovInv t next u).2, w < next + (markovInv t next u).1.length) := by
  induction t generalizing next u with
  | zero =>
    refine ⟨fan2_nil, by simp [markovInv, notCnt], by simp [markovInv], ?_, ?_, ?_⟩
    · intro _; simp at hult; simp [hult]
    · intro h; simp [markovInv] at h
    · intro w hw; simp [markovInv] at hw
  | succ t ih =>
    simp only [markovInv]
    split_ifs with hge
    · have hpow : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
      have hpow2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; omega
      obtain ⟨hfl, hff, hfn, hfo, hflt⟩ := foldHalf_props (next + 1) next u (2 ^ t) (2 ^ t - 1) hge
      have hfl_eq : (foldHalf (next + 1) next u (2 ^ t) (2 ^ t - 1)).1.length = u.length - 1 := by omega
      have hv_lt : (foldHalf (next + 1) next u (2 ^ t) (2 ^ t - 1)).2.length < 2 ^ t := by omega
      have hrec_len : (markovInv t (next + 1 + (foldHalf (next + 1) next u (2 ^ t) (2 ^ t - 1)).1.length)
          (foldHalf (next + 1) next u (2 ^ t) (2 ^ t - 1)).2).2.length = t :=
        markovInv_bits_full t _ _ hfo
      obtain ⟨hrf, hrn, hrl, _, _, hrlt⟩ := ih _ _ hv_lt hflt
      have hbits_len : ((markovInv t (next + 1 + (foldHalf (next + 1) next u (2 ^ t) (2 ^ t - 1)).1.length)
          (foldHalf (next + 1) next u (2 ^ t) (2 ^ t - 1)).2).2 ++ [next]).length = t + 1 := by
        simp [hrec_len]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact fan2_append (fan2_append (fan2_not _) hff) hrf
      · rw [notCnt_append, notCnt_append, notCnt_not, hfn]; omega
      · have hrl' : (markovInv t (next + 1 + (foldHalf (next + 1) next u (2 ^ t) (2 ^ t - 1)).1.length)
            (foldHalf (next + 1) next u (2 ^ t) (2 ^ t - 1)).2).1.length ≤ 2 * (2 ^ t - 1) := by
          rwa [hrec_len] at hrl
        rw [hbits_len, List.length_append, List.length_append, List.length_cons, List.length_nil]
        omega
      · rw [hbits_len]; omega
      · rw [hbits_len]; intro _; simp [hge]
      · intro w hw
        rw [List.length_append, List.length_append, List.length_cons, List.length_nil]
        rcases List.mem_append.mp hw with hw | hw
        · have := hrlt w hw; omega
        · simp only [List.mem_singleton] at hw; subst hw; omega
    · obtain ⟨a, b, c, d, e, f⟩ := ih next u (by omega) hmem
      exact ⟨a, by omega, c, d, e, f⟩

def bitSum (w : List Bool) : List ℕ → ℕ
  | [] => 0
  | b :: bs => (if w.getD b false then 1 else 0) + 2 * bitSum w bs

theorem bitSum_append_singleton (w : List Bool) (bs : List ℕ) (a : ℕ) :
    bitSum w (bs ++ [a]) = bitSum w bs + (if w.getD a false then 2 ^ bs.length else 0) := by
  induction bs with
  | nil => simp [bitSum]
  | cons b bs ih =>
    simp only [List.cons_append, bitSum, ih, List.length_cons, Nat.pow_succ]
    cases w.getD b false <;> cases w.getD a false <;> simp <;> omega

theorem bitSum_congr (w1 w2 : List Bool) (bs : List ℕ)
    (h : ∀ b ∈ bs, w1.getD b false = w2.getD b false) :
    bitSum w1 bs = bitSum w2 bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bitSum, h b List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem markovInv_eval (t next : ℕ) (u : List ℕ) (w0 : List Bool) (b : ℕ)
    (hlen : w0.length = next) (hult : u.length < 2 ^ t) (hmem : ∀ w ∈ u, w < next)
    (hb : b ≤ u.length)
    (hu_val : ∀ j < u.length, w0.getD (u.getD j 0) false = decide (j < b)) :
    b + bitSum (run (markovInv t next u).1 w0) (markovInv t next u).2 =
      2 ^ (markovInv t next u).2.length - 1 := by
  induction t generalizing next u w0 b with
  | zero =>
    simp only [markovInv, bitSum, List.length_nil]
    have hu0 : u.length = 0 := by simp at hult; simp [hult]
    omega
  | succ t ih =>
    simp only [markovInv]
    split_ifs with hge
    · have hpow : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
      have hpow2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; omega
      set msb := u.getD (2 ^ t - 1) 0
      set w_not := step w0 (notG msb)
      have hwnot_len : w_not.length = next + 1 := by simp [w_not, step, hlen]
      have hmsb_val : w0.getD msb false = decide (2 ^ t ≤ b) := by
        have h1 := hu_val (2 ^ t - 1) (by omega)
        rw [h1]
        by_cases h2 : 2 ^ t ≤ b
        · have h3 : 2 ^ t - 1 < b := by omega
          simp [h2, h3]
        · have h3 : ¬ (2 ^ t - 1 < b) := by omega
          simp [h2, h3]
      have hnm_val : w_not.getD next false = !decide (2 ^ t ≤ b) := by
        rw [← hlen, step_not_eval, hmsb_val]
      have hu_lt1 : ∀ w ∈ u, w < next + 1 := fun w hw => by have := hmem w hw; omega
      have hu_val1 : ∀ j < u.length, w_not.getD (u.getD j 0) false = decide (j < b) := by
        intro j hj
        have hlt : u.getD j 0 < next := by
          have hm : u.getD j 0 ∈ u := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
            exact List.getElem_mem hj
          exact hmem _ hm
        rw [step_getD_lt w0 _ _ (by omega), hu_val j hj]
      set f := foldHalf (next + 1) next u (2 ^ t) (2 ^ t - 1)
      obtain ⟨_, _, _, hfo, hflt⟩ := foldHalf_props (next + 1) next u (2 ^ t) (2 ^ t - 1) hge
      set w_fold := run f.1 w_not
      have hwfold_len : w_fold.length = next + 1 + f.1.length := by
        simp [w_fold, run_length, hwnot_len]
      have hv_val : ∀ j < f.2.length, w_fold.getD (f.2.getD j 0) false = decide (j < b % 2 ^ t) := by
        rw [hfo]
        exact foldHalf_eval (next + 1) next u (2 ^ t) (2 ^ t - 1) w_not b
          hwnot_len (by omega) hu_lt1 hge (by omega) (by omega) hb hnm_val hu_val1
      have hmod_le : b % 2 ^ t ≤ f.2.length := by
        have hlt : b % 2 ^ t < 2 ^ t := Nat.mod_lt b (by omega)
        rw [hfo]; omega
      set rc := markovInv t (next + 1 + f.1.length) f.2
      have hrec_len : rc.2.length = t := markovInv_bits_full t _ _ hfo
      have hih := ih (next + 1 + f.1.length) f.2 w_fold (b % 2 ^ t) hwfold_len (by rw [hfo]; omega) hflt hmod_le hv_val
      change b % 2 ^ t + bitSum (run rc.1 w_fold) rc.2 = 2 ^ rc.2.length - 1 at hih
      set w_all := run ([notG msb] ++ f.1 ++ rc.1) w0
      have hwall_eq : w_all = run rc.1 w_fold := by
        simp [w_all, w_fold, w_not, run_append, run_cons]
      have hnm_all : w_all.getD next false = !decide (2 ^ t ≤ b) := by
        rw [hwall_eq, run_getD_lt _ w_fold next (by omega)]
        change (run f.1 w_not).getD next false = _
        rw [run_getD_lt _ w_not next (by omega), hnm_val]
      dsimp only
      change b + bitSum w_all (rc.2 ++ [next]) = 2 ^ (rc.2 ++ [next]).length - 1
      rw [bitSum_append_singleton, hnm_all, hwall_eq]
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [hrec_len] at hih ⊢
      by_cases hbh : 2 ^ t ≤ b
      · have hmod : b % 2 ^ t = b - 2 ^ t := by
          rw [Nat.mod_eq_sub_mod hbh, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hih
        simp [hbh]
        omega
      · have hmod : b % 2 ^ t = b := Nat.mod_eq_of_lt (by omega)
        rw [hmod] at hih
        simp [hbh]
        omega
    · exact ih next u w0 b hlen (by omega) hmem hb hu_val

def padList (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | b :: bs => List.replicate k b ++ padList (2 * k) bs

theorem padList_countP (k : ℕ) (bs : List ℕ) (w : List Bool) :
    (padList k bs).countP (fun idx => w.getD idx false) = k * bitSum w bs := by
  induction bs generalizing k with
  | nil => simp [padList, bitSum]
  | cons b bs ih =>
    simp only [padList, List.countP_append, List.countP_replicate, ih (2 * k), bitSum]
    cases w.getD b false <;> simp <;> ring

theorem card_filter_get (L : List ℕ) (p : ℕ → Bool) :
    (Finset.univ.filter (fun j : Fin L.length => p (L.get j) = true)).card = L.countP p := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.countP_cons, ← ih, Finset.card_filter, Finset.card_filter]
    show (∑ j : Fin (t.length + 1), if p ((a :: t).get j) = true then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, List.length_cons, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ]
    rw [Nat.add_comm]
    rfl

theorem countP_range_eq {m : ℕ} (x : Fin m → Bool) (w : List Bool)
    (hw : ∀ i : Fin m, w.getD i.val false = x i) :
    (List.range m).countP (fun idx => w.getD idx false) =
      (Finset.univ.filter (fun i : Fin m => x i = true)).card := by
  rw [← card_filter_get (List.range m) (fun idx => w.getD idx false)]
  rw [Finset.card_filter, Finset.card_filter]
  have hlen : (List.range m).length = m := List.length_range
  refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro b _; exact ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _
    have hget : (List.range m).get j = j.val := by simp
    rw [hget, hw ⟨j.val, by omega⟩]

theorem solve (m k r : ℕ) (hk : 1 ≤ k) (hq : m / k < 2 ^ r) :
    ∃ (gates : List Gate) (N : ℕ) (out : Fin N → ℕ),
      FanInTwo ⟨gates, 0⟩ ∧
      (gates.filter (fun g => g.op.eval [true] = false)).length ≤ r ∧
      gates.length ≤ m * (m - 1) + 4 * (m / k) ∧
      (∃ e : Fin m → Fin N, Function.Injective e ∧
        ∀ (x : Fin m → Bool) (i : Fin m), (Circuit.wires ⟨gates, 0⟩ (List.ofFn x)).getD (out (e i)) false = x i) ∧
      (∃ a : ℕ, ∀ x : Fin m → Bool,
        a ≤ (Finset.univ.filter (fun j : Fin N => (Circuit.wires ⟨gates, 0⟩ (List.ofFn x)).getD (out j) false = true)).card ∧
        (Finset.univ.filter (fun j : Fin N => (Circuit.wires ⟨gates, 0⟩ (List.ofFn x)).getD (out j) false = true)).card < a + k) := by
  set q := m / k
  set sn := sortNet m m
  obtain ⟨hsn_len, hsn_fan, hsn_not, hsn_olen, hsn_olt⟩ := sortNet_props m m (le_refl m)
  set u : List ℕ := (List.range q).map (fun i => sn.2.getD ((i + 1) * k - 1) 0)
  have hu_len : u.length = q := by simp [u]
  have hu_lt : ∀ w ∈ u, w < m + sn.1.length := by
    intro w hw
    simp only [u, List.mem_map, List.mem_range] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    have hidx : (i + 1) * k - 1 < sn.2.length := by
      rw [hsn_olen]
      have hmul : (i + 1) * k ≤ m := by
        have h1 : i + 1 ≤ q := by omega
        calc (i + 1) * k ≤ q * k := Nat.mul_le_mul_right k h1
          _ ≤ m := Nat.div_mul_le_self m k
      have hpos : 1 ≤ (i + 1) * k := by
        calc 1 = 1 * 1 := by simp
          _ ≤ (i + 1) * k := Nat.mul_le_mul (by omega) hk
      omega
    have hm : sn.2.getD ((i + 1) * k - 1) 0 ∈ sn.2 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      exact List.getElem_mem hidx
    exact hsn_olt _ hm
  set mi := markovInv r (m + sn.1.length) u
  obtain ⟨hmi_fan, hmi_not, hmi_len, hmi_zero, hmi_pos, hmi_olt⟩ :=
    markovInv_props r (m + sn.1.length) u (by rw [hu_len]; exact hq) hu_lt
  change fan2 mi.1 at hmi_fan
  change notCnt mi.1 ≤ r at hmi_not
  change mi.1.length ≤ 2 * (2 ^ mi.2.length - 1) at hmi_len
  change 0 < mi.2.length → 2 ^ (mi.2.length - 1) ≤ u.length at hmi_pos
  have hmi_4q : mi.1.length ≤ 4 * q := by
    by_cases hb0 : mi.2.length = 0
    · simp only [hb0, Nat.pow_zero, Nat.sub_self, Nat.mul_zero] at hmi_len; omega
    · have hpos : 0 < mi.2.length := by omega
      have h2 := hmi_pos hpos
      rw [hu_len] at h2
      have hpow : 2 ^ mi.2.length = 2 * 2 ^ (mi.2.length - 1) := by
        cases hlen : mi.2.length with
        | zero => omega
        | succ l => simp only [Nat.add_sub_cancel, Nat.pow_succ]; ring
      have hpow_le : 2 ^ mi.2.length ≤ 2 * q := by rw [hpow]; omega
      omega
  set gates := sn.1 ++ mi.1
  set outList := List.range m ++ padList k mi.2
  refine ⟨gates, outList.length, fun j => outList.get j, ?_, ?_, ?_, ?_, ?_⟩
  · exact fan2_append hsn_fan hmi_fan
  · change notCnt (sn.1 ++ mi.1) ≤ r
    rw [notCnt_append, hsn_not]; omega
  · show (sn.1 ++ mi.1).length ≤ m * (m - 1) + 4 * q
    rw [List.length_append]
    have h1 : sn.1.length = m * (m - 1) := hsn_len
    omega
  · refine ⟨fun i => ⟨i.val, by simp [outList]; omega⟩, ?_, ?_⟩
    · intro a b h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro x i
      dsimp only
      have hget : outList.get ⟨i.val, by simp [outList]; omega⟩ = i.val := by
        simp only [outList, List.get_eq_getElem]
        rw [List.getElem_append_left (by simp)]
        simp
      rw [hget, wires_eq_run, run_getD_lt _ (List.ofFn x) i.val (by simp)]
      simp [List.getD_eq_getElem?_getD]
  · refine ⟨k * (2 ^ mi.2.length - 1), ?_⟩
    intro x
    set w := run gates (List.ofFn x)
    have hcard : (Finset.univ.filter (fun j : Fin outList.length => (Circuit.wires ⟨gates, 0⟩ (List.ofFn x)).getD (outList.get j) false = true)).card =
        outList.countP (fun idx => w.getD idx false) := by
      rw [wires_eq_run]
      exact card_filter_get outList (fun idx => w.getD idx false)
    rw [hcard]
    simp only [outList, List.countP_append, padList_countP]
    have hwx : ∀ i : Fin m, w.getD i.val false = x i := by
      intro i
      rw [run_getD_lt _ (List.ofFn x) i.val (by simp)]
      simp [List.getD_eq_getElem?_getD]
    rw [countP_range_eq x w hwx]
    set pop := (Finset.univ.filter (fun i : Fin m => x i = true)).card
    have hpop_le : pop ≤ m := by
      have := popPrefix_le x m
      rwa [popPrefix_full] at this
    set w1 := run sn.1 (List.ofFn x)
    have hw1_len : w1.length = m + sn.1.length := by simp [w1, run_length]
    have hu_val : ∀ j < u.length, w1.getD (u.getD j 0) false = decide (j < pop / k) := by
      intro j hj
      rw [hu_len] at hj
      have huget : u.getD j 0 = sn.2.getD ((j + 1) * k - 1) 0 := by
        simp only [u, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
      rw [huget]
      have hmul : (j + 1) * k ≤ m := by
        calc (j + 1) * k ≤ q * k := Nat.mul_le_mul_right k (by omega)
          _ ≤ m := Nat.div_mul_le_self m k
      have hpos : 1 ≤ (j + 1) * k := by
        calc 1 = 1 * 1 := by simp
          _ ≤ (j + 1) * k := Nat.mul_le_mul (by omega) hk
      have hev := sortNet_eval x m (le_refl m) ((j + 1) * k - 1) (by omega)
      rw [popPrefix_full] at hev
      change w1.getD (sn.2.getD ((j + 1) * k - 1) 0) false = decide (j < pop / k)
      rw [hev]
      change decide ((j + 1) * k - 1 < pop) = decide (j < pop / k)
      have hiff : (j + 1) * k - 1 < pop ↔ j < pop / k := by
        have hle : (j + 1) * k ≤ pop ↔ j + 1 ≤ pop / k :=
          (Nat.le_div_iff_mul_le (by omega : 0 < k)).symm
        constructor <;> intro h <;> omega
      by_cases h : (j + 1) * k - 1 < pop
      · have h' : j < pop / k := hiff.mp h
        simp [h, h']
      · have h' : ¬ (j < pop / k) := fun hx => h (hiff.mpr hx)
        simp [h, h']
    have hdiv_le : pop / k ≤ u.length := by
      rw [hu_len]
      exact Nat.div_le_div_right hpop_le
    have hsum := markovInv_eval r (m + sn.1.length) u w1 (pop / k) hw1_len (by rw [hu_len]; exact hq) hu_lt hdiv_le hu_val
    have hw_eq : w = run mi.1 w1 := by simp [w, gates, w1, run_append]
    rw [hw_eq]
    have hdivmod : pop = k * (pop / k) + pop % k := (Nat.div_add_mod pop k).symm
    have hmod_lt : pop % k < k := Nat.mod_lt pop (by omega)
    have htot : pop + k * bitSum (run mi.1 w1) mi.2 = k * (2 ^ mi.2.length - 1) + pop % k := by
      have h1 : k * (pop / k) + k * bitSum (run mi.1 w1) mi.2 = k * (2 ^ mi.2.length - 1) := by
        rw [← Nat.mul_add, hsum]
      omega
    omega

end PEqualNP.Outside.L_lib_3443

theorem PEqualNP.Outside.L_lib_3443 : ∀ (m k r : ℕ), 1 ≤ k → m / k < 2 ^ r →
  ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (N : ℕ) (out : Fin N → ℕ),
    PEqualNP.MetaComplexity.FanInTwo ⟨gates, 0⟩ ∧
    (gates.filter (fun g => g.op.eval [true] = false)).length ≤ r ∧
    gates.length ≤ m * (m - 1) + 4 * (m / k) ∧
    (∃ e : Fin m → Fin N, Function.Injective e ∧
      ∀ (x : Fin m → Bool) (i : Fin m), (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gates, 0⟩ (List.ofFn x)).getD (out (e i)) false = x i) ∧
    (∃ a : ℕ, ∀ x : Fin m → Bool,
      a ≤ (Finset.univ.filter (fun j : Fin N => (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gates, 0⟩ (List.ofFn x)).getD (out j) false = true)).card ∧
      (Finset.univ.filter (fun j : Fin N => (PEqualNP.CircuitLowerBounds.Circuit.wires ⟨gates, 0⟩ (List.ofFn x)).getD (out j) false = true)).card < a + k) := by
  exact PEqualNP.Outside.L_lib_3443.solve

