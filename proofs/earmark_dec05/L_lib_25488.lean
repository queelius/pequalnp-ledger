import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25488_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def runW (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl stepW w

private def andG (a b : ℕ) : Gate := ⟨GateOp.and, [a, b]⟩
private def orG (a b : ℕ) : Gate := ⟨GateOp.or, [a, b]⟩

private lemma runW_nil (w : List Bool) : runW [] w = w := rfl
private lemma runW_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    runW (g :: gs) w = runW gs (stepW w g) := rfl
private lemma runW_append (gs1 gs2 : List Gate) (w : List Bool) :
    runW (gs1 ++ gs2) w = runW gs2 (runW gs1 w) := by
  simp [runW, List.foldl_append]

private lemma runW_length (gs : List Gate) (w : List Bool) :
    (runW gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [runW]
  | cons g gs ih =>
    rw [runW_cons, ih]; simp [stepW]; omega

private lemma getD_append_left (l1 l2 : List Bool) (i : ℕ) (hi : i < l1.length) :
    (l1 ++ l2).getD i false = l1.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right (l1 l2 : List Bool) (i : ℕ) (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i false = l2.getD (i - l1.length) false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma stepW_getD_lt (w : List Bool) (g : Gate) (i : ℕ) (hi : i < w.length) :
    (stepW w g).getD i false = w.getD i false :=
  getD_append_left w _ i hi

private lemma stepW_getD_new (w : List Bool) (g : Gate) :
    (stepW w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  rw [stepW, getD_append_right w _ w.length (le_refl _)]
  simp

private lemma runW_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (runW gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [runW_cons, ih _ (by simp [stepW]; omega)]
    exact stepW_getD_lt w g i hi

private lemma stepW_and_eval (w : List Bool) (a b : ℕ) :
    (stepW w (andG a b)).getD w.length false = (w.getD a false && w.getD b false) := by
  rw [stepW_getD_new]; simp [andG, GateOp.eval]

private lemma stepW_or_eval (w : List Bool) (a b : ℕ) :
    (stepW w (orG a b)).getD w.length false = (w.getD a false || w.getD b false) := by
  rw [stepW_getD_new]; simp [orG, GateOp.eval]

private def isMono (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

private lemma isMono_nil : isMono [] := fun _ h => by simp at h
private lemma isMono_append {gs1 gs2 : List Gate} (h1 : isMono gs1) (h2 : isMono gs2) :
    isMono (gs1 ++ gs2) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact h1 g h
  · exact h2 g h
private lemma isMono_and (a b : ℕ) : isMono [andG a b] := by
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [andG]
private lemma isMono_or (a b : ℕ) : isMono [orG a b] := by
  intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp [orG]

/-! ### Monotone insertion sorting network on arbitrary wire lists -/

private def insertBit (next x : ℕ) : List ℕ → List Gate × List ℕ
  | [] => ([], [x])
  | u :: us =>
    let r := insertBit (next + 2) (next + 1) us
    ([orG u x, andG u x] ++ r.1, next :: r.2)

private lemma insertBit_props (ws : List ℕ) (next x : ℕ) (hx : x < next) (hws : ∀ u ∈ ws, u < next) :
    (insertBit next x ws).1.length = 2 * ws.length ∧
    isMono (insertBit next x ws).1 ∧
    (insertBit next x ws).2.length = ws.length + 1 ∧
    (∀ u ∈ (insertBit next x ws).2, u < next + 2 * ws.length) := by
  induction ws generalizing next x with
  | nil =>
    refine ⟨by simp [insertBit], isMono_nil, rfl, ?_⟩
    intro u hu; simp only [insertBit, List.mem_singleton] at hu; subst hu; omega
  | cons u us ih =>
    have hu : u < next := hws u List.mem_cons_self
    have hus : ∀ v ∈ us, v < next + 2 := fun v hv => by have := hws v (List.mem_cons_of_mem _ hv); omega
    obtain ⟨hlen, hmono, houtlen, houtlt⟩ := ih (next + 2) (next + 1) (by omega) hus
    simp only [insertBit]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, hlen]; omega
    · exact isMono_append (isMono_append (isMono_or u x) (isMono_and u x)) hmono
    · simp only [List.length_cons, houtlen]
    · intro v hv
      simp only [List.length_cons]
      rcases List.mem_cons.mp hv with rfl | hv
      · omega
      · have := houtlt v hv; omega

private lemma insertBit_eval (ws : List ℕ) (next x : ℕ) (w0 : List Bool) (c : ℕ)
    (hlen : w0.length = next) (hx : x < next) (hws : ∀ u ∈ ws, u < next) (hc : c ≤ ws.length)
    (hsort : ∀ j < ws.length, w0.getD (ws.getD j 0) false = decide (j < c)) :
    ∀ j < ws.length + 1,
      (runW (insertBit next x ws).1 w0).getD ((insertBit next x ws).2.getD j 0) false =
        decide (j < c + (w0.getD x false).toNat) := by
  induction ws generalizing next x w0 c with
  | nil =>
    intro j hj
    simp only [List.length_nil] at hj hc
    have hj0 : j = 0 := by omega
    have hc0 : c = 0 := by omega
    subst hj0 hc0
    simp only [insertBit, runW_nil, List.getD_cons_zero]
    cases w0.getD x false <;> rfl
  | cons u us ih =>
    have hu : u < next := hws u List.mem_cons_self
    have hus : ∀ v ∈ us, v < next + 2 := fun v hv => by have := hws v (List.mem_cons_of_mem _ hv); omega
    set b := w0.getD x false
    set w_or := stepW w0 (orG u x)
    set w_mid := stepW w_or (andG u x)
    have hwor_len : w_or.length = next + 1 := by simp [w_or, stepW, hlen]
    have hwmid_len : w_mid.length = next + 2 := by simp [w_mid, stepW, hwor_len]
    have hrun_eq : runW (insertBit next x (u :: us)).1 w0 = runW (insertBit (next + 2) (next + 1) us).1 w_mid := by
      simp [insertBit, runW_append, runW_cons, runW_nil, w_or, w_mid]
    have hwu : w0.getD u false = decide (0 < c) := by
      have := hsort 0 (by simp); simpa using this
    have hnext_val : w_mid.getD next false = (w0.getD u false || b) := by
      rw [stepW_getD_lt w_or (andG u x) next (by omega), ← hlen]
      exact stepW_or_eval w0 u x
    have hnext1_val : w_mid.getD (next + 1) false = (w0.getD u false && b) := by
      have h1 : w_mid.getD (next + 1) false = (w_or.getD u false && w_or.getD x false) := by
        rw [← hwor_len]; exact stepW_and_eval w_or u x
      rw [h1, stepW_getD_lt w0 (orG u x) u (by omega), stepW_getD_lt w0 (orG u x) x (by omega)]
    have hsort_us : ∀ j < us.length, w_mid.getD (us.getD j 0) false = decide (j < c - 1) := by
      intro j hj
      have hj_lt : us.getD j 0 < next := by
        have hmem : us.getD j 0 ∈ us := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          exact List.getElem_mem hj
        exact hws _ (List.mem_cons_of_mem _ hmem)
      rw [stepW_getD_lt w_or (andG u x) _ (by omega), stepW_getD_lt w0 (orG u x) _ (by omega)]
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
      rw [runW_getD_lt _ w_mid next (by omega), hnext_val, hwu]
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

private def sortWires (base : ℕ) : List ℕ → List Gate × List ℕ
  | [] => ([], [])
  | u :: us =>
    let r1 := sortWires base us
    let r2 := insertBit (base + r1.1.length) u r1.2
    (r1.1 ++ r2.1, r2.2)

private lemma sortWires_props (base : ℕ) : ∀ (ws : List ℕ), (∀ u ∈ ws, u < base) →
    (sortWires base ws).1.length = ws.length * (ws.length - 1) ∧
    isMono (sortWires base ws).1 ∧
    (sortWires base ws).2.length = ws.length ∧
    (∀ v ∈ (sortWires base ws).2, v < base + (sortWires base ws).1.length)
  | [], _ => ⟨rfl, isMono_nil, rfl, by intro v hv; simp [sortWires] at hv⟩
  | u :: us, hws => by
    have hu : u < base := hws u List.mem_cons_self
    have hus : ∀ v ∈ us, v < base := fun v hv => hws v (List.mem_cons_of_mem _ hv)
    obtain ⟨hl1, hm1, ho1, hlt1⟩ := sortWires_props base us hus
    obtain ⟨hl2, hm2, ho2, hlt2⟩ :=
      insertBit_props (sortWires base us).2 (base + (sortWires base us).1.length) u (by omega) hlt1
    simp only [sortWires]
    refine ⟨?_, isMono_append hm1 hm2, ?_, ?_⟩
    · rw [List.length_append, hl2, hl1, ho1, List.length_cons]
      cases hlen : us.length with
      | zero => simp
      | succ d => simp only [Nat.add_sub_cancel]; ring
    · rw [ho2, ho1, List.length_cons]
    · intro v hv
      have h := hlt2 v hv
      rw [List.length_append, hl2, ho1]
      omega

private lemma sortWires_eval (base : ℕ) (w0 : List Bool) (hlen : w0.length = base) :
    ∀ (ws : List ℕ), (∀ u ∈ ws, u < base) →
      ∀ j < ws.length,
        (runW (sortWires base ws).1 w0).getD ((sortWires base ws).2.getD j 0) false =
          decide (j < (ws.map fun u => w0.getD u false).count true)
  | [], _, j, hj => by simp at hj
  | u :: us, hws, j, hj => by
    have hu : u < base := hws u List.mem_cons_self
    have hus : ∀ v ∈ us, v < base := fun v hv => hws v (List.mem_cons_of_mem _ hv)
    obtain ⟨hl1, _, ho1, hlt1⟩ := sortWires_props base us hus
    have ih := sortWires_eval base w0 hlen us hus
    set r1 := sortWires base us
    set w1 := runW r1.1 w0
    have hw1_len : w1.length = base + r1.1.length := by rw [runW_length, hlen]
    have hcount_le : (us.map fun v => w0.getD v false).count true ≤ r1.2.length := by
      rw [ho1]
      calc (us.map fun v => w0.getD v false).count true
          ≤ (us.map fun v => w0.getD v false).length := List.count_le_length
        _ = us.length := List.length_map ..
    have hev := insertBit_eval r1.2 (base + r1.1.length) u w1
      ((us.map fun v => w0.getD v false).count true) hw1_len (by omega) hlt1 hcount_le
      (by intro i hi; rw [ho1] at hi; exact ih i hi)
      j (by rw [ho1]; simpa using hj)
    have hwu : w1.getD u false = w0.getD u false := runW_getD_lt r1.1 w0 u (by omega)
    rw [hwu] at hev
    simp only [sortWires, runW_append]
    rw [hev]
    have hcnt : ((u :: us).map fun v => w0.getD v false).count true =
        (us.map fun v => w0.getD v false).count true + (w0.getD u false).toNat := by
      simp only [List.map_cons, List.count_cons]
      cases w0.getD u false <;> simp
    rw [hcnt]

/-! ### Dual-rail monotone compiler for a single circuit given negation wires -/

private inductive WRef where
  | cFalse
  | cTrue
  | wire (idx : ℕ)

private def evalWRef (w : List Bool) : WRef → Bool
  | .cFalse => false
  | .cTrue => true
  | .wire idx => w.getD idx false

private def mkAndGate : List WRef → Gate
  | [] => ⟨GateOp.and, []⟩
  | [a] =>
    match a with
    | .cFalse => ⟨GateOp.or, []⟩
    | .cTrue => ⟨GateOp.and, []⟩
    | .wire i => ⟨GateOp.and, [i]⟩
  | a :: b :: _ =>
    match a, b with
    | .cFalse, _ => ⟨GateOp.or, []⟩
    | _, .cFalse => ⟨GateOp.or, []⟩
    | .cTrue, .cTrue => ⟨GateOp.and, []⟩
    | .cTrue, .wire j => ⟨GateOp.and, [j]⟩
    | .wire i, .cTrue => ⟨GateOp.and, [i]⟩
    | .wire i, .wire j => ⟨GateOp.and, [i, j]⟩

private def mkOrGate : List WRef → Gate
  | [] => ⟨GateOp.or, []⟩
  | [a] =>
    match a with
    | .cFalse => ⟨GateOp.or, []⟩
    | .cTrue => ⟨GateOp.and, []⟩
    | .wire i => ⟨GateOp.or, [i]⟩
  | a :: b :: _ =>
    match a, b with
    | .cTrue, _ => ⟨GateOp.and, []⟩
    | _, .cTrue => ⟨GateOp.and, []⟩
    | .cFalse, .cFalse => ⟨GateOp.or, []⟩
    | .cFalse, .wire j => ⟨GateOp.or, [j]⟩
    | .wire i, .cFalse => ⟨GateOp.or, [i]⟩
    | .wire i, .wire j => ⟨GateOp.or, [i, j]⟩

private lemma mkAndGate_mono (l : List WRef) :
    (mkAndGate l).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ (mkAndGate l).inputs.length ≤ 2 := by
  rcases l with _ | ⟨a, _ | ⟨b, _⟩⟩
  · simp [mkAndGate]
  · cases a <;> simp [mkAndGate]
  · cases a <;> cases b <;> simp [mkAndGate]

private lemma mkOrGate_mono (l : List WRef) :
    (mkOrGate l).op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ (mkOrGate l).inputs.length ≤ 2 := by
  rcases l with _ | ⟨a, _ | ⟨b, _⟩⟩
  · simp [mkOrGate]
  · cases a <;> simp [mkOrGate]
  · cases a <;> cases b <;> simp [mkOrGate]

private lemma mkAndGate_eval (w : List Bool) (l : List WRef) (hl : l.length ≤ 2) :
    (mkAndGate l).op.eval ((mkAndGate l).inputs.map fun i => w.getD i false) =
      (l.map (evalWRef w)).all id := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩
  · simp [mkAndGate, GateOp.eval]
  · cases a <;> simp [mkAndGate, GateOp.eval, evalWRef]
  · cases a <;> cases b <;> simp [mkAndGate, GateOp.eval, evalWRef]
  · simp at hl

private lemma mkOrGate_eval (w : List Bool) (l : List WRef) (hl : l.length ≤ 2) :
    (mkOrGate l).op.eval ((mkOrGate l).inputs.map fun i => w.getD i false) =
      (l.map (evalWRef w)).any id := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩
  · simp [mkOrGate, GateOp.eval]
  · cases a <;> simp [mkOrGate, GateOp.eval, evalWRef]
  · cases a <;> cases b <;> simp [mkOrGate, GateOp.eval, evalWRef]
  · simp at hl

private lemma not_all_eq_any_not (l : List Bool) :
    (!(l.all id)) = (l.map (!·)).any id := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp only [List.map_cons, List.all_cons, List.any_cons, id_eq,
      Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, ih]

private lemma not_any_eq_all_not (l : List Bool) :
    (!(l.any id)) = (l.map (!·)).all id := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp only [List.map_cons, List.all_cons, List.any_cons, id_eq,
      Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, ih]

private def posRef (n base j idx : ℕ) : WRef :=
  if idx < n then .wire idx
  else if idx < n + j then .wire (base + 2 * (idx - n))
  else .cFalse

private def negRef (n base : ℕ) (negW : ℕ → ℕ) (j idx : ℕ) : WRef :=
  if idx < n then .wire (negW idx)
  else if idx < n + j then .wire (base + 2 * (idx - n) + 1)
  else .cTrue

private def compileGate (n base : ℕ) (negW : ℕ → ℕ) (j : ℕ) (g : Gate) : List Gate :=
  match g.op with
  | .and =>
    [mkAndGate (g.inputs.map (posRef n base j)),
     mkOrGate (g.inputs.map (negRef n base negW j))]
  | .or =>
    [mkOrGate (g.inputs.map (posRef n base j)),
     mkAndGate (g.inputs.map (negRef n base negW j))]
  | .not =>
    match g.inputs with
    | [] => [⟨GateOp.and, []⟩, ⟨GateOp.or, []⟩]
    | idx :: _ => [mkAndGate [negRef n base negW j idx], mkAndGate [posRef n base j idx]]
  | _ => [⟨GateOp.or, []⟩, ⟨GateOp.and, []⟩]

private lemma compileGate_len (n base : ℕ) (negW : ℕ → ℕ) (j : ℕ) (g : Gate) :
    (compileGate n base negW j g).length = 2 := by
  rcases g with ⟨op, ins⟩
  cases op with
  | not => cases ins <;> simp [compileGate]
  | _ => simp [compileGate]

private lemma compileGate_mono (n base : ℕ) (negW : ℕ → ℕ) (j : ℕ) (g : Gate) :
    isMono (compileGate n base negW j g) := by
  cases hg : g.op with
  | and =>
    intro h hh
    simp only [compileGate, hg, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact mkAndGate_mono _
    · exact mkOrGate_mono _
  | or =>
    intro h hh
    simp only [compileGate, hg, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl
    · exact mkOrGate_mono _
    · exact mkAndGate_mono _
  | not =>
    intro h hh
    cases hgi : g.inputs with
    | nil =>
      simp only [compileGate, hg, hgi, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl <;> simp
    | cons idx _ =>
      simp only [compileGate, hg, hgi, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · exact mkAndGate_mono _
      · exact mkAndGate_mono _
  | mod _ =>
    intro h hh
    simp only [compileGate, hg, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> simp
  | maj =>
    intro h hh
    simp only [compileGate, hg, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl <;> simp

private def compileList (n base : ℕ) (negW : ℕ → ℕ) : ℕ → List Gate → List Gate
  | _, [] => []
  | j, g :: gs => compileGate n base negW j g ++ compileList n base negW (j + 1) gs

private lemma compileList_len (n base : ℕ) (negW : ℕ → ℕ) : ∀ j gs,
    (compileList n base negW j gs).length = 2 * gs.length
  | _, [] => by simp [compileList]
  | j, g :: gs => by
    simp only [compileList, List.length_append, compileGate_len, compileList_len n base negW (j + 1) gs,
      List.length_cons]
    omega

private lemma compileList_mono (n base : ℕ) (negW : ℕ → ℕ) : ∀ j gs,
    isMono (compileList n base negW j gs)
  | _, [] => isMono_nil
  | j, g :: gs => isMono_append (compileGate_mono n base negW j g) (compileList_mono n base negW (j + 1) gs)

private lemma compileList_correct {n : ℕ} (x : Fin n → Bool) (base : ℕ) (negW : ℕ → ℕ)
    (hn_le : n ≤ base) (hneg_lt : ∀ i < n, negW i < base) :
    ∀ (gs : List Gate) (j : ℕ) (wc wm : List Bool),
      wc.length = n + j →
      wm.length = base + 2 * j →
      (∀ i (hi : i < n), wm.getD i false = x ⟨i, hi⟩ ∧ wm.getD (negW i) false = !(x ⟨i, hi⟩)) →
      (∀ i (hi : i < n), wc.getD i false = x ⟨i, hi⟩) →
      (∀ t < j, wm.getD (base + 2 * t) false = wc.getD (n + t) false ∧
                wm.getD (base + 2 * t + 1) false = !(wc.getD (n + t) false)) →
      (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
      ∀ t < j + gs.length,
        (runW (compileList n base negW j gs) wm).getD (base + 2 * t) false =
          (runW gs wc).getD (n + t) false ∧
        (runW (compileList n base negW j gs) wm).getD (base + 2 * t + 1) false =
          !((runW gs wc).getD (n + t) false)
  | [], j, wc, wm, _, _, _, _, hinv, _, t, ht => by
    simp only [List.length_nil, Nat.add_zero] at ht
    simpa [compileList, runW_nil] using hinv t ht
  | g :: gs, j, wc, wm, hwc_len, hwm_len, hbase_in, hwc_in, hinv, hfan, t, ht => by
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ h ∈ gs, h.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ h.inputs.length ≤ 2 :=
      fun h hh => hfan h (List.mem_cons_of_mem _ hh)
    have hpos : ∀ idx, evalWRef wm (posRef n base j idx) = wc.getD idx false := by
      intro idx
      by_cases hkn : idx < n
      · simp only [posRef, hkn, ↓reduceIte, evalWRef]
        rw [(hbase_in idx hkn).1, hwc_in idx hkn]
      · by_cases hkj : idx < n + j
        · simp only [posRef, hkn, hkj, ↓reduceIte, evalWRef]
          have hsub : n + (idx - n) = idx := by omega
          simpa [hsub] using (hinv (idx - n) (by omega)).1
        · simp only [posRef, hkn, hkj, ↓reduceIte, evalWRef]
          rw [List.getD_eq_default _ _ (by omega)]
    have hneg : ∀ idx, evalWRef wm (negRef n base negW j idx) = !(wc.getD idx false) := by
      intro idx
      by_cases hkn : idx < n
      · simp only [negRef, hkn, ↓reduceIte, evalWRef]
        rw [(hbase_in idx hkn).2, hwc_in idx hkn]
      · by_cases hkj : idx < n + j
        · simp only [negRef, hkn, hkj, ↓reduceIte, evalWRef]
          have hsub : n + (idx - n) = idx := by omega
          simpa [hsub] using (hinv (idx - n) (by omega)).2
        · simp only [negRef, hkn, hkj, ↓reduceIte, evalWRef]
          rw [List.getD_eq_default _ _ (by omega)]; rfl
    have hpos_step : ∀ g1 idx, evalWRef (stepW wm g1) (posRef n base j idx) = wc.getD idx false := by
      intro g1 idx
      by_cases hkn : idx < n
      · simp only [posRef, hkn, ↓reduceIte, evalWRef]
        rw [stepW_getD_lt _ _ _ (by omega), (hbase_in idx hkn).1, hwc_in idx hkn]
      · by_cases hkj : idx < n + j
        · simp only [posRef, hkn, hkj, ↓reduceIte, evalWRef]
          rw [stepW_getD_lt _ _ _ (by omega)]
          have hsub : n + (idx - n) = idx := by omega
          simpa [hsub] using (hinv (idx - n) (by omega)).1
        · simp only [posRef, hkn, hkj, ↓reduceIte, evalWRef]
          rw [List.getD_eq_default _ _ (by omega)]
    have hneg_step : ∀ g1 idx, evalWRef (stepW wm g1) (negRef n base negW j idx) = !(wc.getD idx false) := by
      intro g1 idx
      by_cases hkn : idx < n
      · simp only [negRef, hkn, ↓reduceIte, evalWRef]
        have := hneg_lt idx hkn
        rw [stepW_getD_lt _ _ _ (by omega), (hbase_in idx hkn).2, hwc_in idx hkn]
      · by_cases hkj : idx < n + j
        · simp only [negRef, hkn, hkj, ↓reduceIte, evalWRef]
          rw [stepW_getD_lt _ _ _ (by omega)]
          have hsub : n + (idx - n) = idx := by omega
          simpa [hsub] using (hinv (idx - n) (by omega)).2
        · simp only [negRef, hkn, hkj, ↓reduceIte, evalWRef]
          rw [List.getD_eq_default _ _ (by omega)]; rfl
    let cg := compileGate n base negW j g
    have hcg_len : cg.length = 2 := compileGate_len n base negW j g
    set wm' := runW cg wm
    set wc' := stepW wc g
    have hwm'_len : wm'.length = base + 2 * (j + 1) := by rw [runW_length, hwm_len, hcg_len]; omega
    have hwc'_len : wc'.length = n + (j + 1) := by simp [wc', stepW, hwc_len]; omega
    have hstep2 : ∀ g1 g2 : Gate,
        (runW [g1, g2] wm).getD (base + 2 * j) false =
          g1.op.eval (g1.inputs.map fun i => wm.getD i false) ∧
        (runW [g1, g2] wm).getD (base + 2 * j + 1) false =
          g2.op.eval (g2.inputs.map fun i => (stepW wm g1).getD i false) := by
      intro g1 g2
      constructor
      · rw [runW_cons, runW_cons, runW_nil, stepW_getD_lt _ _ _ (by simp [stepW, hwm_len])]
        simpa [hwm_len] using stepW_getD_new wm g1
      · rw [runW_cons, runW_cons, runW_nil]
        have hlen1 : (stepW wm g1).length = base + 2 * j + 1 := by simp [stepW, hwm_len]
        simpa [hlen1] using stepW_getD_new (stepW wm g1) g2
    have hwc'_new : wc'.getD (n + j) false = g.op.eval (g.inputs.map fun i => wc.getD i false) := by
      simpa [hwc_len] using stepW_getD_new wc g
    have hcg_eval :
        wm'.getD (base + 2 * j) false = wc'.getD (n + j) false ∧
        wm'.getD (base + 2 * j + 1) false = !(wc'.getD (n + j) false) := by
      rcases hg.1 with hop | hop | hop
      · have hcg_eq : cg = [mkAndGate (g.inputs.map (posRef n base j)),
                            mkOrGate (g.inputs.map (negRef n base negW j))] := by
          simp [cg, compileGate, hop]
        have ⟨h1, h2⟩ := hstep2 (mkAndGate (g.inputs.map (posRef n base j)))
          (mkOrGate (g.inputs.map (negRef n base negW j)))
        rw [show wm' = runW [mkAndGate (g.inputs.map (posRef n base j)),
              mkOrGate (g.inputs.map (negRef n base negW j))] wm by rw [← hcg_eq]]
        rw [h1, h2, hwc'_new, hop, mkAndGate_eval wm _ (by simp [hg.2]),
          mkOrGate_eval (stepW wm _) _ (by simp [hg.2])]
        simp only [GateOp.eval, List.map_map, Function.comp_def, hpos, hneg_step]
        have hnot := not_all_eq_any_not (g.inputs.map fun i => wc.getD i false)
        rw [List.map_map] at hnot
        exact ⟨trivial, hnot.symm⟩
      · have hcg_eq : cg = [mkOrGate (g.inputs.map (posRef n base j)),
                            mkAndGate (g.inputs.map (negRef n base negW j))] := by
          simp [cg, compileGate, hop]
        have ⟨h1, h2⟩ := hstep2 (mkOrGate (g.inputs.map (posRef n base j)))
          (mkAndGate (g.inputs.map (negRef n base negW j)))
        rw [show wm' = runW [mkOrGate (g.inputs.map (posRef n base j)),
              mkAndGate (g.inputs.map (negRef n base negW j))] wm by rw [← hcg_eq]]
        rw [h1, h2, hwc'_new, hop, mkOrGate_eval wm _ (by simp [hg.2]),
          mkAndGate_eval (stepW wm _) _ (by simp [hg.2])]
        simp only [GateOp.eval, List.map_map, Function.comp_def, hpos, hneg_step]
        have hnot := not_any_eq_all_not (g.inputs.map fun i => wc.getD i false)
        rw [List.map_map] at hnot
        exact ⟨trivial, hnot.symm⟩
      · cases hgi : g.inputs with
        | nil =>
          have hcg_eq : cg = [⟨GateOp.and, []⟩, ⟨GateOp.or, []⟩] := by
            dsimp only [cg, compileGate]; rw [hop, hgi]
          have ⟨h1, h2⟩ := hstep2 ⟨GateOp.and, []⟩ ⟨GateOp.or, []⟩
          rw [show wm' = runW [⟨GateOp.and, []⟩, ⟨GateOp.or, []⟩] wm by rw [← hcg_eq]]
          rw [h1, h2, hwc'_new, hop, hgi]
          simp [GateOp.eval]
        | cons idx _ =>
          have hcg_eq : cg = [mkAndGate [negRef n base negW j idx], mkAndGate [posRef n base j idx]] := by
            dsimp only [cg, compileGate]; rw [hop, hgi]
          have ⟨h1, h2⟩ := hstep2 (mkAndGate [negRef n base negW j idx]) (mkAndGate [posRef n base j idx])
          rw [show wm' = runW [mkAndGate [negRef n base negW j idx], mkAndGate [posRef n base j idx]] wm by
            rw [← hcg_eq]]
          rw [h1, h2, hwc'_new, hop, hgi, mkAndGate_eval wm _ (by simp),
            mkAndGate_eval (stepW wm _) _ (by simp)]
          simp [GateOp.eval, hneg, hpos_step]
    have hbase_in' : ∀ i (hi : i < n),
        wm'.getD i false = x ⟨i, hi⟩ ∧ wm'.getD (negW i) false = !(x ⟨i, hi⟩) := by
      intro i hi
      have := hneg_lt i hi
      rw [runW_getD_lt cg wm i (by omega), runW_getD_lt cg wm (negW i) (by omega)]
      exact hbase_in i hi
    have hwc_in' : ∀ i (hi : i < n), wc'.getD i false = x ⟨i, hi⟩ := by
      intro i hi
      dsimp only [wc']
      rw [stepW_getD_lt _ _ _ (by omega)]
      exact hwc_in i hi
    have hinv' : ∀ t' < j + 1,
        wm'.getD (base + 2 * t') false = wc'.getD (n + t') false ∧
        wm'.getD (base + 2 * t' + 1) false = !(wc'.getD (n + t') false) := by
      intro t' ht'
      by_cases hteq : t' = j
      · subst hteq; exact hcg_eval
      · have htlt : t' < j := by omega
        dsimp only [wc']
        rw [runW_getD_lt cg wm (base + 2 * t') (by omega),
            runW_getD_lt cg wm (base + 2 * t' + 1) (by omega),
            stepW_getD_lt _ _ _ (by omega)]
        exact hinv t' htlt
    rw [compileList, runW_append, runW_cons]
    exact compileList_correct x base negW hn_le hneg_lt gs (j + 1) wc' wm'
      hwc'_len hwm'_len hbase_in' hwc_in' hinv' hgs t (by simp at ht; omega)

/-! ### Building the n pseudo-negation sorting networks -/

private def negNets (n k : ℕ) : ℕ → ℕ → List Gate × List ℕ
  | _, 0 => ([], [])
  | base, m + 1 =>
    let r1 := negNets n k base m
    let curBase := base + r1.1.length
    let sn := sortWires curBase ((List.range n).erase m)
    (r1.1 ++ sn.1, r1.2 ++ [sn.2.getD (k - 1) 0])

private lemma erase_range_len (n m : ℕ) (hm : m < n) : ((List.range n).erase m).length = n - 1 := by
  have hmem : m ∈ List.range n := List.mem_range.mpr hm
  rw [List.length_erase_of_mem hmem, List.length_range]

private lemma negNets_props (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n) (base : ℕ) (hbase : n ≤ base) :
    ∀ m ≤ n,
      (negNets n k base m).1.length = m * ((n - 1) * (n - 2)) ∧
      isMono (negNets n k base m).1 ∧
      (negNets n k base m).2.length = m ∧
      (∀ i < m, (negNets n k base m).2.getD i 0 < base + (negNets n k base m).1.length)
  | 0, _ => ⟨by simp [negNets], isMono_nil, rfl, by intro i hi; omega⟩
  | m + 1, hm => by
    obtain ⟨hl1, hm1, ho1, hlt1⟩ := negNets_props n k hk hkn base hbase m (by omega)
    set r1 := negNets n k base m
    set curBase := base + r1.1.length
    have hws_lt : ∀ u ∈ (List.range n).erase m, u < curBase := by
      intro u hu
      have : u ∈ List.range n := List.mem_of_mem_erase hu
      rw [List.mem_range] at this
      omega
    obtain ⟨hl2, hm2, ho2, hlt2⟩ := sortWires_props curBase ((List.range n).erase m) hws_lt
    have helen : ((List.range n).erase m).length = n - 1 := erase_range_len n m (by omega)
    simp only [negNets]
    refine ⟨?_, isMono_append hm1 hm2, ?_, ?_⟩
    · rw [List.length_append, hl2, helen, hl1]
      have hsub : n - 1 - 1 = n - 2 := by omega
      rw [hsub]; ring
    · rw [List.length_append, ho1]; simp
    · intro i hi
      by_cases him : i < m
      · have hilen : i < (negNets n k base m).2.length := by rw [ho1]; exact him
        have hget : ((negNets n k base m).2 ++ [(sortWires curBase ((List.range n).erase m)).2.getD (k - 1) 0]).getD i 0 =
            (negNets n k base m).2.getD i 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hilen]
        rw [hget, List.length_append]
        have := hlt1 i him
        have hle : base + (negNets n k base m).1.length ≤
            base + ((negNets n k base m).1.length + (sortWires curBase ((List.range n).erase m)).1.length) := by
          omega
        exact lt_of_lt_of_le this hle
      · have heq : i = m := by omega
        rw [heq]
        have hget : (r1.2 ++ [(sortWires curBase ((List.range n).erase m)).2.getD (k - 1) 0]).getD m 0 =
            (sortWires curBase ((List.range n).erase m)).2.getD (k - 1) 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : r1.2.length ≤ m), ho1]
        rw [hget, List.length_append]
        have hklt : k - 1 < (sortWires curBase ((List.range n).erase m)).2.length := by
          rw [ho2, helen]; omega
        have hmem : (sortWires curBase ((List.range n).erase m)).2.getD (k - 1) 0 ∈
            (sortWires curBase ((List.range n).erase m)).2 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some]
          exact List.getElem_mem hklt
        have := hlt2 _ hmem
        dsimp only [r1, curBase] at *
        omega

private lemma count_range_eq_card {n : ℕ} (x : Fin n → Bool) :
    ((List.range n).map fun u => (List.ofFn x).getD u false).count true =
      (Finset.univ.filter fun i : Fin n => x i = true).card := by
  have h1 : (List.range n).map (fun u => (List.ofFn x).getD u false) = List.ofFn x := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hin : i < n := by simpa using hi2
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, hin, ↓reduceDIte, Option.getD_some, List.getElem_ofFn]
  rw [h1]
  have h2 : (List.ofFn x).count true =
      ((List.finRange n).filter fun i : Fin n => x i == true).length := by
    rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    rfl
  rw [h2]
  have h3 : (Finset.univ.filter fun i : Fin n => x i = true).val =
      ((List.finRange n).filter fun i : Fin n => x i == true) := by
    simp [Finset.univ, Fintype.elems, Fin.fintype]
  rw [Finset.card_def, h3, Multiset.coe_card]

private lemma count_erase_range {n : ℕ} (x : Fin n → Bool) (m : ℕ) (hm : m < n) :
    (((List.range n).erase m).map fun u => (List.ofFn x).getD u false).count true +
      (x ⟨m, hm⟩).toNat =
    (Finset.univ.filter fun i : Fin n => x i = true).card := by
  rw [← count_range_eq_card x]
  have hperm : List.Perm (m :: (List.range n).erase m) (List.range n) :=
    (List.perm_cons_erase (List.mem_range.mpr hm)).symm
  have hcnt := (hperm.map (fun u => (List.ofFn x).getD u false)).count_eq true
  rw [← hcnt, List.map_cons, List.count_cons]
  have hget : (List.ofFn x).getD m false = x ⟨m, hm⟩ := by
    simp [List.getD_eq_getElem?_getD, hm]
  rw [hget]
  cases x ⟨m, hm⟩ <;> simp

private lemma negNets_eval {n k : ℕ} (x : Fin n → Bool) (hk : 1 ≤ k) (hkn : k < n)
    (base : ℕ) (w0 : List Bool) (hw0_len : w0.length = base) (hbase : n ≤ base)
    (hw0_in : ∀ i (hi : i < n), w0.getD i false = x ⟨i, hi⟩) :
    ∀ m ≤ n, ∀ i (hi : i < m),
      (runW (negNets n k base m).1 w0).getD ((negNets n k base m).2.getD i 0) false =
        decide (k - 1 < (((List.range n).erase i).map fun u => (List.ofFn x).getD u false).count true)
  | 0, _, i, hi => by omega
  | m + 1, hm, i, hi => by
    obtain ⟨hl1, _, ho1, hlt1⟩ := negNets_props n k hk hkn base hbase m (by omega)
    set r1 := negNets n k base m
    set curBase := base + r1.1.length
    set w1 := runW r1.1 w0
    have hw1_len : w1.length = curBase := by rw [runW_length, hw0_len]
    simp only [negNets, runW_append]
    by_cases him : i < m
    · have hget : (r1.2 ++ [(sortWires curBase ((List.range n).erase m)).2.getD (k - 1) 0]).getD i 0 =
          r1.2.getD i 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < r1.2.length)]
      rw [hget, runW_getD_lt _ w1 _ (by rw [hw1_len]; exact hlt1 i him)]
      exact negNets_eval x hk hkn base w0 hw0_len hbase hw0_in m (by omega) i him
    · have heq : i = m := by omega
      rw [heq]
      have hget : (r1.2 ++ [(sortWires curBase ((List.range n).erase m)).2.getD (k - 1) 0]).getD m 0 =
          (sortWires curBase ((List.range n).erase m)).2.getD (k - 1) 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : r1.2.length ≤ m), ho1]
      rw [hget]
      have hws_lt : ∀ u ∈ (List.range n).erase m, u < curBase := by
        intro u hu
        have := List.mem_range.mp (List.mem_of_mem_erase hu); omega
      have helen : ((List.range n).erase m).length = n - 1 := erase_range_len n m (by omega)
      have hev := sortWires_eval curBase w1 hw1_len ((List.range n).erase m) hws_lt (k - 1) (by omega)
      rw [hev]
      have hmap : ((List.range n).erase m).map (fun u => w1.getD u false) =
          ((List.range n).erase m).map (fun u => (List.ofFn x).getD u false) := by
        apply List.map_congr_left
        intro u hu
        have hun : u < n := List.mem_range.mp (List.mem_of_mem_erase hu)
        rw [runW_getD_lt _ w0 u (by omega), hw0_in u hun]
        simp [List.getD_eq_getElem?_getD, hun]
      rw [hmap]

private lemma solve : ∀ (n k : ℕ) (f : (Fin n → Bool) → Bool),
    (∀ x : Fin n → Bool, (Finset.univ.filter (fun i => x i = true)).card < k → f x = false) →
    (∀ x : Fin n → Bool, k < (Finset.univ.filter (fun i => x i = true)).card → f x = true) →
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize n f s →
      ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
        C.size ≤ 2 * s + 2 * n ^ 3 + 2 ∧ ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
  intro n k f hlo hhi s ⟨C0, hfan0, hsize0, heval0⟩
  by_cases hk0 : k = 0
  · subst hk0
    by_cases hf0 : f (fun _ => false) = true
    · refine ⟨⟨[⟨GateOp.and, []⟩], n⟩, ?_, ?_, ?_⟩
      · intro g hg; simp only [List.mem_singleton] at hg; subst hg; simp
      · simp [Circuit.size]
      · intro x
        have hev : (Circuit.wires ⟨[⟨GateOp.and, []⟩], n⟩ (List.ofFn x)).getD n false = true := by
          change (stepW (List.ofFn x) ⟨GateOp.and, []⟩).getD n false = true
          have hnew := stepW_getD_new (List.ofFn x) ⟨GateOp.and, []⟩
          rw [List.length_ofFn] at hnew
          rw [hnew]; simp [GateOp.eval]
        change (Circuit.wires ⟨[⟨GateOp.and, []⟩], n⟩ (List.ofFn x)).getD n false = f x
        rw [hev]
        by_cases hcard : 0 < (Finset.univ.filter fun i : Fin n => x i = true).card
        · exact (hhi x hcard).symm
        · have hzero : x = fun _ => false := by
            funext i
            by_contra hne
            have hxt : x i = true := by cases hx : x i <;> simp_all
            have : 0 < (Finset.univ.filter fun j : Fin n => x j = true).card :=
              Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt⟩⟩
            omega
          rw [hzero, hf0]
    · have hf0' : f (fun _ => false) = false := Bool.eq_false_iff.mpr hf0
      by_cases hn0 : n = 0
      · subst hn0
        refine ⟨⟨[], 0⟩, by intro g hg; simp at hg, by simp [Circuit.size], ?_⟩
        intro x
        have hx : x = fun _ => false := by funext i; exact Fin.elim0 i
        rw [hx, hf0']; rfl
      · have hn1 : 1 ≤ n := by omega
        let sn := sortWires n (List.range n)
        obtain ⟨hsn_len, hsn_mono, hsn_out, _⟩ := sortWires_props n (List.range n) (fun u hu => List.mem_range.mp hu)
        refine ⟨⟨sn.1, sn.2.getD 0 0⟩, hsn_mono, ?_, ?_⟩
        · simp only [Circuit.size, sn, hsn_len, List.length_range]
          have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
          have h2 : n * n ≤ n * n * n := Nat.le_mul_of_pos_right (n * n) hn1
          have h3 : n ^ 3 = n * n * n := by ring
          omega
        · intro x
          change (runW sn.1 (List.ofFn x)).getD (sn.2.getD 0 0) false = f x
          rw [sortWires_eval n (List.ofFn x) (by simp) (List.range n) (fun u hu => List.mem_range.mp hu) 0 (by simp; omega)]
          rw [count_range_eq_card x]
          by_cases hcard : 0 < (Finset.univ.filter fun i : Fin n => x i = true).card
          · simp [hcard, hhi x hcard]
          · have hzero : x = fun _ => false := by
              funext i
              by_contra hne
              have hxt : x i = true := by cases hx : x i <;> simp_all
              have : 0 < (Finset.univ.filter fun j : Fin n => x j = true).card :=
                Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt⟩⟩
              omega
            simp [hcard, hzero, hf0']
  · by_cases hkn : k < n
    · -- General case: 1 ≤ k < n
      have hk1 : 1 ≤ k := by omega
      have hn2 : 2 ≤ n := by omega
      let snAll := sortWires n (List.range n)
      obtain ⟨hsn_len, hsn_mono, hsn_out, hsn_lt⟩ :=
        sortWires_props n (List.range n) (fun u hu => List.mem_range.mp hu)
      let base1 := n + snAll.1.length
      let t_ge_k := snAll.2.getD (k - 1) 0
      let t_ge_k1 := snAll.2.getD k 0
      let nn := negNets n k base1 n
      obtain ⟨hnn_len, hnn_mono, hnn_out, hnn_lt⟩ :=
        negNets_props n k hk1 hkn base1 (by omega) n (le_refl n)
      let base2 := base1 + nn.1.length
      let negW : ℕ → ℕ := fun i => nn.2.getD i 0
      by_cases hout : C0.output < n + C0.size
      · let comp := compileList n base2 negW 0 C0.gates
        let outE := if C0.output < n then C0.output else base2 + 2 * (C0.output - n)
        let base3 := base2 + comp.length
        let gsFin := [andG t_ge_k outE, orG t_ge_k1 base3]
        let allGs := snAll.1 ++ nn.1 ++ comp ++ gsFin
        refine ⟨⟨allGs, base3 + 1⟩, ?_, ?_, ?_⟩
        · exact isMono_append (isMono_append (isMono_append hsn_mono hnn_mono)
            (compileList_mono n base2 negW 0 C0.gates))
            (isMono_append (isMono_and _ _) (isMono_or _ _))
        · simp only [Circuit.size, allGs, snAll, nn, comp, gsFin, List.length_append, hsn_len,
            hnn_len, compileList_len, List.length_cons, List.length_nil, List.length_range]
          have hs0 : C0.gates.length ≤ s := hsize0
          have h1 : n * (n - 1) ≤ n ^ 3 := by
            have ha : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
            have hb : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
            have hc : n ^ 3 = n * n * n := by ring
            omega
          have h2 : n * ((n - 1) * (n - 2)) ≤ n ^ 3 := by
            have ha : (n - 1) * (n - 2) ≤ n * n := Nat.mul_le_mul (Nat.sub_le n 1) (Nat.sub_le n 2)
            have hb : n * ((n - 1) * (n - 2)) ≤ n * (n * n) := Nat.mul_le_mul_left n ha
            have hc : n ^ 3 = n * (n * n) := by ring
            omega
          omega
        · intro x
          change (runW (snAll.1 ++ nn.1 ++ comp ++ gsFin) (List.ofFn x)).getD (base3 + 1) false = f x
          rw [runW_append, runW_append, runW_append]
          set w1 := runW snAll.1 (List.ofFn x)
          set w2 := runW nn.1 w1
          set w3 := runW comp w2
          have hw1_len : w1.length = base1 := by rw [runW_length]; simp [base1]
          have hw2_len : w2.length = base2 := by rw [runW_length, hw1_len]
          have hw3_len : w3.length = base3 := by rw [runW_length, hw2_len]
          have htk_lt : t_ge_k < base1 := by
            apply hsn_lt
            have hklt : k - 1 < snAll.2.length := by rw [hsn_out, List.length_range]; omega
            simp only [t_ge_k, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some]
            exact List.getElem_mem hklt
          have htk1_lt : t_ge_k1 < base1 := by
            apply hsn_lt
            have hklt : k < snAll.2.length := by rw [hsn_out, List.length_range]; omega
            simp only [t_ge_k1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt, Option.getD_some]
            exact List.getElem_mem hklt
          have htk_val : w1.getD t_ge_k false =
              decide (k - 1 < (Finset.univ.filter fun i : Fin n => x i = true).card) := by
            rw [← count_range_eq_card x]
            exact sortWires_eval n (List.ofFn x) (by simp) (List.range n)
              (fun u hu => List.mem_range.mp hu) (k - 1) (by simp; omega)
          have htk1_val : w1.getD t_ge_k1 false =
              decide (k < (Finset.univ.filter fun i : Fin n => x i = true).card) := by
            rw [← count_range_eq_card x]
            exact sortWires_eval n (List.ofFn x) (by simp) (List.range n)
              (fun u hu => List.mem_range.mp hu) k (by simp; omega)
          have hfin : (runW gsFin w3).getD (base3 + 1) false =
              (w1.getD t_ge_k1 false || (w1.getD t_ge_k false && w3.getD outE false)) := by
            simp only [gsFin, runW_cons, runW_nil]
            set w4 := stepW w3 (andG t_ge_k outE)
            have hw4_len : w4.length = base3 + 1 := by simp [w4, stepW, hw3_len]
            rw [← hw4_len, stepW_or_eval]
            have hw4_t1 : w4.getD t_ge_k1 false = w1.getD t_ge_k1 false := by
              rw [stepW_getD_lt _ _ _ (by omega), runW_getD_lt _ _ _ (by omega),
                  runW_getD_lt _ _ _ (by omega)]
            have hw4_b3 : w4.getD base3 false = (w3.getD t_ge_k false && w3.getD outE false) := by
              rw [← hw3_len]; exact stepW_and_eval w3 t_ge_k outE
            have hw3_tk : w3.getD t_ge_k false = w1.getD t_ge_k false := by
              rw [runW_getD_lt _ _ _ (by omega), runW_getD_lt _ _ _ (by omega)]
            rw [hw4_t1, hw4_b3, hw3_tk]
          rw [hfin, htk_val, htk1_val]
          set wt := (Finset.univ.filter fun i : Fin n => x i = true).card
          by_cases hlt : wt < k
          · have h1 : ¬ (k < wt) := by omega
            have h2 : ¬ (k - 1 < wt) := by omega
            simp [h1, h2, hlo x hlt]
          · by_cases hgt : k < wt
            · simp [hgt, hhi x hgt]
            · have heq_wt : wt = k := by omega
              have h1 : ¬ (k < wt) := by omega
              have h2 : k - 1 < wt := by omega
              simp only [h1, h2, decide_false, decide_true, Bool.false_or, Bool.true_and]
              have hw1_in : ∀ i (hi : i < n), w1.getD i false = x ⟨i, hi⟩ := by
                intro i hi
                rw [runW_getD_lt _ _ _ (by simp [hi])]
                simp [List.getD_eq_getElem?_getD, hi]
              have hw2_in : ∀ i (hi : i < n),
                  w2.getD i false = x ⟨i, hi⟩ ∧ w2.getD (negW i) false = !(x ⟨i, hi⟩) := by
                intro i hi
                constructor
                · rw [runW_getD_lt _ _ _ (by omega), hw1_in i hi]
                · have hne_ev := negNets_eval x hk1 hkn base1 w1 hw1_len (by omega) hw1_in n (le_refl n) i hi
                  have hcnt : (((List.range n).erase i).map fun u => (List.ofFn x).getD u false).count true +
                      (x ⟨i, hi⟩).toNat = wt := count_erase_range x i hi
                  change w2.getD (nn.2.getD i 0) false = !(x ⟨i, hi⟩)
                  rw [hne_ev]
                  cases hx : x ⟨i, hi⟩
                  · rw [hx] at hcnt
                    simp only [Bool.toNat_false, Nat.add_zero] at hcnt
                    have hlt_c : k - 1 < (((List.range n).erase i).map fun u => (List.ofFn x).getD u false).count true := by
                      omega
                    rw [decide_eq_true hlt_c]; rfl
                  · rw [hx] at hcnt
                    simp only [Bool.toNat_true] at hcnt
                    have hnot_c : ¬ (k - 1 < (((List.range n).erase i).map fun u => (List.ofFn x).getD u false).count true) := by
                      omega
                    rw [decide_eq_false hnot_c]; rfl
              have hwc_in : ∀ i (hi : i < n), (List.ofFn x).getD i false = x ⟨i, hi⟩ := by
                intro i hi; simp [List.getD_eq_getElem?_getD, hi]
              rw [← heval0 x]
              change w3.getD outE false = (runW C0.gates (List.ofFn x)).getD C0.output false
              dsimp only [outE]
              split_ifs with houtn
              · rw [runW_getD_lt _ _ _ (by omega), (hw2_in C0.output houtn).1,
                    runW_getD_lt _ _ _ (by simp [houtn]), hwc_in C0.output houtn]
              · have hcorr := compileList_correct x base2 negW (by omega)
                  (fun i hi => hnn_lt i hi) C0.gates 0 (List.ofFn x) w2
                  (by simp) (by omega) hw2_in hwc_in (by intro t ht; omega) hfan0
                  (C0.output - n) (by simp [Circuit.size] at hout; omega)
                have hsub : n + (C0.output - n) = C0.output := by omega
                simpa [w3, comp, hsub] using hcorr.1
      · -- C0.output ≥ n + C0.size, so C0.eval = false everywhere, hence f = false on wt ≤ k and true on wt > k!
        refine ⟨⟨snAll.1, t_ge_k1⟩, hsn_mono, ?_, ?_⟩
        · simp only [Circuit.size, snAll, hsn_len, List.length_range]
          have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
          have h2 : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
          have h3 : n ^ 3 = n * n * n := by ring
          omega
        · intro x
          have hC0f : f x = false := by
            rw [← heval0 x]
            change (runW C0.gates (List.ofFn x)).getD C0.output false = false
            have hlen : (runW C0.gates (List.ofFn x)).length = n + C0.size := by
              rw [runW_length]; simp [Circuit.size]
            exact List.getD_eq_default _ _ (by omega)
          change (runW snAll.1 (List.ofFn x)).getD t_ge_k1 false = f x
          rw [sortWires_eval n (List.ofFn x) (by simp) (List.range n)
            (fun u hu => List.mem_range.mp hu) k (by simp; omega), count_range_eq_card x, hC0f]
          by_cases hgt : k < (Finset.univ.filter fun i : Fin n => x i = true).card
          · have hft := hhi x hgt
            rw [hC0f] at hft; cases hft
          · simp [hgt]
    · -- k ≥ n
      by_cases hkeq : k = n
      · subst k
        have hn1 : 1 ≤ n := by omega
        by_cases hf1 : f (fun _ => true) = true
        · let sn := sortWires n (List.range n)
          obtain ⟨hsn_len, hsn_mono, _, _⟩ := sortWires_props n (List.range n) (fun u hu => List.mem_range.mp hu)
          refine ⟨⟨sn.1, sn.2.getD (n - 1) 0⟩, hsn_mono, ?_, ?_⟩
          · simp only [Circuit.size, sn, hsn_len, List.length_range]
            have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
            have h2 : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ hn1
            have h3 : n ^ 3 = n * n * n := by ring
            omega
          · intro x
            change (runW sn.1 (List.ofFn x)).getD (sn.2.getD (n - 1) 0) false = f x
            rw [sortWires_eval n (List.ofFn x) (by simp) (List.range n)
              (fun u hu => List.mem_range.mp hu) (n - 1) (by simp; omega), count_range_eq_card x]
            have hle : (Finset.univ.filter fun i : Fin n => x i = true).card ≤ n := by
              calc (Finset.univ.filter fun i : Fin n => x i = true).card
                  ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
                _ = n := by simp
            by_cases hlt : (Finset.univ.filter fun i : Fin n => x i = true).card < n
            · have hnot : ¬ (n - 1 < (Finset.univ.filter fun i : Fin n => x i = true).card) := by omega
              rw [decide_eq_false hnot, hlo x hlt]
            · have heq : (Finset.univ.filter fun i : Fin n => x i = true).card = n := by omega
              have hall : x = fun _ => true := by
                funext i
                have hmem : i ∈ Finset.univ.filter (fun j : Fin n => x j = true) := by
                  have hsub : Finset.univ.filter (fun j : Fin n => x j = true) = Finset.univ :=
                    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact heq)
                  rw [hsub]; exact Finset.mem_univ i
                exact (Finset.mem_filter.mp hmem).2
              have hgt : n - 1 < (Finset.univ.filter fun i : Fin n => x i = true).card := by omega
              rw [decide_eq_true hgt, hall, hf1]
        · have hf1' : f (fun _ => true) = false := Bool.eq_false_iff.mpr hf1
          refine ⟨⟨[], n⟩, by intro g hg; simp at hg, by simp [Circuit.size], ?_⟩
          intro x
          have hev : (Circuit.wires ⟨[], n⟩ (List.ofFn x)).getD n false = false := by
            apply List.getD_eq_default; simp [Circuit.wires]
          change (Circuit.wires ⟨[], n⟩ (List.ofFn x)).getD n false = f x
          rw [hev]
          have hle : (Finset.univ.filter fun i : Fin n => x i = true).card ≤ n := by
            calc (Finset.univ.filter fun i : Fin n => x i = true).card
                ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
              _ = n := by simp
          by_cases hlt : (Finset.univ.filter fun i : Fin n => x i = true).card < n
          · exact (hlo x hlt).symm
          · have heq : (Finset.univ.filter fun i : Fin n => x i = true).card = n := by omega
            have hall : x = fun _ => true := by
              funext i
              have hsub : Finset.univ.filter (fun j : Fin n => x j = true) = Finset.univ :=
                Finset.eq_univ_of_card _ (by simp [heq])
              have hmem : i ∈ Finset.univ.filter (fun j : Fin n => x j = true) := by
                rw [hsub]; exact Finset.mem_univ i
              exact (Finset.mem_filter.mp hmem).2
            rw [hall, hf1']
      · -- k > n: f is identically false
        refine ⟨⟨[], n⟩, by intro g hg; simp at hg, by simp [Circuit.size], ?_⟩
        intro x
        have hev : (Circuit.wires ⟨[], n⟩ (List.ofFn x)).getD n false = false := by
          apply List.getD_eq_default; simp [Circuit.wires]
        change (Circuit.wires ⟨[], n⟩ (List.ofFn x)).getD n false = f x
        rw [hev]
        have hle : (Finset.univ.filter fun i : Fin n => x i = true).card ≤ n := by
          calc (Finset.univ.filter fun i : Fin n => x i = true).card
              ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
            _ = n := by simp
        exact (hlo x (by omega)).symm

end PEqualNP.Outside.L_lib_25488_aux

theorem PEqualNP.Outside.L_lib_25488 : ∀ (n k : ℕ) (f : (Fin n → Bool) → Bool),
  (∀ x : Fin n → Bool, (Finset.univ.filter (fun i => x i = true)).card < k → f x = false) →
  (∀ x : Fin n → Bool, k < (Finset.univ.filter (fun i => x i = true)).card → f x = true) →
  ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize n f s →
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
      C.size ≤ 2 * s + 2 * n ^ 3 + 2 ∧ ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x :=
  PEqualNP.Outside.L_lib_25488_aux.solve
