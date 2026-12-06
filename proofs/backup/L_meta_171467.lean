import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_171467

-- ============================================================================
-- Part 1: Wire evaluation helpers and monotonicity
-- ============================================================================

private def stepWire (ws : List Bool) (g : Gate) : List Bool :=
  ws ++ [g.op.eval (g.inputs.map fun idx => ws.getD idx false)]

private lemma wires_eq_foldl (C : Circuit) (xs : List Bool) :
    C.wires xs = C.gates.foldl stepWire xs := rfl

private lemma foldl_stepWire_len (gs : List Gate) (xs : List Bool) :
    (gs.foldl stepWire xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, List.length_cons, ih, stepWire, List.length_append, List.length_nil]
      omega

private lemma foldl_stepWire_getD_lt (gs : List Gate) (xs : List Bool) (k : ℕ) (hk : k < xs.length) :
    (gs.foldl stepWire xs).getD k false = xs.getD k false := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
      rw [List.foldl_cons, ih _ (by simp [stepWire]; omega)]
      simp only [stepWire]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hk,
          ← List.getD_eq_getElem _ _ hk]

private lemma foldl_stepWire_take (gs : List Gate) (xs : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stepWire xs).getD (xs.length + j) false =
      (gs[j].op).eval (gs[j].inputs.map fun r => ((gs.take j).foldl stepWire xs).getD r false) := by
  induction gs generalizing xs j with
  | nil => cases hj
  | cons g gs ih =>
      cases j with
      | zero =>
          simp only [List.foldl_cons, Nat.add_zero, List.getElem_cons_zero, List.take_zero, List.foldl_nil]
          rw [foldl_stepWire_getD_lt gs _ xs.length (by simp [stepWire])]
          simp only [stepWire]
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
          simp
      | succ j =>
          simp only [List.foldl_cons, List.getElem_cons_succ, List.take_succ_cons]
          have hlen : (stepWire xs g).length = xs.length + 1 := by simp [stepWire]
          have h := ih (stepWire xs g) j (by simp at hj; omega)
          rw [hlen, Nat.add_assoc, Nat.add_comm 1 j] at h
          exact h

private lemma wires_gate_val_raw (C : Circuit) (xs : List Bool) (i : ℕ) (hi : i < C.gates.length) :
    (C.wires xs).getD (xs.length + i) false =
      C.gates[i].op.eval (C.gates[i].inputs.map fun r =>
        if r < xs.length + i then (C.wires xs).getD r false else false) := by
  rw [wires_eq_foldl, foldl_stepWire_take C.gates xs i hi]
  congr 1
  apply List.map_congr_left
  intro r _
  have hlen_take : ((C.gates.take i).foldl stepWire xs).length = xs.length + i := by
    rw [foldl_stepWire_len, List.length_take, Nat.min_eq_left (le_of_lt hi)]
  by_cases hlt : r < xs.length + i
  · rw [if_pos hlt]
    have hsplit : C.gates = C.gates.take i ++ C.gates.drop i := (List.take_append_drop i C.gates).symm
    conv_rhs => rw [hsplit, List.foldl_append]
    exact (foldl_stepWire_getD_lt (C.gates.drop i) ((C.gates.take i).foldl stepWire xs) r (by omega)).symm
  · rw [if_neg hlt]
    rw [List.getD_eq_default _ _ (by omega)]

private lemma wires_gate_val (C : Circuit) (xs : List Bool) (i : ℕ) (hi : i < C.gates.length)
    (hback : ∀ r ∈ C.gates[i].inputs, r < xs.length + i) :
    (C.wires xs).getD (xs.length + i) false =
      C.gates[i].op.eval (C.gates[i].inputs.map fun r => (C.wires xs).getD r false) := by
  rw [wires_gate_val_raw C xs i hi]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [if_pos (hback r hr)]

private lemma oneEach_len {n m : ℕ} (u : Fin n) (v : Fin m) :
    (oneEach u v).length = n + m := by
  simp [oneEach]

private lemma oneEach_getD_left {n m : ℕ} (u a : Fin n) (v : Fin m) :
    (oneEach u v).getD a.val false = decide (a = u) := by
  unfold oneEach
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simp), List.getElem_ofFn]

private lemma oneEach_getD_right {n m : ℕ} (u : Fin n) (v b : Fin m) :
    (oneEach u v).getD (n + b.val) false = decide (b = v) := by
  unfold oneEach
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (by simp)]
  simp only [List.length_ofFn, Nat.add_sub_cancel_left, List.getElem_ofFn]

private lemma eval_mono_aux (gs : List Gate)
    (hM : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (xs ys : List Bool) (hlen : xs.length = ys.length)
    (hle : ∀ k, xs.getD k false = true → ys.getD k false = true) :
    ∀ k, (gs.foldl stepWire xs).getD k false = true → (gs.foldl stepWire ys).getD k false = true := by
  induction gs generalizing xs ys with
  | nil => exact hle
  | cons g gs ih =>
      have hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := hM g (List.mem_cons_self ..)
      have hgs : ∀ g' ∈ gs, g'.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
        fun g' hg' => hM g' (List.mem_cons_of_mem _ hg')
      apply ih hgs (stepWire xs g) (stepWire ys g) (by simp [stepWire, hlen])
      intro k hk
      by_cases hlt : k < xs.length
      · have hk1 : xs.getD k false = true := by
          simp only [stepWire] at hk
          rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt,
              ← List.getD_eq_getElem _ _ hlt] at hk
          exact hk
        simp only [stepWire]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by omega),
            ← List.getD_eq_getElem _ _ (by omega)]
        exact hle k hk1
      · by_cases heq : k = xs.length
        · subst heq
          simp only [stepWire] at hk ⊢
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl] at hk
          rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_append_right (by omega)]
          simp only [Nat.sub_self, hlen, List.getElem_cons_zero] at hk ⊢
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
          rcases hg with hop | hop
          · rw [hop] at hk ⊢
            simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at hk ⊢
            rintro _ ⟨r, hr, rfl⟩
            exact hle r (hk _ ⟨r, hr, rfl⟩)
          · rw [hop] at hk ⊢
            simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at hk ⊢
            rcases hk with ⟨_, ⟨r, hr, rfl⟩, htr⟩
            exact ⟨_, ⟨r, hr, rfl⟩, hle r htr⟩
        · simp only [stepWire] at hk
          rw [List.getD_eq_default _ _ (by simp; omega)] at hk
          cases hk

private lemma eval_mono (C : Circuit) (hM : Monotone2 C) (xs ys : List Bool) (hlen : xs.length = ys.length)
    (hle : ∀ k < xs.length, xs.getD k false = true → ys.getD k false = true) :
    ∀ k, (C.wires xs).getD k false = true → (C.wires ys).getD k false = true := by
  apply eval_mono_aux C.gates (fun g hg => (hM g hg).1) xs ys hlen
  intro k hk
  by_cases hlt : k < xs.length
  · exact hle k hlt hk
  · rw [List.getD_eq_default _ _ (by omega)] at hk; cases hk

-- ============================================================================
-- Part 2: Circuit reduction primitives (redirect & removeConstTrue)
-- ============================================================================

private def remapWire (cut dead : ℕ) (repl : Option ℕ) (w : ℕ) : ℕ :=
  if w < cut then w
  else if w = cut then
    match repl with
    | none => dead
    | some r => r
  else w - 1

private def redirectGates (cut dead : ℕ) (repl : Option ℕ) (gs : List Gate) (delIdx : ℕ) : List Gate :=
  (gs.take delIdx) ++ ((gs.drop (delIdx + 1)).map fun g =>
    { op := g.op, inputs := g.inputs.map (remapWire cut dead repl) })

private def redirectCircuit (K : ℕ) (C : Circuit) (delIdx : ℕ) (repl : Option ℕ) : Circuit :=
  let cut := K + delIdx
  let dead := K + C.gates.length
  { gates := redirectGates cut dead repl C.gates delIdx
    output := remapWire cut dead repl C.output }

private lemma redirectCircuit_mono (K : ℕ) (C : Circuit) (hM : Monotone2 C) (delIdx : ℕ) (repl : Option ℕ) :
    Monotone2 (redirectCircuit K C delIdx repl) := by
  intro g hg
  simp only [redirectCircuit, redirectGates, List.mem_append, List.mem_map] at hg
  rcases hg with h1 | ⟨g0, h2, rfl⟩
  · exact hM g (List.mem_of_mem_take h1)
  · have h := hM g0 (List.mem_of_mem_drop h2)
    exact ⟨h.1, by simp [h.2]⟩

private lemma redirectCircuit_size (K : ℕ) (C : Circuit) (delIdx : ℕ) (hdel : delIdx < C.gates.length)
    (repl : Option ℕ) :
    (redirectCircuit K C delIdx repl).size = C.size - 1 := by
  simp only [redirectCircuit, redirectGates, Circuit.size, List.length_append, List.length_take,
    List.length_map, List.length_drop]
  omega

private lemma getD_append_left (l : List Bool) (x : Bool) (k : ℕ) (hk : k < l.length) :
    (l ++ [x]).getD k false = l.getD k false := by
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
      List.getElem_append_left hk, ← List.getD_eq_getElem _ _ hk]

private lemma redirect_suf_sim (cut dead : ℕ) (repl : Option ℕ) (hrepl_lt : ∀ r, repl = some r → r < cut) :
    ∀ (suf : List Gate) (st1 st2 : List Bool),
      cut ≤ st2.length → st1.length = st2.length + 1 → st2.length + suf.length ≤ dead →
      (∀ k < st2.length, st2.getD k false = st1.getD (if k < cut then k else k + 1) false) →
      ((∀ g ∈ suf, cut ∉ g.inputs) ∨
       st1.getD cut false = repl.elim false (fun r => st2.getD r false)) →
      let st1' := suf.foldl stepWire st1
      let st2' := (suf.map fun g => { op := g.op, inputs := g.inputs.map (remapWire cut dead repl) }).foldl stepWire st2
      st1'.length = st2'.length + 1 ∧
      (∀ k < st2'.length, st2'.getD k false = st1'.getD (if k < cut then k else k + 1) false) ∧
      (st1'.getD cut false = st1.getD cut false) ∧
      (∀ r < cut, st2'.getD r false = st2.getD r false) := by
  have hget_app_l := getD_append_left
  intro suf
  induction suf with
  | nil =>
      intro st1 st2 hcut hlen _ hag _
      exact ⟨hlen, hag, rfl, fun _ _ => rfl⟩
  | cons g gs ih =>
      intro st1 st2 hcut hlen hdead hag hcut_ok
      simp only [List.map_cons, List.foldl_cons]
      let g' : Gate := { op := g.op, inputs := g.inputs.map (remapWire cut dead repl) }
      have hbit : g'.op.eval (g'.inputs.map fun idx => st2.getD idx false) =
          g.op.eval (g.inputs.map fun idx => st1.getD idx false) := by
        dsimp only [g']
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro w hw
        dsimp only [Function.comp_apply, remapWire]
        by_cases h1 : w < cut
        · rw [if_pos h1, hag w (by omega), if_pos h1]
        · by_cases h2 : w = cut
          · subst h2
            rw [if_neg h1, if_pos rfl]
            rcases hcut_ok with hnot | heq
            · exact absurd hw (hnot g (List.mem_cons_self ..))
            · cases repl with
              | none =>
                  dsimp only [Option.elim] at heq ⊢
                  rw [heq, List.getD_eq_default _ _ (by simp at hdead; omega)]
              | some r =>
                  dsimp only [Option.elim] at heq ⊢
                  exact heq.symm
          · rw [if_neg h1, if_neg h2]
            by_cases hlt : w < st1.length
            · have hlt2 : w - 1 < st2.length := by omega
              rw [hag (w - 1) hlt2, if_neg (by omega)]
              congr 1; omega
            · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      have hlen1 : (stepWire st1 g).length = st1.length + 1 := by simp [stepWire]
      have hlen2 : (stepWire st2 g').length = st2.length + 1 := by simp [stepWire]
      have hag' : ∀ k < (stepWire st2 g').length,
          (stepWire st2 g').getD k false = (stepWire st1 g).getD (if k < cut then k else k + 1) false := by
        intro k hk
        by_cases hlt : k < st2.length
        · have hlt1 : (if k < cut then k else k + 1) < st1.length := by split_ifs <;> omega
          simp only [stepWire]
          rw [hget_app_l _ _ _ hlt, hget_app_l _ _ _ hlt1]
          exact hag k hlt
        · have hkeq : k = st2.length := by omega
          subst hkeq
          rw [if_neg (by omega)]
          simp only [stepWire]
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
          rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_append_right (by omega)]
          simp only [Nat.sub_self, hlen, List.getElem_cons_zero]
          exact hbit
      have hst1_cut : (stepWire st1 g).getD cut false = st1.getD cut false :=
        hget_app_l st1 _ cut (by omega)
      have hst2_lt : ∀ r < cut, (stepWire st2 g').getD r false = st2.getD r false := fun r hr =>
        hget_app_l st2 _ r (by omega)
      have hcut_ok' : (∀ g0 ∈ gs, cut ∉ g0.inputs) ∨
          (stepWire st1 g).getD cut false =
            repl.elim false (fun r => (stepWire st2 g').getD r false) := by
        rcases hcut_ok with hnot | heq
        · left; exact fun g0 hg0 => hnot g0 (List.mem_cons_of_mem _ hg0)
        · right
          rw [hst1_cut]
          cases repl with
          | none => exact heq
          | some r => dsimp only [Option.elim] at heq ⊢; rw [heq, hst2_lt r (hrepl_lt r rfl)]
      rcases ih (stepWire st1 g) (stepWire st2 g') (by omega) (by omega)
          (by simp only [List.length_cons] at hdead; omega) hag' hcut_ok' with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3.trans hst1_cut, fun r hr => (h4 r hr).trans (hst2_lt r hr)⟩

private lemma redirectCircuit_eval (K : ℕ) (C : Circuit) (delIdx : ℕ) (hdel : delIdx < C.gates.length)
    (repl : Option ℕ) (hrepl_lt : ∀ r, repl = some r → r < K + delIdx)
    (xs : List Bool) (hxs : xs.length = K)
    (hcond : (C.output ≠ K + delIdx ∧ ∀ g ∈ C.gates.drop (delIdx + 1), K + delIdx ∉ g.inputs) ∨
      (C.wires xs).getD (K + delIdx) false =
        repl.elim false (fun r => (C.wires xs).getD r false)) :
    (redirectCircuit K C delIdx repl).eval xs = C.eval xs := by
  let cut := K + delIdx
  let dead := K + C.gates.length
  let pre := (C.gates.take delIdx).foldl stepWire xs
  have hpre_len : pre.length = cut := by
    rw [foldl_stepWire_len, hxs, List.length_take, Nat.min_eq_left (le_of_lt hdel)]
  have hsplit : C.gates = C.gates.take delIdx ++ C.gates[delIdx] :: C.gates.drop (delIdx + 1) := by
    conv_lhs => rw [← List.take_append_drop delIdx C.gates]
    congr 1
    exact List.drop_eq_getElem_cons hdel
  let st1 := stepWire pre C.gates[delIdx]
  have hst1_len : st1.length = cut + 1 := by simp [st1, stepWire, hpre_len]
  have hws_eq : C.wires xs = (C.gates.drop (delIdx + 1)).foldl stepWire st1 := by
    rw [wires_eq_foldl]; conv_lhs => rw [hsplit, List.foldl_append, List.foldl_cons]
  have hws'_eq : (redirectCircuit K C delIdx repl).wires xs =
      ((C.gates.drop (delIdx + 1)).map fun g =>
        { op := g.op, inputs := g.inputs.map (remapWire cut dead repl) }).foldl stepWire pre := by
    rw [wires_eq_foldl]; dsimp only [redirectCircuit, redirectGates]; rw [List.foldl_append]
  have hag0 : ∀ k < pre.length, pre.getD k false = st1.getD (if k < cut then k else k + 1) false := by
    intro k hk
    rw [if_pos (by omega)]
    exact (getD_append_left pre _ k hk).symm
  have hws_cut : (C.wires xs).getD cut false = st1.getD cut false := by
    rw [hws_eq]; exact foldl_stepWire_getD_lt _ _ cut (by omega)
  have hws_lt : ∀ r < cut, (C.wires xs).getD r false = pre.getD r false := fun r hr => by
    rw [hws_eq, foldl_stepWire_getD_lt _ _ r (by omega)]
    have := hag0 r (by omega); rw [if_pos hr] at this; exact this.symm
  have hcut_ok : (∀ g ∈ C.gates.drop (delIdx + 1), cut ∉ g.inputs) ∨
      st1.getD cut false = repl.elim false (fun r => pre.getD r false) := by
    rcases hcond with ⟨_, hnot⟩ | heq
    · exact Or.inl hnot
    · right
      rw [← hws_cut]
      cases repl with
      | none => exact heq
      | some r => dsimp only [Option.elim] at heq ⊢; rw [heq, hws_lt r (hrepl_lt r rfl)]
  have hdead_le : pre.length + (C.gates.drop (delIdx + 1)).length ≤ dead := by
    rw [hpre_len, List.length_drop]; omega
  rcases redirect_suf_sim cut dead repl hrepl_lt (C.gates.drop (delIdx + 1)) st1 pre
      (by omega) (by omega) hdead_le hag0 hcut_ok with ⟨hlen_eq, hag_end, hcut_end, hlt_end⟩
  simp only [Circuit.eval, redirectCircuit]
  change ((redirectCircuit K C delIdx repl).wires xs).getD (remapWire cut dead repl C.output) false =
    (C.wires xs).getD C.output false
  rw [hws'_eq, hws_eq]
  let st2_end := ((C.gates.drop (delIdx + 1)).map fun g =>
      { op := g.op, inputs := g.inputs.map (remapWire cut dead repl) }).foldl stepWire pre
  have hlen_end : st2_end.length = K + C.gates.length - 1 := by
    dsimp only [st2_end]; rw [foldl_stepWire_len, hpre_len, List.length_map, List.length_drop]; omega
  have hlen_end1 : ((C.gates.drop (delIdx + 1)).foldl stepWire st1).length = K + C.gates.length := by
    rw [foldl_stepWire_len, hst1_len, List.length_drop]; omega
  dsimp only [remapWire]
  by_cases h1 : C.output < cut
  · rw [if_pos h1, hag_end C.output (by change C.output < st2_end.length; omega), if_pos h1]
  · by_cases h2 : C.output = cut
    · rw [if_neg h1, if_pos h2]
      rcases hcond with ⟨hne, _⟩ | heq
      · exact absurd h2 hne
      · rw [← hws_eq, h2, heq]
        cases repl with
        | none => exact List.getD_eq_default _ _ (by change st2_end.length ≤ dead; omega)
        | some r => dsimp only [Option.elim]; rw [hlt_end r (hrepl_lt r rfl), ← hws_lt r (hrepl_lt r rfl)]
    · rw [if_neg h1, if_neg h2]
      by_cases hlt : C.output < K + C.gates.length
      · have hlt2 : C.output - 1 < st2_end.length := by omega
        rw [hag_end (C.output - 1) hlt2, if_neg (by omega)]
        congr 1; omega
      · rw [List.getD_eq_default _ _ (by change st2_end.length ≤ C.output - 1; omega),
            List.getD_eq_default _ _ (by omega)]

-- Remove a gate whose table is constant true (when C.output != K + delIdx)
private def shiftDown (cut w : ℕ) : ℕ := if w < cut then w else w - 1

private def editGateTrue (cut : ℕ) (g : Gate) : Gate :=
  match g.op with
  | GateOp.and =>
      { op := GateOp.and, inputs := (g.inputs.filter (· ≠ cut)).map (shiftDown cut) }
  | _ =>
      if cut ∈ g.inputs then
        { op := GateOp.and, inputs := [] }
      else
        { op := g.op, inputs := g.inputs.map (shiftDown cut) }

private def removeConstTrue (K : ℕ) (C : Circuit) (delIdx : ℕ) : Circuit :=
  let cut := K + delIdx
  { gates := C.gates.take delIdx ++ (C.gates.drop (delIdx + 1)).map (editGateTrue cut)
    output := shiftDown cut C.output }

private lemma removeConstTrue_mono (K : ℕ) (C : Circuit) (hM : Monotone2 C) (delIdx : ℕ) :
    Monotone2 (removeConstTrue K C delIdx) := by
  intro g hg
  simp only [removeConstTrue, List.mem_append, List.mem_map] at hg
  rcases hg with h1 | ⟨g0, h2, rfl⟩
  · exact hM g (List.mem_of_mem_take h1)
  · have h := hM g0 (List.mem_of_mem_drop h2)
    dsimp only [editGateTrue]
    cases hop : g0.op with
    | and =>
        refine ⟨by simp, ?_⟩
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans h.2
    | _ =>
        split_ifs
        · exact ⟨by simp, by simp⟩
        · exact ⟨by have h1 := h.1; rw [hop] at h1; exact h1, by simp [h.2]⟩

private lemma removeConstTrue_size (K : ℕ) (C : Circuit) (delIdx : ℕ) (hdel : delIdx < C.gates.length) :
    (removeConstTrue K C delIdx).size = C.size - 1 := by
  simp only [removeConstTrue, Circuit.size, List.length_append, List.length_take,
    List.length_map, List.length_drop]
  omega

private lemma removeConstTrue_suf_sim (cut : ℕ) :
    ∀ (suf : List Gate) (hM : ∀ g ∈ suf, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
      (st1 st2 : List Bool),
      cut ≤ st2.length → st1.length = st2.length + 1 →
      (∀ k < st2.length, st2.getD k false = st1.getD (if k < cut then k else k + 1) false) →
      st1.getD cut false = true →
      let st1' := suf.foldl stepWire st1
      let st2' := (suf.map (editGateTrue cut)).foldl stepWire st2
      st1'.length = st2'.length + 1 ∧
      (∀ k < st2'.length, st2'.getD k false = st1'.getD (if k < cut then k else k + 1) false) := by
  intro suf
  induction suf with
  | nil =>
      intro _ st1 st2 _ hlen hag _
      exact ⟨hlen, hag⟩
  | cons g gs ih =>
      intro hM st1 st2 hcut hlen hag htrue
      simp only [List.map_cons, List.foldl_cons]
      have hg_op := hM g (List.mem_cons_self ..)
      have hshift_eq : ∀ w, w ≠ cut → st2.getD (shiftDown cut w) false = st1.getD w false := by
        intro w hne
        dsimp only [shiftDown]
        by_cases h1 : w < cut
        · rw [if_pos h1, hag w (by omega), if_pos h1]
        · rw [if_neg h1]
          by_cases hlt : w < st1.length
          · rw [hag (w - 1) (by omega), if_neg (by omega)]; congr 1; omega
          · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      let g' := editGateTrue cut g
      have hbit : g'.op.eval (g'.inputs.map fun idx => st2.getD idx false) =
          g.op.eval (g.inputs.map fun idx => st1.getD idx false) := by
        dsimp only [g', editGateTrue]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg_op
        rcases hg_op with hand | hor
        · rw [hand]
          rw [Bool.eq_iff_iff]
          simp only [GateOp.eval, List.all_eq_true, List.mem_map, List.mem_filter,
            decide_eq_true_eq, ne_eq, id_eq]
          constructor
          · rintro h _ ⟨r, hr, rfl⟩
            by_cases hrc : r = cut
            · rw [hrc, htrue]
            · rw [← hshift_eq r hrc]
              exact h _ ⟨shiftDown cut r, ⟨r, ⟨hr, hrc⟩, rfl⟩, rfl⟩
          · rintro h _ ⟨_, ⟨r, ⟨hr, hrc⟩, rfl⟩, rfl⟩
            rw [hshift_eq r hrc]
            exact h _ ⟨r, hr, rfl⟩
        · rw [hor]
          by_cases hmem : cut ∈ g.inputs
          · rw [if_pos hmem]
            have hrhs : GateOp.or.eval (g.inputs.map fun idx => st1.getD idx false) = true := by
              simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
              exact ⟨true, ⟨cut, hmem, htrue⟩, rfl⟩
            rw [hrhs]; rfl
          · rw [if_neg hmem]
            rw [List.map_map]
            congr 1
            apply List.map_congr_left
            intro r hr
            exact hshift_eq r (fun h => hmem (h ▸ hr))
      have hget_app_l : ∀ (l : List Bool) (x : Bool) (k : ℕ), k < l.length →
          (l ++ [x]).getD k false = l.getD k false := fun l x k hk => by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hk,
            ← List.getD_eq_getElem _ _ hk]
      have hlen1 : (stepWire st1 g).length = st1.length + 1 := by simp [stepWire]
      have hlen2 : (stepWire st2 g').length = st2.length + 1 := by simp [stepWire]
      have hag' : ∀ k < (stepWire st2 g').length,
          (stepWire st2 g').getD k false = (stepWire st1 g).getD (if k < cut then k else k + 1) false := by
        intro k hk
        by_cases hlt : k < st2.length
        · have hlt1 : (if k < cut then k else k + 1) < st1.length := by split_ifs <;> omega
          simp only [stepWire]
          rw [hget_app_l _ _ _ hlt, hget_app_l _ _ _ hlt1]
          exact hag k hlt
        · have hkeq : k = st2.length := by omega
          subst hkeq
          rw [if_neg (by omega)]
          simp only [stepWire]
          rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
          rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_append_right (by omega)]
          simp only [Nat.sub_self, hlen, List.getElem_cons_zero]
          exact hbit
      have htrue' : (stepWire st1 g).getD cut false = true :=
        (hget_app_l st1 _ cut (by omega)).trans htrue
      exact ih (fun g0 hg0 => hM g0 (List.mem_cons_of_mem _ hg0))
        (stepWire st1 g) (stepWire st2 g') (by omega) (by omega) hag' htrue'

private lemma removeConstTrue_eval (K : ℕ) (C : Circuit) (hM : Monotone2 C) (delIdx : ℕ)
    (hdel : delIdx < C.gates.length) (hne_out : C.output ≠ K + delIdx)
    (xs : List Bool) (hxs : xs.length = K) (htrue : (C.wires xs).getD (K + delIdx) false = true) :
    (removeConstTrue K C delIdx).eval xs = C.eval xs := by
  let cut := K + delIdx
  let pre := (C.gates.take delIdx).foldl stepWire xs
  have hpre_len : pre.length = cut := by
    rw [foldl_stepWire_len, hxs, List.length_take, Nat.min_eq_left (le_of_lt hdel)]
  have hsplit : C.gates = C.gates.take delIdx ++ C.gates[delIdx] :: C.gates.drop (delIdx + 1) := by
    conv_lhs => rw [← List.take_append_drop delIdx C.gates]
    congr 1; exact List.drop_eq_getElem_cons hdel
  let st1 := stepWire pre C.gates[delIdx]
  have hst1_len : st1.length = cut + 1 := by simp [st1, stepWire, hpre_len]
  have hws_eq : C.wires xs = (C.gates.drop (delIdx + 1)).foldl stepWire st1 := by
    rw [wires_eq_foldl]; conv_lhs => rw [hsplit, List.foldl_append, List.foldl_cons]
  have hws'_eq : (removeConstTrue K C delIdx).wires xs =
      ((C.gates.drop (delIdx + 1)).map (editGateTrue cut)).foldl stepWire pre := by
    rw [wires_eq_foldl]; dsimp only [removeConstTrue]; rw [List.foldl_append]
  have hag0 : ∀ k < pre.length, pre.getD k false = st1.getD (if k < cut then k else k + 1) false := by
    intro k hk
    rw [if_pos (by omega)]
    exact (getD_append_left pre _ k hk).symm
  have hst1_true : st1.getD cut false = true := by
    rw [← htrue, hws_eq]; exact (foldl_stepWire_getD_lt _ _ cut (by omega)).symm
  have hM_drop : ∀ g ∈ C.gates.drop (delIdx + 1), g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
    fun g hg => (hM g (List.mem_of_mem_drop hg)).1
  rcases removeConstTrue_suf_sim cut (C.gates.drop (delIdx + 1)) hM_drop st1 pre
      (by omega) (by omega) hag0 hst1_true with ⟨hlen_eq, hag_end⟩
  simp only [Circuit.eval, removeConstTrue]
  change ((removeConstTrue K C delIdx).wires xs).getD (shiftDown cut C.output) false =
    (C.wires xs).getD C.output false
  rw [hws'_eq, hws_eq]
  let st2_end := ((C.gates.drop (delIdx + 1)).map (editGateTrue cut)).foldl stepWire pre
  dsimp only [shiftDown]
  by_cases h1 : C.output < cut
  · rw [if_pos h1, hag_end C.output (by
      rw [foldl_stepWire_len, hpre_len]; omega), if_pos h1]
  · rw [if_neg h1]
    by_cases hlt : C.output - 1 < st2_end.length
    · rw [hag_end (C.output - 1) hlt, if_neg (by omega)]; congr 1; omega
    · rw [List.getD_eq_default _ _ (by change st2_end.length ≤ C.output - 1; omega),
          List.getD_eq_default _ _ (by dsimp only [st2_end] at hlt; omega)]

-- ============================================================================
-- Part 3: Zeroing input wires and counting eliminated gates
-- ============================================================================

private def zeroList (Z : Finset ℕ) (xs : List Bool) : List Bool :=
  List.ofFn fun i : Fin xs.length => if i.val ∈ Z then false else xs[i]

private lemma zeroList_len (Z : Finset ℕ) (xs : List Bool) : (zeroList Z xs).length = xs.length := by
  simp [zeroList]

private lemma zeroList_getD (Z : Finset ℕ) (xs : List Bool) (k : ℕ) (hk : k < xs.length) :
    (zeroList Z xs).getD k false = if k ∈ Z then false else xs.getD k false := by
  unfold zeroList
  rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_ofFn,
      List.getD_eq_getElem _ _ hk]
  rfl

private structure ElimState where
  newGates : List Gate
  wmap : ℕ → Option ℕ
  elim : Finset ℕ

private def elimStep (K : ℕ) (st : ElimState) (i : ℕ) (g : Gate) : ElimState :=
  match g.inputs with
  | [r1, r2] =>
      let m1 := st.wmap r1
      let m2 := st.wmap r2
      match g.op with
      | GateOp.and =>
          match m1, m2 with
          | some w1, some w2 =>
              if w1 = w2 then
                { newGates := st.newGates
                  wmap := Function.update st.wmap (K + i) (some w1)
                  elim := insert i st.elim }
              else
                { newGates := st.newGates ++ [{ op := GateOp.and, inputs := [w1, w2] }]
                  wmap := Function.update st.wmap (K + i) (some (K + st.newGates.length))
                  elim := st.elim }
          | _, _ =>
              { newGates := st.newGates
                wmap := Function.update st.wmap (K + i) none
                elim := insert i st.elim }
      | _ =>
          match m1, m2 with
          | none, none =>
              { newGates := st.newGates
                wmap := Function.update st.wmap (K + i) none
                elim := insert i st.elim }
          | none, some w2 =>
              { newGates := st.newGates
                wmap := Function.update st.wmap (K + i) (some w2)
                elim := insert i st.elim }
          | some w1, none =>
              { newGates := st.newGates
                wmap := Function.update st.wmap (K + i) (some w1)
                elim := insert i st.elim }
          | some w1, some w2 =>
              if w1 = w2 then
                { newGates := st.newGates
                  wmap := Function.update st.wmap (K + i) (some w1)
                  elim := insert i st.elim }
              else
                { newGates := st.newGates ++ [{ op := GateOp.or, inputs := [w1, w2] }]
                  wmap := Function.update st.wmap (K + i) (some (K + st.newGates.length))
                  elim := st.elim }
  | _ => st

private def runElim (K : ℕ) (Z : Finset ℕ) (gs : List Gate) : ℕ → ElimState
  | 0 => { newGates := [], wmap := fun w => if w < K ∧ w ∉ Z then some w else none, elim := ∅ }
  | i + 1 =>
      let st := runElim K Z gs i
      match gs[i]? with
      | some g => elimStep K st i g
      | none => st

private lemma runElim_wmap_stable (K : ℕ) (Z : Finset ℕ) (gs : List Gate) :
    ∀ (i j : ℕ), i ≤ j → ∀ w < K + i, (runElim K Z gs j).wmap w = (runElim K Z gs i).wmap w := by
  intro i j hij
  induction j with
  | zero =>
      have : i = 0 := by omega
      subst this; intro _ _; rfl
  | succ j ih =>
      intro w hw
      by_cases hle : i ≤ j
      · rw [← ih hle w hw]
        dsimp only [runElim]
        cases gs[j]? with
        | none => rfl
        | some g =>
            dsimp only [elimStep]
            have hne : w ≠ K + j := by omega
            cases g.inputs with
            | nil => rfl
            | cons r1 t1 =>
                cases t1 with
                | nil => rfl
                | cons r2 t2 =>
                    cases t2 with
                    | cons _ _ => rfl
                    | nil =>
                        dsimp only
                        cases g.op <;> cases (runElim K Z gs j).wmap r1 <;>
                          cases (runElim K Z gs j).wmap r2 <;>
                          simp [Function.update, hne] <;> split_ifs <;> simp [Function.update, hne]
      · have : i = j + 1 := by omega
        subst this; rfl

private lemma runElim_elim_mono (K : ℕ) (Z : Finset ℕ) (gs : List Gate) :
    ∀ (i j : ℕ), i ≤ j → (runElim K Z gs i).elim ⊆ (runElim K Z gs j).elim := by
  intro i j hij
  induction j with
  | zero =>
      have : i = 0 := by omega
      subst this; exact Finset.Subset.rfl
  | succ j ih =>
      by_cases hle : i ≤ j
      · refine (ih hle).trans ?_
        dsimp only [runElim]
        cases gs[j]? with
        | none => exact Finset.Subset.rfl
        | some g =>
            dsimp only [elimStep]
            cases g.inputs with
            | nil => exact Finset.Subset.rfl
            | cons r1 t1 =>
                cases t1 with
                | nil => exact Finset.Subset.rfl
                | cons r2 t2 =>
                    cases t2 with
                    | cons _ _ => exact Finset.Subset.rfl
                    | nil =>
                        cases g.op <;> dsimp only <;>
                          cases (runElim K Z gs j).wmap r1 <;>
                          cases (runElim K Z gs j).wmap r2 <;>
                          dsimp only <;>
                          (try split_ifs) <;>
                          first | exact Finset.Subset.rfl | exact Finset.subset_insert _ _
      · have : i = j + 1 := by omega
        subst this; exact Finset.Subset.rfl

private lemma runElim_inv (K : ℕ) (Z : Finset ℕ) (gs : List Gate)
    (hNF : ∀ i (hi : i < gs.length), gs[i].op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
      ∃ r1 r2, gs[i].inputs = [r1, r2] ∧ r1 < K + i ∧ r2 < K + i) :
    ∀ (i : ℕ), i ≤ gs.length →
      (∀ g ∈ (runElim K Z gs i).newGates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
      (runElim K Z gs i).newGates.length + (runElim K Z gs i).elim.card = i ∧
      (runElim K Z gs i).elim ⊆ Finset.range i ∧
      (∀ (xs : List Bool), xs.length = K →
        ∀ w < K + i, match (runElim K Z gs i).wmap w with
          | none => ((gs.take i).foldl stepWire (zeroList Z xs)).getD w false = false
          | some w' => w' < ((runElim K Z gs i).newGates.foldl stepWire xs).length ∧
              ((runElim K Z gs i).newGates.foldl stepWire xs).getD w' false =
                ((gs.take i).foldl stepWire (zeroList Z xs)).getD w false) := by
  intro i
  induction i with
  | zero =>
      intro _
      refine ⟨fun _ h => by simp [runElim] at h, by simp [runElim], by simp [runElim], ?_⟩
      intro xs hxs w hw
      simp only [runElim, List.take_zero, List.foldl_nil]
      rw [zeroList_getD Z xs w (by omega)]
      have hw' : w < K := by omega
      by_cases hz : w ∈ Z
      · simp [hz]
      · simp [hw', hz, hxs]
  | succ i ih =>
      intro hi1
      rcases ih (by omega) with ⟨hM_i, hlen_i, hsub_i, hev_i⟩
      have hi : i < gs.length := by omega
      have hget : gs[i]? = some gs[i] := List.getElem?_eq_getElem hi
      rcases hNF i hi with ⟨hop, r1, r2, hinp, hr1, hr2⟩
      have hnotmem : i ∉ (runElim K Z gs i).elim := fun h => by
        have := Finset.mem_range.mp (hsub_i h); omega
      let st := runElim K Z gs i
      have hst_eq : runElim K Z gs (i + 1) = elimStep K st i gs[i] := by
        simp only [runElim, hget]; rfl
      have hstep_ws1 : ∀ (xs : List Bool) (hxs : xs.length = K),
          ((gs.take (i + 1)).foldl stepWire (zeroList Z xs)) =
          stepWire ((gs.take i).foldl stepWire (zeroList Z xs)) gs[i] := fun xs _ => by
        rw [List.take_add_one, hget, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hget_app_l : ∀ (l : List Bool) (x : Bool) (k : ℕ), k < l.length →
          (l ++ [x]).getD k false = l.getD k false := fun l x k hk => by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hk,
            ← List.getD_eq_getElem _ _ hk]
      have hws1_old : ∀ (xs : List Bool) (hxs : xs.length = K) (w : ℕ) (hw : w < K + i),
          ((gs.take (i + 1)).foldl stepWire (zeroList Z xs)).getD w false =
          ((gs.take i).foldl stepWire (zeroList Z xs)).getD w false := fun xs hxs w hw => by
        rw [hstep_ws1 xs hxs]
        have hlen1 : ((gs.take i).foldl stepWire (zeroList Z xs)).length = K + i := by
          rw [foldl_stepWire_len, zeroList_len, hxs, List.length_take, Nat.min_eq_left (by omega)]
        exact hget_app_l _ _ w (by omega)
      have hws1_new : ∀ (xs : List Bool) (hxs : xs.length = K),
          ((gs.take (i + 1)).foldl stepWire (zeroList Z xs)).getD (K + i) false =
          gs[i].op.eval [((gs.take i).foldl stepWire (zeroList Z xs)).getD r1 false,
                         ((gs.take i).foldl stepWire (zeroList Z xs)).getD r2 false] := fun xs hxs => by
        rw [hstep_ws1 xs hxs]
        have hlen1 : ((gs.take i).foldl stepWire (zeroList Z xs)).length = K + i := by
          rw [foldl_stepWire_len, zeroList_len, hxs, List.length_take, Nat.min_eq_left (by omega)]
        simp only [stepWire, hinp]
        rw [List.getD_eq_getElem _ _ (by simp [hlen1]), List.getElem_append_right (by omega)]
        simp [hlen1]
      have hemit_ok : ∀ (op : GateOp) (hop' : op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) (w1 w2 : ℕ),
          (∀ (xs : List Bool), xs.length = K →
            w1 < (st.newGates.foldl stepWire xs).length ∧
            (st.newGates.foldl stepWire xs).getD w1 false = ((gs.take i).foldl stepWire (zeroList Z xs)).getD r1 false ∧
            w2 < (st.newGates.foldl stepWire xs).length ∧
            (st.newGates.foldl stepWire xs).getD w2 false = ((gs.take i).foldl stepWire (zeroList Z xs)).getD r2 false) →
          gs[i].op = op →
          let gnew : Gate := { op := op, inputs := [w1, w2] }
          (∀ g ∈ (st.newGates ++ [gnew]), g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
          (st.newGates ++ [gnew]).length + st.elim.card = i + 1 ∧
          st.elim ⊆ Finset.range (i + 1) ∧
          (∀ (xs : List Bool), xs.length = K →
            ∀ w < K + (i + 1), match Function.update st.wmap (K + i) (some (K + st.newGates.length)) w with
              | none => ((gs.take (i + 1)).foldl stepWire (zeroList Z xs)).getD w false = false
              | some w' => w' < ((st.newGates ++ [gnew]).foldl stepWire xs).length ∧
                  ((st.newGates ++ [gnew]).foldl stepWire xs).getD w' false =
                    ((gs.take (i + 1)).foldl stepWire (zeroList Z xs)).getD w false) := by
        intro op hop' w1 w2 h12 hg_op
        let gnew : Gate := { op := op, inputs := [w1, w2] }
        refine ⟨?_, by simp [st]; omega, hsub_i.trans (Finset.range_mono (by omega)), ?_⟩
        · intro g hg; simp only [List.mem_append, List.mem_singleton] at hg
          rcases hg with h | rfl; exact hM_i g h; exact ⟨hop', by simp [gnew]⟩
        · intro xs hxs w hw
          have hws2_eq : (st.newGates ++ [gnew]).foldl stepWire xs =
              stepWire (st.newGates.foldl stepWire xs) gnew := by
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hlen2 : (st.newGates.foldl stepWire xs).length = K + st.newGates.length := by
            rw [foldl_stepWire_len, hxs]
          by_cases hweq : w = K + i
          · subst hweq
            simp only [Function.update_self]
            rw [hws2_eq, hws1_new xs hxs, hg_op]
            rcases h12 xs hxs with ⟨_, hw1, _, hw2⟩
            refine ⟨by simp [stepWire, hlen2], ?_⟩
            simp only [stepWire, gnew]
            rw [List.getD_eq_getElem _ _ (by simp [hlen2]), List.getElem_append_right (by omega)]
            simp only [Nat.sub_self, hlen2, List.getElem_cons_zero, List.map_cons, List.map_nil]
            rw [hw1, hw2]
          · have hwlt : w < K + i := by omega
            simp only [Function.update_of_ne hweq]
            have hold := hev_i xs hxs w hwlt
            rw [hws1_old xs hxs w hwlt]
            cases hmw : st.wmap w with
            | none => rw [hmw] at hold; exact hold
            | some w' =>
                rw [hmw] at hold
                rw [hws2_eq]
                have hhold1 : w' < (st.newGates.foldl stepWire xs).length := hold.1
                refine ⟨by simp only [stepWire, List.length_append, List.length_cons, List.length_nil]; omega, ?_⟩
                exact (hget_app_l _ _ w' hhold1).trans hold.2
      have helim_ok : ∀ (res : Option ℕ),
          (∀ (xs : List Bool), xs.length = K →
            match res with
            | none => ((gs.take (i + 1)).foldl stepWire (zeroList Z xs)).getD (K + i) false = false
            | some w' => w' < (st.newGates.foldl stepWire xs).length ∧
                (st.newGates.foldl stepWire xs).getD w' false =
                  ((gs.take (i + 1)).foldl stepWire (zeroList Z xs)).getD (K + i) false) →
          (∀ g ∈ st.newGates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) ∧
          st.newGates.length + (insert i st.elim).card = i + 1 ∧
          insert i st.elim ⊆ Finset.range (i + 1) ∧
          (∀ (xs : List Bool), xs.length = K →
            ∀ w < K + (i + 1), match Function.update st.wmap (K + i) res w with
              | none => ((gs.take (i + 1)).foldl stepWire (zeroList Z xs)).getD w false = false
              | some w' => w' < (st.newGates.foldl stepWire xs).length ∧
                  (st.newGates.foldl stepWire xs).getD w' false =
                    ((gs.take (i + 1)).foldl stepWire (zeroList Z xs)).getD w false) := by
        intro res hres
        refine ⟨hM_i, by rw [Finset.card_insert_of_notMem hnotmem]; dsimp only [st]; omega, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_range.mpr (by omega)
          · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (hsub_i hx'); omega)
        · intro xs hxs w hw
          by_cases hweq : w = K + i
          · subst hweq; simp only [Function.update_self]; exact hres xs hxs
          · have hwlt : w < K + i := by omega
            simp only [Function.update_of_ne hweq]
            rw [hws1_old xs hxs w hwlt]
            exact hev_i xs hxs w hwlt
      rw [hst_eq]
      dsimp only [elimStep]
      rw [hinp]
      dsimp only
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      rcases hop with hand | hor
      · rw [hand]; dsimp only
        cases hm1 : st.wmap r1 with
        | none =>
            dsimp only
            apply helim_ok none
            intro xs hxs
            have h1 := hev_i xs hxs r1 hr1; rw [hm1] at h1
            rw [hws1_new xs hxs, hand, h1]; rfl
        | some w1 =>
            cases hm2 : st.wmap r2 with
            | none =>
                dsimp only
                apply helim_ok none
                intro xs hxs
                have h2 := hev_i xs hxs r2 hr2; rw [hm2] at h2
                rw [hws1_new xs hxs, hand, h2]; simp [GateOp.eval]
            | some w2 =>
                dsimp only
                by_cases hw12 : w1 = w2
                · rw [if_pos hw12]; dsimp only
                  apply helim_ok (some w1)
                  intro xs hxs
                  have h1 := hev_i xs hxs r1 hr1; rw [hm1] at h1
                  have h2 := hev_i xs hxs r2 hr2; rw [hm2, ← hw12] at h2
                  rw [hws1_new xs hxs, hand, ← h1.2, ← h2.2]
                  exact ⟨h1.1, by cases (st.newGates.foldl stepWire xs).getD w1 false <;> rfl⟩
                · rw [if_neg hw12]; dsimp only
                  apply hemit_ok GateOp.and (by simp) w1 w2 (fun xs hxs => by
                    have h1 := hev_i xs hxs r1 hr1; rw [hm1] at h1
                    have h2 := hev_i xs hxs r2 hr2; rw [hm2] at h2
                    exact ⟨h1.1, h1.2, h2.1, h2.2⟩) hand
      · rw [hor]; dsimp only
        cases hm1 : st.wmap r1 with
        | none =>
            cases hm2 : st.wmap r2 with
            | none =>
                dsimp only
                apply helim_ok none
                intro xs hxs
                have h1 := hev_i xs hxs r1 hr1; rw [hm1] at h1
                have h2 := hev_i xs hxs r2 hr2; rw [hm2] at h2
                rw [hws1_new xs hxs, hor, h1, h2]; rfl
            | some w2 =>
                dsimp only
                apply helim_ok (some w2)
                intro xs hxs
                have h1 := hev_i xs hxs r1 hr1; rw [hm1] at h1
                have h2 := hev_i xs hxs r2 hr2; rw [hm2] at h2
                rw [hws1_new xs hxs, hor, h1, ← h2.2]
                exact ⟨h2.1, by cases (st.newGates.foldl stepWire xs).getD w2 false <;> rfl⟩
        | some w1 =>
            cases hm2 : st.wmap r2 with
            | none =>
                dsimp only
                apply helim_ok (some w1)
                intro xs hxs
                have h1 := hev_i xs hxs r1 hr1; rw [hm1] at h1
                have h2 := hev_i xs hxs r2 hr2; rw [hm2] at h2
                rw [hws1_new xs hxs, hor, ← h1.2, h2]
                exact ⟨h1.1, by cases (st.newGates.foldl stepWire xs).getD w1 false <;> rfl⟩
            | some w2 =>
                dsimp only
                by_cases hw12 : w1 = w2
                · rw [if_pos hw12]; dsimp only
                  apply helim_ok (some w1)
                  intro xs hxs
                  have h1 := hev_i xs hxs r1 hr1; rw [hm1] at h1
                  have h2 := hev_i xs hxs r2 hr2; rw [hm2, ← hw12] at h2
                  rw [hws1_new xs hxs, hor, ← h1.2, ← h2.2]
                  exact ⟨h1.1, by cases (st.newGates.foldl stepWire xs).getD w1 false <;> rfl⟩
                · rw [if_neg hw12]; dsimp only
                  apply hemit_ok GateOp.or (by simp) w1 w2 (fun xs hxs => by
                    have h1 := hev_i xs hxs r1 hr1; rw [hm1] at h1
                    have h2 := hev_i xs hxs r2 hr2; rw [hm2] at h2
                    exact ⟨h1.1, h1.2, h2.1, h2.2⟩) hor

private lemma runElim_mem_elim_of_none (K : ℕ) (Z : Finset ℕ) (gs : List Gate)
    (i : ℕ) (hi : i < gs.length) (r1 r2 : ℕ) (hinp : gs[i].inputs = [r1, r2])
    (hnone : (runElim K Z gs i).wmap r1 = none ∨ (runElim K Z gs i).wmap r2 = none) :
    i ∈ (runElim K Z gs (i + 1)).elim := by
  have hget : gs[i]? = some gs[i] := List.getElem?_eq_getElem hi
  simp only [runElim, hget, elimStep, hinp]
  rcases hnone with h1 | h2
  · rw [h1]
    cases gs[i].op <;> cases (runElim K Z gs i).wmap r2 <;> simp
  · rw [h2]
    cases gs[i].op <;> cases (runElim K Z gs i).wmap r1 <;> simp

private lemma runElim_and_none (K : ℕ) (Z : Finset ℕ) (gs : List Gate)
    (i : ℕ) (hi : i < gs.length) (hop : gs[i].op = GateOp.and)
    (r1 r2 : ℕ) (hinp : gs[i].inputs = [r1, r2])
    (hnone : (runElim K Z gs i).wmap r1 = none ∨ (runElim K Z gs i).wmap r2 = none) :
    (runElim K Z gs (i + 1)).wmap (K + i) = none := by
  have hget : gs[i]? = some gs[i] := List.getElem?_eq_getElem hi
  simp only [runElim, hget, elimStep, hinp, hop]
  rcases hnone with h1 | h2
  · rw [h1]; cases (runElim K Z gs i).wmap r2 <;> simp
  · rw [h2]; cases (runElim K Z gs i).wmap r1 <;> simp

private lemma runElim_or_both_none (K : ℕ) (Z : Finset ℕ) (gs : List Gate)
    (i : ℕ) (hi : i < gs.length) (hop : gs[i].op = GateOp.or)
    (r1 r2 : ℕ) (hinp : gs[i].inputs = [r1, r2])
    (h1 : (runElim K Z gs i).wmap r1 = none) (h2 : (runElim K Z gs i).wmap r2 = none) :
    (runElim K Z gs (i + 1)).wmap (K + i) = none := by
  have hget : gs[i]? = some gs[i] := List.getElem?_eq_getElem hi
  simp only [runElim, hget, elimStep, hinp, hop, h1, h2]
  simp

-- ============================================================================
-- Part 4: Cone-isolation lemma for proving twins / monotonicity contradictions
-- ============================================================================

private lemma cone_isolated_eq (K : ℕ) (C : Circuit)
    (hback : ∀ i (hi : i < C.gates.length), ∀ r ∈ C.gates[i].inputs, r < K + i)
    (xs ys : List Bool) (hxs : xs.length = K) (hys : ys.length = K)
    (B : Finset ℕ) (t : ℕ)
    (h_in : ∀ w < K, w ∉ B → xs.getD w false = ys.getD w false)
    (h_t : (C.wires xs).getD (K + t) false = (C.wires ys).getD (K + t) false)
    (h_gates : ∀ i (hi : i < C.gates.length), K + i ∉ B → i ≠ t →
      ∀ r ∈ C.gates[i].inputs, r ∉ B) :
    ∀ w < K + C.gates.length, w ∉ B → (C.wires xs).getD w false = (C.wires ys).getD w false := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
      intro hw hwB
      by_cases hlt : w < K
      · rw [wires_eq_foldl, wires_eq_foldl,
            foldl_stepWire_getD_lt _ _ w (by omega), foldl_stepWire_getD_lt _ _ w (by omega)]
        exact h_in w hlt hwB
      · let i := w - K
        have hi : i < C.gates.length := by omega
        have hwi : w = K + i := by omega
        rw [hwi]
        by_cases hit : i = t
        · subst hit; exact h_t
        · have hback_x : ∀ r ∈ C.gates[i].inputs, r < xs.length + i := fun r hr => by
            rw [hxs]; exact hback i hi r hr
          have hback_y : ∀ r ∈ C.gates[i].inputs, r < ys.length + i := fun r hr => by
            rw [hys]; exact hback i hi r hr
          have h1 := wires_gate_val C xs i hi hback_x
          have h2 := wires_gate_val C ys i hi hback_y
          rw [hxs] at h1; rw [hys] at h2
          rw [h1, h2]
          congr 1
          apply List.map_congr_left
          intro r hr
          exact ih r (by have := hback i hi r hr; omega) (by have := hback i hi r hr; omega)
            (h_gates i hi (by rwa [← hwi]) hit r hr)


private lemma step_elim :
∀ (n m s : ℕ) (A : Fin n → Fin m → Bool), 3 ≤ n → 3 ≤ m →
  (∀ a a' : Fin n, a ≠ a' → ∃ b : Fin m, A a b ≠ A a' b) →
  (∀ b b' : Fin m, b ≠ b' → ∃ a : Fin n, A a b ≠ A a b') →
  (∀ a : Fin n, (∃ b : Fin m, A a b = true) ∧ (∃ b : Fin m, A a b = false)) →
  (∀ b : Fin m, (∃ a : Fin n, A a b = true) ∧ (∃ a : Fin n, A a b = false)) →
  PEqualNP.Represents.RepSizeAtMost A s →
  (∃ (u : Fin n) (t : ℕ), t + 2 ≤ s ∧ PEqualNP.Represents.RepSizeAtMost (fun (a : Fin n) (b : Fin m) => A a b && decide (a ≠ u)) t) ∨
  (∃ (v : Fin m) (t : ℕ), t + 2 ≤ s ∧ PEqualNP.Represents.RepSizeAtMost (fun (a : Fin n) (b : Fin m) => A a b && decide (b ≠ v)) t) ∨
  (∃ (u : Fin n) (v : Fin m) (t : ℕ), A u v = false ∧ t + 3 ≤ s ∧
    PEqualNP.Represents.RepSizeAtMost (fun (a : Fin n) (b : Fin m) => A a b && decide (a ≠ u) && decide (b ≠ v)) t) := by
  classical
  intro n m s A hn3 hm3 hrow_twin hcol_twin hrow_tf hcol_tf hrep
  set K := n + m
  have hex_size : ∃ k : ℕ, RepSizeAtMost A k := ⟨s, hrep⟩
  let sMin := Nat.find hex_size
  have hsMin_le : sMin ≤ s := Nat.find_min' hex_size hrep
  rcases Nat.find_spec hex_size with ⟨C, hCM, hCsize_le, hCrep⟩
  have hCmin : ∀ D : Circuit, Monotone2 D → Represents A D → C.size ≤ D.size := by
    intro D hDM hDrep
    have h1 : sMin ≤ D.size := Nat.find_min' hex_size ⟨D, hDM, le_rfl, hDrep⟩
    omega
  have hCsize_eq : C.size = sMin := le_antisymm hCsize_le (Nat.find_min' hex_size ⟨C, hCM, le_rfl, hCrep⟩)
  let tab : ℕ → Fin n → Fin m → Bool := fun w a b => (C.wires (oneEach a b)).getD w false
  have htab_out : ∀ a b, tab C.output a b = A a b := hCrep
  have htab_row : ∀ (a0 : Fin n) (a : Fin n) (b : Fin m), tab a0.val a b = decide (a0 = a) := by
    intro a0 a b
    dsimp only [tab]
    rw [PEqualNP.Outside.L_meta_171467.wires_eq_foldl,
        PEqualNP.Outside.L_meta_171467.foldl_stepWire_getD_lt _ _ a0.val (by rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; omega),
        PEqualNP.Outside.L_meta_171467.oneEach_getD_left]
  have htab_col : ∀ (b0 : Fin m) (a : Fin n) (b : Fin m), tab (n + b0.val) a b = decide (b0 = b) := by
    intro b0 a b
    dsimp only [tab]
    rw [PEqualNP.Outside.L_meta_171467.wires_eq_foldl,
        PEqualNP.Outside.L_meta_171467.foldl_stepWire_getD_lt _ _ (n + b0.val) (by rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; omega),
        PEqualNP.Outside.L_meta_171467.oneEach_getD_right]
  have hA_has_true : ∃ a b, A a b = true := by
    rcases (hrow_tf ⟨0, by omega⟩).1 with ⟨b, hb⟩; exact ⟨⟨0, by omega⟩, b, hb⟩
  have hA_has_false : ∃ a b, A a b = false := by
    rcases (hrow_tf ⟨0, by omega⟩).2 with ⟨b, hb⟩; exact ⟨⟨0, by omega⟩, b, hb⟩
  have hout_lt : C.output < K + C.gates.length := by
    by_contra hge
    rcases hA_has_true with ⟨a, b, hab⟩
    have h0 : tab C.output a b = false := by
      dsimp only [tab]
      rw [PEqualNP.Outside.L_meta_171467.wires_eq_foldl,
          List.getD_eq_default _ _ (by rw [PEqualNP.Outside.L_meta_171467.foldl_stepWire_len,
            PEqualNP.Outside.L_meta_171467.oneEach_len]; omega)]
    rw [htab_out a b] at h0; rw [h0] at hab; cases hab
  have hout_ge : K ≤ C.output := by
    by_contra hlt
    by_cases hn_lt : C.output < n
    · rcases (hrow_tf ⟨C.output, hn_lt⟩).2 with ⟨b, hb⟩
      have h1 := htab_row ⟨C.output, hn_lt⟩ ⟨C.output, hn_lt⟩ b
      rw [htab_out] at h1; simp at h1; rw [hb] at h1; cases h1
    · have hm_lt : C.output - n < m := by omega
      rcases (hcol_tf ⟨C.output - n, hm_lt⟩).2 with ⟨a, ha⟩
      have h1 := htab_col ⟨C.output - n, hm_lt⟩ a ⟨C.output - n, hm_lt⟩
      have hidx : n + (C.output - n) = C.output := by omega
      rw [hidx, htab_out] at h1; simp at h1; rw [ha] at h1; cases h1
  have hno_const_false : ∀ i (hi : i < C.gates.length), ¬ (∀ a b, tab (K + i) a b = false) := by
    intro i hi hall
    let D := PEqualNP.Outside.L_meta_171467.redirectCircuit K C i none
    have hDM : Monotone2 D := PEqualNP.Outside.L_meta_171467.redirectCircuit_mono K C hCM i none
    have hDrep : Represents A D := fun a b => by
      rw [PEqualNP.Outside.L_meta_171467.redirectCircuit_eval K C i hi none (fun _ h => by cases h)
            (oneEach a b) (PEqualNP.Outside.L_meta_171467.oneEach_len a b) (Or.inr (hall a b))]
      exact hCrep a b
    have hle := hCmin D hDM hDrep
    have hsz := PEqualNP.Outside.L_meta_171467.redirectCircuit_size K C i hi none
    dsimp only [D] at hle; simp only [Circuit.size] at hle hsz; omega
  have hno_const_true : ∀ i (hi : i < C.gates.length), ¬ (∀ a b, tab (K + i) a b = true) := by
    intro i hi hall
    have hne_out : C.output ≠ K + i := by
      intro heq
      rcases hA_has_false with ⟨a, b, hab⟩
      have := hall a b; rw [← heq, htab_out] at this; rw [hab] at this; cases this
    let D := PEqualNP.Outside.L_meta_171467.removeConstTrue K C i
    have hDM : Monotone2 D := PEqualNP.Outside.L_meta_171467.removeConstTrue_mono K C hCM i
    have hDrep : Represents A D := fun a b => by
      rw [PEqualNP.Outside.L_meta_171467.removeConstTrue_eval K C hCM i hi hne_out
            (oneEach a b) (PEqualNP.Outside.L_meta_171467.oneEach_len a b) (hall a b)]
      exact hCrep a b
    have hle := hCmin D hDM hDrep
    have hsz := PEqualNP.Outside.L_meta_171467.removeConstTrue_size K C i hi
    dsimp only [D] at hle; simp only [Circuit.size] at hle hsz; omega
  have hno_dup : ∀ i (hi : i < C.gates.length), ∀ r < K + i, ¬ (∀ a b, tab (K + i) a b = tab r a b) := by
    intro i hi r hr hall
    let D := PEqualNP.Outside.L_meta_171467.redirectCircuit K C i (some r)
    have hDM : Monotone2 D := PEqualNP.Outside.L_meta_171467.redirectCircuit_mono K C hCM i (some r)
    have hDrep : Represents A D := fun a b => by
      rw [PEqualNP.Outside.L_meta_171467.redirectCircuit_eval K C i hi (some r)
            (fun r' h' => by injection h' with heq; rw [← heq]; exact hr)
            (oneEach a b) (PEqualNP.Outside.L_meta_171467.oneEach_len a b) (Or.inr (hall a b))]
      exact hCrep a b
    have hle := hCmin D hDM hDrep
    have hsz := PEqualNP.Outside.L_meta_171467.redirectCircuit_size K C i hi (some r)
    dsimp only [D] at hle; simp only [Circuit.size] at hle hsz; omega
  have hgate_used : ∀ i (hi : i < C.gates.length), C.output ≠ K + i →
      ∃ j, ∃ hj : j < C.gates.length, i < j ∧ K + i ∈ C.gates[j].inputs := by
    intro i hi hne_out
    by_contra hunused
    have hdrop : ∀ g ∈ C.gates.drop (i + 1), K + i ∉ g.inputs := by
      intro g hg hmem
      rcases List.mem_iff_getElem.mp hg with ⟨d, hd, rfl⟩
      rw [List.length_drop] at hd
      rw [List.getElem_drop] at hmem
      exact hunused ⟨i + 1 + d, by omega, by omega, hmem⟩
    let D := PEqualNP.Outside.L_meta_171467.redirectCircuit K C i none
    have hDM : Monotone2 D := PEqualNP.Outside.L_meta_171467.redirectCircuit_mono K C hCM i none
    have hDrep : Represents A D := fun a b => by
      rw [PEqualNP.Outside.L_meta_171467.redirectCircuit_eval K C i hi none (fun _ h => by cases h)
            (oneEach a b) (PEqualNP.Outside.L_meta_171467.oneEach_len a b) (Or.inl ⟨hne_out, hdrop⟩)]
      exact hCrep a b
    have hle := hCmin D hDM hDrep
    have hsz := PEqualNP.Outside.L_meta_171467.redirectCircuit_size K C i hi none
    dsimp only [D] at hle; simp only [Circuit.size] at hle hsz; omega
  have hNF : ∀ i (hi : i < C.gates.length),
      C.gates[i].op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
      ∃ r1 r2, C.gates[i].inputs = [r1, r2] ∧ r1 < K + i ∧ r2 < K + i ∧ r1 ≠ r2 := by
    intro i hi
    have hMi := hCM C.gates[i] (List.getElem_mem hi)
    refine ⟨hMi.1, ?_⟩
    have hlen := hMi.2
    have hraw : ∀ a b, tab (K + i) a b = C.gates[i].op.eval (C.gates[i].inputs.map fun r =>
        if r < K + i then tab r a b else false) := fun a b => by
      have h := PEqualNP.Outside.L_meta_171467.wires_gate_val_raw C (oneEach a b) i hi
      rw [PEqualNP.Outside.L_meta_171467.oneEach_len] at h
      exact h
    have hop_cases : C.gates[i].op = GateOp.and ∨ C.gates[i].op = GateOp.or := by
      have := hMi.1; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this; exact this
    cases hinp : C.gates[i].inputs with
    | nil =>
        rcases hop_cases with hop | hop
        · exfalso; apply hno_const_true i hi; intro a b; rw [hraw a b, hop, hinp]; rfl
        · exfalso; apply hno_const_false i hi; intro a b; rw [hraw a b, hop, hinp]; rfl
    | cons r1 t1 =>
        cases t1 with
        | nil =>
            by_cases hr1 : r1 < K + i
            · exfalso; apply hno_dup i hi r1 hr1; intro a b
              rw [hraw a b, hinp]; rcases hop_cases with hop | hop <;> simp [hop, hr1, GateOp.eval]
            · exfalso; apply hno_const_false i hi; intro a b
              rw [hraw a b, hinp]; rcases hop_cases with hop | hop <;> simp [hop, hr1, GateOp.eval]
        | cons r2 t2 =>
            cases t2 with
            | cons _ _ => rw [hinp] at hlen; simp at hlen
            | nil =>
                by_cases hr1 : r1 < K + i
                · by_cases hr2 : r2 < K + i
                  · by_cases hne : r1 ≠ r2
                    · exact ⟨r1, r2, rfl, hr1, hr2, hne⟩
                    · push Not at hne; subst hne
                      exfalso; apply hno_dup i hi r1 hr1; intro a b
                      rw [hraw a b, hinp]
                      rcases hop_cases with hop | hop <;> simp [hop, hr1, GateOp.eval]
                  · exfalso
                    rcases hop_cases with hop | hop
                    · apply hno_const_false i hi; intro a b; rw [hraw a b, hinp, hop]; simp [hr1, hr2, GateOp.eval]
                    · apply hno_dup i hi r1 hr1; intro a b; rw [hraw a b, hinp, hop]; simp [hr1, hr2, GateOp.eval]
                · exfalso
                  rcases hop_cases with hop | hop
                  · apply hno_const_false i hi; intro a b; rw [hraw a b, hinp, hop]; simp [hr1, GateOp.eval]
                  · by_cases hr2 : r2 < K + i
                    · apply hno_dup i hi r2 hr2; intro a b; rw [hraw a b, hinp, hop]; simp [hr1, hr2, GateOp.eval]
                    · apply hno_const_false i hi; intro a b; rw [hraw a b, hinp, hop]; simp [hr1, hr2, GateOp.eval]
  have hNF_elim : ∀ i (hi : i < C.gates.length), C.gates[i].op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧
      ∃ r1 r2, C.gates[i].inputs = [r1, r2] ∧ r1 < K + i ∧ r2 < K + i := fun i hi => by
    rcases hNF i hi with ⟨hop, r1, r2, hinp, hr1, hr2, _⟩; exact ⟨hop, r1, r2, hinp, hr1, hr2⟩
  have hback : ∀ i (hi : i < C.gates.length), ∀ r ∈ C.gates[i].inputs, r < K + i := fun i hi r hr => by
    rcases hNF i hi with ⟨_, r1, r2, hinp, hr1, hr2, _⟩
    rw [hinp] at hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> assumption
  let readers : ℕ → Finset ℕ := fun w =>
    (Finset.range C.gates.length).filter fun i =>
      if hi : i < C.gates.length then w ∈ C.gates[i].inputs else false
  have hmem_readers : ∀ w i, i ∈ readers w ↔ ∃ hi : i < C.gates.length, w ∈ C.gates[i].inputs := by
    intro w i
    simp only [readers, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hmem⟩; rw [dif_pos hi] at hmem; exact ⟨hi, hmem⟩
    · rintro ⟨hi, hmem⟩; exact ⟨hi, by rw [dif_pos hi]; exact hmem⟩
  have hinput_used : ∀ w < K, (readers w).Nonempty := by
    intro w hw
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hnotread : ∀ i (hi : i < C.gates.length), w ∉ C.gates[i].inputs := fun i hi hmem => by
      have : i ∈ readers w := (hmem_readers w i).mpr ⟨hi, hmem⟩
      rw [hemp] at this; exact Finset.notMem_empty i this
    by_cases hwn : w < n
    · let u : Fin n := ⟨w, hwn⟩
      rcases (hrow_tf u).1 with ⟨b0, hb0⟩
      rcases (hcol_tf b0).2 with ⟨a1, ha1⟩
      have hzero_eq : C.eval (PEqualNP.Outside.L_meta_171467.zeroList {w} (oneEach u b0)) = C.eval (oneEach u b0) := by
        have h1 := PEqualNP.Outside.L_meta_171467.cone_isolated_eq K C hback
          (PEqualNP.Outside.L_meta_171467.zeroList {w} (oneEach u b0)) (oneEach u b0)
          (by rw [PEqualNP.Outside.L_meta_171467.zeroList_len, PEqualNP.Outside.L_meta_171467.oneEach_len])
          (PEqualNP.Outside.L_meta_171467.oneEach_len u b0)
          {w} C.gates.length
          (fun k hk hkB => by
            rw [PEqualNP.Outside.L_meta_171467.zeroList_getD _ _ k (by rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; omega)]
            simp [hkB])
          (by
            rw [PEqualNP.Outside.L_meta_171467.wires_eq_foldl, PEqualNP.Outside.L_meta_171467.wires_eq_foldl,
                List.getD_eq_default _ _ (by rw [PEqualNP.Outside.L_meta_171467.foldl_stepWire_len,
                  PEqualNP.Outside.L_meta_171467.zeroList_len, PEqualNP.Outside.L_meta_171467.oneEach_len]),
                List.getD_eq_default _ _ (by rw [PEqualNP.Outside.L_meta_171467.foldl_stepWire_len,
                  PEqualNP.Outside.L_meta_171467.oneEach_len])])
          (fun i hi _ _ r hr => by simp only [Finset.mem_singleton]; intro heq; exact hnotread i hi (heq ▸ hr))
        exact h1 C.output hout_lt (by simp only [Finset.mem_singleton]; omega)
      have hle_out : C.eval (PEqualNP.Outside.L_meta_171467.zeroList {w} (oneEach u b0)) = true →
          C.eval (oneEach a1 b0) = true := by
        apply PEqualNP.Outside.L_meta_171467.eval_mono C hCM
          (PEqualNP.Outside.L_meta_171467.zeroList {w} (oneEach u b0)) (oneEach a1 b0)
          (by rw [PEqualNP.Outside.L_meta_171467.zeroList_len, PEqualNP.Outside.L_meta_171467.oneEach_len,
                  PEqualNP.Outside.L_meta_171467.oneEach_len])
        intro k hk hkt
        rw [PEqualNP.Outside.L_meta_171467.zeroList_len, PEqualNP.Outside.L_meta_171467.oneEach_len] at hk
        rw [PEqualNP.Outside.L_meta_171467.zeroList_getD _ _ k (by rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; omega)] at hkt
        by_cases hkw : k = w
        · simp [hkw] at hkt
        · rw [if_neg (by simp [hkw])] at hkt
          by_cases hkn : k < n
          · have h1 := PEqualNP.Outside.L_meta_171467.oneEach_getD_left u ⟨k, hkn⟩ b0
            rw [h1] at hkt; simp only [decide_eq_true_eq] at hkt
            exact absurd (congrArg Fin.val hkt) hkw
          · have hk_eq : k = n + (k - n) := by omega
            rw [hk_eq, PEqualNP.Outside.L_meta_171467.oneEach_getD_right (b := ⟨k - n, by omega⟩)] at hkt ⊢
            exact hkt
      have htrue1 : C.eval (oneEach u b0) = true := (hCrep u b0).trans hb0
      have htrue2 : C.eval (oneEach a1 b0) = true := hle_out (hzero_eq.trans htrue1)
      rw [hCrep a1 b0, ha1] at htrue2; cases htrue2
    · let v : Fin m := ⟨w - n, by omega⟩
      have hw_eq : w = n + v.val := by dsimp only [v]; omega
      rcases (hcol_tf v).1 with ⟨a0, ha0⟩
      rcases (hrow_tf a0).2 with ⟨b1, hb1⟩
      have hzero_eq : C.eval (PEqualNP.Outside.L_meta_171467.zeroList {w} (oneEach a0 v)) = C.eval (oneEach a0 v) := by
        have h1 := PEqualNP.Outside.L_meta_171467.cone_isolated_eq K C hback
          (PEqualNP.Outside.L_meta_171467.zeroList {w} (oneEach a0 v)) (oneEach a0 v)
          (by rw [PEqualNP.Outside.L_meta_171467.zeroList_len, PEqualNP.Outside.L_meta_171467.oneEach_len])
          (PEqualNP.Outside.L_meta_171467.oneEach_len a0 v)
          {w} C.gates.length
          (fun k hk hkB => by
            rw [PEqualNP.Outside.L_meta_171467.zeroList_getD _ _ k (by rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; omega)]
            simp [hkB])
          (by
            rw [PEqualNP.Outside.L_meta_171467.wires_eq_foldl, PEqualNP.Outside.L_meta_171467.wires_eq_foldl,
                List.getD_eq_default _ _ (by rw [PEqualNP.Outside.L_meta_171467.foldl_stepWire_len,
                  PEqualNP.Outside.L_meta_171467.zeroList_len, PEqualNP.Outside.L_meta_171467.oneEach_len]),
                List.getD_eq_default _ _ (by rw [PEqualNP.Outside.L_meta_171467.foldl_stepWire_len,
                  PEqualNP.Outside.L_meta_171467.oneEach_len])])
          (fun i hi _ _ r hr => by simp only [Finset.mem_singleton]; intro heq; exact hnotread i hi (heq ▸ hr))
        exact h1 C.output hout_lt (by simp only [Finset.mem_singleton]; omega)
      have hle_out : C.eval (PEqualNP.Outside.L_meta_171467.zeroList {w} (oneEach a0 v)) = true →
          C.eval (oneEach a0 b1) = true := by
        apply PEqualNP.Outside.L_meta_171467.eval_mono C hCM
          (PEqualNP.Outside.L_meta_171467.zeroList {w} (oneEach a0 v)) (oneEach a0 b1)
          (by rw [PEqualNP.Outside.L_meta_171467.zeroList_len, PEqualNP.Outside.L_meta_171467.oneEach_len,
                  PEqualNP.Outside.L_meta_171467.oneEach_len])
        intro k hk hkt
        rw [PEqualNP.Outside.L_meta_171467.zeroList_len, PEqualNP.Outside.L_meta_171467.oneEach_len] at hk
        rw [PEqualNP.Outside.L_meta_171467.zeroList_getD _ _ k (by rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; omega)] at hkt
        by_cases hkw : k = w
        · simp [hkw] at hkt
        · rw [if_neg (by simp [hkw])] at hkt
          by_cases hkn : k < n
          · have h1 := PEqualNP.Outside.L_meta_171467.oneEach_getD_left a0 ⟨k, hkn⟩ v
            have h2 := PEqualNP.Outside.L_meta_171467.oneEach_getD_left a0 ⟨k, hkn⟩ b1
            rw [h1] at hkt; rw [h2]; exact hkt
          · have hk_eq : k = n + (k - n) := by omega
            rw [hk_eq, PEqualNP.Outside.L_meta_171467.oneEach_getD_right (b := ⟨k - n, by omega⟩)] at hkt
            simp only [decide_eq_true_eq] at hkt
            exact absurd (by rw [hk_eq, hw_eq, ← congrArg Fin.val hkt]) hkw
      have htrue1 : C.eval (oneEach a0 v) = true := (hCrep a0 v).trans ha0
      have htrue2 : C.eval (oneEach a0 b1) = true := hle_out (hzero_eq.trans htrue1)
      rw [hCrep a0 b1, hb1] at htrue2; cases htrue2
  have hzero_row_eval : ∀ (u : Fin n) (a : Fin n) (b : Fin m),
      C.eval (PEqualNP.Outside.L_meta_171467.zeroList {u.val} (oneEach a b)) = (A a b && decide (a ≠ u)) := by
    intro u a b
    by_cases hau : a = u
    · subst hau
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.and_false]
      rcases (hcol_tf b).2 with ⟨a1, ha1⟩
      by_contra hne
      have htr : C.eval (PEqualNP.Outside.L_meta_171467.zeroList {a.val} (oneEach a b)) = true := by
        cases h : C.eval (PEqualNP.Outside.L_meta_171467.zeroList {a.val} (oneEach a b)); exact absurd h hne; rfl
      have htr2 : C.eval (oneEach a1 b) = true := by
        apply PEqualNP.Outside.L_meta_171467.eval_mono C hCM _ _
          (by rw [PEqualNP.Outside.L_meta_171467.zeroList_len, PEqualNP.Outside.L_meta_171467.oneEach_len,
                  PEqualNP.Outside.L_meta_171467.oneEach_len]) _ C.output htr
        intro k hk hkt
        rw [PEqualNP.Outside.L_meta_171467.zeroList_len, PEqualNP.Outside.L_meta_171467.oneEach_len] at hk
        rw [PEqualNP.Outside.L_meta_171467.zeroList_getD _ _ k (by rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; omega)] at hkt
        by_cases hka : k = a.val
        · simp [hka] at hkt
        · rw [if_neg (by simp [hka])] at hkt
          by_cases hkn : k < n
          · rw [PEqualNP.Outside.L_meta_171467.oneEach_getD_left a ⟨k, hkn⟩ b] at hkt
            simp only [decide_eq_true_eq] at hkt
            exact absurd (congrArg Fin.val hkt) hka
          · have hk_eq : k = n + (k - n) := by omega
            rw [hk_eq, PEqualNP.Outside.L_meta_171467.oneEach_getD_right (b := ⟨k - n, by omega⟩)] at hkt ⊢
            exact hkt
      rw [hCrep a1 b, ha1] at htr2; cases htr2
    · simp only [hau, ne_eq, not_false_eq_true, decide_true, Bool.and_true]
      have heq_l : PEqualNP.Outside.L_meta_171467.zeroList {u.val} (oneEach a b) = oneEach a b := by
        apply List.ext_getElem (by rw [PEqualNP.Outside.L_meta_171467.zeroList_len])
        intro k hk1 hk2
        rw [← List.getD_eq_getElem _ _ hk1, ← List.getD_eq_getElem _ _ hk2,
            PEqualNP.Outside.L_meta_171467.zeroList_getD _ _ k hk2]
        by_cases hku : k = u.val
        · rw [if_pos (by simp [hku]), hku, PEqualNP.Outside.L_meta_171467.oneEach_getD_left]
          simp [Ne.symm hau]
        · rw [if_neg (by simp [hku])]
      rw [heq_l, hCrep a b]
  have hzero_col_eval : ∀ (v : Fin m) (a : Fin n) (b : Fin m),
      C.eval (PEqualNP.Outside.L_meta_171467.zeroList {n + v.val} (oneEach a b)) = (A a b && decide (b ≠ v)) := by
    intro v a b
    by_cases hbv : b = v
    · subst hbv
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.and_false]
      rcases (hrow_tf a).2 with ⟨b1, hb1⟩
      by_contra hne
      have htr : C.eval (PEqualNP.Outside.L_meta_171467.zeroList {n + b.val} (oneEach a b)) = true := by
        cases h : C.eval (PEqualNP.Outside.L_meta_171467.zeroList {n + b.val} (oneEach a b)); exact absurd h hne; rfl
      have htr2 : C.eval (oneEach a b1) = true := by
        apply PEqualNP.Outside.L_meta_171467.eval_mono C hCM _ _
          (by rw [PEqualNP.Outside.L_meta_171467.zeroList_len, PEqualNP.Outside.L_meta_171467.oneEach_len,
                  PEqualNP.Outside.L_meta_171467.oneEach_len]) _ C.output htr
        intro k hk hkt
        rw [PEqualNP.Outside.L_meta_171467.zeroList_len, PEqualNP.Outside.L_meta_171467.oneEach_len] at hk
        rw [PEqualNP.Outside.L_meta_171467.zeroList_getD _ _ k (by rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; omega)] at hkt
        by_cases hkb : k = n + b.val
        · simp [hkb] at hkt
        · rw [if_neg (by simp [hkb])] at hkt
          by_cases hkn : k < n
          · rw [PEqualNP.Outside.L_meta_171467.oneEach_getD_left a ⟨k, hkn⟩ b] at hkt
            rw [PEqualNP.Outside.L_meta_171467.oneEach_getD_left a ⟨k, hkn⟩ b1]
            exact hkt
          · have hk_eq : k = n + (k - n) := by omega
            rw [hk_eq, PEqualNP.Outside.L_meta_171467.oneEach_getD_right (b := ⟨k - n, by omega⟩)] at hkt
            simp only [decide_eq_true_eq] at hkt
            exact absurd (by rw [hk_eq, ← congrArg Fin.val hkt]) hkb
      rw [hCrep a b1, hb1] at htr2; cases htr2
    · simp only [hbv, ne_eq, not_false_eq_true, decide_true, Bool.and_true]
      have heq_l : PEqualNP.Outside.L_meta_171467.zeroList {n + v.val} (oneEach a b) = oneEach a b := by
        apply List.ext_getElem (by rw [PEqualNP.Outside.L_meta_171467.zeroList_len])
        intro k hk1 hk2
        rw [← List.getD_eq_getElem _ _ hk1, ← List.getD_eq_getElem _ _ hk2,
            PEqualNP.Outside.L_meta_171467.zeroList_getD _ _ k hk2]
        by_cases hkv : k = n + v.val
        · rw [if_pos (by simp [hkv]), hkv, PEqualNP.Outside.L_meta_171467.oneEach_getD_right]
          simp [Ne.symm hbv]
        · rw [if_neg (by simp [hkv])]
      rw [heq_l, hCrep a b]
  have hzero_both_eval : ∀ (u : Fin n) (v : Fin m) (a : Fin n) (b : Fin m),
      C.eval (PEqualNP.Outside.L_meta_171467.zeroList {u.val, n + v.val} (oneEach a b)) =
        (A a b && decide (a ≠ u) && decide (b ≠ v)) := by
    intro u v a b
    by_cases hau : a = u
    · subst hau
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.and_false, Bool.false_and]
      have hle_row : C.eval (PEqualNP.Outside.L_meta_171467.zeroList {a.val, n + v.val} (oneEach a b)) = true →
          C.eval (PEqualNP.Outside.L_meta_171467.zeroList {a.val} (oneEach a b)) = true := by
        apply PEqualNP.Outside.L_meta_171467.eval_mono C hCM _ _ (by simp [PEqualNP.Outside.L_meta_171467.zeroList_len])
        intro k hk hkt
        rw [PEqualNP.Outside.L_meta_171467.zeroList_len] at hk
        rw [PEqualNP.Outside.L_meta_171467.zeroList_getD _ _ k hk] at hkt ⊢
        split_ifs at hkt ⊢ <;> simp_all
      by_contra hne
      have htr : C.eval (PEqualNP.Outside.L_meta_171467.zeroList {a.val, n + v.val} (oneEach a b)) = true := by
        cases h : C.eval (PEqualNP.Outside.L_meta_171467.zeroList {a.val, n + v.val} (oneEach a b)); exact absurd h hne; rfl
      have h1 := hle_row htr
      rw [hzero_row_eval a a b] at h1; simp at h1
    · by_cases hbv : b = v
      · subst hbv
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.and_false]
        have hle_col : C.eval (PEqualNP.Outside.L_meta_171467.zeroList {u.val, n + b.val} (oneEach a b)) = true →
            C.eval (PEqualNP.Outside.L_meta_171467.zeroList {n + b.val} (oneEach a b)) = true := by
          apply PEqualNP.Outside.L_meta_171467.eval_mono C hCM _ _ (by simp [PEqualNP.Outside.L_meta_171467.zeroList_len])
          intro k hk hkt
          rw [PEqualNP.Outside.L_meta_171467.zeroList_len] at hk
          rw [PEqualNP.Outside.L_meta_171467.zeroList_getD _ _ k hk] at hkt ⊢
          split_ifs at hkt ⊢ <;> simp_all
        by_contra hne
        have htr : C.eval (PEqualNP.Outside.L_meta_171467.zeroList {u.val, n + b.val} (oneEach a b)) = true := by
          cases h : C.eval (PEqualNP.Outside.L_meta_171467.zeroList {u.val, n + b.val} (oneEach a b)); exact absurd h hne; rfl
        have h1 := hle_col htr
        rw [hzero_col_eval b a b] at h1; simp at h1
      · simp only [hau, hbv, ne_eq, not_false_eq_true, decide_true, Bool.and_true]
        have heq_l : PEqualNP.Outside.L_meta_171467.zeroList {u.val, n + v.val} (oneEach a b) = oneEach a b := by
          apply List.ext_getElem (by rw [PEqualNP.Outside.L_meta_171467.zeroList_len])
          intro k hk1 hk2
          rw [← List.getD_eq_getElem _ _ hk1, ← List.getD_eq_getElem _ _ hk2,
              PEqualNP.Outside.L_meta_171467.zeroList_getD _ _ k hk2]
          by_cases hku : k = u.val
          · rw [if_pos (by simp [hku]), hku, PEqualNP.Outside.L_meta_171467.oneEach_getD_left]; simp [Ne.symm hau]
          · by_cases hkv : k = n + v.val
            · rw [if_pos (by simp [hkv]), hkv, PEqualNP.Outside.L_meta_171467.oneEach_getD_right]; simp [Ne.symm hbv]
            · rw [if_neg (by simp [hku, hkv])]
        rw [heq_l, hCrep a b]
  have hbuild_elim : ∀ (Z : Finset ℕ) (B : Fin n → Fin m → Bool),
      (∀ a b, C.eval (PEqualNP.Outside.L_meta_171467.zeroList Z (oneEach a b)) = B a b) →
      ∃ t : ℕ, t + (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates C.gates.length).elim.card ≤ s ∧
        RepSizeAtMost B t := by
    intro Z B hB
    let st := PEqualNP.Outside.L_meta_171467.runElim K Z C.gates C.gates.length
    rcases PEqualNP.Outside.L_meta_171467.runElim_inv K Z C.gates hNF_elim C.gates.length le_rfl with
      ⟨hM_e, hlen_e, _, hev_e⟩
    let D : Circuit :=
      { gates := st.newGates
        output := match st.wmap C.output with | none => K + st.newGates.length | some w' => w' }
    refine ⟨D.size, ?_, ⟨D, hM_e, le_rfl, fun a b => ?_⟩⟩
    · have hC_le_s : C.gates.length ≤ s := by
        have : C.size ≤ s := hCsize_le.trans hsMin_le
        simpa [Circuit.size] using this
      dsimp only [D, st, Circuit.size] at *
      omega
    have h1 := hev_e (oneEach a b) (PEqualNP.Outside.L_meta_171467.oneEach_len a b) C.output hout_lt
    simp only [List.take_length] at h1
    rw [← hB a b]
    simp only [Circuit.eval, D, PEqualNP.Outside.L_meta_171467.wires_eq_foldl]
    cases hm : st.wmap C.output with
    | none =>
        rw [hm] at h1
        rw [List.getD_eq_default _ _ (by rw [PEqualNP.Outside.L_meta_171467.foldl_stepWire_len,
          PEqualNP.Outside.L_meta_171467.oneEach_len]), h1]
    | some w' =>
        rw [hm] at h1
        exact h1.2
  have hfinish_one : ∀ (w : ℕ) (hw : w < K),
      2 ≤ (PEqualNP.Outside.L_meta_171467.runElim K {w} C.gates C.gates.length).elim.card →
      (∃ (u : Fin n) (t : ℕ), t + 2 ≤ s ∧ RepSizeAtMost (fun a b => A a b && decide (a ≠ u)) t) ∨
      (∃ (v : Fin m) (t : ℕ), t + 2 ≤ s ∧ RepSizeAtMost (fun a b => A a b && decide (b ≠ v)) t) ∨
      (∃ (u : Fin n) (v : Fin m) (t : ℕ), A u v = false ∧ t + 3 ≤ s ∧
        RepSizeAtMost (fun a b => A a b && decide (a ≠ u) && decide (b ≠ v)) t) := by
    intro w hw hcard
    by_cases hwn : w < n
    · left
      let u : Fin n := ⟨w, hwn⟩
      rcases hbuild_elim {u.val} (fun a b => A a b && decide (a ≠ u)) (hzero_row_eval u) with ⟨t, ht, hrt⟩
      dsimp only [u] at ht
      exact ⟨u, t, by omega, hrt⟩
    · right; left
      let v : Fin m := ⟨w - n, by omega⟩
      have hw_eq : w = n + v.val := by dsimp only [v]; omega
      rw [hw_eq] at hcard
      rcases hbuild_elim {n + v.val} (fun a b => A a b && decide (b ≠ v)) (hzero_col_eval v) with ⟨t, ht, hrt⟩
      exact ⟨v, t, by omega, hrt⟩
  by_cases hcase1 : ∃ w < K, 2 ≤ (readers w).card
  · rcases hcase1 with ⟨w, hw, hcard⟩
    rcases Finset.one_lt_card.mp (by omega : 1 < (readers w).card) with ⟨i1, hi1, i2, hi2, hne12⟩
    rcases (hmem_readers w i1).mp hi1 with ⟨hi1_lt, hw_in1⟩
    rcases (hmem_readers w i2).mp hi2 with ⟨hi2_lt, hw_in2⟩
    have hmem_elim : ∀ i (hi : i < C.gates.length), w ∈ C.gates[i].inputs →
        i ∈ (PEqualNP.Outside.L_meta_171467.runElim K {w} C.gates C.gates.length).elim := by
      intro i hi hwin
      rcases hNF i hi with ⟨_, r1, r2, hinp, _, _, _⟩
      have hw_none : (PEqualNP.Outside.L_meta_171467.runElim K {w} C.gates i).wmap w = none := by
        rw [PEqualNP.Outside.L_meta_171467.runElim_wmap_stable K {w} C.gates 0 i (Nat.zero_le i) w (by omega)]
        simp [PEqualNP.Outside.L_meta_171467.runElim]
      have hdisj : (PEqualNP.Outside.L_meta_171467.runElim K {w} C.gates i).wmap r1 = none ∨
          (PEqualNP.Outside.L_meta_171467.runElim K {w} C.gates i).wmap r2 = none := by
        rw [hinp] at hwin; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwin
        rcases hwin with rfl | rfl; exact Or.inl hw_none; exact Or.inr hw_none
      exact PEqualNP.Outside.L_meta_171467.runElim_elim_mono K {w} C.gates (i + 1) C.gates.length hi
        (PEqualNP.Outside.L_meta_171467.runElim_mem_elim_of_none K {w} C.gates i hi r1 r2 hinp hdisj)
    have hsub : ({i1, i2} : Finset ℕ) ⊆ (PEqualNP.Outside.L_meta_171467.runElim K {w} C.gates C.gates.length).elim := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exact hmem_elim x hi1_lt hw_in1; exact hmem_elim x hi2_lt hw_in2
    have hge2 : 2 ≤ (PEqualNP.Outside.L_meta_171467.runElim K {w} C.gates C.gates.length).elim.card := by
      calc 2 = ({i1, i2} : Finset ℕ).card := (Finset.card_pair hne12).symm
        _ ≤ _ := Finset.card_le_card hsub
    exact hfinish_one w hw hge2
  have hdeg1 : ∀ w < K, (readers w).card = 1 := by
    intro w hw
    have hpos : 1 ≤ (readers w).card := Finset.card_pos.mpr (hinput_used w hw)
    have hlt2 : ¬ 2 ≤ (readers w).card := fun h => hcase1 ⟨w, hw, h⟩
    omega
  by_cases hcase2 : ∃ w < K, ∃ i, ∃ hi : i < C.gates.length, w ∈ C.gates[i].inputs ∧ C.gates[i].op = GateOp.and
  · rcases hcase2 with ⟨w, hw, i, hi, hwin, hop_and⟩
    have hne_out : C.output ≠ K + i := by
      intro heq
      rcases hNF i hi with ⟨_, r1, r2, hinp, hr1, hr2, _⟩
      have hle_w : ∀ a b, A a b = true → tab w a b = true := by
        intro a b hab
        rw [← htab_out a b, heq] at hab
        have hgv := PEqualNP.Outside.L_meta_171467.wires_gate_val C (oneEach a b) i hi (by
          rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; exact hback i hi)
        rw [PEqualNP.Outside.L_meta_171467.oneEach_len] at hgv
        change (C.wires (oneEach a b)).getD (K + i) false = true at hab
        rw [hgv, hop_and, hinp] at hab
        simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
          id_eq, Bool.and_true, Bool.and_eq_true] at hab
        rw [hinp] at hwin; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwin
        rcases hwin with rfl | rfl; exact hab.1; exact hab.2
      by_cases hwn : w < n
      · let u0 : Fin n := ⟨w, hwn⟩
        let u1 : Fin n := if u0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hne_u : u1 ≠ u0 := by
          intro h; have hv := congrArg Fin.val h; dsimp only [u1] at hv; split_ifs at hv <;> dsimp only at hv <;> omega
        rcases (hrow_tf u1).1 with ⟨b, hb⟩
        have ht := hle_w u1 b hb
        rw [show tab w u1 b = tab u0.val u1 b from rfl, htab_row u0 u1 b] at ht
        simp [Ne.symm hne_u] at ht
      · let v0 : Fin m := ⟨w - n, by omega⟩
        let v1 : Fin m := if v0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hne_v : v1 ≠ v0 := by
          intro h; have hv := congrArg Fin.val h; dsimp only [v1] at hv; split_ifs at hv <;> dsimp only at hv <;> omega
        rcases (hcol_tf v1).1 with ⟨a, ha⟩
        have ht := hle_w a v1 ha
        have hw_eq : w = n + v0.val := by dsimp only [v0]; omega
        rw [hw_eq, htab_col v0 a v1] at ht
        simp [Ne.symm hne_v] at ht
    rcases hgate_used i hi hne_out with ⟨j, hj, hij, hki_in_j⟩
    rcases hNF i hi with ⟨_, r1, r2, hinp_i, _, _, _⟩
    rcases hNF j hj with ⟨_, s1, s2, hinp_j, _, _, _⟩
    have hw_none : (PEqualNP.Outside.L_meta_171467.runElim K {w} C.gates i).wmap w = none := by
      rw [PEqualNP.Outside.L_meta_171467.runElim_wmap_stable K {w} C.gates 0 i (Nat.zero_le i) w (by omega)]
      simp [PEqualNP.Outside.L_meta_171467.runElim]
    have hdisj_i : (PEqualNP.Outside.L_meta_171467.runElim K {w} C.gates i).wmap r1 = none ∨
        (PEqualNP.Outside.L_meta_171467.runElim K {w} C.gates i).wmap r2 = none := by
      rw [hinp_i] at hwin; simp only [List.mem_cons, List.not_mem_nil, or_false] at hwin
      rcases hwin with rfl | rfl; exact Or.inl hw_none; exact Or.inr hw_none
    have hi_elim : i ∈ (PEqualNP.Outside.L_meta_171467.runElim K {w} C.gates C.gates.length).elim :=
      PEqualNP.Outside.L_meta_171467.runElim_elim_mono K {w} C.gates (i + 1) C.gates.length hi
        (PEqualNP.Outside.L_meta_171467.runElim_mem_elim_of_none K {w} C.gates i hi r1 r2 hinp_i hdisj_i)
    have hki_none : (PEqualNP.Outside.L_meta_171467.runElim K {w} C.gates j).wmap (K + i) = none := by
      rw [PEqualNP.Outside.L_meta_171467.runElim_wmap_stable K {w} C.gates (i + 1) j (by omega) (K + i) (by omega)]
      exact PEqualNP.Outside.L_meta_171467.runElim_and_none K {w} C.gates i hi hop_and r1 r2 hinp_i hdisj_i
    have hdisj_j : (PEqualNP.Outside.L_meta_171467.runElim K {w} C.gates j).wmap s1 = none ∨
        (PEqualNP.Outside.L_meta_171467.runElim K {w} C.gates j).wmap s2 = none := by
      rw [hinp_j] at hki_in_j; simp only [List.mem_cons, List.not_mem_nil, or_false] at hki_in_j
      rcases hki_in_j with rfl | rfl; exact Or.inl hki_none; exact Or.inr hki_none
    have hj_elim : j ∈ (PEqualNP.Outside.L_meta_171467.runElim K {w} C.gates C.gates.length).elim :=
      PEqualNP.Outside.L_meta_171467.runElim_elim_mono K {w} C.gates (j + 1) C.gates.length hj
        (PEqualNP.Outside.L_meta_171467.runElim_mem_elim_of_none K {w} C.gates j hj s1 s2 hinp_j hdisj_j)
    have hge2 : 2 ≤ (PEqualNP.Outside.L_meta_171467.runElim K {w} C.gates C.gates.length).elim.card := by
      calc 2 = ({i, j} : Finset ℕ).card := (Finset.card_pair (by omega)).symm
        _ ≤ _ := Finset.card_le_card (by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl; exact hi_elim; exact hj_elim)
    exact hfinish_one w hw hge2
  have hinput_or : ∀ w < K, ∀ i (hi : i < C.gates.length), w ∈ C.gates[i].inputs → C.gates[i].op = GateOp.or := by
    intro w hw i hi hwin
    rcases hNF i hi with ⟨hop, _⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with h | h
    · exfalso; exact hcase2 ⟨w, hw, i, hi, hwin, h⟩
    · exact h
  have hinput_uniq_reader : ∀ w < K, ∀ i j (hi : i < C.gates.length) (hj : j < C.gates.length),
      w ∈ C.gates[i].inputs → w ∈ C.gates[j].inputs → i = j := by
    intro w hw i j hi hj h1 h2
    rcases Finset.card_eq_one.mp (hdeg1 w hw) with ⟨i0, hi0⟩
    have hm1 : i ∈ ({i0} : Finset ℕ) := by rw [← hi0]; exact (hmem_readers w i).mpr ⟨hi, h1⟩
    have hm2 : j ∈ ({i0} : Finset ℕ) := by rw [← hi0]; exact (hmem_readers w j).mpr ⟨hj, h2⟩
    simp only [Finset.mem_singleton] at hm1 hm2
    omega
  have hex_k : ∃ k : ℕ, k < C.gates.length ∧
      (C.gates[k]?.map Gate.op = some GateOp.and ∨ 2 ≤ (readers (K + k)).card ∨ K + k = C.output) :=
    ⟨C.output - K, by omega, Or.inr (Or.inr (by omega))⟩
  let k := Nat.find hex_k
  rcases Nat.find_spec hex_k with ⟨hk_lt, hk_prop⟩
  have hlt_k_props : ∀ i < k, ∃ hi : i < C.gates.length,
      C.gates[i].op = GateOp.or ∧ (readers (K + i)).card = 1 ∧ K + i ≠ C.output := by
    intro i hik
    have hi : i < C.gates.length := by omega
    have hnot : ¬ (C.gates[i]?.map Gate.op = some GateOp.and ∨ 2 ≤ (readers (K + i)).card ∨ K + i = C.output) := by
      intro h; exact Nat.find_min hex_k hik ⟨hi, h⟩
    have hnot_and : C.gates[i].op ≠ GateOp.and := by
      intro h; apply hnot; left; rw [List.getElem?_eq_getElem hi]; simp [h]
    have hor : C.gates[i].op = GateOp.or := by
      rcases (hNF i hi).1 with h | h; exact absurd h hnot_and; exact h
    have hne_out : K + i ≠ C.output := fun h => hnot (Or.inr (Or.inr h))
    have hpos : 1 ≤ (readers (K + i)).card := by
      rcases hgate_used i hi hne_out.symm with ⟨j, hj, _, hmem⟩
      exact Finset.card_pos.mpr ⟨j, (hmem_readers (K + i) j).mpr ⟨hj, hmem⟩⟩
    exact ⟨hi, hor, by omega, hne_out⟩
  have hgate_uniq_reader : ∀ i < k, ∀ j1 j2 (hj1 : j1 < C.gates.length) (hj2 : j2 < C.gates.length),
      K + i ∈ C.gates[j1].inputs → K + i ∈ C.gates[j2].inputs → j1 = j2 := by
    intro i hik j1 j2 hj1 hj2 h1 h2
    rcases hlt_k_props i hik with ⟨_, _, hcard1, _⟩
    rcases Finset.card_eq_one.mp hcard1 with ⟨j0, hj0⟩
    have hm1 : j1 ∈ ({j0} : Finset ℕ) := by rw [← hj0]; exact (hmem_readers (K + i) j1).mpr ⟨hj1, h1⟩
    have hm2 : j2 ∈ ({j0} : Finset ℕ) := by rw [← hj0]; exact (hmem_readers (K + i) j2).mpr ⟨hj2, h2⟩
    simp only [Finset.mem_singleton] at hm1 hm2
    omega
  have hno_twin_rows : ∀ (t : ℕ) (ht : t < C.gates.length) (B : Finset ℕ) (u1 u2 : Fin n),
      u1 ≠ u2 → K + t ∉ B → C.output ∉ B →
      (∀ w < K, w ∉ B → w ≠ u1.val ∧ w ≠ u2.val) →
      (∀ i (hi : i < C.gates.length), K + i ∉ B → i ≠ t → ∀ r ∈ C.gates[i].inputs, r ∉ B) →
      (∀ b : Fin m, (C.wires (oneEach u1 b)).getD (K + t) false = (C.wires (oneEach u2 b)).getD (K + t) false) →
      False := by
    intro t ht B u1 u2 hne htB houtB hB_u hB_g ht_eq
    rcases hrow_twin u1 u2 hne with ⟨b, hne_ab⟩
    have h1 := PEqualNP.Outside.L_meta_171467.cone_isolated_eq K C hback (oneEach u1 b) (oneEach u2 b)
      (PEqualNP.Outside.L_meta_171467.oneEach_len u1 b) (PEqualNP.Outside.L_meta_171467.oneEach_len u2 b)
      B t
      (fun w hw hwB => by
        rcases hB_u w hw hwB with ⟨h1, h2⟩
        by_cases hwn : w < n
        · rw [PEqualNP.Outside.L_meta_171467.oneEach_getD_left u1 ⟨w, hwn⟩ b,
              PEqualNP.Outside.L_meta_171467.oneEach_getD_left u2 ⟨w, hwn⟩ b]
          have ha1 : (⟨w, hwn⟩ : Fin n) ≠ u1 := fun h => h1 (congrArg Fin.val h)
          have ha2 : (⟨w, hwn⟩ : Fin n) ≠ u2 := fun h => h2 (congrArg Fin.val h)
          simp [ha1, ha2]
        · have hw_eq : w = n + (w - n) := by omega
          rw [hw_eq, PEqualNP.Outside.L_meta_171467.oneEach_getD_right (b := ⟨w - n, by omega⟩),
              PEqualNP.Outside.L_meta_171467.oneEach_getD_right (b := ⟨w - n, by omega⟩)])
      (ht_eq b) hB_g C.output hout_lt houtB
    have h2 : C.eval (oneEach u1 b) = C.eval (oneEach u2 b) := h1
    rw [hCrep u1 b, hCrep u2 b] at h2
    exact hne_ab h2
  have hno_twin_cols : ∀ (t : ℕ) (ht : t < C.gates.length) (B : Finset ℕ) (v1 v2 : Fin m),
      v1 ≠ v2 → K + t ∉ B → C.output ∉ B →
      (∀ w < K, w ∉ B → w ≠ n + v1.val ∧ w ≠ n + v2.val) →
      (∀ i (hi : i < C.gates.length), K + i ∉ B → i ≠ t → ∀ r ∈ C.gates[i].inputs, r ∉ B) →
      (∀ a : Fin n, (C.wires (oneEach a v1)).getD (K + t) false = (C.wires (oneEach a v2)).getD (K + t) false) →
      False := by
    intro t ht B v1 v2 hne htB houtB hB_v hB_g ht_eq
    rcases hcol_twin v1 v2 hne with ⟨a, hne_ab⟩
    have h1 := PEqualNP.Outside.L_meta_171467.cone_isolated_eq K C hback (oneEach a v1) (oneEach a v2)
      (PEqualNP.Outside.L_meta_171467.oneEach_len a v1) (PEqualNP.Outside.L_meta_171467.oneEach_len a v2)
      B t
      (fun w hw hwB => by
        rcases hB_v w hw hwB with ⟨h1, h2⟩
        by_cases hwn : w < n
        · rw [PEqualNP.Outside.L_meta_171467.oneEach_getD_left a ⟨w, hwn⟩ v1,
              PEqualNP.Outside.L_meta_171467.oneEach_getD_left a ⟨w, hwn⟩ v2]
        · have hw_eq : w = n + (w - n) := by omega
          rw [hw_eq, PEqualNP.Outside.L_meta_171467.oneEach_getD_right (b := ⟨w - n, by omega⟩),
              PEqualNP.Outside.L_meta_171467.oneEach_getD_right (b := ⟨w - n, by omega⟩)]
          have hb1 : (⟨w - n, by omega⟩ : Fin m) ≠ v1 := fun h => h1 (by have := congrArg Fin.val h; dsimp only at this; omega)
          have hb2 : (⟨w - n, by omega⟩ : Fin m) ≠ v2 := fun h => h2 (by have := congrArg Fin.val h; dsimp only at this; omega)
          simp [hb1, hb2])
      (ht_eq a) hB_g C.output hout_lt houtB
    have h2 : C.eval (oneEach a v1) = C.eval (oneEach a v2) := h1
    rw [hCrep a v1, hCrep a v2] at h2
    exact hne_ab h2
  have hor_is_xy : ∀ t (ht : t ≤ k), (C.gates[t]'(by omega)).op = GateOp.or →
      (∀ i (hi : i < t), ∃ (u : Fin n) (v : Fin m),
        (C.gates[i]'(by omega)).inputs = [u.val, n + v.val] ∨
        (C.gates[i]'(by omega)).inputs = [n + v.val, u.val]) →
      ∃ (u : Fin n) (v : Fin m),
        (C.gates[t]'(by omega)).inputs = [u.val, n + v.val] ∨
        (C.gates[t]'(by omega)).inputs = [n + v.val, u.val] := by
    intro t ht_le hor_t hprev
    have ht : t < C.gates.length := by omega
    rcases hNF t ht with ⟨_, r1, r2, hinp_t, hr1, hr2, hne12⟩
    have hval_or_gate : ∀ (j : ℕ) (hj : j < t) (u : Fin n) (v : Fin m),
        ((C.gates[j]'(by omega)).inputs = [u.val, n + v.val] ∨
         (C.gates[j]'(by omega)).inputs = [n + v.val, u.val]) →
        ∀ a b, tab (K + j) a b = (decide (a = u) || decide (b = v)) := by
      intro j hj u v hjj a b
      have hgv := PEqualNP.Outside.L_meta_171467.wires_gate_val C (oneEach a b) j (by omega)
        (by rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; exact hback j (by omega))
      rw [PEqualNP.Outside.L_meta_171467.oneEach_len] at hgv
      have hor_j : (C.gates[j]'(by omega)).op = GateOp.or := (hlt_k_props j (by omega)).2.1
      change (C.wires (oneEach a b)).getD (K + j) false = _
      rw [hgv, hor_j]
      rcases hjj with h | h <;> rw [h]
      · simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
        have h1 := htab_row u a b; have h2 := htab_col v a b
        dsimp only [tab] at h1 h2; rw [h1, h2]
        simp [eq_comm]
      · simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false]
        have h1 := htab_row u a b; have h2 := htab_col v a b
        dsimp only [tab] at h1 h2; rw [h1, h2]
        simp [eq_comm, Bool.or_comm]
    have hval_t : ∀ a b, tab (K + t) a b = (tab r1 a b || tab r2 a b) := fun a b => by
      have hgv := PEqualNP.Outside.L_meta_171467.wires_gate_val C (oneEach a b) t ht
        (by rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; exact hback t ht)
      rw [PEqualNP.Outside.L_meta_171467.oneEach_len] at hgv
      change (C.wires (oneEach a b)).getD (K + t) false = _
      rw [hgv, hor_t, hinp_t]
      simp [GateOp.eval, tab]
    by_cases h1in : r1 < K
    · by_cases h2in : r2 < K
      · by_cases h1n : r1 < n
        · by_cases h2n : r2 < n
          · exfalso
            let u1 : Fin n := ⟨r1, h1n⟩
            let u2 : Fin n := ⟨r2, h2n⟩
            have hne_u : u1 ≠ u2 := fun h => hne12 (congrArg Fin.val h)
            apply hno_twin_rows t ht {r1, r2} u1 u2 hne_u
              (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
              (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
              (fun w _ hwB => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwB; exact hwB)
              (fun i hi _ hit r hr => by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => hit (hinput_uniq_reader r1 h1in i t hi ht (h ▸ hr) (by rw [hinp_t]; simp)),
                       fun h => hit (hinput_uniq_reader r2 h2in i t hi ht (h ▸ hr) (by rw [hinp_t]; simp))⟩)
            intro b
            change tab (K + t) u1 b = tab (K + t) u2 b
            rw [hval_t, hval_t]
            have hu11 := htab_row u1 u1 b; have hu12 := htab_row u1 u2 b
            have hu21 := htab_row u2 u1 b; have hu22 := htab_row u2 u2 b
            change (tab u1.val u1 b || tab u2.val u1 b) = (tab u1.val u2 b || tab u2.val u2 b)
            rw [hu11, hu12, hu21, hu22]; simp
          · exact ⟨⟨r1, h1n⟩, ⟨r2 - n, by omega⟩, Or.inl (by rw [hinp_t]; congr 1; simp; omega)⟩
        · by_cases h2n : r2 < n
          · exact ⟨⟨r2, h2n⟩, ⟨r1 - n, by omega⟩, Or.inr (by rw [hinp_t]; congr 1; simp; omega)⟩
          · exfalso
            let v1 : Fin m := ⟨r1 - n, by omega⟩
            let v2 : Fin m := ⟨r2 - n, by omega⟩
            have hr1_eq : r1 = n + v1.val := by dsimp only [v1]; omega
            have hr2_eq : r2 = n + v2.val := by dsimp only [v2]; omega
            have hne_v : v1 ≠ v2 := fun h => hne12 (by rw [hr1_eq, hr2_eq, congrArg Fin.val h])
            apply hno_twin_cols t ht {r1, r2} v1 v2 hne_v
              (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
              (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
              (fun w _ hwB => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwB; rw [← hr1_eq, ← hr2_eq]; exact hwB)
              (fun i hi _ hit r hr => by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => hit (hinput_uniq_reader r1 h1in i t hi ht (h ▸ hr) (by rw [hinp_t]; simp)),
                       fun h => hit (hinput_uniq_reader r2 h2in i t hi ht (h ▸ hr) (by rw [hinp_t]; simp))⟩)
            intro a
            change tab (K + t) a v1 = tab (K + t) a v2
            rw [hval_t, hval_t, hr1_eq, hr2_eq, htab_col v1 a v1, htab_col v2 a v1,
                htab_col v1 a v2, htab_col v2 a v2]; simp
      · exfalso
        let i2 := r2 - K
        have hi2 : i2 < t := by omega
        have hr2_eq : r2 = K + i2 := by omega
        rcases hprev i2 hi2 with ⟨u2, v2, hi2_inp⟩
        have hne_i2_out : C.output ≠ K + i2 := (hlt_k_props i2 (by omega)).2.2.2.symm
        have hu2_in_i2 : u2.val ∈ (C.gates[i2]'(by omega)).inputs := by rcases hi2_inp with h | h <;> rw [h] <;> simp
        have hv2_in_i2 : n + v2.val ∈ (C.gates[i2]'(by omega)).inputs := by rcases hi2_inp with h | h <;> rw [h] <;> simp
        by_cases h1n : r1 < n
        · let u1 : Fin n := ⟨r1, h1n⟩
          have hne_u : u1 ≠ u2 := by
            intro h; have h1 : r1 = u2.val := congrArg Fin.val h
            have heq_it : t = i2 := hinput_uniq_reader r1 h1in t i2 ht (by omega)
              (by rw [hinp_t]; simp) (h1.symm ▸ hu2_in_i2)
            omega
          apply hno_twin_rows t ht {r1, u2.val, K + i2} u1 u2 hne_u
            (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
            (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
            (fun w _ hwB => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwB
              exact ⟨hwB.1, hwB.2.1⟩)
            (fun i hi hiB hit r hr => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hiB ⊢
              refine ⟨fun h => hit (hinput_uniq_reader r1 h1in i t hi ht (h ▸ hr) (by rw [hinp_t]; simp)),
                      fun h => hiB.2.2 (by rw [hinput_uniq_reader u2.val (by omega) i i2 hi (by omega) (h ▸ hr) hu2_in_i2]),
                      fun h => hit (hgate_uniq_reader i2 (by omega) i t hi ht (h ▸ hr) (by rw [hinp_t, hr2_eq]; simp))⟩)
          intro b
          change tab (K + t) u1 b = tab (K + t) u2 b
          rw [hval_t, hval_t, hr2_eq, hval_or_gate i2 hi2 u2 v2 hi2_inp u1 b, hval_or_gate i2 hi2 u2 v2 hi2_inp u2 b]
          have h11 := htab_row u1 u1 b; have h12 := htab_row u1 u2 b
          change (tab u1.val u1 b || _) = (tab u1.val u2 b || _)
          rw [h11, h12]; simp
        · let v1 : Fin m := ⟨r1 - n, by omega⟩
          have hr1_eq : r1 = n + v1.val := by dsimp only [v1]; omega
          have hne_v : v1 ≠ v2 := by
            intro h; have h1 := congrArg Fin.val h
            have h1' : r1 = n + v2.val := by dsimp only [v1] at h1; omega
            have heq_it : t = i2 := hinput_uniq_reader r1 h1in t i2 ht (by omega)
              (by rw [hinp_t]; simp) (h1'.symm ▸ hv2_in_i2)
            omega
          apply hno_twin_cols t ht {r1, n + v2.val, K + i2} v1 v2 hne_v
            (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
            (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
            (fun w _ hwB => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwB
              rw [← hr1_eq]; exact ⟨hwB.1, hwB.2.1⟩)
            (fun i hi hiB hit r hr => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hiB ⊢
              refine ⟨fun h => hit (hinput_uniq_reader r1 h1in i t hi ht (h ▸ hr) (by rw [hinp_t]; simp)),
                      fun h => hiB.2.2 (by rw [hinput_uniq_reader (n + v2.val) (by omega) i i2 hi (by omega) (h ▸ hr) hv2_in_i2]),
                      fun h => hit (hgate_uniq_reader i2 (by omega) i t hi ht (h ▸ hr) (by rw [hinp_t, hr2_eq]; simp))⟩)
          intro a
          change tab (K + t) a v1 = tab (K + t) a v2
          rw [hval_t, hval_t, hr1_eq, hr2_eq, hval_or_gate i2 hi2 u2 v2 hi2_inp a v1,
              hval_or_gate i2 hi2 u2 v2 hi2_inp a v2, htab_col v1 a v1, htab_col v1 a v2]; simp
    · exfalso
      let i1 := r1 - K
      have hi1 : i1 < t := by omega
      have hr1_eq : r1 = K + i1 := by omega
      rcases hprev i1 hi1 with ⟨u1, v1, hi1_inp⟩
      have hne_i1_out : C.output ≠ K + i1 := (hlt_k_props i1 (by omega)).2.2.2.symm
      have hu1_in_i1 : u1.val ∈ (C.gates[i1]'(by omega)).inputs := by rcases hi1_inp with h | h <;> rw [h] <;> simp
      have hv1_in_i1 : n + v1.val ∈ (C.gates[i1]'(by omega)).inputs := by rcases hi1_inp with h | h <;> rw [h] <;> simp
      by_cases h2in : r2 < K
      · by_cases h2n : r2 < n
        · let u2 : Fin n := ⟨r2, h2n⟩
          have hne_u : u1 ≠ u2 := by
            intro h; have h1 : u1.val = r2 := congrArg Fin.val h
            have heq_it : t = i1 := hinput_uniq_reader r2 h2in t i1 ht (by omega)
              (by rw [hinp_t]; simp) (h1 ▸ hu1_in_i1)
            omega
          apply hno_twin_rows t ht {r2, u1.val, K + i1} u1 u2 hne_u
            (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
            (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
            (fun w _ hwB => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwB
              exact ⟨hwB.2.1, hwB.1⟩)
            (fun i hi hiB hit r hr => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hiB ⊢
              refine ⟨fun h => hit (hinput_uniq_reader r2 h2in i t hi ht (h ▸ hr) (by rw [hinp_t]; simp)),
                      fun h => hiB.2.2 (by rw [hinput_uniq_reader u1.val (by omega) i i1 hi (by omega) (h ▸ hr) hu1_in_i1]),
                      fun h => hit (hgate_uniq_reader i1 (by omega) i t hi ht (h ▸ hr) (by rw [hinp_t, hr1_eq]; simp))⟩)
          intro b
          change tab (K + t) u1 b = tab (K + t) u2 b
          rw [hval_t, hval_t, hr1_eq, hval_or_gate i1 hi1 u1 v1 hi1_inp u1 b, hval_or_gate i1 hi1 u1 v1 hi1_inp u2 b]
          have h21 := htab_row u2 u1 b; have h22 := htab_row u2 u2 b
          change (_ || tab u2.val u1 b) = (_ || tab u2.val u2 b)
          rw [h21, h22]; simp
        · let v2 : Fin m := ⟨r2 - n, by omega⟩
          have hr2_eq : r2 = n + v2.val := by dsimp only [v2]; omega
          have hne_v : v1 ≠ v2 := by
            intro h; have h1 := congrArg Fin.val h
            have h1' : n + v1.val = r2 := by dsimp only [v2] at h1; omega
            have heq_it : t = i1 := hinput_uniq_reader r2 h2in t i1 ht (by omega)
              (by rw [hinp_t]; simp) (h1' ▸ hv1_in_i1)
            omega
          apply hno_twin_cols t ht {r2, n + v1.val, K + i1} v1 v2 hne_v
            (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
            (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
            (fun w _ hwB => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwB
              rw [← hr2_eq]; exact ⟨hwB.2.1, hwB.1⟩)
            (fun i hi hiB hit r hr => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hiB ⊢
              refine ⟨fun h => hit (hinput_uniq_reader r2 h2in i t hi ht (h ▸ hr) (by rw [hinp_t]; simp)),
                      fun h => hiB.2.2 (by rw [hinput_uniq_reader (n + v1.val) (by omega) i i1 hi (by omega) (h ▸ hr) hv1_in_i1]),
                      fun h => hit (hgate_uniq_reader i1 (by omega) i t hi ht (h ▸ hr) (by rw [hinp_t, hr1_eq]; simp))⟩)
          intro a
          change tab (K + t) a v1 = tab (K + t) a v2
          rw [hval_t, hval_t, hr1_eq, hr2_eq, hval_or_gate i1 hi1 u1 v1 hi1_inp a v1,
              hval_or_gate i1 hi1 u1 v1 hi1_inp a v2, htab_col v2 a v1, htab_col v2 a v2]; simp
      · let i2 := r2 - K
        have hi2 : i2 < t := by omega
        have hr2_eq : r2 = K + i2 := by omega
        have hne_i12 : i1 ≠ i2 := by omega
        rcases hprev i2 hi2 with ⟨u2, v2, hi2_inp⟩
        have hne_i2_out : C.output ≠ K + i2 := (hlt_k_props i2 (by omega)).2.2.2.symm
        have hu2_in_i2 : u2.val ∈ (C.gates[i2]'(by omega)).inputs := by rcases hi2_inp with h | h <;> rw [h] <;> simp
        have hne_u : u1 ≠ u2 := by
          intro h
          have heq_12 : i1 = i2 := hinput_uniq_reader u1.val (by omega) i1 i2 (by omega) (by omega)
            hu1_in_i1 (by rw [h]; exact hu2_in_i2)
          exact hne_i12 heq_12
        apply hno_twin_rows t ht {u1.val, u2.val, K + i1, K + i2} u1 u2 hne_u
          (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
          (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
          (fun w _ hwB => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwB
            exact ⟨hwB.1, hwB.2.1⟩)
          (fun i hi hiB hit r hr => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hiB ⊢
            refine ⟨fun h => hiB.2.2.1 (by rw [hinput_uniq_reader u1.val (by omega) i i1 hi (by omega) (h ▸ hr) hu1_in_i1]),
                    fun h => hiB.2.2.2 (by rw [hinput_uniq_reader u2.val (by omega) i i2 hi (by omega) (h ▸ hr) hu2_in_i2]),
                    fun h => hit (hgate_uniq_reader i1 (by omega) i t hi ht (h ▸ hr) (by rw [hinp_t, hr1_eq]; simp)),
                    fun h => hit (hgate_uniq_reader i2 (by omega) i t hi ht (h ▸ hr) (by rw [hinp_t, hr2_eq]; simp))⟩)
        intro b
        change tab (K + t) u1 b = tab (K + t) u2 b
        rw [hval_t, hval_t, hr1_eq, hr2_eq,
            hval_or_gate i1 hi1 u1 v1 hi1_inp u1 b, hval_or_gate i2 hi2 u2 v2 hi2_inp u1 b,
            hval_or_gate i1 hi1 u1 v1 hi1_inp u2 b, hval_or_gate i2 hi2 u2 v2 hi2_inp u2 b]
        simp
  have hall_lt_k : ∀ i (hi : i < k), ∃ (u : Fin n) (v : Fin m),
      (C.gates[i]'(by omega)).inputs = [u.val, n + v.val] ∨
      (C.gates[i]'(by omega)).inputs = [n + v.val, u.val] := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
        intro hik
        exact hor_is_xy i (le_of_lt hik) (hlt_k_props i hik).2.1 (fun j hj => ih j hj (by omega))
  have hxy_false_cell : ∀ (t : ℕ) (ht : t < C.gates.length) (u : Fin n) (v : Fin m),
      C.gates[t].op = GateOp.or →
      (C.gates[t].inputs = [u.val, n + v.val] ∨ C.gates[t].inputs = [n + v.val, u.val]) →
      A u v = false := by
    intro t ht u v hor_t hinp_t
    by_contra hne_f
    have hAuv : A u v = true := by cases h : A u v; exact absurd h hne_f; rfl
    rcases (hrow_tf u).2 with ⟨b0, hb0⟩
    have hmono_uv : ∀ w < K + C.gates.length, w ≠ n + v.val →
        (C.wires (oneEach u v)).getD w false = true → (C.wires (oneEach u b0)).getD w false = true := by
      intro w
      induction w using Nat.strong_induction_on with
      | ind w ih =>
          intro hw hne_v htr
          by_cases hlt : w < K
          · rw [PEqualNP.Outside.L_meta_171467.wires_eq_foldl,
                PEqualNP.Outside.L_meta_171467.foldl_stepWire_getD_lt _ _ w (by rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; omega)] at htr ⊢
            by_cases hwn : w < n
            · rw [PEqualNP.Outside.L_meta_171467.oneEach_getD_left u ⟨w, hwn⟩ v] at htr
              rw [PEqualNP.Outside.L_meta_171467.oneEach_getD_left u ⟨w, hwn⟩ b0]
              exact htr
            · have hw_eq : w = n + (w - n) := by omega
              rw [hw_eq, PEqualNP.Outside.L_meta_171467.oneEach_getD_right (b := ⟨w - n, by omega⟩)] at htr
              simp only [decide_eq_true_eq] at htr
              exact absurd (by rw [hw_eq, ← congrArg Fin.val htr]) hne_v
          · let i := w - K
            have hi : i < C.gates.length := by omega
            have hwi : w = K + i := by omega
            rw [hwi] at htr ⊢
            by_cases hit : i = t
            · rw [hit]
              have hgv := PEqualNP.Outside.L_meta_171467.wires_gate_val C (oneEach u b0) t ht
                (by rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; exact hback t ht)
              rw [PEqualNP.Outside.L_meta_171467.oneEach_len] at hgv
              rw [hgv, hor_t]
              have hu_tr : (C.wires (oneEach u b0)).getD u.val false = true := by
                have := htab_row u u b0; dsimp only [tab] at this; rw [this]; simp
              rcases hinp_t with h | h <;> rw [h] <;>
                simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
                  id_eq, hu_tr, Bool.true_or, Bool.or_true]
            · have hgv1 := PEqualNP.Outside.L_meta_171467.wires_gate_val C (oneEach u v) i hi
                (by rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; exact hback i hi)
              have hgv2 := PEqualNP.Outside.L_meta_171467.wires_gate_val C (oneEach u b0) i hi
                (by rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; exact hback i hi)
              rw [PEqualNP.Outside.L_meta_171467.oneEach_len] at hgv1 hgv2
              rw [hgv1] at htr; rw [hgv2]
              have hv_not_in : n + v.val ∉ C.gates[i].inputs := fun hmem =>
                hit (hinput_uniq_reader (n + v.val) (by omega) i t hi ht hmem (by rcases hinp_t with h | h <;> rw [h] <;> simp))
              rcases (hNF i hi).1 with hop | hop
              · rw [hop] at htr ⊢
                simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at htr ⊢
                rintro _ ⟨r, hr, rfl⟩
                exact ih r (by have := hback i hi r hr; omega) (by have := hback i hi r hr; omega)
                  (fun heq => hv_not_in (heq ▸ hr)) (htr _ ⟨r, hr, rfl⟩)
              · rw [hop] at htr ⊢
                simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at htr ⊢
                rcases htr with ⟨_, ⟨r, hr, rfl⟩, hrt⟩
                exact ⟨_, ⟨r, hr, rfl⟩, ih r (by have := hback i hi r hr; omega) (by have := hback i hi r hr; omega)
                  (fun heq => hv_not_in (heq ▸ hr)) hrt⟩
    have htr_b0 : C.eval (oneEach u b0) = true :=
      hmono_uv C.output hout_lt (by omega) ((hCrep u v).trans hAuv)
    rw [hCrep u b0, hb0] at htr_b0; cases htr_b0
  right; right
  rcases (hNF k hk_lt).1 with hop_and | hop_or
  · rcases hNF k hk_lt with ⟨_, r1, r2, hinp_k, hr1, hr2, hne12⟩
    have hr1_ge : K ≤ r1 := by
      by_contra hlt
      have hor_k := hinput_or r1 (by omega) k hk_lt (by rw [hinp_k]; simp)
      rw [hop_and] at hor_k; cases hor_k
    have hr2_ge : K ≤ r2 := by
      by_contra hlt
      have hor_k := hinput_or r2 (by omega) k hk_lt (by rw [hinp_k]; simp)
      rw [hop_and] at hor_k; cases hor_k
    let i1 := r1 - K
    let i2 := r2 - K
    have hi1 : i1 < k := by omega
    have hi2 : i2 < k := by omega
    have hr1_eq : r1 = K + i1 := by omega
    have hr2_eq : r2 = K + i2 := by omega
    rcases hall_lt_k i1 hi1 with ⟨u1, v1, hi1_inp⟩
    rcases hall_lt_k i2 hi2 with ⟨u2, v2, hi2_inp⟩
    have hA_false : A u1 v1 = false :=
      hxy_false_cell i1 (by omega) u1 v1 (hlt_k_props i1 hi1).2.1 hi1_inp
    have hne_out_k : C.output ≠ K + k := by
      intro heq
      have hne_v : v1 ≠ v2 := by
        intro hv
        have heq12 : i1 = i2 := hinput_uniq_reader (n + v1.val) (by omega) i1 i2 (by omega) (by omega)
          (by rcases hi1_inp with h | h <;> rw [h] <;> simp)
          (by rw [hv]; rcases hi2_inp with h | h <;> rw [h] <;> simp)
        omega
      have hex_a3 : ∃ a3 : Fin n, a3 ≠ u1 ∧ a3 ≠ u2 := by
        have hlt_c : ({u1, u2} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          have := Finset.card_le_two (a := u1) (b := u2); omega
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt_c with ⟨a3, _, ha3⟩
        exact ⟨a3, fun h => ha3 (by simp [h]), fun h => ha3 (by simp [h])⟩
      rcases hex_a3 with ⟨a3, ha31, ha32⟩
      rcases (hrow_tf a3).1 with ⟨b3, hb3⟩
      have htr : tab (K + k) a3 b3 = true := by rw [← heq, htab_out]; exact hb3
      have hgv := PEqualNP.Outside.L_meta_171467.wires_gate_val C (oneEach a3 b3) k hk_lt
        (by rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; exact hback k hk_lt)
      rw [PEqualNP.Outside.L_meta_171467.oneEach_len] at hgv
      change (C.wires (oneEach a3 b3)).getD (K + k) false = true at htr
      rw [hgv, hop_and, hinp_k, hr1_eq, hr2_eq] at htr
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        id_eq, Bool.and_true, Bool.and_eq_true] at htr
      have hgv1 := PEqualNP.Outside.L_meta_171467.wires_gate_val C (oneEach a3 b3) i1 (by omega)
        (by rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; exact hback i1 (by omega))
      have hgv2 := PEqualNP.Outside.L_meta_171467.wires_gate_val C (oneEach a3 b3) i2 (by omega)
        (by rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; exact hback i2 (by omega))
      rw [PEqualNP.Outside.L_meta_171467.oneEach_len] at hgv1 hgv2
      have hb3_v1 : b3 = v1 := by
        have h1 := htr.1; rw [hgv1, (hlt_k_props i1 hi1).2.1] at h1
        have hrow1 := htab_row u1 a3 b3; have hcol1 := htab_col v1 a3 b3
        dsimp only [tab] at hrow1 hcol1
        rcases hi1_inp with h | h <;> rw [h] at h1 <;>
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
            id_eq, Bool.or_false, hrow1, hcol1, Bool.or_eq_true, decide_eq_true_eq] at h1
        · rcases h1 with h' | h'; exact absurd h'.symm ha31; exact h'.symm
        · rcases h1 with h' | h'; exact h'.symm; exact absurd h'.symm ha31
      have hb3_v2 : b3 = v2 := by
        have h2 := htr.2; rw [hgv2, (hlt_k_props i2 hi2).2.1] at h2
        have hrow2 := htab_row u2 a3 b3; have hcol2 := htab_col v2 a3 b3
        dsimp only [tab] at hrow2 hcol2
        rcases hi2_inp with h | h <;> rw [h] at h2 <;>
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
            id_eq, Bool.or_false, hrow2, hcol2, Bool.or_eq_true, decide_eq_true_eq] at h2
        · rcases h2 with h' | h'; exact absurd h'.symm ha32; exact h'.symm
        · rcases h2 with h' | h'; exact h'.symm; exact absurd h'.symm ha32
      exact hne_v (hb3_v1.symm.trans hb3_v2)
    rcases hgate_used k hk_lt hne_out_k with ⟨j, hj, hkj, hkk_in_j⟩
    rcases hNF j hj with ⟨_, s1, s2, hinp_j, _, _, _⟩
    let Z : Finset ℕ := {u1.val, n + v1.val}
    have hu1_none : (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates i1).wmap u1.val = none := by
      rw [PEqualNP.Outside.L_meta_171467.runElim_wmap_stable K Z C.gates 0 i1 (Nat.zero_le _) u1.val (by omega)]
      simp [PEqualNP.Outside.L_meta_171467.runElim, Z]
    have hv1_none : (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates i1).wmap (n + v1.val) = none := by
      rw [PEqualNP.Outside.L_meta_171467.runElim_wmap_stable K Z C.gates 0 i1 (Nat.zero_le _) (n + v1.val) (by omega)]
      simp [PEqualNP.Outside.L_meta_171467.runElim, Z]
    have hi1_elim : i1 ∈ (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates C.gates.length).elim := by
      apply PEqualNP.Outside.L_meta_171467.runElim_elim_mono K Z C.gates (i1 + 1) C.gates.length (by omega)
      rcases hi1_inp with h | h
      · exact PEqualNP.Outside.L_meta_171467.runElim_mem_elim_of_none K Z C.gates i1 (by omega) u1.val (n + v1.val) h (Or.inl hu1_none)
      · exact PEqualNP.Outside.L_meta_171467.runElim_mem_elim_of_none K Z C.gates i1 (by omega) (n + v1.val) u1.val h (Or.inl hv1_none)
    have hki1_none : (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates k).wmap (K + i1) = none := by
      rw [PEqualNP.Outside.L_meta_171467.runElim_wmap_stable K Z C.gates (i1 + 1) k (by omega) (K + i1) (by omega)]
      rcases hi1_inp with h | h
      · exact PEqualNP.Outside.L_meta_171467.runElim_or_both_none K Z C.gates i1 (by omega) (hlt_k_props i1 hi1).2.1 u1.val (n + v1.val) h hu1_none hv1_none
      · exact PEqualNP.Outside.L_meta_171467.runElim_or_both_none K Z C.gates i1 (by omega) (hlt_k_props i1 hi1).2.1 (n + v1.val) u1.val h hv1_none hu1_none
    have hk_elim : k ∈ (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates C.gates.length).elim := by
      apply PEqualNP.Outside.L_meta_171467.runElim_elim_mono K Z C.gates (k + 1) C.gates.length hk_lt
      exact PEqualNP.Outside.L_meta_171467.runElim_mem_elim_of_none K Z C.gates k hk_lt r1 r2 hinp_k
        (Or.inl (by rw [hr1_eq]; exact hki1_none))
    have hkk_none : (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates j).wmap (K + k) = none := by
      rw [PEqualNP.Outside.L_meta_171467.runElim_wmap_stable K Z C.gates (k + 1) j (by omega) (K + k) (by omega)]
      exact PEqualNP.Outside.L_meta_171467.runElim_and_none K Z C.gates k hk_lt hop_and r1 r2 hinp_k
        (Or.inl (by rw [hr1_eq]; exact hki1_none))
    have hj_elim : j ∈ (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates C.gates.length).elim := by
      apply PEqualNP.Outside.L_meta_171467.runElim_elim_mono K Z C.gates (j + 1) C.gates.length hj
      have hdisj : (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates j).wmap s1 = none ∨
          (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates j).wmap s2 = none := by
        rw [hinp_j] at hkk_in_j; simp only [List.mem_cons, List.not_mem_nil, or_false] at hkk_in_j
        rcases hkk_in_j with rfl | rfl; exact Or.inl hkk_none; exact Or.inr hkk_none
      exact PEqualNP.Outside.L_meta_171467.runElim_mem_elim_of_none K Z C.gates j hj s1 s2 hinp_j hdisj
    have hge3 : 3 ≤ (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates C.gates.length).elim.card := by
      have hcard3 : ({i1, k, j} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
      rw [← hcard3]
      apply Finset.card_le_card
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl; exact hi1_elim; exact hk_elim; exact hj_elim
    rcases hbuild_elim Z (fun a b => A a b && decide (a ≠ u1) && decide (b ≠ v1)) (hzero_both_eval u1 v1) with ⟨t, ht, hrt⟩
    exact ⟨u1, v1, t, hA_false, by omega, hrt⟩
  · rcases hor_is_xy k le_rfl hop_or hall_lt_k with ⟨u, v, hk_inp⟩
    have hA_false : A u v = false := hxy_false_cell k hk_lt u v hop_or hk_inp
    have hne_out_k : K + k ≠ C.output := by
      intro heq
      have hgv := PEqualNP.Outside.L_meta_171467.wires_gate_val C (oneEach u v) k hk_lt
        (by rw [PEqualNP.Outside.L_meta_171467.oneEach_len]; exact hback k hk_lt)
      rw [PEqualNP.Outside.L_meta_171467.oneEach_len] at hgv
      have hu_tr : (C.wires (oneEach u v)).getD u.val false = true := by
        have := htab_row u u v; dsimp only [tab] at this; rw [this]; simp
      have htr : tab (K + k) u v = true := by
        change (C.wires (oneEach u v)).getD (K + k) false = true
        rw [hgv, hop_or]
        rcases hk_inp with h | h <;> rw [h] <;>
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
            id_eq, hu_tr, Bool.true_or, Bool.or_true]
      rw [heq, htab_out, hA_false] at htr; cases htr
    have hdeg_ge2 : 2 ≤ (readers (K + k)).card := by
      rcases hk_prop with hand | hge2 | hout
      · rw [List.getElem?_eq_getElem hk_lt] at hand
        simp only [Option.map_some, Option.some.injEq] at hand
        rw [hop_or] at hand
        cases hand
      · exact hge2
      · exact absurd hout hne_out_k
    rcases Finset.one_lt_card.mp (by omega : 1 < (readers (K + k)).card) with ⟨j1, hj1, j2, hj2, hne12⟩
    rcases (hmem_readers (K + k) j1).mp hj1 with ⟨hj1_lt, hk_in_j1⟩
    rcases (hmem_readers (K + k) j2).mp hj2 with ⟨hj2_lt, hk_in_j2⟩
    have hkj1 : k < j1 := by have := hback j1 hj1_lt (K + k) hk_in_j1; omega
    have hkj2 : k < j2 := by have := hback j2 hj2_lt (K + k) hk_in_j2; omega
    let Z : Finset ℕ := {u.val, n + v.val}
    have hu_none : (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates k).wmap u.val = none := by
      rw [PEqualNP.Outside.L_meta_171467.runElim_wmap_stable K Z C.gates 0 k (Nat.zero_le _) u.val (by omega)]
      simp [PEqualNP.Outside.L_meta_171467.runElim, Z]
    have hv_none : (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates k).wmap (n + v.val) = none := by
      rw [PEqualNP.Outside.L_meta_171467.runElim_wmap_stable K Z C.gates 0 k (Nat.zero_le _) (n + v.val) (by omega)]
      simp [PEqualNP.Outside.L_meta_171467.runElim, Z]
    have hk_elim : k ∈ (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates C.gates.length).elim := by
      apply PEqualNP.Outside.L_meta_171467.runElim_elim_mono K Z C.gates (k + 1) C.gates.length hk_lt
      rcases hk_inp with h | h
      · exact PEqualNP.Outside.L_meta_171467.runElim_mem_elim_of_none K Z C.gates k hk_lt u.val (n + v.val) h (Or.inl hu_none)
      · exact PEqualNP.Outside.L_meta_171467.runElim_mem_elim_of_none K Z C.gates k hk_lt (n + v.val) u.val h (Or.inl hv_none)
    have hkk_none_k : (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates (k + 1)).wmap (K + k) = none := by
      rcases hk_inp with h | h
      · exact PEqualNP.Outside.L_meta_171467.runElim_or_both_none K Z C.gates k hk_lt hop_or u.val (n + v.val) h hu_none hv_none
      · exact PEqualNP.Outside.L_meta_171467.runElim_or_both_none K Z C.gates k hk_lt hop_or (n + v.val) u.val h hv_none hu_none
    have hj_elim_of : ∀ j (hj : j < C.gates.length), k < j → K + k ∈ C.gates[j].inputs →
        j ∈ (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates C.gates.length).elim := by
      intro j hj hkj hkin
      rcases hNF j hj with ⟨_, s1, s2, hinp_j, _, _, _⟩
      have hkn : (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates j).wmap (K + k) = none := by
        rw [PEqualNP.Outside.L_meta_171467.runElim_wmap_stable K Z C.gates (k + 1) j (by omega) (K + k) (by omega)]
        exact hkk_none_k
      have hdisj : (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates j).wmap s1 = none ∨
          (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates j).wmap s2 = none := by
        rw [hinp_j] at hkin; simp only [List.mem_cons, List.not_mem_nil, or_false] at hkin
        rcases hkin with rfl | rfl; exact Or.inl hkn; exact Or.inr hkn
      exact PEqualNP.Outside.L_meta_171467.runElim_elim_mono K Z C.gates (j + 1) C.gates.length hj
        (PEqualNP.Outside.L_meta_171467.runElim_mem_elim_of_none K Z C.gates j hj s1 s2 hinp_j hdisj)
    have hge3 : 3 ≤ (PEqualNP.Outside.L_meta_171467.runElim K Z C.gates C.gates.length).elim.card := by
      have hcard3 : ({k, j1, j2} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair hne12]
      rw [← hcard3]
      apply Finset.card_le_card
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hk_elim
      · exact hj_elim_of x hj1_lt hkj1 hk_in_j1
      · exact hj_elim_of x hj2_lt hkj2 hk_in_j2
    rcases hbuild_elim Z (fun a b => A a b && decide (a ≠ u) && decide (b ≠ v)) (hzero_both_eval u v) with ⟨t, ht, hrt⟩
    exact ⟨u, v, t, hA_false, by omega, hrt⟩


-- ============================================================================
-- Part 6: Bridging zeroed tables to smaller tables & base count bound (L-meta-171467)
-- ============================================================================

private lemma dropRow_rep {n m s : ℕ} (A : Fin (n + 1) → Fin m → Bool) (u : Fin (n + 1))
    (hrep : PEqualNP.Represents.RepSizeAtMost (fun a b => A a b && decide (a ≠ u)) s) :
    PEqualNP.Represents.RepSizeAtMost (fun (a : Fin n) (b : Fin m) => A (u.succAbove a) b) s := by
  rcases hrep with ⟨C, hCM, hCsz, hCrep⟩
  let cut := u.val
  let dead := (n + m) + C.gates.length
  let C' : Circuit :=
    { gates := C.gates.map fun g => { op := g.op, inputs := g.inputs.map (remapWire cut dead none) }
      output := remapWire cut dead none C.output }
  refine ⟨C', ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨g0, hg0, rfl⟩
    have h := hCM g0 hg0
    exact ⟨h.1, by simp [h.2]⟩
  · simpa [C', Circuit.size] using hCsz
  · intro a b
    let xs1 := oneEach (u.succAbove a) b
    let xs2 := oneEach a b
    have hlen1 : xs1.length = (n + 1) + m := oneEach_len (u.succAbove a) b
    have hlen2 : xs2.length = n + m := oneEach_len a b
    have hag0 : ∀ k < xs2.length, xs2.getD k false = xs1.getD (if k < cut then k else k + 1) false := by
      intro k hk
      rw [hlen2] at hk
      by_cases hkn : k < n
      · have h1 := oneEach_getD_left a ⟨k, hkn⟩ b
        change xs2.getD k false = decide (⟨k, hkn⟩ = a) at h1
        rw [h1]
        by_cases hkc : k < cut
        · rw [if_pos hkc]
          have h2 := oneEach_getD_left (u.succAbove a) ⟨k, by omega⟩ b
          change xs1.getD k false = decide (⟨k, by omega⟩ = u.succAbove a) at h2
          rw [h2, decide_eq_decide]
          by_cases hau : a.castSucc < u
          · rw [Fin.succAbove_of_castSucc_lt _ _ hau]
            constructor <;> intro h <;> ext <;> simpa using congrArg Fin.val h
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hau)]
            have hu_le : u.val ≤ a.val := not_lt.mp hau
            constructor <;> intro h
            · have hv := congrArg Fin.val h; simp at hv; omega
            · have hv := congrArg Fin.val h; simp [Fin.val_succ] at hv; omega
        · rw [if_neg hkc]
          have h2 := oneEach_getD_left (u.succAbove a) ⟨k + 1, by omega⟩ b
          change xs1.getD (k + 1) false = decide (⟨k + 1, by omega⟩ = u.succAbove a) at h2
          rw [h2, decide_eq_decide]
          by_cases hau : a.castSucc < u
          · rw [Fin.succAbove_of_castSucc_lt _ _ hau]
            have ha_lt : a.val < u.val := hau
            constructor <;> intro h
            · have hv := congrArg Fin.val h; simp at hv; omega
            · have hv := congrArg Fin.val h; simp at hv; omega
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hau)]
            constructor <;> intro h <;> ext
            · have hv := congrArg Fin.val h; simp [Fin.val_succ] at hv ⊢; omega
            · have hv := congrArg Fin.val h; simp [Fin.val_succ] at hv ⊢; omega
      · have hkc : ¬ k < cut := by omega
        rw [if_neg hkc]
        have hv : k - n < m := by omega
        have h1 := oneEach_getD_right a b ⟨k - n, hv⟩
        have hkeq : n + (k - n) = k := by omega
        rw [hkeq] at h1
        change xs2.getD k false = decide (⟨k - n, hv⟩ = b) at h1
        have h2 := oneEach_getD_right (u.succAbove a) b ⟨k - n, hv⟩
        have hkeq2 : (n + 1) + (k - n) = k + 1 := by omega
        rw [hkeq2] at h2
        change xs1.getD (k + 1) false = decide (⟨k - n, hv⟩ = b) at h2
        rw [h1, h2]
    have hcut_false : xs1.getD cut false = false := by
      have h2 := oneEach_getD_left (u.succAbove a) u b
      change xs1.getD u.val false = decide (u = u.succAbove a) at h2
      rw [h2, decide_eq_false_iff_not]
      intro h; exact Fin.succAbove_ne u a h.symm
    rcases redirect_suf_sim cut dead none (fun _ h => by cases h) C.gates xs1 xs2
        (by omega) (by omega) (by omega) hag0 (Or.inr hcut_false) with ⟨hlen_end, hag_end, _, _⟩
    have hws1 : C.wires xs1 = C.gates.foldl stepWire xs1 := wires_eq_foldl C xs1
    have hws2 : C'.wires xs2 = (C.gates.map fun g =>
        { op := g.op, inputs := g.inputs.map (remapWire cut dead none) }).foldl stepWire xs2 :=
      wires_eq_foldl C' xs2
    have heval : C'.eval xs2 = C.eval xs1 := by
      simp only [Circuit.eval, C', hws2, hws1]
      dsimp only [remapWire]
      have hlen_ws2 : ((C.gates.map fun g =>
          { op := g.op, inputs := g.inputs.map (remapWire cut dead none) }).foldl stepWire xs2).length = dead := by
        rw [foldl_stepWire_len, List.length_map, hlen2]
      by_cases h1 : C.output < cut
      · rw [if_pos h1, hag_end C.output (by omega), if_pos h1]
      · by_cases h2 : C.output = cut
        · rw [if_neg h1, if_pos h2, List.getD_eq_default _ _ (by omega)]
          have hcut_end : (C.gates.foldl stepWire xs1).getD cut false = xs1.getD cut false :=
            foldl_stepWire_getD_lt C.gates xs1 cut (by omega)
          rw [h2, hcut_end, hcut_false]
        · rw [if_neg h1, if_neg h2]
          by_cases hlt : C.output < dead + 1
          · rw [hag_end (C.output - 1) (by omega), if_neg (by omega)]; congr 1; omega
          · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    rw [heval, hCrep (u.succAbove a) b]
    have hne : u.succAbove a ≠ u := Fin.succAbove_ne u a
    simp [hne]

private lemma dropCol_rep {n m s : ℕ} (A : Fin n → Fin (m + 1) → Bool) (v : Fin (m + 1))
    (hrep : PEqualNP.Represents.RepSizeAtMost (fun a b => A a b && decide (b ≠ v)) s) :
    PEqualNP.Represents.RepSizeAtMost (fun (a : Fin n) (b : Fin m) => A a (v.succAbove b)) s := by
  rcases hrep with ⟨C, hCM, hCsz, hCrep⟩
  let cut := n + v.val
  let dead := (n + m) + C.gates.length
  let C' : Circuit :=
    { gates := C.gates.map fun g => { op := g.op, inputs := g.inputs.map (remapWire cut dead none) }
      output := remapWire cut dead none C.output }
  refine ⟨C', ?_, ?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨g0, hg0, rfl⟩
    have h := hCM g0 hg0
    exact ⟨h.1, by simp [h.2]⟩
  · simpa [C', Circuit.size] using hCsz
  · intro a b
    let xs1 := oneEach a (v.succAbove b)
    let xs2 := oneEach a b
    have hlen1 : xs1.length = n + (m + 1) := oneEach_len a (v.succAbove b)
    have hlen2 : xs2.length = n + m := oneEach_len a b
    have hag0 : ∀ k < xs2.length, xs2.getD k false = xs1.getD (if k < cut then k else k + 1) false := by
      intro k hk
      rw [hlen2] at hk
      by_cases hkn : k < n
      · have hkc : k < cut := by omega
        rw [if_pos hkc]
        have h1 := oneEach_getD_left a ⟨k, hkn⟩ b
        have h2 := oneEach_getD_left a ⟨k, hkn⟩ (v.succAbove b)
        change xs2.getD k false = decide (⟨k, hkn⟩ = a) at h1
        change xs1.getD k false = decide (⟨k, hkn⟩ = a) at h2
        rw [h1, h2]
      · have hj : k - n < m := by omega
        have h1 := oneEach_getD_right a b ⟨k - n, hj⟩
        have hkeq : n + (k - n) = k := by omega
        rw [hkeq] at h1
        change xs2.getD k false = decide (⟨k - n, hj⟩ = b) at h1
        rw [h1]
        by_cases hkc : k < cut
        · rw [if_pos hkc]
          have h2 := oneEach_getD_right a (v.succAbove b) ⟨k - n, by omega⟩
          rw [hkeq] at h2
          change xs1.getD k false = decide (⟨k - n, by omega⟩ = v.succAbove b) at h2
          rw [h2, decide_eq_decide]
          by_cases hbv : b.castSucc < v
          · rw [Fin.succAbove_of_castSucc_lt _ _ hbv]
            constructor <;> intro h <;> ext <;> simpa using congrArg Fin.val h
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hbv)]
            have hv_le : v.val ≤ b.val := not_lt.mp hbv
            constructor <;> intro h
            · have hv' := congrArg Fin.val h; simp at hv'; omega
            · have hv' := congrArg Fin.val h; simp [Fin.val_succ] at hv'; omega
        · rw [if_neg hkc]
          have h2 := oneEach_getD_right a (v.succAbove b) ⟨k - n + 1, by omega⟩
          have hkeq2 : n + (k - n + 1) = k + 1 := by omega
          rw [hkeq2] at h2
          change xs1.getD (k + 1) false = decide (⟨k - n + 1, by omega⟩ = v.succAbove b) at h2
          rw [h2, decide_eq_decide]
          by_cases hbv : b.castSucc < v
          · rw [Fin.succAbove_of_castSucc_lt _ _ hbv]
            have hb_lt : b.val < v.val := hbv
            constructor <;> intro h
            · have hv' := congrArg Fin.val h; simp at hv'; omega
            · have hv' := congrArg Fin.val h; simp at hv'; omega
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hbv)]
            constructor <;> intro h <;> ext
            · have hv' := congrArg Fin.val h; simp [Fin.val_succ] at hv' ⊢; omega
            · have hv' := congrArg Fin.val h; simp [Fin.val_succ] at hv' ⊢; omega
    have hcut_false : xs1.getD cut false = false := by
      have h2 := oneEach_getD_right a (v.succAbove b) v
      change xs1.getD (n + v.val) false = decide (v = v.succAbove b) at h2
      rw [h2, decide_eq_false_iff_not]
      intro h; exact Fin.succAbove_ne v b h.symm
    rcases redirect_suf_sim cut dead none (fun _ h => by cases h) C.gates xs1 xs2
        (by omega) (by omega) (by omega) hag0 (Or.inr hcut_false) with ⟨hlen_end, hag_end, _, _⟩
    have hws1 : C.wires xs1 = C.gates.foldl stepWire xs1 := wires_eq_foldl C xs1
    have hws2 : C'.wires xs2 = (C.gates.map fun g =>
        { op := g.op, inputs := g.inputs.map (remapWire cut dead none) }).foldl stepWire xs2 :=
      wires_eq_foldl C' xs2
    have heval : C'.eval xs2 = C.eval xs1 := by
      simp only [Circuit.eval, C', hws2, hws1]
      dsimp only [remapWire]
      have hlen_ws2 : ((C.gates.map fun g =>
          { op := g.op, inputs := g.inputs.map (remapWire cut dead none) }).foldl stepWire xs2).length = dead := by
        rw [foldl_stepWire_len, List.length_map, hlen2]
      by_cases h1 : C.output < cut
      · rw [if_pos h1, hag_end C.output (by omega), if_pos h1]
      · by_cases h2 : C.output = cut
        · rw [if_neg h1, if_pos h2, List.getD_eq_default _ _ (by omega)]
          have hcut_end : (C.gates.foldl stepWire xs1).getD cut false = xs1.getD cut false :=
            foldl_stepWire_getD_lt C.gates xs1 cut (by omega)
          rw [h2, hcut_end, hcut_false]
        · rw [if_neg h1, if_neg h2]
          by_cases hlt : C.output < dead + 1
          · rw [hag_end (C.output - 1) (by omega), if_neg (by omega)]; congr 1; omega
          · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    rw [heval, hCrep a (v.succAbove b)]
    have hne : v.succAbove b ≠ v := Fin.succAbove_ne v b
    simp [hne]

private lemma foldl_unused_wire (gs : List Gate) (w : ℕ) (hnu : ∀ g ∈ gs, w ∉ g.inputs) :
    ∀ (xs ys : List Bool), xs.length = ys.length →
      (∀ k, k ≠ w → xs.getD k false = ys.getD k false) →
      ∀ k, k ≠ w → (gs.foldl stepWire xs).getD k false = (gs.foldl stepWire ys).getD k false := by
  induction gs with
  | nil => intro xs ys _ hag k hk; exact hag k hk
  | cons g gs ih =>
      intro xs ys hlen hag k hk
      simp only [List.foldl_cons]
      have hg_nu : w ∉ g.inputs := hnu g (List.mem_cons_self ..)
      have hbit : g.op.eval (g.inputs.map fun idx => xs.getD idx false) =
          g.op.eval (g.inputs.map fun idx => ys.getD idx false) := by
        congr 1
        apply List.map_congr_left
        intro r hr
        exact hag r (fun h => hg_nu (h ▸ hr))
      apply ih (fun g0 hg0 => hnu g0 (List.mem_cons_of_mem _ hg0))
        (stepWire xs g) (stepWire ys g) (by simp [stepWire, hlen])
      · intro j hj
        by_cases hlt : j < xs.length
        · simp only [stepWire]
          rw [getD_append_left xs _ j hlt, getD_append_left ys _ j (by omega)]
          exact hag j hj
        · by_cases heq : j = xs.length
          · subst heq
            simp only [stepWire]
            rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
            rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_append_right (by omega)]
            simp only [Nat.sub_self, hlen, List.getElem_cons_zero]
            exact hbit
          · rw [List.getD_eq_default _ _ (by simp [stepWire]; omega),
                List.getD_eq_default _ _ (by simp [stepWire, hlen]; omega)]
      · exact hk

private lemma flatMap_inputs_le {gs : List Gate} (hM : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    (gs.flatMap Gate.inputs).length ≤ 2 * gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hM g (List.mem_cons_self ..)
      have h2 := ih (fun g0 hg0 => hM g0 (List.mem_cons_of_mem _ hg0))
      omega

private lemma base_bound {n m s : ℕ} (A : Fin n → Fin m → Bool) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hrow : ∀ a : Fin n, (∃ b : Fin m, A a b = true) ∧ (∃ b : Fin m, A a b = false))
    (hcol : ∀ b : Fin m, (∃ a : Fin n, A a b = true) ∧ (∃ a : Fin n, A a b = false))
    (hrep : PEqualNP.Represents.RepSizeAtMost A s) :
    n + m ≤ s + 1 := by
  classical
  let P : ℕ → Prop := fun k => ∃ C : Circuit, Monotone2 C ∧ C.size = k ∧ Represents A C
  have hex : ∃ k, P k := by
    rcases hrep with ⟨C, hM, _, hR⟩
    exact ⟨C.size, C, hM, rfl, hR⟩
  let s0 := Nat.find hex
  have hspec : P s0 := Nat.find_spec hex
  rcases hspec with ⟨C, hCM, hCsz, hCrep⟩
  have hs0_le : s0 ≤ s := by
    rcases hrep with ⟨C0, hM0, hsz0, hR0⟩
    exact le_trans (Nat.find_min' hex ⟨C0, hM0, rfl, hR0⟩) hsz0
  have hCmin : ∀ D : Circuit, Monotone2 D → Represents A D → C.size ≤ D.size := by
    intro D hDM hDR
    rw [hCsz]
    exact Nat.find_min' hex ⟨D, hDM, rfl, hDR⟩
  let K := n + m
  have hC_out_lt : C.output < K + C.gates.length := by
    by_contra hge
    have a0 : Fin n := ⟨0, by omega⟩
    rcases (hrow a0).1 with ⟨b0, htr⟩
    have hlen : (C.wires (oneEach a0 b0)).length = K + C.gates.length := by
      rw [wires_eq_foldl, foldl_stepWire_len, oneEach_len]
    have hev : C.eval (oneEach a0 b0) = false := by
      simp only [Circuit.eval]
      exact List.getD_eq_default _ _ (by omega)
    rw [hCrep a0 b0, htr] at hev; cases hev
  have hC_out_ge : K ≤ C.output := by
    by_contra hlt
    by_cases hn_lt : C.output < n
    · let a0 : Fin n := ⟨C.output, hn_lt⟩
      rcases (hrow a0).2 with ⟨b0, hfa⟩
      have hev : C.eval (oneEach a0 b0) = true := by
        simp only [Circuit.eval, wires_eq_foldl]
        rw [foldl_stepWire_getD_lt C.gates (oneEach a0 b0) a0.val (by rw [oneEach_len]; omega)]
        rw [oneEach_getD_left a0 a0 b0]; simp
      rw [hCrep a0 b0, hfa] at hev; cases hev
    · let b0 : Fin m := ⟨C.output - n, by omega⟩
      rcases (hcol b0).2 with ⟨a0, hfa⟩
      have hev : C.eval (oneEach a0 b0) = true := by
        simp only [Circuit.eval, wires_eq_foldl]
        have hce : C.output = n + b0.val := by simp [b0]; omega
        rw [hce, foldl_stepWire_getD_lt C.gates (oneEach a0 b0) (n + b0.val) (by rw [oneEach_len]; omega)]
        rw [oneEach_getD_right a0 b0 b0]; simp
      rw [hCrep a0 b0, hfa] at hev; cases hev
  have hgate_used : ∀ i (hi : i < C.gates.length), C.output ≠ K + i →
      ∃ g ∈ C.gates, K + i ∈ g.inputs := by
    intro i hi hne_out
    by_contra hunused
    have hdrop : ∀ g ∈ C.gates.drop (i + 1), K + i ∉ g.inputs := fun g hg hmem =>
      hunused ⟨g, List.mem_of_mem_drop hg, hmem⟩
    let D := redirectCircuit K C i none
    have hDM : Monotone2 D := redirectCircuit_mono K C hCM i none
    have hDrep : Represents A D := fun a b => by
      rw [redirectCircuit_eval K C i hi none (fun _ h => by cases h)
            (oneEach a b) (oneEach_len a b) (Or.inl ⟨hne_out, hdrop⟩)]
      exact hCrep a b
    have hle := hCmin D hDM hDrep
    have hsz := redirectCircuit_size K C i hi none
    dsimp only [D] at hle; simp only [Circuit.size] at hle hsz; omega
  have hinput_used : ∀ w < K, ∃ g ∈ C.gates, w ∈ g.inputs := by
    intro w hw
    by_contra hunused
    have hnu : ∀ g ∈ C.gates, w ∉ g.inputs := fun g hg hmem => hunused ⟨g, hg, hmem⟩
    have hM_op : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := fun g hg => (hCM g hg).1
    by_cases hwn : w < n
    · let u : Fin n := ⟨w, hwn⟩
      rcases (hrow u).1 with ⟨b0, htr⟩
      rcases (hcol b0).2 with ⟨a0, hfa⟩
      let xs := oneEach u b0
      let ys := zeroList {u.val} xs
      have heq_ev : C.eval ys = C.eval xs := by
        simp only [Circuit.eval, wires_eq_foldl]
        exact (foldl_unused_wire C.gates u.val hnu xs ys (by simp [ys, zeroList_len])
          (fun k hk => by
            by_cases hkl : k < xs.length
            · rw [zeroList_getD {u.val} xs k hkl]; simp [hk]
            · rw [List.getD_eq_default _ _ (by omega),
                  List.getD_eq_default _ _ (by simp [ys, zeroList_len]; omega)])
          C.output (by omega)).symm
      have hy_tr : C.eval ys = true := by rw [heq_ev, hCrep u b0, htr]
      have hle_in : ∀ k, ys.getD k false = true → (oneEach a0 b0).getD k false = true := by
        intro k hk
        by_cases hkl : k < xs.length
        · rw [zeroList_getD {u.val} xs k hkl] at hk
          by_cases hku : k = u.val
          · simp [hku] at hk
          · simp only [Finset.mem_singleton, hku, ↓reduceIte] at hk
            rw [oneEach_len] at hkl
            by_cases hkn : k < n
            · have := oneEach_getD_left u ⟨k, hkn⟩ b0
              change xs.getD k false = decide (⟨k, hkn⟩ = u) at this
              rw [this, decide_eq_true_eq] at hk
              exact absurd (congrArg Fin.val hk) hku
            · have hv : k - n < m := by omega
              have h1 := oneEach_getD_right u b0 ⟨k - n, hv⟩
              have hkeq : n + (k - n) = k := by omega
              rw [hkeq] at h1
              change xs.getD k false = decide (⟨k - n, hv⟩ = b0) at h1
              have h2 := oneEach_getD_right a0 b0 ⟨k - n, hv⟩
              rw [hkeq] at h2
              rw [h2, ← h1]; exact hk
        · rw [List.getD_eq_default _ _ (by simp [ys, zeroList_len]; omega)] at hk; cases hk
      have ha_tr : C.eval (oneEach a0 b0) = true :=
        eval_mono_aux C.gates hM_op ys (oneEach a0 b0)
          (by simp [ys, xs, zeroList_len, oneEach_len]) hle_in C.output hy_tr
      rw [hCrep a0 b0, hfa] at ha_tr; cases ha_tr
    · let v : Fin m := ⟨w - n, by omega⟩
      have hwv : w = n + v.val := by simp [v]; omega
      rcases (hcol v).1 with ⟨a0, htr⟩
      rcases (hrow a0).2 with ⟨b0, hfa⟩
      let xs := oneEach a0 v
      let ys := zeroList {n + v.val} xs
      have heq_ev : C.eval ys = C.eval xs := by
        simp only [Circuit.eval, wires_eq_foldl]
        exact (foldl_unused_wire C.gates (n + v.val) (hwv ▸ hnu) xs ys (by simp [ys, zeroList_len])
          (fun k hk => by
            by_cases hkl : k < xs.length
            · rw [zeroList_getD {n + v.val} xs k hkl]; simp [hk]
            · rw [List.getD_eq_default _ _ (by omega),
                  List.getD_eq_default _ _ (by simp [ys, zeroList_len]; omega)])
          C.output (by omega)).symm
      have hy_tr : C.eval ys = true := by rw [heq_ev, hCrep a0 v, htr]
      have hle_in : ∀ k, ys.getD k false = true → (oneEach a0 b0).getD k false = true := by
        intro k hk
        by_cases hkl : k < xs.length
        · rw [zeroList_getD {n + v.val} xs k hkl] at hk
          by_cases hkv : k = n + v.val
          · simp [hkv] at hk
          · simp only [Finset.mem_singleton, hkv, ↓reduceIte] at hk
            rw [oneEach_len] at hkl
            by_cases hkn : k < n
            · have h1 := oneEach_getD_left a0 ⟨k, hkn⟩ v
              have h2 := oneEach_getD_left a0 ⟨k, hkn⟩ b0
              change xs.getD k false = decide (⟨k, hkn⟩ = a0) at h1
              rw [h2, ← h1]; exact hk
            · have hv' : k - n < m := by omega
              have h1 := oneEach_getD_right a0 v ⟨k - n, hv'⟩
              have hkeq : n + (k - n) = k := by omega
              rw [hkeq] at h1
              change xs.getD k false = decide (⟨k - n, hv'⟩ = v) at h1
              rw [h1, decide_eq_true_eq] at hk
              have : k - n = v.val := congrArg Fin.val hk
              omega
        · rw [List.getD_eq_default _ _ (by simp [ys, zeroList_len]; omega)] at hk; cases hk
      have hb_tr : C.eval (oneEach a0 b0) = true :=
        eval_mono_aux C.gates hM_op ys (oneEach a0 b0)
          (by simp [ys, xs, zeroList_len, oneEach_len]) hle_in C.output hy_tr
      rw [hCrep a0 b0, hfa] at hb_tr; cases hb_tr
  let S : Finset ℕ := (Finset.range (K + C.gates.length)).erase C.output
  have hS_sub : S ⊆ (C.gates.flatMap Gate.inputs).toFinset := by
    intro w hw
    rw [Finset.mem_erase, Finset.mem_range] at hw
    rw [List.mem_toFinset, List.mem_flatMap]
    by_cases hwk : w < K
    · exact hinput_used w hwk
    · have hi : w - K < C.gates.length := by omega
      have hweq : K + (w - K) = w := by omega
      rcases hgate_used (w - K) hi (by omega) with ⟨g, hg, hmem⟩
      exact ⟨g, hg, hweq ▸ hmem⟩
  have hS_card : S.card = K + C.gates.length - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hC_out_lt), Finset.card_range]
  have hcard_le1 : S.card ≤ (C.gates.flatMap Gate.inputs).length :=
    (Finset.card_le_card hS_sub).trans (List.toFinset_card_le _)
  have hcard_le2 : (C.gates.flatMap Gate.inputs).length ≤ 2 * C.gates.length :=
    flatMap_inputs_le (fun g hg => (hCM g hg).2)
  have hCsz_eq : C.gates.length = s0 := hCsz
  omega

private lemma card_filter_succAbove {n : ℕ} (u : Fin (n + 1)) (P : Fin (n + 1) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card ≤ (Finset.univ.filter (fun a : Fin n => P (u.succAbove a))).card + 1 := by
  have himg : (Finset.univ.filter P).erase u ⊆
      (Finset.univ.filter (fun a : Fin n => P (u.succAbove a))).image u.succAbove := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_filter] at hx
    rcases Fin.exists_succAbove_eq hx.1 with ⟨a, rfl⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.2⟩, rfl⟩
  have h1 : (Finset.univ.filter P).card ≤ ((Finset.univ.filter P).erase u).card + 1 := by
    by_cases hu : u ∈ Finset.univ.filter P
    · rw [Finset.card_erase_of_mem hu]; have := Finset.card_pos.mpr ⟨u, hu⟩; omega
    · rw [Finset.erase_eq_of_notMem hu]; omega
  have h2 := (Finset.card_le_card himg).trans Finset.card_image_le
  omega

private lemma main_rect : ∀ (t n m s : ℕ) (A : Fin n → Fin m → Bool),
    1 ≤ n → 1 ≤ m →
    (∀ a a' : Fin n, a ≠ a' → t < (Finset.univ.filter (fun b : Fin m => A a b ≠ A a' b)).card) →
    (∀ b b' : Fin m, b ≠ b' → t < (Finset.univ.filter (fun a : Fin n => A a b ≠ A a b')).card) →
    (∀ a : Fin n, t < (Finset.univ.filter (fun b : Fin m => A a b = true)).card ∧
      t < (Finset.univ.filter (fun b : Fin m => A a b = false)).card) →
    (∀ b : Fin m, t < (Finset.univ.filter (fun a : Fin n => A a b = true)).card ∧
      t < (Finset.univ.filter (fun a : Fin n => A a b = false)).card) →
    PEqualNP.Represents.RepSizeAtMost A s →
    2 * (n + m) + t ≤ 2 * s + 2 := by
  intro t
  induction t with
  | zero =>
      intro n m s A hn hm _ _ hrow hcol hrep
      have hrow' : ∀ a : Fin n, (∃ b : Fin m, A a b = true) ∧ (∃ b : Fin m, A a b = false) := by
        intro a
        rcases hrow a with ⟨ht, hf⟩
        rcases Finset.card_pos.mp ht with ⟨b1, hb1⟩
        rcases Finset.card_pos.mp hf with ⟨b2, hb2⟩
        exact ⟨⟨b1, (Finset.mem_filter.mp hb1).2⟩, ⟨b2, (Finset.mem_filter.mp hb2).2⟩⟩
      have hcol' : ∀ b : Fin m, (∃ a : Fin n, A a b = true) ∧ (∃ a : Fin n, A a b = false) := by
        intro b
        rcases hcol b with ⟨ht, hf⟩
        rcases Finset.card_pos.mp ht with ⟨a1, ha1⟩
        rcases Finset.card_pos.mp hf with ⟨a2, ha2⟩
        exact ⟨⟨a1, (Finset.mem_filter.mp ha1).2⟩, ⟨a2, (Finset.mem_filter.mp ha2).2⟩⟩
      have hb := base_bound A hn hm hrow' hcol' hrep
      omega
  | succ t ih =>
      intro n m s A hn hm hdiff_r hdiff_c hrow hcol hrep
      have hn4 : 4 ≤ n := by
        let b0 : Fin m := ⟨0, by omega⟩
        rcases hcol b0 with ⟨ht, hf⟩
        have hdisj : Disjoint (Finset.univ.filter (fun a : Fin n => A a b0 = true))
            (Finset.univ.filter (fun a : Fin n => A a b0 = false)) := by
          rw [Finset.disjoint_left]
          intro a h1 h2
          rw [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
        have hun : (Finset.univ.filter (fun a : Fin n => A a b0 = true) ∪
            Finset.univ.filter (fun a : Fin n => A a b0 = false)).card ≤ n := by
          have := Finset.card_le_univ (Finset.univ.filter (fun a : Fin n => A a b0 = true) ∪
            Finset.univ.filter (fun a : Fin n => A a b0 = false))
          rwa [Fintype.card_fin] at this
        rw [Finset.card_union_of_disjoint hdisj] at hun
        omega
      have hm4 : 4 ≤ m := by
        let a0 : Fin n := ⟨0, by omega⟩
        rcases hrow a0 with ⟨ht, hf⟩
        have hdisj : Disjoint (Finset.univ.filter (fun b : Fin m => A a0 b = true))
            (Finset.univ.filter (fun b : Fin m => A a0 b = false)) := by
          rw [Finset.disjoint_left]
          intro b h1 h2
          rw [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
        have hun : (Finset.univ.filter (fun b : Fin m => A a0 b = true) ∪
            Finset.univ.filter (fun b : Fin m => A a0 b = false)).card ≤ m := by
          have := Finset.card_le_univ (Finset.univ.filter (fun b : Fin m => A a0 b = true) ∪
            Finset.univ.filter (fun b : Fin m => A a0 b = false))
          rwa [Fintype.card_fin] at this
        rw [Finset.card_union_of_disjoint hdisj] at hun
        omega
      have hstep := step_elim n m s A (by omega) (by omega)
        (fun a a' hne => by
          have hpos : 0 < (Finset.univ.filter (fun b : Fin m => A a b ≠ A a' b)).card := by
            have := hdiff_r a a' hne; omega
          rcases Finset.card_pos.mp hpos with ⟨b, hb⟩
          exact ⟨b, (Finset.mem_filter.mp hb).2⟩)
        (fun b b' hne => by
          have hpos : 0 < (Finset.univ.filter (fun a : Fin n => A a b ≠ A a b')).card := by
            have := hdiff_c b b' hne; omega
          rcases Finset.card_pos.mp hpos with ⟨a, ha⟩
          exact ⟨a, (Finset.mem_filter.mp ha).2⟩)
        (fun a => by
          rcases hrow a with ⟨ht, hf⟩
          have hpt : 0 < (Finset.univ.filter (fun b : Fin m => A a b = true)).card := by omega
          have hpf : 0 < (Finset.univ.filter (fun b : Fin m => A a b = false)).card := by omega
          rcases Finset.card_pos.mp hpt with ⟨b1, hb1⟩
          rcases Finset.card_pos.mp hpf with ⟨b2, hb2⟩
          exact ⟨⟨b1, (Finset.mem_filter.mp hb1).2⟩, ⟨b2, (Finset.mem_filter.mp hb2).2⟩⟩)
        (fun b => by
          rcases hcol b with ⟨ht, hf⟩
          have hpt : 0 < (Finset.univ.filter (fun a : Fin n => A a b = true)).card := by omega
          have hpf : 0 < (Finset.univ.filter (fun a : Fin n => A a b = false)).card := by omega
          rcases Finset.card_pos.mp hpt with ⟨a1, ha1⟩
          rcases Finset.card_pos.mp hpf with ⟨a2, ha2⟩
          exact ⟨⟨a1, (Finset.mem_filter.mp ha1).2⟩, ⟨a2, (Finset.mem_filter.mp ha2).2⟩⟩)
        hrep
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨n', rfl⟩
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
      rcases hstep with ⟨u, s', hs', hrep'⟩ | ⟨v, s', hs', hrep'⟩ | ⟨u, v, s', _, hs', hrep'⟩
      · have hrep1 := dropRow_rep A u hrep'
        have hih := ih n' (m' + 1) s' (fun a b => A (u.succAbove a) b) (by omega) (by omega)
          (fun a a' hne => by
            have h1 := hdiff_r (u.succAbove a) (u.succAbove a') (fun h => hne (Fin.succAbove_right_injective h))
            exact Nat.lt_of_succ_lt h1)
          (fun b b' hne => by
            have h1 := hdiff_c b b' hne
            have h2 := card_filter_succAbove u (fun a => A a b ≠ A a b')
            exact Nat.lt_of_succ_lt_succ (lt_of_lt_of_le h1 h2))
          (fun a => by
            rcases hrow (u.succAbove a) with ⟨ht, hf⟩
            exact ⟨Nat.lt_of_succ_lt ht, Nat.lt_of_succ_lt hf⟩)
          (fun b => by
            rcases hcol b with ⟨ht, hf⟩
            have h1 := card_filter_succAbove u (fun a => A a b = true)
            have h2 := card_filter_succAbove u (fun a => A a b = false)
            exact ⟨Nat.lt_of_succ_lt_succ (lt_of_lt_of_le ht h1),
                   Nat.lt_of_succ_lt_succ (lt_of_lt_of_le hf h2)⟩)
          hrep1
        omega
      · have hrep1 := dropCol_rep A v hrep'
        have hih := ih (n' + 1) m' s' (fun a b => A a (v.succAbove b)) (by omega) (by omega)
          (fun a a' hne => by
            have h1 := hdiff_r a a' hne
            have h2 := card_filter_succAbove v (fun b => A a b ≠ A a' b)
            exact Nat.lt_of_succ_lt_succ (lt_of_lt_of_le h1 h2))
          (fun b b' hne => by
            have h1 := hdiff_c (v.succAbove b) (v.succAbove b') (fun h => hne (Fin.succAbove_right_injective h))
            exact Nat.lt_of_succ_lt h1)
          (fun a => by
            rcases hrow a with ⟨ht, hf⟩
            have h1 := card_filter_succAbove v (fun b => A a b = true)
            have h2 := card_filter_succAbove v (fun b => A a b = false)
            exact ⟨Nat.lt_of_succ_lt_succ (lt_of_lt_of_le ht h1),
                   Nat.lt_of_succ_lt_succ (lt_of_lt_of_le hf h2)⟩)
          (fun b => by
            rcases hcol (v.succAbove b) with ⟨ht, hf⟩
            exact ⟨Nat.lt_of_succ_lt ht, Nat.lt_of_succ_lt hf⟩)
          hrep1
        omega
      · have hrep_swap : PEqualNP.Represents.RepSizeAtMost
            (fun (a : Fin (n' + 1)) (b : Fin (m' + 1)) => (A a b && decide (b ≠ v)) && decide (a ≠ u)) s' := by
          convert hrep' using 1
          funext a b
          cases A a b <;> cases decide (a ≠ u) <;> cases decide (b ≠ v) <;> rfl
        have hrep1 := dropRow_rep (fun a b => A a b && decide (b ≠ v)) u hrep_swap
        have hrep2 := dropCol_rep (fun a b => A (u.succAbove a) b) v hrep1
        have hih := ih n' m' s' (fun a b => A (u.succAbove a) (v.succAbove b)) (by omega) (by omega)
          (fun a a' hne => by
            have h1 := hdiff_r (u.succAbove a) (u.succAbove a') (fun h => hne (Fin.succAbove_right_injective h))
            have h2 := card_filter_succAbove v (fun b => A (u.succAbove a) b ≠ A (u.succAbove a') b)
            exact Nat.lt_of_succ_lt_succ (lt_of_lt_of_le h1 h2))
          (fun b b' hne => by
            have h1 := hdiff_c (v.succAbove b) (v.succAbove b') (fun h => hne (Fin.succAbove_right_injective h))
            have h2 := card_filter_succAbove u (fun a => A a (v.succAbove b) ≠ A a (v.succAbove b'))
            exact Nat.lt_of_succ_lt_succ (lt_of_lt_of_le h1 h2))
          (fun a => by
            rcases hrow (u.succAbove a) with ⟨ht, hf⟩
            have h1 := card_filter_succAbove v (fun b => A (u.succAbove a) b = true)
            have h2 := card_filter_succAbove v (fun b => A (u.succAbove a) b = false)
            exact ⟨Nat.lt_of_succ_lt_succ (lt_of_lt_of_le ht h1),
                   Nat.lt_of_succ_lt_succ (lt_of_lt_of_le hf h2)⟩)
          (fun b => by
            rcases hcol (v.succAbove b) with ⟨ht, hf⟩
            have h1 := card_filter_succAbove u (fun a => A a (v.succAbove b) = true)
            have h2 := card_filter_succAbove u (fun a => A a (v.succAbove b) = false)
            exact ⟨Nat.lt_of_succ_lt_succ (lt_of_lt_of_le ht h1),
                   Nat.lt_of_succ_lt_succ (lt_of_lt_of_le hf h2)⟩)
          hrep2
        omega

end PEqualNP.Outside.L_meta_171467

theorem PEqualNP.Outside.L_meta_171467 :
    ∀ (N t s : ℕ) (A : Fin N → Fin N → Bool), 1 ≤ N →
      (∀ u u' : Fin N, u ≠ u' → t < (Finset.univ.filter (fun v : Fin N => A u v ≠ A u' v)).card) →
      (∀ v v' : Fin N, v ≠ v' → t < (Finset.univ.filter (fun u : Fin N => A u v ≠ A u v')).card) →
      (∀ u : Fin N, t < (Finset.univ.filter (fun v : Fin N => A u v = true)).card ∧
        t < (Finset.univ.filter (fun v : Fin N => A u v = false)).card) →
      (∀ v : Fin N, t < (Finset.univ.filter (fun u : Fin N => A u v = true)).card ∧
        t < (Finset.univ.filter (fun u : Fin N => A u v = false)).card) →
      PEqualNP.Represents.RepSizeAtMost A s → 2 * N + t / 2 ≤ s + 4 := by
  intro N t s A hN hdiff_r hdiff_c hrow hcol hrep
  have h := PEqualNP.Outside.L_meta_171467.main_rect t N N s A hN hN hdiff_r hdiff_c hrow hcol hrep
  omega
