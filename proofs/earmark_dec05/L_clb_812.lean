import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_clb_812

private lemma pIdx_lt {i j m : ℕ} (hij : i < j) (hjm : j < m) :
    j * (j - 1) / 2 + i < m * (m - 1) / 2 := by
  have h1 : j * (j - 1) / 2 + j = (j + 1) * j / 2 := by
    have h2 : j * (j - 1) + 2 * j = (j + 1) * j := by
      cases j with
      | zero => omega
      | succ k => simp [Nat.mul_add, Nat.add_mul]; ring
    omega
  have h2 : (j + 1) * j / 2 ≤ m * (m - 1) / 2 := by
    apply Nat.div_le_div_right
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

private def stepWire (ws : List Bool) (g : Gate) : List Bool :=
  ws ++ [g.op.eval (g.inputs.map fun idx => ws.getD idx false)]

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

private lemma foldl_stepWire_append (gs1 gs2 : List Gate) (xs : List Bool) :
    ((gs1 ++ gs2).foldl stepWire xs) = gs2.foldl stepWire (gs1.foldl stepWire xs) :=
  List.foldl_append

-- Build a chain of binary gates (op = and or or) combining a nonempty list of wires.
private def chainAux (op : GateOp) : ℕ → ℕ → List ℕ → List Gate × ℕ
  | _, acc, [] => ([], acc)
  | base, acc, w :: rest =>
      let g : Gate := { op := op, inputs := [acc, w] }
      let res := chainAux op (base + 1) base rest
      (g :: res.1, res.2)

private lemma chainAux_len (op : GateOp) (base acc : ℕ) (ws : List ℕ) :
    (chainAux op base acc ws).1.length = ws.length := by
  induction ws generalizing base acc with
  | nil => rfl
  | cons w rest ih => simp [chainAux, ih]

private lemma chainAux_mono (op : GateOp) (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (base acc : ℕ) (ws : List ℕ) :
    ∀ g ∈ (chainAux op base acc ws).1, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction ws generalizing base acc with
  | nil => intro g hg; simp [chainAux] at hg
  | cons w rest ih =>
      intro g hg
      simp only [chainAux, List.mem_cons] at hg
      rcases hg with rfl | hrest
      · exact ⟨hop, by simp⟩
      · exact ih (base + 1) base g hrest

private lemma chainAux_out_lt (op : GateOp) (base acc : ℕ) (ws : List ℕ) (hacc : acc < base) :
    (chainAux op base acc ws).2 < base + ws.length := by
  induction ws generalizing base acc with
  | nil => simp [chainAux]; omega
  | cons w rest ih =>
      simp only [chainAux, List.length_cons]
      have h := ih (base + 1) base (by omega)
      omega

private lemma chainAux_and_eval (xs : List Bool) (acc : ℕ) (ws : List ℕ)
    (hacc : acc < xs.length) (hws : ∀ w ∈ ws, w < xs.length) :
    let res := chainAux GateOp.and xs.length acc ws
    ((res.1.foldl stepWire xs).getD res.2 false = true ↔
      xs.getD acc false = true ∧ ∀ w ∈ ws, xs.getD w false = true) := by
  induction ws generalizing xs acc with
  | nil =>
      simp [chainAux]
  | cons w rest ih =>
      dsimp only [chainAux]
      let g : Gate := { op := GateOp.and, inputs := [acc, w] }
      let xs' := stepWire xs g
      have hlen' : xs'.length = xs.length + 1 := by simp [xs', stepWire]
      have hbase_lt : xs.length < xs'.length := by omega
      have hrest_lt : ∀ u ∈ rest, u < xs'.length := fun u hu => by
        have := hws u (List.mem_cons_of_mem w hu); omega
      have hih := ih xs' xs.length hbase_lt hrest_lt
      dsimp only at hih
      rw [hlen'] at hih
      rw [List.foldl_cons]
      change (((chainAux GateOp.and (xs.length + 1) xs.length rest).1.foldl stepWire xs').getD
        (chainAux GateOp.and (xs.length + 1) xs.length rest).2 false = true ↔ _)
      rw [hih]
      have hnew : xs'.getD xs.length false = (xs.getD acc false && xs.getD w false) := by
        simp only [xs', stepWire]
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
        simp [g, GateOp.eval]
      have hkeep : ∀ u ∈ rest, xs'.getD u false = xs.getD u false := by
        intro u hu
        have hult : u < xs.length := hws u (List.mem_cons_of_mem w hu)
        simp only [xs', stepWire]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hult,
            ← List.getD_eq_getElem _ _ hult]
      rw [hnew]
      simp only [Bool.and_eq_true, List.mem_cons]
      constructor
      · rintro ⟨⟨ha, hw⟩, hrest⟩
        refine ⟨ha, ?_⟩
        rintro u (rfl | hu)
        · exact hw
        · rw [← hkeep u hu]; exact hrest u hu
      · rintro ⟨ha, hall⟩
        refine ⟨⟨ha, hall w (Or.inl rfl)⟩, fun u hu => ?_⟩
        rw [hkeep u hu]; exact hall u (Or.inr hu)

private lemma chainAux_or_eval (xs : List Bool) (acc : ℕ) (ws : List ℕ)
    (hacc : acc < xs.length) (hws : ∀ w ∈ ws, w < xs.length) :
    let res := chainAux GateOp.or xs.length acc ws
    ((res.1.foldl stepWire xs).getD res.2 false = true ↔
      xs.getD acc false = true ∨ ∃ w ∈ ws, xs.getD w false = true) := by
  induction ws generalizing xs acc with
  | nil =>
      simp [chainAux]
  | cons w rest ih =>
      dsimp only [chainAux]
      let g : Gate := { op := GateOp.or, inputs := [acc, w] }
      let xs' := stepWire xs g
      have hlen' : xs'.length = xs.length + 1 := by simp [xs', stepWire]
      have hbase_lt : xs.length < xs'.length := by omega
      have hrest_lt : ∀ u ∈ rest, u < xs'.length := fun u hu => by
        have := hws u (List.mem_cons_of_mem w hu); omega
      have hih := ih xs' xs.length hbase_lt hrest_lt
      dsimp only at hih
      rw [hlen'] at hih
      rw [List.foldl_cons]
      change (((chainAux GateOp.or (xs.length + 1) xs.length rest).1.foldl stepWire xs').getD
        (chainAux GateOp.or (xs.length + 1) xs.length rest).2 false = true ↔ _)
      rw [hih]
      have hnew : xs'.getD xs.length false = (xs.getD acc false || xs.getD w false) := by
        simp only [xs', stepWire]
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
        simp [g, GateOp.eval]
      have hkeep : ∀ u ∈ rest, xs'.getD u false = xs.getD u false := by
        intro u hu
        have hult : u < xs.length := hws u (List.mem_cons_of_mem w hu)
        simp only [xs', stepWire]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hult,
            ← List.getD_eq_getElem _ _ hult]
      rw [hnew]
      simp only [Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((ha | hw) | ⟨u, hu, hru⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨w, Or.inl rfl, hw⟩
        · rw [hkeep u hu] at hru; exact Or.inr ⟨u, Or.inr hu, hru⟩
      · rintro (ha | ⟨u, rfl | hu, hru⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr hru)
        · exact Or.inr ⟨u, hu, by rwa [hkeep u hu]⟩

-- Extract list of true edge indices for a graph g : Fin n -> Bool
private def trueEdges {n : ℕ} (g : Fin n → Bool) : List ℕ :=
  (List.finRange n).filterMap (fun e => if g e = true then some e.val else none)

private lemma mem_trueEdges {n : ℕ} (g : Fin n → Bool) (w : ℕ) :
    w ∈ trueEdges g ↔ ∃ e : Fin n, e.val = w ∧ g e = true := by
  simp only [trueEdges, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨e, he⟩
    split_ifs at he with h
    injection he with hval; exact ⟨e, hval, h⟩
  · rintro ⟨e, rfl, h⟩
    exact ⟨e, by simp [h]⟩

private lemma trueEdges_len_le {n : ℕ} (g : Fin n → Bool) : (trueEdges g).length ≤ n :=
  (List.length_filterMap_le _ _).trans_eq List.length_finRange

-- Build AND-chains for a list of nonempty edge-lists, returning (gates, list of output wires)
private def buildTerms (n : ℕ) : ℕ → List (Fin n → Bool) → List Gate × List ℕ
  | _, [] => ([], [])
  | base, g :: gs =>
      match trueEdges g with
      | [] => buildTerms n base gs
      | w0 :: rest =>
          let term := chainAux GateOp.and base w0 rest
          let more := buildTerms n (base + term.1.length) gs
          (term.1 ++ more.1, term.2 :: more.2)

private lemma buildTerms_props {n : ℕ} (L : List (Fin n → Bool))
    (hne : ∀ g ∈ L, trueEdges g ≠ []) :
    ∀ (base : ℕ), n ≤ base →
      let res := buildTerms n base L
      (∀ gt ∈ res.1, gt.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ gt.inputs.length ≤ 2) ∧
      res.1.length ≤ L.length * (n - 1) ∧
      res.2.length = L.length ∧
      (∀ w ∈ res.2, w < base + res.1.length) ∧
      (∀ (xs : List Bool), xs.length = base →
        (∀ x : Fin n → Bool, (∀ e : Fin n, xs.getD e.val false = x e) →
          ((∃ w ∈ res.2, (res.1.foldl stepWire xs).getD w false = true) ↔
            (∃ g ∈ L, ∀ e : Fin n, g e = true → x e = true)))) := by
  induction L with
  | nil =>
      intro base _
      refine ⟨fun _ h => by simp [buildTerms] at h, by simp [buildTerms], by simp [buildTerms],
        fun _ h => by simp [buildTerms] at h, fun _ _ _ _ => by simp [buildTerms]⟩
  | cons g gs ih =>
      intro base hbase
      have hg_ne : trueEdges g ≠ [] := hne g (List.mem_cons_self ..)
      have hgs_ne : ∀ g' ∈ gs, trueEdges g' ≠ [] := fun g' hg' => hne g' (List.mem_cons_of_mem _ hg')
      cases hte : trueEdges g with
      | nil => exact absurd hte hg_ne
      | cons w0 rest =>
          dsimp only [buildTerms]
          rw [hte]
          let term := chainAux GateOp.and base w0 rest
          let more := buildTerms n (base + term.1.length) gs
          have hterm_len : term.1.length = rest.length := chainAux_len _ _ _ _
          have hrest_le : rest.length ≤ n - 1 := by
            have := trueEdges_len_le g
            rw [hte, List.length_cons] at this
            omega
          have hw0_lt : w0 < n := by
            have hmem : w0 ∈ trueEdges g := by rw [hte]; exact List.mem_cons_self ..
            rcases (mem_trueEdges g w0).mp hmem with ⟨e, rfl, _⟩
            exact e.isLt
          have hrest_lt : ∀ u ∈ rest, u < n := by
            intro u hu
            have hmem : u ∈ trueEdges g := by rw [hte]; exact List.mem_cons_of_mem _ hu
            rcases (mem_trueEdges g u).mp hmem with ⟨e, rfl, _⟩
            exact e.isLt
          have hterm_out : term.2 < base + term.1.length := by
            rw [hterm_len]; exact chainAux_out_lt _ _ _ _ (by omega)
          rcases ih hgs_ne (base + term.1.length) (by omega) with
            ⟨hmore_mono, hmore_len, hmore_outs, hmore_out_lt, hmore_eval⟩
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro gt hgt
            rw [List.mem_append] at hgt
            rcases hgt with h1 | h2
            · exact chainAux_mono GateOp.and (by simp) base w0 rest gt h1
            · exact hmore_mono gt h2
          · change (term.1 ++ more.1).length ≤ (g :: gs).length * (n - 1)
            dsimp only [more]
            simp only [List.length_append, List.length_cons, Nat.succ_mul]
            omega
          · change (term.2 :: more.2).length = (g :: gs).length
            dsimp only [more]
            simp only [List.length_cons, hmore_outs]
          · intro w hw
            change w ∈ term.2 :: more.2 at hw
            change w < base + (term.1 ++ more.1).length
            dsimp only [more] at hw ⊢
            simp only [List.mem_cons, List.length_append] at hw ⊢
            rcases hw with rfl | hw'
            · omega
            · have := hmore_out_lt w hw'; omega
          · intro xs hxs x hx
            let xs1 := term.1.foldl stepWire xs
            have hxs1_len : xs1.length = base + term.1.length := by
              rw [foldl_stepWire_len, hxs]
            have hxs1_x : ∀ e : Fin n, xs1.getD e.val false = x e := fun e => by
              rw [foldl_stepWire_getD_lt term.1 xs e.val (by omega)]; exact hx e
            have hterm_ev : xs1.getD term.2 false = true ↔ ∀ e : Fin n, g e = true → x e = true := by
              have h1 := chainAux_and_eval xs w0 rest (by omega) (fun u hu => by have := hrest_lt u hu; omega)
              rw [hxs] at h1
              change xs1.getD term.2 false = true ↔ _ at h1
              rw [h1]
              constructor
              · rintro ⟨hw0, hrest⟩ e hge
                have hmem : e.val ∈ trueEdges g := (mem_trueEdges g e.val).mpr ⟨e, rfl, hge⟩
                rw [hte, List.mem_cons] at hmem
                rw [← hx e]
                rcases hmem with h | h
                · rw [h]; exact hw0
                · exact hrest e.val h
              · intro hall
                refine ⟨?_, ?_⟩
                · rcases (mem_trueEdges g w0).mp (by rw [hte]; simp) with ⟨e, rfl, hge⟩
                  rw [hx e]; exact hall e hge
                · intro u hu
                  rcases (mem_trueEdges g u).mp (by rw [hte]; exact List.mem_cons_of_mem _ hu) with ⟨e, rfl, hge⟩
                  rw [hx e]; exact hall e hge
            have hmore_ev := hmore_eval xs1 hxs1_len x hxs1_x
            rw [foldl_stepWire_append]
            change (∃ w ∈ term.2 :: more.2, (more.1.foldl stepWire xs1).getD w false = true) ↔ _
            simp only [List.mem_cons, exists_eq_or_imp]
            have hkeep_t : (more.1.foldl stepWire xs1).getD term.2 false = xs1.getD term.2 false :=
              foldl_stepWire_getD_lt more.1 xs1 term.2 (by omega)
            rw [hkeep_t, hterm_ev, hmore_ev]

end PEqualNP.Outside.L_clb_812

theorem PEqualNP.Outside.L_clb_812 :
∀ (N : ℕ) (L : List (Fin (N * (N - 1) / 2) → Bool)),
  (∀ g ∈ L, ¬ ∃ col : Fin N → Fin 3, ∀ i j : Fin N, (i : ℕ) < (j : ℕ) →
      (List.ofFn g).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → col i ≠ col j) →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ L.length * (N * (N - 1) / 2) ∧
    ∀ x : Fin (N * (N - 1) / 2) → Bool,
      ((∃ col : Fin N → Fin 3, ∀ i j : Fin N, (i : ℕ) < (j : ℕ) →
          (List.ofFn x).getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true → col i ≠ col j) →
        C.eval (List.ofFn x) = false) ∧
      ((∃ g ∈ L, ∀ e : Fin (N * (N - 1) / 2), g e = true → x e = true) →
        C.eval (List.ofFn x) = true) := by
  intro N
  set n := N * (N - 1) / 2 with hn_def
  intro L hL
  rcases L with _ | ⟨g0, gs⟩
  · refine ⟨{ gates := [], output := n }, (fun _ h => by cases h), by simp [Circuit.size], ?_⟩
    intro x
    refine ⟨fun _ => ?_, by rintro ⟨g, hg, _⟩; cases hg⟩
    simp only [Circuit.eval, Circuit.wires, List.foldl_nil]
    rw [List.getD_eq_default _ _ (by simp)]
  · let L' : List (Fin n → Bool) := g0 :: gs
    have hne : ∀ g ∈ L', PEqualNP.Outside.L_clb_812.trueEdges g ≠ [] := by
      intro g hg hemp
      apply hL g hg
      refine ⟨fun _ => 0, ?_⟩
      intro i j hij hedge
      have hlt : j.val * (j.val - 1) / 2 + i.val < n :=
        PEqualNP.Outside.L_clb_812.pIdx_lt hij j.isLt
      rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn] at hedge
      have hmem : (⟨j.val * (j.val - 1) / 2 + i.val, hlt⟩ : Fin n).val ∈
          PEqualNP.Outside.L_clb_812.trueEdges g :=
        (PEqualNP.Outside.L_clb_812.mem_trueEdges g _).mpr ⟨⟨j.val * (j.val - 1) / 2 + i.val, hlt⟩, rfl, hedge⟩
      rw [hemp] at hmem
      cases hmem
    have hn_pos : 1 ≤ n := by
      have h0 := hne g0 (List.mem_cons_self ..)
      cases hte : PEqualNP.Outside.L_clb_812.trueEdges g0 with
      | nil => exact absurd hte h0
      | cons w _ =>
          rcases (PEqualNP.Outside.L_clb_812.mem_trueEdges g0 w).mp (by rw [hte]; simp) with ⟨e, _, _⟩
          omega
    rcases PEqualNP.Outside.L_clb_812.buildTerms_props L' hne n le_rfl with
      ⟨ht_mono, ht_len, ht_outs, ht_out_lt, ht_eval⟩
    set terms := PEqualNP.Outside.L_clb_812.buildTerms n n L'
    cases houts : terms.2 with
    | nil => rw [houts] at ht_outs; simp [L'] at ht_outs
    | cons o0 orest =>
        let orPart := PEqualNP.Outside.L_clb_812.chainAux GateOp.or (n + terms.1.length) o0 orest
        let C : Circuit := { gates := terms.1 ++ orPart.1, output := orPart.2 }
        refine ⟨C, ?_, ?_, ?_⟩
        · intro gt hgt
          simp only [C, List.mem_append] at hgt
          rcases hgt with h1 | h2
          · exact ht_mono gt h1
          · exact PEqualNP.Outside.L_clb_812.chainAux_mono GateOp.or (by simp) _ _ _ gt h2
        · simp only [C, Circuit.size, List.length_append]
          have hor_len : orPart.1.length = orest.length :=
            PEqualNP.Outside.L_clb_812.chainAux_len _ _ _ _
          have ho_len : orest.length + 1 = L'.length := by
            rw [houts, List.length_cons] at ht_outs; exact ht_outs
          have hmul : L'.length * n = L'.length * (n - 1) + L'.length := by
            have h1 : n = (n - 1) + 1 := by omega
            calc L'.length * n = L'.length * ((n - 1) + 1) := by rw [← h1]
              _ = L'.length * (n - 1) + L'.length := by rw [Nat.mul_succ]
          change terms.1.length + orPart.1.length ≤ L'.length * n
          omega
        · intro x
          have heval_iff : C.eval (List.ofFn x) = true ↔
              ∃ g ∈ L', ∀ e : Fin n, g e = true → x e = true := by
            have hstep_eq : C.wires (List.ofFn x) =
                orPart.1.foldl PEqualNP.Outside.L_clb_812.stepWire
                  (terms.1.foldl PEqualNP.Outside.L_clb_812.stepWire (List.ofFn x)) := by
              simp only [C, Circuit.wires]
              rw [← PEqualNP.Outside.L_clb_812.foldl_stepWire_append]
              rfl
            let xs1 := terms.1.foldl PEqualNP.Outside.L_clb_812.stepWire (List.ofFn x)
            have hxs1_len : xs1.length = n + terms.1.length := by
              rw [PEqualNP.Outside.L_clb_812.foldl_stepWire_len, List.length_ofFn]
            have ho0_lt : o0 < xs1.length := by
              rw [hxs1_len]; exact ht_out_lt o0 (by rw [houts]; simp)
            have horest_lt : ∀ w ∈ orest, w < xs1.length := fun w hw => by
              rw [hxs1_len]; exact ht_out_lt w (by rw [houts]; exact List.mem_cons_of_mem _ hw)
            have hor_ev := PEqualNP.Outside.L_clb_812.chainAux_or_eval xs1 o0 orest ho0_lt horest_lt
            dsimp only at hor_ev
            rw [hxs1_len] at hor_ev
            simp only [Circuit.eval, C] at *
            rw [hstep_eq]
            change ((orPart.1.foldl PEqualNP.Outside.L_clb_812.stepWire xs1).getD orPart.2 false = true) ↔ _
            rw [hor_ev]
            have hterms_ev := ht_eval (List.ofFn x) (List.length_ofFn) x (fun e => by
              rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn])
            rw [houts] at hterms_ev
            simpa only [List.mem_cons, exists_eq_or_imp] using hterms_ev
          constructor
          · rintro ⟨col, hcol⟩
            by_contra hne_f
            have htrue : C.eval (List.ofFn x) = true := by
              cases h : C.eval (List.ofFn x); exact absurd h hne_f; rfl
            rcases heval_iff.mp htrue with ⟨g, hgL, hgx⟩
            apply hL g hgL
            refine ⟨col, fun i j hij hg_ij => ?_⟩
            have hlt : j.val * (j.val - 1) / 2 + i.val < n :=
              PEqualNP.Outside.L_clb_812.pIdx_lt hij j.isLt
            rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn] at hg_ij
            apply hcol i j hij
            rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_ofFn]
            exact hgx ⟨j.val * (j.val - 1) / 2 + i.val, hlt⟩ hg_ij
          · exact heval_iff.mpr
