import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_721

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def constGate (b : Bool) : Gate :=
  { op := if b then GateOp.and else GateOp.or, inputs := [] }

theorem constGate_eval (b : Bool) : (constGate b).op.eval [] = b := by
  cases b <;> rfl

theorem foldl_constGates (suf x : List Bool) :
    (suf.map constGate).foldl
      (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x = x ++ suf := by
  induction suf generalizing x with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.foldl_cons, constGate, List.map_nil]
    have hev : (if b then GateOp.and else GateOp.or).eval [] = b := by cases b <;> rfl
    rw [hev, ih (x ++ [b]), List.append_assoc, List.singleton_append]

theorem main :
∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (suf : List Bool),
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
    (PEqualNP.MetaComplexity.Monotone2 C → PEqualNP.MetaComplexity.Monotone2 D) ∧
    (PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.MetaComplexity.FanInTwo D) ∧
    D.size = C.size + suf.length ∧ D.output = C.output ∧
    ∀ x : List Bool, D.eval x = C.eval (x ++ suf) := by
  intro C suf
  let pref := suf.map constGate
  let D : Circuit := { gates := pref ++ C.gates, output := C.output }
  refine ⟨D, ?_, ?_, ?_, rfl, ?_⟩
  · intro hM g hg
    rcases List.mem_append.mp hg with hpre | hC
    · rcases List.mem_map.mp hpre with ⟨b, _, rfl⟩
      cases b <;> simp [constGate]
    · exact hM g hC
  · intro hF g hg
    rcases List.mem_append.mp hg with hpre | hC
    · rcases List.mem_map.mp hpre with ⟨b, _, rfl⟩
      cases b <;> simp [constGate]
    · exact hF g hC
  · simp [D, pref, Circuit.size, Nat.add_comm]
  · intro x
    simp only [D, Circuit.eval, Circuit.wires, List.foldl_append]
    rw [foldl_constGates]

end PEqualNP.Outside.L_clb_721

theorem PEqualNP.Outside.L_clb_721 :
∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (suf : List Bool),
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
    (PEqualNP.MetaComplexity.Monotone2 C → PEqualNP.MetaComplexity.Monotone2 D) ∧
    (PEqualNP.MetaComplexity.FanInTwo C → PEqualNP.MetaComplexity.FanInTwo D) ∧
    D.size = C.size + suf.length ∧ D.output = C.output ∧
    ∀ x : List Bool, D.eval x = C.eval (x ++ suf) := PEqualNP.Outside.L_clb_721.main
