"""Tier-2 exact_dag (LowerBin subcube-DAG) backend for mono7gen.py.

Imports `exact_template` and `exactgen` helpers read-only (no duplication) and
emits a self-contained Lean 4 proof for any 6-input or 7-input monotone
'NOT saves nothing' theorem statement using:
  - `by_cases hm : Monotone2 C`
  - If `¬ Monotone2 C`, `C` has a NOT gate -> `binaryCost C.gates < C.gates.length`
  - `LowerBin fullMask rootStock (canon fullMask targetTable) root_lb` -> `root_lb ≤ binaryCost C.gates`
  - Hence `root_lb + 1 ≤ s`, and monotone witness of size `M ≤ root_lb + 1` closes the theorem!
"""
import json
import os
import subprocess
import sys
import tempfile

_THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if _THIS_DIR not in sys.path:
    sys.path.insert(0, _THIS_DIR)

import exact_template
import exactgen


def run_dag_lb(n, T, target_lb=None, node_limit=8000, sub_limit=1500, timeout=60):
    """Run exact_dag C++ binary and return (lb, cert_dict, summary_str) or (None, None, err)."""
    bin_path = exactgen.ensure_exact_dag()
    with tempfile.NamedTemporaryFile(suffix=".json", delete=False) as tf:
        jpath = tf.name
    try:
        cmd = [
            bin_path,
            str(n),
            hex(T),
            "--node-limit",
            str(node_limit),
            "--sub-limit",
            str(sub_limit),
            "--json-out",
            jpath,
        ]
        if target_lb is not None:
            cmd.extend(["--target-lb", str(target_lb)])
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        out = p.stdout.strip()
        if p.returncode != 0 or "RESULT PROVED" not in out:
            return None, None, out or p.stderr.strip()
        res_line = [l for l in out.splitlines() if "RESULT PROVED" in l][-1]
        cert = json.load(open(jpath, "r", encoding="utf-8"))
        return cert["lb"], cert, res_line
    except subprocess.TimeoutExpired:
        return None, None, "exact_dag timeout"
    finally:
        try:
            os.unlink(jpath)
        except OSError:
            pass


def emit_dag_lean(parsed, cert, witness):
    """Emit a complete, comment-free Lean 4 proof for a mono6/mono7 statement using exact_dag LowerBin."""
    name = parsed["name"]
    n = parsed["n"]
    T = parsed["T"]
    target_body = parsed["target_body"]
    M = witness["size"]
    gates = witness["gates"]
    out_wire = witness["output"]
    root_id = cert["root_id"]
    root_lb = cert["lb"]
    assert M <= root_lb + 1, f"Witness size {M} > root_lb + 1 ({root_lb + 1})"

    N = 1 << n
    full_mask = (1 << N) - 1
    packer = exactgen.NumPacker()

    raw_vars = []
    root_stock = []
    for i in range(n):
        w = 0
        for x in range(N):
            if (x >> i) & 1:
                w |= 1 << x
        raw_vars.append(w)
        iv = full_mask ^ w
        root_stock.append(w if w < iv else iv)

    raw_vars_exprs = [packer.expr(w) for w in raw_vars]
    root_stock_exprs = [packer.expr(w) for w in root_stock]
    target_expr = packer.expr(T)
    rcases_rfl = " | ".join(["rfl"] * n)

    head = parsed["head"].strip()
    if not head:
        head = "import PEqualNP.Defs"

    header = f"""{head}

namespace PEqualNP.Outside.{name}

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 2 ^ {N} - 1
"""

    bridge1 = f"""
theorem fullMask_eq : fullMask = 2 ^ {N} - 1 := by decide

theorem fullMask_bit {{k : Nat}} (hk : k < {N}) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {{k : Nat}} (hk : k < {N}) :
    stepBool (w.map (evalBit k)) g = (w ++ [actionWord w g]).map (evalBit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hcap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hcap
  have hfm := fullMask_bit hk
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [stepBool, List.map_cons, List.map_nil, readBit, List.map_append, actionWord,
      GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq,
      Bool.and_true, Bool.or_false, evalBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.zero_testBit, hfm, Bool.true_xor]
"""

    b_names = [f"b{i}" for i in range(n)]
    b_params = " ".join(b_names)
    x_args = " ".join(f"(x {i})" for i in range(n))
    m_bits = " ".join(f"(m.testBit {i})" for i in range(n))
    flat_expr = "0"
    for i in range(n - 1, -1, -1):
        flat_expr = f"((if b{i} then {1 << i} else 0) + {flat_expr})"
    sum_rw = ", ".join(["Fin.sum_univ_succ"] * n + ["Fin.sum_univ_zero"])
    flat_lt_haves = "; ".join(f"have := h b{i} {1 << i}" for i in range(n))
    x_list = ", ".join(f"x {i}" for i in range(n))
    b_list = ", ".join(b_names)

    bridge2 = f"""
theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {{k : Nat}} (hk : k < {N}) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

def flatSum ({b_params} : Bool) : Nat := {flat_expr}

theorem sum_eq_flat (x : Fin {n} → Bool) :
    (∑ i : Fin {n}, if x i then 2 ^ (i : Nat) else 0) = flatSum {x_args} := by
  rw [{sum_rw}]
  rfl

theorem flatSum_lt ({b_params} : Bool) : flatSum {b_params} < {N} := by
  have h : ∀ (b : Bool) (k : Nat), (if b then k else 0) ≤ k := by intro b k; cases b <;> simp
  unfold flatSum
  {flat_lt_haves}
  omega

theorem list_ofFn_eq (x : Fin {n} → Bool) : List.ofFn x = [{x_list}] := by
  simp only [List.ofFn_succ, List.ofFn_zero]
  rfl

set_option maxHeartbeats 0 in
theorem rawVars_flat ({b_params} : Bool) :
    [{b_list}] = rawVars.map (evalBit (flatSum {b_params})) := by
  revert {b_params}
  decide +kernel

theorem rawVars_ofFn (x : Fin {n} → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin {n}, if x i then 2 ^ (i : Nat) else 0)) := by
  rw [sum_eq_flat, list_ofFn_eq]
  exact rawVars_flat {x_args}

set_option maxHeartbeats 0 in
theorem flatSum_bits (m : Nat) (hm : m < {N}) : flatSum {m_bits} = m := by
  revert m
  decide +kernel

theorem sum_bits_n (m : Nat) (hm : m < {N}) :
    (∑ i : Fin {n}, if m.testBit i.val then 2 ^ (i : Nat) else 0) = m := by
  rw [sum_eq_flat]
  exact flatSum_bits m hm
"""

    ending_bridge = f"""
theorem size_from_lowerBin_nonmono (target k : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) k)
    (C : Circuit) (hfan : FanInTwo C) (hnm : ¬ Monotone2 C)
    (hC : ∀ x : Fin {n} → Bool, C.eval (List.ofFn x) =
      Nat.testBit target (∑ i : Fin {n}, if x i then 2 ^ (i : Nat) else 0)) :
    k + 1 ≤ C.size := by
  have hnot : ∃ g ∈ C.gates, g.op = GateOp.not := by
    by_contra! h
    apply hnm
    intro g hg
    have hop := (hfan g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with ha | ho | hnt
    · exact ⟨Or.inl ha, (hfan g hg).2⟩
    · exact ⟨Or.inr ho, (hfan g hg).2⟩
    · exact (h g hg hnt).elim
  obtain ⟨g, hgm, hgop⟩ := hnot
  have hshort : binaryCost C.gates < C.gates.length :=
    (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, hgm, by simp [isBinary, hgop]⟩
  have hleg : ∀ g ∈ C.gates, legal g := by
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    exact ⟨hop, hlen⟩
  obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
  set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
  have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hk : j < {N}
    · have hfm := fullMask_bit hk
      simp only [Nat.testBit_and, hfm, Bool.and_true]
      let x : Fin {n} → Bool := fun i => j.testBit i.val
      have hxidx : (∑ i : Fin {n}, if x i then 2 ^ (i : Nat) else 0) = j := sum_bits_n j hk
      have h1 := hC x
      rw [hxidx, rawVars_ofFn x, hxidx] at h1
      change (C.gates.foldl stepBool (rawVars.map (evalBit j))).getD C.output false = target.testBit j at h1
      rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
      exact h1
    · have hfm0 : fullMask.testBit j = false := by
        rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
      simp [Nat.testBit_and, hfm0]
  have hout_avail : Avail (vs ++ rootStock) (canon fullMask target) := by
    rw [← canon_land fullMask target, ← hout_eq, canon_land]
    by_cases hi : C.output < finalW.length
    · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
  have hge := hlow vs hvbd hout_avail
  have hcsz : C.size = C.gates.length := rfl
  omega
"""

    sub_by_id = {sc["id"]: sc for sc in cert["subcubes"]}
    cert_sections = []
    for sc in cert["subcubes"]:
        sid = sc["id"]
        mask_val = int(sc["mask"], 16)
        goal_val = int(sc["goal"], 16)
        stock_vals = [int(w, 16) for w in sc["stock"]]
        bds = sc["bds"]
        fuel = sc["fuel"]
        lb = sc["lb"]
        forest = sc["forest"]
        links = sc["links"]
        count = len(forest)

        m_expr = packer.expr(mask_val)
        s_exprs = [packer.expr(w) for w in stock_vals]
        g_expr = packer.expr(goal_val)

        f_data, pBits, tBits = exactgen.pack_forest(forest)
        f_data_expr = packer.expr(f_data)

        idx_data, link_data, idxW, sizeBits, tokBits, destBits, steps = exactgen.pack_links(links)
        idx_expr = packer.expr(idx_data)
        link_expr = packer.expr(link_data)

        sec = []
        sec.append(f"def m_{sid} : Nat := {m_expr}")
        sec.append(f"def s_{sid} : List Nat := [{', '.join(s_exprs)}]")
        sec.append(f"def g_{sid} : Nat := {g_expr}")
        if not bds:
            sec.append(f"def bds_{sid} : List (Nat × List Nat × Nat × Nat) := []")
            sec.append(f"theorem kn_{sid} : KnownBin bds_{sid} := by intro b hb; simp [bds_{sid}] at hb")
            sec.append(f"theorem sub_{sid} : ∀ b ∈ bds_{sid}, m_{sid} &&& b.1 = b.1 := by intro b hb; simp [bds_{sid}] at hb")
            sec.append(f"theorem gl_{sid} : ∀ b ∈ bds_{sid}, canon b.1 g_{sid} = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_{sid}] at hb")
        else:
            bds_list = ", ".join(f"(m_{b}, s_{b}, {sub_by_id[b]['lb']}, g_{b})" for b in bds)
            rfls = " | ".join(["rfl"] * len(bds))
            sec.append(f"def bds_{sid} : List (Nat × List Nat × Nat × Nat) := [{bds_list}]")
            kn_lines = [
                f"theorem kn_{sid} : KnownBin bds_{sid} := by",
                f"  intro b hb; simp only [bds_{sid}, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with {rfls}",
            ]
            for b in bds:
                kn_lines.append(f"  · exact lb_{b}")
            sec.append("\n".join(kn_lines))
            comb = ";" if len(bds) == 1 else "<;>"
            sec.append(
                f"theorem sub_{sid} : ∀ b ∈ bds_{sid}, m_{sid} &&& b.1 = b.1 := by\n"
                f"  intro b hb; simp only [bds_{sid}, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with {rfls} {comb} decide +kernel"
            )
            sec.append(
                f"theorem gl_{sid} : ∀ b ∈ bds_{sid}, canon b.1 g_{sid} = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by\n"
                f"  intro b hb; simp only [bds_{sid}, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with {rfls} {comb} decide +kernel"
            )

        sec.append(f"set_option maxRecDepth 10000 in\ndef f_{sid} : Nat → Nat × Nat := unpackForestF {f_data_expr} {pBits} {tBits}")
        sec.append(
            f"set_option maxRecDepth 10000 in\ndef l_{sid} : Nat → Nat → Option Nat := "
            f"unpackLinksF {idx_expr} {link_expr} {idxW} {sizeBits} {tokBits} {destBits} {steps}"
        )
        sec.append(
            f"set_option maxHeartbeats 0 in\ntheorem rc_{sid} : dagCheckRootsF m_{sid} g_{sid} bds_{sid} "
            f"(dagRefF {count} (dagTraceF m_{sid} s_{sid} {fuel} f_{sid}) l_{sid} 0) s_{sid} {fuel} = true := by decide +kernel"
        )

        check_expr = f"dagCheckNodeF m_{sid} g_{sid} bds_{sid} {count} (dagTraceF m_{sid} s_{sid} {fuel} f_{sid}) l_{sid}"
        blocks = [(i, min(i + 32, count)) for i in range(0, count, 32)]
        sec.append(exactgen.emit_block_join_tree(sid, len(blocks), blocks, check_expr))
        sec.append(
            f"theorem lb_{sid} : LowerBin m_{sid} s_{sid} g_{sid} {lb} :=\n"
            f"  lowerDagF (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) kn_{sid} sub_{sid} gl_{sid} rc_{sid} nc_{sid}"
        )
        cert_sections.append("\n".join(sec))

    wg_str = ", ".join(f"⟨.{op}, [{a}, {b}]⟩" for op, a, b in gates)
    packed_defs_block = "\n".join(packer.defs)
    raw_vars_block = f"""
def rawVars : List Nat :=
  [{', '.join(raw_vars_exprs)}]

def rootStock : List Nat :=
  [{', '.join(root_stock_exprs)}]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with {rcases_rfl} <;> exact Or.inr (by decide)
"""

    wg_rfls = " | ".join(["rfl"] * len(gates)) if gates else ""
    if gates:
        witness_leg_proof = f"""theorem witness_leg : ∀ g ∈ witness.gates, legal g := by
  intro g hg
  simp only [witness, wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {wg_rfls} <;> exact ⟨by simp, by decide⟩"""
    else:
        witness_leg_proof = """theorem witness_leg : ∀ g ∈ witness.gates, legal g := by
  intro g hg
  simp [witness, wg] at hg"""

    tail = f"""
def targetTable : Nat := {target_expr}

{chr(10).join(cert_sections)}

theorem root_lb : LowerBin fullMask rootStock (canon fullMask targetTable) {root_lb} := by
  exact lb_{root_id}

def wg : List Gate := [{wg_str}]
def witness : Circuit := ⟨wg, {out_wire}⟩
theorem witness_mono : Monotone2 witness := by simp [Monotone2, witness, wg]
{witness_leg_proof}
set_option maxHeartbeats 0 in
theorem witness_word_eq :
    (witness.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars).getD witness.output 0 &&& fullMask =
    targetTable &&& fullMask := by decide +kernel

theorem witness_eval (x : Fin {n} → Bool) :
    witness.eval (List.ofFn x) =
    Nat.testBit targetTable (∑ i : Fin {n}, if x i then 2 ^ (i : Nat) else 0) := by
  let j := ∑ i : Fin {n}, if x i then 2 ^ (i : Nat) else 0
  have hj : j < {N} := by
    change (∑ i : Fin {n}, if x i then 2 ^ (i : Nat) else 0) < {N}
    rw [sum_eq_flat]
    exact flatSum_lt {x_args}
  rw [rawVars_ofFn x]
  change (witness.gates.foldl stepBool (rawVars.map (evalBit j))).getD witness.output false = targetTable.testBit j
  rw [foldl_evalBit witness.gates witness_leg rawVars hj, readBit]
  have heq := congrArg (fun w => w.testBit j) witness_word_eq
  simp only [Nat.testBit_and, fullMask_bit hj, Bool.and_true] at heq
  exact heq

theorem solve (t : Nat) (ht : t = targetTable) (s : Nat)
    (h : HasCircuitSize {n} (fun x : Fin {n} → Bool =>
      Nat.testBit t (∑ i : Fin {n}, if x i then 2 ^ (i : Nat) else 0)) s) :
    ∃ D : Circuit, Monotone2 D ∧ D.size ≤ s ∧ ∀ x : Fin {n} → Bool,
      D.eval (List.ofFn x) = Nat.testBit t (∑ i : Fin {n}, if x i then 2 ^ (i : Nat) else 0) := by
  subst ht
  classical
  obtain ⟨C, hfan, hsize, hC⟩ := h
  by_cases hm : Monotone2 C
  · exact ⟨C, hm, hsize, hC⟩
  · have hge := size_from_lowerBin_nonmono targetTable {root_lb} root_lb C hfan hm hC
    have hws : witness.size = {M} := rfl
    exact ⟨witness, witness_mono, by omega, witness_eval⟩

end PEqualNP.Outside.{name}

{parsed["stmt"].rstrip()} := by
  exact PEqualNP.Outside.{name}.solve _ (by decide +kernel)
"""

    return "\n".join([
        header,
        exact_template.PART1,
        bridge1,
        packed_defs_block,
        raw_vars_block,
        exact_template.PART2,
        bridge2,
        exact_template.PART3,
        ending_bridge,
        exact_template.PART4,
        tail,
    ])
