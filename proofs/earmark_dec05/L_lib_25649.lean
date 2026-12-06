import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25649

def deg {n m : Nat} (l r : Fin m → Fin n) (v : Fin n) : Nat :=
  (Finset.univ.filter (fun e : Fin m => l e = v ∨ r e = v)).card

def needAux {n m : Nat} (l r : Fin m → Fin n) (p : Fin n → Fin 2) (v : Fin n) : Prop :=
  (deg l r v + (p v).val) % 2 = 1 ∧ 1 ≤ deg l r v

instance {n m : Nat} (l r : Fin m → Fin n) (p : Fin n → Fin 2) (v : Fin n) :
    Decidable (needAux l r p v) := by
  unfold needAux; infer_instance

def dEff {n m : Nat} (l r : Fin m → Fin n) (p : Fin n → Fin 2) (v : Fin n) : Nat :=
  if needAux l r p v then deg l r v - 1 else deg l r v

lemma dEff_le_deg {n m : Nat} (l r : Fin m → Fin n) (p : Fin n → Fin 2) (v : Fin n) :
    dEff l r p v ≤ deg l r v := by
  unfold dEff; split_ifs <;> omega

lemma dEff_parity {n m : Nat} (l r : Fin m → Fin n) (p : Fin n → Fin 2) (v : Fin n)
    (hpos : 1 ≤ deg l r v ∨ (p v).val = 0) :
    dEff l r p v % 2 = (p v).val := by
  unfold dEff needAux
  have hp : (p v).val < 2 := (p v).isLt
  split_ifs with h
  · omega
  · rcases hpos with hd | hp0 <;> omega

def colorSet (d pv : Nat) (P : Nat → Prop) [DecidablePred P] : Finset (Fin 3) :=
  ((Finset.range (d + 1)).filter (fun k => k % 2 = pv ∧ P k)).image
    (fun k => Fin.ofNat 3 (2 * k) - Fin.ofNat 3 d)

lemma mem_colorSet_iff (d pv : Nat) (P : Nat → Prop) [DecidablePred P]
    (L : Fin 3 → Bool) :
    (∃ h ∈ colorSet d pv P, L h = true) ↔
    ∃ k : Nat, k ≤ d ∧ k % 2 = pv ∧ L (Fin.ofNat 3 (2 * k) - Fin.ofNat 3 d) = true ∧ P k := by
  constructor
  · rintro ⟨h, hh, hL⟩
    simp only [colorSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hh
    rcases hh with ⟨k, ⟨hk, hp, hPk⟩, rfl⟩
    exact ⟨k, by omega, hp, hL, hPk⟩
  · rintro ⟨k, hk, hp, hL, hPk⟩
    refine ⟨Fin.ofNat 3 (2 * k) - Fin.ofNat 3 d, ?_, hL⟩
    simp only [colorSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    exact ⟨k, ⟨by omega, hp, hPk⟩, rfl⟩

inductive Node (n m : Nat) (l r : Fin m → Fin n) (p : Fin n → Fin 2) : Type
  | tok (e : Fin m)
  | port (v : Fin n) (j : Fin (deg l r v))
  | chk (v : Fin n) (b : Bool)
  | aux (v : Fin n) (h : needAux l r p v)
  deriving DecidableEq

def nodeEquivSum (n m : Nat) (l r : Fin m → Fin n) (p : Fin n → Fin 2) :
    Node n m l r p ≃
      (Fin m ⊕ (Σ v : Fin n, Fin (deg l r v))) ⊕ ((Fin n × Bool) ⊕ {v : Fin n // needAux l r p v}) where
  toFun
    | .tok e => Sum.inl (Sum.inl e)
    | .port v j => Sum.inl (Sum.inr ⟨v, j⟩)
    | .chk v b => Sum.inr (Sum.inl (v, b))
    | .aux v h => Sum.inr (Sum.inr ⟨v, h⟩)
  invFun
    | Sum.inl (Sum.inl e) => .tok e
    | Sum.inl (Sum.inr ⟨v, j⟩) => .port v j
    | Sum.inr (Sum.inl (v, b)) => .chk v b
    | Sum.inr (Sum.inr ⟨v, h⟩) => .aux v h
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (e | ⟨v, j⟩) | (⟨v, b⟩ | ⟨v, h⟩) <;> rfl

instance instFintypeNode (n m : Nat) (l r : Fin m → Fin n) (p : Fin n → Fin 2) :
    Fintype (Node n m l r p) :=
  Fintype.ofEquiv _ (nodeEquivSum n m l r p).symm

lemma sum_deg_eq {n m : Nat} (l r : Fin m → Fin n) (hlr : ∀ e, l e ≠ r e) :
    (∑ v : Fin n, deg l r v) = 2 * m := by
  have h1 : ∀ v : Fin n, deg l r v =
      (Finset.univ.filter (fun e : Fin m => l e = v)).card +
      (Finset.univ.filter (fun e : Fin m => r e = v)).card := by
    intro v
    unfold deg
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp [Finset.mem_union, Finset.mem_filter]
    · rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
      exact hlr e (he1.trans he2.symm)
  simp_rw [h1, Finset.sum_add_distrib]
  have hl : (∑ v : Fin n, (Finset.univ.filter (fun e : Fin m => l e = v)).card) = m := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := l) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp
  have hr : (∑ v : Fin n, (Finset.univ.filter (fun e : Fin m => r e = v)).card) = m := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := r) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp
  omega

lemma card_node_le {n m : Nat} (l r : Fin m → Fin n) (p : Fin n → Fin 2)
    (hlr : ∀ e, l e ≠ r e) :
    Fintype.card (Node n m l r p) ≤ 3 * m + 3 * n := by
  rw [Fintype.card_congr (nodeEquivSum n m l r p)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  have hdeg : (∑ v : Fin n, deg l r v) = 2 * m := sum_deg_eq l r hlr
  have haux : Fintype.card {v : Fin n // needAux l r p v} ≤ n := by
    calc Fintype.card {v : Fin n // needAux l r p v}
        ≤ Fintype.card (Fin n) := Fintype.card_subtype_le _
      _ = n := Fintype.card_fin n
  omega

def ownerNode {n m : Nat} {l r : Fin m → Fin n} {p : Fin n → Fin 2} :
    Node n m l r p → Option (Fin n)
  | .tok _ => none
  | .port v _ => some v
  | .chk v _ => some v
  | .aux v _ => some v

def labNode {n m : Nat} (l r : Fin m → Fin n) (p : Fin n → Fin 2) :
    Node n m l r p → Node n m l r p → Bool ⊕ (Fin n × Finset (Fin 3))
  | .tok e, .port v j =>
    if (l e = v ∨ r e = v) ∧ j.val < dEff l r p v then
      Sum.inr (v, colorSet (deg l r v) (p v).val (fun k => j.val < k))
    else Sum.inl false
  | .port v j, .tok e =>
    if (l e = v ∨ r e = v) ∧ j.val < dEff l r p v then
      Sum.inr (v, colorSet (deg l r v) (p v).val (fun k => j.val < k))
    else Sum.inl false
  | .port v j1, .port v' j2 =>
    if v = v' ∧ min j1.val j2.val + 1 = max j1.val j2.val ∧
       max j1.val j2.val < dEff l r p v ∧ min j1.val j2.val % 2 = (p v).val then
      Sum.inr (v, colorSet (deg l r v) (p v).val (fun k => k ≤ min j1.val j2.val))
    else Sum.inl false
  | .port v j, .aux v' _ =>
    if v = v' ∧ j.val + 1 = deg l r v then Sum.inl true else Sum.inl false
  | .aux v' _, .port v j =>
    if v = v' ∧ j.val + 1 = deg l r v then Sum.inl true else Sum.inl false
  | .chk v b1, .chk v' b2 =>
    if v = v' ∧ b1 ≠ b2 then
      Sum.inr (v, colorSet (deg l r v) (p v).val (fun _ => True))
    else Sum.inl false
  | _, _ => Sum.inl false

lemma labNode_symm {n m : Nat} (l r : Fin m → Fin n) (p : Fin n → Fin 2)
    (x y : Node n m l r p) : labNode l r p x y = labNode l r p y x := by
  rcases x with e | ⟨v, j⟩ | ⟨v, b⟩ | ⟨v, h⟩ <;>
  rcases y with e' | ⟨v', j'⟩ | ⟨v', b'⟩ | ⟨v', h'⟩ <;>
  simp only [labNode]
  · by_cases hv : v = v'
    · subst hv
      simp only [true_and, Nat.min_comm, Nat.max_comm]
    · have hv' : v' ≠ v := fun h0 => hv h0.symm
      simp [hv, hv']
  · by_cases hv : v = v'
    · subst hv
      by_cases hb : b = b'
      · subst hb; simp
      · have hb' : b' ≠ b := fun h0 => hb h0.symm
        simp [hb, hb']
    · have hv' : v' ≠ v := fun h0 => hv h0.symm
      simp [hv, hv']

lemma labNode_refl {n m : Nat} (l r : Fin m → Fin n) (p : Fin n → Fin 2)
    (x : Node n m l r p) : labNode l r p x x = Sum.inl false := by
  cases x <;> simp [labNode]

lemma active_ordered_card_le {n m : Nat} (l r : Fin m → Fin n) (p : Fin n → Fin 2) :
    (Finset.univ.filter (fun z : Node n m l r p × Node n m l r p =>
      labNode l r p z.1 z.2 ≠ Sum.inl false)).card ≤
    2 * ((∑ v : Fin n, deg l r v * (deg l r v + 1)) + n) := by
  let S := Finset.univ.filter (fun z : Node n m l r p × Node n m l r p =>
    labNode l r p z.1 z.2 ≠ Sum.inl false)
  let S_tp := Finset.univ.filter (fun z : Node n m l r p × Node n m l r p =>
    ∃ e v j, ((z.1 = .tok e ∧ z.2 = .port v j) ∨ (z.1 = .port v j ∧ z.2 = .tok e)) ∧
      (l e = v ∨ r e = v))
  let S_pp := Finset.univ.filter (fun z : Node n m l r p × Node n m l r p =>
    ∃ v j1 j2, z.1 = .port v j1 ∧ z.2 = .port v j2 ∧
      min j1.val j2.val + 1 = max j1.val j2.val ∧
      max j1.val j2.val < dEff l r p v ∧ min j1.val j2.val % 2 = (p v).val)
  let S_pa := Finset.univ.filter (fun z : Node n m l r p × Node n m l r p =>
    ∃ v j h, ((z.1 = .port v j ∧ z.2 = .aux v h) ∨ (z.1 = .aux v h ∧ z.2 = .port v j)) ∧
      j.val + 1 = deg l r v)
  let S_cc := Finset.univ.filter (fun z : Node n m l r p × Node n m l r p =>
    ∃ v b1 b2, z.1 = .chk v b1 ∧ z.2 = .chk v b2 ∧ b1 ≠ b2)
  have hsub : S ⊆ ((S_tp ∪ S_pp) ∪ S_pa) ∪ S_cc := by
    intro ⟨x, y⟩ hxy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    simp only [Finset.mem_union, S_tp, S_pp, S_pa, S_cc, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases x with e | ⟨v, j⟩ | ⟨v, b⟩ | ⟨v, h⟩ <;>
    rcases y with e' | ⟨v', j'⟩ | ⟨v', b'⟩ | ⟨v', h'⟩ <;>
    simp only [labNode] at hxy
    · exact absurd rfl hxy
    · split_ifs at hxy with hc
      · left; left; left; exact ⟨e, v', j', Or.inl ⟨rfl, rfl⟩, hc.1⟩
      · exact absurd rfl hxy
    · exact absurd rfl hxy
    · exact absurd rfl hxy
    · split_ifs at hxy with hc
      · left; left; left; exact ⟨e', v, j, Or.inr ⟨rfl, rfl⟩, hc.1⟩
      · exact absurd rfl hxy
    · split_ifs at hxy with hc
      · rcases hc with ⟨rfl, h1, h2, h3⟩
        left; left; right; exact ⟨v, j, j', rfl, rfl, h1, h2, h3⟩
      · exact absurd rfl hxy
    · exact absurd rfl hxy
    · split_ifs at hxy with hc
      · rcases hc with ⟨rfl, h1⟩
        left; right; exact ⟨v, j, h', Or.inl ⟨rfl, rfl⟩, h1⟩
      · exact absurd rfl hxy
    · exact absurd rfl hxy
    · exact absurd rfl hxy
    · split_ifs at hxy with hc
      · rcases hc with ⟨rfl, h1⟩
        right; exact ⟨v, b, b', rfl, rfl, h1⟩
      · exact absurd rfl hxy
    · exact absurd rfl hxy
    · exact absurd rfl hxy
    · split_ifs at hxy with hc
      · rcases hc with ⟨rfl, h1⟩
        left; right; exact ⟨v', j', h, Or.inr ⟨rfl, rfl⟩, h1⟩
      · exact absurd rfl hxy
    · exact absurd rfl hxy
    · exact absurd rfl hxy
  have hcard_tp : S_tp.card ≤ 2 * ∑ v : Fin n, deg l r v * deg l r v := by
    let T2 : Finset (Node n m l r p × Node n m l r p) :=
      (Finset.univ : Finset (Fin n)).biUnion fun v =>
        let E_v := Finset.univ.filter (fun e : Fin m => l e = v ∨ r e = v)
        (E_v ×ˢ (Finset.univ : Finset (Fin (deg l r v)))).image (fun q => (Node.tok q.1, Node.port v q.2)) ∪
        (E_v ×ˢ (Finset.univ : Finset (Fin (deg l r v)))).image (fun q => (Node.port v q.2, Node.tok q.1))
    have hsub_tp : S_tp ⊆ T2 := by
      intro ⟨x, y⟩ hxy
      simp only [S_tp, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      rcases hxy with ⟨e, v, j, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hev⟩
      · simp only [T2, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Finset.mem_product, Finset.mem_filter]
        exact ⟨v, Or.inl ⟨(e, j), ⟨hev, trivial⟩, rfl⟩⟩
      · simp only [T2, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Finset.mem_product, Finset.mem_filter]
        exact ⟨v, Or.inr ⟨(e, j), ⟨hev, trivial⟩, rfl⟩⟩
    calc S_tp.card ≤ T2.card := Finset.card_le_card hsub_tp
      _ ≤ ∑ v : Fin n,
          ((Finset.univ.filter (fun e : Fin m => l e = v ∨ r e = v) ×ˢ
            (Finset.univ : Finset (Fin (deg l r v)))).image (fun q => (Node.tok (p := p) q.1, Node.port v q.2)) ∪
           (Finset.univ.filter (fun e : Fin m => l e = v ∨ r e = v) ×ˢ
            (Finset.univ : Finset (Fin (deg l r v)))).image (fun q => (Node.port (p := p) v q.2, Node.tok q.1))).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ v : Fin n, (2 * (deg l r v * deg l r v)) := by
        apply Finset.sum_le_sum; intro v _
        calc _ ≤ ((Finset.univ.filter (fun e : Fin m => l e = v ∨ r e = v) ×ˢ
                  (Finset.univ : Finset (Fin (deg l r v)))).image (fun q => (Node.tok (p := p) q.1, Node.port v q.2))).card +
                 ((Finset.univ.filter (fun e : Fin m => l e = v ∨ r e = v) ×ˢ
                  (Finset.univ : Finset (Fin (deg l r v)))).image (fun q => (Node.port (p := p) v q.2, Node.tok q.1))).card :=
              Finset.card_union_le _ _
          _ ≤ (Finset.univ.filter (fun e : Fin m => l e = v ∨ r e = v) ×ˢ
                (Finset.univ : Finset (Fin (deg l r v)))).card +
              (Finset.univ.filter (fun e : Fin m => l e = v ∨ r e = v) ×ˢ
                (Finset.univ : Finset (Fin (deg l r v)))).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * (deg l r v * deg l r v) := by
              simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin]; unfold deg; omega
      _ = 2 * ∑ v : Fin n, deg l r v * deg l r v := by rw [Finset.mul_sum]
  have hcard_pp_pa : (S_pp ∪ S_pa).card ≤ 2 * ∑ v : Fin n, deg l r v := by
    let T : Finset (Node n m l r p × Node n m l r p) :=
      (Finset.univ : Finset (Fin n)).biUnion fun v =>
        (Finset.univ.filter (fun z : Node n m l r p × Node n m l r p =>
          (∃ j1 j2, z.1 = .port v j1 ∧ z.2 = .port v j2 ∧
            min j1.val j2.val + 1 = max j1.val j2.val ∧
            max j1.val j2.val < dEff l r p v ∧ min j1.val j2.val % 2 = (p v).val) ∨
          (∃ j h, ((z.1 = .port v j ∧ z.2 = .aux v h) ∨ (z.1 = .aux v h ∧ z.2 = .port v j)) ∧
            j.val + 1 = deg l r v)))
    have hsub_pp_pa : S_pp ∪ S_pa ⊆ T := by
      intro z hz
      simp only [Finset.mem_union, S_pp, S_pa, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp only [T, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      rcases hz with ⟨v, j1, j2, h1, h2, h3, h4, h5⟩ | ⟨v, j, h, h1, h2⟩
      · exact ⟨v, Or.inl ⟨j1, j2, h1, h2, h3, h4, h5⟩⟩
      · exact ⟨v, Or.inr ⟨j, h, h1, h2⟩⟩
    calc (S_pp ∪ S_pa).card ≤ T.card := Finset.card_le_card hsub_pp_pa
      _ ≤ ∑ v : Fin n,
          (Finset.univ.filter (fun z : Node n m l r p × Node n m l r p =>
            (∃ j1 j2, z.1 = .port v j1 ∧ z.2 = .port v j2 ∧
              min j1.val j2.val + 1 = max j1.val j2.val ∧
              max j1.val j2.val < dEff l r p v ∧ min j1.val j2.val % 2 = (p v).val) ∨
            (∃ j h, ((z.1 = .port v j ∧ z.2 = .aux v h) ∨ (z.1 = .aux v h ∧ z.2 = .port v j)) ∧
              j.val + 1 = deg l r v))).card := Finset.card_biUnion_le
      _ ≤ ∑ v : Fin n, 2 * deg l r v := by
        apply Finset.sum_le_sum; intro v _
        -- Each z in the filter is uniquely determined by (dir : Bool) and (j : Fin (deg l r v))!
        let f : Bool × Fin (deg l r v) → Node n m l r p × Node n m l r p := fun ⟨b, j⟩ =>
          if h1 : j.val + 1 < dEff l r p v then
            if b then (.port v j, .port v ⟨j.val + 1, lt_of_lt_of_le h1 (dEff_le_deg l r p v)⟩)
            else (.port v ⟨j.val + 1, lt_of_lt_of_le h1 (dEff_le_deg l r p v)⟩, .port v j)
          else if h2 : needAux l r p v then
            if b then (.port v j, .aux v h2) else (.aux v h2, .port v j)
          else (.port v j, .port v j)
        have hsurj : Finset.univ.filter (fun z : Node n m l r p × Node n m l r p =>
            (∃ j1 j2, z.1 = .port v j1 ∧ z.2 = .port v j2 ∧
              min j1.val j2.val + 1 = max j1.val j2.val ∧
              max j1.val j2.val < dEff l r p v ∧ min j1.val j2.val % 2 = (p v).val) ∨
            (∃ j h, ((z.1 = .port v j ∧ z.2 = .aux v h) ∨ (z.1 = .aux v h ∧ z.2 = .port v j)) ∧
              j.val + 1 = deg l r v)) ⊆ Finset.univ.image f := by
          intro ⟨x, y⟩ hxy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hxy ⊢
          rcases hxy with ⟨j1, j2, rfl, rfl, h1, h2, _⟩ | ⟨j, h, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), h1⟩
          · by_cases hlt : j1.val < j2.val
            · have hmin : min j1.val j2.val = j1.val := Nat.min_eq_left (Nat.le_of_lt hlt)
              have hmax : max j1.val j2.val = j2.val := Nat.max_eq_right (Nat.le_of_lt hlt)
              rw [hmin, hmax] at h1
              rw [hmax] at h2
              refine ⟨(true, j1), ?_⟩
              have hj2 : j2 = ⟨j1.val + 1, lt_of_lt_of_le (by omega) (dEff_le_deg l r p v)⟩ :=
                Fin.ext (by dsimp only; omega)
              simp [f, show j1.val + 1 < dEff l r p v by omega, hj2]
            · have hgt : j2.val < j1.val := by omega
              have hmin : min j1.val j2.val = j2.val := Nat.min_eq_right (Nat.le_of_lt hgt)
              have hmax : max j1.val j2.val = j1.val := Nat.max_eq_left (Nat.le_of_lt hgt)
              rw [hmin, hmax] at h1
              rw [hmax] at h2
              refine ⟨(false, j2), ?_⟩
              have hj1 : j1 = ⟨j2.val + 1, lt_of_lt_of_le (by omega) (dEff_le_deg l r p v)⟩ :=
                Fin.ext (by dsimp only; omega)
              simp [f, show j2.val + 1 < dEff l r p v by omega, hj1]
          · have hnot : ¬ (j.val + 1 < dEff l r p v) := by
              have : dEff l r p v = deg l r v - 1 := by simp [dEff, h]
              omega
            refine ⟨(true, j), ?_⟩
            simp [f, hnot, h]
          · have hnot : ¬ (j.val + 1 < dEff l r p v) := by
              have : dEff l r p v = deg l r v - 1 := by simp [dEff, h]
              omega
            refine ⟨(false, j), ?_⟩
            simp [f, hnot, h]
        calc _ ≤ (Finset.univ.image f).card := Finset.card_le_card hsurj
          _ ≤ (Finset.univ : Finset (Bool × Fin (deg l r v))).card := Finset.card_image_le
          _ = 2 * deg l r v := by simp
      _ = 2 * ∑ v : Fin n, deg l r v := by rw [Finset.mul_sum]
  have hcard_cc : S_cc.card ≤ 2 * n := by
    let f : Fin n × Bool → Node n m l r p × Node n m l r p := fun ⟨v, b⟩ => (.chk v b, .chk v (!b))
    have hsub_cc : S_cc ⊆ Finset.univ.image f := by
      intro ⟨x, y⟩ hxy
      simp only [S_cc, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hxy ⊢
      rcases hxy with ⟨v, b1, b2, rfl, rfl, hne⟩
      refine ⟨(v, b1), ?_⟩
      have hb2 : b2 = !b1 := by cases b1 <;> cases b2 <;> simp_all
      simp [f, hb2]
    calc S_cc.card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub_cc
      _ ≤ (Finset.univ : Finset (Fin n × Bool)).card := Finset.card_image_le
      _ = 2 * n := by simp [mul_comm]
  calc S.card ≤ (((S_tp ∪ S_pp) ∪ S_pa) ∪ S_cc).card := Finset.card_le_card hsub
    _ = ((S_tp ∪ (S_pp ∪ S_pa)) ∪ S_cc).card := by rw [Finset.union_assoc S_tp S_pp S_pa]
    _ ≤ (S_tp ∪ (S_pp ∪ S_pa)).card + S_cc.card := Finset.card_union_le _ _
    _ ≤ S_tp.card + (S_pp ∪ S_pa).card + S_cc.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 2 * (∑ v : Fin n, deg l r v * deg l r v) + 2 * (∑ v : Fin n, deg l r v) + 2 * n :=
      Nat.add_le_add (Nat.add_le_add hcard_tp hcard_pp_pa) hcard_cc
    _ = 2 * ((∑ v : Fin n, deg l r v * (deg l r v + 1)) + n) := by
      have hdist : (∑ v : Fin n, deg l r v * (deg l r v + 1)) =
          (∑ v : Fin n, deg l r v * deg l r v) + (∑ v : Fin n, deg l r v) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro v _; ring
      rw [hdist]; ring

lemma card_lt_pair_of_symm {s : Nat} (R : Fin s → Fin s → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x) :
    2 * (Finset.univ.filter (fun z : Fin s × Fin s => z.1.val < z.2.val ∧ R z.1 z.2)).card =
    (Finset.univ.filter (fun z : Fin s × Fin s => R z.1 z.2)).card := by
  let A := Finset.univ.filter (fun z : Fin s × Fin s => z.1.val < z.2.val ∧ R z.1 z.2)
  let B := Finset.univ.filter (fun z : Fin s × Fin s => z.2.val < z.1.val ∧ R z.1 z.2)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro z hzA hzB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hzA hzB
    omega
  have hunion : A ∪ B = Finset.univ.filter (fun z : Fin s × Fin s => R z.1 z.2) := by
    ext ⟨x, y⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      have hne : x.val ≠ y.val := fun heq => hirrefl x (by have hxy : x = y := Fin.ext heq; rwa [← hxy] at h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hlt, h⟩
      · exact Or.inr ⟨hgt, h⟩
  have hcardAB : A.card = B.card := by
    refine Finset.card_bij (fun z _ => (z.2, z.1)) ?_ ?_ ?_
    · intro ⟨x, y⟩ hz
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact ⟨hz.1, (hsymm x y).mp hz.2⟩
    · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro ⟨x, y⟩ hz
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact ⟨(y, x), ⟨hz.1, (hsymm x y).mp hz.2⟩, rfl⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcardAB]; omega

lemma even_card_of_fpf_invol {α : Type} [DecidableEq α] (S : Finset α)
    (f : α → α) (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x) :
    S.card % 2 = 0 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    by_cases hemp : S = ∅
    · subst hemp; simp at hn; omega
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let y := f x
      have hy : y ∈ S := hmem x hx
      have hxy : y ≠ x := hne x hx
      let S' := (S.erase x).erase y
      have hy_ex : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy, hy⟩
      have hcard' : S'.card + 2 = S.card := by
        have h1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hy_ex
        have h2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hmem' : ∀ z ∈ S', f z ∈ S' := by
        intro z hz
        simp only [S', Finset.mem_erase] at hz ⊢
        refine ⟨?_, ?_, hmem z hz.2.2⟩
        · intro heq; have := congrArg f heq; rw [hinv z hz.2.2] at this
          exact hz.2.1 (this.trans (hinv x hx))
        · intro heq; have := congrArg f heq; rw [hinv z hz.2.2] at this
          exact hz.1 this
      have hsub : S' ⊆ S := (Finset.erase_subset y _).trans (Finset.erase_subset x S)
      have hrec := ih S'.card (by omega) S' hmem' (fun z hz => hinv z (hsub hz))
        (fun z hz => hne z (hsub hz)) rfl
      omega

end PEqualNP.Outside.L_lib_25649

theorem PEqualNP.Outside.L_lib_25649 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (n m : Nat) (l r : Fin m → Fin n) (p : Fin n → Fin 2), (∀ e, l e ≠ r e) →
    let deg := fun v => (Finset.univ.filter (fun e => l e = v ∨ r e = v)).card
    let Tag := Bool ⊕ (Fin n × Finset (Fin 3))
    ∃ (s : Nat) (lab : Fin s → Fin s → Tag) (token : Fin m → Fin s)
      (owner : Fin s → Option (Fin n)),
      s ≤ 3*m+3*n ∧ Function.Injective token ∧ (∀ e, owner (token e) = none) ∧
      (∀ x y, lab x y = lab y x) ∧ (∀ x, lab x x = Sum.inl false) ∧
      (Finset.univ.filter (fun z : Fin s × Fin s =>
        z.1.val < z.2.val ∧ lab z.1 z.2 ≠ Sum.inl false)).card ≤
        (∑ v : Fin n, deg v * (deg v+1)) + m+2*n ∧
      ∀ L : Fin n → Fin 3 → Bool,
        let ok := fun v (k : Nat) => k ≤ deg v ∧ k % 2 = (p v).val ∧
          L v (Fin.ofNat 3 (2*k) - Fin.ofNat 3 (deg v)) = true
        let enabled := fun x y => Sum.elim (fun b => b = true)
          (fun q : Fin n × Finset (Fin 3) => ∃ h ∈ q.2, L q.1 h = true) (lab x y)
        let pm := fun (f : Fin s → Fin s) => ∀ x, f (f x) = x ∧ enabled x (f x)
        (∀ f, pm f → ∀ e, owner (f (token e)) = some (l e) ∨
          owner (f (token e)) = some (r e)) ∧
        ∀ dir : Fin m → Bool,
          let cnt := fun v => (Finset.univ.filter (fun e =>
            (if dir e then l e else r e) = v)).card
          (∀ v, cnt v % 2 = (p v).val ∧
            ∃ a b : Nat, ok v a ∧ ok v b ∧ a ≤ cnt v ∧ cnt v ≤ b) ↔
            ∃ f : Fin s → Fin s, pm f ∧ ∀ e,
              owner (f (token e)) = some (if dir e then l e else r e)
  := by
  classical
  intro n m l r p hlr
  dsimp only
  letI := PEqualNP.Outside.L_lib_25649.instFintypeNode n m l r p
  let s := Fintype.card (PEqualNP.Outside.L_lib_25649.Node n m l r p)
  let eqN : PEqualNP.Outside.L_lib_25649.Node n m l r p ≃ Fin s := Fintype.equivFin _
  refine ⟨s,
    fun x y => PEqualNP.Outside.L_lib_25649.labNode l r p (eqN.symm x) (eqN.symm y),
    fun e => eqN (.tok e),
    fun x => PEqualNP.Outside.L_lib_25649.ownerNode (eqN.symm x),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact PEqualNP.Outside.L_lib_25649.card_node_le l r p hlr
  · intro e1 e2 heq
    have h1 := eqN.injective heq
    cases h1; rfl
  · intro e
    simp [PEqualNP.Outside.L_lib_25649.ownerNode]
  · intro x y
    exact PEqualNP.Outside.L_lib_25649.labNode_symm l r p _ _
  · intro x
    exact PEqualNP.Outside.L_lib_25649.labNode_refl l r p _
  · have hsymm : ∀ x y : Fin s,
        (PEqualNP.Outside.L_lib_25649.labNode l r p (eqN.symm x) (eqN.symm y) ≠ Sum.inl false) ↔
        (PEqualNP.Outside.L_lib_25649.labNode l r p (eqN.symm y) (eqN.symm x) ≠ Sum.inl false) := by
      intro x y; rw [PEqualNP.Outside.L_lib_25649.labNode_symm]
    have hirrefl : ∀ x : Fin s,
        ¬ (PEqualNP.Outside.L_lib_25649.labNode l r p (eqN.symm x) (eqN.symm x) ≠ Sum.inl false) := by
      intro x; rw [PEqualNP.Outside.L_lib_25649.labNode_refl]; exact not_not.mpr rfl
    have h2 := PEqualNP.Outside.L_lib_25649.card_lt_pair_of_symm
      (fun x y : Fin s => PEqualNP.Outside.L_lib_25649.labNode l r p (eqN.symm x) (eqN.symm y) ≠ Sum.inl false)
      hsymm hirrefl
    have hbij : (Finset.univ.filter (fun z : Fin s × Fin s =>
        PEqualNP.Outside.L_lib_25649.labNode l r p (eqN.symm z.1) (eqN.symm z.2) ≠ Sum.inl false)).card =
        (Finset.univ.filter (fun z : PEqualNP.Outside.L_lib_25649.Node n m l r p × PEqualNP.Outside.L_lib_25649.Node n m l r p =>
        PEqualNP.Outside.L_lib_25649.labNode l r p z.1 z.2 ≠ Sum.inl false)).card := by
      refine Finset.card_bij (fun z _ => (eqN.symm z.1, eqN.symm z.2)) ?_ ?_ ?_
      · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz
      · intro z1 _ z2 _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (eqN.symm.injective heq.1) (eqN.symm.injective heq.2)
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact ⟨(eqN z.1, eqN z.2), by simpa using hz, by simp⟩
    have hbound := PEqualNP.Outside.L_lib_25649.active_ordered_card_le l r p
    have hfin : (Finset.univ.filter (fun z : Fin s × Fin s =>
        z.1.val < z.2.val ∧
        PEqualNP.Outside.L_lib_25649.labNode l r p (eqN.symm z.1) (eqN.symm z.2) ≠ Sum.inl false)).card ≤
        (∑ v : Fin n, PEqualNP.Outside.L_lib_25649.deg l r v * (PEqualNP.Outside.L_lib_25649.deg l r v + 1)) + n := by
      omega
    have hfin' : (Finset.univ.filter (fun z : Fin s × Fin s =>
        z.1.val < z.2.val ∧
        PEqualNP.Outside.L_lib_25649.labNode l r p (eqN.symm z.1) (eqN.symm z.2) ≠ Sum.inl false)).card ≤
        (∑ v : Fin n, PEqualNP.Outside.L_lib_25649.deg l r v * (PEqualNP.Outside.L_lib_25649.deg l r v + 1)) + m + 2 * n := by
      omega
    convert hfin' using 2
    · apply Finset.filter_congr_decidable
    · congr 1
      apply Finset.sum_congr rfl; intro v _
      have hd : (@Finset.filter (Fin m) (fun e => l e = v ∨ r e = v)
          (fun _ => Classical.propDecidable _) Finset.univ).card = PEqualNP.Outside.L_lib_25649.deg l r v := by
        unfold PEqualNP.Outside.L_lib_25649.deg; congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hd]
  · intro L
    dsimp only
    let enNode : PEqualNP.Outside.L_lib_25649.Node n m l r p → PEqualNP.Outside.L_lib_25649.Node n m l r p → Prop :=
      fun x y => Sum.elim (fun b => b = true)
        (fun q : Fin n × Finset (Fin 3) => ∃ h ∈ q.2, L q.1 h = true)
        (PEqualNP.Outside.L_lib_25649.labNode l r p x y)
    have hen_tok : ∀ e y, enNode (.tok e) y →
        ∃ v j, y = .port v j ∧ (l e = v ∨ r e = v) ∧ j.val < PEqualNP.Outside.L_lib_25649.dEff l r p v ∧
          ∃ b : Nat, b ≤ PEqualNP.Outside.L_lib_25649.deg l r v ∧ b % 2 = (p v).val ∧
            L v (Fin.ofNat 3 (2 * b) - Fin.ofNat 3 (PEqualNP.Outside.L_lib_25649.deg l r v)) = true ∧ j.val < b := by
      intro e y hy
      cases y with
      | tok _ => simp [enNode, PEqualNP.Outside.L_lib_25649.labNode] at hy
      | chk _ _ => simp [enNode, PEqualNP.Outside.L_lib_25649.labNode] at hy
      | aux _ _ => simp [enNode, PEqualNP.Outside.L_lib_25649.labNode] at hy
      | port v j =>
        simp only [enNode, PEqualNP.Outside.L_lib_25649.labNode] at hy
        split_ifs at hy with hc
        · simp only [Sum.elim_inr] at hy
          rw [PEqualNP.Outside.L_lib_25649.mem_colorSet_iff] at hy
          exact ⟨v, j, rfl, hc.1, hc.2, hy⟩
        · simp at hy
    constructor
    · intro f hf e
      have he := (hf (eqN (.tok e))).2
      have hy : enNode (.tok e) (eqN.symm (f (eqN (.tok e)))) := by simpa [enNode] using he
      rcases hen_tok e _ hy with ⟨v, j, hport, hlr_v, _, _⟩
      rw [hport]; simp only [PEqualNP.Outside.L_lib_25649.ownerNode]
      rcases hlr_v with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro dir
      let okV : Fin n → Nat → Prop := fun v k =>
        k ≤ PEqualNP.Outside.L_lib_25649.deg l r v ∧ k % 2 = (p v).val ∧
        L v (Fin.ofNat 3 (2 * k) - Fin.ofNat 3 (PEqualNP.Outside.L_lib_25649.deg l r v)) = true
      let cntV : Fin n → Nat := fun v =>
        (Finset.univ.filter (fun e : Fin m => (if dir e then l e else r e) = v)).card
      have hite : ∀ e : Fin m,
          @ite (Fin n) (dir e = true) (Classical.propDecidable _) (l e) (r e) =
          (if dir e then l e else r e) := fun e => by
        by_cases h : dir e = true <;> simp [h]
      have hcnt_stmt : ∀ v : Fin n,
          (@Finset.filter (Fin m)
            (fun e => @ite (Fin n) (dir e = true) (Classical.propDecidable _) (l e) (r e) = v)
            (fun _ => Classical.propDecidable _) Finset.univ).card = cntV v := by
        intro v; dsimp only [cntV]; congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hite]
      have hdeg_stmt : ∀ v : Fin n,
          (@Finset.filter (Fin m) (fun e => l e = v ∨ r e = v)
            (fun _ => Classical.propDecidable _) Finset.univ).card = PEqualNP.Outside.L_lib_25649.deg l r v := by
        intro v; unfold PEqualNP.Outside.L_lib_25649.deg; congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hcond
        simp_rw [hcnt_stmt, hdeg_stmt] at hcond
        -- Build fNode directly!
        have hcnt_le_deg : ∀ v, cntV v ≤ PEqualNP.Outside.L_lib_25649.deg l r v := by
          intro v; apply Finset.card_le_card; intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          split_ifs at he
          · exact Or.inl he
          · exact Or.inr he
        have hcnt_le_dEff : ∀ v, cntV v ≤ PEqualNP.Outside.L_lib_25649.dEff l r p v := by
          intro v
          have hc := hcnt_le_deg v
          have hp := (hcond v).1
          unfold PEqualNP.Outside.L_lib_25649.dEff PEqualNP.Outside.L_lib_25649.needAux
          split_ifs with hna
          · omega
          · exact hc
        have hdEff_par : ∀ v, PEqualNP.Outside.L_lib_25649.dEff l r p v % 2 = (p v).val := by
          intro v
          apply PEqualNP.Outside.L_lib_25649.dEff_parity
          rcases (hcond v).2 with ⟨a, _, ha, _, _, _⟩
          by_cases hd0 : PEqualNP.Outside.L_lib_25649.deg l r v = 0
          · right; have := ha.1; have := ha.2.1; omega
          · left; omega
        -- Equivalence between incoming edges at v and Fin (cntV v)
        let incV (v : Fin n) := Finset.univ.filter (fun e : Fin m => (if dir e then l e else r e) = v)
        let idxV (v : Fin n) : {e : Fin m // e ∈ incV v} ≃ Fin (cntV v) :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]))
        let fNode : PEqualNP.Outside.L_lib_25649.Node n m l r p → PEqualNP.Outside.L_lib_25649.Node n m l r p := fun x =>
          match x with
          | .tok e =>
            let v := if dir e then l e else r e
            let he : e ∈ incV v := by simp [incV, v]
            let j := (idxV v ⟨e, he⟩).val
            .port v ⟨j, lt_of_lt_of_le (idxV v ⟨e, he⟩).isLt (hcnt_le_deg v)⟩
          | .port v j =>
            if hj : j.val < cntV v then
              .tok ((idxV v).symm ⟨j.val, hj⟩).1
            else if hj' : j.val < PEqualNP.Outside.L_lib_25649.dEff l r p v then
              if hjp : j.val % 2 = (p v).val then
                .port v ⟨j.val + 1, lt_of_lt_of_le (by have := hdEff_par v; omega) (PEqualNP.Outside.L_lib_25649.dEff_le_deg l r p v)⟩
              else
                .port v ⟨j.val - 1, by omega⟩
            else
              .aux v (by
                unfold PEqualNP.Outside.L_lib_25649.dEff at hj'
                by_cases hna : PEqualNP.Outside.L_lib_25649.needAux l r p v
                · exact hna
                · simp [hna, j.isLt] at hj')
          | .aux v h =>
            .port v ⟨PEqualNP.Outside.L_lib_25649.deg l r v - 1, by have := h.2; omega⟩
          | .chk v b => .chk v (!b)
        refine ⟨fun x => eqN (fNode (eqN.symm x)), ?_, ?_⟩
        · intro x
          set u := eqN.symm x
          have hfinv : fNode (fNode u) = u ∧ enNode u (fNode u) := by
            cases u with
            | tok e =>
              set v := if dir e then l e else r e
              have he : e ∈ incV v := by simp [incV, v]
              set j := idxV v ⟨e, he⟩
              have hjlt : j.val < cntV v := j.isLt
              have hjdEff : j.val < PEqualNP.Outside.L_lib_25649.dEff l r p v :=
                lt_of_lt_of_le hjlt (hcnt_le_dEff v)
              constructor
              · simp only [fNode, v, j, hjlt, ↓reduceDIte]
                have hsym : ((idxV v).symm j).1 = e := by
                  have := (idxV v).symm_apply_apply ⟨e, he⟩
                  exact congrArg Subtype.val this
                rw [hsym]
              · simp only [fNode, enNode, PEqualNP.Outside.L_lib_25649.labNode]
                have hlr_v : l e = v ∨ r e = v := by
                  dsimp only [v]; split_ifs <;> simp
                have hcond_if : (l e = v ∨ r e = v) ∧ j.val < PEqualNP.Outside.L_lib_25649.dEff l r p v :=
                  ⟨hlr_v, hjdEff⟩
                change Sum.elim (fun b => b = true) (fun q => ∃ h ∈ q.2, L q.1 h = true)
                  (if (l e = v ∨ r e = v) ∧ j.val < PEqualNP.Outside.L_lib_25649.dEff l r p v then
                    Sum.inr (v, PEqualNP.Outside.L_lib_25649.colorSet (PEqualNP.Outside.L_lib_25649.deg l r v) (p v).val (fun k => j.val < k))
                  else Sum.inl false)
                rw [ite_cond_eq_true _ _ (eq_true hcond_if)]
                dsimp only [Sum.elim]
                rw [PEqualNP.Outside.L_lib_25649.mem_colorSet_iff]
                rcases (hcond v).2 with ⟨_, b, _, hb, _, hcb⟩
                exact ⟨b, hb.1, hb.2.1, hb.2.2, lt_of_lt_of_le hjlt hcb⟩
            | port v j =>
              by_cases hj : j.val < cntV v
              · set eSub := (idxV v).symm ⟨j.val, hj⟩
                have hev : (if dir eSub.1 then l eSub.1 else r eSub.1) = v := by
                  have hmem := eSub.2
                  simp only [incV, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                  exact hmem
                have hjdEff : j.val < PEqualNP.Outside.L_lib_25649.dEff l r p v :=
                  lt_of_lt_of_le hj (hcnt_le_dEff v)
                constructor
                · simp only [fNode, hj, ↓reduceDIte]
                  have hport_eq : ∀ (v1 v2 : Fin n) (hv : v1 = v2)
                      (j1 : Fin (PEqualNP.Outside.L_lib_25649.deg l r v1)) (j2 : Fin (PEqualNP.Outside.L_lib_25649.deg l r v2)),
                      j1.val = j2.val → PEqualNP.Outside.L_lib_25649.Node.port (p := p) v1 j1 = .port v2 j2 := by
                    rintro v1 _ rfl j1 j2 hval; congr 1; exact Fin.ext hval
                  apply hport_eq _ _ hev
                  dsimp only
                  have hval_eq : ∀ (v1 : Fin n) (hv : v1 = v) (hmem : eSub.1 ∈ incV v1),
                      (idxV v1 ⟨eSub.1, hmem⟩).val = j.val := by
                    intro v1 hv hmem; cases hv
                    have hsub : (⟨eSub.1, hmem⟩ : {e : Fin m // e ∈ incV v}) = eSub := rfl
                    rw [hsub]
                    exact congrArg Fin.val ((idxV v).apply_symm_apply ⟨j.val, hj⟩)
                  exact hval_eq _ hev _
                · simp only [fNode, hj, ↓reduceDIte, enNode, PEqualNP.Outside.L_lib_25649.labNode]
                  have hlr_v : l eSub.1 = v ∨ r eSub.1 = v := by
                    split_ifs at hev <;> simp [hev]
                  split_ifs with hc
                  · dsimp only [Sum.elim]
                    rw [PEqualNP.Outside.L_lib_25649.mem_colorSet_iff]
                    rcases (hcond v).2 with ⟨_, b, _, hb, _, hcb⟩
                    exact ⟨b, hb.1, hb.2.1, hb.2.2, lt_of_lt_of_le hj hcb⟩
                  · exact absurd ⟨hlr_v, hjdEff⟩ hc
              · by_cases hj' : j.val < PEqualNP.Outside.L_lib_25649.dEff l r p v
                · have hpar := hdEff_par v
                  have hcp := (hcond v).1
                  have hp2 : (p v).val < 2 := (p v).isLt
                  by_cases hjp : j.val % 2 = (p v).val
                  · have hj1_lt : j.val + 1 < PEqualNP.Outside.L_lib_25649.dEff l r p v := by omega
                    have hj1_ge : ¬ (j.val + 1 < cntV v) := by omega
                    have hj1_par : ¬ ((j.val + 1) % 2 = (p v).val) := by omega
                    constructor
                    · simp only [fNode, hj, hj', hjp, ↓reduceDIte, hj1_ge, hj1_lt, hj1_par]
                      congr 1
                    · simp only [fNode, hj, hj', hjp, ↓reduceDIte, enNode, PEqualNP.Outside.L_lib_25649.labNode]
                      have hmin : min j.val (j.val + 1) = j.val := Nat.min_eq_left (Nat.le_succ _)
                      have hmax : max j.val (j.val + 1) = j.val + 1 := Nat.max_eq_right (Nat.le_succ _)
                      simp only [hmin, hmax, hj1_lt, hjp, and_self, ↓reduceIte, Sum.elim_inr]
                      rw [PEqualNP.Outside.L_lib_25649.mem_colorSet_iff]
                      rcases (hcond v).2 with ⟨a, _, ha, _, hac, _⟩
                      exact ⟨a, ha.1, ha.2.1, ha.2.2, by omega⟩
                  · have hj_gt : cntV v < j.val := by omega
                    have hj1_ge : ¬ (j.val - 1 < cntV v) := by omega
                    have hj1_lt : j.val - 1 < PEqualNP.Outside.L_lib_25649.dEff l r p v := by omega
                    have hj1_par : (j.val - 1) % 2 = (p v).val := by omega
                    constructor
                    · simp only [fNode, hj, hj', hjp, ↓reduceDIte, hj1_ge, hj1_lt, hj1_par]
                      congr 1; apply Fin.ext; dsimp only; omega
                    · simp only [fNode, hj, hj', hjp, ↓reduceDIte, enNode, PEqualNP.Outside.L_lib_25649.labNode]
                      have hmin : min j.val (j.val - 1) = j.val - 1 := Nat.min_eq_right (Nat.sub_le _ _)
                      have hmax : max j.val (j.val - 1) = j.val := Nat.max_eq_left (Nat.sub_le _ _)
                      have hsucc : j.val - 1 + 1 = j.val := by omega
                      simp only [hmin, hmax, hsucc, hj', hj1_par, and_self, ↓reduceIte, Sum.elim_inr]
                      rw [PEqualNP.Outside.L_lib_25649.mem_colorSet_iff]
                      rcases (hcond v).2 with ⟨a, _, ha, _, hac, _⟩
                      exact ⟨a, ha.1, ha.2.1, ha.2.2, by omega⟩
                · have hna : PEqualNP.Outside.L_lib_25649.needAux l r p v := by
                    unfold PEqualNP.Outside.L_lib_25649.dEff at hj'
                    by_cases h : PEqualNP.Outside.L_lib_25649.needAux l r p v
                    · exact h
                    · simp [h, j.isLt] at hj'
                  have hj_eq : j.val = PEqualNP.Outside.L_lib_25649.deg l r v - 1 := by
                    have hd : PEqualNP.Outside.L_lib_25649.dEff l r p v = PEqualNP.Outside.L_lib_25649.deg l r v - 1 := by
                      simp [PEqualNP.Outside.L_lib_25649.dEff, hna]
                    have := j.isLt; omega
                  constructor
                  · simp only [fNode, hj, hj', ↓reduceDIte]
                    congr 1; apply Fin.ext; exact hj_eq.symm
                  · simp only [fNode, hj, hj', ↓reduceDIte, enNode, PEqualNP.Outside.L_lib_25649.labNode]
                    have h1 : j.val + 1 = PEqualNP.Outside.L_lib_25649.deg l r v := by have := hna.2; omega
                    simp [h1]
            | aux v h =>
              have hlt : PEqualNP.Outside.L_lib_25649.deg l r v - 1 < PEqualNP.Outside.L_lib_25649.deg l r v := by
                have := h.2; omega
              have hd : PEqualNP.Outside.L_lib_25649.dEff l r p v = PEqualNP.Outside.L_lib_25649.deg l r v - 1 := by
                simp [PEqualNP.Outside.L_lib_25649.dEff, h]
              have hnc : ¬ (PEqualNP.Outside.L_lib_25649.deg l r v - 1 < cntV v) := by
                have := hcnt_le_dEff v; omega
              have hnd : ¬ (PEqualNP.Outside.L_lib_25649.deg l r v - 1 < PEqualNP.Outside.L_lib_25649.dEff l r p v) := by omega
              constructor
              · simp only [fNode, hnc, hnd, ↓reduceDIte]
              · simp only [fNode, enNode, PEqualNP.Outside.L_lib_25649.labNode]
                have h1 : PEqualNP.Outside.L_lib_25649.deg l r v - 1 + 1 = PEqualNP.Outside.L_lib_25649.deg l r v := by
                  have := h.2; omega
                simp [h1]
            | chk v b =>
              constructor
              · simp [fNode]
              · simp only [fNode, enNode, PEqualNP.Outside.L_lib_25649.labNode]
                have hne : b ≠ !b := by cases b <;> decide
                split_ifs with hc
                · dsimp only [Sum.elim]
                  rw [PEqualNP.Outside.L_lib_25649.mem_colorSet_iff]
                  rcases (hcond v).2 with ⟨a, _, ha, _, _, _⟩
                  exact ⟨a, ha.1, ha.2.1, ha.2.2, trivial⟩
                · exact absurd ⟨trivial, hne⟩ hc
          refine ⟨?_, ?_⟩
          · simp only [Equiv.symm_apply_apply]; rw [hfinv.1]; simp [u]
          · simpa [enNode, u] using hfinv.2
        · intro e
          simp only [Equiv.symm_apply_apply, fNode, PEqualNP.Outside.L_lib_25649.ownerNode, hite]
      · rintro ⟨f, hf, hdir⟩ v
        simp_rw [hite] at hdir
        let fN : PEqualNP.Outside.L_lib_25649.Node n m l r p → PEqualNP.Outside.L_lib_25649.Node n m l r p :=
          fun u => eqN.symm (f (eqN u))
        have hfN_inv : ∀ u, fN (fN u) = u := by
          intro u; simp only [fN, Equiv.apply_symm_apply]; rw [(hf (eqN u)).1]; simp
        have hfN_en : ∀ u, enNode u (fN u) := by
          intro u; simpa [fN, enNode] using (hf (eqN u)).2
        -- 1. From chk v false, ∃ k, okV v k
        have hex_ok : ∃ k, okV v k := by
          have hchk := hfN_en (.chk v false)
          cases hfc : fN (.chk v false) with
          | tok _ => rw [hfc] at hchk; simp [enNode, PEqualNP.Outside.L_lib_25649.labNode] at hchk
          | port _ _ => rw [hfc] at hchk; simp [enNode, PEqualNP.Outside.L_lib_25649.labNode] at hchk
          | aux _ _ => rw [hfc] at hchk; simp [enNode, PEqualNP.Outside.L_lib_25649.labNode] at hchk
          | chk v' b' =>
            rw [hfc] at hchk
            simp only [enNode, PEqualNP.Outside.L_lib_25649.labNode] at hchk
            split_ifs at hchk with hc
            · simp only [Sum.elim_inr] at hchk
              rw [PEqualNP.Outside.L_lib_25649.mem_colorSet_iff] at hchk
              rcases hchk with ⟨k, hk1, hk2, hk3, _⟩
              exact ⟨k, hk1, hk2, hk3⟩
            · simp at hchk
        have hdEff_par : PEqualNP.Outside.L_lib_25649.dEff l r p v % 2 = (p v).val := by
          apply PEqualNP.Outside.L_lib_25649.dEff_parity
          rcases hex_ok with ⟨k, hk1, hk2, _⟩
          by_cases hd0 : PEqualNP.Outside.L_lib_25649.deg l r v = 0
          · right; omega
          · left; omega
        -- 2. Tokens directed to v map injectively into M_v ⊆ Fin (dEff v)
        let incV := Finset.univ.filter (fun e : Fin m => (if dir e then l e else r e) = v)
        let Mv := Finset.univ.filter (fun j : Fin (PEqualNP.Outside.L_lib_25649.dEff l r p v) =>
          ∃ e : Fin m, fN (.tok e) = .port v ⟨j.val, lt_of_lt_of_le j.isLt (PEqualNP.Outside.L_lib_25649.dEff_le_deg l r p v)⟩)
        have htok_to_port : ∀ e ∈ incV, ∃ j : Fin (PEqualNP.Outside.L_lib_25649.dEff l r p v),
            fN (.tok e) = .port v ⟨j.val, lt_of_lt_of_le j.isLt (PEqualNP.Outside.L_lib_25649.dEff_le_deg l r p v)⟩ ∧
            ∃ b, okV v b ∧ j.val < b := by
          intro e he
          simp only [incV, Finset.mem_filter, Finset.mem_univ, true_and] at he
          rcases hen_tok e (fN (.tok e)) (hfN_en (.tok e)) with ⟨v', j, hport, _, hjdEff, b, hb1, hb2, hb3, hjb⟩
          have hown := hdir e
          have hown' : PEqualNP.Outside.L_lib_25649.ownerNode (fN (.tok e)) = some v := by
            simpa [fN, he] using hown
          rw [hport, PEqualNP.Outside.L_lib_25649.ownerNode] at hown'
          have hv' : v' = v := Option.some.inj hown'
          subst hv'
          exact ⟨⟨j.val, hjdEff⟩, hport, b, ⟨hb1, hb2, hb3⟩, hjb⟩
        have hMv_card : Mv.card = cntV v := by
          symm
          refine Finset.card_bij (fun e he => (htok_to_port e he).choose) ?_ ?_ ?_
          · intro e he
            simp only [Mv, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨e, (htok_to_port e he).choose_spec.1⟩
          · intro e1 he1 e2 he2 heq
            have h1 := (htok_to_port e1 he1).choose_spec.1
            have h2 := (htok_to_port e2 he2).choose_spec.1
            rw [heq] at h1
            have hfeq : fN (.tok e1) = fN (.tok e2) := h1.trans h2.symm
            have := congrArg fN hfeq
            rw [hfN_inv, hfN_inv] at this
            cases this; rfl
          · intro j hj
            simp only [Mv, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rcases hj with ⟨e, heq⟩
            have he_inc : e ∈ incV := by
              simp only [incV, Finset.mem_filter, Finset.mem_univ, true_and]
              have hown := hdir e
              have hown' : PEqualNP.Outside.L_lib_25649.ownerNode (fN (.tok e)) = some (if dir e then l e else r e) := by
                simpa [fN] using hown
              rw [heq, PEqualNP.Outside.L_lib_25649.ownerNode] at hown'
              exact (Option.some.inj hown').symm
            refine ⟨e, he_inc, ?_⟩
            have h1 := (htok_to_port e he_inc).choose_spec.1
            have h2 : PEqualNP.Outside.L_lib_25649.Node.port (p := p) v
                ⟨j.val, lt_of_lt_of_le j.isLt (PEqualNP.Outside.L_lib_25649.dEff_le_deg l r p v)⟩ =
                .port v ⟨(htok_to_port e he_inc).choose.val,
                  lt_of_lt_of_le (htok_to_port e he_inc).choose.isLt (PEqualNP.Outside.L_lib_25649.dEff_le_deg l r p v)⟩ :=
              heq.symm.trans h1
            injection h2 with _ hfin
            exact Fin.ext (congrArg Fin.val hfin).symm
        -- 3. Complement Uv = univ \ Mv has a fixed-point-free involution, so Uv.card % 2 = 0!
        let Uv := Finset.univ.filter (fun j : Fin (PEqualNP.Outside.L_lib_25649.dEff l r p v) => j ∉ Mv)
        have hUv_port : ∀ j ∈ Uv, ∃ j' : Fin (PEqualNP.Outside.L_lib_25649.dEff l r p v),
            fN (.port v ⟨j.val, lt_of_lt_of_le j.isLt (PEqualNP.Outside.L_lib_25649.dEff_le_deg l r p v)⟩) =
              .port v ⟨j'.val, lt_of_lt_of_le j'.isLt (PEqualNP.Outside.L_lib_25649.dEff_le_deg l r p v)⟩ ∧
            j' ≠ j ∧ j' ∈ Uv ∧
            ∃ a, okV v a ∧ a ≤ min j.val j'.val := by
          intro j hj
          simp only [Uv, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hen := hfN_en (.port v ⟨j.val, lt_of_lt_of_le j.isLt (PEqualNP.Outside.L_lib_25649.dEff_le_deg l r p v)⟩)
          cases hfp : fN (.port v ⟨j.val, lt_of_lt_of_le j.isLt (PEqualNP.Outside.L_lib_25649.dEff_le_deg l r p v)⟩) with
          | tok e =>
            exfalso; apply hj
            simp only [Mv, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨e, by rw [← hfp, hfN_inv]⟩
          | chk _ _ => rw [hfp] at hen; simp [enNode, PEqualNP.Outside.L_lib_25649.labNode] at hen
          | aux v' hna =>
            rw [hfp] at hen; simp only [enNode, PEqualNP.Outside.L_lib_25649.labNode] at hen
            split_ifs at hen with hc
            · rcases hc with ⟨rfl, h1⟩
              have hd : PEqualNP.Outside.L_lib_25649.dEff l r p v = PEqualNP.Outside.L_lib_25649.deg l r v - 1 := by
                simp [PEqualNP.Outside.L_lib_25649.dEff, hna]
              have := j.isLt; omega
            · simp at hen
          | port v' j' =>
            rw [hfp] at hen; simp only [enNode, PEqualNP.Outside.L_lib_25649.labNode] at hen
            split_ifs at hen with hc
            · rcases hc with ⟨rfl, h1, h2, _⟩
              simp only [Sum.elim_inr] at hen
              rw [PEqualNP.Outside.L_lib_25649.mem_colorSet_iff] at hen
              rcases hen with ⟨a, ha1, ha2, ha3, hale⟩
              have hj'_lt : j'.val < PEqualNP.Outside.L_lib_25649.dEff l r p v := by omega
              have hne : (⟨j'.val, hj'_lt⟩ : Fin (PEqualNP.Outside.L_lib_25649.dEff l r p v)) ≠ j := by
                intro heq
                have hval : j'.val = j.val := congrArg Fin.val heq
                rw [hval] at h1; simp at h1
              have hj'_Uv : (⟨j'.val, hj'_lt⟩ : Fin (PEqualNP.Outside.L_lib_25649.dEff l r p v)) ∈ Uv := by
                simp only [Uv, Finset.mem_filter, Finset.mem_univ, true_and, Mv]
                rintro ⟨e, heq⟩
                have := congrArg fN heq
                rw [hfN_inv] at this
                have hfp' : fN (.port v ⟨j'.val, lt_of_lt_of_le hj'_lt (PEqualNP.Outside.L_lib_25649.dEff_le_deg l r p v)⟩) =
                    .port v ⟨j.val, lt_of_lt_of_le j.isLt (PEqualNP.Outside.L_lib_25649.dEff_le_deg l r p v)⟩ := by
                  rw [← hfp, hfN_inv]
                rw [hfp'] at this
                cases this
              exact ⟨⟨j'.val, hj'_lt⟩, rfl, hne, hj'_Uv, a, ⟨ha1, ha2, ha3⟩, hale⟩
            · simp at hen
        have hUv_even : Uv.card % 2 = 0 := by
          let g : Fin (PEqualNP.Outside.L_lib_25649.dEff l r p v) → Fin (PEqualNP.Outside.L_lib_25649.dEff l r p v) :=
            fun j => if hj : j ∈ Uv then (hUv_port j hj).choose else j
          apply PEqualNP.Outside.L_lib_25649.even_card_of_fpf_invol Uv g
          · intro j hj; simp only [g, hj, ↓reduceDIte]; exact (hUv_port j hj).choose_spec.2.2.1
          · intro j hj
            simp only [g, hj, ↓reduceDIte]
            set j' := (hUv_port j hj).choose
            have hj' : j' ∈ Uv := (hUv_port j hj).choose_spec.2.2.1
            simp only [hj', ↓reduceDIte]
            have h1 := (hUv_port j hj).choose_spec.1
            have h2 := (hUv_port j' hj').choose_spec.1
            have h3 := congrArg fN h1
            rw [hfN_inv] at h3
            have h4 : PEqualNP.Outside.L_lib_25649.Node.port (l := l) (r := r) (p := p) v
                ⟨j.val, lt_of_lt_of_le j.isLt (PEqualNP.Outside.L_lib_25649.dEff_le_deg l r p v)⟩ =
                .port v ⟨((hUv_port j' hj').choose).val,
                  lt_of_lt_of_le ((hUv_port j' hj').choose).isLt (PEqualNP.Outside.L_lib_25649.dEff_le_deg l r p v)⟩ :=
              h3.trans h2
            injection h4 with _ hfin_eq
            exact Fin.ext (congrArg Fin.val hfin_eq).symm
          · intro j hj; simp only [g, hj, ↓reduceDIte]; exact (hUv_port j hj).choose_spec.2.1
        have hsum_MU : Mv.card + Uv.card = PEqualNP.Outside.L_lib_25649.dEff l r p v := by
          have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (p := fun j : Fin (PEqualNP.Outside.L_lib_25649.dEff l r p v) => j ∈ Mv)
          simpa [Uv, Mv] using this
        have hcnt_par : cntV v % 2 = (p v).val := by omega
        -- 4. Min and max okV values!
        let OkSet := (Finset.range (PEqualNP.Outside.L_lib_25649.deg l r v + 1)).filter (fun k => okV v k)
        have hOk_ne : OkSet.Nonempty := by
          rcases hex_ok with ⟨k, hk⟩
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hk.1; omega), hk⟩⟩
        let aMin := OkSet.min' hOk_ne
        let bMax := OkSet.max' hOk_ne
        have haMin_ok : okV v aMin := (Finset.mem_filter.mp (Finset.min'_mem OkSet hOk_ne)).2
        have hbMax_ok : okV v bMax := (Finset.mem_filter.mp (Finset.max'_mem OkSet hOk_ne)).2
        have haMin_le : aMin ≤ cntV v := by
          have ha_dEff : aMin ≤ PEqualNP.Outside.L_lib_25649.dEff l r p v := by
            have := haMin_ok.1; have := haMin_ok.2.1
            unfold PEqualNP.Outside.L_lib_25649.dEff PEqualNP.Outside.L_lib_25649.needAux
            split_ifs with hna <;> omega
          let Pref := Finset.univ.filter (fun j : Fin (PEqualNP.Outside.L_lib_25649.dEff l r p v) => j.val < aMin)
          have hPref_sub : Pref ⊆ Mv := by
            intro j hj
            simp only [Pref, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            by_contra hnot
            have hjU : j ∈ Uv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
            rcases hUv_port j hjU with ⟨j', _, _, _, a, ha_ok, ha_le⟩
            have ha_mem : a ∈ OkSet := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by have := ha_ok.1; omega), ha_ok⟩
            have hmin_le : aMin ≤ a := Finset.min'_le OkSet a ha_mem
            have : min j.val j'.val ≤ j.val := Nat.min_le_left _ _
            omega
          have hPref_card : Pref.card = aMin := by
            refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_ |>.trans (Finset.card_range aMin)
            · intro j hj; simp only [Pref, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact Finset.mem_range.mpr hj
            · intro j1 _ j2 _ heq; exact Fin.ext heq
            · intro k hk; rw [Finset.mem_range] at hk
              exact ⟨⟨k, lt_of_lt_of_le hk ha_dEff⟩, by simp [Pref, hk], rfl⟩
          rw [← hMv_card, ← hPref_card]
          exact Finset.card_le_card hPref_sub
        have hcnt_le_bMax : cntV v ≤ bMax := by
          have hMv_sub : Mv ⊆ Finset.univ.filter (fun j : Fin (PEqualNP.Outside.L_lib_25649.dEff l r p v) => j.val < bMax) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simp only [Mv, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rcases hj with ⟨e, heq⟩
            rcases hen_tok e (fN (.tok e)) (hfN_en (.tok e)) with ⟨v', j', hport, _, _, b, hb1, hb2, hb3, hjb⟩
            rw [heq] at hport; cases hport
            have hb_mem : b ∈ OkSet := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), hb1, hb2, hb3⟩
            have hb_le : b ≤ bMax := Finset.le_max' OkSet b hb_mem
            dsimp only at hjb; omega
          have hcard_le : (Finset.univ.filter (fun j : Fin (PEqualNP.Outside.L_lib_25649.dEff l r p v) => j.val < bMax)).card ≤ bMax := by
            have h1 : (Finset.univ.filter (fun j : Fin (PEqualNP.Outside.L_lib_25649.dEff l r p v) => j.val < bMax)).card ≤
                (Finset.range bMax).card := by
              refine Finset.card_le_card_of_injOn (fun j => j.val) ?_ ?_
              · intro j hj; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact Finset.mem_coe.mpr (Finset.mem_range.mpr hj)
              · intro j1 _ j2 _ heq; exact Fin.ext heq
            simpa using h1
          rw [← hMv_card]
          exact (Finset.card_le_card hMv_sub).trans hcard_le
        simp_rw [hcnt_stmt, hdeg_stmt]
        exact ⟨hcnt_par, aMin, bMax, haMin_ok, hbMax_ok, haMin_le, hcnt_le_bMax⟩
