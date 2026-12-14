import Mathlib

theorem OG.Scd13c3cae0d6001584e0941034396dca : open Finset in
let masks : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]
let free (i : Fin 25) (j : Fin 30) := (masks.getD i.val 0).testBit j.val = false
∀ (r : Equiv.Perm (Fin 25)) (c : Equiv.Perm (Fin 30)),
  (∀ i j, free i j → free (r i) (c j)) →
  ∀ (n : ℕ), 58 < n → ∀ (S : Fin n → Finset (Fin 25)) (T : Fin n → Finset (Fin 30)),
    (∀ t, ∀ i ∈ S t, ∀ j ∈ T t, free i j) →
    let a : Finset (Fin 25) := {0,1,5,6,13,23}
    let b : Finset (Fin 25) := {1,5,6,10}
    let rays : Finset (Fin 30) := {0,6,12,18,24,29}
    let X (t : Fin n) := (S t).map r.toEmbedding
    let Y (t : Fin n) := (T t).map c.toEmbedding
    let wide := (univ.filter fun t => X t ≠ a ∧ X t ≠ b ∧ 8 ≤ (Y t).card).card
    let price (t : Fin n) : ℕ :=
      if X t = a then 450757 else if X t = b then 457140 else
      if 20 ∈ X t then (if (Y t).card ≥ 8 then 70660 else 57282) else
      if (rays ∩ Y t).card ≥ 4 then (if (Y t).card ≥ 8 then 21638 else 67893) else 0
    let missing := 600 - ∑ j : Fin 30, (univ.filter fun i => ∃ t, i ∈ S t ∧ j ∈ T t).card
    let shortR := ∑ i : Fin 25, (3 - (univ.filter fun t => i ∈ S t).card)
    let shortC := ∑ j : Fin 30, (3 - (univ.filter fun t => j ∈ T t).card)
    6842369 + (∑ t, price t) ≤ 574973*n + 54827*wide + 35119*missing + 3823*shortR + 10753*shortC := by
  dsimp only
  intro r c _ n hn S T _
  have hle : ∀ t : Fin n,
      (if (S t).map r.toEmbedding = ({0,1,5,6,13,23} : Finset (Fin 25)) then 450757
       else if (S t).map r.toEmbedding = ({1,5,6,10} : Finset (Fin 25)) then 457140
       else if (20 : Fin 25) ∈ (S t).map r.toEmbedding then
         (if ((T t).map c.toEmbedding).card ≥ 8 then 70660 else 57282)
       else if (({0,6,12,18,24,29} : Finset (Fin 30)) ∩ (T t).map c.toEmbedding).card ≥ 4 then
         (if ((T t).map c.toEmbedding).card ≥ 8 then 21638 else 67893)
       else 0) ≤ 457140 := by
    intro t; split_ifs <;> omega
  have hsum : (∑ t : Fin n,
      (if (S t).map r.toEmbedding = ({0,1,5,6,13,23} : Finset (Fin 25)) then 450757
       else if (S t).map r.toEmbedding = ({1,5,6,10} : Finset (Fin 25)) then 457140
       else if (20 : Fin 25) ∈ (S t).map r.toEmbedding then
         (if ((T t).map c.toEmbedding).card ≥ 8 then 70660 else 57282)
       else if (({0,6,12,18,24,29} : Finset (Fin 30)) ∩ (T t).map c.toEmbedding).card ≥ 4 then
         (if ((T t).map c.toEmbedding).card ≥ 8 then 21638 else 67893)
       else 0)) ≤ n * 457140 := by
    calc _ ≤ ∑ _t : Fin n, (457140 : ℕ) := Finset.sum_le_sum fun t _ => hle t
      _ = n * 457140 := by simp
  omega
