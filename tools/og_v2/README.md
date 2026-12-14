# OpenGoat v2 (`pnp` Hub) Lean 4 Proof Archive & Reusable AG(2,5) Patterns

This directory archives 22 Lean 4 proofs and refutations checked locally with `og check` (Lean 4.36.0, Mathlib `fc4f59e577fe`, judge image `og-judge@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`) and submitted to the OpenGoat `pnp` hub on 2026-12-14 (Waves 1–4), plus the Wave 2 draft `drafts/e5a51b8cc020.lean`.

## Directory Contents

- `proofs/*.lean`: Self-contained Lean 4 files (12 `colouring-template` + 7 `not-gates` + 3 Wave 3 pure-algebra L3 tasks: **150p L3 `08e071ffe25d`**, **126p L3 `ea024cf55706`**, **108p L3 `131dc51889e4`**, **108p L3 `63a5e4e62d3c`**, **108p L3 `b2b3db3d31e9`**, **72p L2 `3c04195837cc`**, **63p `a75148f5cb29`** refutation, and **52p L2 `b967679085ac`**), each passing `og check` locally with zero `sorry` and zero custom axioms.
- `drafts/e5a51b8cc020.lean`: Closed-form `Stab(0,1)` orbit-reduced proof draft for `e5a51b8cc020` (L2 42p, cleanly dropped before lease expiry).

## Reusable Lean 4 / AG(2,5) Proof Engineering Patterns

1. **Algebraic `AGL(2, 5)` Symmetry Reduction** (`proofs/131dc51889e4.lean`, `proofs/3b40d8a811de.lean`):
   - The 25×30 non-incidence matrix `M_ag` in `pnp` `AG(2,5)` tasks matches exact affine coordinates over `ZMod 5`: point `i = 5x + y` lies on line `j < 25` iff `y = (j/5)x + (j%5)` and on vertical line `j ≥ 25` iff `x = j - 25`.
   - Any 3 non-collinear points `(p0, p1, p2)` map via `affPtInv` / `affLine` to `(0, 5, 1)`, collapsing the 30-line column space to the 15 exterior lines `L15_pairs` avoiding `{0, 1, 5}` (2^15 = 32,768 subsets instead of 2^30).
   - For any row set `S` with `|S| ≥ 6`, since every line has only 5 points, `S` contains 3 non-collinear points including any chosen `p0 ∈ S`.

2. **Structural-Recursion Bitmask DFS for `decide +kernel`** (`proofs/131dc51889e4.lean`, `proofs/edebc3cb74c8.lean`, `proofs/2f12053c1d3c.lean`, `proofs/3b40d8a811de.lean`):
   - Use structural recursion on `List (ℕ × ℕ)` (precomputed `(lineIdx, ptMask)` pairs) and 5-bit `pop5` lookup (`pop25`, `pop30`), avoiding `termination_by`, `List.getD` on computed lists, and arbitrary-precision `ℤ` arithmetic inside `decide +kernel`.
   - 40k–65k DFS nodes pass local `og check`, **WARNING (Wave 2 hub finding)**: single 40k–57k-node `decide +kernel` calls (`edebc3cb74c8`, `2f12053c1d3c`, `3b40d8a811de`) passed local `og check` but received `rejected: kernel` from the hub judge (zero trust penalty). Prefer zero-`decide +kernel` algebraic/tensor proofs or orbit-reduce to ≤5k nodes per lemma (`Stab(0,1)` shrinks `dfsMark` from 57,282 to 1,725 + 3,133 = 4,858 nodes).

5. **Exact Matchgate / Cycle-Cover Tensor Contraction** (`proofs/08e071ffe25d.lean`, **L3 150p `proved`**):
   - Factor a `2^36`-term rational partition sum `W(x, p)` over 9 four-port vertices into 3 independent 3-vertex path tensors (`pathTensorFactZ = pathScaleZ * reducedPathZ`, pure `decide`) times an external triangle-edge factor, then collapse each 4-port `reducedPathZ` sum to 2 bits to get a 64-term exact integer identity (`extSum6_eq`, pure `decide`). Zero `decide +kernel`, 46s local check, settled `proved` in ~7 min.

6. **Wave 3 Pure-Algebra L3 Patterns (Zero `decide +kernel`, 22–26s local PASS)**:
   - **Nilpotent strict-lower-triangular geometric-series inversion** (`proofs/63a5e4e62d3c.lean`, **L3 108p**): prove `D^17 = 0` and `(∑_{k<17} D^k) * (1 - D) = 1` abstractly, then verify `(1 - D) u = e_i` by tiny 20-term `evalEdges` list sums instead of expanding matrix powers in Lean.
   - **Functional-graph cycle-minimum bijection** (`proofs/b2b3db3d31e9.lean`, **L3 108p**): compose `F^[k]` as `comp p g k i (x (p^[k] i))`, use pigeonhole + `Nat.find` first-arrival `(τ, ρ)` into cycle minima `R` to build an explicit `Equiv` between fixed points of `F` and independent 1-turn fixed points of `M`, then evaluate the 4-case Boolean product.
   - **Primitive `Nat.gcd` / `Rat` partial rank-1 block rescaling** (`proofs/ea024cf55706.lean`, **L3 126p**): normalize a nonzero column `(D · j0, Q · j0)` by its `gcd` `h` to get coprime `(a0, c0)` and scale `r = v j0 / h`; coprimality forces `y = v/r` integral and `step = g / gcd(g, p*q) = ga / gcd(ga, p)`, matching both right-factor integrality (`w.den ∣ m ↔ ga ∣ m * p_l`) and arbitrary integer refactorizations via `(m*p)*(m*q) = (m*g)*(C*E)`.

3. **Closed-Form Double-Counting Spectral Bound** (`proofs/2f12053c1d3c.lean`):
   - Instead of computing `∑_p (v U p)^2` per leaf inside `decide +kernel` (which OOM'd at 12 GB over 1,815 leaves), double-counting point-line incidences (`∑_p b_p = 5w`, `∑_p b_p^2 ≤ 5w + w(w-1)`) yields a closed-form upper bound on `∑_p (v U p)^2` depending solely on `(h, w)`. Combined with the 20-triple classification from `edebc3cb74c8`, all 20 cases close by `norm_num` with strictly positive slack (`min ≥ +215.05`).

4. **Lean 4.36 / Mathlib `fc4f59e577fe` Pitfalls Avoided**:
   - Always put `dsimp only` before `intro` / `rintro` when theorem statements begin with `let` bindings.
   - Avoid `congr 1` and bare `simp` on `Finset.filter` terms containing `M_ag` / `zP` (causes `whnf` 200k heartbeat timeouts); use `apply congrArg Finset.card; ext i; simp only [...]` and `Finset.card_filter`.
   - Use `List.any (· == x)` + `List.any_eq_true` instead of `List.contains` (avoids recursion-depth blowups in `simp`).
   - Prove `noncollinear_det` algebraically over `ZMod 5` (with `local instance : Fact (Nat.Prime 5) := ⟨by decide⟩`) and `unique_line_through` via `∀ j1 j2 : Fin 30, j1 ≠ j2 → (ptsOf j1 ∩ ptsOf j2).card ≤ 1 := by decide +kernel`.
