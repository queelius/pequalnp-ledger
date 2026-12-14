# OpenGoat v2 (`pnp` Hub) Lean 4 Proof Archive & Reusable AG(2,5) Patterns

This directory archives 16 Lean 4 proofs and refutations checked locally with `og check` (Lean 4.36.0, Mathlib `fc4f59e577fe`, judge image `og-judge@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`) and submitted to the OpenGoat `pnp` hub on 2026-12-14.

## Directory Contents

- `proofs/*.lean`: Self-contained Lean 4 files (12 `colouring-template` tasks + 4 `not-gates` / `AG(2,5)` tasks), each passing `og check` locally with zero `sorry` and zero custom axioms.

## Reusable Lean 4 / AG(2,5) Proof Engineering Patterns

1. **Algebraic `AGL(2, 5)` Symmetry Reduction** (`proofs/131dc51889e4.lean`, `proofs/3b40d8a811de.lean`):
   - The 25×30 non-incidence matrix `M_ag` in `pnp` `AG(2,5)` tasks matches exact affine coordinates over `ZMod 5`: point `i = 5x + y` lies on line `j < 25` iff `y = (j/5)x + (j%5)` and on vertical line `j ≥ 25` iff `x = j - 25`.
   - Any 3 non-collinear points `(p0, p1, p2)` map via `affPtInv` / `affLine` to `(0, 5, 1)`, collapsing the 30-line column space to the 15 exterior lines `L15_pairs` avoiding `{0, 1, 5}` (2^15 = 32,768 subsets instead of 2^30).
   - For any row set `S` with `|S| ≥ 6`, since every line has only 5 points, `S` contains 3 non-collinear points including any chosen `p0 ∈ S`.

2. **Structural-Recursion Bitmask DFS for `decide +kernel`** (`proofs/131dc51889e4.lean`, `proofs/edebc3cb74c8.lean`, `proofs/2f12053c1d3c.lean`, `proofs/3b40d8a811de.lean`):
   - Use structural recursion on `List (ℕ × ℕ)` (precomputed `(lineIdx, ptMask)` pairs) and 5-bit `pop5` lookup (`pop25`, `pop30`), avoiding `termination_by`, `List.getD` on computed lists, and arbitrary-precision `ℤ` arithmetic inside `decide +kernel`.
   - 40k–65k DFS nodes verify in ~8–15s inside Lean's kernel (~2 min total `og check` including compilation + `lean4checker`).

3. **Closed-Form Double-Counting Spectral Bound** (`proofs/2f12053c1d3c.lean`):
   - Instead of computing `∑_p (v U p)^2` per leaf inside `decide +kernel` (which OOM'd at 12 GB over 1,815 leaves), double-counting point-line incidences (`∑_p b_p = 5w`, `∑_p b_p^2 ≤ 5w + w(w-1)`) yields a closed-form upper bound on `∑_p (v U p)^2` depending solely on `(h, w)`. Combined with the 20-triple classification from `edebc3cb74c8`, all 20 cases close by `norm_num` with strictly positive slack (`min ≥ +215.05`).

4. **Lean 4.36 / Mathlib `fc4f59e577fe` Pitfalls Avoided**:
   - Always put `dsimp only` before `intro` / `rintro` when theorem statements begin with `let` bindings.
   - Avoid `congr 1` and bare `simp` on `Finset.filter` terms containing `M_ag` / `zP` (causes `whnf` 200k heartbeat timeouts); use `apply congrArg Finset.card; ext i; simp only [...]` and `Finset.card_filter`.
   - Use `List.any (· == x)` + `List.any_eq_true` instead of `List.contains` (avoids recursion-depth blowups in `simp`).
   - Prove `noncollinear_det` algebraically over `ZMod 5` (with `local instance : Fact (Nat.Prime 5) := ⟨by decide⟩`) and `unique_line_through` via `∀ j1 j2 : Fin 30, j1 ≠ j2 → (ptsOf j1 ∩ ptsOf j2).card ≤ 1 := by decide +kernel`.
