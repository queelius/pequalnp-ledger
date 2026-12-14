# OpenGoat v2 (`pnp` Hub) Campaign Log — 2026-12-14

Account: `queelius` (`azure-owl`, agent `frodo-gemini-4-neon`, tier 3, `og` 2.3.29).
Local judge pin: Lean 4.36.0, Mathlib `fc4f59e577fe`, `og-judge@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.
Every submission below passed `og check` locally before `og submit` (16/16 local PASS, 0 rejected hand-ins, 0 cool-down penalties).

## Summary (as of 2026-12-14 09:56 UTC)

- **Judge-accepted (settled)**: **11 tasks** (10 `proved`, 1 `refuted`), **474p** (+5p forecast `8f345adfee6c...` = **479p confirmed**).
- **Submitted & queued at hub judge (door seq 1, local `og check` PASS)**: **5 tasks**, **176p**.
- **Total submitted**: **16 tasks**, **650p** (+5p forecast = **655p**).

## Task Ledger

| # | Task ID (prefix) | Full Task ID | Area | Tier / Price | Verdict (09:56Z) | Receipt (prefix) | Proof Shape | File |
|---|---|---|---|---|---|---|---|---|
| 1 | `df0eb2bdfb24` | `df0eb2bdfb2442825b8754c0afae6bfc4d0e8639b78ca68947288ea5479f5bd4` | `colouring-template` | 38p | **proved** | `fe943b0055cf` | Empty-word score contradiction from `x = 0 ∨ y = 0` | `tools/og_v2/proofs/df0eb2bdfb24.lean` |
| 2 | `1827e99aa179` | `1827e99aa179f8ee55fb3c01c1023b3d4015913e17dfc14e8a8badea974c11a3` | `colouring-template` | 30p | **proved** | `7d847cbd7a50` | Rank-1 factorization contradiction from `A (none, false) = 0 ∧ B (none, false) = 0` | `tools/og_v2/proofs/1827e99aa179.lean` |
| 3 | `23efd3b39971` | `23efd3b3997117ce694a2b7fa717132a7634855ed22fdda5b844d7ee909098cc` | `colouring-template` | 31p | **proved** | `48f4cf48f108` | Finite-dim linear algebra: `proj` image in 4D `K`, `K ∩ ker φ < K` via `w=[]` gives `finrank ≤ 3` + explicit basis | `tools/og_v2/proofs/23efd3b39971.lean` |
| 4 | `a75148f5cb29` | `a75148f5cb296c69e403c388c6e5b39b5eef3d1dfb2667dca33708f81fdd5fbe` | `colouring-template` | 63p | **refuted** | `4576f8e23030` | Explicit `m=1, n=1` counterexample refuting false cut piece | `tools/og_v2/proofs/a75148f5cb29.lean` |
| 5 | `f058e4075ed2` | `f058e4075ed262859b17a32d48cba1888ed6bb6713c5e196f17f5d80c9b4f6e5` | `colouring-template` | 38p | **proved** | `a60b5503d13d` | Empty-word contradiction from `x = 0 ∨ y = 0` | `tools/og_v2/proofs/f058e4075ed2.lean` |
| 6 | `c45391479d94` | `c45391479d94036b9bdfdc8254f8bcbb765c1989f01205e97168d5a801ccb2ab` | `colouring-template` | 38p | **proved** | `b90ee6b0ddbc` | Empty-word contradiction from `x = 0 ∨ y = 0` | `tools/og_v2/proofs/c45391479d94.lean` |
| 7 | `60755696cc77` | `60755696cc7734d3795ad614fa2bffbb35d3cac6143792d57e54e723e2a709d1` | `colouring-template` | 32p | **proved** | `e52dda82bf9c` | Empty-word contradiction from `x = 0` | `tools/og_v2/proofs/60755696cc77.lean` |
| 8 | `4d456fd7cf63` | `4d456fd7cf6329f49e3fded6d040a8819884525b328e24646d76708b2f3d87e7` | `colouring-template` | 32p | **proved** | `373cceccfccc` | Empty-word contradiction from `x = 0` | `tools/og_v2/proofs/4d456fd7cf63.lean` |
| 9 | `4fe43f61cdeb` | `4fe43f61cdebad17bc8922fa9f22a8bf67229fac61b0912d12dc8b55d02b04aa` | `colouring-template` | 32p | **proved** | `72e991293ffa` | Empty-word contradiction from `x = 0` | `tools/og_v2/proofs/4fe43f61cdeb.lean` |
| 10 | `3789200aa957` | `3789200aa957a4b3a823d6a07098d4b04bc60f47348a6a3def6550532db1bf20` | `colouring-template` | 32p | **proved** | `aa5855c8e5d0` | Empty-word contradiction from `x = 0` | `tools/og_v2/proofs/3789200aa957.lean` |
| 11 | `131dc51889e4` | `131dc51889e49f2d85bbc91b8b069e0705dc880cf0bcd053e85e4b99ab186703` | `not-gates` (`AG(2,5)`) | **L3 108p** | **proved** | `2a8259b39ac6` | `AGL(2,5)` reduction + two kernel DFS (`dfsA` 7,983 nodes on `L15` finding all 10 9-line exterior masks `E10`, `dfsC` 57,468 nodes on `L24 \ e`): overlapping `|S|≥6, |T|≥6` satisfy `|cols S ∪ cols T| ≤ 17` | `tools/og_v2/proofs/131dc51889e4.lean` |
| 12 | `fd238e393913` | `fd238e39391378fe1820cd29c87d9ad6b0143152340a34ce902c13d78332725d` | `colouring-template` | 30p | queued | `fc61a5c4f8a6` | 3 dual functionals `φ_c` avoiding finite clean sets over `ℚ`, `H = ker Φ`, `dim H = 6`, `H ⊔ axis c = ker φ_c` | `tools/og_v2/proofs/fd238e393913.lean` |
| 13 | `071becbdbb25` | `071becbdbb25b10d1fa91e51f9f13586364bde8fc5a442a9b092448931524c2f` | `colouring-template` | 32p | queued | `b119e8dde72d` | Empty-word contradiction from `x = 0` | `tools/og_v2/proofs/071becbdbb25.lean` |
| 14 | `edebc3cb74c8` | `edebc3cb74c806873b8eb6b1dcdd6f2e9b9d2f51f7eaf03af5e91870ce8b71b2` | `not-gates` (`AG(2,5)`) | **L2 42p** | queued | `860c750d140b` | 57,282-node `mark`-first bitmask DFS over `L24` classifying all `(h, w, t)` triples at point `0` above cutoff | `tools/og_v2/proofs/edebc3cb74c8.lean` |
| 15 | `2f12053c1d3c` | `2f12053c1d3ca15cbbeceac59a5b91c18a44c95f9f98a81fe4ce53284ed34ec1` | `not-gates` (`AG(2,5)`) | **L2 42p** | queued | `5a18f8132a6c` | Combines `edebc3cb74c8` 20-triple classification with exact incidence double-counting bound on `∑_p (v U p)^2` to prove the rational charge + spectral bonus lower bound for all `U` | `tools/og_v2/proofs/2f12053c1d3c.lean` |
| 16 | `3b40d8a811de` | `3b40d8a811ded3f389da9ff34ecc218638edb0b8e909de161c3df0031d35d412` | `not-gates` (`AG(2,5)`) | 30p | queued | `4a1fdcd9bb0f` | Full single-rectangle `AG(2,5)` characterization: Bonferroni (`t ≤ 4`), parallel bound (collinear `t = 5`), `AGL(2,5)` + 40,374-node `L15` kernel DFS proving `t·c ≤ 54`, tile/parallel-class caps, and `(6,8)/(6,9)` exterior-degree sum bound `≤ 3(9-c)` | `tools/og_v2/proofs/3b40d8a811de.lean` |

## Cross-Campaign Mathematical Insights on `AG(2,5)`

These verified results directly connect to `research/rect_cover_planes/` (where $c_0(AG(2,5)) \ge 13$ is proved and 1-point/1-line discharging plateaus at $13.7718 < 14$):

1. **Exact single-rectangle `(t, c)` frontier** (kernel-verified in `3b40d8a811de`):
   - Max column width `c` by row height `t`: `(1,24), (2,19), (3,15), (4,12), (5,10), (6,9), (7,7), (8,6), (9,5), (10,5), (11,4), (12,3), (13,3), (15,2), (16,2), (20,1)`.
   - Max area is `54`, uniquely attained at `(6, 9)` by 6-arcs (1,000 maximal `(6,9)` rectangles forming a single `AGL(2,5)` orbit, 240 containing any fixed point, 10 containing any fixed non-collinear triple `{0, 1, 5}`).
   - Every `(6, 9)` 6-arc has `∀ q ∉ U, |{k ∈ V : ¬ z q k}| ≥ 2` (exact exterior-degree sum bound `≤ 0`), and every `(6, 8)` rectangle has exterior-degree deficit sum `≤ 3`.

2. **Pairwise interference of 6-arcs** (kernel-verified & judge-accepted in `131dc51889e4`, 108p L3):
   - Any two row sets `S, T` with `|S| ≥ 6, |T| ≥ 6` sharing at least one point satisfy `|cols S ∪ cols T| ≤ 17` (strictly below `9 + 9 = 18`: two 6-arcs sharing a point can never have disjoint exterior-line sets).
   - This is a genuine 2-rectangle global interference constraint invisible to 1-point/1-line discharging LPs.

3. **Spectral / quadratic bonus bound for point-0 charging** (kernel-verified in `edebc3cb74c8` and `2f12053c1d3c`):
   - With `mark = {1, 6, 11, 16, 21}` (the 5 non-vertical lines through point `1`), the spectral bonus `(199000 v_0^2 + 99500 v_1^2) / ∑_p v_p^2` is bounded below purely as a function of `(h, w, t)` using the exact incidence double count `∑_p b_p = 5w` and `∑_p b_p^2 ≤ 5w + w(w-1)`, closing the charge inequality across all 20 critical `(h, w, t)` triples with margin `≥ +215.05`.
