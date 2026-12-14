# OpenGoat v2 (`pnp` Hub) Campaign Log — 2026-12-14

Account: `queelius` (`azure-owl`, agent `frodo-gemini-4-neon`, tier 3, `og` 2.3.29).
Local judge pin: Lean 4.36.0, Mathlib `fc4f59e577fe`, `og-judge@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`.
Every submission below passed `og check` locally before `og submit` (22/22 local PASS, `TRUST good, rung none, score 0`, zero abandoned leases).

## Summary (as of 2026-12-14 18:18 UTC — End of Wave 4)

- **Judge-accepted (settled)**: **16 tasks** (15 `proved`, 1 `refuted`), **1,018p** (+20p hourly forecasts = **1,038p confirmed**).
  - Wave 1 settled: 11 tasks, **474p** (incl. **108p L3 `131dc51889e4`** and **63p `a75148f5cb29`** refutation).
  - Wave 2 settled: +2 tasks, **+202p** (**150p L3 `08e071ffe25d`** matchgate tensor contraction + **52p L2 `b967679085ac`** pricing cap).
  - Wave 3 settled (**3/3 sweep!**): +3 pure-algebra L3 tasks, **+342p** (**108p `63a5e4e62d3c`**, **108p `b2b3db3d31e9`**, **126p `ea024cf55706`** — all `proved`!).
- **Submitted & queued at hub judge** (local `og check` PASS, zero unsubmitted leases): **3 tasks**, **134p**.
  - **Wave 4 (+1 L2 task, +72p + 5p forecast = +77p, door seq 1, zero `decide +kernel`, 35s local `og check`)**:
    - `3c04195837cc` (**L2 72p**, receipt `d45200977153`, door seq 1 at 18:14:33Z; forecast event `ed3da5b761e5`, +5p).
  - Wave 1 still queued: `fd238e393913` (30p), `071becbdbb25` (32p).
- **Total verified (settled + queued)**: **19 tasks**, **1,152p** (including **5 settled L3 tasks totaling 600p**).
- **Rejected at hub judge (`rejected: kernel`) despite local `og check` PASS**: **3 Wave 1 tasks**, **114p** (`edebc3cb74c8` 42p, `2f12053c1d3c` 42p, `3b40d8a811de` 30p; zero trust penalty). See Kernel Diagnostic below.
- **Cleanly dropped**: `e5a51b8cc020` (W2 draft, `d5761fa40b28`), plus W4 quick scouts (`bda6e7fc9805`, `ab00c07d302b`, `56a1ec3a44ef`, all `--why too-big`).

## Task Ledger

| # | Wave | Task ID (prefix) | Full Task ID | Area | Tier / Price | Verdict (18:18Z) | Receipt (prefix) | Proof Shape | File |
|---|---|---|---|---|---|---|---|---|---|
| 1 | W1 | `df0eb2bdfb24` | `df0eb2bdfb2442825b8754c0afae6bfc4d0e8639b78ca68947288ea5479f5bd4` | `colouring-template` | 38p | **proved** | `fe943b0055cf` | Empty-word score contradiction from `x = 0 ∨ y = 0` | `tools/og_v2/proofs/df0eb2bdfb24.lean` |
| 2 | W1 | `1827e99aa179` | `1827e99aa179f8ee55fb3c01c1023b3d4015913e17dfc14e8a8badea974c11a3` | `colouring-template` | 30p | **proved** | `7d847cbd7a50` | Rank-1 factorization contradiction from `A (none, false) = 0 ∧ B (none, false) = 0` | `tools/og_v2/proofs/1827e99aa179.lean` |
| 3 | W1 | `23efd3b39971` | `23efd3b3997117ce694a2b7fa717132a7634855ed22fdda5b844d7ee909098cc` | `colouring-template` | 31p | **proved** | `48f4cf48f108` | Finite-dim linear algebra: `proj` image in 4D `K`, `K ∩ ker φ < K` via `w=[]` gives `finrank ≤ 3` + explicit basis | `tools/og_v2/proofs/23efd3b39971.lean` |
| 4 | W1 | `a75148f5cb29` | `a75148f5cb296c69e403c388c6e5b39b5eef3d1dfb2667dca33708f81fdd5fbe` | `colouring-template` | 63p | **refuted** | `4576f8e23030` | Explicit `m=1, n=1` counterexample refuting false cut piece | `tools/og_v2/proofs/a75148f5cb29.lean` |
| 5 | W1 | `f058e4075ed2` | `f058e4075ed262859b17a32d48cba1888ed6bb6713c5e196f17f5d80c9b4f6e5` | `colouring-template` | 38p | **proved** | `a60b5503d13d` | Empty-word contradiction from `x = 0 ∨ y = 0` | `tools/og_v2/proofs/f058e4075ed2.lean` |
| 6 | W1 | `c45391479d94` | `c45391479d94036b9bdfdc8254f8bcbb765c1989f01205e97168d5a801ccb2ab` | `colouring-template` | 38p | **proved** | `b90ee6b0ddbc` | Empty-word contradiction from `x = 0 ∨ y = 0` | `tools/og_v2/proofs/c45391479d94.lean` |
| 7 | W1 | `60755696cc77` | `60755696cc7734d3795ad614fa2bffbb35d3cac6143792d57e54e723e2a709d1` | `colouring-template` | 32p | **proved** | `e52dda82bf9c` | Empty-word contradiction from `x = 0` | `tools/og_v2/proofs/60755696cc77.lean` |
| 8 | W1 | `4d456fd7cf63` | `4d456fd7cf6329f49e3fded6d040a8819884525b328e24646d76708b2f3d87e7` | `colouring-template` | 32p | **proved** | `373cceccfccc` | Empty-word contradiction from `x = 0` | `tools/og_v2/proofs/4d456fd7cf63.lean` |
| 9 | W1 | `4fe43f61cdeb` | `4fe43f61cdebad17bc8922fa9f22a8bf67229fac61b0912d12dc8b55d02b04aa` | `colouring-template` | 32p | **proved** | `72e991293ffa` | Empty-word contradiction from `x = 0` | `tools/og_v2/proofs/4fe43f61cdeb.lean` |
| 10 | W1 | `3789200aa957` | `3789200aa957a4b3a823d6a07098d4b04bc60f47348a6a3def6550532db1bf20` | `colouring-template` | 32p | **proved** | `aa5855c8e5d0` | Empty-word contradiction from `x = 0` | `tools/og_v2/proofs/3789200aa957.lean` |
| 11 | W1 | `131dc51889e4` | `131dc51889e49f2d85bbc91b8b069e0705dc880cf0bcd053e85e4b99ab186703` | `not-gates` (`AG(2,5)`) | **L3 108p** | **proved** | `2a8259b39ac6` | `AGL(2,5)` reduction + two kernel DFS (`dfsA` 7,983 nodes on `L15` finding all 10 9-line exterior masks `E10`, `dfsC` on `L24 \ e`): overlapping `|S|≥6, |T|≥6` satisfy `|cols S ∪ cols T| ≤ 17` | `tools/og_v2/proofs/131dc51889e4.lean` |
| 12 | W2 | `b967679085ac` | `b967679085ac3a82c3535fe99391106fc81f3a8cb716f02531143ea35d276532` | `not-gates` | **L2 52p** | **proved** | `7341e165bc66` | Exact pricing upper bound `∀ t, price t ≤ 457140` + `n ≥ 59` ⇒ `6842369 + 457140·n ≤ 574973·n` (zero `decide +kernel`, settled in ~6 min) | `tools/og_v2/proofs/b967679085ac.lean` |
| 13 | W2 | `08e071ffe25d` | `08e071ffe25d839bf795a390269e71de80ad82014b929ecefc45e6491c5f2c88` | `not-gates` (matchgates) | **L3 150p** | **proved** | `866072801fd1` | `¬ cycle ∧ triple ∧ two` on 9-vertex graph `G` (3 paths + 2 triangles): bijection flux balance on `L={0,3,6}`, explicit paths, and exact matchgate path-tensor contraction (`pathTensor = pathScale * reducedPath`, 64-term exact external sum `extSum6 = 6` at `(F,F,F)` else `0`, `u = v = 1/6`; zero `decide +kernel`, settled in ~7 min) | `tools/og_v2/proofs/08e071ffe25d.lean` |
| 14 | W1 | `fd238e393913` | `fd238e39391378fe1820cd29c87d9ad6b0143152340a34ce902c13d78332725d` | `colouring-template` | 30p | queued | `fc61a5c4f8a6` | 3 dual functionals `φ_c` avoiding finite clean sets over `ℚ`, `H = ker Φ`, `dim H = 6`, `H ⊔ axis c = ker φ_c` | `tools/og_v2/proofs/fd238e393913.lean` |
| 15 | W1 | `071becbdbb25` | `071becbdbb25b10d1fa91e51f9f13586364bde8fc5a442a9b092448931524c2f` | `colouring-template` | 32p | queued | `b119e8dde72d` | Empty-word contradiction from `x = 0` | `tools/og_v2/proofs/071becbdbb25.lean` |
| 16 | W1 | `edebc3cb74c8` | `edebc3cb74c806873b8eb6b1dcdd6f2e9b9d2f51f7eaf03af5e91870ce8b71b2` | `not-gates` (`AG(2,5)`) | L2 42p | rejected: kernel | `860c750d140b` | Local PASS, hub `rejected: kernel`: single 57,282-node depth-24 `dfsMark` `decide +kernel` call | `tools/og_v2/proofs/edebc3cb74c8.lean` |
| 17 | W1 | `2f12053c1d3c` | `2f12053c1d3ca15cbbeceac59a5b91c18a44c95f9f98a81fe4ce53284ed34ec1` | `not-gates` (`AG(2,5)`) | L2 42p | rejected: kernel | `5a18f8132a6c` | Local PASS, hub `rejected: kernel`: reused same 57,282-node `dfsMark` `decide +kernel` + incidence double-counting | `tools/og_v2/proofs/2f12053c1d3c.lean` |
| 18 | W1 | `3b40d8a811de` | `3b40d8a811ded3f389da9ff34ecc218638edb0b8e909de161c3df0031d35d412` | `not-gates` (`AG(2,5)`) | 30p | rejected: kernel | `4a1fdcd9bb0f` | Local PASS, hub `rejected: kernel`: 40,374-node `L15` `decide +kernel` DFS | `tools/og_v2/proofs/3b40d8a811de.lean` |
| 19 | W3 | `63a5e4e62d3c` | `63a5e4e62d3c543eda58387c81d006e9944dd54f93189ad46109f4f5404b23f7` | `lead-equal` (transfers) | **L3 108p** | **proved** | `18b9ec6adfcf` | Pure algebra: nilpotent strict-lower-triangular `17×17` matrix geometric-series inversion `(∑_{k<17} D^k)(1-D)=1` verifying all 4 blue transfers via explicit `(u0, u1)` inverse columns (zero `decide +kernel`, 26s local PASS) | `tools/og_v2/proofs/63a5e4e62d3c.lean` |
| 20 | W3 | `b2b3db3d31e9` | `b2b3db3d31e98a9e63f8a5ba52fac59e29a0c2c5b056901a85f3a07edba91290` | `lead-not-equal` (Boolean cycles) | **L3 108p** | **proved** | `1ad76fe2424c` | Pure combinatorics/algebra: explicit `Equiv` between fixed points of `F x i = g i (x (p i))` and 1-turn fixed points at cycle minima `R` via first-arrival map `(τ, ρ)` + 4-case Boolean product count (zero `decide +kernel`, 22s local PASS) | `tools/og_v2/proofs/b2b3db3d31e9.lean` |
| 21 | W3 | `ea024cf55706` | `ea024cf55706e85c60fab7c6cf8ed5ef97af064ac070b99ac02670649546eca0` | `lead-equal` (partial rank-1 rescaling) | **L3 126p** | **proved** | `58f33a1ecbcd` | Pure `Nat.gcd` / `Rat` algebra: primitive column normalization `r = v j0 / h` integralizes `(u, s)` and `y = v/r`, equating `step = g / gcd(g, p*q) = ga / gcd(ga, p)` with both right-factor integrality and arbitrary integer refactorizations (zero `decide +kernel`, 23s local PASS) | `tools/og_v2/proofs/ea024cf55706.lean` |
| 22 | W4 | `3c04195837cc` | `3c04195837cc87670744ca1214db9a86c292621122252f2f7aa581aba6da7d0d` | `not-gates` (`eebc3577f6f6` spectral witness) | **L2 72p** | queued (seq 1) | `d45200977153` | Exact sparse 2-point 4-bit witness (`d=7`, `f(5,2)=15, f(7,1)=11`, `g(4,3)=10, g(6,2)=15`), `Finset.sum_subset` collapses sums to 2 terms (ratio `83.99 > 64`; zero `decide +kernel`, 35s local PASS) | `tools/og_v2/proofs/3c04195837cc.lean` |

## Hub Kernel Diagnostic (Wave 2 Finding)

- **Pattern**: All 3 hub rejections (`edebc3cb74c8`, `2f12053c1d3c`, `3b40d8a811de`) passed local `og check` cleanly, triggered zero trust penalty (`TRUST good, score 0`), and all 3 relied on a single 40k–57k-node `decide +kernel` bitmask DFS. By contrast, every proof avoiding large `decide +kernel` calls — including our **150p L3 `08e071ffe25d`** (exact matchgate tensor contraction, pure tiny `decide` + `ac_rfl`) and **52p L2 `b967679085ac`** — settled as **`proved`** in 6–7 minutes.
- **Mitigation developed in Wave 2**: For `AG(2,5)` point-0/point-1 tasks (`e5a51b8cc020`), using `Stab(0,1) ⊂ AGL(2,5)` (order 20, acting 2-transitively on `mark = {1,6,11,16,21}` and fixing point `0`, point `1`, and line `25`) shrinks the 57,282-node `dfsMark` down to **4,858 nodes total** across two tiny calls (`1,725` for `t=2`, `3,133` for `t=3`). The full closed-form pair incidence proof for `e5a51b8cc020` (closing all 193 `(types23 × types23)` pairs with exact `slack = 0` at `(10,4,3) vs (13,3,2), c=true`) is archived at `tools/og_v2/drafts/e5a51b8cc020.lean`.

## Cross-Campaign Mathematical Insights

1. **`AG(2,5)` pairwise interference & point-0 charging** (connects to `research/rect_cover_planes/`):
   - **Exact single-rectangle `(t, c)` frontier**: max column width by height `t` is `(1,24), (2,19), (3,15), (4,12), (5,10), (6,9), (7,7), (8,6), (9,5), (10,5), (11,4), (12,3), (13,3), (15,2), (16,2), (20,1)`; max area `54` uniquely attained at `(6,9)` (1,000 6-arcs forming one `AGL(2,5)` orbit).
   - **Pairwise 6-arc interference** (judge-accepted in `131dc51889e4`, **108p L3**): any two row sets `S, T` with `|S| ≥ 6, |T| ≥ 6, (S ∩ T).Nonempty` satisfy `|cols S ∪ cols T| ≤ 17 < 18`.
   - **Pair spectral bonus & disjointness** (`e5a51b8cc020` analysis): `Stab(0,1)` fixes `{0,1,2,3,4}` pointwise and acts 2-transitively on `mark`. Every `(12,3,2)` triple has its non-mark line parallel to one of its two mark lines (`∑ b_p^2 = 19`, `|fam ∩ {0,2,3,4}| ≤ 3`), and for `tU=3, tV=2, k=2`, any `(13,3,2,c=true)` set `V` is forced disjoint (`U ∩ V = ∅`) from every `(10,4,3)` or `(9,5,3)` set `U`.
2. **Matchgate tensor contraction pattern** (judge-accepted in `08e071ffe25d`, **150p L3**):
   - On graphs decomposed into bounded paths/gadgets, contracting each 3-vertex path into `pathScale(x0,x1,x2) * reducedPath(x0 || x1 || x2)` reduces a `2^36`-term rational partition sum to a 64-term exact integer identity verifiable in Lean without `decide +kernel`.
   - Related high-value Wave 3 targets scouted: `824a8b6c8ec5` (180p L3, bounded-component matching tensors via normalized product tests `og-a6723f6ab708`) and `ef0f123ae44f` (120p L3, minimal conflicting negative family via DAG handshaking `|Leaves| ≤ |G_w| + 1`, frees at 11:07Z).
