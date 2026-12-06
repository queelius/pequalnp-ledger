# pequalnp.com contributions by Alexander Richard Towell (v3.0.0)

This collection archives Lean 4 circuit-complexity and pebble-game proofs, open-source
proof-certificate generators, and fresh kernel-replay verification evidence produced by Alexander
Richard Towell (GitHub `queelius`) for the [pequalnp.com](https://pequalnp.com) collaborative
P vs NP program.

Version 3.0.0 extends v2.0.0 (`10.5281/zenodo.24704151`) and v1.0.0 (`10.5281/zenodo.24694735`)
under the same concept DOI (`10.5281/zenodo.24694734`). It adds **13 newly engineered general
theorems** across circuit lower bounds, pebble games, and matching gadgets (bringing the archive to
**50 Lean 4.36.0 kernel-verified proofs**), strictly separated by upstream status:

| Category | Count | Upstream Status | Discovery Priority Claimed? |
|---|---:|---|---|
| **1. Upstream-accepted (`proofs/accepted/`)** | **8** | Merged into `open-goat/pequalnp-proofs` (byte-identical to upstream) | Accepted by upstream checker & lander bot |
| **2. Reserved open PRs (`proofs/submitted_open_pr/`)** | **2** | Reserved on desk (`L-clb-282` PR #215440, `L-clb-284` PR #215441); in upstream CI review | Reserved first-report; awaiting upstream merge |
| **3. Newly proved, 0-PR uncontested (`proofs/zero_pr/`)** | **7** | 3 earmarked on Discussion #214808 (`L-clb-566`, `L-lib-25516`, `L-clb-291`) + 4 carried from v2.0.0 | First-verified locally; not yet upstream-accepted |
| **4. Independent verified (`proofs/independent/`)** | **33** | 32 carried from v2.0.0 + `L-lib-25649` (pre-existing upstream PRs or earlier report) | **No** (independent proof & verification only) |

All 13 newly added general theorems were freshly replayed on SIUE `cn19` in Lean 4.36.0 pinned to
`open-goat/pequalnp-proofs` commit `147979db20293974e0a776d2b6e1bf9b704b6c2f` (Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), passing with exit code 0, axioms strictly
`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`, and `13/13` PASS on
upstream `.github/scripts/outside-guard.mjs` (`checkProofFile`, `checkPlain`, size `<= 512 KiB`).
All 37 proofs carried forward from v2.0.0 retain their complete replay logs (`37/37` PASS at
commit `083ffc8a`).

---

## 1. Upstream-accepted proofs (8; 900+ total desk weight)

Every proof below is merged on `open-goat/pequalnp-proofs` `main` and byte-identical to upstream
`lean/PEqualNP/Outside/<Mod>.lean`:

1. **`L-meta-73824`** ([PR #108141](https://github.com/open-goat/pequalnp-proofs/pull/108141),
   merged `2026-11-30T16:11:21Z`, commit `780a095a`, carried from v1/v2): 5x5 bipartite table
   `24689961` requires > 10 `ReadsBack 10` fan-in-2 AND/OR gates.
2. **`L-clb-508`** ([PR #214871](https://github.com/open-goat/pequalnp-proofs/pull/214871),
   weight 200, landed `2026-12-06T00:52:07Z`, commit `8c4f14af`): unsatisfiability of switched
   2-variable GF(2) equations has a `Monotone2` circuit of at most `4r + 2(2d+2)^3 clog2(2d+2) + d + 2`
   gates via a flip-equivariant double-cover graph and repeated Boolean matrix squaring.
3. **`L-clb-516`** ([PR #214873](https://github.com/open-goat/pequalnp-proofs/pull/214873),
   weight 200, landed `2026-12-06T00:55:28Z`, commit `7e8a08fa`): implication chain
   `x_1, x_i -> x_(i+1), not x_N` for `2^t <= N` over any field `F`: the constant `1` is no
   `F`-linear combination of indicators of sub-cubes fixing `<= t` bits inside a violated clause.
4. **`L-lib-25511`** ([PR #215022](https://github.com/open-goat/pequalnp-proofs/pull/215022),
   weight 120, landed `2026-12-06T02:15:24Z`, commit `86654c93`): at width 4 the 3-coloring pebble
   test passes on every triangle-free graph.
5. **`L-lib-25512`** ([PR #215024](https://github.com/open-goat/pequalnp-proofs/pull/215024),
   weight 40, landed `2026-12-06T02:15:24Z`, commit `86654c93`): for every `n >= 11`, the
   11-vertex Grotzsch graph plus isolated vertices is not 3-colorable yet passes the width-4
   pebble test.
6. **`L-clb-519`** ([PR #215087](https://github.com/open-goat/pequalnp-proofs/pull/215087),
   weight 200, landed `2026-12-06T02:38:38Z`, commit `a4ce99ae`): leaf gate on pairs:
   `c^components` maps keep a clause monochromatic, rejected maps `<=` sum over clauses, and
   accepted `k`-sets `<= C(R+1, 2) C(q-2, k-2)`.
7. **`L-clb-302`** ([PR #215205](https://github.com/open-goat/pequalnp-proofs/pull/215205),
   weight 100, landed `2026-12-06T03:46:37Z`, commit `eb1fdf30`): a fixed tripartite suffix embeds
   each clique edge-count slice on `n` vertices into the exact half-edge layer on `8n` vertices
   preserving `r`-cliques (`r >= 4`).
8. **`L-clb-304`** ([PR #215206](https://github.com/open-goat/pequalnp-proofs/pull/215206),
   weight 40, landed `2026-12-06T03:46:37Z`, commit `eb1fdf30`): exact half-edge monotone clique
   circuits transfer to a fixed edge-count slice with at most 2 extra constant gates.

## 2. Submitted reserved pull requests awaiting upstream merge (2; 200 desk weight)

Reserved on the pequalnp.com desk (`reserved_bound: true`), locally checked with `tools/pnp.sh check`,
and opened as PRs on `2026-12-06T07:34Z` (not yet upstream-merged at snapshot time):

- **`L-clb-282`** ([PR #215440](https://github.com/open-goat/pequalnp-proofs/pull/215440), weight 100):
  accepting an entire upper edge layer (`b` edges, `2b < v`, `k >= 3`, `a < b`) forces at least
  `2^b` maximal false accepts for `k`-clique detection.
- **`L-clb-284`** ([PR #215441](https://github.com/open-goat/pequalnp-proofs/pull/215441), weight 100):
  a monotone separator cover extends an exact-layer `k`-clique circuit `h` to `[a, a+w]` in at most
  `h.size + sum d.size + ds.length` fan-in-2 monotone gates.

## 3. Newly proved, 0-PR uncontested proofs awaiting reservation/submission (7)

### Earmarked on [Discussion #214808](https://github.com/open-goat/pequalnp-proofs/discussions/214808) (3 general theorems)
- **`L-clb-566`** (`proofs/zero_pr/L_clb_566.lean`, 71.6 KB): large-`q` monotone sub-clique pair-cover
  bound (`<= 2 C(3B+1, 2)` units for `N >= 3`).
- **`L-lib-25516`** (`proofs/zero_pr/L_lib_25516.lean`, 35.5 KB): explicit 5-pebble Spoiler strategy
  refuting the width-5 pebble test on the 11-vertex Grotzsch graph.
- **`L-clb-291`** (`proofs/zero_pr/L_clb_291.lean`, 27.5 KB): maximal private block in `K_{2r, 2r}`
  gives `m + 1 + notCount C <= C.size` for the total middle `k`-clique slice (`121 + notCount C` for
  triangles on 16 vertices).

### Carried forward from v2.0.0 (4 finite lower bounds)
- **`L-meta-115550`**, **`L-meta-115551`**, **`L-meta-115542`**, **`L-meta-115543`** (4-vertex
  triangle monotone / 1-NOT bounds and 6x6 / 7x7 crown monotone bounds).

## 4. Independently proved & verified proofs (33; no discovery priority claimed)

- **`L-lib-25649`** (`proofs/independent/L_lib_25649.lean`, 56.5 KB): explicit matching gadget
  recognizing parity intervals spanned by signed incidence permissions at every degree. Not reserved
  for us because another contributor reported the predecessor row finished at `2026-12-06T00:36Z`;
  archived strictly as an independent Lean 4 verification.
- **32 finite circuit-bound proofs carried from v2.0.0** (`17` `V_exact` `n=7, k=8..12` + `14` `mono6`
  + `1` `mono7`), produced by `exactgen.py` and `mono7gen.py` on units with pre-existing queued PRs.

## 5. Open-source generators (`tools/`), verification, and negative controls

- **Generators:** `censusgen.py`, `exactgen.py` + `exact_dag.cpp` + `exact_template.py`, and
  `mono7gen.py` + `mono7_solver.py` + `mono7_dag.py` + `mono7_template.py`.
- **Fresh v3.0.0 replay (`evidence/replay/v3_summary.tsv`):** `13/13` PASS in Lean 4.36.0 on SIUE
  `cn19`, axioms `[propext, Classical.choice, Quot.sound]` only, `13/13` PASS on `outside-guard.mjs`.
- **Negative controls (`v3_negative.tsv` + `negative.tsv`):** `9/9` mutated statements rejected by
  Lean 4.36.0 (`exit 1`), including 3 fresh general-theorem controls (`L_clb_282` `2^b -> 2^b + 1`,
  `L_clb_291` `121 -> 122`, `L_clb_516` `2^t <= N -> 2^t <= N + 1`) and 6 carried-forward v2.0.0 controls.
- **Scope & limitations:** These are formal proofs of individual sub-lemmas and finite bounds within
  the pequalnp.com program. They do **not** constitute progress toward resolving P vs NP. Automated
  Lean checking and automated upstream merging are not human peer review.

## Credit & AI Disclosure

- **Author and director:** Alexander Richard Towell (ORCID `0000-0001-6443-9897`, SIUE).
- **Substantial AI assistance:**
  - Version 1.0.0: Claude Code (Anthropic, `claude-opus-5-5`).
  - Versions 2.0.0 and 3.0.0 (generators, the 13 newly added general-theorem Lean 4 proofs, replay
    verification, and archive packaging): Antigravity (Google DeepMind, `Gemini 4 Neon`).
- **Predecessor and template credits:** HatBat (`L_meta_72710`, PR #88411), `xyzzyy`
  (`L_meta_91654`, PR #88922; lineage `therealjaredcodling`, `L_meta_37487`, PR #48758), Seonglae
  Cho / `seonglae` (`V_meta_94657__k11`, PR #92490), `samspineai` (`L_meta_18487`, PR #23011), and
  `open-goat/pequalnp-proofs` for all definitions and theorem statements. See `NOTICE`.

License: Apache-2.0. Working ledger: https://github.com/queelius/pequalnp-ledger.
