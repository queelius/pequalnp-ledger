# pequalnp.com contributions by Alexander Richard Towell (v2.0.0)

This collection archives Lean 4 circuit-complexity proofs, open-source proof-certificate generators,
and fresh kernel-replay verification evidence produced by Alexander Richard Towell (GitHub
`queelius`) for the [pequalnp.com](https://pequalnp.com) collaborative P vs NP program.

Version 2.0.0 extends v1.0.0 (`10.5281/zenodo.24694735`) under the same concept DOI
(`10.5281/zenodo.24694734`). To keep acceptance, novelty, and verification strictly separate, the
**37 Lean 4 kernel-verified proofs** in this archive are divided into three distinct categories:

| Category | Count | Upstream Status | Discovery Priority Claimed? |
|---|---:|---|---|
| **1. Upstream-accepted (`proofs/accepted/`)** | **1** | Merged into `open-goat/pequalnp-proofs` (PR #108141) | Accepted by upstream merge bot |
| **2. Newly proved, 0-PR uncontested (`proofs/zero_pr/`)** | **4** | Unsubmitted (desk paused; 0 open/merged PRs at audit) | First-verified locally; not yet upstream-accepted |
| **3. Independent verified (`proofs/independent/`)** | **32** | Unsubmitted (pre-existing upstream PRs already queued) | **No** (independent generator output & verification only) |

All 37 proofs were freshly replayed in isolated Lean 4.36.0 worktrees pinned to
`open-goat/pequalnp-proofs` commit `083ffc8ae0eee960f68c9c8c37dffeac2df0438c` (Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), passing with exit code 0, axioms strictly
`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`, and `37/37` PASS on
upstream `.github/scripts/outside-guard.mjs` (`checkProofFile`, `checkPlain`, size `<= 512 KiB`).

---

## 1. Upstream-accepted proof (1)

- **`L-meta-73824`** (`proofs/accepted/L_meta_73824.lean`, carried from v1.0.0):
  - **Claim.** For the 5x5 bipartite graph A with A(i, j) = bit 5i + j of 24689961, no fan-in-2
    AND/OR circuit of at most 10 gates with `ReadsBack 10` represents A.
  - **Acceptance.** Submitted 2026-11-30 09:44:16 UTC as
    [PR #108141](https://github.com/open-goat/pequalnp-proofs/pull/108141); merged by the site's
    lander bot on 2026-11-30 at 16:11:21 UTC (merge commit `780a095a0124ea83063cee96fd248b569ae3ebd1`).
    Byte-identical to upstream `PEqualNP/Outside/L_meta_73824.lean`.
  - **Generator.** `tools/censusgen.py` regenerates `L_meta_73824.lean` byte for byte from HatBat's
    merged proof `tools/templates/L_meta_72710.lean` (PR #88411).

## 2. Newly proved, 0-PR uncontested proofs awaiting desk unpause (4)

GitHub PR audits (`gh pr list --repo open-goat/pequalnp-proofs --state all`) confirmed **zero open
or merged PRs** for these 4 newly posted units as of 2026-12-01 02:18 UTC. Upstream submission was
blocked by the pequalnp.com desk pause (`tools/pnp.sh` exits 3 while paused), so these proofs are
**not yet upstream-accepted**:

- **`L-meta-115550`** (`proofs/zero_pr/L_meta_115550.lean`, 162 KB, 41 s Lean): no monotone
  (`Monotone2`) fan-in-2 AND/OR circuit of at most 8 gates computes 4-vertex triangle detection on 6
  edge inputs (truth table `18370407733032681600`). Proved via `tools/exact_dag.cpp` (`LowerBin`
  subcube DAG, 526 nodes).
- **`L-meta-115551`** (`proofs/zero_pr/L_meta_115551.lean`, 162 KB, 43 s Lean): no fan-in-2
  AND/OR/NOT circuit (`FanInTwo`) with at most 1 NOT gate and at most 8 total gates computes 4-vertex
  triangle detection on 6 edge inputs. Proved via `tools/exact_dag.cpp` (`LowerBin` subcube DAG).
- **`L-meta-115542`** (`proofs/zero_pr/L_meta_115542.lean`, 303 KB, 78 s Lean):
  `¬ RepSizeAtMost (fun u v : Fin 6 => decide (u ≠ v)) 17` (6x6 crown graph requires > 17 monotone
  gates). Standalone single-file adaptation of `L_meta_18487.lean` (`samspineai`, PR #23011).
- **`L-meta-115543`** (`proofs/zero_pr/L_meta_115543.lean`, 403 KB, 97 s Lean):
  `¬ RepSizeAtMost (fun u v : Fin 7 => decide (u ≠ v)) 21` (7x7 crown graph requires > 21 monotone
  gates). Standalone single-file adaptation of `L_meta_18487.lean` (`samspineai`, PR #23011).

## 3. Open-source Lean 4 certificate generators (`tools/`)

Version 2.0.0 adds two self-contained, Apache-2.0 Lean 4 proof-certificate generators alongside
`tools/censusgen.py`:

1. **Exact circuit size (`V_exact`) generator** (`tools/exactgen.py`, `tools/exact_dag.cpp`,
   `tools/exact_template.py`): combines a C++20 bottom-up subcube `LowerBin` DAG lower-bound prover
   (`n <= 7`, modulo NOT via canonicalization) with CaDiCaL SAT circuit synthesis and a Lean 4
   emitter (`import PEqualNP.Defs` only). Adapts the Lean verifier core of merged proof
   `V_meta_94657__k11.lean` (Seonglae Cho / `seonglae`, PR #92490).
2. **Monotone "NOT saves nothing" (`mono6` / `mono7`) generator** (`tools/mono7gen.py`,
   `tools/mono7_solver.py`, `tools/mono7_dag.py`, `tools/mono7_template.py`):
   - **Tier-1 (`FreeAIG`)**: embedded C++17 cofactor gate-elimination + 64-pair live-set search
     paired with boundary-row CaDiCaL monotone witness synthesis, producing ~50 KB proofs that
     verify in 15-25 s in Lean 4 (adapts the `FreeAIG` core of `L_meta_91654.lean`, `xyzzyy`,
     PR #88922).
   - **Tier-2 (`LowerBin` DAG via `mono7_dag.py`)**: bridges `exact_dag.cpp` subcube DAG certificates
     into `HasCircuitSize -> Monotone2` proofs using `flatSum` + `foldl_evalBit` (reusing
     `exact_template.py`).

## 4. Independently generated & verified proofs with pre-existing queued PRs (32)

`proofs/independent/` archives **32 independently generated, Lean 4 kernel-verified proofs**
produced by `exactgen.py` and `mono7gen.py`:

- **17 `V_exact` (`n=7`, `k=8..12`) proofs** (`V_meta_93936__k8.lean` .. `V_meta_97387__k12.lean`),
  certifying exact fan-in-2 AND/OR/NOT circuit sizes (`HasCircuitSize 7 f k` and minimality `k <= t`).
- **14 `mono6` (`n=6`) proofs** (`L_meta_84355.lean` .. `L_meta_92010.lean`; 1 Tier-1, 13 Tier-2)
  and **1 `mono7` (`n=7`) proof** (`L_meta_115457.lean`, Tier-1, 50 KB, 15 s Lean), proving that NOT
  gates save no gates for each monotone function.

Pre-flight GitHub PR audits caught that earlier open PRs from other contributors were already queued
in `open-goat/pequalnp-proofs` for all 32 of these units during the upstream checker backlog.
Accordingly, **no duplicate PRs were opened, no upstream acceptance is claimed, and no discovery
priority is claimed** for these 32 proofs. See `collection.json` for exact theorem names, SHA-256
digests, claims, and generator metadata.

## 5. Verification, negative controls, and scope

- **Fresh replay (`evidence/replay/`):** All 37 proofs passed fresh isolated-worktree Lean 4.36.0
  checks (`summary.tsv`), with axioms `[propext, Classical.choice, Quot.sound]` only.
- **Negative controls (`evidence/replay/negative.tsv`):** 6 mutated-statement controls spanning
  every family (census `size <= 11`, `V_exact` `k=8 -> 7`, `mono7` Tier-1 `size <= s - 1`, `mono6`
  Tier-2 `size <= s - 1`, 0-PR triangle `size <= 9`, 0-PR crown `17 -> 19`) were all rejected by
  Lean (`exit 1`).
- **Generator regeneration (`evidence/replay/replay.txt`):** `censusgen.py` regenerated
  `L_meta_73824.lean` byte for byte; `exactgen.py` ran deterministically across two repeated runs
  and passed Lean; `mono7gen.py` regenerated both a Tier-1 (`L_meta_84355`) and Tier-2
  (`L_meta_87861`) proof from statement-only skeletons and passed Lean.
- **Scope & limitations:** These are finite, small-instance circuit bounds and proof-certificate
  generators within the pequalnp.com program. They do **not** constitute progress toward resolving
  P vs NP. Automated Lean checking and automated upstream merging (for `L-meta-73824` only) are not
  human peer review.

## Credit & AI Disclosure

- **Author and director:** Alexander Richard Towell (ORCID `0000-0001-6443-9897`, SIUE).
- **Substantial AI assistance:**
  - Version 1.0.0 (`censusgen.py`, `L-meta-73824`, v1 archive): Claude Code (Anthropic,
    `claude-opus-5-5`).
  - Version 2.0.0 (`exactgen.py`, `exact_dag.cpp`, `mono7gen.py`, `mono7_solver.py`, `mono7_dag.py`,
    the 36 newly archived proofs, replay verification, and v2 archive): Antigravity (Google
    DeepMind, `Gemini 4 Neon`).
- **Predecessor and template credits:** HatBat (`L_meta_72710`, PR #88411), `xyzzyy`
  (`L_meta_91654`, PR #88922; lineage `therealjaredcodling`, `L_meta_37487`, PR #48758), Seonglae
  Cho / `seonglae` (`V_meta_94657__k11`, PR #92490), `samspineai` (`L_meta_18487`, PR #23011), and
  `open-goat/pequalnp-proofs` for all definitions and desk theorem statements. See `NOTICE`.

License: Apache-2.0. Working ledger: https://github.com/queelius/pequalnp-ledger.
