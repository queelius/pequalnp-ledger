# pequalnp.com & OpenGoat `pnp` Contributions Archive (v6.0.0)

**Author:** Alexander Richard Towell (`queelius`, ORCID [`0000-0001-6443-9897`](https://orcid.org/0000-0001-6443-9897), Southern Illinois University Edwardsville, `lex@metafunctor.com`)  
**Concept DOI (all versions):** [`10.5281/zenodo.24694734`](https://doi.org/10.5281/zenodo.24694734)  
**Version:** `6.0.0` (2026-12-14; supersedes v5.0.0 `10.5281/zenodo.24894742`)  
**Source ledger:** [`queelius/pequalnp-ledger`](https://github.com/queelius/pequalnp-ledger) (pinned at commit `8ccf3d5ab49753277aa4623026487b2009351697`)  
**License:** Apache-2.0 (see `LICENSE` and `NOTICE` for adapted template attributions)

## Scope & Strict Separation of Verification Status

Version 6.0.0 preserves **100% of all 127 v1-v5 Lean 4.36.0 proofs and 12 certificate generators** intact under `proofs/` and `tools/`, and adds **22 new OpenGoat `pnp` v2 Lean 4.36.0 proofs** (plus 1 archived draft and campaign documentation) under `og_v2/`, for a total of **149 Lean 4.36.0 kernel-verified proofs** (zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`):

### Part A — OpenGoat `pnp` v2 Campaign (`og_v2/`, added in v6.0.0, 2026-12-14)

Checked locally with `og check` (Lean 4.36.0, Mathlib `fc4f59e577fe`, `og-judge@sha256:908cb6fbb3e89a62cc0d2ab63f9bc11f2ef7236c7264fa6cd01b753a70e62abb`) and strictly separated by hub judge verdict as recorded at ledger commit `8ccf3d5`:

1. **Judge-accepted & settled on OpenGoat `pnp` hub (`og_v2/accepted/`, 16 tasks: 15 `proved`, 1 `refuted`, 1,018p):**
   - **5 settled L3 proofs (600p):**
     - `08e071ffe25d` (**L3 150p**, `proved`): exact matchgate path-tensor contraction on a 9-vertex graph (`pathTensor = pathScale * reducedPath`, 64-term exact external sum, zero `decide +kernel`).
     - `ea024cf55706` (**L3 126p**, `proved`): primitive `Nat.gcd` / `Rat` partial rank-1 block rescaling (`lead-equal`, zero `decide +kernel`).
     - `131dc51889e4` (**L3 108p**, `proved`): `AGL(2,5)` symmetry reduction and pairwise 6-arc interference (`|cols S union cols T| <= 17`).
     - `63a5e4e62d3c` (**L3 108p**, `proved`): nilpotent strict-lower-triangular `17 x 17` matrix geometric-series inversion (`lead-equal`, zero `decide +kernel`).
     - `b2b3db3d31e9` (**L3 108p**, `proved`): functional-graph cycle-minimum `Equiv` bijection (`lead-not-equal`, zero `decide +kernel`).
   - **11 additional settled tasks (418p):**
     - `a75148f5cb29` (**63p**, `refuted`): explicit `m = 1, n = 1` counterexample refuting a false cut piece.
     - `b967679085ac` (**L2 52p**, `proved`): exact pricing upper bound (`not-gates`, zero `decide +kernel`).
     - `df0eb2bdfb24` (38p), `f058e4075ed2` (38p), `c45391479d94` (38p), `60755696cc77` (32p), `4d456fd7cf63` (32p), `4fe43f61cdeb` (32p), `3789200aa957` (32p), `23efd3b39971` (31p), `1827e99aa179` (30p) (`colouring-template`).
2. **Submitted & queued at hub judge (`og_v2/submitted_queued/`, 3 tasks, local `og check` PASS, 134p):**
   - `3c04195837cc` (**L2 72p**, sparse 2-point 4-bit spectral witness, zero `decide +kernel`), `fd238e393913` (30p), `071becbdbb25` (32p). Not yet settled by hub judge at commit `8ccf3d5`.
3. **Locally verified, rejected by hub kernel (`og_v2/local_pass_hub_kernel_rejected/`, 3 tasks, zero trust penalty):**
   - `edebc3cb74c8` (42p), `2f12053c1d3c` (42p), `3b40d8a811de` (30p): passed local `og check` cleanly, received `rejected: kernel` at the hub judge due to large 40k-57k-node `decide +kernel` bitmask DFS calls. Archived transparently for methodological documentation.
4. **Archived draft (`og_v2/drafts/e5a51b8cc020.lean`):** cleanly dropped Wave 2 `Stab(0,1)` orbit-reduced draft (not counted among the 149 verified proofs).

### Part B — Carried-Forward v1-v5 `pequalnp.com` Archive (`proofs/` and `tools/`, 127 proofs + 12 generators, preserved byte-for-byte from v5.0.0)

Pinned at `open-goat/pequalnp-proofs` commit `fe06c84df7aaed02d18a7b010fbfd1a404404f5a`:
1. `proofs/accepted/` (**49 proofs**): upstream-accepted and merged byte-identical into `open-goat/pequalnp-proofs` `main`.
2. `proofs/submitted_open_pr/` (**5 proofs**): leased PRs submitted and awaiting upstream CI/landing as of v5.0.0.
3. `proofs/earmarked_zero_pr/` (**28 proofs**): earmarked verified proofs awaiting lease availability.
4. `proofs/independent_verified/` (**45 proofs**): independently proved and kernel-verified proofs (including `L-meta-171466` and `L-meta-171467`; no duplicate PRs opened and no discovery priority claimed).
5. `tools/` (**12 open-source certificate generators**): `censusgen.py`, `exactgen.py`, `exact_dag.cpp`, `exact_template.py`, `mono7gen.py`, `mono7_dag.py`, `mono7_solver.py`, `mono7_template.py`, `col3_batch.py`, `twowalk_batch.py`, `nowalk_batch.py`, `nowalk_cert_batch.py`.

## AI-Assistance Disclosure & Limitations

- These are formal proofs of individual sub-lemmas, counterexamples, and finite bounds within the `pequalnp.com` / OpenGoat `pnp` program; no claim of progress toward resolving P vs NP is made.
- Directed and authorized by Alexander Richard Towell with substantial AI assistance from Anthropic Claude (`Claude Opus 5.5`, v1.0.0 and v6.0.0) and Google DeepMind (`Gemini 4 Neon` via Antigravity, v2.0.0-v6.0.0).
- No independent human peer review is claimed; verification is via the Lean 4.36.0 kernel, local `og check`, and the upstream `open-goat` automated judge/CI checkers for accepted items.
