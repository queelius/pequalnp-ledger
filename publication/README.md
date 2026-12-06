# pequalnp.com Contributions Archive (v4.0.0)

**Author:** Alexander Richard Towell (`queelius`, ORCID [`0000-0001-6443-9897`](https://orcid.org/0000-0001-6443-9897), Southern Illinois University Edwardsville)  
**Concept DOI (all versions):** [`10.5281/zenodo.24694734`](https://doi.org/10.5281/zenodo.24694734)  
**Source ledger:** [`queelius/pequalnp-ledger`](https://github.com/queelius/pequalnp-ledger)  
**Upstream repository:** [`open-goat/pequalnp-proofs`](https://github.com/open-goat/pequalnp-proofs) (pinned at `upstream/main` commit `bfe4ce9a68ef24ab1c77b60453fe7a48a9126f0c`)  
**License:** Apache-2.0 (see `NOTICE` for adapted template attributions)

## Scope & Strict Separation of Verification Status

This v4.0.0 snapshot archives **127 Lean 4.36.0 kernel-verified proofs** (zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) plus **12 open-source proof-certificate generators**, strictly separated by upstream status as of `2026-12-06T14:03:07.162309+00:00`:

1. **Upstream-accepted & merged byte-identical on `open-goat/pequalnp-proofs` `main` (20 proofs):**
   `L-clb-282` (#215440), `L-clb-284` (#215441), `L-clb-302` (#215205), `L-clb-304` (#215206), `L-clb-508` (#214871), `L-clb-516` (#214873), `L-clb-519` (#215087), `L-clb-729` (#215838), `L-clb-775` (#215829), `L-clb-802` (#215945), `L-clb-814` (#215942), `L-lib-25511` (#215022), `L-lib-25512` (#215024), `L-lib-26406` (#216234), `L-lib-26408` (#216244), `L-lib-26700` (#216371), `L-lib-27119` (#216483), `L-meta-100309` (#123641), `L-meta-171465` (#215956), `L-meta-73824` (#108141)
2. **Submitted leased PRs awaiting upstream CI / lander commit (34 proofs):**
   `L-clb-771` (#215869), `L-clb-776` (#215893), `L-clb-779` (#215877), `L-clb-795` (#215931), `L-lib-25914` (#215862), `L-lib-27335` (#217094), `L-lib-27337` (#217077), `L-lib-27338` (#217058), `L-lib-27339` (#217040), `L-lib-27340` (#217027), `L-lib-27341` (#217005), `L-lib-27342` (#216986), `L-lib-27343` (#216972), `L-lib-27344` (#216960), `L-lib-27346` (#216946), `L-lib-27347` (#216909), `L-lib-27348` (#216877), `L-lib-27349` (#216848), `L-lib-27350` (#216825), `L-lib-27351` (#216807), `L-lib-27352` (#216787), `L-lib-27353` (#216760), `L-lib-27354` (#216720), `L-lib-27355` (#216685), `L-lib-27375` (#217126), `L-lib-27398` (#217163), `L-lib-27400` (#217141), `L-lib-27437` (#217192), `L-lib-27449` (#217114), `L-lib-27450` (#217150), `L-lib-27501` (#217201), `L-lib-27522` (#217178), `L-lib-27647` (#217239), `L-lib-27658` (#217225)
3. **Earmarked verified proofs awaiting lease availability (28 proofs, not yet upstream-accepted):**
   `L-clb-291`, `L-clb-474`, `L-clb-475`, `L-clb-514`, `L-clb-534`, `L-clb-546`, `L-clb-566`, `L-clb-721`, `L-clb-733`, `L-clb-777`, `L-clb-781`, `L-clb-801`, `L-clb-812`, `L-lib-25478`, `L-lib-25487`, `L-lib-25488`, `L-lib-25492`, `L-lib-25494`, `L-lib-25499`, `L-lib-25500`, `L-lib-25501`, `L-lib-25502`, `L-lib-25505`, `L-lib-25516`, `L-lib-25518`, `L-lib-25519`, `L-lib-25649`, `L-lib-3443`
4. **Independently proved & kernel-verified proofs (45 proofs, including `L-meta-171466`, `L-meta-171467`, `L-clb-796`, and carried-forward finite-table verifications; no duplicate PRs opened and no discovery priority claimed).**

## Major Additions in v4.0.0 (since v3.0.0 / `10.5281/zenodo.24888653`)

- **New upstream-accepted general circuit lower bounds:**
  - `L-clb-729`, `L-clb-771`, `L-clb-775`, `L-clb-776`, `L-clb-779` (symmetric/monotone circuit lower bounds & Razborov approximation family)
  - `L-clb-795` (symmetric circuit edge-parity lower bound `2^((N-2)/8+1) <= C.size`)
  - `L-clb-802` (ordered-pair `g = 34` symmetric 3-colourability projection via `S_q -> S_N` lift + Support Theorem + band invariance)
  - `L-clb-814` & `L-meta-171465` (`g = 17` monotone non-3-colourability lower bounds via Erdős-Rado sunflower + Razborov approximation)
- **New upstream-accepted graph 3-colourability & directed two-walker proofs + reusable generators:**
  - `L-lib-26406` (28-vertex, 54-edge 3-colouring UNSAT, 157 pts), `L-lib-27119` (15-vertex, 27-edge 3-colouring UNSAT, 100 pts), plus 29 additional verified 3-colouring UNSAT PRs queued in upstream CI (`col3_batch.py`)
  - `L-lib-26408` (directed two-walker lasso construction, `twowalk_batch.py`) and `L-lib-26700` (8-vertex directed graph no-two-walker bitmask pruning proof, `nowalk_batch.py` / `nowalk_cert_batch.py`)
- **Complete independent formalizations archived:**
  - `L-meta-171466` (2,081-line monotone circuit normal form + zero-propagation deletion step) and `L-meta-171467` (2,689-line iterative table lower bound `2N + t/2 <= s + 4`), both Lean 4.36.0-verified with standard axioms only.

## AI-Assistance Disclosure & Limitations

- These are formal proofs of individual sub-lemmas and finite bounds within the `pequalnp.com` program; no claim of progress toward resolving P vs NP is made.
- Directed and authorized by Alexander Richard Towell with substantial AI assistance from Claude Code (Anthropic, `claude-opus-5-5`, v1.0.0) and Antigravity (Google DeepMind, Gemini 4 Neon, v2.0.0–v4.0.0).
- No independent human peer review is claimed; verification is via the Lean 4.36.0 kernel and the upstream `open-goat/pequalnp-proofs` automated CI checker for upstream-accepted items.
