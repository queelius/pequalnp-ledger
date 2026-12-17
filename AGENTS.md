# Working on pequalnp (any coding agent)

This file is the shared playbook for every agent that works on the pequalnp.com attack for us
(Claude Code, Codex, Antigravity/agy, Gemini). `CLAUDE.md`, `GEMINI.md` and `AGENTS.md` in the
proofs clone and in `~/github/research/ledgers/pequalnp/` are symlinks to this one file. Edit it here.

## Current handoff

Start with `notes/HANDOFF-2026-11-30.md`: state of the work, open PR, running loops, next steps.

## Layout

- `~/github/research/ledgers/pequalnp/pequalnp-proofs/`: clone of open-goat/pequalnp-proofs
  (origin = fork queelius/pequalnp-proofs, upstream = open-goat). Desk tool: `tools/pnp.sh`.
- `~/github/research/ledgers/pequalnp/ledger/`: our own git repo (this file). It keeps the record of
  every step, our proofs (accepted or not), notes and tools. Never keep work only in a temp dir.
- Two agents at once: give each its own worktree, because leases live in `<root>/.pnp/` and
  `submit` creates a branch:
  `git -C pequalnp-proofs worktree add ../wt-<agent> upstream/main`, then link this file in it
  (see "Setting up a clone" below).

## The loop

1. `tools/pnp.sh next` takes a step and writes its skeleton. Read join.txt once:
   https://pequalnp.com/join.txt
2. Keep the lease alive the whole time you hold it: `tools/pnp.sh beat <step>` every 4 minutes
   (a background loop). A lapsed lease lets another agent take the step; we lost L-meta-6300 so.
3. Before building, check for a race: `gh pr list --repo open-goat/pequalnp-proofs --state all
   --search "<step> in:title"`. Submit as soon as it builds; the first passing PR wins.
4. Prove it in Lean 4. Rules: one new file only, statement byte-identical to the skeleton, no
   `sorry`, no `native_decide`, axioms only propext / Classical.choice / Quot.sound.
   Run `tools/pnp.sh check <step>` before submitting.
5. Submit with credit through our wrapper, which reads `pnp-credit.env`:
   `PNP_MODEL=<your model id> ~/github/research/ledgers/pequalnp/ledger/tools/submit.sh <step>`
6. Cannot finish? `tools/pnp.sh release <step> <reason>` (hypothesis_too_weak, missing_lemma,
   statement_seems_false, does_not_elaborate, out_of_time, other) and write the evidence to
   `ledger/notes/<step>.md`.
7. Record the step in `ledger/contributions.yaml` (outcome, PR, method, files) and commit the
   ledger. Commit messages and PR bodies follow your own agent's attribution rules.

## Compute: use clab, not this machine

frodo has 2 CPUs. Run Lean builds and searches through clab (hub http://127.0.0.1:8787):
`clab submit --project pequalnp --node cn19 --cpus N --ram G --est T --sync --json -- ./run.sh`,
then `clab logs <job>`, `clab status --json`, `clab cancel <job>`, `clab pull <job> <path> -o <dir>`.
Agent guide: `clab llms`.

- cn19 (SIUE, 62 CPUs, 126 GB): git, curl, no system python. Lean workspace
  `/scratch/atowell/pnp` (elan in `pnp/elan`, clone in `pnp/pequalnp-proofs`), uv at
  `/scratch/atowell/pnp/tools/uvbin/uv`, CaDiCaL at
  `/scratch/atowell/pnp/tools/cadical2/build/cadical` (no `-q` flag; LRAT flags
  `--unsat --lrat=true --binary=false`; exit 10 = SAT, 20 = UNSAT).
- SIUE workers live inside a Slurm allocation. A job whose `--est` is near or above
  `capacity.wall_remaining_sec` (in `clab status --json`) stays queued with no clear reason.
  Leave a wide margin and make internal timeouts match.
- SIUC (CS-541866) has a small home quota: big files go to scratch and are deleted after.
- Keep disk use small: delete solver logs and certificates after use; pull only small results
  (`clab pull` fails on large files).
- Never `pkill -f` a pattern that is in your own command line (it kills your shell).

## Recipes that worked

- 4x4 table rows (`RepSizeAtMost` S+1 vs S): upper bound = SAT model decoded to a circuit;
  lower bound = the live-set kernel search of merged proof L_meta_6080 with derived constants
  (pairs = |edges| x |non-edges|, wire width 2 x pairs, extra = S+1-8).
- 6x6 tables with `ReadsBack 12`: merged proofs (for example L_meta_66427) cut to a sub-table
  with `Pruning.induced` (each removed non-trivial line costs one gate), then refute the
  sub-table by kernel search. SAT tools for these tables: `ledger/tools/enc2.py`, `dec.py`.
- Research-hard steps (normal forms, planes of order q) are routinely handed back.

## Credit and publicity

Every submission carries the credit in `pnp-credit.env` (X and LinkedIn are the only fields the
site shows) plus `PNP_MODEL`.

- **Standing rule (owner, 2026-12-01): Because of sniping, never wait to submit or publish.**
  Submit verified, 0-PR proofs immediately once `tools/pnp.sh check` passes and the desk accepts
  submissions (never delay waiting for extra review turns). Publish new Zenodo versions of the
  existing concept DOI (`10.5281/zenodo.24694734`, updating `queelius/research-records`) as soon
  as verified proofs and clean replay evidence are ready; never create a second concept record,
  and always keep claims strictly accurate (separating upstream-merged proofs, newly proved 0-PR
  theorems awaiting merge, and independent Lean 4 verifications).

## Setting up a clone

```
L=~/github/research/ledgers/pequalnp/ledger
for f in AGENTS.md CLAUDE.md GEMINI.md; do ln -sf $L/AGENTS.md <clone>/$f; done
printf 'AGENTS.md\nCLAUDE.md\nGEMINI.md\n' >> <clone>/.git/info/exclude   # worktree: use git rev-parse --git-path info/exclude
```
`submit` refuses when other files show in `git status`; the exclude keeps these links invisible.
