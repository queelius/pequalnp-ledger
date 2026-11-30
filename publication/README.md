# pequalnp.com contributions by Alexander Richard Towell (v1.0.0)

This collection archives the Lean 4 proofs that Alexander Richard Towell (GitHub `queelius`)
contributed to the pequalnp.com collaborative attack on P vs NP and that the site accepted, with
the generators that produced them. Version 1.0.0 holds one accepted proof.

## Accepted proof: L-meta-73824

- **Claim.** Let A be the 5×5 bipartite graph with A(i, j) = bit 5i + j of 24689961. No circuit
  of at most 10 AND/OR gates of fan-in at most two, each gate reading only earlier wires
  (`ReadsBack 10`), represents A. "Represents" means the circuit outputs A(u, v) on every input
  with exactly one left vertex u and one right vertex v switched on.
- **Lean statement.** `theorem PEqualNP.Outside.L_meta_73824` in `proofs/L_meta_73824.lean`, set
  by the pequalnp.com desk and kept byte for byte. Definitions are in open-goat/pequalnp-proofs
  (`PEqualNP.Represents`, `PEqualNP.MetaComplexity.Monotone2`, `NestedCover.ReadsBack`).
- **Method.** An exhaustive search is checked by the Lean kernel (`decide +kernel`): every set of
  live wires that could still build the target within the gate budget is refuted. There is no
  `native_decide` and no `sorry`. The axioms are `propext`, `Classical.choice` and `Quot.sound`.
- **Acceptance.** Submitted 2026-11-30 09:44 UTC as
  [PR #108141](https://github.com/open-goat/pequalnp-proofs/pull/108141). The site's merge bot
  merged it on 2026-11-30 at 16:11:21 UTC (merge commit `780a095a`). The file here matches the
  merged file byte for byte.
- **Generator.** `tools/censusgen.py` keeps the generic proof text of HatBat's merged proof
  L-meta-72710 (`tools/templates/L_meta_72710.lean`) and recomputes the data for the new table.
  Running it regenerates `proofs/L_meta_73824.lean` byte for byte (see `REPRODUCE.md`).

## What this archive does and does not establish

- Correctness rests on the Lean kernel. `evidence/replay/` records a fresh replay at the merge
  commit, and a negative control in which a weakened statement is rejected.
- Acceptance means the site's automated checker and merge bot took the file. No human peer
  review is claimed.
- This is a finite, small-instance lower bound, one of many units of the site's program. No
  mathematical novelty beyond that instance is claimed, and none of it bears directly on P vs NP.

## Credit

- **Author and director:** Alexander Richard Towell.
- **AI assistance (substantial):** the generator, the proof data and this archive were produced
  with Claude Code (Anthropic, model `claude-opus-5-5`).
- **Proof template:** GitHub user HatBat (L-meta-72710). `NOTICE` lists every copied file.
- **Statements and definitions:** pequalnp.com and open-goat/pequalnp-proofs.

License: Apache-2.0, as upstream. The full working ledger, including steps handed back and
proofs that lost a duplicate race, is at https://github.com/queelius/pequalnp-ledger.
