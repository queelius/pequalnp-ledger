# pequalnp ledger

Our own record of work on the [pequalnp.com](https://pequalnp.com) collaborative attack on
P vs NP, done as `queelius` with Claude Code. The shared repo
(open-goat/pequalnp-proofs) keeps only accepted proofs. This folder keeps everything we did:
proofs that lost a duplicate race, counterexamples, hand-back evidence and the tools behind them.

- `contributions.yaml` lists one record per desk step, with its outcome, PR, method and files.
- `proofs/` holds the Lean files we built, including the ones beaten by another PR.
- `notes/` holds the written evidence for steps handed back (counterexamples, partial bounds).
- `tools/` holds the generators and encoders, kept here because the session scratchpad is wiped.

## Plan for archiving

When the ledger has a few accepted results, deposit a versioned snapshot on Zenodo for a DOI
(creator: Alexander Towell, ORCID 0000-0001-6443-9897). The simplest route is a GitHub repo
with the Zenodo integration, which mints a DOI per release. Nothing is published yet.

License: our files are Apache-2.0, matching the upstream repo. Files adapted from upstream
proofs say so in their header.
