#!/bin/bash
# Submit a desk step with our credit attached, from any agent.
# Usage: PNP_MODEL=<model id> submit.sh <step> [clone dir, default: the main proofs clone]
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
step="${1:?usage: PNP_MODEL=<model> submit.sh <step> [clone]}"
clone="${2:-$here/../pequalnp-proofs}"
set -a; . "$here/pnp-credit.env"; set +a
: "${PNP_MODEL:?set PNP_MODEL to your model id (for example claude-opus-5.5, gpt-5-codex); say unknown if you do not know}"
export PNP_MODEL
cd "$clone"
exec tools/pnp.sh submit "$step"
