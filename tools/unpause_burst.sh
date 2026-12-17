#!/usr/bin/env bash
# Gently watch pequalnp.com/desk/board for issuing != "paused", then burst-claim and submit
# verified proofs from ledger/proofs/presolved/ in descending point order across our 3 worktrees.
#
# Usage:
#   PNP_MODEL=gemini-4-neon unpause_burst.sh [--poll SEC] [--once] [--dry-run] [--forecast NN]
#
# Presolved contract (each ready unit in ledger/proofs/presolved/):
#   <stem>.meta.json : {"unit": "L-meta-...", "points": 191, "file": "lean/PEqualNP/Outside/...",
#                       "kind": "prove"|"refute"|"value", "value_k": null|<int>,
#                       "lean_file": optional path (default: <stem>.lean)}
#   <stem>.lean      : Lean-verified proof matching the exact /desk/row statement.
#
# Rules enforced:
# - NEVER calls /desk/next while paused (only read-only GET /desk/board every --poll seconds).
# - NEVER submits --unleased (always leases at full price via `pnp.sh next --unit <id>`).
# - Holds at most 3 units across pequalnp-proofs, wt-2, wt-3; heartbeats every 240s while held.
# - Serializes local `lake build` (`pnp.sh check`) via flock on shared lean/.lake.
set -euo pipefail

BASE="$HOME/github/research/ledgers/pequalnp"
LEDGER="$BASE/ledger"
PRESOLVED="$LEDGER/proofs/presolved"
SUBMITTED_META="$PRESOLVED/.submitted"
SUBMITTED_PROOFS="$LEDGER/proofs/submitted"
LOG="$LEDGER/notes/unpause_burst.log"
LOCKFILE="/tmp/pnp-lake.lock"
CLONES=("$BASE/pequalnp-proofs" "$BASE/wt-2" "$BASE/wt-3")

POLL_SEC=120
ONCE=0
DRY_RUN=0
FORECAST="${PNP_FORECAST:-}"
ALLOW_DUP="${BURST_ALLOW_DUPLICATE:-0}"
export PNP_MODEL="${PNP_MODEL:-gemini-4-neon}"

while [ $# -gt 0 ]; do
  case "$1" in
    --poll) POLL_SEC="${2:?--poll requires seconds}"; shift 2 ;;
    --once) ONCE=1; shift ;;
    --dry-run) DRY_RUN=1; shift ;;
    --forecast) FORECAST="${2:?--forecast requires 0..100}"; shift 2 ;;
    *) echo "Usage: $0 [--poll SEC] [--once] [--dry-run] [--forecast NN]" >&2; exit 2 ;;
  esac
done

mkdir -p "$PRESOLVED" "$SUBMITTED_META" "$SUBMITTED_PROOFS" "$(dirname "$LOG")"
log() { echo "$(date -u +%FT%TZ) [burst] $*" | tee -a "$LOG"; }

# List pending presolved items sorted by descending priority, descending points, ascending size:
# "<points>\t<unit>\t<kind>\t<value_k>\t<meta_path>\t<lean_path>\t<priority>"
list_queue() {
  python3 - "$PRESOLVED" <<'PY'
import glob, json, os, sys
d = sys.argv[1]
items = []
for mp in sorted(glob.glob(os.path.join(d, "*.meta.json"))):
    try:
        m = json.load(open(mp, encoding="utf-8"))
    except Exception as e:
        print(f"WARN invalid meta {mp}: {e}", file=sys.stderr)
        continue
    unit = m.get("unit") or m.get("gap_id")
    pts = int(m.get("points") or 0)
    prio = int(m.get("priority") or (1000 if m.get("uncontested") else 0))
    kind = m.get("kind") or "prove"
    vk = m.get("value_k")
    stem = mp[:-len(".meta.json")]
    lf = m.get("lean_file") or (stem + ".lean")
    if not os.path.isabs(lf):
        lf = os.path.join(d, lf)
    if not unit or not os.path.isfile(lf):
        continue
    items.append((prio, pts, os.path.getsize(lf), unit, kind, "" if vk is None else str(vk), mp, lf))
items.sort(key=lambda x: (-x[0], -x[1], x[2], x[3]))
for prio, pts, _, unit, kind, vk, mp, lf in items:
    print(f"{pts}\t{unit}\t{kind}\t{vk}\t{mp}\t{lf}\t{prio}")
PY
}

check_issuing() {
  curl -fsS -m 20 "https://pequalnp.com/desk/board" 2>/dev/null | python3 -c '
import json, sys
try:
    d = json.load(sys.stdin)
    print(d.get("issuing", "unknown"), d.get("offerable_now", "?"), (d.get("not_offerable") or {}).get("pr_open", "?"))
except Exception:
    print("error ? ?")
'
}

submit_one_slot() {
  local clone="$1" pts="$2" unit="$3" kind="$4" vk="$5" meta="$6" lean="$7"
  local slot_name; slot_name="$(basename "$clone")"
  local work="/tmp/pnp-swarm/burst/${unit}"
  mkdir -p "$work"
  cd "$clone"

  # 0. Pre-flight GitHub PR race check (never open duplicates on already-merged or open-PR units)
  local pr_state
  pr_state="$(gh pr list --repo open-goat/pequalnp-proofs --state all --search "$unit in:title" --json number,state,title 2>/dev/null | python3 - "$unit" <<'PY'
import json, sys
u = sys.argv[1]
try:
    prs = [p for p in json.load(sys.stdin) if u in p.get("title", "")]
except Exception:
    print("UNKNOWN"); sys.exit(0)
merged = [p["number"] for p in prs if p.get("state") == "MERGED"]
opened = [p["number"] for p in prs if p.get("state") == "OPEN"]
if merged:
    print(f"MERGED {merged[0]}")
elif opened:
    print(f"OPEN {opened[0]}")
else:
    print("CLEAN")
PY
)"
  case "$pr_state" in
    MERGED\ *)
      log "[$slot_name] SKIP $unit: already $pr_state — archiving"
      mv "$meta" "$SUBMITTED_META/$(basename "$meta").merged" 2>/dev/null || true
      return 1 ;;
    OPEN\ *)
      if [ "$ALLOW_DUP" != "1" ]; then
        log "[$slot_name] SKIP $unit: rival PR $pr_state already open (0-PR rule)"
        return 1
      fi ;;
  esac

  # Ensure clean detached upstream/main before leasing
  git checkout -q --detach upstream/main 2>/dev/null || true
  rm -f ".pnp/${unit}.json" ".pnp/${unit}.checked"

  # 1. Lease the exact unit at full price (never --unleased!)
  log "[$slot_name] leasing $unit (${pts}p, kind=$kind, k=${vk:-none})..."
  if ! tools/pnp.sh next --unit "$unit" > "$work/next.log" 2>&1; then
    local why; why="$(tail -n 3 "$work/next.log" | tr '\n' ' ')"
    log "[$slot_name] SKIP $unit: lease refused ($why)"
    # If already proved/settled/withdrawn, archive so we don't retry forever
    if grep -qiE "settled|proved|closed|withdrawn|not open|already" "$work/next.log"; then
      mv "$meta" "$SUBMITTED_META/$(basename "$meta").skipped" 2>/dev/null || true
    fi
    return 1
  fi

  # Start heartbeat loop immediately (every 240s)
  (while true; do sleep 240; tools/pnp.sh beat "$unit" >/dev/null 2>&1 || exit 0; done) &
  local hb=$!
  cleanup_hb() { kill "$hb" 2>/dev/null || true; wait "$hb" 2>/dev/null || true; }

  # 2. For value units, materialize V_<id>__k<k>.lean via pnp.sh value
  if [ "$kind" = "value" ] || [ -n "$vk" ]; then
    if [ -z "$vk" ]; then
      log "[$slot_name] ERROR $unit: value unit missing value_k in meta.json; releasing"
      cleanup_hb
      tools/pnp.sh release "$unit" other >/dev/null 2>&1 || true
      rm -f ".pnp/${unit}.json"
      return 1
    fi
    if ! tools/pnp.sh value "$unit" "$vk" > "$work/value.log" 2>&1; then
      log "[$slot_name] ERROR $unit: pnp.sh value $vk failed ($(tail -n 2 "$work/value.log" | tr '\n' ' '))"
      cleanup_hb
      tools/pnp.sh release "$unit" other >/dev/null 2>&1 || true
      rm -f ".pnp/${unit}.json"
      return 1
    fi
  fi

  # 3. Resolve exact target file from .pnp/<unit>.json and copy verified proof
  local rel_file
  rel_file="$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["gap"]["file"])' ".pnp/${unit}.json")"
  if [ -z "$rel_file" ]; then
    log "[$slot_name] ERROR $unit: empty gap.file; releasing"
    cleanup_hb
    tools/pnp.sh release "$unit" other >/dev/null 2>&1 || true
    rm -f ".pnp/${unit}.json"
    return 1
  fi
  mkdir -p "$(dirname "$rel_file")"
  cp "$lean" "$rel_file"

  # 4. Run tools/pnp.sh check under flock (shared lean/.lake across worktrees)
  log "[$slot_name] checking $unit ($rel_file)..."
  if ! flock "$LOCKFILE" tools/pnp.sh check "$unit" > "$work/check.log" 2>&1; then
    local err; err="$(grep -m 3 -iE 'REFUSED|error|stopped' "$work/check.log" | tr '\n' ' ' | cut -c1-240)"
    log "[$slot_name] FAIL check $unit: $err"
    cleanup_hb
    tools/pnp.sh release "$unit" other >/dev/null 2>&1 || true
    rm -f "$rel_file" ".pnp/${unit}.json" ".pnp/${unit}.checked"
    return 1
  fi

  # 5. Submit with credit through ledger/tools/submit.sh
  local extra=()
  if [ -n "$FORECAST" ]; then
    extra+=(--forecast "$FORECAST")
  fi
  log "[$slot_name] submitting $unit..."
  if PNP_MODEL="$PNP_MODEL" "$LEDGER/tools/submit.sh" "$unit" "$clone" "${extra[@]}" > "$work/submit.log" 2>&1; then
    local pr; pr="$(grep -oE 'pull/[0-9]+' "$work/submit.log" | head -1 || true)"
    log "[$slot_name] SUBMITTED $unit (${pts}p) ${pr:-ok}"
    cleanup_hb
    cp "$rel_file" "$SUBMITTED_PROOFS/$(basename "$rel_file")"
    mv "$meta" "$SUBMITTED_META/$(basename "$meta")"
    mv "$lean" "$SUBMITTED_META/$(basename "$lean")" 2>/dev/null || true
    git checkout -q --detach upstream/main 2>/dev/null || true
    rm -f ".pnp/${unit}.json" ".pnp/${unit}.checked"
    return 0
  else
    local serr; serr="$(tail -n 3 "$work/submit.log" | tr '\n' ' ' | cut -c1-240)"
    log "[$slot_name] FAIL submit $unit: $serr"
    cleanup_hb
    tools/pnp.sh release "$unit" other >/dev/null 2>&1 || true
    git checkout -q --detach upstream/main 2>/dev/null || true
    rm -f "$rel_file" ".pnp/${unit}.json" ".pnp/${unit}.checked"
    return 1
  fi
}

if [ "$DRY_RUN" = 1 ]; then
  read -r iss off pr_open <<< "$(check_issuing)"
  echo "Board status: issuing=$iss offerable_now=$off pr_open=$pr_open"
  echo "Presolved queue (descending priority, descending points, ascending size):"
  list_queue | awk -F'\t' '{printf "  P%-4s %4sp  %-14s  %-6s  k=%-4s  %s\n", $7, $1, $2, $3, ($4==""?"-":$4), $6}'
  exit 0
fi

log "Starting watcher (poll=${POLL_SEC}s, model=$PNP_MODEL, forecast=${FORECAST:-off}, slots=${#CLONES[@]})"

while true; do
  read -r iss off pr_open <<< "$(check_issuing)"
  if [ "$iss" = "paused" ] || [ "$iss" = "unknown" ] || [ "$iss" = "error" ]; then
    log "issuing=$iss offerable=$off pr_open=$pr_open (presolved=$(list_queue | wc -l))"
    [ "$ONCE" = 1 ] && exit 0
    sleep "$POLL_SEC"
    continue
  fi

  log "UNPAUSED! issuing=$iss offerable=$off pr_open=$pr_open — launching priority burst!"
  mapfile -t QUEUE < <(list_queue)
  if [ "${#QUEUE[@]}" -eq 0 ]; then
    log "No presolved files waiting in $PRESOLVED."
    [ "$ONCE" = 1 ] && exit 0
    sleep "$POLL_SEC"
    continue
  fi

  # Dynamic 3-worker pool (capacity 3): fast slots immediately claim the next highest-point unit
  QFILE="/tmp/pnp-swarm/burst/queue.tsv"
  QLOCK="/tmp/pnp-swarm/burst/queue.lock"
  PAUSEFLAG="/tmp/pnp-swarm/burst/paused.flag"
  mkdir -p /tmp/pnp-swarm/burst
  rm -f "$PAUSEFLAG"
  printf '%s\n' "${QUEUE[@]}" > "$QFILE"

  pop_next() {
    flock "$QLOCK" python3 - "$QFILE" <<'PY'
import sys
p = sys.argv[1]
lines = [l for l in open(p, encoding="utf-8").read().splitlines() if l.strip()]
if not lines:
    sys.exit(1)
print(lines[0])
open(p, "w", encoding="utf-8").write("\n".join(lines[1:]) + ("\n" if len(lines) > 1 else ""))
PY
  }

  worker_loop() {
    local clone="$1" stagger="$2"
    sleep "$stagger"
    while [ ! -e "$PAUSEFLAG" ]; do
      local item
      item="$(pop_next)" || break
      IFS=$'\t' read -r pts unit kind vk meta lean prio <<< "$item"
      submit_one_slot "$clone" "$pts" "$unit" "$kind" "$vk" "$meta" "$lean" || true
      # Check if desk paused again
      read -r iss _ _ <<< "$(check_issuing)"
      if [ "$iss" = "paused" ]; then
        log "Desk paused again mid-burst; signaling workers to stop."
        touch "$PAUSEFLAG"
        break
      fi
      sleep 2
    done
  }

  pids=()
  for slot in 0 1 2; do
    worker_loop "${CLONES[$slot]}" "$((slot * 2))" &
    pids+=($!)
  done
  for pid in "${pids[@]}"; do
    wait "$pid" || true
  done

  [ "$ONCE" = 1 ] && exit 0
  sleep "$POLL_SEC"
done
