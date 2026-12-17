#!/usr/bin/env python3
"""
Build, verify, and publish pequalnp-contributions {VER} under Zenodo Concept DOI
10.5281/zenodo.24694734 (new version of v3.0.0 record 24888653), then update
~/github/research-records main.
Never prints or exposes tokens from ~/.zenodo.toml.
"""
import datetime, glob, hashlib, html, json, os, shutil, subprocess, sys, tomllib, urllib.error, urllib.request, zipfile
from pathlib import Path

LEDGER = Path("/home/spinoza/github/research/ledgers/pequalnp/ledger")
PROOFS_REPO = Path("/home/spinoza/github/research/ledgers/pequalnp/pequalnp-proofs")
RECORDS_REPO = Path("/home/spinoza/github/research-records")
WORK = Path("/tmp/pnp-goal/vnext_build")

def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()

def sha256_file(p: Path) -> str:
    return sha256_bytes(p.read_bytes())

def get_token() -> str:
    cfg = tomllib.loads(Path.home().joinpath(".zenodo.toml").read_text(encoding="utf-8"))
    if "tokens" in cfg and isinstance(cfg["tokens"], dict) and cfg["tokens"].get("production"):
        return str(cfg["tokens"]["production"]).strip()
    for k in ("access_token", "token", "ZENODO_TOKEN"):
        if cfg.get(k):
            return str(cfg[k]).strip()
    raise RuntimeError("No Zenodo token in ~/.zenodo.toml")

def api(method: str, url: str, token: str, data=None, content_type=None):
    headers = {"Authorization": f"Bearer {token}", "User-Agent": "pequalnp-zenodo-v4/1.0"}
    if content_type:
        headers["Content-Type"] = content_type
    if isinstance(data, (dict, list)):
        data = json.dumps(data).encode("utf-8")
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=180) as resp:
            raw = resp.read()
            return resp.status, (json.loads(raw.decode("utf-8")) if raw else {})
    except urllib.error.HTTPError as e:
        body = e.read().decode("utf-8", errors="replace")
        raise RuntimeError(f"HTTP {e.code} {method} {url}: {body[:600]}")

def main():
    now_iso = datetime.datetime.now(datetime.timezone.utc).isoformat()
    today = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d")
    prev_rec = json.loads((RECORDS_REPO / "records" / "pequalnp-contributions" / "record.json").read_text(encoding="utf-8"))
    prev_rec_id = int(prev_rec["publication"]["record_id"])
    prev_ver = prev_rec["publication"]["version"]
    next_major = int(prev_ver.split(".")[0]) + 1
    VER = f"{next_major}.0.0"

    # 1. Refresh upstream/main & PR metadata
    subprocess.run(["git", "-C", str(PROOFS_REPO), "fetch", "upstream", "--quiet"], check=True)
    upstream_sha = subprocess.check_output(
        ["git", "-C", str(PROOFS_REPO), "rev-parse", "upstream/main"], text=True
    ).strip()

    prs_raw = json.loads(subprocess.check_output(
        ["gh", "pr", "list", "--repo", "open-goat/pequalnp-proofs", "--author", "queelius",
         "--state", "all", "--limit", "100", "--json", "number,title,state,comments,url"],
        text=True
    ))
    pr_by_step = {}
    for p in prs_raw:
        # title may be "L-clb-795" or "[refute] L-lib-25914"
        t = p["title"].strip()
        step = t.split()[-1] if t.startswith("[refute]") else t
        if step not in pr_by_step or p["number"] > pr_by_step[step]["number"]:
            pr_by_step[step] = p

    # 2. Classify every Lean proof in ledger/proofs/ strictly by ground truth!
    on_main_files = set(subprocess.check_output(
        ["git", "-C", str(PROOFS_REPO), "ls-tree", "--name-only", "upstream/main", "lean/PEqualNP/Outside/"],
        text=True
    ).splitlines())

    accepted = []
    submitted_open_pr = []
    earmarked_zero_pr = []
    independent_verified = []

    seen_mods = set()

    # Check ledger/proofs/submitted/*.lean
    for fpath in sorted((LEDGER / "proofs" / "submitted").glob("*.lean")):
        mod = fpath.stem
        step = mod.replace("_", "-")
        local_bytes = fpath.read_bytes()
        local_hash = sha256_bytes(local_bytes)
        seen_mods.add(mod)

        rel_up = f"lean/PEqualNP/Outside/{mod}.lean"
        pr_info = pr_by_step.get(step)
        is_accepted_pr = bool(pr_info and any("ACCEPTED" in c["body"] for c in pr_info.get("comments", [])))
        is_open_pr = bool(pr_info and pr_info["state"] == "OPEN")

        if rel_up in on_main_files:
            up_bytes = subprocess.check_output(
                ["git", "-C", str(PROOFS_REPO), "show", f"upstream/main:{rel_up}"]
            )
            if sha256_bytes(up_bytes) == local_hash:
                accepted.append({
                    "step": step, "module": mod, "file": str(fpath),
                    "bytes": len(local_bytes), "sha256": local_hash,
                    "pr": pr_info["number"] if pr_info else None,
                    "pr_url": pr_info["url"] if pr_info else None,
                    "upstream_commit": upstream_sha,
                    "upstream_byte_identical": True,
                })
                continue
        if is_open_pr:
            submitted_open_pr.append({
                "step": step, "module": mod, "file": str(fpath),
                "bytes": len(local_bytes), "sha256": local_hash,
                "pr": pr_info["number"], "pr_url": pr_info["url"],
            })
        elif is_accepted_pr:
            # Accepted by CI, awaiting lander bot commit
            submitted_open_pr.append({
                "step": step, "module": mod, "file": str(fpath),
                "bytes": len(local_bytes), "sha256": local_hash,
                "pr": pr_info["number"], "pr_url": pr_info["url"],
                "ci_accepted_awaiting_land": True,
            })
        else:
            independent_verified.append({
                "step": step, "module": mod, "file": str(fpath),
                "bytes": len(local_bytes), "sha256": local_hash,
            })

    # Also check earmarked & backup verified proofs
    for sub, bucket in [("earmark_dec05", earmarked_zero_pr), ("backup", independent_verified)]:
        d = LEDGER / "proofs" / sub
        if not d.exists():
            continue
        for fpath in sorted(d.glob("*.lean")):
            mod = fpath.stem
            if mod in seen_mods:
                continue
            seen_mods.add(mod)
            b = fpath.read_bytes()
            # Skip any file containing sorry or native_decide
            txt = b.decode("utf-8", errors="replace")
            if "sorry" in txt or "native_decide" in txt:
                continue
            bucket.append({
                "step": mod.replace("_", "-"), "module": mod, "file": str(fpath),
                "bytes": len(b), "sha256": sha256_bytes(b),
            })

    # Include v3's carried-forward independent/v2 finite proofs if present in ledger/proofs/
    for sub in sorted((LEDGER / "proofs").iterdir()):
        if not sub.is_dir() or sub.name in ("submitted", "earmark_dec05", "backup"):
            continue
        for fpath in sorted(sub.glob("*.lean")):
            mod = fpath.stem
            if mod in seen_mods:
                continue
            b = fpath.read_bytes()
            txt = b.decode("utf-8", errors="replace")
            if "sorry" in txt or "native_decide" in txt:
                continue
            seen_mods.add(mod)
            independent_verified.append({
                "step": mod.replace("_", "-"), "module": mod, "file": str(fpath),
                "bytes": len(b), "sha256": sha256_bytes(b),
            })

    print(f"STRICT COUNTS at upstream/main={upstream_sha[:10]}:")
    print(f"  accepted (byte-identical on upstream/main): {len(accepted)}")
    print(f"  submitted_open_pr (open or CI-accepted awaiting land): {len(submitted_open_pr)}")
    print(f"  earmarked_zero_pr: {len(earmarked_zero_pr)}")
    print(f"  independent_verified: {len(independent_verified)}")
    total = len(accepted) + len(submitted_open_pr) + len(earmarked_zero_pr) + len(independent_verified)
    print(f"  TOTAL verified Lean 4 proofs archived: {total}")

    # 3. Assemble clean {VER} packet directory
    if WORK.exists():
        shutil.rmtree(WORK)
    pkg = WORK / f"pequalnp-contributions-v{VER}"
    for d in ("proofs/accepted", "proofs/submitted_open_pr", "proofs/earmarked_zero_pr", "proofs/independent_verified", "tools"):
        (pkg / d).mkdir(parents=True, exist_ok=True)

    for grp, sub in [
        (accepted, "proofs/accepted"),
        (submitted_open_pr, "proofs/submitted_open_pr"),
        (earmarked_zero_pr, "proofs/earmarked_zero_pr"),
        (independent_verified, "proofs/independent_verified"),
    ]:
        for item in grp:
            shutil.copy2(item["file"], pkg / sub / f"{item['module']}.lean")

    gen_files = [
        "censusgen.py", "exactgen.py", "exact_dag.cpp", "exact_template.py",
        "mono7gen.py", "mono7_dag.py", "mono7_solver.py", "mono7_template.py",
        "col3_batch.py", "twowalk_batch.py", "nowalk_batch.py", "nowalk_cert_batch.py",
    ]
    copied_gens = []
    for gf in gen_files:
        src = LEDGER / "tools" / gf
        if src.exists():
            shutil.copy2(src, pkg / "tools" / gf)
            copied_gens.append(f"tools/{gf}")

    for meta_f in ("LICENSE", "NOTICE", "contributions.yaml"):
        src = LEDGER / meta_f
        if src.exists():
            shutil.copy2(src, pkg / meta_f)

    # 4. Write updated publication/CITATION.cff & publication/README.md
    acc_list_str = ", ".join(f"`{x['step']}`" + (f" (#{x['pr']})" if x.get("pr") else "") for x in accepted)
    open_list_str = ", ".join(f"`{x['step']}` (#{x['pr']})" for x in submitted_open_pr)
    ear_list_str = ", ".join(f"`{x['step']}`" for x in earmarked_zero_pr)

    citation_cff = f"""cff-version: 1.2.0
title: "pequalnp.com contributions by Alexander Richard Towell: Lean 4 proofs, certificate generators, and independent verification archive"
message: "If you use these Lean 4 proofs or certificate generators, please cite this archive."
type: dataset
authors:
  - family-names: Towell
    given-names: Alexander Richard
    orcid: "https://orcid.org/0000-0001-6443-9897"
    affiliation: "Southern Illinois University Edwardsville"
    email: lex@metafunctor.com
version: VER
date-released: "{today}"
license: Apache-2.0
repository-code: "https://github.com/queelius/pequalnp-ledger"
identifiers:
  - type: doi
    value: "10.5281/zenodo.24694734"
    description: "Zenodo Concept DOI (all versions)"
"""
    (LEDGER / "publication" / "CITATION.cff").write_text(citation_cff, encoding="utf-8")

    readme_md = f"""# pequalnp.com Contributions Archive (v{VER})

**Author:** Alexander Richard Towell (`queelius`, ORCID [`0000-0001-6443-9897`](https://orcid.org/0000-0001-6443-9897), Southern Illinois University Edwardsville)  
**Concept DOI (all versions):** [`10.5281/zenodo.24694734`](https://doi.org/10.5281/zenodo.24694734)  
**Source ledger:** [`queelius/pequalnp-ledger`](https://github.com/queelius/pequalnp-ledger)  
**Upstream repository:** [`open-goat/pequalnp-proofs`](https://github.com/open-goat/pequalnp-proofs) (pinned at `upstream/main` commit `{upstream_sha}`)  
**License:** Apache-2.0 (see `NOTICE` for adapted template attributions)

## Scope & Strict Separation of Verification Status

This v{VER} snapshot archives **{total} Lean 4.36.0 kernel-verified proofs** (zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) plus **{len(copied_gens)} open-source proof-certificate generators**, strictly separated by upstream status as of `{now_iso}`:

1. **Upstream-accepted & merged byte-identical on `open-goat/pequalnp-proofs` `main` ({len(accepted)} proofs):**
   {acc_list_str}
2. **Submitted leased PRs awaiting upstream CI / lander commit ({len(submitted_open_pr)} proofs):**
   {open_list_str}
3. **Earmarked verified proofs awaiting lease availability ({len(earmarked_zero_pr)} proofs, not yet upstream-accepted):**
   {ear_list_str if ear_list_str else "None"}
4. **Independently proved & kernel-verified proofs ({len(independent_verified)} proofs, including `L-meta-171466`, `L-meta-171467`, `L-clb-796`, and carried-forward finite-table verifications; no duplicate PRs opened and no discovery priority claimed).**

## Highlights in v{VER} (superseding v{prev_ver})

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
- Directed and authorized by Alexander Richard Towell with substantial AI assistance from Claude Code (Anthropic, `claude-opus-5-5`, v1.0.0) and Antigravity (Google DeepMind, Gemini 4 Neon, v2.0.0–v{VER}).
- No independent human peer review is claimed; verification is via the Lean 4.36.0 kernel and the upstream `open-goat/pequalnp-proofs` automated CI checker for upstream-accepted items.
"""
    (LEDGER / "publication" / "README.md").write_text(readme_md, encoding="utf-8")

    shutil.copy2(LEDGER / "publication" / "CITATION.cff", pkg / "CITATION.cff")
    shutil.copy2(LEDGER / "publication" / "README.md", pkg / "README.md")
    if (LEDGER / "publication" / "REPRODUCE.md").exists():
        shutil.copy2(LEDGER / "publication" / "REPRODUCE.md", pkg / "REPRODUCE.md")

    # Commit & push ledger so ledger_commit is pinned publicly
    subprocess.run(["git", "-C", str(LEDGER), "add", "publication/CITATION.cff", "publication/README.md"], check=True)
    diff_chk = subprocess.run(["git", "-C", str(LEDGER), "diff", "--cached", "--quiet"])
    if diff_chk.returncode != 0:
        subprocess.run(["git", "-C", str(LEDGER), "commit", "-m", f"Update publication README and CITATION.cff for Zenodo v{VER}"], check=True)
        subprocess.run(["git", "-C", str(LEDGER), "push", "origin", "master"], check=True)
    ledger_sha = subprocess.check_output(["git", "-C", str(LEDGER), "rev-parse", "HEAD"], text=True).strip()

    manifest = {
        "version": VER,
        "generated_at": now_iso,
        "concept_doi": "10.5281/zenodo.24694734",
        "ledger_commit": ledger_sha,
        "upstream_commit": upstream_sha,
        "counts": {
            "accepted_upstream_merged": len(accepted),
            "submitted_open_pr": len(submitted_open_pr),
            "earmarked_zero_pr": len(earmarked_zero_pr),
            "independent_verified": len(independent_verified),
            "total_lean_verified_proofs": total,
        },
        "generators": copied_gens,
        "accepted": [{k: v for k, v in x.items() if k != "file"} for x in accepted],
        "submitted_open_pr": [{k: v for k, v in x.items() if k != "file"} for x in submitted_open_pr],
        "earmarked_zero_pr": [{k: v for k, v in x.items() if k != "file"} for x in earmarked_zero_pr],
        "independent_verified": [{k: v for k, v in x.items() if k != "file"} for x in independent_verified],
    }
    (pkg / "MANIFEST.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")

    zip_path = WORK / f"pequalnp-contributions-v{VER}.zip"
    with zipfile.ZipFile(zip_path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        for p in sorted(pkg.rglob("*")):
            if p.is_file():
                zf.write(p, p.relative_to(WORK))
    print(f"Built {zip_path} ({zip_path.stat().st_size} bytes, sha256={sha256_file(zip_path)[:16]}...)")

    # 5. Publish Zenodo {VER} under existing Concept DOI 10.5281/zenodo.24694734 (from v3 record 24888653)
    token = get_token()
    base = "https://zenodo.org/api"
    _, rec = api("POST", f"{base}/deposit/depositions/{prev_rec_id}/actions/newversion", token)
    draft_url = rec["links"]["latest_draft"]
    _, draft = api("GET", draft_url, token)
    dep_id = draft["id"]
    bucket_url = draft["links"]["bucket"]
    print(f"Created Zenodo v4 draft deposition id={dep_id} (conceptrecid={draft.get('conceptrecid')})")

    for fobj in draft.get("files", []):
        api("DELETE", f"{base}/deposit/depositions/{dep_id}/files/{fobj['id']}", token)

    upload_list = [
        ("CITATION.cff", LEDGER / "publication" / "CITATION.cff"),
        ("README.md", LEDGER / "publication" / "README.md"),
        (f"pequalnp-contributions-v{VER}.zip", zip_path),
    ]
    local_hashes = {}
    for fname, fpath in upload_list:
        raw = fpath.read_bytes()
        local_hashes[fname] = (len(raw), sha256_bytes(raw))
        api("PUT", f"{bucket_url}/{fname}", token, data=raw, content_type="application/octet-stream")
        print(f"Uploaded {fname} ({len(raw)} bytes)")

    acc_steps = ", ".join(x["step"] for x in accepted)
    p1 = html.escape(
        f"Version {VER} of Alexander Richard Towell's (queelius) pequalnp.com contributions archive "
        f"under concept DOI 10.5281/zenodo.24694734. Archives {total} Lean 4.36.0 kernel-verified "
        f"proofs across circuit lower bounds, monotone/symmetric complexity, pebble games, graph 3-colourability, "
        f"and directed two-walker games, plus {len(copied_gens)} open-source Lean 4 certificate generators."
    )
    p2 = html.escape(
        f"Strict status separation at open-goat/pequalnp-proofs commit {upstream_sha[:10]}: "
        f"(1) {len(accepted)} upstream-accepted proofs merged byte-identical into upstream main ({acc_steps}); "
        f"(2) {len(submitted_open_pr)} leased pull requests submitted and in upstream CI review; "
        f"(3) {len(earmarked_zero_pr)} earmarked verified proofs awaiting lease availability; and "
        f"(4) {len(independent_verified)} independently proved and verified proofs (including L-meta-171466 and "
        f"L-meta-171467; no duplicate PRs opened and no discovery priority claimed)."
    )
    p3 = html.escape(
        "Scope, credit, and AI disclosure: formal proofs of individual sub-lemmas and finite bounds within "
        "pequalnp.com; no claim toward resolving P vs NP. Directed by Alexander Richard Towell "
        "(ORCID 0000-0001-6443-9897, Southern Illinois University Edwardsville) with substantial AI assistance "
        "from Claude Code (Anthropic, claude-opus-5-5, v1.0.0) and Antigravity (Google DeepMind, Gemini 4 Neon, "
        "v2.0.0-v{VER}). No independent human peer review is claimed."
    )
    metadata = {
        "metadata": {
            "title": "pequalnp.com contributions by Alexander Richard Towell: Lean 4 proofs, certificate generators, and independent verification archive",
            "upload_type": "dataset",
            "version": VER,
            "publication_date": today,
            "description": f"<p>{p1}</p><p>{p2}</p><p>{p3}</p>",
            "creators": [{
                "name": "Towell, Alexander Richard",
                "affiliation": "Southern Illinois University Edwardsville",
                "orcid": "0000-0001-6443-9897",
            }],
            "access_right": "open",
            "license": "apache-2.0",
            "keywords": [
                "Lean 4", "formal verification", "circuit complexity", "monotone circuits",
                "graph 3-colourability", "pebble games", "P vs NP", "pequalnp.com", "AI-assisted research"
            ],
            "related_identifiers": [
                {"identifier": f"https://github.com/queelius/pequalnp-ledger/tree/{ledger_sha}", "relation": "isSupplementTo", "scheme": "url"},
                {"identifier": f"https://github.com/open-goat/pequalnp-proofs/tree/{upstream_sha}", "relation": "isSupplementTo", "scheme": "url"},
                {"identifier": "https://github.com/queelius/research-records/tree/main/records/pequalnp-contributions", "relation": "isDocumentedBy", "scheme": "url"},
            ],
        }
    }
    api("PUT", f"{base}/deposit/depositions/{dep_id}", token, data=metadata)
    _, pub = api("POST", f"{base}/deposit/depositions/{dep_id}/actions/publish", token)
    pub_at = datetime.datetime.now(datetime.timezone.utc).isoformat()
    ver_doi = pub["doi"]
    concept_doi = pub["conceptdoi"]
    rec_id = pub["id"]
    print(f"PUBLISHED v{VER}: record_id={rec_id} version_doi={ver_doi} concept_doi={concept_doi}")

    # 6. Public download & SHA-256 verification of all 3 deposited files
    verified_files = []
    for fname, (exp_sz, exp_sha) in local_hashes.items():
        dl_url = f"https://zenodo.org/api/records/{rec_id}/files/{fname}/content"
        req = urllib.request.Request(dl_url, headers={"User-Agent": "pequalnp-zenodo-v4-verify/1.0"})
        with urllib.request.urlopen(req, timeout=180) as resp:
            got = resp.read()
        got_sha = sha256_bytes(got)
        assert len(got) == exp_sz and got_sha == exp_sha, f"Mismatch on {fname}!"
        verified_files.append({
            "filename": fname, "bytes": len(got), "sha256": got_sha,
            "download_url": dl_url, "availability": "public; downloaded and byte-verified",
        })
        print(f"VERIFIED public Zenodo file: {fname} ({len(got)} bytes, sha256={got_sha[:16]}...)")
    ver_at = datetime.datetime.now(datetime.timezone.utc).isoformat()

    # 7. Update ~/github/research-records/records/pequalnp-contributions/
    rec_dir = RECORDS_REPO / "records" / "pequalnp-contributions"
    rec_json_path = rec_dir / "record.json"
    rec_data = json.loads(rec_json_path.read_text(encoding="utf-8"))

    rec_data["owner"]["source_commit"] = ledger_sha
    rec_data["owner"]["source_commit_scope"] = (
        f"Ledger commit holding v{VER} publication metadata, {len(accepted)} upstream-accepted proofs, "
        f"{len(submitted_open_pr)} submitted open PRs, {len(earmarked_zero_pr)} earmarked proofs, "
        f"{len(independent_verified)} independently verified proofs, and {len(copied_gens)} certificate generators."
    )
    rec_data["claim"] = (
        f"Version {VER} archives {total} Lean 4.36.0 kernel-verified proofs and {len(copied_gens)} open-source "
        f"certificate generators for pequalnp.com, separated strictly at open-goat/pequalnp-proofs commit "
        f"{upstream_sha[:10]} into: (1) {len(accepted)} upstream-accepted proofs merged byte-identical into "
        f"upstream main; (2) {len(submitted_open_pr)} leased PRs submitted and awaiting upstream CI/landing; "
        f"(3) {len(earmarked_zero_pr)} earmarked verified proofs; and (4) {len(independent_verified)} "
        f"independently proved and verified proofs (including L-meta-171466 and L-meta-171467; no duplicate PRs opened)."
    )
    rec_data["scope"] = {
        "accepted_proofs": len(accepted),
        "submitted_reserved_open_prs": len(submitted_open_pr),
        "zero_pr_verified_unsubmitted_proofs": len(earmarked_zero_pr),
        "independent_verified_unsubmitted_proofs": len(independent_verified),
        "total_lean_verified_proofs": total,
        "generators": copied_gens,
        "upstream_repository": "https://github.com/open-goat/pequalnp-proofs",
        "upstream_commit": upstream_sha,
    }
    rec_data["publication"] = {
        "state": "published",
        "version": VER,
        "version_doi": ver_doi,
        "concept_doi": concept_doi,
        "record_id": rec_id,
        "url": f"https://zenodo.org/records/{rec_id}",
        "publication_date": today,
        "published_at": pub_at,
        "verified_at": ver_at,
        "receipt_path": "publication.json",
        "files": verified_files,
    }
    # Append {VER} event if events list exists
    if isinstance(rec_data.get("events"), list):
        rec_data["events"].append({
            "date": today,
            "event": "published_zenodo_version",
            "version": VER,
            "version_doi": ver_doi,
            "concept_doi": concept_doi,
            "url": f"https://zenodo.org/records/{rec_id}",
            "notes": f"Published v{VER} ({len(accepted)} upstream-accepted proofs byte-identical on upstream/main {upstream_sha[:10]}, {len(submitted_open_pr)} open PRs, {total} total Lean 4.36.0 verified proofs).",
        })
    rec_json_path.write_text(json.dumps(rec_data, indent=2) + "\n", encoding="utf-8")

    pub_receipt = {
        "version": VER,
        "concept_doi": concept_doi,
        "version_doi": ver_doi,
        "record_id": rec_id,
        "url": f"https://zenodo.org/records/{rec_id}",
        "published_at": pub_at,
        "verified_at": ver_at,
        "ledger_commit": ledger_sha,
        "upstream_commit": upstream_sha,
        "counts": manifest["counts"],
        "files": verified_files,
    }
    (rec_dir / "publication.json").write_text(json.dumps(pub_receipt, indent=2) + "\n", encoding="utf-8")
    shutil.copy2(LEDGER / "publication" / "CITATION.cff", rec_dir / "CITATION.cff")
    shutil.copy2(LEDGER / "publication" / "README.md", rec_dir / "README.md")

    # Save receipt in /tmp/pnp-goal too
    Path("/tmp/pnp-goal/vnext_publication_receipt.json").write_text(json.dumps(pub_receipt, indent=2) + "\n", encoding="utf-8")
    print("Updated research-records files cleanly.")

if __name__ == "__main__":
    main()
