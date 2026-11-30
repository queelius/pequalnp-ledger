"""Classify merged upstream proofs by statement family.
Usage (from the proofs clone, after git fetch upstream main):
  git log upstream/main --since=2026-11-30T16:00Z --diff-filter=A --name-only --format="C %cI %an" -- lean/PEqualNP/Outside \
    | awk '/^C /{t=$2;a=$3;next} NF{print t, a, $0}' > recent.txt
  python3 classify_merges.py recent.txt upstream/main [x]   # x also prints one example statement per family
"""
import re, subprocess, sys, collections
rows = [l.strip().split(None, 2) for l in open(sys.argv[1]) if l.strip()]
ref = sys.argv[2]
fam = collections.Counter(); auth = collections.defaultdict(collections.Counter); ex = {}
def kind(path, s):
    name = path.rsplit("/",1)[1]
    pre = re.match(r"([A-Z]_[a-z]+)_", name).group(1) if re.match(r"([A-Z]_[a-z]+)_", name) else "?"
    i = s.rfind("theorem PEqualNP.Outside."); st = s[i:i+1500] if i >= 0 else ""
    st = st[:st.find(":= by")] if ":= by" in st else st[:600]
    if "HasCircuitSize 6" in st and "Monotone2 C" in st: k = "hot: monotone6 NOT-saves-nothing" + (" (refute ¬)" if re.search(r":\s*¬", st) else "")
    elif "RepSizeAtMost" in st or ("Represents" in st and "ReadsBack" in st): k = "represents/census (5x5 graph)"
    elif "Represents" in st: k = "represents (other)"
    elif "HasCircuitSize" in st: k = "HasCircuitSize (other)"
    elif "__k" in name: k = "V_* variant (__k)"
    else:
        m = re.findall(r"PEqualNP\.([A-Za-z]+)\.([A-Za-z0-9]+)", st)
        k = "other: " + (".".join(m[0]) if m else "?")
    return pre + " | " + k, st
for t, a, p in rows:
    try: s = subprocess.run(["git", "show", f"{ref}:{p}"], capture_output=True, text=True).stdout
    except Exception: continue
    k, st = kind(p, s); fam[k] += 1; auth[k][a] += 1; ex.setdefault(k, (p, st[:300]))
for k, n in fam.most_common(25):
    print(f"{n:5d}  {k}   top: {', '.join(f'{x}({c})' for x,c in auth[k].most_common(3))}")
if len(sys.argv) > 3:
    for k, (p, st) in ex.items(): print("\n##", k, p, "\n", st.replace("\n", " ")[:300])
