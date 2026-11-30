"""Decode a CaDiCaL model for encn.py into a gate list and replay it on all 2^n inputs.

Usage: decn.py out.map.json model.txt
"""
import json
import sys


def decode(vmap, true):
    gates = []
    for ch in vmap:
        picks = [k for k, s in ch.items() if s in true]
        op, a, b = picks[0].split(",")
        gates.append((op, int(a), int(b)))
    return gates


def replay(n, gates, x):
    w = [(x >> v) & 1 == 1 for v in range(n)]
    for op, a, b in gates:
        w.append(w[a] and w[b] if op == "and" else w[a] or w[b] if op == "or" else not w[a])
    return w[-1]


def main():
    m = json.load(open(sys.argv[1]))
    true = {int(x) for line in open(sys.argv[2]) for x in line.split()[1:] if int(x) > 0}
    n, table = m["n"], m["table"]
    gates = decode(m["sel"], true)
    ok = all(replay(n, gates, x) == bool((table >> x) & 1) for x in range(1 << n))
    print(json.dumps(gates))
    print("VERIFIED" if ok else "MISMATCH", len(gates), "gates")


if __name__ == "__main__":
    main()
