"""Generator for side-five census refutations: no monotone circuit of at most K gates represents a
5x5 table on the one-row-one-column inputs.

Template: merged proof L_meta_72710 (Apache-2.0). Its search core is generic; the table-specific
parts are the width (pairs = true cells x false cells), the table, the cell lists, the ten input
columns, and K. Big numbers are written as nested Nat.lor/shiftLeft of 64-bit chunks because the
checker refuses numerals longer than 20 digits.

Usage: censusgen.py TEMPLATE NEW_NAME TABLE K STATEMENT_FILE > out.lean
  STATEMENT_FILE holds the skeleton; its `theorem PEqualNP.Outside.<NEW_NAME> ... := by` header is
  kept byte for byte.
"""
import re
import sys

TNAME = "L_meta_72710"
TTABLE = 20560995
TK = 6
TPAIRS = 154


def big(n):
    """Nested Nat.lor/shiftLeft form of n with 64-bit hex chunks (same shape as the template)."""
    if n < (1 << 64):
        return hex(n)
    return f"Nat.lor (Nat.shiftLeft ({big(n >> 64)}) 64) {hex(n & ((1 << 64) - 1))}"


def cells(M):
    P = [(u, v) for u in range(5) for v in range(5) if (M >> (5 * u + v)) & 1]
    N = [(u, v) for u in range(5) for v in range(5) if not (M >> (5 * u + v)) & 1]
    pos = [p for p in P for n in N]
    neg = [n for p in P for n in N]
    return pos + neg, len(P) * len(N)


def input_words(allc):
    words = []
    for i in range(10):
        w = 0
        for k, (u, v) in enumerate(allc):
            if (i < 5 and u == i) or (i >= 5 and v == i - 5):
                w |= 1 << k
        words.append(w)
    return words


def generate(template, name, M, K, statement_src):
    s = open(template).read()
    allc, npairs = cells(M)
    width = 2 * npairs
    body = s.split("theorem PEqualNP.Outside." + TNAME + " :", 1)[0]
    body = body.replace(TNAME, name)
    # widths: replace whole-token occurrences only
    body = re.sub(r"\b308\b", str(width), body)
    body = re.sub(r"\b154\b", str(npairs), body)
    # big constants: bigNat_0 = 2^p - 1, bigNat_1 = 2^p, bigNat_2.. = the ten inputs
    words = input_words(allc)
    consts = [(1 << npairs) - 1, 1 << npairs] + words
    for i, c in enumerate(consts):
        body = re.sub(rf"^def bigNat_{i} : Nat := .*$", f"def bigNat_{i} : Nat := {big(c)}", body, flags=re.M)
    U = ", ".join(str(u) for u, _ in allc)
    V = ", ".join(str(v) for _, v in allc)
    body = re.sub(r"^def cellU : List ℕ := \[.*\]$", f"def cellU : List ℕ := [{U}]", body, flags=re.M)
    body = re.sub(r"^def cellV : List ℕ := \[.*\]$", f"def cellV : List ℕ := [{V}]", body, flags=re.M)
    body = body.replace(f"({TTABLE} : ℕ).testBit", f"({M} : ℕ).testBit")
    # size K: main uses K, the search uses K - 1
    body = body.replace(f"rootsN ({TK - 1} + 1)", f"rootsN ({K - 1} + 1)")
    body = body.replace(f"allKids {TK - 1} ", f"allKids {K - 1} ")
    body = body.replace(f"(dead {TK - 1})", f"(dead {K - 1})")
    body = body.replace(f"RepSizeAtMost graph {TK} :=", f"RepSizeAtMost graph {K} :=")
    body = body.replace(f"no_rep {TK} (refute {TK - 1} ", f"no_rep {K} (refute {K - 1} ")
    sk = open(statement_src).read()
    head = sk[sk.index(f"theorem PEqualNP.Outside.{name} "):sk.rindex(":= by")]
    tail = s.split("theorem PEqualNP.Outside." + TNAME + " :", 1)[1]
    proof = tail[tail.index(":= by"):].replace(TNAME, name)
    return body + head + proof


def main():
    tp, name, M, K, st = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    sys.stdout.write(generate(tp, name, M, K, st))


if __name__ == "__main__":
    main()
