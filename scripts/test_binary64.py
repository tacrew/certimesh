#!/usr/bin/env python3
"""Differential test of the trusted decimal -> double rounding (lean/MeshCheck/Parse/Binary64.lean)
against Python's float(), which is correctly rounded."""
import os, random, subprocess, struct, sys
from fractions import Fraction

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
EXE = os.path.join(ROOT, "lean", ".lake", "build", "bin", "binary64dump")

def cases(n):
    r = random.Random(7)
    out = ["0", "-0.0", "1", "0.1", "0.3", "2.1", "1e308", "1.7976931348623157e308",
           "1.7976931348623158e308", "1.7976931348623159e308", "2e308", "1e-320", "4.9e-324",
           "2.4703282292062327e-324", "2.4703282292062328e-324", "1e-400", "2.2250738585072011e-308",
           "2.2250738585072014e-308", "9007199254740993", "9007199254740995", ".5", "5.", "+3", "1E+2"]
    for _ in range(n):
        k = r.randrange(6)
        if k == 0:   # random doubles printed exactly-round-trip
            x = struct.unpack("<d", r.getrandbits(64).to_bytes(8, "little"))[0]
            if x != x or x in (float("inf"), float("-inf")): continue
            out.append(repr(x))
        elif k == 1:  # halfway points between neighbouring doubles (ties)
            x = abs(struct.unpack("<d", r.getrandbits(64).to_bytes(8, "little"))[0])
            if x != x or x == float("inf") or x == 0: continue
            y = float.fromhex(x.hex()) ; import math; z = math.nextafter(y, math.inf)
            if z == math.inf: continue
            m = (Fraction(y) + Fraction(z)) / 2
            out.append(f"{m.numerator}e0" if m.denominator == 1 else decimal_exact(m))
        else:         # short random decimals
            out.append(f"{r.choice(['', '-'])}{r.randrange(10**r.randrange(1, 20))}.{r.randrange(10**r.randrange(1,20))}e{r.randrange(-330, 310)}")
    return out

def decimal_exact(f):
    # f = n / 2^k  ->  n * 5^k / 10^k
    n, d = f.numerator, f.denominator
    k = d.bit_length() - 1
    assert d == 1 << k
    return f"{n * 5**k}e-{k}"

def expected(s):
    try:
        x = float(s)
    except ValueError:
        return "error"
    if x in (float("inf"), float("-inf")):
        return "error"
    f = Fraction(x)
    return f"{f.numerator}/{f.denominator}"

def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
    cs = cases(n)
    got = subprocess.run([EXE], input="\n".join(cs) + "\n", capture_output=True, text=True, check=True).stdout.split("\n")
    bad = [(s, g, expected(s)) for s, g in zip(cs, got) if g != expected(s)]
    for b in bad[:20]:
        print("MISMATCH", *b)
    print(f"{len(cs)} cases, {len(bad)} mismatches")
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
