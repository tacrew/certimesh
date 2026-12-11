#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""A naive floating-point mesh checker (NumPy), for comparison with the exact Lean checker.

Degenerate = the double-precision cross product is exactly 0 (default), or its length is
below --eps. Edge checks are combinatorial and agree with the exact checker; only the
geometric check (degenerate faces) can differ.
Usage: naive_check.py model.obj [--eps 1e-12]"""
import sys
from collections import Counter
import numpy as np

def load(path):
    vs, fs = [], []
    for line in open(path):
        t = line.split("#")[0].split()
        if t and t[0] == "v":
            vs.append([float(x) for x in t[1:4]])
        elif t and t[0] == "f":
            fs.append([int(x.split("/")[0]) - 1 for x in t[1:]])
    return np.array(vs, dtype=np.float64), np.array(fs, dtype=np.int64)

def main():
    path = sys.argv[1]
    eps = float(sys.argv[sys.argv.index("--eps") + 1]) if "--eps" in sys.argv else 0.0
    v, f = load(path)
    p, q, r = v[f[:, 0]], v[f[:, 1]], v[f[:, 2]]
    n = np.cross(q - p, r - p)
    length = np.linalg.norm(n, axis=1)
    degenerate = [int(i) + 1 for i in np.nonzero(length <= eps)[0]]
    und = Counter(tuple(sorted(e)) for a, b, c in f for e in ((a, b), (b, c), (c, a)))
    dire = Counter(e for a, b, c in f for e in ((a, b), (b, c), (c, a)))
    edges_ok = all(k == 2 for k in und.values())
    orient_ok = all(k == 1 for k in dire.values())
    print(f"{path}: degenerate faces {degenerate} (cross product length {', '.join(f'{x:.3g}' for x in length[:4])}{'…' if len(length) > 4 else ''})")
    ok = not degenerate and edges_ok and orient_ok
    print("result:", "OK" if ok else "NG")
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
