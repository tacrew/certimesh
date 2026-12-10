#!/usr/bin/env python3
"""Differential test: the Rust checker (rust/, fast) must give exactly the Lean checker's output
(lean/, proved) on random and borderline OBJ files.

Usage: scripts/difftest.py [N] [--seed S] [--keep DIR]
Compares the JSON reports (or the error, with its message) and the exit codes; also the
human-readable output of every file in tests/."""
import json, os, random, struct, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
LEAN = os.path.join(ROOT, "lean", ".lake", "build", "bin", "meshcheck")
RUST = os.path.join(ROOT, "rust", "target", "release", "meshcheck-rs")

def rand_double(r):
    while True:
        x = struct.unpack("<d", r.getrandbits(64).to_bytes(8, "little"))[0]
        if x == x and abs(x) != float("inf"):
            return x

def coord(r):
    k = r.randrange(12)
    if k == 0: return r.choice(["0", "-0.0", "0.0", ".0", "0.", "+0"])
    if k == 1: return str(r.randrange(-3, 4))
    if k == 2: return r.choice(["0.1", "0.2", "0.3", "0.7", "2.1", "1e-300", "5e-324", "2.5e-310",
                                "1.7976931348623157e308", "1e308", "1.0000000000000002", "0.9999999999999999",
                                "4.9406564584124654e-324", "2.2250738585072014e-308", "1E+2", "-1e-5"])
    if k == 3: return repr(rand_double(r))
    if k == 4: return repr(r.uniform(-1, 1))
    if k == 5: return repr(1 + r.randrange(-4, 5) * 2.0 ** -52)
    return str(r.randrange(-2, 3) * r.choice([1, 0.5, 0.25, 3, 1e-200, 1e200]))

def collinear(r):
    """Three points on a line, exactly (dyadic steps) or nearly (decimal steps)."""
    p = [r.choice([0.0, 1.0, r.uniform(-1, 1), 4.0, 1e-300]) for _ in range(3)]
    d = [r.choice([0.0, 1.0, 0.5, 3.0, r.randrange(-5, 6) * 2.0 ** r.randrange(-60, 3)]) for _ in range(3)]
    t = r.choice([2.0, 3.0, -1.0, 0.5, 0.1, 1 / 3, 1 + 2.0 ** -52, -2.0 ** -55])
    return [p, [p[i] + d[i] for i in range(3)], [p[i] + t * d[i] for i in range(3)]]

def bad_line(r):
    return r.choice(["v 1 2", "v nan 0 0", "v inf 0 0", "v 1e400 0 0", "v -1e309 0 0", "v 1..2 0 0",
                     "v 1e 0 0", "v 0x10 0 0", "v 1_0 0 0", "v 1 2 3 \\", "f 1 2", "f 1 2 3 4", "f 1 2 3\\",
                     "f a 2 3", "f 1_0 2 3", "f +1 2 3", "f /1 2 3", "f 1.5 2 3", "f 1 2 3 4 5"])

def geometry(r):
    """Small meshes built to touch, overlap, share corners and lie in common planes (check 6)."""
    grid = r.choice([[0, 1, 2], [0, 0.5, 1], [0, 1, 3, 0.1]])
    flat = r.random() < 0.4
    pts = []
    for _ in range(r.randrange(3, 9)):
        p = [r.choice(grid) for _ in range(3)]
        if flat: p[2] = 0
        pts.append(p)
    if r.random() < 0.3:  # the same position under another number
        pts.append(list(r.choice(pts)))
    if r.random() < 0.5:  # a point inside or just off a triangle of earlier points
        a, b, c = r.sample(pts, 3)
        w = [r.random() for _ in range(3)]; t = sum(w)
        x = [sum(w[i] * q[j] for i, q in enumerate((a, b, c))) / t for j in range(3)]
        x = [Fraction(v).limit_denominator(16) for v in x]
        off = r.choice([0, 0, 2.0 ** -r.randrange(1, 70), -2.0 ** -r.randrange(1, 70), 0.1, 1e-17])
        pts.append([float(v) for v in x[:2]] + [float(x[2]) + off])
    sc = r.choice([1, 1, 1, 1e-300, 1e200, 0.1, 2.0 ** -1060])
    lines = ["v " + " ".join(repr(float(c) * sc) for c in p) for p in pts]
    n = len(pts)
    faces = []
    for _ in range(r.randrange(2, 7)):
        if faces and r.random() < 0.5:  # share an edge or a corner with an earlier face
            f = list(r.choice(faces))
            f[r.randrange(3)] = r.randrange(1, n + 1)
            if r.random() < 0.5: f[r.randrange(3)] = r.randrange(1, n + 1)
        else:
            f = [r.randrange(1, n + 1) for _ in range(3)]
        faces.append(f)
    lines += ["f %d %d %d" % tuple(f) for f in faces]
    return "\n".join(lines) + "\n"

def obj(r):
    if r.random() < 0.4:
        return geometry(r)
    lines, nv = [], 0
    for _ in range(r.randrange(0, 12)):
        k = r.randrange(10)
        if k < 4:
            lines.append("v " + " ".join(coord(r) for _ in range(3)) + r.choice(["", " 1 0 0", " # c"]))
            nv += 1
        elif k == 4:
            for p in collinear(r):
                lines.append("v " + " ".join(repr(c) for c in p)); nv += 1
        elif k < 9:
            def idx():
                c = r.randrange(14)
                if c < 9 and nv: return str(r.randrange(1, nv + 1))
                if c == 9: return str(-r.randrange(1, nv + 3))
                if c == 10: return r.choice(["0", "-0", "00", "007"])
                if c == 11: return r.choice(["99999999999999999999999999999999999999999", "340282366920938463463374607431768211456", "18446744073709551616"])
                return str(r.randrange(1, nv + 3))
            items = [idx() + r.choice(["", "/1", "//2", "/1/2", "/"]) for _ in range(3)]
            lines.append("f " + r.choice([" ", "\t"]).join(items))
        else:
            lines.append(r.choice(["# comment", "", "vn 0 0 1", "vt 0 0", "o x", "g", "s 1", "usemtl a",
                                   "  ", "\tv 0 0 0", "V 1 1 1", "fo 1 2 3", "l 1 2"]))
    # closed meshes too, sometimes perturbed
    if r.random() < 0.3:
        base = nv
        cube = [(0,0,0),(1,0,0),(1,1,0),(0,1,0),(0,0,1),(1,0,1),(1,1,1),(0,1,1)]
        sc = r.choice([1, 1e-300, 1e300, 0.1, 3])
        for p in cube:
            lines.append("v " + " ".join(repr(c * sc) for c in p))
        nv += 8
        faces = [(1,3,2),(1,4,3),(5,6,7),(5,7,8),(1,2,6),(1,6,5),(4,8,7),(4,7,3),(1,5,8),(1,8,4),(2,3,7),(2,7,6)]
        r.shuffle(faces)
        for f in faces[: r.choice([12, 12, 11, 10])]:
            if r.random() < 0.1: f = (f[0], f[2], f[1])
            lines.append("f %d %d %d" % tuple(base + i for i in f))
    if r.random() < 0.05:
        lines.insert(r.randrange(len(lines) + 1), bad_line(r))
    eol = r.choice(["\n", "\n", "\r\n"])
    text = eol.join(lines) + r.choice(["", eol])
    if r.random() < 0.03:
        text = "﻿" + text
    return text

def run(exe, path, json_mode=True):
    p = subprocess.run([exe] + (["--json"] if json_mode else []) + [path], capture_output=True, text=True)
    return p.returncode, (json.loads(p.stdout) if json_mode else p.stdout + p.stderr)

def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 and not sys.argv[1].startswith("-") else 2000
    seed = int(sys.argv[sys.argv.index("--seed") + 1]) if "--seed" in sys.argv else 1
    keep = sys.argv[sys.argv.index("--keep") + 1] if "--keep" in sys.argv else None
    r = random.Random(seed)
    d = keep or tempfile.mkdtemp()
    os.makedirs(d, exist_ok=True)
    paths = []
    for i in range(n):
        path = os.path.join(d, f"case{i:05d}.obj")
        with open(path, "w", encoding="utf-8", newline="") as f:
            f.write(obj(r))
        paths.append(path)
    paths += [os.path.join(ROOT, "tests", f) for f in sorted(os.listdir(os.path.join(ROOT, "tests"))) if f.endswith(".obj")]
    def compare(path):
        out = []
        for mode in (True, False):
            a, b = run(LEAN, path, mode), run(RUST, path, mode)
            if a != b:
                out.append((path, mode, a, b))
        return out
    with ThreadPoolExecutor(max_workers=os.cpu_count()) as ex:
        bad = [x for res in ex.map(compare, paths) for x in res]
    stats, si = {}, {}
    for p in paths:
        c, o = run(RUST, p)
        stats[c] = stats.get(c, 0) + 1
        if c != 2:
            k = "self-intersecting" if o["checks"]["self_intersection"]["pairs"] else "none"
            si[k] = si.get(k, 0) + 1
    for path, mode, a, b in bad[:10]:
        print("MISMATCH", path, "json" if mode else "text")
        print("  lean:", json.dumps(a)[:600])
        print("  rust:", json.dumps(b)[:600])
    print(f"{len(paths)} files, exit codes {dict(sorted(stats.items()))}, check 6 {si}, {len(bad)} mismatches")
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
