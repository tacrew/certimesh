#!/usr/bin/env python3
"""Differential test: the Rust checker (rust/, fast) must give exactly the Lean checker's output
(lean/, proved) on random and borderline OBJ, STL and MSH files.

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

def vol6(p, q, r_, s_):
    F = Fraction
    u = [F(q[i]) - F(p[i]) for i in range(3)]
    v = [F(r_[i]) - F(p[i]) for i in range(3)]
    w = [F(s_[i]) - F(p[i]) for i in range(3)]
    return u[0] * (v[1] * w[2] - v[2] * w[1]) + u[1] * (v[2] * w[0] - v[0] * w[2]) + u[2] * (v[0] * w[1] - v[1] * w[0])

def msh(r):
    """Small tetrahedral meshes in MSH 2.2 or 4.1, mostly valid, with defects and bad lines."""
    if r.random() < 0.6:  # a cube cut into 6 tets around its diagonal, maybe several cubes
        pts, tets = [], []
        for cx in range(r.choice([1, 1, 2])):
            base = len(pts)
            pts += [(cx + (i & 1), (i >> 1) & 1, (i >> 2) & 1) for i in range(8)]
            for perm in [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]:
                path, cur = [0], 0
                for a in perm:
                    cur |= 1 << a
                    path.append(cur)
                tets.append([base + i for i in path])
        # glue the cubes: same positions become the same node
        seen, idx = {}, []
        for p in pts:
            idx.append(seen.setdefault(p, len(seen)))
        pts = list(seen)
        tets = [[idx[i] for i in t] for t in tets]
    else:
        pts = [tuple(r.choice([0, 1, 2, 0.5]) for _ in range(3)) for _ in range(r.randrange(4, 9))]
        tets = [r.sample(range(len(pts)), 4) for _ in range(r.randrange(1, 6))]
    for t in tets:  # positive orientation, mostly
        if vol6(*[pts[i] for i in t]) < 0:
            t[1], t[2] = t[2], t[1]
    for _ in range(r.choice([0, 0, 1, 2])):
        k = r.randrange(7)
        t = r.choice(tets)
        if k == 0: t[0], t[1] = t[1], t[0]
        elif k == 1: tets.append(list(t))
        elif k == 2 and len(tets) > 1: tets.remove(t)
        elif k == 3: tets.append(r.sample(range(len(pts)), 4))
        elif k == 4: t[3] = t[2]
        elif k == 5:
            i = r.randrange(len(pts)); pts[i] = tuple(c + r.choice([2.0 ** -40, -0.5, 0.1]) for c in pts[i])
        else: pts.append((5, 5, 5))
    sc = r.choice([1, 1, 1, 0.1, 1e-300, 1e200])
    tags = list(range(1, len(pts) + 1))
    if r.random() < 0.4: tags = sorted(r.sample(range(1, 10 * len(pts)), len(pts)))
    if r.random() < 0.2: r.shuffle(tags)
    tag = lambda i: tags[i] if i < len(tags) else 999999
    if r.random() < 0.05: tets.append([0, 1, 2, len(pts) + 3])  # unknown node
    others = [(1, [0, 1]), (2, [0, 1, 2]), (15, [0])] if r.random() < 0.5 else []
    if r.random() < 0.04: others.append((r.choice([5, 11, 6]), [0, 1, 2, 3, 0, 1, 2, 3]))
    v4 = r.random() < 0.5
    L = ["$MeshFormat", ("4.1" if v4 else r.choice(["2.2", "2.0"])) + " 0 8", "$EndMeshFormat"]
    if r.random() < 0.3: L += ["$PhysicalNames", "1", '3 1 "vol"', "$EndPhysicalNames"]
    coord = lambda p: " ".join(repr(float(c) * sc) for c in p)
    if v4:
        L += ["$Nodes", f"1 {len(pts)} 1 {len(pts)}", f"3 1 0 {len(pts)}"] + [str(tag(i)) for i in range(len(pts))]
        L += [coord(p) for p in pts] + ["$EndNodes"]
        blocks = [(4, tets)] + [(ty, [ns]) for ty, ns in others]
        L += ["$Elements", f"{len(blocks)} {sum(len(b[1]) for b in blocks)} 1 99"]
        e = 1
        for ty, es in blocks:
            L.append(f"3 1 {ty} {len(es)}")
            for ns in es:
                L.append(f"{e} " + " ".join(str(tag(i)) for i in ns)); e += 1
        L.append("$EndElements")
    else:
        L += ["$Nodes", str(len(pts))] + [f"{tag(i)} " + coord(p) for i, p in enumerate(pts)] + ["$EndNodes"]
        es = [(4, t) for t in tets] + others
        L += ["$Elements", str(len(es))]
        for e, (ty, ns) in enumerate(es, 1):
            L.append(f"{e} {ty} 2 1 1 " + " ".join(str(tag(i)) for i in ns))
        L.append("$EndElements")
    if r.random() < 0.1:  # break one line
        i = r.randrange(len(L))
        L[i] = r.choice(["", "x", "1 2", "$Nodes", "1e5", "-1 0 0 0", L[i] + " 7", L[i].replace("1", "1.5", 1)])
    if r.random() < 0.03: L = L[: r.randrange(len(L))]
    eol = r.choice(["\n", "\n", "\r\n"])
    text = eol.join(L) + eol
    if r.random() < 0.05: text = text.replace("\r\n", "\n").replace("\n", r.choice([" ", "\r"]))
    if r.random() < 0.03: text = "\ufeff" + text
    return text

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

def fans(r):
    """Random faces over a few vertices: many shared corners, so many fans (check 7)."""
    k = r.randrange(3, 9)
    pts = [(r.randrange(-3, 4), r.randrange(-3, 4), r.randrange(-3, 4)) for _ in range(k)]
    faces = set()
    hub = r.random() < 0.5
    for _ in range(r.randrange(1, 14)):
        f = r.sample(range(1, k + 1), 3)
        if hub and 1 not in f:
            f[0] = 1
            if len(set(f)) < 3:
                continue
        faces.add(tuple(f))
    lines = ["v %d %d %d" % p for p in pts] + ["f %d %d %d" % f for f in faces]
    return "\n".join(lines) + "\n"

def hub(r):
    """Many faces around one vertex, at nearly the same angles, some overlapping (check 6)."""
    import math
    c = r.choice([(0.0, 0.0, 0.0), (1.0, 2.0, 3.0), (1e6, 0.0, 0.0), (0.1, 0.2, 0.3)])
    k = r.randrange(3, 12)
    base = r.uniform(0, 6.28)
    angs = [base + r.choice([0.0, 1e-12, 1e-6, 1e-3, 0.5, 3.14159]) * r.choice([1, -1]) * r.random()
            for _ in range(k)]
    lift = r.choice([0.0, 0.0, 1e-9, 0.3])
    pts = [c] + [(c[0] + math.cos(a) * r.choice([1, 2]), c[1] + math.sin(a) * r.choice([1, 2]),
                  c[2] + lift * r.choice([-1, 0, 1])) for a in angs]
    if r.random() < 0.3:
        pts = [(x * 2 ** -60, y * 2 ** -60, z * 2 ** -60) for x, y, z in pts]
    faces = set()
    for _ in range(r.randrange(2, 10)):
        a, b = r.sample(range(2, k + 2), 2)
        faces.add((1, a, b))
    return "\n".join(["v " + " ".join(repr(float(x)) for x in p) for p in pts] +
                     ["f %d %d %d" % f for f in faces]) + "\n"

def shells(r):
    """Closed shells, each wound either way, sometimes nearly cancelling (check 8)."""
    tet_v = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    tet_f = [(1, 3, 2), (1, 2, 4), (2, 3, 4), (1, 4, 3)]
    cube_v = [(0,0,0),(1,0,0),(1,1,0),(0,1,0),(0,0,1),(1,0,1),(1,1,1),(0,1,1)]
    cube_f = [(1,3,2),(1,4,3),(5,6,7),(5,7,8),(1,2,6),(1,6,5),(4,8,7),(4,7,3),(1,5,8),(1,8,4),(2,3,7),(2,7,6)]
    vs, fs = [], []
    first = None
    for i in range(r.randrange(1, 4)):
        if i and first and r.random() < 0.4:      # a copy of the first, scaled a hair, reversed
            (sv, sf), sc, off, flip = first
            sc = sc * r.choice([1, 1 + 2 ** -40, 1 - 2 ** -52, 1 + 2 ** -20])
            flip = not flip
        else:
            sv, sf = r.choice([(tet_v, tet_f), (cube_v, cube_f)])
            sc = r.choice([1, 0.1, 3, 1e-5, 1e5, 1e-200, 1e200])
            off = tuple(r.choice([0, 0.5, 1e6, -3, 1e-300, 1e300]) for _ in range(3))
            flip = r.random() < 0.5
            if first is None:
                first = ((sv, sf), sc, off, flip)
        base = len(vs)
        vs += [tuple(c * sc + o for c, o in zip(p, off)) for p in sv]
        fs += [tuple(base + j for j in ((a, c, b) if flip else (a, b, c))) for a, b, c in sf]
    return "\n".join(["v " + " ".join(repr(float(c)) for c in p) for p in vs] +
                     ["f %d %d %d" % f for f in fs]) + "\n"

def stl(r):
    """STL bytes: binary or ASCII, welded corners, borderline syntax."""
    pool = [(0.0, 0.0, 0.0), (-0.0, 0.0, 0.0), (1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0),
            (0.1, 0.2, 0.3), (1.0, 1.0, 1.0), (0.5, 0.5, 0.0), (1e-40, 0.0, 0.0), (3e38, 1.0, 0.0)]
    pool += [tuple(r.choice([0.0, 1.0, 2.0, 0.1, -1.0, 1e-30]) for _ in range(3)) for _ in range(3)]
    tris = [[r.choice(pool) for _ in range(3)] for _ in range(r.randrange(0, 10))]
    if r.random() < 0.3:   # a closed tetrahedron, sometimes with a face flipped or missing
        a, b, c, d = (0.0, 0.0, 0.0), (1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0)
        tet = [[a, c, b], [a, b, d], [b, c, d], [a, d, c]]
        if r.random() < 0.2: tet[0] = tet[0][::-1]
        tris += tet[: r.choice([4, 4, 3])]
    if r.random() < 0.5:
        head = r.choice([b"", b"solid x", b"meshcheck", "ソ".encode()]).ljust(80, b" ")[:80]
        out = head + struct.pack("<I", len(tris))
        for t in tris:
            out += struct.pack("<3f", 0, 0, 1)
            for p in t:
                q = p
                if r.random() < 0.02: q = (float("nan"), 0, 0)
                if r.random() < 0.02: q = (0, float("inf"), 0)
                out += struct.pack("<3f", *q)
            out += b"\0\0"
        if r.random() < 0.05: out += b"\0"          # wrong size: not binary
        if r.random() < 0.03: out = out[:-1]
        return out
    bad = r.random() < 0.3        # inject syntax errors into this file
    rare = lambda q: bad and r.random() < q
    sp = lambda: r.choice([" ", " ", "  ", "\t", " \r"])
    kw = lambda w: r.choice([w, w, w.upper(), w.capitalize()])
    def num(c):
        if rare(0.03): return r.choice(["nan", "1e400", "abc", "", "1.", ".5", "+1", "-0"])
        return r.choice([repr(c), "%.9g" % c, "%e" % c])
    lines = []
    for si in range(r.choice([1, 1, 1, 2])):
        lines.append(kw("solid") + r.choice(["", " part", " two words", " ソリッド"]))
        for t in tris:
            normal = r.choice(["0 0 1", "nan nan nan", "1 2 3"] + (["0 0"] if bad else []))
            lines.append(sp() + kw("facet") + sp() + kw("normal") + sp() + normal)
            lines.append(sp() + kw("outer") + sp() + kw("loop"))
            pts = t + ([t[0]] if rare(0.05) else [])
            if rare(0.05): pts = pts[:2]
            for p in pts:
                cs = [num(c) for c in p]
                if rare(0.03):
                    lines.append(sp() + kw("vertex") + sp() + " ".join(cs[:2])); lines.append(cs[2])
                else:
                    lines.append(sp() + kw("vertex") + sp() + sp().join(cs))
            lines.append(sp() + kw("endloop"))
            if not rare(0.05): lines.append(sp() + kw("endfacet"))
        if r.random() > 0.1: lines.append(kw("endsolid") + r.choice(["", " part", " x y"]))
    if rare(0.1): lines.insert(r.randrange(len(lines) + 1), r.choice(["junk", "facet", "solid"]))
    text = r.choice(["\n", "\r\n"]).join(lines) + r.choice(["", "\n"])
    if r.random() < 0.03: text = "\ufeff" + text
    data = text.encode()
    if rare(0.05): data = data.replace(b"o", b"\xff", 1)
    return data

def run(exe, path, json_mode=True, raw=False, extra=()):
    p = subprocess.run([exe] + (["--json"] if json_mode else []) + list(extra) + [path],
                       capture_output=True, text=True)
    if raw:  # the bytes must match, not only the values
        return p.returncode, p.stdout, p.stderr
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
        kind = r.choices(["obj", "fans", "hub", "shells", "stl", "msh"], [35, 10, 10, 10, 15, 20])[0]
        path = os.path.join(d, f"case{i:05d}." + ("obj" if kind in ("fans", "hub", "shells") else kind))
        if kind == "stl":
            with open(path, "wb") as f:
                f.write(stl(r))
        else:
            with open(path, "w", encoding="utf-8", newline="") as f:
                f.write({"obj": obj, "fans": fans, "hub": hub, "shells": shells, "msh": msh}[kind](r))
        paths.append(path)
    paths += [os.path.join(ROOT, "tests", f) for f in sorted(os.listdir(os.path.join(ROOT, "tests"))) if f.endswith((".obj", ".msh", ".stl"))]
    caps = {p: str(random.Random(p).choice([1, 2, 3, 5, 20])) for p in paths}
    def compare(path):
        out = []
        for mode in (True, False):
            a, b = run(LEAN, path, mode, raw=True), run(RUST, path, mode, raw=True)
            if a != b:
                out.append((path, mode, a, b))
        # with at most N pairs listed (N small, so that the list is often cut): the same bytes
        for mode in (True, False):
            cap = ("--max-pairs", caps[path])
            c, d = run(LEAN, path, mode, raw=True, extra=cap), run(RUST, path, mode, raw=True, extra=cap)
            if c != d:
                out.append((path, f"max-pairs {caps[path]} " + ("json" if mode else "text"), c, d))
        # the summary (Rust only, not proved) must not fail where the report does not
        if not path.endswith(".msh"):
            p = subprocess.run([RUST, "--summary", "--json", path], capture_output=True, text=True)
            if p.returncode != a[0] or (p.returncode != 2 and json.loads(p.stdout)["ok"] != (p.returncode == 0)):
                out.append((path, "summary", a, (p.returncode, p.stderr[-300:])))
        return out
    with ThreadPoolExecutor(max_workers=os.cpu_count()) as ex:
        bad = [x for res in ex.map(compare, paths) for x in res]
    stats, si = {}, {}
    for p in paths:
        c, o = run(RUST, p)
        stats[c] = stats.get(c, 0) + 1
        if c != 2 and p.endswith((".obj", ".stl")):
            k = "self-intersecting" if o["checks"]["self_intersection"]["pairs"] else "none"
            si[k] = si.get(k, 0) + 1
            if o["checks"]["pinched_vertices"]["vertices"]:
                si["pinched"] = si.get("pinched", 0) + 1
            if o["checks"]["watertight"]["ok"]:
                w = {1: "closed outward", 0: "closed flat", -1: "closed inside-out"}[o["checks"]["outward"]["volume_sign"]]
                si[w] = si.get(w, 0) + 1
            if p.endswith(".stl"):
                si["stl ok" if c == 0 else "stl NG"] = si.get("stl ok" if c == 0 else "stl NG", 0) + 1
        elif p.endswith(".stl"):
            si["stl error"] = si.get("stl error", 0) + 1
        elif p.endswith(".msh"):
            k = "msh error" if c == 2 else "msh ok" if c == 0 else "msh NG"
            si[k] = si.get(k, 0) + 1
    for path, mode, a, b in bad[:10]:
        print("MISMATCH", path, {True: "json", False: "text"}.get(mode, mode))
        print("  lean:", json.dumps(a)[:600])
        print("  rust:", json.dumps(b)[:600])
    print(f"{len(paths)} files, exit codes {dict(sorted(stats.items()))}, kinds {si}, {len(bad)} mismatches")
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
