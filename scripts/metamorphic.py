#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-or-later
"""Metamorphic tests: change a mesh in ways whose effect on the result is known, and check that
both checkers (Lean and Rust) answer accordingly.

- renumber the vertices, reorder the faces, rotate each face's corners, cycle the axes,
  scale by a power of two, move by an exactly representable offset, mirror and reverse every
  face: the same result, up to the renumbering;
- reverse every face: the same, except directed edges turn round and the volume's sign flips.

The meshes are difftest's small generators (touching and coplanar faces, fans, hubs, shells)
and the test files. Usage: scripts/metamorphic.py [N] [--seed S]
"""
import json, os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import difftest  # noqa: E402

ROOT = difftest.ROOT
EXES = {"lean": difftest.LEAN, "rust": difftest.RUST}


def parse(text):
    """Vertices and faces of a plain OBJ (only `v x y z` and `f a b c` with positive numbers),
    or None for anything else."""
    vs, fs = [], []
    for line in text.splitlines():
        t = line.split()
        if not t or t[0].startswith("#"):
            continue
        if t[0] == "v" and len(t) == 4:
            vs.append(tuple(float(x) for x in t[1:]))
        elif t[0] == "f" and len(t) == 4 and all(x.isdigit() for x in t[1:]):
            fs.append(tuple(int(x) for x in t[1:]))
        else:
            return None
    return vs, fs


def write(vs, fs):
    return "".join("v %r %r %r\n" % v for v in vs) + "".join("f %d %d %d\n" % f for f in fs)


def exact(f, vs):
    """The coordinates mapped by `f` (on doubles), if every result is exactly f's value on
    the rationals; else None."""
    out = []
    for v in vs:
        w = []
        for x in v:
            y, ok = f(x)
            if not ok:
                return None
            w.append(y)
        out.append(tuple(w))
    return out


def canon(j, vmap, fmap, turn=False, negate=False, moved=False):
    """The result in the original numbering (vmap / fmap: new number -> old), lists sorted.
    With `turn` directed edges are turned round, with `negate` the volume sign is negated, and
    with `moved` the sign is left out for meshes that are not closed (their "volume" depends on
    where the origin is)."""
    v = lambda i: vmap.get(i, i)
    f = lambda k: fmap.get(k, k)
    c, w = j["checks"], j["warnings"]
    und = lambda es: sorted((tuple(sorted(map(v, e["edge"]))), tuple(sorted(map(f, e["faces"]))))
                            for e in es)
    dirs = lambda es: sorted((tuple(map(v, e["edge"][::-1] if turn else e["edge"])),
                              tuple(sorted(map(f, e["faces"])))) for e in es)
    sign = c["outward"]["volume_sign"] * (-1 if negate else 1)
    if moved and not c["watertight"]["ok"]:
        sign = None
    return {
        "ok": j["ok"] if not negate else None,
        "oor": sorted(map(f, c["indices"]["out_of_range_faces"])),
        "rep": sorted(map(f, c["indices"]["repeated_index_faces"])),
        "deg": sorted(map(f, c["degenerate"]["faces"])),
        "bnd": und(c["edges"]["boundary"]),
        "nm": und(c["edges"]["non_manifold"]),
        "ori": dirs(c["orientation"]["edges"]),
        "si": sorted(tuple(sorted(map(f, p))) for p in c["self_intersection"]["pairs"]),
        "pin": sorted(map(v, c["pinched_vertices"]["vertices"])),
        "sign": sign,
        "iso": sorted(map(v, w["isolated_vertices"])),
    }


def variants(vs, fs, r):
    """(name, vertices, faces, vmap, fmap, effect) for each transformation that applies; effect
    holds canon's turn / negate / moved."""
    n, m = len(vs), len(fs)
    ident = {}
    perm = list(range(n)); r.shuffle(perm)            # new position -> old index
    inv = {old: new for new, old in enumerate(perm)}
    nv = lambda i: inv[i - 1] + 1 if 1 <= i <= n else i
    yield ("vertex order", [vs[o] for o in perm], [tuple(map(nv, x)) for x in fs],
           {new + 1: old + 1 for new, old in enumerate(perm)}, ident, {})
    fp = list(range(m)); r.shuffle(fp)
    yield ("face order", vs, [fs[o] for o in fp], ident, {new + 1: old + 1 for new, old in enumerate(fp)}, {})
    yield ("corner rotation", vs, [(b, c, a) for a, b, c in fs], ident, ident, {})
    yield ("axis cycle", [(y, z, x) for x, y, z in vs], fs, ident, ident, {})
    yield ("reversed", vs, [(a, c, b) for a, b, c in fs], ident, ident, {"turn": True, "negate": True})
    yield ("mirrored", [(-x, y, z) for x, y, z in vs], fs, ident, ident, {"negate": True})
    yield ("mirrored and reversed", [(-x, y, z) for x, y, z in vs], [(a, c, b) for a, b, c in fs],
           ident, ident, {"turn": True})
    for k in (r.choice([-7, -1, 1, 3, 64]),):
        def scale(x):
            y = x * 2.0 ** k
            return y, (abs(y) < 1e300 and (x == 0 or abs(y) > 1e-300)
                       and Fraction(y) == Fraction(x) * Fraction(2) ** k)
        s = exact(scale, vs)
        if s is not None:
            yield (f"scaled by 2^{k}", s, fs, ident, ident, {})
    for t in (r.choice([1.0, -3.0, 0.5, 1024.0, 0.125]),):
        s = exact(lambda x: (x + t, Fraction(x + t) == Fraction(x) + Fraction(t)), vs)
        if s is not None:
            yield (f"moved by {t}", s, fs, ident, ident, {"moved": True})


def run(exe, path):
    p = subprocess.run([exe, "--json", path], capture_output=True, text=True)
    return p.returncode, (json.loads(p.stdout) if p.returncode in (0, 1) else p.stdout + p.stderr)


def check_case(args):
    i, text, seed, d = args
    parsed = parse(text)
    if parsed is None or not parsed[1]:
        return 0, []
    vs, fs = parsed
    r = random.Random(seed * 100003 + i)
    base = os.path.join(d, f"m{i:05d}")
    with open(base + ".obj", "w") as f:
        f.write(write(vs, fs))
    orig = {k: run(e, base + ".obj") for k, e in EXES.items()}
    if any(c not in (0, 1) for c, _ in orig.values()):
        return 0, []
    runs, bad = 0, []
    for j, (name, vs2, fs2, vmap, fmap, eff) in enumerate(variants(vs, fs, r)):
        path = f"{base}-{j}.obj"
        with open(path, "w") as f:
            f.write(write(vs2, fs2))
        for k, e in EXES.items():
            runs += 1
            c, out = run(e, path)
            want = canon(orig[k][1], {}, {}, moved=eff.get("moved", False))
            if c not in (0, 1):
                bad.append((k, name, base + ".obj", path, "exit %d" % c))
                continue
            got = canon(out, vmap, fmap, **eff)
            if eff.get("negate"):
                want["ok"] = None
            if got != want:
                diff = {x: (want[x], got[x]) for x in want if want[x] != got[x]}
                bad.append((k, name, base + ".obj", path, diff))
    return runs, bad


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 and not sys.argv[1].startswith("-") else 2000
    seed = int(sys.argv[sys.argv.index("--seed") + 1]) if "--seed" in sys.argv else 1
    r = random.Random(seed)
    texts = []
    for _ in range(n):
        g = r.choices([difftest.geometry, difftest.fans, difftest.hub, difftest.shells], [40, 20, 20, 20])[0]
        texts.append(g(r))
    tdir = os.path.join(ROOT, "tests")
    for name in sorted(os.listdir(tdir)):
        if name.endswith(".obj"):
            with open(os.path.join(tdir, name), encoding="utf-8", errors="replace") as f:
                texts.append(f.read())
    d = tempfile.mkdtemp(prefix="metamorphic-")
    with ThreadPoolExecutor(max_workers=os.cpu_count()) as ex:
        res = list(ex.map(check_case, [(i, t, seed, d) for i, t in enumerate(texts)]))
    runs = sum(x for x, _ in res)
    bad = [b for _, bs in res for b in bs]
    for b in bad[:20]:
        print("FAIL", *b)
    print(f"{len(texts)} meshes, {runs} transformed runs, {len(bad)} failures"
          + (f" (files kept in {d})" if bad else ""))
    if not bad:
        import shutil
        shutil.rmtree(d)
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
