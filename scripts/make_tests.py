#!/usr/bin/env python3
"""Write the test meshes in tests/. Expected results are hand-written in tests/expected.json."""
import math, os, struct, sys

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tests")

def num(x):
    x = float(x)
    return "0" if x == 0 else repr(x)

def write(name, verts, faces, header="", extra=""):
    with open(os.path.join(OUT, name + ".obj"), "w") as f:
        if header:
            f.write("".join("# " + l + "\n" for l in header.strip().split("\n")))
        for v in verts:
            f.write("v " + " ".join(num(c) for c in v) + "\n")
        for t in faces:
            f.write("f " + " ".join(str(i) for i in t) + "\n")
        f.write(extra)

CUBE_V = [(0,0,0),(1,0,0),(1,1,0),(0,1,0),(0,0,1),(1,0,1),(1,1,1),(0,1,1)]
CUBE_F = [(1,3,2),(1,4,3),(5,6,7),(5,7,8),(1,2,6),(1,6,5),
          (4,8,7),(4,7,3),(1,5,8),(1,8,4),(2,3,7),(2,7,6)]
# tetrahedron on vertices 1..4, consistently oriented
TET_F = [(1,3,2),(1,2,4),(2,3,4),(3,1,4)]

def icosphere(levels):
    t = (1 + 5 ** 0.5) / 2
    v = [(-1,t,0),(1,t,0),(-1,-t,0),(1,-t,0),(0,-1,t),(0,1,t),(0,-1,-t),(0,1,-t),
         (t,0,-1),(t,0,1),(-t,0,-1),(-t,0,1)]
    f = [(0,11,5),(0,5,1),(0,1,7),(0,7,10),(0,10,11),(1,5,9),(5,11,4),(11,10,2),(10,7,6),
         (7,1,8),(3,9,4),(3,4,2),(3,2,6),(3,6,8),(3,8,9),(4,9,5),(2,4,11),(6,2,10),(8,6,7),(9,8,1)]
    v = [tuple(c / math.sqrt(sum(x * x for x in p)) for c in p) for p in v]
    for _ in range(levels):
        cache, nf = {}, []
        def mid(a, b):
            k = (min(a, b), max(a, b))
            if k not in cache:
                p = [(v[a][i] + v[b][i]) / 2 for i in range(3)]
                n = math.sqrt(sum(x * x for x in p))
                v.append(tuple(x / n for x in p))
                cache[k] = len(v) - 1
            return cache[k]
        for a, b, c in f:
            ab, bc, ca = mid(a, b), mid(b, c), mid(c, a)
            nf += [(a, ab, ca), (b, bc, ab), (c, ca, bc), (ab, bc, ca)]
        f = nf
    return v, [(a + 1, b + 1, c + 1) for a, b, c in f]

def torus(nu, nv, R=3.0, r=1.0):
    """A closed torus with 2*nu*nv faces."""
    v = []
    for i in range(nu):
        for j in range(nv):
            a, b = 2 * math.pi * i / nu, 2 * math.pi * j / nv
            v.append(((R + r * math.cos(b)) * math.cos(a), (R + r * math.cos(b)) * math.sin(a), r * math.sin(b)))
    idx = lambda i, j: (i % nu) * nv + (j % nv) + 1
    f = []
    for i in range(nu):
        for j in range(nv):
            a, b, c, d = idx(i, j), idx(i + 1, j), idx(i + 1, j + 1), idx(i, j + 1)
            f += [(a, b, c), (a, c, d)]
    return v, f

def facets(verts, faces):
    return [tuple(verts[i - 1] for i in f) for f in faces]

def stl_binary(name, tris, header=b"meshcheck test", nan=False):
    with open(os.path.join(OUT, name + ".stl"), "wb") as f:
        f.write(header.ljust(80, b" ")[:80] + struct.pack("<I", len(tris)))
        for k, t in enumerate(tris):
            f.write(struct.pack("<3f", 0, 0, 0))
            for p in t:
                q = [float("nan")] * 3 if nan and k == len(tris) - 1 else p
                f.write(struct.pack("<3f", *q))
            f.write(b"\0\0")

def stl_ascii(name, tris, upper=False, normal="0 0 0", solids=1, endsolid=True):
    k = (lambda w: w.upper()) if upper else (lambda w: w)
    out, per = [], (len(tris) + solids - 1) // solids
    for s in range(solids):
        out.append(k("solid") + f" part{s}")
        for t in tris[s * per:(s + 1) * per]:
            out += [f"  {k('facet normal')} {normal}", f"    {k('outer loop')}"]
            out += [f"      {k('vertex')} " + " ".join(num(c) for c in p) for p in t]
            out += [f"    {k('endloop')}", f"  {k('endfacet')}"]
        if endsolid or s < solids - 1:
            out.append(k("endsolid") + f" part{s}")
    with open(os.path.join(OUT, name + ".stl"), "w") as f:
        f.write("\n".join(out) + "\n")

def stl_tests():
    cube = facets(CUBE_V, CUBE_F)
    stl_binary("stl_cube_binary", cube)
    stl_binary("stl_cube_solid_header", cube, header=b"solid but binary")
    stl_ascii("stl_cube_ascii", cube)
    stl_ascii("stl_cube_upper_nan_normals", cube, upper=True, normal="nan nan nan")
    stl_ascii("stl_cube_two_solids", cube, solids=2, endsolid=False)
    stl_binary("stl_cube_hole", cube[:-1])
    flipped = list(cube); flipped[3] = (flipped[3][0], flipped[3][2], flipped[3][1])
    stl_ascii("stl_cube_flipped", flipped)
    # cube corners as float32: 0.1 is not exact, so welding must use the float32 values
    stl_binary("stl_cube_tenth", [tuple(tuple(c * 0.1 for c in p) for p in t) for t in cube])
    shift = lambda d: [tuple(tuple(c + e for c, e in zip(p, d)) for p in t) for t in cube]
    stl_binary("stl_two_cubes_overlap", cube + shift((0.5, 0.25, 0.25)))
    # two cubes sharing one corner: welded into one vertex, a pinched (non-manifold) vertex
    stl_binary("stl_two_cubes_corner", cube + shift((1, 1, 1)))
    stl_binary("stl_nan", cube, nan=True)
    # the whole file on one line, and the same with CR-only line ends
    one = "solid one " + " ".join(
        "facet normal 0 0 0 outer loop " + " ".join("vertex " + " ".join(num(c) for c in p) for p in t)
        + " endloop endfacet" for t in cube) + " endsolid one"
    with open(os.path.join(OUT, "stl_one_line.stl"), "w") as f:
        f.write(one + "\n")
    with open(os.path.join(OUT, "stl_cr_only.stl"), "w", newline="") as f:
        f.write(one.replace(" facet", "\rfacet").replace(" endsolid", "\rendsolid") + "\r")
    with open(os.path.join(OUT, "stl_four_vertices.stl"), "w") as f:
        f.write("solid x\nfacet normal 0 0 1\nouter loop\nvertex 0 0 0\nvertex 1 0 0\nvertex 0 1 0\n"
                "vertex 1 1 0\nendloop\nendfacet\nendsolid x\n")
    with open(os.path.join(OUT, "stl_not_stl.stl"), "w") as f:
        f.write("hello\n")

def ply(name, verts, faces, fmt="ascii", ct="double", extras=False, eol="\n", faces_raw=None):
    """A PLY file; `verts` 1-based like the OBJ tests, written 0-based."""
    e = {"binary_little_endian": "<", "binary_big_endian": ">"}.get(fmt)
    fs = faces_raw if faces_raw is not None else [[i - 1 for i in f] for f in faces]
    h = ["ply", f"format {fmt} 1.0", "comment meshcheck test", f"element vertex {len(verts)}"]
    h += [f"property {ct} {c}" for c in "xyz"]
    if extras:
        h += ["property float nx", "property uchar red"]
        h += ["element edge 1", "property int vertex1", "property int vertex2"]
    h += [f"element face {len(fs)}", "property list uchar uint vertex_indices", "end_header"]
    with open(os.path.join(OUT, name + ".ply"), "wb") as f:
        f.write((eol.join(h) + eol).encode())
        if fmt == "ascii":
            rows = [" ".join(num(c) for c in v) + (" nan 255" if extras else "") for v in verts]
            rows += ["0 1"] if extras else []
            rows += [" ".join(str(x) for x in [len(t)] + list(t)) for t in fs]
            f.write((eol.join(rows) + eol).encode())
        else:
            c = {"double": "d", "float": "f"}[ct]
            for v in verts:
                f.write(struct.pack(e + "3" + c, *v) + (struct.pack(e + "fB", float("nan"), 255) if extras else b""))
            if extras:
                f.write(struct.pack(e + "2i", 0, 1))
            for t in fs:
                f.write(struct.pack(e + "B", len(t)) + struct.pack(e + "%dI" % len(t), *[x % 2**32 for x in t]))

def ply_tests():
    ply("ply_cube_ascii", CUBE_V, CUBE_F)
    ply("ply_cube_le_double", CUBE_V, CUBE_F, fmt="binary_little_endian")
    ply("ply_cube_be_float", CUBE_V, CUBE_F, fmt="binary_big_endian", ct="float")
    # normals (NaN, unread) and colours, an edge element, CR LF lines: all skipped
    ply("ply_cube_extras", CUBE_V, CUBE_F, extras=True, eol="\r\n")
    ply("ply_cube_extras_binary", CUBE_V, CUBE_F, fmt="binary_little_endian", extras=True)
    neg = [[i - 1 for i in f] for f in CUBE_F]; neg[0][0] = -1
    ply("ply_negative_index", CUBE_V, None, faces_raw=neg)
    quad = [[i - 1 for i in f] for f in CUBE_F]; quad[0] = quad[0] + [4]
    ply("ply_quad", CUBE_V, None, faces_raw=quad)
    with open(os.path.join(OUT, "ply_nan.ply"), "wb") as f:
        f.write(b"ply\nformat binary_little_endian 1.0\nelement vertex 3\nproperty float x\n"
                b"property float y\nproperty float z\nelement face 1\n"
                b"property list uchar int vertex_indices\nend_header\n")
        f.write(struct.pack("<9f", 0, 0, 0, 1, 0, float("nan"), 0, 1, 0) + struct.pack("<B3i", 3, 0, 1, 2))
    with open(os.path.join(OUT, "ply_not_ply.ply"), "w") as f:
        f.write("solid x\nendsolid x\n")

def main():
    os.makedirs(OUT, exist_ok=True)
    write("cube", CUBE_V, CUBE_F, "unit cube, 12 triangles, closed and consistently oriented")
    write("tetra", [(0,0,0),(1,0,0),(0,1,0),(0,0,1)], TET_F, "tetrahedron")
    sv, sf = icosphere(2)
    write("icosphere", sv, sf, "icosphere, 2 subdivisions, 320 triangles")
    write("cube_hole", CUBE_V, CUBE_F[:11], "cube with face 12 (2 7 6) removed")
    write("cube_inside_out", CUBE_V, [(a, c, b) for a, b, c in CUBE_F],
          "unit cube with every face reversed: closed and consistent, but inside out")
    far = [tuple(c + 1e6 for c in p) for p in CUBE_V]
    write("cube_far_inside_out", far, [(a, c, b) for a, b, c in CUBE_F],
          "the inside-out cube moved to (1e6, 1e6, 1e6): the sign does not depend on the origin")
    flipped = list(CUBE_F); flipped[2] = (5, 7, 6)
    write("cube_flipped", CUBE_V, flipped, "cube with face 3 reversed: (5 6 7) -> (5 7 6)")
    write("nonmanifold", [(0,0,0),(1,0,0),(0,1,0),(0,-1,0),(0,0,1)],
          [(1,2,3),(2,1,4),(1,2,5)], "three triangles on the edge 1-2")
    write("degenerate", [(0,0,0),(1,0,0),(2,0,0),(0,1,0)], TET_F,
          "closed tetrahedron whose face 1 (1 3 2) lies on the x axis")
    # Near-degenerate, case A: the double-precision cross product rounds to exactly 0,
    # the exact one is 2^-104 in z.
    write("near_degenerate_float_zero",
          [(0,0,0),(1.0000000000000002,1,0),(1.0000000000000004,1.0000000000000002,0),(0,0,1)], TET_F,
          "face 1 (1 3 2): exact cross product (0, 0, -2^-104); in floating point it rounds to 0\n"
          "exactly: not degenerate (mesh is OK); naive float check: degenerate")
    # Case B: exactly collinear (all on the line through 0 along (4,5,0)), but r - p rounds,
    # so the floating-point cross product is not 0.
    write("near_degenerate_exact_zero",
          [(4,5,0),(0,0,0),(-1.9984014443252818e-15,-2.4980018054066022e-15,0),(0,0,1)], TET_F,
          "face 1 (1 3 2): the three points are exactly collinear (multiples of (4,5,0))\n"
          "exactly: degenerate (mesh is NG); naive float check: cross product (0, 0, 3.6e-15), not degenerate")
    write("bad_indices", [(0,0,0),(1,0,0),(0,1,0),(0,0,1)],
          [(1,3,2),(1,2,5),(2,3,4),(3,1,1),(1,0,4)],
          "face 2 names vertex 5 and face 5 names vertex 0 (out of range); face 4 repeats vertex 1")
    write("isolated", [(0,0,0),(1,0,0),(0,1,0),(0,0,1),(5,5,5)], TET_F, "tetrahedron plus unused vertex 5")
    write("no_faces", [(0,0,0),(1,0,0),(0,1,0)], [], "three vertices, no faces")
    write("double_sided", [(0,0,0),(1,0,0),(0,1,0)], [(1,2,3),(1,3,2)],
          "one triangle twice, opposite ways: a closed zero-thickness sheet (QUESTIONS.md Q4)")
    stl_tests()
    ply_tests()
    # --- check 6: self-intersection ---
    A = [(0,0,0),(1,0,0),(0,1,0),(0,0,1)]
    shift = lambda P, d: [tuple(a + b for a, b in zip(p, d)) for p in P]
    TET2 = TET_F + [tuple(i + 4 for i in f) for f in TET_F]
    write("si_apart", A + shift(A, (2,0,0)), TET2, "two tetrahedra 1 apart: no self-intersection")
    write("si_touch_vertex", A + shift(A, (1,0,0)), TET2,
          "two tetrahedra touching at the point (1,0,0), which is vertex 2 and vertex 5 (different numbers):\n"
          "every face at vertex 2 (faces 1,2,3) meets every face at vertex 5 (faces 5,6,8)")
    write("si_overlap", A + shift(A, (0.25,0.25,0.25)), TET2, "two overlapping tetrahedra")
    write("si_fold", [(0,0,0),(1,0,0),(0,1,0),(0.25,0.25,0)], [(1,2,3),(2,1,4)],
          "two faces on the side 1-2, the second folded flat onto the first")
    write("si_bowtie", [(0,0,0),(2,1,0),(2,-1,0),(1,2,0),(1,-2,0)], [(1,2,3),(1,4,5)],
          "two flat faces sharing vertex 1 that overlap beyond it")
    write("si_nested", [(0,0,0),(4,0,0),(0,4,0),(1,1,0),(2,1,0),(1,2,0)], [(1,2,3),(4,5,6)],
          "a flat face lying wholly inside another (no shared vertex, no sides crossing): intersection")
    write("si_vertex_only", [(0,0,0),(1,0,0),(0,1,0),(-1,0,0),(0,-1,0)], [(1,2,3),(1,4,5)],
          "two flat faces sharing only vertex 1: allowed")
    e = 2.0 ** -60
    write("si_near_miss", [(0,0,0),(1,0,0),(0,1,0),(0.2,0.2,e),(0.3,0.2,1),(0.2,0.3,1)], [(1,2,3),(4,5,6)],
          "a face whose lowest corner is 2^-60 above another face: no intersection")
    write("si_touch", [(0,0,0),(1,0,0),(0,1,0),(0.2,0.2,0),(0.3,0.2,1),(0.2,0.3,1)], [(1,2,3),(4,5,6)],
          "a face whose corner touches the inside of another face: intersection")
    # --- check 7: pinched vertices ---
    second = [tuple(c + 1 for c in p) for p in CUBE_V[1:]]   # its corner 1 is vertex 7
    renum = lambda i: 7 if i == 1 else 7 + i
    write("pinch_two_cubes", CUBE_V + second, CUBE_F + [tuple(renum(i) for i in f) for f in CUBE_F],
          "two cubes meeting only at vertex 7 (1,1,1): closed, but pinched at 7")
    n = 64
    ring = [(math.cos(2 * math.pi * i / n), math.sin(2 * math.pi * i / n), 0) for i in range(n)]
    cone = [(0, 0, 1), (0, 0, 0)] + ring
    side = [(1, 3 + i, 3 + (i + 1) % n) for i in range(n)]
    cap = [(2, 3 + (i + 1) % n, 3 + i) for i in range(n)]
    order = side[::2] + cap[::-1] + side[1::2]
    write("pinch_cone_ok", cone, order, "closed 64-sided double cone, faces listed out of order: apex and centre have 64 faces each, one fan")
    hour = [(0, 0, 0)] + [(x, y, -1) for x, y, _ in ring[::16]] + [(x, y, 1) for x, y, _ in ring[::16]]
    def outward(f, centre):
        p, q, r_ = (hour[i - 1] for i in f)
        u = [q[j] - p[j] for j in range(3)]; v = [r_[j] - p[j] for j in range(3)]
        nrm = [u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0]]
        c = [(p[j] + q[j] + r_[j]) / 3 - centre[j] for j in range(3)]
        return f if sum(nrm[j] * c[j] for j in range(3)) > 0 else (f[0], f[2], f[1])
    hf = []
    for base, z in ((2, -0.75), (6, 0.75)):
        quad = [base + i for i in range(4)]
        tris = [(1, quad[i], quad[(i + 1) % 4]) for i in range(4)]
        tris += [(quad[0], quad[1], quad[2]), (quad[0], quad[2], quad[3])]
        hf += [outward(f, (0, 0, z)) for f in tris]
    write("pinch_hourglass", hour, hf, "two square pyramids sharing apex 1: closed, pinched at 1")
    dent = list(CUBE_V); dent[6] = (0.5, 0.5, -0.5)
    write("si_cube_dent", dent, CUBE_F, "cube with vertex 7 pushed through the bottom")
    with open(os.path.join(OUT, "obj_syntax.obj"), "w") as f:
        f.write("# tetrahedron written with the other OBJ forms the parser accepts\n"
                "mtllib x.mtl\no tet\n"
                "v 0 0 0 1.0 0.5 0.5   # vertex colour, ignored\n"
                "v 1.0e0 0 0\nv 0 +1 -0.0\nv .0 0. 1E+0\n"
                "vt 0 0\nvn 0 0 1\ns off\nusemtl m\n"
                "f 1/1/1 3/1/1 2/1/1\nf 1//1 2//1 4//1\nf -3 -2 -1\nf 3/1 1/1 4/1\n")
    with open(os.path.join(OUT, "bom.obj"), "w", encoding="utf-8-sig") as f:
        f.write("v 0 0 0\nv 1 0 0\nv 0 1 0\nv 0 0 1\n" + "".join("f %d %d %d\n" % t for t in TET_F))
    with open(os.path.join(OUT, "quad.obj"), "w") as f:
        f.write("v 0 0 0\nv 1 0 0\nv 1 1 0\nv 0 1 0\nf 1 2 3 4\n")
    if "--large" in sys.argv:
        out = sys.argv[sys.argv.index("--large") + 1]
        v, f = torus(250, 200)
        global OUT_SAVE
        with open(out, "w") as fh:
            for p in v: fh.write("v " + " ".join(num(c) for c in p) + "\n")
            for t in f: fh.write("f %d %d %d\n" % t)

if __name__ == "__main__":
    main()
