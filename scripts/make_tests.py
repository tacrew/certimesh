#!/usr/bin/env python3
"""Write the test meshes in tests/. Expected results are hand-written in tests/expected.json."""
import math, os, sys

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

def main():
    os.makedirs(OUT, exist_ok=True)
    write("cube", CUBE_V, CUBE_F, "unit cube, 12 triangles, closed and consistently oriented")
    write("tetra", [(0,0,0),(1,0,0),(0,1,0),(0,0,1)], TET_F, "tetrahedron")
    sv, sf = icosphere(2)
    write("icosphere", sv, sf, "icosphere, 2 subdivisions, 320 triangles")
    write("cube_hole", CUBE_V, CUBE_F[:11], "cube with face 12 (2 7 6) removed")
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
    write("si_vertex_only", [(0,0,0),(1,0,0),(0,1,0),(-1,0,0),(0,-1,0)], [(1,2,3),(1,4,5)],
          "two flat faces sharing only vertex 1: allowed")
    e = 2.0 ** -60
    write("si_near_miss", [(0,0,0),(1,0,0),(0,1,0),(0.2,0.2,e),(0.3,0.2,1),(0.2,0.3,1)], [(1,2,3),(4,5,6)],
          "a face whose lowest corner is 2^-60 above another face: no intersection")
    write("si_touch", [(0,0,0),(1,0,0),(0,1,0),(0.2,0.2,0),(0.3,0.2,1),(0.2,0.3,1)], [(1,2,3),(4,5,6)],
          "a face whose corner touches the inside of another face: intersection")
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
