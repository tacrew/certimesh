#!/usr/bin/env python3
"""Write the tetrahedral test meshes tests/*.msh. Expected results are hand-written in
tests/expected.json. With --gmsh, also mesh a ball and a box with Gmsh (needs the gmsh Python
package; its output is committed, so the tests do not need Gmsh)."""
import os, sys
from fractions import Fraction

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "tests")

def num(x):
    x = float(x)
    return "0" if x == 0 else repr(x)

def vol6(p, q, r, s):
    u = [Fraction(q[i]) - Fraction(p[i]) for i in range(3)]
    v = [Fraction(r[i]) - Fraction(p[i]) for i in range(3)]
    w = [Fraction(s[i]) - Fraction(p[i]) for i in range(3)]
    return (u[0] * (v[1] * w[2] - v[2] * w[1]) + u[1] * (v[2] * w[0] - v[0] * w[2])
            + u[2] * (v[0] * w[1] - v[1] * w[0]))

def positive(nodes, t):
    """The tet with its corners ordered for positive volume."""
    pos = dict(nodes)
    a, b, c, d = t
    return (a, b, c, d) if vol6(pos[a], pos[b], pos[c], pos[d]) > 0 else (a, c, b, d)

def msh22(name, nodes, tets, other=(), header=None):
    """nodes: [(tag, xyz)], tets: [(tag, (n1..n4))], other: [(tag, type, nodes)]."""
    elems = [(t, 4, ns) for t, ns in tets] + list(other)
    elems.sort(key=lambda e: e[0])
    with open(os.path.join(OUT, name + ".msh"), "w") as f:
        f.write("$MeshFormat\n" + (header or "2.2 0 8") + "\n$EndMeshFormat\n")
        f.write("$Comments\nwritten by scripts/make_tet_tests.py\n$EndComments\n")
        f.write(f"$Nodes\n{len(nodes)}\n")
        for tag, p in nodes:
            f.write(f"{tag} " + " ".join(num(c) for c in p) + "\n")
        f.write(f"$EndNodes\n$Elements\n{len(elems)}\n")
        for tag, ty, ns in elems:
            f.write(f"{tag} {ty} 2 1 1 " + " ".join(map(str, ns)) + "\n")
        f.write("$EndElements\n")

A, B, C, D, E = (0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)
N5 = [(1, A), (2, B), (3, C), (4, D), (5, E)]

def main():
    msh22("tet_single", N5[:4], [(1, (1, 2, 3, 4))])
    msh22("tet_pair", N5, [(1, (1, 2, 3, 4)), (2, (2, 5, 3, 4))], other=[(3, 15, (1,)), (4, 1, (1, 2))])
    msh22("tet_inverted", N5, [(1, (1, 2, 3, 4)), (2, (2, 3, 5, 4))])
    msh22("tet_flat", N5[:3] + [(6, (1, 1, 0))], [(1, (1, 2, 3, 6))])
    G = (2, 2, 2)
    msh22("tet_three_on_face", N5 + [(7, G)], [(1, (1, 2, 3, 4)), (2, (2, 5, 3, 4)), (3, (2, 7, 3, 4))])
    H = (0.25, 0.25, 0.5)
    msh22("tet_same_side", N5[:4] + [(8, H)], [(1, (1, 2, 3, 4)), (2, (1, 2, 3, 8))])
    J, K = (0.5, -1, 0), (0.5, 0, -1)
    msh22("tet_edge_touch", N5[:4] + [(9, J), (10, K)], [(1, (1, 2, 3, 4)), (2, (1, 2, 9, 10))])
    # a hanging node: tet 1 above face ABC, two tets below split it at the middle of AB
    M, P = (0.5, 0, 0), (0.25, 0.25, -1)
    nodes = N5[:4] + [(11, M), (12, P)]
    msh22("tet_hanging", nodes, [(1, (1, 2, 3, 4)), (2, positive(nodes, (1, 11, 3, 12))),
                                 (3, positive(nodes, (11, 2, 3, 12)))])
    # two tets that meet only at node 4: the boundary surface is pinched there
    nodes = N5[:4] + [(13, (1, 0, 2)), (14, (0, 1, 2)), (15, (0, 0, 2))]
    msh22("tet_vertex_touch", nodes, [(1, (1, 2, 3, 4)), (2, positive(nodes, (4, 13, 14, 15)))])
    msh22("tet_unknown_node", N5[:4], [(1, (1, 2, 3, 4)), (2, (2, 99, 3, 4))])
    msh22("tet_repeated_node", N5[:4], [(1, (1, 2, 3, 4)), (2, (1, 2, 3, 3))])
    msh22("tet_unused_node", N5, [(1, (1, 2, 3, 4))])
    msh22("tet_hex", N5[:4], [(1, (1, 2, 3, 4))], other=[(2, 5, (1, 2, 3, 4, 1, 2, 3, 4))])
    msh22("tet_binary", N5[:4], [(1, (1, 2, 3, 4))], header="2.2 1 8")
    msh22("tet_v3", N5[:4], [(1, (1, 2, 3, 4))], header="3.0 0 8")
    msh22("tet_dup_node", N5[:4] + [(4, E)], [(1, (1, 2, 3, 4))])
    with open(os.path.join(OUT, "tet_unclosed.msh"), "w") as f:
        f.write("$MeshFormat\n2.2 0 8\n$EndMeshFormat\n$PhysicalNames\n1\n3 1 \"x\"\n")
    # version 4.1 by hand: sparse node tags, a parametric node block, a triangle block
    with open(os.path.join(OUT, "tet_v41.msh"), "w") as f:
        f.write("""$MeshFormat
4.1 0 8
$EndMeshFormat
$Entities
0 0 0 1
1 0 0 0 1 1 1 0 0
$EndEntities
$Nodes
2 5 10 50
2 1 1 2
10
20
0 0 0 0.5 0.5
1 0 0 0.25 0.5
3 1 0 3
30
40
50
0 1 0
0 0 1
1 1 1
$EndNodes
$Elements
2 3 1 3
2 1 2 1
1 10 20 30
3 1 4 2
2 10 20 30 40
3 20 50 30 40
$EndElements
""")
    if "--gmsh" in sys.argv:
        import gmsh
        gmsh.initialize()
        gmsh.option.setNumber("General.Terminal", 0)
        gmsh.model.add("ball")
        gmsh.model.occ.addSphere(0, 0, 0, 1)
        gmsh.model.occ.synchronize()
        gmsh.option.setNumber("Mesh.MeshSizeMax", 0.4)
        gmsh.model.mesh.generate(3)
        gmsh.option.setNumber("Mesh.MshFileVersion", 4.1)
        gmsh.write(os.path.join(OUT, "gmsh_ball_v41.msh"))
        gmsh.model.remove()
        gmsh.model.add("box")
        gmsh.model.occ.addBox(0, 0, 0, 1, 2, 0.5)
        gmsh.model.occ.synchronize()
        gmsh.option.setNumber("Mesh.MeshSizeMax", 0.3)
        gmsh.model.mesh.generate(3)
        gmsh.option.setNumber("Mesh.MshFileVersion", 2.2)
        gmsh.option.setNumber("Mesh.SaveAll", 1)
        gmsh.write(os.path.join(OUT, "gmsh_box_v22.msh"))
        gmsh.finalize()

if __name__ == "__main__":
    main()
