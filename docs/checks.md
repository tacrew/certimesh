# What is checked

The exact meaning of every check, and how files are read. The spec in `lean/MeshCheck/Spec/` is
the authority; this page says the same in words. Paths of the form `tests/…` are test meshes
that show the case.

## Surface meshes

A mesh is a list of vertices (points) and a list of triangles, each given by three vertex
numbers. A face is the filled triangle: every convex combination of its three corners.

| Check | Holds when | Lists |
|---|---|---|
| 1. Valid indices | every vertex number is in range and differs from the face's other two | faces out of range, faces using a vertex twice |
| 2. No degenerate faces | no face has its three corners on one line | degenerate faces |
| 3. Manifold edges | every edge is on exactly two faces | boundary edges, non-manifold edges (with their faces) |
| 4. Consistent orientation | no directed edge appears twice | directed edges walked twice or more (with their faces) |
| 5. Watertight | 1–4 hold and there is no boundary edge | — |
| 6. No self-intersections | two faces meet only in what they share | intersecting face pairs |
| 7. No pinched vertices | the faces around each vertex form one fan | pinched vertices |
| 8. Outward | the enclosed volume is positive | — |

The mesh is **OK** when checks 5–8 hold. Vertices used by no face are a warning and do not
change the verdict. A face that fails check 1 still counts as using its vertices (in
`f 1 1 2`, vertex 1 is not isolated).

### Which faces each check looks at

- Checks 2, 3, 4 and 7 look only at faces that pass check 1: a face with bad numbers has no
  corners or edges to speak of, and check 1 already reports it. So `f 1 1 2` is reported under
  check 1 only, not as a degenerate face.
- Check 6 looks only at faces that pass checks 1 and 2.

### Edges and orientation

- An edge shared by three or more faces is also reported under check 4: however those faces are
  turned, two of them walk the edge the same way.
- Once check 3 holds there are no boundary edges, so check 5's last condition adds nothing. It
  is kept to say plainly what watertight means, and a theorem shows it is implied.
- Two faces on the same three vertices in opposite directions (`f 1 2 3`, `f 1 3 2`) make a
  closed sheet of zero thickness: every edge is on two faces walked opposite ways, so checks 3–5
  pass, and check 8 fails (the volume is 0). In the same direction they fail check 4.
  `tests/double_sided.obj`.

### Check 6: self-intersections

- Two faces may meet only at a corner with the same vertex number, or along an edge with the
  same two vertex numbers. Any other common point is an intersection.
- What two faces share is decided by vertex numbers, not positions: faces touching at two
  vertices that sit at the same place but have different numbers (an unwelded seam) intersect.
  `tests/si_touch_vertex.obj`.
- Touching counts: one common point outside what the faces share is an intersection
  (`tests/si_touch.obj`); a gap of 2⁻⁶⁰ is not (`tests/si_near_miss.obj`).
- Faces overlapping in one plane intersect (`tests/si_bowtie.obj`); two faces folded onto each
  other over a shared edge intersect (`tests/si_fold.obj`); sharing only a corner is fine
  (`tests/si_vertex_only.obj`).
- Two faces with the same three vertex numbers share all of each other and do not intersect.
- The result is a list of face-number pairs `(k₁, k₂)` with `k₁ < k₂`. A closed mesh that
  passes through itself is NG even though it is watertight (`tests/si_cube_dent.obj`).

### Check 7: pinched vertices

A vertex is pinched when the faces around it are not all joined through edges at that vertex:
two cubes meeting at a corner, two pyramids meeting at their tips, two triangles sharing one
point. These break 3D printing and meshing for simulation.

### Check 8: outward

- The sum over all faces of p·(q×r) (six times the signed volume of the tetrahedron the face
  makes with the origin) must be positive. For a closed surface this is six times the enclosed
  volume, whatever the origin.
- It is negative for an inside-out mesh and 0 for a mesh with no thickness or no faces.
  Meshes written by language models or scripts are often inside out, with every face reversed,
  which check 4 cannot see.
- The verdict uses the whole volume. If one shell among several is inside out but the total is
  still positive, the check passes: judging each shell alone would also fail intended cavities.
  A shell lying wholly inside another passes too. The summary (`--summary`, Blender's
  feedback) warns about both; it is not proved.
- A mesh with no faces is NG (checks 1–7 hold trivially, check 8 does not) and gets the warning
  "no faces".

### Coordinates

Each coordinate is the exact value of a double: the value Blender and other tools hold. A
decimal in a text file becomes the nearest double (round to nearest, ties to even). Nothing
after that is rounded and there are no tolerances. So a result can differ from what the decimal
text suggests: `(0,0,0)`, `(0.1,0.7,0)`, `(0.3,2.1,0)` lie on a line as decimals, but as doubles
the cross product's z component is exactly 3/2⁵⁶, and the face is not degenerate.

### Numbers in the output

Vertex and face numbers count from 1. A vertex number is its number in the file; a face number
is the face's position in the file (its `f` line, facet or face element). The Blender extension
converts them to Blender's own indices.

## Reading files

The parsers are not proved (see [proofs.md](proofs.md#what-is-trusted)). A file that cannot be
read is an input error, exit code 2.

### OBJ

- `v` lines: the first three numbers are the coordinates; more (a weight, a colour) are
  ignored; fewer is an error.
- `f` lines: only the vertex number before any `/` is used (`f 1/2/3 …`, `f 1//3 …`). Faces must
  have exactly three vertices.
- Negative numbers count back from the latest vertex (`-1` is the last one so far). A number
  that comes out as 0 or less, and 0 itself, is reported by check 1 as out of range.
- Ranges are judged against all `v` lines in the file, so a face may use vertices defined after
  it.
- `nan`, `inf` and values too large for a double (`1e400`) are errors; values too small
  (`1e-400`) become 0 or a subnormal, as IEEE-754 says.
- A line ending in `\` (line continuation) is an error.

### STL

- A file exactly `84 + 50 × n` bytes long, where `n` is the count at byte 80, is binary;
  anything else is read as ASCII starting with `solid`. Binary files that start with `solid` are
  told apart by their length.
- Binary coordinates are their exact float32 values; ASCII ones become the nearest double.
  Normals are not read: orientation comes from the order of the corners.
- STL has no shared vertices, so corners with exactly the same coordinates are merged into one
  vertex, numbered in order of first appearance (-0 and +0 are the same). Corners that differ
  at all are not merged: the gap is reported as a hole. A facet with two corners at one place is
  reported by check 1 as using a vertex twice.
- ASCII keywords ignore case. Several `solid … endsolid` blocks may follow one another and the
  last `endsolid` may be missing. Files on one line or with CR line ends are read. NaN or
  infinite coordinates, and facets without exactly three vertices, are errors.

### PLY

ASCII and binary (either byte order), with any property types. Binary coordinates are taken
exactly (float32, float64 or integers); ASCII ones like OBJ's. Other properties and elements
are skipped. Faces must be triangles. The full list of what is accepted is in the header of
`lean/MeshCheck/Parse/Ply.lean`.

## Tetrahedral meshes

The spec is `lean/MeshCheck/Spec/Tet.lean`. A `.msh` file is read as a tetrahedral mesh.

### Checks

| Check | Holds when |
|---|---|
| T1 | every node number of every tetrahedron exists and differs from the others |
| T2 | every tetrahedron has positive volume (0 is reported as flat, negative as inverted) |
| T3 | no face is shared by three or more tetrahedra |
| T4 | two tetrahedra sharing a face lie on its two sides (no directed face appears twice) |
| T5 | the boundary (faces of exactly one tetrahedron, pointing out) passes surface checks 1–8 |

- Volumes are oriented as in Gmsh: `(0,0,0), (1,0,0), (0,1,0), (0,0,1)` in this order is
  positive.
- T2–T5 look only at tetrahedra that pass T1.
- A file with no tetrahedra fails T5 (an empty surface is NG).
- Not checked: tetrahedra far apart that overlap inside while the boundary and every shared
  face are correct (a mesh covering a region twice), and element quality (aspect ratios,
  angles).

### Reading MSH

- Gmsh MSH, ASCII, versions 2.x and 4.1. Binary MSH is an input error.
- Only 4-node tetrahedra (element type 4) are checked. Points, lines, triangles and quadrangles
  are ignored (Gmsh adds them on boundaries). Other volume elements (hexahedra, prisms,
  pyramids, second-order tetrahedra) are an input error.
- A tetrahedron using a node tag that does not exist is reported under T1; a node tag given
  twice is an input error.
- Nodes and elements are reported by their Gmsh tags. A boundary face is given as an element
  tag and a face number 1–4: face i of tetrahedron (a,b,c,d) is the i-th of (b,c,d), (a,d,c),
  (a,b,d), (a,c,b).

## The program's output

- Exit code 0 = OK, 1 = NG, 2 = the input could not be read.
- JSON lists every problem. The human-readable form shows the first 20 of each list and the
  count.
- `--max-pairs N` stops looking for intersecting pairs after N and says whether there are more;
  the verdict does not change.
