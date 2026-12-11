# Decisions about the spec

(Japanese: QUESTIONS.ja.md)

On 2026-12-10 these were left to the code owner (Claude). The provisional answers below stand as
decisions, and the spec (`lean/MeshCheck/Spec/`), the implementation and the tests follow them.
To change one, rewrite its item and fix the spec (and then the proofs).

## What the checks mean

### Q1. Isolated vertices (used by no face)
- Provisional: a warning, not a violation. It does not affect the verdict (`Mesh.isolatedVertices`).
- Faces that fail check 1 still count as using their vertices (in `f 1 1 2`, vertex 1 is not
  isolated).

### Q2. The faces checks 2–4 look at
- Provisional: only faces that pass check 1 (numbers in range, none repeated). A face with bad
  numbers has no coordinates or edges to speak of, and check 1 already reports it.
- So `f 1 1 2` is reported only under check 1, not as a degenerate face.

### Q3. Non-manifold edges also reported as misoriented
- As the brief defines it, a misoriented edge is "the same directed edge appearing twice or more"
  (`Mesh.misorientedEdges`).
- So an edge shared by three or more faces always shows up as misoriented too: however they
  are turned, two of them run the same way.
- Alternative: check orientation only on edges shared by exactly two faces.
- Provisional: as the brief says (reported twice).

### Q4. Repeated faces
- Two faces on the same three vertices, in opposite directions (`f 1 2 3` and `f 1 3 2`): every
  edge is on exactly two faces in opposite directions, so by the spec it is watertight (a plate
  of zero thickness). In the same direction, it shows up as misoriented.
- Provisional: no special case (the spec's definitions as they are). Test
  `tests/double_sided.obj`.

### Q5. A mesh with no faces
- Checks 1–7 all say "for every face / edge …", so with no faces they all hold.
- Decision (changed 2026-12-11): NG, since check 8 (positive enclosed volume) fails. The warning
  "no faces" (`warnings.no_faces` in JSON) is given too. An MSH file with no tetrahedra fails T5
  for the same reason.

### Q6. Watertight's "no boundary edges"
- Once check 3 holds (every edge on exactly two faces) there are no boundary edges, so the last
  condition of check 5 is redundant.
- It stays in the spec to match the brief, and a proof shows it is redundant.

### Q7. Numbering
- Provisional: vertex and face numbers are reported from 1. A vertex number is the number in
  the OBJ file; a face number is which `f` line it is.

### Q8. Coordinates are double values, so results can differ from the decimal text
- As asked, each coordinate is the exact value of the double nearest to its decimal text.
- Example: `(0,0,0)`, `(0.1,0.7,0)`, `(0.3,2.1,0)` lie on a line in decimal (×3), but with the
  doubles the cross product's z component is exactly 3/2^56, so by the spec the face is not
  degenerate.
- This is intended (the values Blender and other tools actually hold are what is checked). To
  judge by the decimal values the spec would have to change.

## Check 6: self-intersection (added in phase 3)

The spec is `lean/MeshCheck/Spec/Intersect.lean`. A face is a filled triangle (all convex
combinations of its three corners).

### Q17. Does the verdict include check 6?
- Decision: yes. `ok = check 5 ∧ check 6`. The meaning of check 5 (watertight) is unchanged.
- A closed mesh that intersects itself (`tests/si_cube_dent.obj`) is NG overall even though it is
  watertight.

### Q18. The faces check 6 compares
- Decision: only faces that pass checks 1 and 2 (`Mesh.Proper`). Degenerate faces and faces
  with bad numbers are already reported.
- The result is a list of face-number pairs `(k₁, k₂)` (`k₁ < k₂`).

### Q19. What two faces share is decided by vertex numbers
- Two faces may touch only at a corner with the same vertex number, or along an edge with the
  same vertex numbers.
- Different numbers are not shared even at the same position: faces touching at unwelded
  vertices are reported as intersecting (`tests/si_touch_vertex.obj`: the point (1,0,0) is held
  separately by vertices 2 and 5).

### Q20. Touching, coplanar and repeated faces
- Touching counts: one point in common outside what they share is reported
  (`tests/si_touch.obj`). 2^-60 apart is not an intersection (`tests/si_near_miss.obj`).
- Faces overlapping in one plane intersect (`tests/si_bowtie.obj`). Sharing only a corner does
  not (`tests/si_vertex_only.obj`).
- Two faces on a shared edge folded onto each other intersect (`tests/si_fold.obj`).
- Two faces with the same three vertex numbers share the whole face, so they do not intersect
  (`tests/double_sided.obj` passes check 6).

## Tetrahedral meshes (phase 5)

The spec is `lean/MeshCheck/Spec/Tet.lean`.

### Q21. Input format
- Decision: Gmsh MSH, ASCII (2.x and 4.1). The `.msh` extension selects tetrahedron mode. Binary
  MSH is an input error.
- Only 4-node tetrahedra (element type 4) are checked. Point, line, triangle and quadrangle
  elements are ignored (Gmsh adds them on boundaries). Other volume elements (hexahedra, prisms,
  pyramids, second-order tetrahedra, …) are an input error. Second-order elements are out of
  scope.
- An element using a node tag that does not exist is reported under T1 (number out of range).
  A node tag given twice is an input error.

### Q22. What is checked
- T1 numbers; T2 positive volume (0 reported as "flat", negative as "inverted", separately); T3
  no face shared by three or more tetrahedra; T4 two tetrahedra sharing a face lie on its two
  sides (the same directed face does not appear twice); T5 the boundary faces (faces of exactly
  one tetrahedron, outward) pass surface checks 1–8.
- Volume orientation as in Gmsh (`(0,0,0),(1,0,0),(0,1,0),(0,0,1)` in this order is positive).
- T2–T5 look only at tetrahedra that pass T1 (as in Q2).

### Q23. What is not checked
- Even with a correct closed boundary and correctly joined neighbours, tetrahedra far apart may
  overlap inside (a mesh covering itself twice, for example); this is not checked. Real mesher
  output rarely does this.
- Element quality (aspect ratio, dihedral angles, …) is out of scope.

### Q24. Numbers in the output
- Nodes and elements are reported by their Gmsh tags. A boundary face is "element tag and which
  face (1–4) of that tetrahedron": face i of tetrahedron (a,b,c,d) is the i-th of (b,c,d),
  (a,d,c), (a,b,d), (a,c,b).

## How OBJ is read (the parser, not proved)

### Q9. Decimal → double rounding
- Provisional: the IEEE-754 default (round to nearest, ties to even). Lean's `Float` string
  conversion is not used: the decimal is read as an exact rational, then rounded to the nearest
  double with rational arithmetic (the rounding is written in Lean, so it could be brought under
  the proofs later).

### Q10. Out-of-range and special numbers
- Provisional: `nan`, `inf` and magnitudes no double can hold (e.g. `1e400`) are parse errors.
- Values too small (e.g. `1e-400`) round to 0 or a subnormal, as IEEE says.

### Q11. Components of a `v` line
- Provisional: the first three are the coordinates; a fourth and more (a weight `w`, a vertex
  colour `r g b`) are ignored. Fewer than three is a parse error.

### Q12. `f` line items
- `f 1/2/3 4/5/6 7/8/9` and `f 1//3 …`: provisionally only the vertex number before `/` is used.
- Negative numbers (relative; `-1` is the latest vertex): provisionally made absolute by OBJ's
  rule, from the number of vertices so far. A result of 0 or less becomes number 0, reported by
  check 1 as out of range.
- Number 0: reported by check 1 as out of range.
- A face with fewer than three vertices: parse error (four or more: an error, as the brief says).

### Q13. Vertices after the faces that use them
- Provisional: ranges are judged against the number of `v` lines in the whole file (an `f` line
  may refer to `v` lines after it).

### Q14. Line continuation (a trailing `\`)
- Provisional: not supported. A `v`/`f` line ending in `\` is a parse error.

## The program

### Q15. Exit codes
- Provisional: OK = 0, NG = 1, input error (unreadable, parse error) = 2.

### Q16. Very many violations
- Provisional: JSON lists them all. The human-readable form gives the first 20 of each and the
  count.

## Checks 7 and 8, and STL (added 2026-12-11)

### Q25. How STL is read
- Decision: if the file is exactly `84 + 50 × facets` bytes long (facets being the count at byte
  80) it is binary, otherwise ASCII starting with `solid` (binary files that start with `solid`
  are still told apart by their length).
- Binary coordinates are the exact float32 values. ASCII coordinates are the nearest double, as
  in OBJ. Normals are not read (orientation comes from the order of the corners; writers often
  get normals wrong).
- Corners with exactly equal coordinates become one vertex, numbered in order of first
  appearance; face numbers follow the facets. So a facet with two corners at one position (an
  edge of length 0) is reported by check 1 as "a face using one vertex twice" (not as a
  degenerate face under check 2). -0 and +0 are the same value. Corners that differ at all are
  not merged (a "merge nearby points" tolerance would blur the spec; such gaps are reported by
  check 3 as holes).
- ASCII keywords ignore case. Several `solid … endsolid` blocks may follow each other, and the
  last `endsolid` may be missing. The name after `solid` / `endsolid` runs to the end of the line
  but stops before a following `facet` / `endsolid` (after `endsolid`: `solid`). Files on one
  line, or with CR-only line ends, are read too. NaN or infinite coordinates, and facets without
  exactly three vertices, are errors.

### Q26. Check 7 (pinched vertices)
- Decision: NG when the faces around a vertex are not all joined through edges at that vertex.
  Examples: two cubes meeting only at a corner, two pyramids meeting at their tips (an
  hourglass), two triangles sharing only one point. Typical non-manifold cases for 3D printing
  and CAE preprocessing.
- Only faces that pass check 1 count (as in checks 3 and 4).

### Q27. Check 8 (faces point outward)
- Decision: OK when Σ p·(q×r) (over all faces: 6 × the signed volume of the tetrahedron the
  origin makes with the face) is positive. For a closed surface this is 6 × the enclosed volume,
  and does not depend on where the origin is. It is negative for a mesh that is inside out, and
  0 for shapes with no thickness (a plate with both sides, for example) and for an empty mesh.
- Meshes made by language models or hand-written scripts are often inside out, with every
  winding reversed. Check 4 (consistent orientation) cannot see that, hence this check.
- The verdict uses the whole volume. If only one of several separate shells is inside out and
  the total is still positive, it is missed: judging each shell would also fail intended
  cavities (inner shells facing inward). Likewise a shell lying entirely inside another (a solid
  within a solid, not intersecting) passes. The unproved summary (`--summary`, Blender's
  `feedback()`) adds warnings for these.
- Meshes that are not closed still get a value, but it means little (the human-readable form
  says so).
- An empty mesh (no faces) has volume 0 and is NG (it used to be OK with a warning).
