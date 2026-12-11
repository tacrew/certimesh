# What is proved, and what is trusted

## What is proved

Every check is proved, for surface and tetrahedral meshes. No `sorry` is left, and there is no
`axiom` of our own.

The main theorems (`lean/MeshCheck/Proofs/Main.lean`):

```lean
theorem check_correct (m : Mesh) : (check m).Correct m
theorem check_ok_iff  (m : Mesh) : (check m).ok = true ↔
  m.Watertight ∧ m.NoSelfIntersection ∧ m.NoPinchedVertices ∧ m.Outward
```

With `--max-pairs n` (`checkCapped`): the report is `check`'s with check 6's list cut to its
first `n` pairs and a flag saying whether more exist (`checkCapped_eq`); every listed pair
intersects (`checkCapped_sound`); with nothing left out it is `check`'s report
(`checkCapped_complete`); for `n ≥ 1` the verdict is `check`'s (`checkCapped_ok`).

The program holds a mesh as a `CMesh` (`Check/Compact.lean`): each coordinate as the bit
pattern of its double, 24 bytes per vertex, points made only where a check reads them. What it
reports is `check c.toMesh` (`CMesh.check_eq`, `CMesh.checkCapped_eq`, in
`Proofs/Compact.lean`), `c.toMesh` being the mesh the bits stand for, so
`CMesh.check_correct : c.check.Correct c.toMesh`.

`Report.Correct` (`lean/MeshCheck/Spec/Report.lean`) holds all of the following.

| Check | Verdict equivalence (sound and complete) | Violations listed exactly as the spec's set (no repeats) |
|---|---|---|
| 1. Valid indices | `check1 ↔ IndicesValid` | out-of-range faces, faces repeating a vertex |
| 2. No degenerate faces | `check2 ↔ NoDegenerateFaces` | degenerate faces |
| 3. Manifold edges | `check3 ↔ EdgeManifold` | boundary edges, non-manifold edges (each with the faces on it) |
| 4. Consistent orientation | `check4 ↔ OrientationConsistent` | directed edges walked twice or more (with faces) |
| 5. Watertight | `check5 ↔ Watertight` | — |
| 6. No self-intersection | `check6 ↔ NoSelfIntersection` | intersecting face pairs `(k₁, k₂)` |
| 7. No pinched vertices | `check7 ↔ NoPinchedVertices` | vertices whose faces split into two or more fans |
| 8. Outward | `check8 ↔ Outward`, `volumeSign = qsign volume6` | — |
| All | `ok ↔ Watertight ∧ NoSelfIntersection ∧ NoPinchedVertices ∧ Outward` | — |
| Warning: isolated vertices | — | isolated vertices |

The only axioms used are Lean's standard three (checked by `lean/Tools/Axioms.lean`):
`propext`, `Classical.choice`, `Quot.sound`.

### Tetrahedral meshes

`theorem tetCheck_correct (m : TetMesh) : (tetCheck m).Correct m` (`Proofs/Tet.lean`). The spec
is `Spec/Tet.lean`: T1 numbers, T2 positive volume, T3 no face shared by three or more
tetrahedra, T4 the two sides of a shared face lie on opposite sides, T5 the boundary faces
(outward) pass surface checks 1–8 (reusing the proved `check`). The input is Gmsh MSH 2.x / 4.1
ASCII (`Parse/Msh.lean`, trusted). The Rust version (not proved) agrees in the difference test.

### The proof files

All under `lean/MeshCheck/`.

- `Proofs/SpecLemmas.lean`: lemmas about the spec alone. Each verdict ⇔ its set of violations is
  empty. `Watertight`'s "no boundary edges" follows from `EdgeManifold` (`watertight_iff`).
- `Proofs/Group.lean`: grouping with a hash map (`group`, `groups`; tetrahedron faces) is
  correct.
- `Proofs/Runs.lean`: grouping edges by sorting is correct. Each (side, face) is packed into one
  number `(a·w + b)·f + k`, the array of these numbers is sorted (`Array.mergeSort`) and read
  as runs of one side each (`runsWhere`); for a sorted list the runs are exactly the sides with
  exactly their faces (`listsWithFaces_runs`). Check 7 gathers the fans the same way, from
  corners packed as `v·f + k` (`runs_packed`, `pinched_spec`).
- `Proofs/Checker.lean`: checks 1–5 and the warning. Face numbering, Bool verdicts matching the
  spec, no repeats in an edge's face list (a face's three edges differ). Check 3 collects edges
  as sorted pairs `(min, max)` (`edgeKeys`), in one-to-one correspondence with the spec's
  unordered pairs `s(a, b)` (`mem_edgeKeys`, `listsWithFaces_unordered`).
- `Proofs/Linear.lean`: exact feasibility of linear constraints (substitution and
  Fourier–Motzkin elimination): `Lin.feasible cs = true ↔ ∃ x, Sat cs x`.
- `Proofs/Geometry.lean`: the intersection spec in terms of coordinates (`intersect_iff`).
  Uniqueness of barycentric coordinates (non-degenerate faces), soundness of "do not meet"
  certificates given by separating linear functions (`not_meets_of_cert`), and "meet outside
  what they share ⇔ one of the linear programs per unshared corner is feasible"
  (`meets_iff_lp`). Faces meet as they do the other way round (`intersect_comm`: a point of the
  part one face shares is, weight for weight, a point of the part the other shares).
- `Proofs/Tree.lean`: bounding boxes and the BVH. For a tree of any shape, querying a consistent
  tree returns exactly the items whose boxes overlap (`query_eq`), and `build` makes a
  consistent tree and only reorders the items (`build_wf`, `build_items_perm`). A triangle lies
  in its box (`triBox_contains`). So no candidate is missed.
- `Proofs/Intersect.lean`: soundness of integer certificates (`certOk_sound`; the directions
  tried are each face's normal and edge normals, and per pair the other face's normal, planes
  tilted about a shared vertex and the cross products of their sides; every direction is verified before use, so how they are chosen
  does not matter for correctness), the side test for faces with no shared vertex
(`sideMeets_sound`: when a side of one passes through the other by integer volume signs, the
volumes themselves are weights of a common point, by two polynomial identities `vol_sum`,
`vol_point`; it is asked first and only its "they meet" answer is used), correctness of one
pair's verdict (`intersects_iff`), the first face's own plane tried first, worked out once for
all its pairs and with the shared corners taken as 0 (`apartFrom_sound`, by `intersect_comm`;
`intersectsNear_eq`), the first `n` pairs computed without the rest
(`selfIntersectionsCapped_eq`, via `flatMapTake_eq`: pieces in order, stopping early), the set
  of faces compared (`mem_goodFaces`), the list of pairs exactly and without repeats
  (`selfIntersectionsOf_spec`; the tree compares boxes rounded outward to coarse integer units,
  and overlapping boxes still overlap after rounding: `Box.overlaps_coarse`), answers unchanged
  when coordinates are scaled by a power of two (`scale_selfIntersections`), all together in
  `selfIntersections_spec`.
- `Proofs/Fan.lean`: checks 7 and 8. A vertex's fan (the list of its faces' other two corners)
  is gathered by growing, with a hash set, the faces reachable through shared corners one step
  at a time. A set that stops growing is closed under adjacency (`closed_of_stable`), and
  counting the faces added at each step shows it stops within the bound (`reach_spec`). So "the
  fan splits ⇔ some face is unreachable from the first ⇔ the spec's `pinchedVertices`"
  (`pinched_spec`). For check 8, the volume sum computed by folding equals the spec's sum
  (`volumeSign_spec`).
- `Proofs/Par.lean`: the parallel helpers equal their sequential versions (below).
- `Proofs/Main.lean`: the main theorems.
- `Proofs/Sanity.lean`: checks that the spec means what is intended (theorems that would fail on
  a mistyped definition). Moving a mesh does not change the verdict (`ok_translate`). A closed
  mesh's directed edges come in opposite pairs (`swap_mem_sides`), so the enclosed volume does
  not depend on where the origin is (`volume6_translate`). Flipping every face flips the
  volume's sign (`volume6_flip`), and the flipped mesh fails check 8 (`outward_flip`).

### Parallel evaluation

The heavy per-face and per-tetrahedron work (preparing the faces to compare, boxes, the
self-intersection verdicts, degeneracy and range checks, volumes) splits lists into pieces,
computes them in parallel with `Task`, and joins the results in order (`Check/Par.lean`). The
BVH build makes one half of a large subtree in a `Task` (`par2`). As values these equal plain
`List.map` and the like (`parMap_eq`, `par2_eq`, …, in `Proofs/Par.lean`), and each proof starts
by rewriting with them.

### The checker program and Mathlib

The checker program (`Check/`, `Parse/`, `Main.lean`, and the `Spec/Mesh.lean`, `Volume.lean`,
`Output.lean` and `TetMesh.lean` it uses) imports no Mathlib. The proofs about the same
definitions live in `Proofs/`, which imports Mathlib. With neither Mathlib nor the Lean compiler
in the program, the executable went from 94 MB to about 4 MB.

## What is trusted

The proofs guarantee that `check : Mesh → Report` returns what the spec says. Everything below
lies outside that and is trusted without proof.

### The spec itself (`lean/MeshCheck/Spec/`)

Whether the definition of a "correct mesh" says what is meant can only be checked by reading it.
It is kept short: seven files of about 600 lines including tetrahedra (check 6 is about 60 lines
in `Spec/Intersect.lean`, checks 7 and 8 about 40 lines each in `Spec/Vertex.lean` and
`Spec/Volume.lean`).

### The OBJ parser (`lean/MeshCheck/Parse/Obj.lean`)

Builds a `Mesh` (vertex coordinates and the faces' vertex numbers) from text. Not proved. Each
line is read on its own, in parallel (`parMap`); negative face numbers are resolved afterwards,
in order. How OBJ is read: [checks.md](checks.md#obj). Tests: `tests/obj_syntax.obj` (`v/vt/vn` items,
negative numbers, comments, ignored lines), `tests/quad.obj`.

### The STL parser (`lean/MeshCheck/Parse/Stl.lean`)

Builds a `Mesh` from binary or ASCII STL. Not proved. How STL is read: [checks.md](checks.md#stl). It also
welds corners with exactly equal coordinates into one vertex. Tests: `tests/stl_*.stl` (binary,
binary starting with `solid`, ASCII, upper case, `nan` normals, several `solid`s, 0.1 which float32
cannot hold, NaN, a four-corner facet, a file that is not STL). The difference test with the Rust
version also compares random STL files (broken syntax, -0 and +0, subnormals).

When the program cannot open a file (missing, a directory, …) the message comes from the OS and
differs between the Lean and Rust versions (the exit code, 2, is the same). The difference test
leaves it out.

The ASCII STL and PLY readers take the file's words one at a time from its bytes
(`lean/MeshCheck/Parse/Words.lean`, trusted like the parsers), never the whole file as
separate strings.

### The MSH parser (`lean/MeshCheck/Parse/Msh.lean`)

Builds a `TetMesh` and the node and element tags from Gmsh MSH (ASCII 2.x / 4.1). Not proved. How
MSH is read: [checks.md](checks.md#reading-msh). Tests: `tests/tet_*.msh` (versions, binary, unsupported elements,
repeated tags, unclosed sections), and `tests/gmsh_ball_v41.msh` and `tests/gmsh_box_v22.msh`
written by Gmsh 4.15. The program's renumbering (node numbers → tags, boundary faces → element
tag and face number) is not proved either.

### The PLY parser (`lean/MeshCheck/Parse/Ply.lean`)

Builds a `Mesh` from ASCII or binary PLY (either byte order). Not proved; what it accepts is in
the file's header comment. Binary values are decoded exactly from their bits (float32, float64,
8 to 32-bit integers); ASCII coordinates go through the decimal reader below. Tests:
`tests/ply_*.ply` (ASCII, both byte orders, float and double, skipped normals with NaN, colours
and an edge element, CR LF, a negative index, a quad, a NaN coordinate, a file that is not PLY).
The difference test with the Rust version compares random PLY files (all types, extra properties
and elements, broken headers, truncated and padded data) byte for byte, messages included.

The parsers hand the mesh over as a `CMesh`: each coordinate as the bit pattern of its double
(`toBinary64`, not proved), which the checker turns back into the exact value
(`ofBinary64`, the definition `CMesh.toMesh` uses). The theorems are about that value, so the
pair is trusted like the parsers; `scripts/test_binary64.py` passes every case through both and
compares the result with Python's `float()`.

### Decimal → double rounding (`lean/MeshCheck/Parse/Binary64.lean`)

Turns a coordinate's text into the exact value (a rational) of the nearest double. Not proved.

- It uses neither Lean's `Float` nor bit patterns: the decimal is read as an exact fraction of
  natural numbers and rounded to binary64 (round to nearest, ties to even, the IEEE-754
  default) with integer arithmetic only: the binade from the bit lengths, then one division
  with remainder.
- Tests: `scripts/test_binary64.py` compares about 20,000 cases with Python's `float()` (which
  rounds correctly): random doubles, exact midpoints between neighbouring doubles (the
  ties-to-even boundary), the overflow boundary, subnormals.
- `-0.0` is taken as 0 (rationals have no signed zero, and no check depends on it).

### The program's output (`lean/MeshCheck/Main.lean`)

Formats `check`'s result for people and as JSON. The verdict and the lists are `check`'s values
as they are, but the formatting (e.g. cutting human-readable lists at 20) is not proved. JSON is
written by a small implementation in this file (with `Lean.Data.Json` the whole Lean compiler is
linked into the program, over 90 MB). `scripts/test_json_names.py` checks it with file names
holding quotes, backslashes, non-ASCII and control characters. The exit code comes from `ok`.

`Report` keeps an edge as a sorted pair `(a, b)` (`a < b`). `Report.Correct` reads it as the
spec's unordered pair `s(a, b)`, so the pairs printed are the spec's edges.

### Lean and its runtime

- Lean 4's kernel (which checks the proofs) and the three standard axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- The compiler and runtime: `check` is trusted to run as its Lean definition says. In particular
  the runtime implementations of `Nat`/`Int` big-number arithmetic (GMP), `Array`,
  `Std.HashMap`, `Array.mergeSort` and `List.mergeSort` (where `@[csimp]` swaps an implementation in, the swap is
  proved correct).
- Parallel evaluation (`Check/Par.lean`): in the logic `Task.spawn f` is just the value `f ()`,
  and the parallel `parMap`, `par2` and the rest are proved equal to `List.map` and the like
  (`Proofs/Par.lean`). The runtime's thread pool and `Task` implementation (when and on which
  thread a value is computed) are trusted.
- Mathlib v4.36.0 (the spec's `Sym2`, `Set.ncard` and other definitions). The checker program
  itself (`Check/`, `Parse/`, `Spec/Mesh.lean`, `Volume.lean`, `Output.lean`, `TetMesh.lean`,
  `Main.lean`) imports no Mathlib and is written with core Lean's `Rat` and the like; the proofs
  about those definitions use Mathlib. `scripts/check_all.sh` also checks that the program links
  neither Mathlib nor any other package.

### The Rust version (`rust/`)

The Rust version is not proved. That it gives the same results as the (proved) Lean version is
only tested, by the difference test (`scripts/difftest.py`). It compares the bytes written (JSON, text, exit
code), not only the values. Its inputs include nearly and
exactly collinear triangles, extreme exponents (subnormals, 1e±300), `-0.0`, bad and huge
vertex numbers and bad lines. For check 6 about 40% are small meshes on lattice points
(coplanar, touching, shared corners and edges, distinct vertices at one position, points 2^-k
above and below a face, extreme scales); about 400 of 3000 have intersections.

The difference test was shown to catch bugs, on versions broken on purpose:

- degeneracy decided from the floating-point result only: 14 of 3016 files differ;
- separation accepted when an unshared corner lies on the boundary: 154 of 1525;
- the angle overlap at a shared vertex judged with open angles: 158 of 3025.
- planes parallel to a side of each face (`edges_apart`) accepting an unshared corner on the
  plane: 924 of 2065;
- the straddling test (below) treating segments that only touch as apart: 20 of 1500 (and its
  unit test fails).

Tetrahedra go through the same test: 30% of the inputs are random MSH files (a cube
cut into six tetrahedra, random tetrahedra, flipped, repeated, removed, unknown nodes, flat
tetrahedra, versions 2.2 and 4.1, sparse tags, other element types, broken lines). A version
broken on purpose (one face of a tetrahedron reversed) differs on 774 of 1544.

The Rust version's check 6 reaches the same answers by another route. When each face has
corners strictly on both sides of the other's plane, Guigue and Devillers' test decides the pair
with two exact orientation signs (a unit test compares it with the linear programs on 100 000
random lattice pairs, touching ones included). Otherwise it tries separating
half-spaces (the other face's plane, vertical planes through the other's edges projected to a
coordinate plane, planes parallel to one side of each face, and, with one shared vertex, the
overlap of the projected angles) with exact
sign tests behind floating-point filters (Shewchuk's error bounds for orient2d / orient3d; when the
filter cannot tell, Shewchuk's adaptive exact arithmetic on doubles through the `robust` crate,
for coordinates within 2^±250 (2^±400 in 2D) where nothing underflows or overflows, else big
integers; a unit test compares the two on 300 000 cases, exactly coplanar and one unit in the
last place off), and decides the pairs left undecided exactly: with no shared vertex number, two closed
triangles meet exactly when a side of one meets the other (orient3d signs, or orient2d in a
coordinate plane when the side lies in the other's plane; a unit test compares this with the
linear programs on 200 000 lattice pairs, flat and nested ones included, and fails when the
"corner inside" test in the plane is removed); with shared vertices, by Fourier–Motzkin with
integer coefficients. Why each separation is sound is written at the top of
`rust/core/src/intersect.rs` (not proved).

### The summary (`rust/core/src/summary.rs`, Blender's `feedback()`)

Groups the report for a language model or a person into holes, unwelded seams, flipped faces,
intersecting parts and so on, with places (coordinates). Not proved. The verdict and the lists
of violations it starts from are the proved checker's (the Rust version agrees with the Lean one
in the difference test), but the grouping, the places and the wording are computed here.
Centres, sizes and volumes are floating-point approximations, for display only; the verdict
(OK / NG) does not use them. The difference test checks that the summary never fails and that
its verdict matches the report's.

### The Blender extension's hand-over (`blender/meshcheck/mesh.py`, `checkers.py`)

In Blender the verdict comes from the proved Lean program. What feeds it is not proved: the
triangulation (Blender's `loop_triangles`), writing the mesh as binary PLY (the doubles' own
bytes, little-endian; the Lean parser decodes them exactly, see the PLY parser above), and reading the JSON
and renumbering from 0. The Rust version's result is compared with it in full every time, so a
mistake here shows up as "CHECKERS DISAGREE". The Windows program is built from C generated on
Linux, with the Windows Lean toolchain's compiler (`scripts/build_lean_windows.sh`); the C
compiler, the linker and Lean's runtime are trusted. `scripts/compare_windows.sh` checks that it
writes the same output and exit codes as the Linux program on every test file.

From the panel the proved checker runs beside Blender, with no time limit, until it finishes or
the user stops it; until then the panel shows the fast checker's result, marked as such
("Fast checker; proving… N s"). When a script waits for it (`check_object`, the feedback
functions, Blender without a UI) it may run for `checkers.PROVED_TIME_LIMIT` seconds (120).
Past that it is stopped and the fast checker's verdict is shown alone, marked as such ("fast checker only: the
proved checker did not finish within 120 s"). This happens on meshes with millions of crossing
pairs, each of which the Lean program proves separately (a text with a wireframe modifier:
9.4 million pairs). Both checkers are also asked for at most `checkers.MAX_PAIRS` (100 000)
intersecting pairs (`--max-pairs`); the verdict is the same, and the panel's and the summary's
lists are then the first 100 000 pairs, which the summary says.

### Relations between objects (`blender/meshcheck/between.py`)

Which objects' surfaces meet is checked by the proved check 6, on one mesh holding all the
objects' triangles. Splitting those pairs into overlap, inside and touch is not proved. Signs
come from a floating-point orient3d with Shewchuk's error bound, and from Python's `Fraction`
exactly when the bound cannot tell. Inside or not is the parity of a ray's crossings with the
surface; a degenerate hit (an edge, a corner, a face's plane) is retried in another direction.
For large objects, at most 64 corners of the inner object are looked at. `blender/tests/crosscheck_between.py`
compares the split with Blender's own floating-point geometry (BVH overlap and ray casting) on
random placements of closed primitives (1000 cases, no mismatch).

## Checking it yourself

`scripts/check_all.sh` builds everything, prints the axioms the main theorems use, searches for
`sorry` and `axiom`, and runs every test (Lean and Rust, the difference and metamorphic tests,
the Blender extension's tests in every Blender it finds).
