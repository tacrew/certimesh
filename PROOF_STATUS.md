# Proof status

(Japanese: PROOF_STATUS.ja.md)

Everything is proved: phase 1 (checks 1–5), phase 3 (check 6, self-intersection), check 7
(pinched vertices) and check 8 (outward). No `sorry` is left, and there is no `axiom` of our own.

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

## Phase 5: tetrahedral meshes (Lean only)

`theorem tetCheck_correct (m : TetMesh) : (tetCheck m).Correct m` (`Proofs/Tet.lean`). The spec
is `Spec/Tet.lean`: T1 numbers, T2 positive volume, T3 no face shared by three or more
tetrahedra, T4 the two sides of a shared face lie on opposite sides, T5 the boundary faces
(outward) pass surface checks 1–8 (reusing the proved `check`). The input is Gmsh MSH 2.x / 4.1
ASCII (`Parse/Msh.lean`, trusted). The Rust version (not proved) agrees in the difference test.

## Files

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

## Parallel evaluation

The heavy per-face and per-tetrahedron work (preparing the faces to compare, boxes, the
self-intersection verdicts, degeneracy and range checks, volumes) splits lists into pieces,
computes them in parallel with `Task`, and joins the results in order (`Check/Par.lean`). The
BVH build makes one half of a large subtree in a `Task` (`par2`). As values these equal plain
`List.map` and the like (`parMap_eq`, `par2_eq`, …, in `Proofs/Par.lean`), and each proof starts
by rewriting with them.

## The checker program and Mathlib

The checker program (`Check/`, `Parse/`, `Main.lean`, and the `Spec/Mesh.lean`, `Volume.lean`,
`Output.lean` and `TetMesh.lean` it uses) imports no Mathlib. The proofs about the same
definitions live in `Proofs/`, which imports Mathlib. With neither Mathlib nor the Lean compiler
in the program, the executable went from 94 MB to about 4 MB.

## How to check

`scripts/check_all.sh`: builds, prints the axioms, searches for `sorry`/`axiom`, runs every test.
