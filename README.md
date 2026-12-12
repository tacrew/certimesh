# Certimesh

A checker for triangle meshes (OBJ, STL, PLY) whose verdicts are **proved correct in Lean 4**.
Coordinates are read as IEEE-754 doubles and every computation uses their exact values
(rationals): nothing is rounded, there are no tolerances. It only detects: it reports every
problem, and where it is, and changes nothing.

It is meant for anything that has to trust a mesh without looking at it: 3D printing and CAE
pipelines, asset validation, and language models that build models in Blender.

## The checks

1. Vertex numbers are in range and differ within each face.
2. No degenerate faces (three corners on one line, exactly).
3. Every edge is shared by exactly two faces (no holes, no non-manifold edges).
4. Consistent orientation (two faces on an edge walk it in opposite directions).
5. Watertight: 1–4 hold and there is no boundary edge.
6. No self-intersections: two faces touch only at the corners or the edge they share.
7. No pinched vertices: the faces around each vertex form a single fan.
8. Faces point outward: the enclosed volume is positive (catches inside-out and zero-thickness
   meshes).

A mesh is OK when 5–8 hold. Isolated vertices are a warning. [docs/checks.md](docs/checks.md)
gives the exact meaning of each check and how each file format is read.

STL is read in binary and ASCII. STL has no shared vertices, so corners with exactly the same
coordinates are merged first; corners that differ at all are not (the gap is reported as a hole).
PLY is read in ASCII and binary (either byte order), with any property types: binary
coordinates are taken exactly (float32, float64 or integers), ASCII ones like OBJ's; other
properties and elements are skipped.

Tetrahedral meshes (Gmsh `.msh`, for CAE) are checked too: T1 node numbers, T2 positive volumes,
T3 no face shared by three or more tets, T4 tets on a common face lie on opposite sides, T5 the
boundary surface passes checks 1–8.

## What is proved

The spec (`lean/Certimesh/Spec/`) defines each check as a mathematical property of the mesh,
and the set of places that break it. The main theorem

```lean
theorem check_correct (m : Mesh) : (check m).Correct m
```

says the checker's report matches the spec exactly: each check is marked OK exactly when the
property holds, and each list of problems contains exactly the violations, each once. The same
holds for tetrahedral meshes (`tetCheck_correct`). The proofs use no `sorry` and no axioms beyond
Lean's standard three. There are also sanity theorems about the spec itself, e.g. moving a mesh
does not change the verdict, and turning every face of an outward mesh over makes it fail
check 8. With `--max-pairs N` the report is the same except that check 6 lists the first N
pairs of its list, every one of them intersecting, with the same verdict (`checkCapped_*`).

Not proved: the file parsers (decimal to the nearest double is tested against Python on
20 000 cases), the output formatting, the Lean compiler and runtime.
[docs/proofs.md](docs/proofs.md) describes the proofs and lists everything that is trusted.

## Use it

### Blender extension

`blender/` is an extension for Blender 4.2 and later (Linux x64, Windows x64). It bundles both
checkers:

- **the proved checker (Lean)** gives the verdict;
- **the fast checker (Rust)** gives the summary and the locations, and must agree with the
  proved one on every check and every list, every time. If they ever disagree it says
  so and takes the proved verdict.

![The Certimesh tab: a Suzanne with a sphere joined in, checked](blender/screenshots/1-panel.png)

In the 3D view's sidebar (N), tab "Certimesh": the count for each check, a button that selects
the faces, edges or vertices at fault, and a list of the problems (a hole, a pair of
intersecting parts, …), each with a button that selects it and turns the view to it. The mesh
is checked as Blender triangulates it, with its exact float32 coordinates; "Apply Modifiers"
checks it as exported.

The fast checker's result shows at once; the proved checker runs beside Blender, which stays
usable, and the panel says "proving… N s" with a button to stop it until its verdict replaces
the fast one (about 7 s for 180 000 faces, 12 s for a million). It can be switched off in the
panel ("Proved Checker"). Scripts and the feedback functions wait for it, up to
`checkers.PROVED_TIME_LIMIT` seconds.

Build: `scripts/build_blender.sh` writes `blender/dist/certimesh-<version>-{linux,windows}_x64.zip`
(about 2 MB each; install with Preferences › Extensions › Install from Disk).
`scripts/build_blender.sh --test` also runs `blender/tests/` in every Blender it finds.

When changing `lean/lean-toolchain`, update `lean/lean-windows.sha256` with the SHA-256
and filename of the matching Windows archive from the [Lean releases](https://github.com/leanprover/lean4/releases).
The Windows build checks the archive before extraction and keys its cache by that digest.

### For language models working in Blender

A model that builds meshes through a Blender MCP server (any tool that runs Python in Blender)
can check its work after every change:

```python
bpy.ops.mesh.certimesh_feedback()            # the active object; prints the report
bpy.ops.mesh.certimesh_feedback(all=True)    # every visible mesh object, then which of
                                             # them touch, overlap or nest
```

```
Object "holed" (world coordinates): NG: 1 problem
  verified by the proved checker (Lean); the fast checker agrees
  mesh: 8 vertices, 10 triangles, 1 shell, bounding box (9.0, -1.0, -1.0) to (11.0, 1.0, 1.0), volume undefined (not closed)
  - [check 3] hole or open border 1 of 1: a loop of 4 open edges, length 8.0, around (9.0, 0.0, 0.0), size (0.0, 2.0, 2.0) [Blender vertices 0, 1, 2, 3]
Between objects (world coordinates): 1 pair of objects: 1 overlap (their surfaces cross) (fine for parts meant to touch or be joined; ...)
  verified by the proved checker (Lean); the fast checker agrees
  - "Seat" and "Leg.001" overlap (surfaces cross): 8 triangle pairs, around (0.4, 0.4, 0.45) [Blender polygons 2, 5 of "Seat"; polygons 0, 1 of "Leg.001"]
```

For each pair it says whether they overlap (their surfaces cross, or lie flush facing the same
way), one closed object is inside the other (even when their surfaces do not meet at all), or
they only touch. Which surfaces meet is verified by the proved checker; this three-way split is
worked out by the extension with exact arithmetic, but is not itself proved.

Problems come as a person would describe them (a hole, an unwelded seam, flipped faces,
intersecting parts, a pinched vertex, an inside-out shell, a negative scale), with world
coordinates and, when the indices are the object's own, Blender's element indices. Nothing in
the scene is changed. A snippet for the agent's instructions:

```
When you build or change meshes in Blender, check them after every change by running
    bpy.ops.mesh.certimesh_feedback(all=True)
in Blender (it prints its report). It checks the objects as exported (modifiers applied),
with exact arithmetic and a checker whose results are proved correct, and reports each
problem with its location in world coordinates and the Blender element indices. Treat any
NG as a bug in your model and resolve it before continuing. The last section lists the
objects that touch, overlap or sit inside one another: fine for parts meant to be
joined, a bug for objects meant to stay apart.
```

The functions behind it (`feedback`, `feedback_all`, `between_objects`, `check_object`) are in
the extension's module (`bl_ext.blender_org.certimesh` when installed from extensions.blender.org).
`check_object(obj)` returns the `--json` dict (numbered from 0) with `r["select"]` (the Blender
elements to select for each check), `r["summary"]` (the summary above as JSON) and
`r["proved"]` (the proved checker's verdict, `{"ok", "agrees"}`).
`bpy.ops.mesh.certimesh_select(kind="self_intersection")` selects the faces at fault. For files,
`certimesh-rs --summary model.stl` prints the same summary.

### Command line (proved checker)

```
cd lean && lake exe cache get && lake build certimesh
.lake/build/bin/certimesh model.obj           # human-readable
.lake/build/bin/certimesh --json model.stl    # JSON
.lake/build/bin/certimesh model.msh           # tetrahedra
.lake/build/bin/certimesh --max-pairs 100000 model.obj   # list at most 100 000 intersecting pairs
```

`--max-pairs N` (both checkers) stops looking for intersecting pairs once N are found and says
whether more exist ("truncated" in JSON). The verdict is unchanged, and what is listed is proved
to be the first N pairs of the full list (`checkCapped_eq`, `checkCapped_ok`). Meant for meshes
like overlapping wireframes with hundreds of millions of crossing pairs; the Blender extension
uses 100 000.

Exit code: 0 = OK, 1 = NG, 2 = the input could not be read. The program is about 4 MB: the
checker is written without Mathlib, which only the proofs import. About 1.9 s for a
100 000-face torus, 1.1 s for a flat 100 000-face grid, 3.5 s for 200 000 tetrahedra (the
heavy steps run in parallel; times on 16 threads).

### Fast checker (Rust): CLI, C, Python

`rust/` is the same checker, fast and **not proved**: 0.2 s for the torus, 0.4 s for the grid,
0.6 s for the tetrahedra. Exact predicates (floating-point filters with Shewchuk's error
bounds; when it cannot decide, Shewchuk's adaptive exact arithmetic on doubles, or big integers
for coordinates of extreme size), separating planes for self-intersections,
and an exact linear program for the rest. It is tested against the Lean checker
(`scripts/difftest.py`: random and adversarial meshes; the JSON, text, exit codes and error
messages must be identical), and both checkers by metamorphic tests (`scripts/metamorphic.py`:
renumbered, reordered, moved, scaled, mirrored and reversed meshes must give the matching
answers).

```
cd rust && cargo build --release
target/release/certimesh-rs [--json] [--summary] model.obj
```

Tetrahedra (`.msh`) are read by the CLI only; the C and Python interfaces take surfaces.

- C: `rust/capi/include/certimesh.h`, `libcertimesh.so` / `.a`; example `rust/capi/examples/smoke.c`.
- Python (3.11+): run `scripts/setup_python.sh` from the repository root, then
  `cd rust/python && ../../.venv/bin/maturin build --release`. Use `certimesh.check(vertices, faces)`
  (n×3 numpy arrays, read straight from their memory, or sequences), `certimesh.check_obj(path)`,
  `check_stl`, `check_ply`, returning the `--json` dict; `certimesh.from_json(text, base=0)` reads
  a report written by either program's `--json`, renumbered from `base`.

The test and Blender scripts install pinned Python wheels with hash checks.
To update them, edit the corresponding `scripts/requirements*.in` and rerun the
command at the top of its `.txt` file from `scripts/`. Keep the maturin version
in `rust/python/pyproject.toml` in sync. Only the Blender build needs Zig.

## Why exact

[docs/comparison.md](docs/comparison.md) compares with a straightforward floating-point checker: one mesh where doubles call a
valid triangle degenerate, one where they miss a degenerate one, and why no tolerance fixes
both.

## Layout

| Path | What |
|---|---|
| `lean/Certimesh/Spec/` | the spec: what a good mesh is, what the checker promises |
| `lean/Certimesh/Check/` | the checker that runs |
| `lean/Certimesh/Proofs/` | the proofs (main theorem `check_correct`) |
| `lean/Certimesh/Parse/` | OBJ, STL, PLY and MSH parsers, decimal to double (trusted) |
| `lean/Certimesh/Main.lean` | the command line |
| `rust/` | the fast checker, C ABI, Python module |
| `blender/` | the Blender extension and its tests |
| `tests/` | test meshes and their expected results |
| `docs/` | what is checked, what is proved and trusted, the comparison with floating point |
| `scripts/check_all.sh` | builds everything, prints the proofs' axioms, runs every test |
| `scripts/bench_tools.py` | time and peak memory against CGAL, MeshLab and trimesh on real meshes |
| `scripts/realdata.py` | real meshes through both checkers, compared with CGAL, MeshLab and trimesh |
| `scripts/screenshots.sh` | remakes `blender/screenshots/` in a hidden X server |
| `blender/tests/bench_blender.py`, `e2e_stl.py`, `crosscheck_between.py` | in Blender: where the time goes; verdicts against Blender's STL exporter; object relations against Blender's own geometry |

## Contributing

Bug reports with a mesh that shows the problem are welcome as issues. Pull requests are not
accepted.
Security problems (a file that crashes a checker, or a wrong OK): see [SECURITY.md](SECURITY.md).

## License

GPL-3.0-or-later (`LICENSE`). Copyright 2026 tacrew. The Rust crates it uses (num-bigint,
robust, serde_json, pyo3, …) are MIT / Apache-2.0, compatible with GPLv3. The proved checker's
program includes the Lean runtime (Apache-2.0) and GMP (LGPL-3.0-or-later), linked statically;
the source in this repository is what is needed to rebuild it with another GMP.
