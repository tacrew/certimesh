<!-- The description for the extensions.blender.org listing (paste it there when publishing).
     The tagline is in blender_manifest.toml; the icon (256 px), featured image and 16:9 previews (1920x1080, preview-*) are in
     blender/screenshots/. -->

Is this mesh closed, consistently oriented, free of self-intersections and facing outward?
**Certimesh** answers with exact arithmetic, and its verdict comes from a checker whose
results are **proved correct** in the Lean 4 proof assistant.

### What it checks

1. vertex numbers (in range, not repeated within a face)
2. degenerate faces (three corners on one line, exactly)
3. edges shared by exactly two faces (no holes, no non-manifold edges)
4. consistent orientation (no flipped faces)
5. watertight (1–4, no boundary)
6. no self-intersections (faces touch only where they share corners or edges)
7. no pinched vertices
8. outward-facing normals (positive enclosed volume: catches inside-out and zero-thickness meshes)

Isolated vertices are reported as a warning. The mesh is checked as Blender triangulates it,
with the exact float32 coordinates it stores: no tolerances, no rounding. Optionally with the
modifiers applied, i.e. as it will be exported.

### How to use it

3D View › Sidebar (N) › **Certimesh** › *Check Mesh* (also in the Object menu).

- The count for each check, with a button that selects the faces, edges or vertices at fault
  (in Edit Mode).
- A list of the problems as you would describe them (a hole, two intersecting parts, a pinched
  vertex, …), each with a button that selects it and turns the view to it.

It detects only; it never changes your mesh.

### Two checkers, one verdict

The extension bundles two implementations of the same checks: a small program compiled from
the proved Lean checker, which gives the verdict, and a fast Rust checker, which gives the
locations and descriptions. On every check the two must agree on every list; if they ever do
not, the extension says so and keeps the proved verdict. The proved checker takes a few seconds
on 100 000 faces; it can be switched off (*Proved Checker*) to use the fast one alone
(0.2 s for 100 000 faces).

### For AI assistants that model in Blender

An assistant driving Blender through Python (for example over an MCP server) can check its
work after every change:

```python
bpy.ops.mesh.certimesh_feedback(all=True)
```

prints, for every visible mesh object, OK or each problem with its world-space location and
Blender element indices, then which objects overlap, sit inside one another, or touch.

### Platforms and license

Linux x64 and Windows x64, Blender 4.2 and later. GPL-3.0-or-later.
Source, the proofs and bug reports: https://github.com/tacrew/certimesh
