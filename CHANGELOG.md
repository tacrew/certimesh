# Changelog

## 1.0.0

First release, as Certimesh.

- Eight checks of a triangle mesh: vertex numbers, degenerate faces, edges shared by two faces,
  consistent orientation, watertight, no self-intersections, no pinched vertices, outward
  normals; isolated vertices as a warning. Exact arithmetic throughout.
- The checker is written in Lean 4 with a proof that every verdict and every list of problems
  is exactly what the specification says (`check_correct`; see docs/proofs.md for what is proved and what is
  trusted).
- A fast Rust version of the same checks (CLI, C library, Python module), tested to agree with
  the Lean version byte for byte.
- Input: OBJ, STL (binary and ASCII), PLY (ASCII and binary), Gmsh MSH (tetrahedra).
- Blender extension (Blender 4.2+, Linux and Windows x64): the verdict comes from the bundled
  proved checker, run beside Blender; the fast checker gives the places and a summary of the
  problems; checks between objects (overlap, inside, touch); `bpy.ops.mesh.certimesh_feedback`
  for assistants that model through Python.
- A million faces: the proved checker about 12 s, the fast checker under 1 s.
