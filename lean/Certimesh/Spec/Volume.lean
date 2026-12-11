-- SPDX-License-Identifier: GPL-3.0-or-later
module

public import Certimesh.Spec.Mesh

@[expose] public section

/-!
# Spec: check 8, the faces point outward

For a closed surface, `Σ p · (q × r)` over its faces `(p, q, r)` is six times the volume it
encloses, counted positive when the corner order is counter-clockwise seen from outside (the
OBJ / STL convention, normals pointing out). A surface turned inside out gives a negative sum, a
flat or double-sided one gives 0. Check 8 asks for a positive sum. The sum does not depend on
where the origin is when the surface is closed (check 5); for an open surface it means little,
and the report says so.

Faces with a missing vertex count 0 (check 1 already reports them).
-/

namespace Certimesh.Spec

local notation "ℤ" => Int
local notation "ℚ" => Rat

/-- `u · v`. -/
def dot (u v : Point) : ℚ := u.x * v.x + u.y * v.y + u.z * v.z

/-- The sign of a rational: 1, 0 or -1. -/
def qsign (q : ℚ) : ℤ := if 0 < q then 1 else if q < 0 then -1 else 0

namespace Mesh

variable (m : Mesh)

/-- Six times the signed volume of the tetrahedron (origin, face). -/
def faceVolume6 (f : Face) : ℚ :=
  match m.vertex f.a, m.vertex f.b, m.vertex f.c with
  | some p, some q, some r => dot p (cross q r)
  | _, _, _ => 0

/-- Six times the signed volume enclosed by the faces. -/
def volume6 : ℚ := (m.faces.map m.faceVolume6).sum

/-- Check 8 passes. -/
def Outward : Prop := 0 < m.volume6

end Mesh

end Certimesh.Spec
