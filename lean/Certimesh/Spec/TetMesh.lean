-- SPDX-License-Identifier: GPL-3.0-or-later
module

public import Certimesh.Spec.Mesh

@[expose] public section

/-!
# Spec: tetrahedral meshes, the data

Tets, their faces, and the signed volume. What a valid tet mesh is: `Spec/Tet.lean`. This file
needs no Mathlib, so that the checker program built from it does not either.
-/

namespace Certimesh.Spec

local notation "ℕ" => Nat
local notation "ℚ" => Rat

/-- A tetrahedron by four vertex numbers (1-based). -/
structure Tet where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def Tet.corners (t : Tet) : List ℕ := [t.a, t.b, t.c, t.d]

/-- The four faces, each oriented outward when the tet's volume is positive (the faces of the
oriented boundary `∂[a,b,c,d]`). -/
def Tet.faces (t : Tet) : List Face :=
  [⟨t.b, t.c, t.d⟩, ⟨t.a, t.d, t.c⟩, ⟨t.a, t.b, t.d⟩, ⟨t.a, t.c, t.b⟩]

/-- A triangle as its sorted vertex numbers (the same for every order of the corners). -/
def Face.key (f : Face) : ℕ × ℕ × ℕ :=
  (min f.a (min f.b f.c), f.a + f.b + f.c - min f.a (min f.b f.c) - max f.a (max f.b f.c),
    max f.a (max f.b f.c))

/-- An oriented triangle as its vertex numbers turned to start at the smallest (the same for
the three rotations of one orientation). -/
def Face.rot (f : Face) : ℕ × ℕ × ℕ :=
  if f.a ≤ f.b ∧ f.a ≤ f.c then (f.a, f.b, f.c) else if f.b ≤ f.c then (f.b, f.c, f.a)
  else (f.c, f.a, f.b)

/-- Six times the signed volume of the tet `p q r s`. -/
def vol6 (p q r s : Point) : ℚ :=
  let u := q.sub p
  let w := cross (r.sub p) (s.sub p)
  u.x * w.x + u.y * w.y + u.z * w.z

structure TetMesh where
  vertices : List Point
  tets : List Tet

namespace TetMesh

variable (m : TetMesh)

/-- Vertex number `i` (1-based). -/
def vertex (i : ℕ) : Option Point := (Mesh.mk m.vertices []).vertex i

/-- Tet number `k` (1-based). -/
def tet : ℕ → Option Tet
  | 0 => none
  | k + 1 => m.tets[k]?

end TetMesh

end Certimesh.Spec
