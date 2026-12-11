-- SPDX-License-Identifier: GPL-3.0-or-later
module

@[expose] public section

/-!
# Spec: what a mesh is

A mesh is what the OBJ file says, with nothing interpreted yet:

* `vertices`: the `v` lines, in file order. Vertex number `i` (counting from 1, as OBJ does)
  is the `i`-th `v` line.
* `faces`: the `f` lines, in file order. Face number `k` (counting from 1) is the `k`-th
  `f` line. Each face keeps the three vertex numbers exactly as written; they are *not*
  checked here (that is check 1).

Coordinates are exact rationals. Each one is the exact value of the IEEE-754 double that the
file's decimal text reads as (see docs/proofs.md). Everything after that is exact: no
function in the spec or in the checker rounds.
-/

namespace Certimesh.Spec

-- This file needs no Mathlib, so that the checker built from it does not either.
local notation "ℕ" => Nat
local notation "ℚ" => Rat

/-- A point (or a vector) with exact rational coordinates. -/
structure Point where
  x : ℚ
  y : ℚ
  z : ℚ
  deriving DecidableEq, Repr

/-- `p - q`, coordinate by coordinate. -/
def Point.sub (p q : Point) : Point := ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩

/-- The cross product `u × v`. -/
def cross (u v : Point) : Point :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

/-- The zero vector. -/
def Point.zero : Point := ⟨0, 0, 0⟩

/-- A triangle `f a b c`: three vertex numbers as written in the file (1-based). -/
structure Face where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq, Repr

structure Mesh where
  vertices : List Point
  faces : List Face
  deriving Repr

/-- Vertex number `i` (1-based); `none` when there is no such `v` line. -/
def Mesh.vertex (m : Mesh) : ℕ → Option Point
  | 0 => none
  | i + 1 => m.vertices[i]?

/-- Face number `k` (1-based); `none` when there is no such `f` line. -/
def Mesh.face (m : Mesh) : ℕ → Option Face
  | 0 => none
  | k + 1 => m.faces[k]?

/-- The three sides of a face in the order the face walks them: a→b, b→c, c→a. -/
def Face.directedEdges (f : Face) : List (ℕ × ℕ) :=
  [(f.a, f.b), (f.b, f.c), (f.c, f.a)]

end Certimesh.Spec
