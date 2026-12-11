-- SPDX-License-Identifier: GPL-3.0-or-later
module

public import Certimesh.Spec.Checks
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# Spec: check 7, no pinched vertices

Around each vertex the faces must form a single fan: from any face at the vertex one can reach
any other by crossing sides that contain the vertex. Otherwise the surface is pinched there
(for example two cubes that meet at one corner), which is not a manifold.

Only faces that pass check 1 count, as in checks 3 and 4.
-/

namespace Certimesh.Spec.Mesh

variable (m : Mesh)

/-- The faces that have vertex `v` as a corner. -/
def facesAt (v : ℕ) : Set ℕ :=
  {k | ∃ f, m.face k = some f ∧ m.IndexValid f ∧ (v = f.a ∨ v = f.b ∨ v = f.c)}

/-- Faces `k₁` and `k₂` share a side through vertex `v`. -/
def AdjacentAt (v k₁ k₂ : ℕ) : Prop := ∃ w, k₁ ∈ m.facesOn s(v, w) ∧ k₂ ∈ m.facesOn s(v, w)

/-- Vertices whose faces fall apart into two or more fans. -/
def pinchedVertices : Set ℕ :=
  {v | ∃ k₁ ∈ m.facesAt v, ∃ k₂ ∈ m.facesAt v, ¬ Relation.ReflTransGen (m.AdjacentAt v) k₁ k₂}

/-- Check 7 passes. -/
def NoPinchedVertices : Prop := m.pinchedVertices = ∅

end Certimesh.Spec.Mesh
