module

public import MeshCheck.Spec.Mesh
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2

@[expose] public section

/-!
# Spec: the five checks

For each check this file gives

* the property a good mesh has (a `Prop`), and
* the set of places that break it (face numbers, or edges named by vertex numbers),
  which is what the checker must report.

Checks 2–4 look only at faces that pass check 1 (`IndexValid`). A face with a bad vertex
number has no geometry and no well-defined sides, and it is already reported by check 1.
-/

namespace MeshCheck.Spec

namespace Mesh

variable (m : Mesh)

/-! ## Check 1: vertex numbers -/

/-- `i` names an existing vertex: `1 ≤ i ≤ number of v lines`. -/
def InRange (i : ℕ) : Prop := 1 ≤ i ∧ i ≤ m.vertices.length

/-- The face names three different vertex numbers. -/
def _root_.MeshCheck.Spec.Face.Distinct (f : Face) : Prop :=
  f.a ≠ f.b ∧ f.b ≠ f.c ∧ f.a ≠ f.c

/-- A face passes check 1: its numbers are in range and different. -/
def IndexValid (f : Face) : Prop :=
  m.InRange f.a ∧ m.InRange f.b ∧ m.InRange f.c ∧ f.Distinct

/-- Faces with a vertex number out of range. -/
def outOfRangeFaces : Set ℕ :=
  {k | ∃ f, m.face k = some f ∧ ¬ (m.InRange f.a ∧ m.InRange f.b ∧ m.InRange f.c)}

/-- Faces naming the same vertex number twice. -/
def repeatedIndexFaces : Set ℕ :=
  {k | ∃ f, m.face k = some f ∧ ¬ f.Distinct}

/-- Check 1 passes. -/
def IndicesValid : Prop := ∀ f ∈ m.faces, m.IndexValid f

/-! ## Check 2: no degenerate faces -/

/-- The three corners lie on one line: the cross product of two sides is exactly zero.
(This includes corners at the same position.) -/
def Degenerate (f : Face) : Prop :=
  ∃ p q r, m.vertex f.a = some p ∧ m.vertex f.b = some q ∧ m.vertex f.c = some r ∧
    cross (q.sub p) (r.sub p) = Point.zero

/-- Index-valid faces that are degenerate. -/
def degenerateFaces : Set ℕ :=
  {k | ∃ f, m.face k = some f ∧ m.IndexValid f ∧ m.Degenerate f}

/-- Check 2 passes. -/
def NoDegenerateFaces : Prop := ∀ f ∈ m.faces, m.IndexValid f → ¬ m.Degenerate f

/-! ## Check 3: every edge is shared by exactly two faces -/

/-- The three sides of a face, as unordered pairs of vertex numbers. -/
def _root_.MeshCheck.Spec.Face.edges (f : Face) : List (Sym2 ℕ) :=
  [s(f.a, f.b), s(f.b, f.c), s(f.c, f.a)]

/-- The index-valid faces that have `e` as a side. -/
def facesOn (e : Sym2 ℕ) : Set ℕ :=
  {k | ∃ f, m.face k = some f ∧ m.IndexValid f ∧ e ∈ f.edges}

/-- The edges of the mesh: the sides of its index-valid faces. -/
def edges : Set (Sym2 ℕ) := {e | (m.facesOn e).Nonempty}

/-- Edges on exactly one face: a hole. -/
def boundaryEdges : Set (Sym2 ℕ) := {e | (m.facesOn e).ncard = 1}

/-- Edges on three or more faces. -/
def nonManifoldEdges : Set (Sym2 ℕ) := {e | 3 ≤ (m.facesOn e).ncard}

/-- Check 3 passes. -/
def EdgeManifold : Prop := ∀ e ∈ m.edges, (m.facesOn e).ncard = 2

/-! ## Check 4: consistent orientation -/

/-- The three sides of a face in the order the face walks them: a→b, b→c, c→a. -/
def _root_.MeshCheck.Spec.Face.directedEdges (f : Face) : List (ℕ × ℕ) :=
  [(f.a, f.b), (f.b, f.c), (f.c, f.a)]

/-- The index-valid faces that walk from vertex `d.1` to vertex `d.2`. -/
def facesAlong (d : ℕ × ℕ) : Set ℕ :=
  {k | ∃ f, m.face k = some f ∧ m.IndexValid f ∧ d ∈ f.directedEdges}

/-- Directed edges walked by two or more faces. -/
def misorientedEdges : Set (ℕ × ℕ) := {d | 2 ≤ (m.facesAlong d).ncard}

/-- Check 4 passes: no directed edge is walked twice, so two faces sharing a side walk it in
opposite directions. -/
def OrientationConsistent : Prop := ∀ d, (m.facesAlong d).ncard ≤ 1

/-! ## Check 5: watertight -/

/-- Checks 1–4 pass and there is no hole. (Check 3 already rules out holes; the last clause is
kept because the project brief lists it, and a lemma will show it is implied.) -/
def Watertight : Prop :=
  m.IndicesValid ∧ m.NoDegenerateFaces ∧ m.EdgeManifold ∧ m.OrientationConsistent ∧
    m.boundaryEdges = ∅

/-! ## Warning only (not part of the verdict) -/

/-- Vertices that no face names (any face, valid or not). -/
def isolatedVertices : Set ℕ :=
  {i | m.InRange i ∧ ∀ f ∈ m.faces, i ≠ f.a ∧ i ≠ f.b ∧ i ≠ f.c}

end Mesh

end MeshCheck.Spec
