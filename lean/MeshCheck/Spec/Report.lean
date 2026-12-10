module

public import MeshCheck.Spec.Intersect
public import MeshCheck.Spec.Vertex
public import MeshCheck.Spec.Volume

@[expose] public section

/-!
# Spec: what the checker promises

The checker (in `Check/`) maps a `Mesh` to a `Report`. The main theorem (in `Proofs/`) will be

    theorem check_correct (m : Mesh) : (check m).Correct m

`Report.Correct` below says, for every check, both directions:

* soundness: a check marked OK really holds, and every place reported really is a violation;
* completeness: a check that holds is marked OK, and every violation is reported.
-/

namespace MeshCheck.Spec

/-- What the checker returns. Lists come in any order. Edge violations carry the faces on the
edge (face numbers, 1-based). -/
structure Report where
  outOfRange : List ℕ
  repeatedIndex : List ℕ
  degenerate : List ℕ
  boundary : List (Sym2 ℕ × List ℕ)
  nonManifold : List (Sym2 ℕ × List ℕ)
  misoriented : List ((ℕ × ℕ) × List ℕ)
  selfIntersections : List (ℕ × ℕ)
  pinched : List ℕ
  /-- The sign of `volume6`: 1, 0 or -1. -/
  volumeSign : ℤ
  isolated : List ℕ

namespace Report

variable (r : Report)

/-! The verdicts shown to the user are read off the lists. -/

def check1 : Bool := r.outOfRange.isEmpty && r.repeatedIndex.isEmpty
def check2 : Bool := r.degenerate.isEmpty
def check3 : Bool := r.boundary.isEmpty && r.nonManifold.isEmpty
def check4 : Bool := r.misoriented.isEmpty
def check5 : Bool := r.check1 && r.check2 && r.check3 && r.check4 && r.boundary.isEmpty
def check6 : Bool := r.selfIntersections.isEmpty
def check7 : Bool := r.pinched.isEmpty
def check8 : Bool := r.volumeSign == 1
/-- The overall verdict (OK / NG). Isolated vertices are a warning and do not count. -/
def ok : Bool := r.check5 && r.check6 && r.check7 && r.check8

end Report

/-- `l` lists exactly the members of `s`, each once. -/
def ListsExactly {α : Type} (l : List α) (s : Set α) : Prop :=
  l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ s

/-- `l` lists exactly the members of `s`, each once, each with exactly its faces. -/
def ListsWithFaces {α : Type} (l : List (α × List ℕ)) (s : Set α) (faces : α → Set ℕ) :
    Prop :=
  ListsExactly (l.map Prod.fst) s ∧ ∀ p ∈ l, ListsExactly p.2 (faces p.1)

open Mesh in
/-- The report `r` is correct for the mesh `m`. -/
def Report.Correct (r : Report) (m : Mesh) : Prop :=
  -- verdicts
  (r.check1 = true ↔ m.IndicesValid) ∧
  (r.check2 = true ↔ m.NoDegenerateFaces) ∧
  (r.check3 = true ↔ m.EdgeManifold) ∧
  (r.check4 = true ↔ m.OrientationConsistent) ∧
  (r.check5 = true ↔ m.Watertight) ∧
  (r.check6 = true ↔ m.NoSelfIntersection) ∧
  (r.check7 = true ↔ m.NoPinchedVertices) ∧
  (r.check8 = true ↔ m.Outward) ∧
  (r.ok = true ↔ m.Watertight ∧ m.NoSelfIntersection ∧ m.NoPinchedVertices ∧ m.Outward) ∧
  r.volumeSign = qsign m.volume6 ∧
  -- places
  ListsExactly r.outOfRange m.outOfRangeFaces ∧
  ListsExactly r.repeatedIndex m.repeatedIndexFaces ∧
  ListsExactly r.degenerate m.degenerateFaces ∧
  ListsWithFaces r.boundary m.boundaryEdges m.facesOn ∧
  ListsWithFaces r.nonManifold m.nonManifoldEdges m.facesOn ∧
  ListsWithFaces r.misoriented m.misorientedEdges m.facesAlong ∧
  ListsExactly r.selfIntersections m.selfIntersections ∧
  ListsExactly r.pinched m.pinchedVertices ∧
  ListsExactly r.isolated m.isolatedVertices

end MeshCheck.Spec
