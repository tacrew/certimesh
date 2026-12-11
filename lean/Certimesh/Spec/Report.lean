-- SPDX-License-Identifier: GPL-3.0-or-later
module

public import Certimesh.Spec.Intersect
public import Certimesh.Spec.Vertex
public import Certimesh.Spec.Volume
public import Certimesh.Spec.Output

@[expose] public section

/-!
# Spec: what the checker promises

The checker (in `Check/`) maps a `Mesh` to a `Report` (in `Spec/Output.lean`). The main
theorem (in `Proofs/`) is

    theorem check_correct (m : Mesh) : (check m).Correct m

`Report.Correct` below says, for every check, both directions:

* soundness: a check marked OK really holds, and every place reported really is a violation;
* completeness: a check that holds is marked OK, and every violation is reported.
-/

namespace Certimesh.Spec

/-- `l` lists exactly the members of `s`, each once. -/
def ListsExactly {α : Type} (l : List α) (s : Set α) : Prop :=
  l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ s

/-- `l` lists exactly the members of `s`, each once, each with exactly its faces. -/
def ListsWithFaces {α : Type} (l : List (α × List ℕ)) (s : Set α) (faces : α → Set ℕ) :
    Prop :=
  ListsExactly (l.map Prod.fst) s ∧ ∀ p ∈ l, ListsExactly p.2 (faces p.1)

/-- An edge of the report as an unordered pair, with its faces. -/
def Report.unordered (x : (ℕ × ℕ) × List ℕ) : Sym2 ℕ × List ℕ := (s(x.1.1, x.1.2), x.2)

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
  ListsWithFaces (r.boundary.map Report.unordered) m.boundaryEdges m.facesOn ∧
  ListsWithFaces (r.nonManifold.map Report.unordered) m.nonManifoldEdges m.facesOn ∧
  ListsWithFaces r.misoriented m.misorientedEdges m.facesAlong ∧
  ListsExactly r.selfIntersections m.selfIntersections ∧
  ListsExactly r.pinched m.pinchedVertices ∧
  ListsExactly r.isolated m.isolatedVertices

end Certimesh.Spec
