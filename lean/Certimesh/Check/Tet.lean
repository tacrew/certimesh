-- SPDX-License-Identifier: GPL-3.0-or-later
module

public import Certimesh.Check.Check
public import Certimesh.Spec.TetMesh

@[expose] public section

/-! # The tetrahedral-mesh checker -/

namespace Certimesh.Check

open Spec

local notation "ℕ" => Nat
local notation "ℤ" => Int
local notation "ℚ" => Rat

instance : Hashable (ℕ × ℕ × ℕ) where
  hash x := mixHash (hash x.1) (mixHash (hash x.2.1) (hash x.2.2))

/-- Tets with their numbers (1-based). -/
def tnumbered (m : TetMesh) : List (Tet × ℕ) := m.tets.zipIdx.map fun x => (x.1, x.2 + 1)

def tetsWhere (m : TetMesh) (p : Tet → Bool) : List ℕ :=
  (parFilter (fun x => p x.1) (tnumbered m)).map Prod.snd

def tAllInRange (n : ℕ) (t : Tet) : Bool := t.corners.all (inRange n)

def tDistinct (t : Tet) : Bool :=
  t.a != t.b && t.a != t.c && t.a != t.d && t.b != t.c && t.b != t.d && t.c != t.d

def tIndexValid (n : ℕ) (t : Tet) : Bool := tAllInRange n t && tDistinct t

/-- `vol6` of the tet, if its corners exist. -/
def volume (vs : Array Point) (t : Tet) : Option ℚ :=
  match vertexAt vs t.a, vertexAt vs t.b, vertexAt vs t.c, vertexAt vs t.d with
  | some p, some q, some r, some s => some (vol6 p q r s)
  | _, _, _, _ => none

/-- `(key of a face, tet number)` for every face of every tet passing T1. -/
def tetFaces (n : ℕ) (m : TetMesh) (key : Face → ℕ × ℕ × ℕ) : List ((ℕ × ℕ × ℕ) × ℕ) :=
  ((tnumbered m).filter fun x => tIndexValid n x.1).flatMap fun x =>
    x.1.faces.map fun f => (key f, x.2)

/-- The boundary faces, with the tet and the place (1–4) in `Tet.faces` each comes from. -/
def boundaryFrom (n : ℕ) (m : TetMesh) (und : Std.HashMap (ℕ × ℕ × ℕ) (List ℕ)) :
    List (Face × ℕ × ℕ) :=
  (tnumbered m).flatMap fun x =>
    if tIndexValid n x.1 then
      (x.1.faces.zipIdx.filter fun y => (und[y.1.key]?.map List.length) == some 1).map
        fun y => (y.1, x.2, y.2 + 1)
    else []

/-- Vertices in no tet (2 faces of a tet hold its 4 corners). -/
def tIsolated (n : ℕ) (m : TetMesh) : List ℕ :=
  isolated n ⟨m.vertices, m.tets.flatMap fun t => [⟨t.a, t.b, t.c⟩, ⟨t.a, t.b, t.d⟩]⟩

def tetCheckFrom (m : TetMesh) : TetReport × List (ℕ × ℕ) :=
  let n := m.vertices.length
  let vs := m.vertices.toArray
  let und := group (tetFaces n m Face.key)
  let bnd := boundaryFrom n m und
  let byKey := fun (x y : (ℕ × ℕ × ℕ) × List ℕ) =>
    x.1.1 < y.1.1 || (x.1.1 == y.1.1 && pairLe x.1.2 y.1.2)
  let pos (P : ℚ → Bool) := tetsWhere m fun t =>
    tIndexValid n t && (volume vs t).any P
  ({ outOfRange := tetsWhere m fun t => !tAllInRange n t
     repeatedIndex := tetsWhere m fun t => !tDistinct t
     flat := pos (· == 0)
     inverted := pos (· < 0)
     nonConforming := ((groups (tetFaces n m Face.key)).filter fun x => 3 ≤ x.2.length).mergeSort byKey
     misoriented := ((groups (tetFaces n m Face.rot)).filter fun x => 2 ≤ x.2.length).mergeSort byKey
     boundary := bnd.map Prod.fst
     surface := check ⟨m.vertices, bnd.map Prod.fst⟩
     isolated := tIsolated n m },
   bnd.map Prod.snd)

/-- The checker. -/
def tetCheck (m : TetMesh) : TetReport := (tetCheckFrom m).1

end Certimesh.Check
