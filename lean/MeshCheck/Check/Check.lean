module

public import MeshCheck.Check.Intersect
public import MeshCheck.Check.Fan

@[expose] public section

namespace MeshCheck.Check

open Spec

/-! The checker -/

/-- `check`, with the given list for check 6. -/
def checkWith (m : Mesh) (sis : List (Nat × Nat)) : Report :=
  let n := m.vertices.length
  let vs := m.vertices.toArray
  -- three sorted arrays, made and read in parallel: undirected sides (checks 3), directed
  -- sides (check 4), corners (check 7)
  let size := m.faces.length
  let r := par2 size
    (fun _ => par2 size
      (fun _ =>
        let und := sortedSides n m edgeKeys
        (sidesWhere n m und (· == 1), sidesWhere n m und (3 ≤ ·)))
      (fun _ => sidesWhere n m (sortedSides n m Face.directedEdges) (2 ≤ ·)))
    (fun _ => pinched n m)
  { outOfRange := facesWhere m fun f => !allInRange n f
    repeatedIndex := facesWhere m fun f => !distinct f
    degenerate := facesWhere m fun f => indexValid n f && degenerate vs f
    boundary := r.1.1.1
    nonManifold := r.1.1.2
    misoriented := r.1.2
    selfIntersections := sis
    pinched := r.2
    volumeSign := volumeSign m
    isolated := isolated n m }

def check (m : Mesh) : Report := checkWith m (selfIntersections m)

/-- `check` with at most `n` pairs listed by check 6, and whether more were left out. -/
def checkCapped (m : Mesh) (n : Nat) : Report × Bool :=
  let (sis, more) := selfIntersectionsCapped m n
  (checkWith m sis, more)

end MeshCheck.Check
