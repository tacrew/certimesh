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
  -- one sorted array at a time: the undirected one is dropped before the directed one is made
  let und := sortedSides n m edgeKeys
  let boundary := sidesWhere n m und (· == 1)
  let nonManifold := sidesWhere n m und (3 ≤ ·)
  let misoriented := sidesWhere n m (sortedSides n m Face.directedEdges) (2 ≤ ·)
  { outOfRange := facesWhere m fun f => !allInRange n f
    repeatedIndex := facesWhere m fun f => !distinct f
    degenerate := facesWhere m fun f => indexValid n f && degenerate vs f
    boundary := boundary
    nonManifold := nonManifold
    misoriented := misoriented
    selfIntersections := sis
    pinched := pinched n m
    volumeSign := volumeSign m
    isolated := isolated n m }

def check (m : Mesh) : Report := checkWith m (selfIntersections m)

/-- `check` with at most `n` pairs listed by check 6, and whether more were left out. -/
def checkCapped (m : Mesh) (n : Nat) : Report × Bool :=
  let (sis, more) := selfIntersectionsCapped m n
  (checkWith m sis, more)

end MeshCheck.Check
