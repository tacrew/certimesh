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
  let byEdge := fun (x y : (Nat × Nat) × List Nat) => pairLe x.1 y.1
  -- one grouping at a time: the undirected one is dropped before the directed one is made
  let und := groups (sides n m)
  let boundary := (und.filter fun x => x.2.length == 1).mergeSort byEdge
  let nonManifold := (und.filter fun x => 3 ≤ x.2.length).mergeSort byEdge
  let misoriented := ((groups (directedSides n m)).filter fun x => 2 ≤ x.2.length).mergeSort
    fun x y => pairLe x.1 y.1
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
