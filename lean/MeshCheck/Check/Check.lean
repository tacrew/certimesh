module

public import MeshCheck.Check.Intersect
public import MeshCheck.Check.Fan

@[expose] public section

namespace MeshCheck.Check

open Spec

/-! The checker -/

def check (m : Mesh) : Report :=
  let n := m.vertices.length
  let vs := m.vertices.toArray
  let und := groups (sides n m)
  let dir := groups (directedSides n m)
  let byEdge := fun (x y : Sym2 ℕ × List ℕ) => pairLe (sorted x.1) (sorted y.1)
  { outOfRange := facesWhere m fun f => !allInRange n f
    repeatedIndex := facesWhere m fun f => !distinct f
    degenerate := facesWhere m fun f => indexValid n f && degenerate vs f
    boundary := (und.filter fun x => x.2.length == 1).mergeSort byEdge
    nonManifold := (und.filter fun x => 3 ≤ x.2.length).mergeSort byEdge
    misoriented := (dir.filter fun x => 2 ≤ x.2.length).mergeSort fun x y => pairLe x.1 y.1
    selfIntersections := selfIntersections m
    pinched := pinched n m
    volumeSign := volumeSign m
    isolated := isolated n m }

end MeshCheck.Check
