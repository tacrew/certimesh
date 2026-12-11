-- SPDX-License-Identifier: GPL-3.0-or-later
module

public import Certimesh.Check.Intersect
public import Certimesh.Check.Fan
public import Certimesh.Check.Compact

@[expose] public section

namespace Certimesh.Check

open Spec

/-! The checker -/

/-- The report for `n` vertices, vertex number `i` being `get i`, and the faces of `fs` (its
vertices are not read), with the given list for check 6. -/
def checkFrom (n : Nat) (get : Nat → Option Point) (fs : Mesh) (sis : List (Nat × Nat)) :
    Report :=
  let m := fs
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
    degenerate := facesWhere m fun f => indexValid n f && degenerate get f
    boundary := r.1.1.1
    nonManifold := r.1.1.2
    misoriented := r.1.2
    selfIntersections := sis
    pinched := r.2
    volumeSign := volumeSign get m.faces
    isolated := isolated n m }

/-- `check`, with the given list for check 6. -/
def checkWith (m : Mesh) (sis : List (Nat × Nat)) : Report :=
  checkFrom m.vertices.length (vertexAt m.vertices.toArray) m sis

def check (m : Mesh) : Report := checkWith m (selfIntersections m)

/-- `check` with at most `n` pairs listed by check 6, and whether more were left out. -/
def checkCapped (m : Mesh) (n : Nat) : Report × Bool :=
  let (sis, more) := selfIntersectionsCapped m n
  (checkWith m sis, more)

/-! ## On the mesh as the program holds it -/

namespace CMesh

variable (c : CMesh)

/-- The largest `log2` of a denominator among the coordinates of vertex `i` (0-based). -/
def denLog (i : Nat) : Nat :=
  let p := c.pointAt i
  max (Nat.log2 p.x.den) (max (Nat.log2 p.y.den) (Nat.log2 p.z.den))

/-- `intScale c.toMesh`, the points made one at a time, in parallel pieces. -/
def intScale : Rat :=
  2 ^ (parMap (fun ch => ch.foldl (fun e i => max e (c.denLog i)) 0)
    (chunks grain (List.range c.n))).foldl max 0

/-- `scaleMesh s c.toMesh`, without the unscaled points; made in parallel pieces. -/
def scaled (s : Rat) : Mesh :=
  ⟨(List.range c.n) |> parMap fun i => let p := c.pointAt i; ⟨s * p.x, s * p.y, s * p.z⟩,
    c.faces⟩

/-- `check c.toMesh` (`CMesh.check_eq`). Points are made from the bits where a check reads them;
check 6 holds the scaled points while it runs, and nothing holds all unscaled ones. -/
def check : Report :=
  checkFrom c.n c.get ⟨[], c.faces⟩ (selfIntersectionsOf (c.scaled c.intScale))

/-- `checkCapped c.toMesh k` (`CMesh.checkCapped_eq`). -/
def checkCapped (k : Nat) : Report × Bool :=
  let l := selfIntersectionsTakeOf (c.scaled c.intScale) (k + 1)
  (checkFrom c.n c.get ⟨[], c.faces⟩ (l.take k), decide (k < l.length))

end CMesh

end Certimesh.Check
