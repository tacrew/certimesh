module

public import MeshCheck.Spec.Report
public import Std.Data.HashMap
public import Std.Data.HashSet

@[expose] public section

/-!
# The executable checker

`check : Mesh → Report` computes every list of `Report` exactly (rational arithmetic only).
Edges are grouped with a hash map, so the whole check takes expected O(n log n) time
(the log is for sorting the output).
-/

namespace MeshCheck.Check

open Spec

/-- The sorted form of an unordered pair: `(min, max)`. -/
def sorted (e : Sym2 ℕ) : ℕ × ℕ :=
  Sym2.lift ⟨fun a b => (min a b, max a b), fun a b => by dsimp only; rw [min_comm, max_comm]⟩ e

/-- Unordered pairs hash through their sorted form. -/
instance : Hashable (Sym2 ℕ) where
  hash e := hash (sorted e)

/-- Lexicographic `≤` on pairs, used only to order the output. -/
def pairLe (p q : ℕ × ℕ) : Bool := p.1 < q.1 || (p.1 == q.1 && p.2 ≤ q.2)

/-- The faces with their face numbers (1-based). -/
def numbered (m : Mesh) : List (Face × ℕ) :=
  m.faces.zipIdx.map fun (f, i) => (f, i + 1)

/-- The numbers of the faces satisfying `p`, in file order. -/
def facesWhere (m : Mesh) (p : Face → Bool) : List ℕ :=
  ((numbered m).filter (fun x => p x.1)).map Prod.snd

/-! Check 1 -/

def inRange (n i : ℕ) : Bool := 1 ≤ i && i ≤ n

def allInRange (n : ℕ) (f : Face) : Bool := inRange n f.a && inRange n f.b && inRange n f.c

def distinct (f : Face) : Bool := f.a != f.b && f.b != f.c && f.a != f.c

def indexValid (n : ℕ) (f : Face) : Bool := allInRange n f && distinct f

/-! Check 2 -/

/-- Vertex number `i` (1-based) in an array of the vertices. -/
def vertexAt (vs : Array Point) : ℕ → Option Point
  | 0 => none
  | i + 1 => vs[i]?

def degenerate (vs : Array Point) (f : Face) : Bool :=
  match vertexAt vs f.a, vertexAt vs f.b, vertexAt vs f.c with
  | some p, some q, some r => cross (q.sub p) (r.sub p) == Point.zero
  | _, _, _ => false

/-! Checks 3 and 4 -/

/-- `key ↦ the numbers k of the entries (key, k)`; the lists are in reverse order. -/
def group {κ : Type} [BEq κ] [Hashable κ] (xs : List (κ × ℕ)) : Std.HashMap κ (List ℕ) :=
  xs.foldl (fun g x => g.alter x.1 fun o => some (x.2 :: o.getD [])) ∅

/-- Each key with the numbers of its entries (sorted), keys in any order. -/
def groups {κ : Type} [BEq κ] [Hashable κ] (xs : List (κ × ℕ)) : List (κ × List ℕ) :=
  (group xs).toList.map fun x => (x.1, x.2.mergeSort)

/-- `(e, k)` for each side `e` of each index-valid face `k` (`n` = number of vertices). -/
def sides (n : ℕ) (m : Mesh) : List (Sym2 ℕ × ℕ) :=
  ((numbered m).filter (fun x => indexValid n x.1)).flatMap
    fun x => x.1.edges.map (·, x.2)

/-- `(d, k)` for each directed side `d` of each index-valid face `k` (`n` = number of vertices). -/
def directedSides (n : ℕ) (m : Mesh) : List ((ℕ × ℕ) × ℕ) :=
  ((numbered m).filter (fun x => indexValid n x.1)).flatMap
    fun x => x.1.directedEdges.map (·, x.2)

/-! Warning -/

def usedVertices (m : Mesh) : Std.HashSet ℕ :=
  Std.HashSet.ofList (m.faces.flatMap fun f => [f.a, f.b, f.c])

def isolated (n : ℕ) (m : Mesh) : List ℕ :=
  let used := usedVertices m
  (List.range' 1 n).filter fun i => !used.contains i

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
    isolated := isolated n m }

end MeshCheck.Check
