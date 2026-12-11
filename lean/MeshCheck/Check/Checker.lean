module

public import MeshCheck.Spec.Output
public import Std.Data.HashMap
public import Std.Data.HashSet
public import MeshCheck.Check.Par

@[expose] public section

/-!
# The executable checker

`check : Mesh → Report` computes every list of `Report` exactly (rational arithmetic only).
Edges are grouped by sorting: each (side, face) is packed into one number, an array of these
numbers is sorted and read as runs of equal sides, so the whole check takes O(n log n) time
and one machine word per side of a face.

No file under `Check/` or `Parse/` imports Mathlib: the checker program links only what it uses.
-/

namespace MeshCheck.Check

open Spec

local notation "ℕ" => Nat
local notation "ℤ" => Int
local notation "ℚ" => Rat

/-- An unordered pair of vertex numbers as `(smaller, larger)`. -/
def spair (a b : ℕ) : ℕ × ℕ := (min a b, max a b)

/-- The three sides of a face as sorted pairs (`Face.edges` of the spec, unordered pairs). -/
def edgeKeys (f : Face) : List (ℕ × ℕ) := [spair f.a f.b, spair f.b f.c, spair f.c f.a]

/-- Lexicographic `≤` on pairs, used only to order the output. -/
def pairLe (p q : ℕ × ℕ) : Bool := p.1 < q.1 || (p.1 == q.1 && p.2 ≤ q.2)

/-- The faces with their face numbers (1-based). -/
def numbered (m : Mesh) : List (Face × ℕ) :=
  m.faces.zipIdx.map fun (f, i) => (f, i + 1)

/-- The numbers of the faces satisfying `p`, in file order. -/
def facesWhere (m : Mesh) (p : Face → Bool) : List ℕ :=
  (parFilter (fun x => p x.1) (numbered m)).map Prod.snd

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

/-- The face's corners are collinear; `get i` is vertex number `i`. -/
def degenerate (get : ℕ → Option Point) (f : Face) : Bool :=
  match get f.a, get f.b, get f.c with
  | some p, some q, some r => cross (q.sub p) (r.sub p) == Point.zero
  | _, _, _ => false

/-! Checks 3 and 4 -/

/-- `key ↦ the numbers k of the entries (key, k)`; the lists are in reverse order. -/
def group {κ β : Type} [BEq κ] [Hashable κ] (xs : List (κ × β)) : Std.HashMap κ (List β) :=
  xs.foldl (fun g x => g.alter x.1 fun o => some (x.2 :: o.getD [])) ∅

/-- Each key with the numbers of its entries (sorted), keys in any order. -/
def groups {κ : Type} [BEq κ] [Hashable κ] (xs : List (κ × ℕ)) : List (κ × List ℕ) :=
  (group xs).toList.map fun x => (x.1, x.2.mergeSort)

/-- `(e, k)` for each side `e` of each index-valid face `k` (`n` = number of vertices). -/
def sides (n : ℕ) (m : Mesh) : List ((ℕ × ℕ) × ℕ) :=
  ((numbered m).filter (fun x => indexValid n x.1)).flatMap
    fun x => (edgeKeys x.1).map (·, x.2)

/-- `(d, k)` for each directed side `d` of each index-valid face `k` (`n` = number of vertices). -/
def directedSides (n : ℕ) (m : Mesh) : List ((ℕ × ℕ) × ℕ) :=
  ((numbered m).filter (fun x => indexValid n x.1)).flatMap
    fun x => x.1.directedEdges.map (·, x.2)

/-- The side `x.1` of face `x.2` as one number, `(x.1.1 * w + x.1.2) * f + x.2`. When every
`x.1.2 < w` and `x.2 < f`, numbers compare as their sides (then faces) do. -/
def pack (w f : ℕ) (x : (ℕ × ℕ) × ℕ) : ℕ := (x.1.1 * w + x.1.2) * f + x.2

/-- The side packed as `a * w + b`. -/
def unpack (w key : ℕ) : ℕ × ℕ := (key / w, key % w)

/-- The packed sides `key f` of the index-valid faces (`n` = number of vertices), in file
order; one array of numbers, no list of pairs. -/
def packedSides (n : ℕ) (m : Mesh) (key : Face → List (ℕ × ℕ)) (w f : ℕ) : Array ℕ :=
  (numbered m).foldl (fun acc x =>
    if indexValid n x.1 then (key x.1).foldl (fun acc e => acc.push (pack w f (e, x.2))) acc
    else acc) #[]

/-- Keep the run `r` (a key and its values) in front of `rs` when `Q` holds for it. -/
def keepRun (Q : ℕ × List ℕ → Bool) (r : ℕ × List ℕ) (rs : List (ℕ × List ℕ)) :
    List (ℕ × List ℕ) :=
  if Q r then r :: rs else rs

/-- One number, read from the right: the run being read and the runs kept after it. -/
def runStep (Q : ℕ × List ℕ → Bool) (f x : ℕ) :
    Option (ℕ × List ℕ) × List (ℕ × List ℕ) → Option (ℕ × List ℕ) × List (ℕ × List ℕ)
  | (some (k, vs), rs) =>
    if x / f == k then (some (k, x % f :: vs), rs) else (some (x / f, [x % f]), keepRun Q (k, vs) rs)
  | (none, rs) => (some (x / f, [x % f]), rs)

/-- The runs of equal `x / f` in `a` with the `x % f` of each, those satisfying `Q` (for `a`
sorted: each key once, in increasing order, with its values in increasing order). Only the
runs kept are ever held together. -/
def runsWhere (Q : ℕ × List ℕ → Bool) (f : ℕ) (a : Array ℕ) : List (ℕ × List ℕ) :=
  match a.foldr (runStep Q f) (none, []) with
  | (some r, rs) => keepRun Q r rs
  | (none, rs) => rs

/-- The sides `key f` of the index-valid faces, packed and sorted. -/
def sortedSides (n : ℕ) (m : Mesh) (key : Face → List (ℕ × ℕ)) : Array ℕ :=
  (packedSides n m key (n + 1) (m.faces.length + 1)).mergeSort

/-- The sides of `sortedSides n m _` on a number of faces satisfying `P`, with those faces;
sides in increasing order. -/
def sidesWhere (n : ℕ) (m : Mesh) (a : Array ℕ) (P : ℕ → Bool) : List ((ℕ × ℕ) × List ℕ) :=
  (runsWhere (fun r => P r.2.length) (m.faces.length + 1) a).map fun r => (unpack (n + 1) r.1, r.2)

/-! Warning -/

def usedVertices (m : Mesh) : Std.HashSet ℕ :=
  Std.HashSet.ofList (m.faces.flatMap fun f => [f.a, f.b, f.c])

def isolated (n : ℕ) (m : Mesh) : List ℕ :=
  let used := usedVertices m
  (List.range' 1 n).filter fun i => !used.contains i

end MeshCheck.Check
