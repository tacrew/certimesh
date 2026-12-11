module

public import MeshCheck.Check.Checker
public import MeshCheck.Spec.Volume

@[expose] public section

/-!
# Check 7: pinched vertices

For each vertex `v`, its *fan* is the list of `(k, w₁, w₂)`, one per index-valid face `k` with
corner `v`, `w₁ w₂` being the face's other corners. Two faces of the fan share a side through
`v` exactly when they share one of these other corners. Starting from one face, the faces
reachable by such steps are collected pass by pass; the vertex is pinched when some face of
its fan is never reached.
-/

namespace MeshCheck.Check

open Spec

local notation "ℕ" => Nat
local notation "ℤ" => Int
local notation "ℚ" => Rat

/-- `(v, (k, w₁, w₂))` for each corner `v` of each index-valid face `k`. -/
def corners (n : ℕ) (m : Mesh) : List (ℕ × ℕ × ℕ × ℕ) :=
  ((numbered m).filter (fun x => indexValid n x.1)).flatMap fun (f, k) =>
    [(f.a, k, f.b, f.c), (f.b, k, f.c, f.a), (f.c, k, f.a, f.b)]

/-- The other corners of the fan faces in `R`. -/
def linkOf (L : List (ℕ × ℕ × ℕ)) (R : Std.HashSet ℕ) : Std.HashSet ℕ :=
  Std.HashSet.ofList ((L.filter fun x => R.contains x.1).flatMap fun x => [x.2.1, x.2.2])

/-- `R` and the fan faces sharing another corner with a face of `R`. -/
def grow (L : List (ℕ × ℕ × ℕ)) (R : Std.HashSet ℕ) : Std.HashSet ℕ :=
  let W := linkOf L R
  Std.HashSet.ofList
    ((L.filter fun x => R.contains x.1 || W.contains x.2.1 || W.contains x.2.2).map (·.1))

/-- Grow `R` until it stops changing, at most `fuel` times. -/
def reach (L : List (ℕ × ℕ × ℕ)) : ℕ → Std.HashSet ℕ → Std.HashSet ℕ
  | 0, R => R
  | fuel + 1, R =>
    let R' := grow L R
    if L.all (fun x => !R'.contains x.1 || R.contains x.1) then R else reach L fuel R'

/-- The fan falls apart: some face is not reached from the first. -/
def fanSplit : List (ℕ × ℕ × ℕ) → Bool
  | [] => false
  | x :: L =>
    let R := reach (x :: L) (L.length + 1) ((∅ : Std.HashSet ℕ).insert x.1)
    (x :: L).any fun y => !R.contains y.1

/-- The pinched vertices, in increasing order. -/
def pinched (n : ℕ) (m : Mesh) : List ℕ :=
  (((group (corners n m)).toList.filter fun p => fanSplit p.2).map Prod.fst).mergeSort

end MeshCheck.Check

namespace MeshCheck.Check

open Spec

local notation "ℕ" => Nat
local notation "ℤ" => Int
local notation "ℚ" => Rat

/-! Check 8 -/

def faceVolume6 (vs : Array Point) (f : Face) : ℚ :=
  match vertexAt vs f.a, vertexAt vs f.b, vertexAt vs f.c with
  | some p, some q, some r => dot p (cross q r)
  | _, _, _ => 0

/-- The sign of the sum, the pieces summed in parallel. -/
def volumeSign (m : Mesh) : ℤ :=
  let vs := m.vertices.toArray
  let part (c : List Face) : ℚ := c.foldl (fun s f => s + faceVolume6 vs f) 0
  qsign ((parMap part (chunks grain m.faces)).foldl (· + ·) 0)

end MeshCheck.Check
