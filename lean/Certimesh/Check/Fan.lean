-- SPDX-License-Identifier: GPL-3.0-or-later
module

public import Certimesh.Check.Checker
public import Certimesh.Spec.Volume

@[expose] public section

/-!
# Check 7: pinched vertices

For each vertex `v`, its *fan* is the list of `(k, w₁, w₂)`, one per index-valid face `k` with
corner `v`, `w₁ w₂` being the face's other corners. Two faces of the fan share a side through
`v` exactly when they share one of these other corners. Starting from one face, the faces
reachable by such steps are collected pass by pass; the vertex is pinched when some face of
its fan is never reached.

The fans come from one sorted array: each corner `v` of each index-valid face `k` packed as
`v * f + k`, read as runs of one vertex each (`runsWhere`); a vertex's fan is made, tested and
dropped before the next one.
-/

namespace Certimesh.Check

open Spec

local notation "ℕ" => Nat
local notation "ℤ" => Int
local notation "ℚ" => Rat

/-- The corners `v` of the index-valid faces `k` (`n` = number of vertices), packed as
`v * f + k`, in file order. -/
def packedCorners (n : ℕ) (m : Mesh) (f : ℕ) : Array ℕ :=
  (numbered m).foldl (fun acc x =>
    if indexValid n x.1 then [x.1.a, x.1.b, x.1.c].foldl (fun acc v => acc.push (v * f + x.2)) acc
    else acc) #[]

/-- Face number `k` (1-based) in an array of the faces. -/
def faceAt (fs : Array Face) : ℕ → Option Face
  | 0 => none
  | k + 1 => fs[k]?

/-- The corners of `f` after `v`, in the face's order. -/
def others (f : Face) (v : ℕ) : ℕ × ℕ :=
  if v = f.a then (f.b, f.c) else if v = f.b then (f.c, f.a) else (f.a, f.b)

/-- The fan of vertex `v` on the faces `ks`. -/
def fanOf (fs : Array Face) (v : ℕ) (ks : List ℕ) : List (ℕ × ℕ × ℕ) :=
  ks.filterMap fun k => (faceAt fs k).map fun f => (k, others f v)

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
  let f := m.faces.length + 1
  let fs := m.faces.toArray
  (runsWhere (fun r => fanSplit (fanOf fs r.1 r.2)) f (packedCorners n m f).mergeSort).map
    Prod.fst

end Certimesh.Check

namespace Certimesh.Check

open Spec

local notation "ℕ" => Nat
local notation "ℤ" => Int
local notation "ℚ" => Rat

/-! Check 8 -/

def faceVolume6 (get : ℕ → Option Point) (f : Face) : ℚ :=
  match get f.a, get f.b, get f.c with
  | some p, some q, some r => dot p (cross q r)
  | _, _, _ => 0

/-- The sign of the sum over `faces`, the pieces summed in parallel; `get i` is vertex number
`i`. -/
def volumeSign (get : ℕ → Option Point) (faces : List Face) : ℤ :=
  let part (c : List Face) : ℚ := c.foldl (fun s f => s + faceVolume6 get f) 0
  qsign ((parMap part (chunks grain faces)).foldl (· + ·) 0)

end Certimesh.Check
