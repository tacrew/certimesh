-- SPDX-License-Identifier: GPL-3.0-or-later
module

public import Certimesh.Spec.Mesh
public import Certimesh.Check.Compact
public import Certimesh.Parse.Binary64
public import Certimesh.Parse.Words
public import Std.Data.HashMap

@[expose] public section

/-!
# STL (binary or ASCII) → `Mesh`

Trusted (see docs/proofs.md, "What is trusted"): this file is not proved.

* Binary when the file has at least 84 bytes and exactly `84 + 50 n` bytes, `n` being the
  facet count at byte 80; otherwise ASCII, which must start with `solid`.
* Binary coordinates are float32, taken exactly. ASCII coordinates are read like OBJ ones
  (nearest double). Facet normals are ignored (the corner order gives the orientation).
* STL has no shared vertices: corners with exactly the same coordinates become one vertex,
  numbered by first appearance. Faces are numbered by facet.
* ASCII keywords are matched without regard to case. Several `solid … endsolid` blocks may
  follow each other; a missing final `endsolid` is accepted. The name after `solid` (or
  `endsolid`) is the rest of its line, but stops at a `facet` or `endsolid` (`solid`), so that
  a file written on one line, or with CR-only line ends, still reads.
-/

namespace Certimesh.Parse

open Spec

local notation "ℕ" => Nat
local notation "ℤ" => Int
local notation "ℚ" => Rat

/-- A position as the bit patterns of its coordinates (equal exactly when the positions are:
`toBinary64` gives each value one pattern). -/
structure Key where
  x : UInt64
  y : UInt64
  z : UInt64
  deriving BEq, Hashable

/-- Corners welded by exact position. -/
structure Welder where
  index : Std.HashMap Key ℕ := {}
  coords : ByteArray := .empty
  count : ℕ := 0
  faces : Array Face := #[]

def Welder.vertex (w : Welder) (p : Point) : Welder × ℕ :=
  let k : Key := ⟨toBinary64 p.x, toBinary64 p.y, toBinary64 p.z⟩
  match w.index[k]? with
  | some i => (w, i)
  | none =>
    let i := w.count + 1
    ({ w with index := w.index.insert k i, coords := pushVertex w.coords k.x k.y k.z, count := i },
      i)

def Welder.facet (w : Welder) (p q r : Point) : Welder :=
  let (w, a) := w.vertex p
  let (w, b) := w.vertex q
  let (w, c) := w.vertex r
  { w with faces := w.faces.push ⟨a, b, c⟩ }

def Welder.mesh (w : Welder) : Check.CMesh := ⟨w.coords, w.faces.toList⟩

/-- The exact value of a little-endian float32, or an error if it is infinite or NaN. -/
def float32 (b : ByteArray) (o : ℕ) : Option ℚ :=
  let bits : ℕ := b[o]!.toNat + 256 * b[o + 1]!.toNat + 65536 * b[o + 2]!.toNat +
    16777216 * b[o + 3]!.toNat
  let e : ℕ := (bits / 2 ^ 23) % 256
  let m : ℕ := bits % 2 ^ 23
  if e = 255 then none
  else
    let v : ℚ := if e = 0 then (m : ℚ) * pow2 (-149) else ((m : ℚ) + 2 ^ 23) * pow2 ((e : ℤ) - 150)
    some (if bits ≥ 2 ^ 31 then -v else v)

def u32 (b : ByteArray) (o : ℕ) : ℕ :=
  b[o]!.toNat + 256 * b[o + 1]!.toNat + 65536 * b[o + 2]!.toNat + 16777216 * b[o + 3]!.toNat

def isBinaryStl (b : ByteArray) : Bool := b.size ≥ 84 && 84 + 50 * u32 b 80 == b.size

def parseBinaryStl (b : ByteArray) : Except String Check.CMesh := do
  let mut w : Welder := {}
  for k in [0:u32 b 80] do
    let o := 84 + 50 * k
    let pt (j : ℕ) : Except String Point := do
      let c (i : ℕ) := match float32 b (o + 12 * j + 4 * i) with
        | some v => .ok v
        | none => .error s!"facet {k + 1}: a coordinate is infinite or NaN"
      return ⟨← c 0, ← c 1, ← c 2⟩
    w := w.facet (← pt 1) (← pt 2) (← pt 3)
  return w.mesh

/-- Reading words of an ASCII STL file. -/
abbrev StlM := StateT Lookahead (Except String)

def word (i : ℕ) : StlM (Option (String × ℕ)) := modifyGet (·.get i)

/-- Word `i`, in lower case (`""` past the end). -/
def kw (i : ℕ) : StlM String := return ((← word i).map (·.1.toLower)).getD ""

def lineOf (i : ℕ) : StlM ℕ := return ((← word i).map (·.2)).getD 0

def expect (i : ℕ) (k : String) : StlM Unit := do
  match ← word i with
  | none => throw s!"end of file: expected {k}"
  | some (t, n) => if t.toLower == k then pure () else throw s!"line {n}: expected {k}, found {t}"

/-- Past the name after `solid` / `endsolid` at `i`: the rest of its line, up to a keyword
that starts the next part (so that a whole file on one line still reads). -/
def skipName (i : ℕ) (stop : String) : StlM ℕ := do
  let n ← lineOf i
  let mut j := i + 1
  while (← word j).any (·.2 == n) && (← kw j) != stop && (← kw j) != "endsolid" do j := j + 1
  return j

def asciiStl : StlM Check.CMesh := do
  let mut w : Welder := {}
  let mut i := 0
  while (← word i).isSome do
    expect i "solid"
    i ← skipName i "facet"
    let mut inSolid := true
    while inSolid && (← word i).isSome do
      modify (·.forgetBefore i)
      if (← kw i) == "endsolid" then
        i ← skipName i "solid"
        inSolid := false
      else
        expect i "facet"
        expect (i + 1) "normal"
        -- the three normal components are not read (some writers put nan there)
        i := i + 5
        expect i "outer"
        expect (i + 1) "loop"
        i := i + 2
        let mut pts : Array Point := #[]
        while (← kw i) == "vertex" do
          let n ← lineOf i
          let num (j : ℕ) : StlM ℚ := do
            match ← word j with
            | none => throw "end of file in a vertex"
            | some (t, n') =>
              if n' != n then throw s!"line {n}: a vertex needs 3 coordinates"
              else match parseDouble t with
                | .ok v => pure v
                | .error e => throw s!"line {n}: {e}"
          pts := pts.push ⟨← num (i + 1), ← num (i + 2), ← num (i + 3)⟩
          i := i + 4
        let line ← lineOf i
        expect i "endloop"
        if pts.size != 3 then throw s!"line {line}: facet with {pts.size} vertices"
        expect (i + 1) "endfacet"
        i := i + 2
        if h : pts.size = 3 then
          w := w.facet pts[0] pts[1] pts[2]
  return w.mesh

/-- Parse an STL file from its bytes. -/
def parseStl (b : ByteArray) : Except String Check.CMesh :=
  if isBinaryStl b then parseBinaryStl b
  else if !b.validateUTF8 then .error "not an STL file (neither binary nor ASCII)"
  else
    -- a UTF-8 byte-order mark is skipped
    let start := if b.size ≥ 3 && b[0]! == 0xEF && b[1]! == 0xBB && b[2]! == 0xBF then 3 else 0
    let words : Lookahead := { words := ⟨b, start, 1⟩ }
    match words.words.next.1 with
    | some (t, _) => if t.toLower == "solid" then (asciiStl.run' words) else
        .error "not an STL file (neither binary nor ASCII)"
    | none => .error "not an STL file (neither binary nor ASCII)"

end Certimesh.Parse
