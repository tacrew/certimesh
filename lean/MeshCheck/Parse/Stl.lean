module

public import MeshCheck.Spec.Mesh
public import MeshCheck.Parse.Binary64
public import Std.Data.HashMap

@[expose] public section

/-!
# STL (binary or ASCII) → `Mesh`

Trusted (see TRUSTED_BASE.md): this file is not proved.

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

namespace MeshCheck.Parse

open Spec

local notation "ℕ" => Nat
local notation "ℤ" => Int
local notation "ℚ" => Rat

instance : Hashable ℚ where
  hash q := mixHash (hash q.num) (hash q.den)

instance : Hashable Point where
  hash p := mixHash (hash p.x) (mixHash (hash p.y) (hash p.z))

/-- Corners welded by exact position. -/
structure Welder where
  index : Std.HashMap Point ℕ := {}
  vertices : Array Point := #[]
  faces : Array Face := #[]

def Welder.vertex (w : Welder) (p : Point) : Welder × ℕ :=
  match w.index[p]? with
  | some i => (w, i)
  | none =>
    let i := w.vertices.size + 1
    ({ w with index := w.index.insert p i, vertices := w.vertices.push p }, i)

def Welder.facet (w : Welder) (p q r : Point) : Welder :=
  let (w, a) := w.vertex p
  let (w, b) := w.vertex q
  let (w, c) := w.vertex r
  { w with faces := w.faces.push ⟨a, b, c⟩ }

def Welder.mesh (w : Welder) : Mesh := ⟨w.vertices.toList, w.faces.toList⟩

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

def parseBinaryStl (b : ByteArray) : Except String Mesh := do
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

/-- Tokens with their line numbers. -/
def stlTokens (text : String) : Array (String × ℕ) := Id.run do
  let mut out := #[]
  let mut n := 0
  for line in text.splitOn "\n" do
    n := n + 1
    for t in (line.split (fun c => c == ' ' || c == '\t' || c == '\r')).toList do
      if !t.isEmpty then out := out.push (t.toString, n)
  return out

def parseAsciiStl (text : String) : Except String Mesh := do
  let toks := stlTokens text
  let at? (i : ℕ) : Option (String × ℕ) := toks[i]?
  let kw (i : ℕ) : String := (at? i).map (·.1.toLower) |>.getD ""
  let expect (i : ℕ) (k : String) : Except String Unit :=
    match at? i with
    | none => .error s!"end of file: expected {k}"
    | some (t, n) => if t.toLower == k then .ok () else .error s!"line {n}: expected {k}, found {t}"
  -- the name after `solid` / `endsolid`: the rest of its line, up to a keyword that starts
  -- the next part (so that a whole file on one line still reads)
  let skipName (i : ℕ) (stop : String) : ℕ := Id.run do
    let n := (at? i).map (·.2) |>.getD 0
    let mut j := i + 1
    while j < toks.size && toks[j]!.2 == n && kw j != stop && kw j != "endsolid" do j := j + 1
    return j
  let mut w : Welder := {}
  let mut i := 0
  while i < toks.size do
    expect i "solid"
    i := skipName i "facet"
    let mut inSolid := true
    while inSolid && i < toks.size do
      if kw i == "endsolid" then
        i := skipName i "solid"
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
        while kw i == "vertex" do
          let n := (at? i).map (·.2) |>.getD 0
          let num (j : ℕ) : Except String ℚ := match at? j with
            | none => .error "end of file in a vertex"
            | some (t, n') => if n' != n then .error s!"line {n}: a vertex needs 3 coordinates"
              else match parseDouble t with
                | .ok v => .ok v
                | .error e => .error s!"line {n}: {e}"
          pts := pts.push ⟨← num (i + 1), ← num (i + 2), ← num (i + 3)⟩
          i := i + 4
        let line := (at? i).map (·.2) |>.getD 0
        expect i "endloop"
        if pts.size != 3 then throw s!"line {line}: facet with {pts.size} vertices"
        expect (i + 1) "endfacet"
        i := i + 2
        if h : pts.size = 3 then
          w := w.facet pts[0] pts[1] pts[2]
  return w.mesh

/-- Parse an STL file from its bytes. -/
def parseStl (b : ByteArray) : Except String Mesh :=
  if isBinaryStl b then parseBinaryStl b
  else match String.fromUTF8? b with
    | none => .error "not an STL file (neither binary nor ASCII)"
    | some text =>
      let text := if text.startsWith "﻿" then (text.drop 1).toString else text
      if ((stlTokens text)[0]?.map (·.1.toLower)) != some "solid" then
        .error "not an STL file (neither binary nor ASCII)"
      else parseAsciiStl text

end MeshCheck.Parse
