module

public import MeshCheck.Spec.Mesh
public import MeshCheck.Parse.Binary64

@[expose] public section

/-!
# PLY (ASCII or binary) → `Mesh`

Trusted (see TRUSTED_BASE.md): this file is not proved. `rust/core/src/ply.rs` reads the same
way, with the same messages.

* The header: a `ply` line, `format ascii|binary_little_endian|binary_big_endian 1.0`,
  `element NAME COUNT` lines each followed by its `property TYPE NAME` and
  `property list COUNTTYPE ITEMTYPE NAME` lines, `comment` and `obj_info` lines (ignored),
  and `end_header`. Lines end with LF or CR LF. Types: `char uchar short ushort int uint float
  double` and `int8 uint8 int16 uint16 int32 uint32 float32 float64`.
* The `vertex` element must have scalar properties `x`, `y`, `z`; the vertices are numbered by
  record. Binary coordinates are taken exactly (float32, float64, any integer type); an
  infinite or NaN one is an error. ASCII coordinates are read like OBJ ones (nearest double,
  whatever the declared type).
* The `face` element, if any, must have a list of integers `vertex_indices` (or
  `vertex_index`), 0-based; each face must list 3. A negative index becomes vertex number 0,
  which check 1 reports as out of range.
* Only what is used is read: other properties, and other elements, are skipped (an ASCII token
  of theirs is not parsed, so `nan` in a normal is fine); their lists' lengths are read. Data
  after the last element is an error.
-/

namespace MeshCheck.Parse

open Spec

local notation "ℕ" => Nat
local notation "ℤ" => Int
local notation "ℚ" => Rat

inductive PlyType where
  | i8 | u8 | i16 | u16 | i32 | u32 | f32 | f64
  deriving BEq, Inhabited

def PlyType.ofName? : String → Option PlyType
  | "char" | "int8" => some .i8
  | "uchar" | "uint8" => some .u8
  | "short" | "int16" => some .i16
  | "ushort" | "uint16" => some .u16
  | "int" | "int32" => some .i32
  | "uint" | "uint32" => some .u32
  | "float" | "float32" => some .f32
  | "double" | "float64" => some .f64
  | _ => none

def PlyType.size : PlyType → ℕ
  | .i8 | .u8 => 1
  | .i16 | .u16 => 2
  | .i32 | .u32 | .f32 => 4
  | .f64 => 8

def PlyType.isInt (t : PlyType) : Bool := !(t == .f32 || t == .f64)

inductive PlyProp where
  | scalar (t : PlyType) (name : String)
  | list (count item : PlyType) (name : String)
  deriving Inhabited

def PlyProp.name : PlyProp → String
  | .scalar _ n | .list _ _ n => n

structure PlyElement where
  name : String
  count : ℕ
  props : Array PlyProp
  deriving Inhabited

inductive PlyFormat where
  | ascii | little | big
  deriving BEq

/-- The value of `bits` (`size t` bytes) as type `t`, exactly; `none` if infinite or NaN. -/
def PlyType.decode (t : PlyType) (bits : ℕ) : Option ℚ :=
  let signed (n : ℕ) : ℚ := if bits ≥ 2 ^ (n - 1) then ((bits : ℤ) - 2 ^ n : ℤ) else (bits : ℚ)
  match t with
  | .i8 => some (signed 8)
  | .i16 => some (signed 16)
  | .i32 => some (signed 32)
  | .u8 | .u16 | .u32 => some (bits : ℚ)
  | .f32 =>
    let e : ℕ := (bits / 2 ^ 23) % 256
    let m : ℕ := bits % 2 ^ 23
    if e = 255 then none
    else
      let v : ℚ := if e = 0 then (m : ℚ) * pow2 (-149)
        else ((m : ℚ) + 2 ^ 23) * pow2 ((e : ℤ) - 150)
      some (if bits ≥ 2 ^ 31 then -v else v)
  | .f64 =>
    let e : ℕ := (bits / 2 ^ 52) % 2048
    let m : ℕ := bits % 2 ^ 52
    if e = 2047 then none
    else
      let v : ℚ := if e = 0 then (m : ℚ) * pow2 (-1074)
        else ((m : ℚ) + 2 ^ 52) * pow2 ((e : ℤ) - 1075)
      some (if bits ≥ 2 ^ 63 then -v else v)

/-- The header's lines (CR before LF dropped), with where the data starts. -/
def plyHeaderLines (b : ByteArray) : Except String (Array String × ℕ) := do
  let mut lines : Array String := #[]
  let mut start := 0
  for i in [0:b.size] do
    if b[i]! == 10 then
      let stop := if i > start && b[i - 1]! == 13 then i - 1 else i
      let some line := String.fromUTF8? (b.extract start stop)
        | throw s!"PLY header line {lines.size + 1}: not text"
      lines := lines.push line
      start := i + 1
      if lines.size == 1 && line != "ply" then throw "not a PLY file (no 'ply' line)"
      if line == "end_header" then return (lines, start)
  if lines.isEmpty then throw "not a PLY file (no 'ply' line)"
  throw "PLY header: no end_header"

def plyWords (line : String) : List String :=
  (line.split (fun c => c == ' ' || c == '\t')).toList.map (·.toString) |>.filter (· ≠ "")

/-- The format and the elements. -/
def parsePlyHeader (lines : Array String) : Except String (PlyFormat × Array PlyElement) := do
  let mut format : Option PlyFormat := none
  let mut elems : Array PlyElement := #[]
  for n in [1:lines.size - 1] do
    let at_ (msg : String) : String := s!"PLY header line {n + 1}: {msg}"
    match plyWords lines[n]! with
    | [] => pure ()
    | "comment" :: _ | "obj_info" :: _ => pure ()
    | ["format", f, "1.0"] =>
      match f with
      | "ascii" => format := some .ascii
      | "binary_little_endian" => format := some .little
      | "binary_big_endian" => format := some .big
      | _ => throw (at_ s!"unsupported format: {f}")
    | "format" :: _ => throw (at_ "unsupported format line")
    | ["element", name, c] =>
      if c.isEmpty || !c.all Char.isDigit then throw (at_ "bad element line")
      elems := elems.push ⟨name, c.toNat!, #[]⟩
    | "element" :: _ => throw (at_ "bad element line")
    | "property" :: rest =>
      let ty (t : String) : Except String PlyType :=
        match PlyType.ofName? t with
        | some x => .ok x
        | none => .error (at_ s!"unknown type: {t}")
      let p ← match rest with
        | ["list", c, i, name] =>
          let c ← ty c
          unless c.isInt do throw (at_ "a list length must have an integer type")
          pure (PlyProp.list c (← ty i) name)
        | [t, name] => pure (PlyProp.scalar (← ty t) name)
        | _ => throw (at_ "bad property line")
      if elems.isEmpty then throw (at_ "property before any element")
      elems := elems.modify (elems.size - 1) fun e => { e with props := e.props.push p }
    | w :: _ => throw (at_ s!"unknown keyword: {w}")
  let some f := format | throw "PLY header: no format line"
  return (f, elems)

/-- What a property is for: a coordinate (0, 1, 2), the face's vertex list, or nothing. -/
inductive PlyUse where
  | coord (i : Fin 3)
  | corners
  | skip
  deriving Inhabited

/-- The uses of an element's properties. -/
def plyUses (e : PlyElement) : Except String (Array PlyUse) := do
  if e.name == "vertex" then
    let names := e.props.filterMap fun
      | .scalar _ n => some n
      | .list .. => none
    unless names.contains "x" && names.contains "y" && names.contains "z" do
      throw "PLY: the vertex element has no x, y and z"
    let mut seen : Array String := #[]
    let mut out := #[]
    for p in e.props do
      match p with
      | .scalar _ n =>
        let first := !seen.contains n
        seen := seen.push n
        out := out.push (if first && n == "x" then .coord 0 else if first && n == "y" then .coord 1
          else if first && n == "z" then .coord 2 else .skip)
      | .list .. => out := out.push .skip
    return out
  if e.name == "face" then
    let isCorners (p : PlyProp) : Bool := match p with
      | .list _ _ n => n == "vertex_indices" || n == "vertex_index"
      | .scalar .. => false
    let some k := e.props.findIdx? isCorners
      | throw "PLY: the face element has no vertex_indices list"
    match e.props[k]! with
    | .list c i _ =>
      unless c.isInt && i.isInt do throw "PLY: vertex_indices is not a list of integers"
    | .scalar .. => pure ()
    return (List.range e.props.size).toArray.map fun j => if j == k then .corners else .skip
  return e.props.map fun _ => .skip

/-- Reads values one at a time from the data. -/
structure PlyReader where
  bytes : ByteArray
  format : PlyFormat
  /-- binary: the byte offset -/
  pos : ℕ
  /-- ASCII: the tokens, and the next one's index -/
  toks : Array String
  tok : ℕ

def PlyReader.atEnd (r : PlyReader) : Bool :=
  if r.format == .ascii then r.tok ≥ r.toks.size else r.pos ≥ r.bytes.size

/-- A binary value of type `t`, exactly, or `none` at the end of the data. -/
def PlyReader.scalar (r : PlyReader) (t : PlyType) : Except String (Option (ℚ × PlyReader)) := do
  let n := t.size
  if r.pos + n > r.bytes.size then return none
  let byte (i : ℕ) : ℕ := r.bytes[r.pos + i]!.toNat
  let bits := (List.range n).foldl (fun acc i =>
    acc + byte i * 256 ^ (if r.format == .little then i else n - 1 - i)) 0
  let some q := t.decode bits | throw "infinite or NaN"
  return some (q, { r with pos := r.pos + n })

/-- An integer of type `t`, or `none` at the end of the data. -/
def PlyReader.int (r : PlyReader) (t : PlyType) : Except String (Option (ℤ × PlyReader)) := do
  if r.format == .ascii then
    let some s := r.toks[r.tok]? | return none
    let (neg, ds) := match s.toList with
      | '-' :: d => (true, d)
      | '+' :: d => (false, d)
      | d => (false, d)
    if ds.isEmpty || !ds.all Char.isDigit then throw s!"not an integer: {s}"
    let v : ℤ := (String.ofList ds).toNat!
    return some (if neg then -v else v, { r with tok := r.tok + 1 })
  match ← r.scalar t with
  | none => return none
  | some (q, r') =>
    -- `t` is an integer type, so `q` is an integer
    return some (q.num, r')

/-- A coordinate of type `t` (exact in binary, nearest double in ASCII), or `none` at the end. -/
def PlyReader.coord (r : PlyReader) (t : PlyType) : Except String (Option (ℚ × PlyReader)) := do
  if r.format == .ascii then
    let some s := r.toks[r.tok]? | return none
    return some (← parseDouble s, { r with tok := r.tok + 1 })
  match ← r.scalar t with
  | none => return none
  | some (q, r') => return some (q, r')

/-- Past a value of type `t` without reading it, or `none` at the end. -/
def PlyReader.skip (r : PlyReader) (t : PlyType) : Option PlyReader :=
  if r.format == .ascii then
    if r.tok < r.toks.size then some { r with tok := r.tok + 1 } else none
  else if r.pos + t.size ≤ r.bytes.size then some { r with pos := r.pos + t.size } else none

def parsePly (b : ByteArray) : Except String Mesh := do
  let (lines, start) ← plyHeaderLines b
  let (format, elems) ← parsePlyHeader lines
  unless elems.any (·.name == "vertex") do throw "PLY: no vertex element"
  let toks ← if format == .ascii then
      match String.fromUTF8? (b.extract start b.size) with
      | some t => pure (t.split (fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r')
          |>.toList.map (·.toString) |>.filter (· ≠ "") |>.toArray)
      | none => throw "PLY: the data is not text"
    else pure #[]
  let mut r : PlyReader := ⟨b, format, start, toks, 0⟩
  let mut vertices : Array Point := #[]
  let mut faces : Array Face := #[]
  let mut seenVertex := false
  let mut seenFace := false
  for e in elems do
    -- only the first `vertex` and `face` elements are read; others are skipped
    let uses ← if (e.name == "vertex" && !seenVertex) || (e.name == "face" && !seenFace)
      then plyUses e else pure (e.props.map fun _ => PlyUse.skip)
    let reading := (e.name == "vertex" && !seenVertex) || (e.name == "face" && !seenFace)
    if e.name == "vertex" then seenVertex := true
    if e.name == "face" then seenFace := true
    for k in [0:e.count] do
      let at_ (msg : String) : String := s!"PLY: {e.name} {k + 1}: {msg}"
      let eod : String := s!"PLY: end of data in {e.name} {k + 1}"
      let mut xyz : Array ℚ := #[0, 0, 0]
      let mut corners : Array ℤ := #[]
      for j in [0:e.props.size] do
        match e.props[j]!, uses[j]! with
        | .scalar t _, .coord i =>
          match ← (r.coord t).mapError at_ with
          | none => throw eod
          | some (q, r') => xyz := xyz.set! i q; r := r'
        | .scalar t _, _ =>
          match r.skip t with
          | none => throw eod
          | some r' => r := r'
        | .list c i _, use =>
          let some (n, r') ← (r.int c).mapError at_ | throw eod
          r := r'
          if n < 0 then throw (at_ "negative list length")
          match use with
          | .corners =>
            for _ in [0:n.toNat] do
              let some (v, r') ← (r.int i).mapError at_ | throw eod
              corners := corners.push v
              r := r'
          | _ =>
            for _ in [0:n.toNat] do
              let some r' := r.skip i | throw eod
              r := r'
      if reading && e.name == "vertex" then
        vertices := vertices.push ⟨xyz[0]!, xyz[1]!, xyz[2]!⟩
      if reading && e.name == "face" then
        if corners.size != 3 then
          throw (at_ (s!"{corners.size} vertices" ++
            if corners.size > 3 then " (only triangles are supported)" else ""))
        let num (v : ℤ) : ℕ := if v < 0 then 0 else v.toNat + 1
        faces := faces.push ⟨num corners[0]!, num corners[1]!, num corners[2]!⟩
  if format == .ascii then
    if r.tok < r.toks.size then throw "PLY: data after the last element"
  else if r.pos < b.size then
    throw s!"PLY: {b.size - r.pos} bytes after the last element"
  return ⟨vertices.toList, faces.toList⟩

end MeshCheck.Parse
