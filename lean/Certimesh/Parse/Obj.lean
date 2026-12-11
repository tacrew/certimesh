-- SPDX-License-Identifier: GPL-3.0-or-later
module

public import Certimesh.Spec.Mesh
public import Certimesh.Check.Compact
public import Certimesh.Parse.Binary64
public import Certimesh.Check.Par

@[expose] public section

/-!
# OBJ subset → `Mesh`

Trusted (see docs/proofs.md, "What is trusted"): this file is not proved.

* `v x y z ...`: a vertex; the first three numbers are the coordinates, the rest are ignored.
* `f i j k`: a triangle. Each item may be `v`, `v/vt`, `v//vn` or `v/vt/vn`; only `v` is used.
  A negative `v` counts back from the last vertex read so far (`-1` = the last one); a result
  ≤ 0 is kept as 0, which check 1 reports as out of range.
* Everything after `#` is a comment. All other lines are ignored. A leading byte-order mark is
  skipped.
* Errors: a face with other than 3 items, a malformed number, a line continued with `\`.
-/

namespace Certimesh.Parse

open Spec

local notation "ℕ" => Nat
local notation "ℤ" => Int
local notation "ℚ" => Rat

/-- One `f` item read as `(negative?, number)`. The number must be `-?[0-9]+`. -/
def faceItem (item : String) : Except String (Bool × ℕ) := do
  let v := (item.splitOn "/").headD ""
  let (neg, ds) := match v.toList with
    | '-' :: r => (true, r)
    | r => (false, r)
  if ds.isEmpty || !ds.all Char.isDigit then throw s!"bad face item: {item}"
  return (neg, (String.ofList ds).toNat!)

/-- The vertex number of a face item, given how many vertices have been read so far. -/
def faceIndex (nv : ℕ) : Bool × ℕ → ℕ
  | (false, i) => i
  | (true, i) => nv + 1 - i  -- natural subtraction: a result ≤ 0 becomes 0

/-- What one line says, read on its own (lines are read in parallel). -/
inductive Line where
  | vertex (x y z : UInt64)  -- binary64 bit patterns
  | face (i j k : Bool × ℕ)
  | other

def readLine (line : String) : Except String Line := do
  let line := (line.splitOn "#").headD ""
  let toks := (line.split (fun c => c == ' ' || c == '\t' || c == '\r')).toList.map
    (·.toString) |>.filter (· ≠ "")
  match toks with
  | "v" :: rest =>
    if rest.any (·.endsWith "\\") then throw "line continuation (\\) is not supported"
    match rest with
    | x :: y :: z :: _ =>
      return .vertex (toBinary64 (← parseDouble x)) (toBinary64 (← parseDouble y))
        (toBinary64 (← parseDouble z))
    | _ => throw "a vertex needs 3 coordinates"
  | "f" :: rest =>
    if rest.any (·.endsWith "\\") then throw "line continuation (\\) is not supported"
    match rest with
    | [i, j, k] => return .face (← faceItem i) (← faceItem j) (← faceItem k)
    | _ =>
      if rest.length > 3 then throw s!"face with {rest.length} vertices (only triangles are supported)"
      else throw s!"face with {rest.length} vertices"
  | _ => return .other

/-- Parse a whole OBJ text. Errors carry the line number (the first bad line's). -/
def parseObj (text : String) : Except String Check.CMesh := do
  -- A UTF-8 byte-order mark would otherwise hide the first line's keyword.
  let text := if text.startsWith "\uFEFF" then (text.drop 1).toString else text
  let mut coords : ByteArray := .empty
  let mut nv := 0
  let mut faces : Array Face := #[]
  let mut n := 0
  for l in Check.parMap readLine (text.splitOn "\n") do
    n := n + 1
    match l with
    | .ok (.vertex x y z) => coords := pushVertex coords x y z; nv := nv + 1
    | .ok (.face i j k) =>
      faces := faces.push ⟨faceIndex nv i, faceIndex nv j, faceIndex nv k⟩
    | .ok .other => pure ()
    | .error e => throw s!"line {n}: {e}"
  return ⟨coords, faces.toList⟩

end Certimesh.Parse
