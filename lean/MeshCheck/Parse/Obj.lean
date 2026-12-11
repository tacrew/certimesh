module

public import MeshCheck.Spec.Mesh
public import MeshCheck.Parse.Binary64

@[expose] public section

/-!
# OBJ subset → `Mesh`

Trusted (see TRUSTED_BASE.md): this file is not proved.

* `v x y z ...`: a vertex; the first three numbers are the coordinates, the rest are ignored.
* `f i j k`: a triangle. Each item may be `v`, `v/vt`, `v//vn` or `v/vt/vn`; only `v` is used.
  A negative `v` counts back from the last vertex read so far (`-1` = the last one); a result
  ≤ 0 is kept as 0, which check 1 reports as out of range.
* Everything after `#` is a comment. All other lines are ignored. A leading byte-order mark is
  skipped.
* Errors: a face with other than 3 items, a malformed number, a line continued with `\`.
-/

namespace MeshCheck.Parse

open Spec

local notation "ℕ" => Nat
local notation "ℤ" => Int
local notation "ℚ" => Rat

/-- The vertex number of one `f` item, given how many vertices have been read so far.
The number must be `-?[0-9]+`. -/
def faceIndex (nv : ℕ) (item : String) : Except String ℕ := do
  let v := (item.splitOn "/").headD ""
  let (neg, ds) := match v.toList with
    | '-' :: r => (true, r)
    | r => (false, r)
  if ds.isEmpty || !ds.all Char.isDigit then throw s!"bad face item: {item}"
  let i : ℕ := (String.ofList ds).toNat!
  if !neg then return i
  else return nv + 1 - i  -- natural subtraction: a result ≤ 0 becomes 0

structure State where
  vertices : Array Point := #[]
  faces : Array Face := #[]

def parseLine (st : State) (line : String) : Except String State := do
  let line := (line.splitOn "#").headD ""
  let toks := (line.split (fun c => c == ' ' || c == '\t' || c == '\r')).toList.map
    (·.toString) |>.filter (· ≠ "")
  match toks with
  | "v" :: rest =>
    if rest.any (·.endsWith "\\") then throw "line continuation (\\) is not supported"
    match rest with
    | x :: y :: z :: _ =>
      let p : Point := ⟨← parseDouble x, ← parseDouble y, ← parseDouble z⟩
      return { st with vertices := st.vertices.push p }
    | _ => throw "a vertex needs 3 coordinates"
  | "f" :: rest =>
    if rest.any (·.endsWith "\\") then throw "line continuation (\\) is not supported"
    match rest with
    | [i, j, k] =>
      let nv := st.vertices.size
      let f : Face := ⟨← faceIndex nv i, ← faceIndex nv j, ← faceIndex nv k⟩
      return { st with faces := st.faces.push f }
    | _ =>
      if rest.length > 3 then throw s!"face with {rest.length} vertices (only triangles are supported)"
      else throw s!"face with {rest.length} vertices"
  | _ => return st

/-- Parse a whole OBJ text. Errors carry the line number. -/
def parseObj (text : String) : Except String Mesh := do
  -- A UTF-8 byte-order mark would otherwise hide the first line's keyword.
  let text := if text.startsWith "\uFEFF" then (text.drop 1).toString else text
  let mut st : State := {}
  let mut n := 0
  for line in text.splitOn "\n" do
    n := n + 1
    match parseLine st line with
    | .ok st' => st := st'
    | .error e => throw s!"line {n}: {e}"
  return { vertices := st.vertices.toList, faces := st.faces.toList }

end MeshCheck.Parse
