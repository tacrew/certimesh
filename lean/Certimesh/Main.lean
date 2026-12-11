-- SPDX-License-Identifier: GPL-3.0-or-later
import Certimesh.Check.Tet
import Certimesh.Parse.Obj
import Certimesh.Parse.Msh
import Certimesh.Parse.Stl
import Certimesh.Parse.Ply

/-!
# CLI: `certimesh [--json] [--max-pairs N] model.obj|.stl|.ply` (surface) or `model.msh` (tetrahedra)

Exit code: 0 = OK, 1 = NG, 2 = the input could not be read.
The verdicts and lists come straight from `check` / `tetCheck` (proved); this file only formats
them. For tet meshes it also renames: vertex numbers to Gmsh node tags, tet numbers to element
tags, boundary face numbers to (element tag, face 1–4 of `Tet.faces`).
-/

open Certimesh Spec Check Parse

local notation "ℕ" => Nat
local notation "ℤ" => Int

/-! ## JSON

Written here rather than taken from `Lean.Data.Json`, which would link the whole Lean compiler
into the program. -/

inductive Json where
  | null
  | bool (b : Bool)
  | int (n : ℤ)
  | str (s : String)
  | arr (xs : Array Json)
  | obj (kvs : List (String × Json))

namespace Json

def escape (s : String) : String :=
  s.foldl (fun acc c => acc ++ match c with
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\r' => "\\r"
    | '\t' => "\\t"
    | c => if c.toNat < 0x20 then
        let h := Nat.toDigits 16 c.toNat
        "\\u" ++ String.ofList (List.replicate (4 - h.length) '0' ++ h)
      else c.toString) ""

def quote (s : String) : String := "\"" ++ escape s ++ "\""

def mkObj (kvs : List (String × Json)) : Json := .obj kvs

/-- Scalars and arrays of scalars on one line; objects and other arrays one item per line. -/
partial def render (indent : String) : Json → String
  | .null => "null"
  | .bool b => toString b
  | .int n => toString n
  | .str s => quote s
  | .arr xs =>
    if xs.isEmpty then "[]"
    else if xs.all fun x => match x with | .arr _ | .obj _ => false | _ => true then
      "[" ++ ", ".intercalate (xs.toList.map (render indent)) ++ "]"
    else
      let i := indent ++ "  "
      "[\n" ++ ",\n".intercalate (xs.toList.map fun x => i ++ render i x) ++ "\n" ++ indent ++ "]"
  | .obj kvs =>
    if kvs.isEmpty then "{}"
    else
      let i := indent ++ "  "
      "{\n" ++ ",\n".intercalate (kvs.map fun (k, v) => i ++ quote k ++ ": " ++ render i v) ++
        "\n" ++ indent ++ "}"

def pretty (j : Json) : String := render "" j

partial def compress : Json → String
  | .arr xs => "[" ++ ",".intercalate (xs.toList.map compress) ++ "]"
  | .obj kvs => "{" ++ ",".intercalate (kvs.map fun (k, v) => quote k ++ ":" ++ compress v) ++ "}"
  | j => render "" j

end Json

class ToJson (α : Type) where
  toJson : α → Json

export ToJson (toJson)

instance : ToJson Bool := ⟨.bool⟩
instance : ToJson ℕ := ⟨fun n => .int n⟩
instance : ToJson ℤ := ⟨.int⟩
instance : ToJson String := ⟨.str⟩
instance {α : Type} [ToJson α] : ToJson (List α) := ⟨fun xs => .arr (xs.map toJson).toArray⟩

def edgeJson (e : ℕ × ℕ) (faces : List ℕ) : Json :=
  Json.mkObj [("edge", toJson [e.1, e.2]), ("faces", toJson faces)]

/-- With `--max-pairs n`: `n` and whether pairs were left out. -/
abbrev Cap := Option (ℕ × Bool)

def reportJson (path : String) (m : CMesh) (r : Report) (cap : Cap := none) : Json :=
  Json.mkObj [
    ("file", toJson path),
    ("vertices", toJson m.n),
    ("faces", toJson m.faces.length),
    ("ok", toJson r.ok),
    ("checks", Json.mkObj [
      ("indices", Json.mkObj [("ok", toJson r.check1),
        ("out_of_range_faces", toJson r.outOfRange),
        ("repeated_index_faces", toJson r.repeatedIndex)]),
      ("degenerate", Json.mkObj [("ok", toJson r.check2),
        ("faces", toJson r.degenerate)]),
      ("edges", Json.mkObj [("ok", toJson r.check3),
        ("boundary", Json.arr (r.boundary.map fun x => edgeJson x.1 x.2).toArray),
        ("non_manifold", Json.arr (r.nonManifold.map fun x => edgeJson x.1 x.2).toArray)]),
      ("orientation", Json.mkObj [("ok", toJson r.check4),
        ("edges", Json.arr (r.misoriented.map fun x => edgeJson x.1 x.2).toArray)]),
      ("watertight", Json.mkObj [("ok", toJson r.check5)]),
      ("self_intersection", Json.mkObj ([("ok", toJson r.check6),
        ("pairs", toJson (r.selfIntersections.map fun d => [d.1, d.2]))] ++
        match cap with
        | some (_, more) => [("truncated", toJson more)]
        | none => [])),
      ("pinched_vertices", Json.mkObj [("ok", toJson r.check7),
        ("vertices", toJson r.pinched)]),
      ("outward", Json.mkObj [("ok", toJson r.check8),
        ("volume_sign", toJson r.volumeSign)])]),
    ("warnings", Json.mkObj [
      ("isolated_vertices", toJson r.isolated),
      ("no_faces", toJson m.faces.isEmpty)])]

def limit := 20

def showList {α : Type} (xs : List α) (f : α → String) : String :=
  let shown := ", ".intercalate (xs.take limit |>.map f)
  if xs.length > limit then s!"{shown}, … ({xs.length} in all)" else shown

def showEdge (e : ℕ × ℕ) (faces : List ℕ) : String := s!"{e.1}-{e.2} (faces {faces})"

def verdict (b : Bool) : String := if b then "OK" else "NG"

def volumeNote (sign : ℤ) (closed : Bool) : String :=
  let what := if sign < 0 then "inside out: the enclosed volume is negative (faces wound clockwise seen from outside)"
    else "encloses no volume (empty, flat or double-sided)"
  s!"       {what}{if closed then "" else "; the surface is not closed, so this is only indicative"}\n"

def reportText (path : String) (m : CMesh) (r : Report) (cap : Cap := none) : String := Id.run do
  let mut out := s!"{path}: {m.n} vertices, {m.faces.length} faces\n"
  out := out ++ s!"[{verdict r.check1}] 1. vertex numbers\n"
  unless r.outOfRange.isEmpty do
    out := out ++ s!"       out of range: faces {showList r.outOfRange toString}\n"
  unless r.repeatedIndex.isEmpty do
    out := out ++ s!"       repeated vertex: faces {showList r.repeatedIndex toString}\n"
  out := out ++ s!"[{verdict r.check2}] 2. no degenerate faces\n"
  unless r.degenerate.isEmpty do
    out := out ++ s!"       degenerate: faces {showList r.degenerate toString}\n"
  out := out ++ s!"[{verdict r.check3}] 3. every edge on exactly 2 faces\n"
  unless r.boundary.isEmpty do
    out := out ++ s!"       boundary edges (1 face): {showList r.boundary fun x => showEdge x.1 x.2}\n"
  unless r.nonManifold.isEmpty do
    out := out ++ s!"       non-manifold edges (3+ faces): {showList r.nonManifold fun x => showEdge x.1 x.2}\n"
  out := out ++ s!"[{verdict r.check4}] 4. consistent orientation\n"
  unless r.misoriented.isEmpty do
    out := out ++ s!"       directed edge walked by 2+ faces: {showList r.misoriented fun x => showEdge x.1 x.2}\n"
  out := out ++ s!"[{verdict r.check5}] 5. watertight\n"
  out := out ++ s!"[{verdict r.check6}] 6. no self-intersections\n"
  unless r.selfIntersections.isEmpty do
    out := out ++ s!"       intersecting faces: {showList r.selfIntersections fun d => s!"{d.1} and {d.2}"}\n"
  if let some (n, true) := cap then
    out := out ++ s!"       only the first {n} intersecting pairs were looked for; there are more\n"
  out := out ++ s!"[{verdict r.check7}] 7. no pinched vertices\n"
  unless r.pinched.isEmpty do
    out := out ++ s!"       vertices where the surface meets itself at a point: {showList r.pinched toString}\n"
  out := out ++ s!"[{verdict r.check8}] 8. faces point outward (positive enclosed volume)\n"
  unless r.check8 do
    out := out ++ volumeNote r.volumeSign r.check5
  unless r.isolated.isEmpty do
    out := out ++ s!"warning: isolated vertices: {showList r.isolated toString}\n"
  if m.faces.isEmpty then
    out := out ++ "warning: the mesh has no faces\n"
  out := out ++ s!"result: {verdict r.ok}\n"
  return out

/-! ## Tetrahedral meshes -/

/-- How to name things in a tet report. -/
structure Names where
  node : ℕ → ℕ
  tet : ℕ → ℕ
  /-- A boundary face (1-based surface face number) as `(element tag, face 1–4)`. -/
  bface : ℕ → ℕ × ℕ

def mkNames (msh : Msh) (origins : List (ℕ × ℕ)) : Names :=
  let o := origins.toArray
  let tag (a : Array ℕ) (i : ℕ) := if i = 0 then 0 else a.getD (i - 1) 0
  { node := tag msh.nodeTags
    tet := tag msh.tetTags
    bface := fun j => let (k, i) := if j = 0 then (0, 0) else o.getD (j - 1) (0, 0)
      (tag msh.tetTags k, i) }

def tripleList (x : ℕ × ℕ × ℕ) : List ℕ := [x.1, x.2.1, x.2.2]

def tetReportJson (path : String) (msh : Msh) (nm : Names) (r : TetReport) : Json :=
  let s := r.surface
  let tets (l : List ℕ) := toJson (l.map nm.tet)
  let faceTets (l : List ((ℕ × ℕ × ℕ) × List ℕ)) := Json.arr (l.map fun x => Json.mkObj [
    ("face", toJson ((tripleList x.1).map nm.node)), ("tets", tets x.2)]).toArray
  let bf (j : ℕ) := let (t, i) := nm.bface j; toJson [t, i]
  let edges (l : List ((ℕ × ℕ) × List ℕ)) := Json.arr (l.map fun x => Json.mkObj [
    ("edge", toJson [nm.node x.1.1, nm.node x.1.2]),
    ("faces", Json.arr (x.2.map bf).toArray)]).toArray
  Json.mkObj [
    ("file", toJson path),
    ("kind", toJson "tetrahedra"),
    ("nodes", toJson msh.mesh.vertices.length),
    ("tetrahedra", toJson msh.mesh.tets.length),
    ("ok", toJson r.ok),
    ("checks", Json.mkObj [
      ("indices", Json.mkObj [("ok", toJson r.check1),
        ("out_of_range_tets", tets r.outOfRange),
        ("repeated_node_tets", tets r.repeatedIndex)]),
      ("volume", Json.mkObj [("ok", toJson r.check2),
        ("flat_tets", tets r.flat), ("inverted_tets", tets r.inverted)]),
      ("faces", Json.mkObj [("ok", toJson r.check3),
        ("shared_by_3_or_more", faceTets r.nonConforming)]),
      ("orientation", Json.mkObj [("ok", toJson r.check4),
        ("same_side_faces", faceTets r.misoriented)]),
      ("boundary", Json.mkObj [("ok", toJson r.check5),
        ("faces", toJson r.boundary.length),
        ("degenerate_faces", Json.arr (s.degenerate.map bf).toArray),
        ("open_edges", edges s.boundary),
        ("non_manifold_edges", edges s.nonManifold),
        ("misoriented_edges", edges s.misoriented),
        ("self_intersections", Json.arr (s.selfIntersections.map fun d =>
          Json.arr #[bf d.1, bf d.2]).toArray),
        ("pinched_nodes", toJson (s.pinched.map nm.node)),
        ("volume_sign", toJson s.volumeSign)])]),
    ("warnings", Json.mkObj [
      ("unused_nodes", toJson (r.isolated.map nm.node)),
      ("no_tets", toJson msh.mesh.tets.isEmpty)])]

def tetReportText (path : String) (msh : Msh) (nm : Names) (r : TetReport) : String := Id.run do
  let s := r.surface
  let tets (l : List ℕ) := showList l fun k => toString (nm.tet k)
  let face (x : ℕ × ℕ × ℕ) := "-".intercalate ((tripleList x).map fun i => toString (nm.node i))
  let faceTets (x : (ℕ × ℕ × ℕ) × List ℕ) := s!"{face x.1} (tets {x.2.map nm.tet})"
  let bf (j : ℕ) := let (t, i) := nm.bface j; s!"tet {t} face {i}"
  let edge (e : ℕ × ℕ) (fs : List ℕ) :=
    s!"{nm.node e.1}-{nm.node e.2} ({", ".intercalate (fs.map bf)})"
  let mut out := s!"{path}: {msh.mesh.vertices.length} nodes, {msh.mesh.tets.length} tetrahedra
"
  out := out ++ s!"[{verdict r.check1}] T1. node numbers
"
  unless r.outOfRange.isEmpty do
    out := out ++ s!"       unknown node: tets {tets r.outOfRange}
"
  unless r.repeatedIndex.isEmpty do
    out := out ++ s!"       repeated node: tets {tets r.repeatedIndex}
"
  out := out ++ s!"[{verdict r.check2}] T2. positive volumes
"
  unless r.flat.isEmpty do
    out := out ++ s!"       flat (volume 0): tets {tets r.flat}
"
  unless r.inverted.isEmpty do
    out := out ++ s!"       inverted (volume < 0): tets {tets r.inverted}
"
  out := out ++ s!"[{verdict r.check3}] T3. no face shared by 3+ tets
"
  unless r.nonConforming.isEmpty do
    out := out ++ s!"       faces: {showList r.nonConforming faceTets}
"
  out := out ++ s!"[{verdict r.check4}] T4. tets on a common face lie on opposite sides
"
  unless r.misoriented.isEmpty do
    out := out ++ s!"       faces: {showList r.misoriented faceTets}
"
  out := out ++ s!"[{verdict r.check5}] T5. boundary surface ({r.boundary.length} faces) closed, consistent, outward, no self-intersections or pinched nodes
"
  unless s.degenerate.isEmpty do
    out := out ++ s!"       degenerate faces: {showList s.degenerate bf}
"
  unless s.boundary.isEmpty do
    out := out ++ s!"       open edges: {showList s.boundary fun x => edge x.1 x.2}
"
  unless s.nonManifold.isEmpty do
    out := out ++ s!"       non-manifold edges: {showList s.nonManifold fun x => edge x.1 x.2}
"
  unless s.misoriented.isEmpty do
    out := out ++ s!"       misoriented edges: {showList s.misoriented fun x => edge x.1 x.2}
"
  unless s.selfIntersections.isEmpty do
    out := out ++ s!"       intersecting faces: {showList s.selfIntersections fun d => s!"{bf d.1} and {bf d.2}"}
"
  unless s.pinched.isEmpty do
    out := out ++ s!"       pinched nodes: {showList s.pinched fun i => toString (nm.node i)}
"
  unless s.check8 do
    out := out ++ volumeNote s.volumeSign s.check5
  unless r.isolated.isEmpty do
    out := out ++ s!"warning: unused nodes: {showList r.isolated fun i => toString (nm.node i)}
"
  if msh.mesh.tets.isEmpty then
    out := out ++ "warning: the mesh has no tetrahedra
"
  out := out ++ s!"result: {verdict r.ok}
"
  return out

def usage : String := "usage: certimesh [--json] [--max-pairs N] model.obj|model.stl|model.ply|model.msh"

/-- `--max-pairs N` (`N ≥ 1`) taken out of the arguments; `none` if it is malformed. -/
def takeCap : List String → Option (Option ℕ × List String)
  | [] => some (none, [])
  | "--max-pairs" :: v :: rest =>
    match v.toNat? with
    | some n => if n = 0 then none else (takeCap rest).map fun (_, fs) => (some n, fs)
    | none => none
  | a :: rest => if a = "--max-pairs" then none else (takeCap rest).map fun (c, fs) => (c, a :: fs)

def main (args : List String) : IO UInt32 := do
  let (json, rest) := (args.contains "--json", args.filter (· != "--json"))
  let some (maxPairs, files) := takeCap rest | IO.eprintln usage; return 2
  let [path] := files | IO.eprintln usage; return 2
  let fail (msg : String) : IO UInt32 := do
    if json then IO.println (Json.mkObj [("file", toJson path), ("error", toJson msg)]).compress
    else IO.eprintln s!"{path}: error: {msg}"
    return 2
  let ext := path.toLower
  -- `m.check` is `check m.toMesh` and `m.checkCapped` is `checkCapped m.toMesh`
  -- (`CMesh.check_eq`, `CMesh.checkCapped_eq`)
  let surface (m : CMesh) : IO UInt32 := do
    let (r, cap) : Report × Cap := match maxPairs with
      | none => (m.check, none)
      | some n => let (r, more) := m.checkCapped n; (r, some (n, more))
    IO.print (if json then (reportJson path m r cap).pretty ++ "\n" else reportText path m r cap)
    return if r.ok then 0 else 1
  if ext.endsWith ".stl" then
    let bytes ← try IO.FS.readBinFile path catch e => return ← fail (toString e)
    return ← match parseStl bytes with
      | .error e => fail e
      | .ok m => surface m
  if ext.endsWith ".ply" then
    let bytes ← try IO.FS.readBinFile path catch e => return ← fail (toString e)
    return ← match parsePly bytes with
      | .error e => fail e
      | .ok m => surface m
  let text ← try IO.FS.readFile path catch e => return ← fail (toString e)
  if ext.endsWith ".msh" then
    match parseMsh text with
    | .error e => return ← fail e
    | .ok msh =>
      let (r, origins) := tetCheckFrom msh.mesh
      let nm := mkNames msh origins
      IO.print (if json then (tetReportJson path msh nm r).pretty ++ "\n"
        else tetReportText path msh nm r)
      return if r.ok then 0 else 1
  match parseObj text with
  | .error e => fail e
  | .ok m => surface m
