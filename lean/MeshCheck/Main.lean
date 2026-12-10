import MeshCheck.Check.Check
import MeshCheck.Parse.Obj
import Lean.Data.Json

/-!
# CLI: `lake exe meshcheck [--json] model.obj`

Exit code: 0 = OK, 1 = NG, 2 = the input could not be read.
The verdicts and lists come straight from `check` (proved); this file only formats them.
-/

open MeshCheck Spec Check Parse Lean

def edgeJson (e : ℕ × ℕ) (faces : List ℕ) : Json :=
  Json.mkObj [("edge", toJson [e.1, e.2]), ("faces", toJson faces)]

def reportJson (path : String) (m : Mesh) (r : Report) : Json :=
  Json.mkObj [
    ("file", toJson path),
    ("vertices", toJson m.vertices.length),
    ("faces", toJson m.faces.length),
    ("ok", toJson r.ok),
    ("checks", Json.mkObj [
      ("indices", Json.mkObj [("ok", toJson r.check1),
        ("out_of_range_faces", toJson r.outOfRange),
        ("repeated_index_faces", toJson r.repeatedIndex)]),
      ("degenerate", Json.mkObj [("ok", toJson r.check2),
        ("faces", toJson r.degenerate)]),
      ("edges", Json.mkObj [("ok", toJson r.check3),
        ("boundary", Json.arr (r.boundary.map fun x => edgeJson (sorted x.1) x.2).toArray),
        ("non_manifold", Json.arr (r.nonManifold.map fun x => edgeJson (sorted x.1) x.2).toArray)]),
      ("orientation", Json.mkObj [("ok", toJson r.check4),
        ("edges", Json.arr (r.misoriented.map fun x => edgeJson x.1 x.2).toArray)]),
      ("watertight", Json.mkObj [("ok", toJson r.check5)]),
      ("self_intersection", Json.mkObj [("ok", toJson r.check6),
        ("pairs", toJson (r.selfIntersections.map fun d => [d.1, d.2]))])]),
    ("warnings", Json.mkObj [
      ("isolated_vertices", toJson r.isolated),
      ("no_faces", toJson m.faces.isEmpty)])]

def limit := 20

def showList {α : Type} (xs : List α) (f : α → String) : String :=
  let shown := ", ".intercalate (xs.take limit |>.map f)
  if xs.length > limit then s!"{shown}, … ({xs.length} in all)" else shown

def showEdge (e : ℕ × ℕ) (faces : List ℕ) : String := s!"{e.1}-{e.2} (faces {faces})"

def verdict (b : Bool) : String := if b then "OK" else "NG"

def reportText (path : String) (m : Mesh) (r : Report) : String := Id.run do
  let mut out := s!"{path}: {m.vertices.length} vertices, {m.faces.length} faces\n"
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
    out := out ++ s!"       boundary edges (1 face): {showList r.boundary fun x => showEdge (sorted x.1) x.2}\n"
  unless r.nonManifold.isEmpty do
    out := out ++ s!"       non-manifold edges (3+ faces): {showList r.nonManifold fun x => showEdge (sorted x.1) x.2}\n"
  out := out ++ s!"[{verdict r.check4}] 4. consistent orientation\n"
  unless r.misoriented.isEmpty do
    out := out ++ s!"       directed edge walked by 2+ faces: {showList r.misoriented fun x => showEdge x.1 x.2}\n"
  out := out ++ s!"[{verdict r.check5}] 5. watertight\n"
  out := out ++ s!"[{verdict r.check6}] 6. no self-intersections\n"
  unless r.selfIntersections.isEmpty do
    out := out ++ s!"       intersecting faces: {showList r.selfIntersections fun d => s!"{d.1} and {d.2}"}\n"
  unless r.isolated.isEmpty do
    out := out ++ s!"warning: isolated vertices: {showList r.isolated toString}\n"
  if m.faces.isEmpty then
    out := out ++ "warning: the mesh has no faces\n"
  out := out ++ s!"result: {verdict r.ok}\n"
  return out

def usage : String := "usage: meshcheck [--json] model.obj"

def main (args : List String) : IO UInt32 := do
  let (json, files) := (args.contains "--json", args.filter (· != "--json"))
  let [path] := files | IO.eprintln usage; return 2
  let fail (msg : String) : IO UInt32 := do
    if json then IO.println (Json.mkObj [("file", toJson path), ("error", toJson msg)]).compress
    else IO.eprintln s!"{path}: error: {msg}"
    return 2
  let text ← try IO.FS.readFile path catch e => return ← fail (toString e)
  match parseObj text with
  | .error e => fail e
  | .ok m =>
    let r := check m
    IO.print (if json then (reportJson path m r).pretty ++ "\n" else reportText path m r)
    return if r.ok then 0 else 1
