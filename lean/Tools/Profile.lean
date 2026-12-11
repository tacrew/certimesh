-- SPDX-License-Identifier: GPL-3.0-or-later
import Certimesh.Check.Check
import Certimesh.Parse.Obj
import Certimesh.Parse.Stl
import Certimesh.Parse.Ply
import Certimesh.Parse.Words
open Certimesh Spec Check Parse

/-!
`lake exe profile model.(obj|stl|ply) STAGE…`: time each stage and the memory it takes, one at a
time after parsing (each stage's result is dropped before the next). `mb` is the stage's own
peak above what was resident when it started (the peak is reset through `/proc/self/clear_refs`,
Linux only). Stages: checks12 und dir scale good tree si pinched vol check.
-/

def kb (key : String) : IO Nat := do
  let status ← IO.FS.readFile "/proc/self/status"
  let line := (status.splitOn "\n").find? (·.startsWith key) |>.getD ""
  return ((line.drop key.length).trimAscii.toString.takeWhile Char.isDigit).toNat!

/-- Time one stage; `force` makes sure the result is computed. -/
@[noinline] def stage {α : Type} (name : String) (f : Unit → α) (force : α → Nat) : IO Unit := do
  IO.FS.writeFile "/proc/self/clear_refs" "5"
  let before ← kb "VmRSS:"
  let t0 ← IO.monoMsNow
  let n := force (f ())
  let t1 ← IO.monoMsNow
  let hwm ← kb "VmHWM:"
  IO.println s!"{name}: {t1 - t0} ms ({n}), peak +{(hwm - before) / 1024} MB, resident {before / 1024} MB"

def load (path : String) : IO CMesh := do
  let r : Except String CMesh ←
    if path.endsWith ".stl" then pure (parseStl (← IO.FS.readBinFile path))
    else if path.endsWith ".ply" then pure (parsePly (← IO.FS.readBinFile path))
    else pure (parseObj (← IO.FS.readFile path))
  match r with
  | .ok m => return m
  | .error e => throw (IO.userError e)

/-- Time reading the words of a text file, and also each as a double. -/
def wordsOnly (path : String) : IO Unit := do
  let b ← IO.FS.readBinFile path
  for dbl in [false, true] do
    let t0 ← IO.monoMsNow
    let mut w : Words := ⟨b, 0, 1⟩
    let mut n := 0
    let mut ok := 0
    repeat
      match w.next with
      | (none, _) => break
      | (some (t, _), w') =>
        w := w'
        n := n + 1
        if dbl then if let .ok _ := parseDouble t then ok := ok + 1
    IO.println s!"words{if dbl then " + parseDouble" else ""}: {(← IO.monoMsNow) - t0} ms, {n} words, {ok} numbers"

/-- How the candidate pairs of the first `lim` faces are settled. -/
def pairStats (s : Mesh) (lim : Nat) : IO Unit := do
  let cs := coarseShift s
  let gs := goodFaces s
  let t := Tree.build (gs.map fun g => (g.coarseBox cs, g))
  let mut st : Std.HashMap String Nat := {}
  let t0 ← IO.monoMsNow
  for g₁ in gs.take lim do
    for g₂ in t.queryOnto (g₁.coarseBox cs) [] do
      if g₁.k < g₂.k then
        let shared := [g₁.f.a, g₁.f.b, g₁.f.c].countP (hasCorner g₂.f)
        let key := if sideMeets g₁ g₂ then "sideMeets" else
          match g₁.ints, g₂.ints with
          | some (p, q, r), some (a, b, c) =>
            let ok (y : IPoint) (c₀ : Int) (z : IPoint) (i : Nat) : Bool :=
              if hasCorner g₂.f i then idot y z + c₀ ≤ 0 else idot y z + c₀ < 0
            let okAll (y : IPoint) : Bool := let c₀ := offsetOn a b c y
              ok y c₀ p g₁.f.a && ok y c₀ q g₁.f.b && ok y c₀ r g₁.f.c
            let ls := [("normal2", if planeApart g₁ g₂ then [⟨0, 0, 0⟩] else []), ("pairDirs", pairDirs p q r g₁.f a b c g₂.f),
              ("side2", sideNormals a b c), ("side1", sideNormals p q r), ("edge", edgeDirs p q r a b c)]
            match ls.find? (fun l => if l.1 == "normal2" then !l.2.isEmpty else l.2.any okAll) with
            | some l => l.1
            | none => if intersects g₁ g₂ then "lp-meets" else "lp-apart"
          | _, _ => "no ints"
        let key := s!"shared {shared}: {key}"
        st := st.insert key (st.getD key 0 + 1)
  IO.println s!"{(← IO.monoMsNow) - t0} ms"
  for (k, v) in st.toList.mergeSort (fun a b => a.1 ≤ b.1) do IO.println s!"{k}: {v}"

def undirected (n : Nat) (m : Spec.Mesh) :=
  let a := sortedSides n m edgeKeys
  (sidesWhere n m a (· == 1), sidesWhere n m a (3 ≤ ·))

def directed (n : Nat) (m : Spec.Mesh) :=
  sidesWhere n m (sortedSides n m Spec.Face.directedEdges) (2 ≤ ·)

def main (args : List String) : IO Unit := do
  if args.contains "--words" then return ← wordsOnly args[0]!
  let base ← kb "VmRSS:"
  let t0 ← IO.monoMsNow
  let c ← load args[0]!
  IO.println s!"parse: {(← IO.monoMsNow) - t0} ms, {c.n} vertices, {c.faces.length} faces, mesh {((← kb "VmRSS:") - base) / 1024} MB"
  -- the program's own path, on the compact mesh
  if args.drop 1 == ["ccheck"] then
    return ← stage "ccheck" (fun _ => c.check) fun r => r.selfIntersections.length
  if args.drop 1 == ["cscale"] then
    return ← stage "cscale" (fun _ => c.intScale) fun q => q.num.natAbs.log2
  if args.drop 1 == ["cscaled"] then
    return ← stage "cscaled" (fun _ => c.scaled 1) fun m => m.vertices.length
  if args.drop 1 == ["csi"] then
    return ← stage "csi" (fun _ => selfIntersectionsOf (c.scaled c.intScale)) List.length
  -- the stages below run on the points made all at once
  let m := c.toMesh
  let n := m.vertices.length
  let s := scaleMesh (intScale m) m
  if args.contains "--pairs" then return ← pairStats s 100000
  for st in args.drop 1 do
    match st with
    | "checks12" => stage st (fun _ => let vs := m.vertices.toArray
        (facesWhere m fun f => !allInRange n f) ++
        (facesWhere m fun f => indexValid n f && degenerate (vertexAt vs) f)) List.length
    | "und" => stage st (fun _ => undirected n m) fun x => x.1.length + x.2.length
    | "dir" => stage st (fun _ => directed n m) List.length
    | "scale" => stage st (fun _ => scaleMesh (intScale m) m) (fun m => m.vertices.length)
    | "good" => stage st (fun _ => goodFaces s) List.length
    | "tree" => stage st (fun _ => let cs := coarseShift s
        Tree.build ((goodFaces s).map fun g => (g.coarseBox cs, g))) (fun t => t.items.length)
    | "boxes" => stage st (fun _ => let cs := coarseShift s
        (goodFaces s).map fun g => (g.coarseBox cs, g)) List.length
    | "query" => stage st (fun _ => let cs := coarseShift s
        let gs := goodFaces s
        let t := Tree.build (gs.map fun g => (g.coarseBox cs, g))
        gs.foldl (fun n g => n + (t.queryOnto (g.coarseBox cs) []).length) 0) id
    | "cands" => stage st (fun _ => let cs := coarseShift s
        let gs := goodFaces s
        let t := Tree.build (gs.map fun g => (g.coarseBox cs, g))
        gs.foldl (fun n g => n + ((t.queryOnto (g.coarseBox cs) []).filter (g.k < ·.k)).length) 0) id
    | "plane" => stage st (fun _ => let cs := coarseShift s
        let gs := goodFaces s
        let t := Tree.build (gs.map fun g => (g.coarseBox cs, g))
        gs.foldl (fun n g => n + ((t.queryOnto (g.coarseBox cs) []).filter
          (fun g₂ => g.k < g₂.k && planeApart g g₂)).length) 0) id
    | "inter" => stage st (fun _ => let cs := coarseShift s
        let gs := goodFaces s
        let t := Tree.build (gs.map fun g => (g.coarseBox cs, g))
        gs.foldl (fun n g => n + ((t.queryOnto (g.coarseBox cs) []).filter
          (fun g₂ => g.k < g₂.k && intersects g g₂)).length) 0) id
    | "si" => stage st (fun _ => selfIntersections m) List.length
    | "pinched" => stage st (fun _ => pinched n m) List.length
    | "vol" => stage st (fun _ => volumeSign (vertexAt m.vertices.toArray) m.faces) Int.natAbs
    | "check" => stage st (fun _ => check m) (fun r => r.selfIntersections.length)
    | _ => IO.println s!"unknown stage {st}"
