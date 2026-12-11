import MeshCheck.Check.Check
import MeshCheck.Parse.Obj
import MeshCheck.Parse.Stl
import MeshCheck.Parse.Ply
import MeshCheck.Parse.Words
open MeshCheck Spec Check Parse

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

def load (path : String) : IO Mesh := do
  let r : Except String Mesh ←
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

def main (args : List String) : IO Unit := do
  if args.contains "--words" then return ← wordsOnly args[0]!
  let base ← kb "VmRSS:"
  let t0 ← IO.monoMsNow
  let m ← load args[0]!
  let n := m.vertices.length
  IO.println s!"parse: {(← IO.monoMsNow) - t0} ms, {n} vertices, {m.faces.length} faces, mesh {((← kb "VmRSS:") - base) / 1024} MB"
  let s := scaleMesh (intScale m) m
  for st in args.drop 1 do
    match st with
    | "checks12" => stage st (fun _ => let vs := m.vertices.toArray
        (facesWhere m fun f => !allInRange n f) ++
        (facesWhere m fun f => indexValid n f && degenerate vs f)) List.length
    | "und" => stage st (fun _ => groups (sides n m)) List.length
    | "dir" => stage st (fun _ => groups (directedSides n m)) List.length
    | "scale" => stage st (fun _ => scaleMesh (intScale m) m) (fun m => m.vertices.length)
    | "good" => stage st (fun _ => goodFaces s) List.length
    | "tree" => stage st (fun _ => let cs := coarseScale s
        Tree.build ((goodFaces s).map fun g => (g.box.coarse cs, g))) (fun t => t.items.length)
    | "si" => stage st (fun _ => selfIntersections m) List.length
    | "pinched" => stage st (fun _ => pinched n m) List.length
    | "vol" => stage st (fun _ => volumeSign m) Int.natAbs
    | "check" => stage st (fun _ => check m) (fun r => r.selfIntersections.length)
    | _ => IO.println s!"unknown stage {st}"
