import MeshCheck.Check.Check
import MeshCheck.Parse.Obj
open MeshCheck Spec Check Parse

/-- Time one stage; `force` makes sure the result is computed. -/
def stage {α : Type} (name : String) (f : Unit → α) (force : α → Nat) : IO α := do
  let t0 ← IO.monoMsNow
  let x := f ()
  let n := force x
  let t1 ← IO.monoMsNow
  let status ← IO.FS.readFile "/proc/self/status"
  let rss := (status.splitOn "\n").find? (·.startsWith "VmRSS") |>.getD ""
  IO.println s!"{name}: {t1 - t0} ms ({n}) {rss}"
  return x

def main (args : List String) : IO Unit := do
  let text ← stage "read" (fun _ => ()) (fun _ => 0) *> IO.FS.readFile args[0]!
  let r ← stage "parse" (fun _ => parseObj text) fun
    | .ok m => m.faces.length
    | .error _ => 0
  let .ok m := r | IO.println "parse error"
  let n := m.vertices.length
  let vs := m.vertices.toArray
  let _ ← stage "checks 1-2" (fun _ => (facesWhere m fun f => !allInRange n f) ++
    (facesWhere m fun f => indexValid n f && degenerate vs f)) List.length
  let _ ← stage "sides + group" (fun _ => groups (sides n m)) List.length
  let _ ← stage "directed + group" (fun _ => groups (directedSides n m)) List.length
  let s ← stage "scale" (fun _ => scaleMesh (intScale m) m) (fun m => m.vertices.length)
  let gs ← stage "goodFaces" (fun _ => goodFaces s) List.length
  let cs := coarseScale s
  let bs ← stage "boxes" (fun _ => gs.map fun g => (g.box.coarse cs, g)) List.length
  let tree ← stage "tree" (fun _ => Tree.build bs) (fun t => t.items.length)
  if args.contains "--capped" then
    let _ ← stage "selfIntersectionsTake 100001" (fun _ => selfIntersectionsTake m 100001) List.length
  else
    let _ ← stage "query" (fun _ => gs.foldl (fun acc g => acc + (tree.query (g.box.coarse cs)).length) 0) id
    let _ ← stage "query + certs" (fun _ => gs.foldl (fun acc g₁ => acc +
      ((tree.query (g₁.box.coarse cs)).filter fun g₂ => g₁.k < g₂.k && certOk g₁ g₂).length) 0) id
    let _ ← stage "selfIntersections" (fun _ => selfIntersections m) List.length
  let _ ← stage "pinched" (fun _ => pinched n m) List.length
  let _ ← stage "volumeSign" (fun _ => volumeSign m) Int.natAbs
  let _ ← stage "volumeSign (scaled)" (fun _ => volumeSign s) Int.natAbs
