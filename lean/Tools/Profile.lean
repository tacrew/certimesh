import MeshCheck.Check.Check
import MeshCheck.Parse.Obj
open MeshCheck Spec Check Parse

def main (args : List String) : IO Unit := do
  let text ← IO.FS.readFile args[0]!
  let .ok m := parseObj text | IO.println "parse error"
  let m := scaleMesh (intScale m) m
  let t0 ← IO.monoMsNow
  let gs := goodFaces m
  IO.println s!"good faces {gs.length}"
  let t1 ← IO.monoMsNow
  let tree := Tree.build (gs.map fun g => (g.box, g))
  IO.println s!"tree items {tree.items.length}"
  let t2 ← IO.monoMsNow
  let mut pairs := 0
  let mut certs := 0
  for g₁ in gs do
    for g₂ in tree.query g₁.box do
      if g₁.k < g₂.k then
        pairs := pairs + 1
        if certOk g₁ g₂ then certs := certs + 1
  let t3 ← IO.monoMsNow
  IO.println s!"goodFaces {t1-t0} ms, build {t2-t1} ms, query+certs {t3-t2} ms; pairs {pairs}, certified {certs}"
