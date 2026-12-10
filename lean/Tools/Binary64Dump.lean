import MeshCheck.Parse.Binary64

/-! Dev tool for scripts/test_binary64.py: one decimal per stdin line → `num/den` or `error`. -/

open MeshCheck.Parse

partial def loop (h : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let s := line.trimAscii.toString
  match parseDouble s with
  | .ok q => IO.println s!"{q.num}/{q.den}"
  | .error _ => IO.println "error"
  loop h

def main : IO Unit := do loop (← IO.getStdin)
