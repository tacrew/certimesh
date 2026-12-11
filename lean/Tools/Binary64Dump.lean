-- SPDX-License-Identifier: GPL-3.0-or-later
import Certimesh.Parse.Binary64
import Certimesh.Check.Compact

/-! Dev tool for scripts/test_binary64.py: one decimal per stdin line → `num/den` or `error`.
The value goes through the bit pattern the program stores (`toBinary64`, then
`Check.ofBinary64`), so the test covers that round trip too. -/

open Certimesh.Parse

partial def loop (h : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let s := line.trimAscii.toString
  match parseDouble s with
  | .ok q =>
    let q := Certimesh.Check.ofBinary64 (toBinary64 q)
    IO.println s!"{q.num}/{q.den}"
  | .error _ => IO.println "error"
  loop h

def main : IO Unit := do loop (← IO.getStdin)
