-- SPDX-License-Identifier: GPL-3.0-or-later
module

@[expose] public section

/-!
# Words of a text, read one at a time

Trusted (see docs/proofs.md, "What is trusted"): this file is not proved.

The ASCII STL and PLY readers take the words of the file (split at space, tab, CR and LF) one
at a time from its bytes, so that a large file is never held as millions of separate strings.
The bytes are valid UTF-8 (the callers check), and the separators are ASCII, so every word is
valid UTF-8 too.
-/

namespace Certimesh.Parse

local notation "ℕ" => Nat

/-- A position in UTF-8 text held as bytes, with its line number (from 1). -/
structure Words where
  bytes : ByteArray
  pos : ℕ
  line : ℕ

def isBlank (c : UInt8) : Bool := c == 32 || c == 9 || c == 13 || c == 10

/-- The next word with its line number, and the position after it; `none` at the end. -/
def Words.next (w : Words) : Option (String × ℕ) × Words := Id.run do
  let b := w.bytes
  let mut i := w.pos
  let mut n := w.line
  while i < b.size && isBlank b[i]! do
    if b[i]! == 10 then n := n + 1
    i := i + 1
  if i ≥ b.size then return (none, { w with pos := i, line := n })
  let s := i
  while i < b.size && !isBlank b[i]! do i := i + 1
  return (some ((String.fromUTF8? (b.extract s i)).getD "", n), { w with pos := i, line := n })

/-- Words by their index, read ahead only as far as asked. Indices asked for only grow, so
those behind `base` can be dropped (`forgetBefore`). -/
structure Lookahead where
  words : Words
  buf : Array (String × ℕ) := #[]
  /-- the index of `buf[0]` -/
  base : ℕ := 0

/-- Word `i` and its line number, if the text has that many words. -/
def Lookahead.get (t : Lookahead) (i : ℕ) : Option (String × ℕ) × Lookahead := Id.run do
  let mut t := t
  while t.base + t.buf.size ≤ i do
    match t.words.next with
    | (none, w) => return (none, { t with words := w })
    | (some x, w) => t := { t with words := w, buf := t.buf.push x }
  return (t.buf[i - t.base]?, t)

def Lookahead.forgetBefore (t : Lookahead) (i : ℕ) : Lookahead :=
  if t.base < i then
    let k := min (i - t.base) t.buf.size
    { t with buf := t.buf.extract k t.buf.size, base := t.base + k }
  else t

end Certimesh.Parse
