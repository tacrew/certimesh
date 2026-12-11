-- SPDX-License-Identifier: GPL-3.0-or-later
module

public import Certimesh.Spec.TetMesh
public import Std.Data.HashMap
public import Certimesh.Parse.Binary64

@[expose] public section

/-!
# Gmsh MSH (ASCII, versions 2.x and 4.1) → `TetMesh`

Trusted (see docs/proofs.md, "What is trusted"): this file is not proved.

* Lines are split on spaces, tabs and `\r`. A leading byte-order mark is skipped.
* Sections `$MeshFormat`, `$Nodes`, `$Elements` are read; any other `$Name` section is skipped
  up to its `$EndName`. Lines outside sections are ignored.
* `$MeshFormat`: version `2.x` or `4.1`, file type `0` (ASCII).
* `$Nodes` gives the vertices, in file order; `$Elements`: 4-node tetrahedra (type 4) become
  the tets, in file order. Lower-dimensional elements (points, lines, triangles, quads) are
  ignored. Other volume elements are an error.
* A tet's node tags are turned into vertex numbers (1-based file order); an unknown tag becomes
  0, which T1 reports as out of range.
* Tags and counts are decimal digits, below 2^64.
* Errors: unsupported version or binary file, a missing or repeated section, a section that is
  not closed, a malformed line or number, counts that do not match, a node tag used twice.
-/

namespace Certimesh.Parse

open Spec

local notation "ℕ" => Nat
local notation "ℤ" => Int
local notation "ℚ" => Rat

/-- A parsed MSH file: the mesh and the Gmsh tags of its vertices and tets. -/
structure Msh where
  mesh : TetMesh
  nodeTags : Array ℕ
  tetTags : Array ℕ

def tokens (line : String) : List String :=
  (line.split (fun c => c == ' ' || c == '\t' || c == '\r')).toList.map (·.toString)
    |>.filter (· ≠ "")

/-- A tag or a count: digits, below 2^64. -/
def parseNat (s : String) : Except String ℕ :=
  if !s.isEmpty && s.all Char.isDigit then
    if s.toNat! < 2 ^ 64 then return s.toNat! else throw s!"number too large: {s}"
  else throw s!"not a number: {s}"

/-- Volume element types other than the 4-node tetrahedron. -/
def otherVolumeTypes : List ℕ := [5, 6, 7, 11, 12, 13, 14, 17, 18, 19, 29, 30, 31, 92, 93]

structure Reader where
  lines : Array (List String)
  i : ℕ := 0

namespace Reader

/-- The next line's tokens and its line number (1-based). -/
def next (r : Reader) (what : String) : Except String (List String × ℕ × Reader) :=
  if h : r.i < r.lines.size then return (r.lines[r.i], r.i + 1, { r with i := r.i + 1 })
  else throw s!"end of file in {what}"

def expectEnd (r : Reader) (name : String) : Except String Reader := do
  let (toks, n, r) ← r.next s!"${name}"
  if toks.head? == some s!"$End{name}" then return r
  else throw s!"line {n}: expected $End{name}"

end Reader

/-- `ok` with the line number prefixed to errors. -/
def atLine {α : Type} (n : ℕ) (x : Except String α) : Except String α :=
  match x with
  | .ok a => .ok a
  | .error e => .error s!"line {n}: {e}"

def point (n : ℕ) (xs : List String) : Except String Point := atLine n do
  match xs with
  | x :: y :: z :: _ => return ⟨← parseDouble x, ← parseDouble y, ← parseDouble z⟩
  | _ => throw "a node needs 3 coordinates"

def nodesV2 (r : Reader) : Except String (Array (ℕ × Point) × Reader) := do
  let (toks, n, r) ← r.next "$Nodes"
  let count ← atLine n (match toks with | [c] => parseNat c | _ => throw "expected the number of nodes")
  let mut r := r
  let mut out := #[]
  for _ in [0:count] do
    let (toks, n, r') ← r.next "$Nodes"
    r := r'
    match toks with
    | tag :: rest => out := out.push (← atLine n (parseNat tag), ← point n rest)
    | [] => throw s!"line {n}: expected a node"
  return (out, ← r.expectEnd "Nodes")

def nodesV4 (r : Reader) : Except String (Array (ℕ × Point) × Reader) := do
  let (toks, n, r) ← r.next "$Nodes"
  let (blocks, total) ← atLine n (match toks with
    | [b, t, _, _] => return (← parseNat b, ← parseNat t)
    | _ => throw "expected 4 numbers")
  let mut r := r
  let mut out := #[]
  for _ in [0:blocks] do
    let (toks, n, r') ← r.next "$Nodes"
    r := r'
    let count ← atLine n (match toks with
      | [_, _, _, c] => parseNat c
      | _ => throw "expected 4 numbers")
    let mut tags := #[]
    for _ in [0:count] do
      let (toks, n, r') ← r.next "$Nodes"
      r := r'
      tags := tags.push (← atLine n (match toks with | [t] => parseNat t | _ => throw "expected a node tag"))
    for t in tags do
      let (toks, n, r') ← r.next "$Nodes"
      r := r'
      out := out.push (t, ← point n toks)
  if out.size != total then throw s!"$Nodes: {out.size} nodes, but the header says {total}"
  return (out, ← r.expectEnd "Nodes")

/-- A tet from its four node tags, or nothing for an element that is not a volume. -/
def element (n type : ℕ) (nodes : List String) : Except String (Option (List ℕ)) := atLine n do
  if type == 4 then
    match nodes with
    | a :: b :: c :: d :: _ => return some [← parseNat a, ← parseNat b, ← parseNat c, ← parseNat d]
    | _ => throw "a tetrahedron needs 4 nodes"
  else if otherVolumeTypes.contains type then
    throw s!"element type {type} is not supported (only 4-node tetrahedra)"
  else return none

def elementsV2 (r : Reader) : Except String (Array (ℕ × List ℕ) × Reader) := do
  let (toks, n, r) ← r.next "$Elements"
  let count ← atLine n (match toks with | [c] => parseNat c | _ => throw "expected the number of elements")
  let mut r := r
  let mut out := #[]
  for _ in [0:count] do
    let (toks, n, r') ← r.next "$Elements"
    r := r'
    match toks with
    | tag :: type :: ntags :: rest =>
      let ntags ← atLine n (parseNat ntags)
      if rest.length < ntags then throw s!"line {n}: too few tags"
      if let some t ← element n (← atLine n (parseNat type)) (rest.drop ntags) then
        out := out.push (← atLine n (parseNat tag), t)
    | _ => throw s!"line {n}: expected an element"
  return (out, ← r.expectEnd "Elements")

def elementsV4 (r : Reader) : Except String (Array (ℕ × List ℕ) × Reader) := do
  let (toks, n, r) ← r.next "$Elements"
  let (blocks, total) ← atLine n (match toks with
    | [b, t, _, _] => return (← parseNat b, ← parseNat t)
    | _ => throw "expected 4 numbers")
  let mut r := r
  let mut out := #[]
  let mut seen := 0
  for _ in [0:blocks] do
    let (toks, n, r') ← r.next "$Elements"
    r := r'
    let (type, count) ← atLine n (match toks with
      | [_, _, t, c] => return (← parseNat t, ← parseNat c)
      | _ => throw "expected 4 numbers")
    for _ in [0:count] do
      let (toks, n, r') ← r.next "$Elements"
      r := r'
      seen := seen + 1
      match toks with
      | tag :: nodes =>
        if let some t ← element n type nodes then
          out := out.push (← atLine n (parseNat tag), t)
      | [] => throw s!"line {n}: expected an element"
  if seen != total then throw s!"$Elements: {seen} elements, but the header says {total}"
  return (out, ← r.expectEnd "Elements")

/-- Parse a whole MSH text. -/
def parseMsh (text : String) : Except String Msh := do
  let text := if text.startsWith "﻿" then (text.drop 1).toString else text
  let mut r : Reader := { lines := ((text.splitOn "\n").map tokens).toArray }
  let mut v4 : Option Bool := none
  let mut nodes : Option (Array (ℕ × Point)) := none
  let mut elems : Option (Array (ℕ × List ℕ)) := none
  while r.i < r.lines.size do
    let (toks, n, r') ← r.next ""
    r := r'
    match toks.head? with
    | some "$MeshFormat" =>
      if v4.isSome then throw s!"line {n}: a second $MeshFormat"
      let (toks, n, r') ← r.next "$MeshFormat"
      r := r'
      match toks with
      | ver :: ft :: _ =>
        if ft != "0" then throw s!"line {n}: binary MSH is not supported"
        if ver == "4.1" then v4 := some true
        else if ver.startsWith "2." then v4 := some false
        else throw s!"line {n}: MSH version {ver} is not supported (2.x and 4.1 only)"
      | _ => throw s!"line {n}: expected the version"
      r ← r.expectEnd "MeshFormat"
    | some "$Nodes" =>
      let some v := v4 | throw s!"line {n}: $Nodes before $MeshFormat"
      if nodes.isSome then throw s!"line {n}: a second $Nodes"
      let (ns, r') ← if v then nodesV4 r else nodesV2 r
      nodes := some ns
      r := r'
    | some "$Elements" =>
      let some v := v4 | throw s!"line {n}: $Elements before $MeshFormat"
      if elems.isSome then throw s!"line {n}: a second $Elements"
      let (es, r') ← if v then elementsV4 r else elementsV2 r
      elems := some es
      r := r'
    | some s =>
      if s.startsWith "$" then
        let name := (s.drop 1).toString
        let mut closed := false
        while !closed do
          let (toks, _, r') ← r.next s!"${name} (not closed)"
          r := r'
          closed := toks.head? == some s!"$End{name}"
    | none => pure ()
  let some ns := nodes | throw "no $Nodes section"
  let some es := elems | throw "no $Elements section"
  -- node tag → vertex number
  let mut pos : Std.HashMap ℕ ℕ := {}
  for (t, _) in ns, k in [1:ns.size + 1] do
    if pos.contains t then throw s!"node tag {t} appears twice"
    pos := pos.insert t k
  let num (t : ℕ) : ℕ := pos.getD t 0
  let tets := es.toList.map fun (_, l) => match l with
    | [a, b, c, d] => (⟨num a, num b, num c, num d⟩ : Tet)
    | _ => ⟨0, 0, 0, 0⟩
  return { mesh := ⟨(ns.map Prod.snd).toList, tets⟩, nodeTags := ns.map Prod.fst,
           tetTags := es.map Prod.fst }

end Certimesh.Parse
