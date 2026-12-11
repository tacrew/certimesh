-- SPDX-License-Identifier: GPL-3.0-or-later
module

public import Certimesh.Spec.Mesh

@[expose] public section

/-!
# Spec: what the checkers return

The reports of `check` and `tetCheck`, and the verdicts read off them. What makes a report
correct for a mesh is in `Spec/Report.lean` and `Spec/Tet.lean`. This file needs no Mathlib,
so that the checker program built from it does not either.
-/

namespace Certimesh.Spec

local notation "ℕ" => Nat
local notation "ℤ" => Int

/-- What the checker returns. Lists come in any order. Edge violations carry the faces on the
edge (face numbers, 1-based); an edge `(a, b)` stands for the unordered pair of vertex numbers
`a` and `b` (the checker gives `a < b`). -/
structure Report where
  outOfRange : List ℕ
  repeatedIndex : List ℕ
  degenerate : List ℕ
  boundary : List ((ℕ × ℕ) × List ℕ)
  nonManifold : List ((ℕ × ℕ) × List ℕ)
  misoriented : List ((ℕ × ℕ) × List ℕ)
  selfIntersections : List (ℕ × ℕ)
  pinched : List ℕ
  /-- The sign of `volume6`: 1, 0 or -1. -/
  volumeSign : ℤ
  isolated : List ℕ

namespace Report

variable (r : Report)

/-! The verdicts shown to the user are read off the lists. -/

def check1 : Bool := r.outOfRange.isEmpty && r.repeatedIndex.isEmpty
def check2 : Bool := r.degenerate.isEmpty
def check3 : Bool := r.boundary.isEmpty && r.nonManifold.isEmpty
def check4 : Bool := r.misoriented.isEmpty
def check5 : Bool := r.check1 && r.check2 && r.check3 && r.check4 && r.boundary.isEmpty
def check6 : Bool := r.selfIntersections.isEmpty
def check7 : Bool := r.pinched.isEmpty
def check8 : Bool := r.volumeSign == 1
/-- The overall verdict (OK / NG). Isolated vertices are a warning and do not count. -/
def ok : Bool := r.check5 && r.check6 && r.check7 && r.check8

end Report

/-- What the tet checker returns. -/
structure TetReport where
  outOfRange : List ℕ
  repeatedIndex : List ℕ
  flat : List ℕ
  inverted : List ℕ
  nonConforming : List ((ℕ × ℕ × ℕ) × List ℕ)
  misoriented : List ((ℕ × ℕ × ℕ) × List ℕ)
  boundary : List Face
  /-- The surface checks of the boundary. -/
  surface : Report
  isolated : List ℕ

namespace TetReport

variable (r : TetReport)

def check1 : Bool := r.outOfRange.isEmpty && r.repeatedIndex.isEmpty
def check2 : Bool := r.flat.isEmpty && r.inverted.isEmpty
def check3 : Bool := r.nonConforming.isEmpty
def check4 : Bool := r.misoriented.isEmpty
def check5 : Bool := r.surface.ok
def ok : Bool := r.check1 && r.check2 && r.check3 && r.check4 && r.check5

end TetReport

end Certimesh.Spec
