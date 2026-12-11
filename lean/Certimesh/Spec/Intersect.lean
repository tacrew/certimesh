-- SPDX-License-Identifier: GPL-3.0-or-later
module

public import Certimesh.Spec.Checks

@[expose] public section

/-!
# Spec: check 6, no self-intersection

A face is the filled triangle: all convex combinations of its three corners. Two faces may
touch only where they are meant to: at a corner they share (same vertex number), or along a
side they share. Anything else is a self-intersection.

Only faces that pass checks 1 and 2 are compared (a degenerate face is already reported).
-/

namespace Certimesh.Spec

/-- `a p + b q + c r`. -/
def comb (a : ℚ) (p : Point) (b : ℚ) (q : Point) (c : ℚ) (r : Point) : Point :=
  ⟨a * p.x + b * q.x + c * r.x, a * p.y + b * q.y + c * r.y, a * p.z + b * q.z + c * r.z⟩

/-- `x = a p + b q + c r` with weights `a, b, c ≥ 0` summing to 1. -/
def IsConvexComb (x p q r : Point) (a b c : ℚ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ x = comb a p b q c r

/-- The face has vertex number `i` as a corner. -/
def Face.Has (f : Face) (i : ℕ) : Prop := i = f.a ∨ i = f.b ∨ i = f.c

namespace Mesh

variable (m : Mesh)

/-- `x` is a point of face `f` (the filled triangle). -/
def InFace (f : Face) (x : Point) : Prop :=
  ∃ p q r a b c, m.vertex f.a = some p ∧ m.vertex f.b = some q ∧ m.vertex f.c = some r ∧
    IsConvexComb x p q r a b c

/-- `x` is in the part of `f1` spanned by the corners that `f2` also has: the shared corner,
the shared side, or nothing if they share no corner. -/
def InSharedPart (f1 f2 : Face) (x : Point) : Prop :=
  ∃ p q r a b c, m.vertex f1.a = some p ∧ m.vertex f1.b = some q ∧ m.vertex f1.c = some r ∧
    IsConvexComb x p q r a b c ∧
    (¬ f2.Has f1.a → a = 0) ∧ (¬ f2.Has f1.b → b = 0) ∧ (¬ f2.Has f1.c → c = 0)

/-- Faces `f1` and `f2` have a common point outside the part they share. -/
def Intersect (f1 f2 : Face) : Prop :=
  ∃ x, m.InFace f1 x ∧ m.InFace f2 x ∧ ¬ m.InSharedPart f1 f2 x

/-- A face that passes checks 1 and 2. -/
def Proper (f : Face) : Prop := m.IndexValid f ∧ ¬ m.Degenerate f

/-- Pairs of face numbers `(k₁, k₂)`, `k₁ < k₂`, of proper faces that intersect. -/
def selfIntersections : Set (ℕ × ℕ) :=
  {d | d.1 < d.2 ∧ ∃ f₁ f₂, m.face d.1 = some f₁ ∧ m.face d.2 = some f₂ ∧
    m.Proper f₁ ∧ m.Proper f₂ ∧ m.Intersect f₁ f₂}

/-- Check 6 passes. -/
def NoSelfIntersection : Prop := m.selfIntersections = ∅

end Mesh

end Certimesh.Spec
