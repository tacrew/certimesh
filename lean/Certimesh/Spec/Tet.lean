-- SPDX-License-Identifier: GPL-3.0-or-later
module

public import Certimesh.Spec.Report
public import Certimesh.Spec.TetMesh

@[expose] public section

/-!
# Spec: tetrahedral meshes

A tetrahedral mesh is valid when

* T1: every tet has four different vertex numbers, all in range;
* T2: every tet has positive volume (the order of its corners is the usual right-handed one);
* T3: no triangle is a face of three or more tets (faces are shared by at most two);
* T4: no oriented face occurs twice: two tets on a common face lie on opposite sides of it;
* T5: the boundary surface (faces of exactly one tet, oriented outward) passes all surface
  checks 1–8: closed, consistently oriented, free of self-intersections and pinched vertices,
  enclosing a positive volume.

T2–T5 look only at tets that pass T1.
-/

namespace Certimesh.Spec

namespace TetMesh

variable (m : TetMesh)

def InRange (i : ℕ) : Prop := 1 ≤ i ∧ i ≤ m.vertices.length

def IndexValid (t : Tet) : Prop := (∀ i ∈ t.corners, m.InRange i) ∧ t.corners.Nodup

/-! T1 -/

def outOfRangeTets : Set ℕ := {k | ∃ t, m.tet k = some t ∧ ¬ ∀ i ∈ t.corners, m.InRange i}
def repeatedIndexTets : Set ℕ := {k | ∃ t, m.tet k = some t ∧ ¬ t.corners.Nodup}
def IndicesValid : Prop := ∀ t ∈ m.tets, m.IndexValid t

/-! T2 -/

/-- The tets (passing T1) whose volume `vol6` satisfies `P`. -/
def tetsWithVolume (P : ℚ → Prop) : Set ℕ :=
  {k | ∃ t p q r s, m.tet k = some t ∧ m.IndexValid t ∧ m.vertex t.a = some p ∧
    m.vertex t.b = some q ∧ m.vertex t.c = some r ∧ m.vertex t.d = some s ∧ P (vol6 p q r s)}

def flatTets : Set ℕ := m.tetsWithVolume (· = 0)
def invertedTets : Set ℕ := m.tetsWithVolume (· < 0)
def PositiveVolumes : Prop := m.flatTets = ∅ ∧ m.invertedTets = ∅

/-! T3 and T4 -/

/-- The tets (passing T1) with a face whose `key` (T3) or `rot` (T4) is `x`. -/
def tetsWith (key : Face → ℕ × ℕ × ℕ) (x : ℕ × ℕ × ℕ) : Set ℕ :=
  {k | ∃ t, m.tet k = some t ∧ m.IndexValid t ∧ ∃ f ∈ t.faces, key f = x}

def nonConformingFaces : Set (ℕ × ℕ × ℕ) := {x | 3 ≤ (m.tetsWith Face.key x).ncard}
def Conforming : Prop := m.nonConformingFaces = ∅

def misorientedFaces : Set (ℕ × ℕ × ℕ) := {x | 2 ≤ (m.tetsWith Face.rot x).ncard}
def OrientationConsistent : Prop := m.misorientedFaces = ∅

/-! T5 -/

open Classical in
/-- The boundary faces, outward: the faces of exactly one tet, by tet number, then in the
order of `Tet.faces`. -/
noncomputable def boundary : List Face :=
  m.tets.flatMap fun t =>
    if m.IndexValid t then t.faces.filter fun f => (m.tetsWith Face.key f.key).ncard = 1 else []

/-- The boundary surface, numbered as in `boundary`. -/
noncomputable def surface : Mesh := ⟨m.vertices, m.boundary⟩

def Valid : Prop :=
  m.IndicesValid ∧ m.PositiveVolumes ∧ m.Conforming ∧ m.OrientationConsistent ∧
    m.surface.Watertight ∧ m.surface.NoSelfIntersection ∧ m.surface.NoPinchedVertices ∧
    m.surface.Outward

/-- Warning: vertices in no tet. -/
def isolatedVertices : Set ℕ := {i | m.InRange i ∧ ∀ t ∈ m.tets, i ∉ t.corners}

end TetMesh

namespace TetReport

variable (r : TetReport)

open TetMesh in
/-- The report `r` is correct for the tet mesh `m`. -/
def Correct (m : TetMesh) : Prop :=
  (r.check1 = true ↔ m.IndicesValid) ∧
  (r.check2 = true ↔ m.PositiveVolumes) ∧
  (r.check3 = true ↔ m.Conforming) ∧
  (r.check4 = true ↔ m.OrientationConsistent) ∧
  (r.check5 = true ↔
    m.surface.Watertight ∧ m.surface.NoSelfIntersection ∧ m.surface.NoPinchedVertices ∧
      m.surface.Outward) ∧
  (r.ok = true ↔ m.Valid) ∧
  ListsExactly r.outOfRange m.outOfRangeTets ∧
  ListsExactly r.repeatedIndex m.repeatedIndexTets ∧
  ListsExactly r.flat m.flatTets ∧
  ListsExactly r.inverted m.invertedTets ∧
  ListsWithFaces r.nonConforming m.nonConformingFaces (m.tetsWith Face.key) ∧
  ListsWithFaces r.misoriented m.misorientedFaces (m.tetsWith Face.rot) ∧
  r.boundary = m.boundary ∧
  r.surface.Correct m.surface ∧
  ListsExactly r.isolated m.isolatedVertices

end TetReport

end Certimesh.Spec
