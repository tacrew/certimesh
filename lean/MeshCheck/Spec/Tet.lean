module

public import MeshCheck.Spec.Report

@[expose] public section

/-!
# Spec: tetrahedral meshes (phase 5)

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

namespace MeshCheck.Spec

/-- A tetrahedron by four vertex numbers (1-based). -/
structure Tet where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def Tet.corners (t : Tet) : List ℕ := [t.a, t.b, t.c, t.d]

/-- The four faces, each oriented outward when the tet's volume is positive (the faces of the
oriented boundary `∂[a,b,c,d]`). -/
def Tet.faces (t : Tet) : List Face :=
  [⟨t.b, t.c, t.d⟩, ⟨t.a, t.d, t.c⟩, ⟨t.a, t.b, t.d⟩, ⟨t.a, t.c, t.b⟩]

/-- A triangle as its sorted vertex numbers (the same for every order of the corners). -/
def Face.key (f : Face) : ℕ × ℕ × ℕ :=
  (min f.a (min f.b f.c), f.a + f.b + f.c - min f.a (min f.b f.c) - max f.a (max f.b f.c),
    max f.a (max f.b f.c))

/-- An oriented triangle as its vertex numbers turned to start at the smallest (the same for
the three rotations of one orientation). -/
def Face.rot (f : Face) : ℕ × ℕ × ℕ :=
  if f.a ≤ f.b ∧ f.a ≤ f.c then (f.a, f.b, f.c) else if f.b ≤ f.c then (f.b, f.c, f.a)
  else (f.c, f.a, f.b)

/-- Six times the signed volume of the tet `p q r s`. -/
def vol6 (p q r s : Point) : ℚ :=
  let u := q.sub p
  let w := cross (r.sub p) (s.sub p)
  u.x * w.x + u.y * w.y + u.z * w.z

structure TetMesh where
  vertices : List Point
  tets : List Tet

namespace TetMesh

variable (m : TetMesh)

/-- Vertex number `i` (1-based). -/
def vertex (i : ℕ) : Option Point := (Mesh.mk m.vertices []).vertex i

/-- Tet number `k` (1-based). -/
def tet : ℕ → Option Tet
  | 0 => none
  | k + 1 => m.tets[k]?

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

end MeshCheck.Spec
