-- SPDX-License-Identifier: GPL-3.0-or-later
import Certimesh.Proofs.Main

/-!
# Sanity theorems about the spec

The main theorem says the checker computes the spec. These say the spec means what the docs
say it means (docs/checks.md, check 8), so that a slip in a definition would show up as a theorem that
does not go through.

* Moving a mesh changes no verdict (`ok_translate`): in particular the enclosed volume of a
  watertight mesh does not depend on where the origin is (`volume6_translate`). For that the
  directed sides of a watertight mesh come in opposite pairs (`swap_mem_sides`), so the terms
  the move adds cancel.
* Reversing every face negates the volume (`volume6_flip`): a mesh turned inside out fails
  check 8 (`outward_flip`).
-/

namespace Certimesh.Check

open Spec Mesh

/-! ## Moving and reversing a mesh -/

/-- `p + t`. -/
def tr (t p : Point) : Point := ⟨p.x + t.x, p.y + t.y, p.z + t.z⟩

/-- The mesh moved by `t`. -/
def translate (t : Point) (m : Mesh) : Mesh := { m with vertices := m.vertices.map (tr t) }

/-- Every face reversed: `a b c` becomes `a c b`. -/
def flip (m : Mesh) : Mesh := { m with faces := m.faces.map fun f => ⟨f.a, f.c, f.b⟩ }

variable (t : Point) (m : Mesh)

theorem tr_inj {p q : Point} : tr t p = tr t q ↔ p = q := by
  simp only [tr, pt_eq, add_left_inj]

theorem translate_face (k : ℕ) : (translate t m).face k = m.face k := by
  cases k <;> rfl

theorem translate_vertex (i : ℕ) : (translate t m).vertex i = (m.vertex i).map (tr t) := by
  cases i <;> simp [Mesh.vertex, translate]

theorem translate_indexValid (f : Face) : (translate t m).IndexValid f ↔ m.IndexValid f := by
  simp [Mesh.IndexValid, Mesh.InRange, translate]

theorem translate_degenerate (f : Face) : (translate t m).Degenerate f ↔ m.Degenerate f := by
  have hc : ∀ p q r : Point,
      cross ((tr t q).sub (tr t p)) ((tr t r).sub (tr t p)) = cross (q.sub p) (r.sub p) := by
    intro p q r; simp only [cross, Point.sub, tr, pt_eq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  simp only [Mesh.Degenerate, translate_vertex, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, _, _, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, ⟨r, hr, rfl⟩, h⟩
    exact ⟨p, q, r, hp, hq, hr, by rw [← hc]; exact h⟩
  · rintro ⟨p, q, r, hp, hq, hr, h⟩
    exact ⟨_, _, _, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, ⟨r, hr, rfl⟩, by rw [hc]; exact h⟩

theorem isConvexComb_tr {x p q r : Point} {a b c : ℚ} :
    IsConvexComb (tr t x) (tr t p) (tr t q) (tr t r) a b c ↔ IsConvexComb x p q r a b c := by
  have key : a + b + c = 1 → comb a (tr t p) b (tr t q) c (tr t r) = tr t (comb a p b q c r) := by
    intro hs
    simp only [comb, tr, pt_eq]
    exact ⟨by linear_combination t.x * hs, by linear_combination t.y * hs,
      by linear_combination t.z * hs⟩
  simp only [IsConvexComb]
  constructor
  · rintro ⟨ha, hb, hc, hs, hx⟩
    exact ⟨ha, hb, hc, hs, (tr_inj t).mp (hx.trans (key hs))⟩
  · rintro ⟨ha, hb, hc, hs, hx⟩
    exact ⟨ha, hb, hc, hs, by rw [key hs, hx]⟩

theorem meets_tr {p q r p' q' r' : Point} {sa sb sc' : Prop} :
    Meets (tr t p) (tr t q) (tr t r) (tr t p') (tr t q') (tr t r') sa sb sc' ↔
      Meets p q r p' q' r' sa sb sc' := by
  have back : ∀ x, tr t (tr ⟨-t.x, -t.y, -t.z⟩ x) = x := fun x => by
    simp only [tr, pt_eq]; refine ⟨?_, ?_, ?_⟩ <;> ring
  simp only [Meets, InTri, InPart]
  constructor
  · rintro ⟨x, h1, h2, h3⟩
    rw [← back x] at h1 h2 h3
    simp only [isConvexComb_tr] at h1 h2 h3
    exact ⟨_, h1, h2, h3⟩
  · rintro ⟨x, h1, h2, h3⟩
    refine ⟨tr t x, ?_, ?_, ?_⟩ <;> simpa only [isConvexComb_tr]

theorem translate_selfIntersections :
    (translate t m).selfIntersections = m.selfIntersections := by
  ext ⟨k₁, k₂⟩
  simp only [Mesh.selfIntersections, Set.mem_ofPred_eq, translate_face, Mesh.Proper,
    translate_indexValid, translate_degenerate]
  refine and_congr_right fun _ => exists_congr fun f => exists_congr fun f' => ?_
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hpr =>
    and_congr_right fun hpr' => ?_
  obtain ⟨p, hp⟩ := vertex_of_inRange m hpr.1.1
  obtain ⟨q, hq⟩ := vertex_of_inRange m hpr.1.2.1
  obtain ⟨r, hr⟩ := vertex_of_inRange m hpr.1.2.2.1
  obtain ⟨p', hp'⟩ := vertex_of_inRange m hpr'.1.1
  obtain ⟨q', hq'⟩ := vertex_of_inRange m hpr'.1.2.1
  obtain ⟨r', hr'⟩ := vertex_of_inRange m hpr'.1.2.2.1
  have sv : ∀ {i} {u : Point}, m.vertex i = some u → (translate t m).vertex i = some (tr t u) :=
    fun h => by rw [translate_vertex, h]; rfl
  rw [intersect_iff m hp hq hr hp' hq' hr', intersect_iff _ (sv hp) (sv hq) (sv hr) (sv hp')
    (sv hq') (sv hr'), meets_tr]

/-! The checks that only look at vertex numbers do not see the move. -/

theorem translate_facesOn (e : Sym2 ℕ) : (translate t m).facesOn e = m.facesOn e := by
  ext k; simp [Mesh.facesOn, translate_face, translate_indexValid]

theorem translate_facesAlong (d : ℕ × ℕ) : (translate t m).facesAlong d = m.facesAlong d := by
  ext k; simp [Mesh.facesAlong, translate_face, translate_indexValid]

theorem translate_facesAt (v : ℕ) : (translate t m).facesAt v = m.facesAt v := by
  ext k; simp [Mesh.facesAt, translate_face, translate_indexValid]

theorem translate_watertight : (translate t m).Watertight ↔ m.Watertight := by
  simp only [Watertight, IndicesValid, NoDegenerateFaces, EdgeManifold, OrientationConsistent,
    boundaryEdges, Mesh.edges, translate_indexValid, translate_degenerate, translate_facesOn,
    translate_facesAlong]
  rfl

theorem translate_pinched : (translate t m).pinchedVertices = m.pinchedVertices := by
  have ha : (translate t m).AdjacentAt = m.AdjacentAt := by
    funext v k k'; simp [Mesh.AdjacentAt, translate_facesOn]
  simp only [Mesh.pinchedVertices, translate_facesAt, ha]

theorem sum_map_neg' {α : Type*} (l : List α) (g : α → ℚ) :
    (l.map fun x => - g x).sum = - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-! ## The directed sides of a watertight mesh come in opposite pairs -/

/-- All directed sides of all faces, in file order. -/
def allSides : List (ℕ × ℕ) := m.faces.flatMap Face.directedEdges

theorem facesAlong_finite (d : ℕ × ℕ) : (m.facesAlong d).Finite :=
  (Set.finite_le_nat m.faces.length).subset fun _ ⟨_, hf, _⟩ => m.le_length_of_face hf

theorem edge_of_directed {f : Face} {u v : ℕ} (h : (u, v) ∈ f.directedEdges) :
    s(u, v) ∈ f.edges := by
  simp only [Face.directedEdges, Face.edges, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at h ⊢
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem directed_of_edge {f : Face} {u v : ℕ} (h : s(u, v) ∈ f.edges) :
    (u, v) ∈ f.directedEdges ∨ (v, u) ∈ f.directedEdges := by
  simp only [Face.directedEdges, Face.edges, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, Sym2.eq_iff] at h ⊢
  tauto

variable {m}

theorem swap_mem_sides (hw : m.Watertight) {u v : ℕ} (h : (u, v) ∈ allSides m) :
    (v, u) ∈ allSides m := by
  obtain ⟨hiv, -, hem, hoc, -⟩ := hw
  simp only [allSides, List.mem_flatMap] at h ⊢
  obtain ⟨f, hf, hd⟩ := h
  obtain ⟨k, hk⟩ := (m.mem_faces_iff).mp hf
  have hon : k ∈ m.facesOn s(u, v) := ⟨f, hk, hiv f hf, edge_of_directed hd⟩
  obtain ⟨x, y, hxy, hset⟩ := Set.ncard_eq_two.mp (hem _ ⟨k, hon⟩)
  -- the other face on the side
  obtain ⟨k₂, hk₂, hne⟩ : ∃ k₂ ∈ m.facesOn s(u, v), k₂ ≠ k := by
    rw [hset] at hon ⊢
    rcases hon with rfl | rfl
    · exact ⟨y, by simp, hxy.symm⟩
    · exact ⟨x, by simp, hxy⟩
  obtain ⟨f₂, hf₂, hv₂, he₂⟩ := hk₂
  rcases directed_of_edge he₂ with h₂ | h₂
  · -- two faces walking u → v: not allowed by check 4
    have h1 : k ∈ m.facesAlong (u, v) := ⟨f, hk, hiv f hf, hd⟩
    have h2 : k₂ ∈ m.facesAlong (u, v) := ⟨f₂, hf₂, hv₂, h₂⟩
    exact absurd ((Set.ncard_le_one_iff (facesAlong_finite m _)).mp (hoc _) h2 h1) hne
  · exact ⟨f₂, (m.mem_faces_iff).mpr ⟨k₂, hf₂⟩, h₂⟩

theorem sides_nodup (hw : m.Watertight) : (allSides m).Nodup := by
  obtain ⟨hiv, -, -, hoc, -⟩ := hw
  rw [allSides, List.nodup_flatMap]
  refine ⟨fun f hf => directedEdges_nodup (hiv f hf).2.2.2, ?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij d hd₁ hd₂
  have h1 : i + 1 ∈ m.facesAlong d :=
    ⟨m.faces[i], List.getElem?_eq_getElem hi, hiv _ (List.getElem_mem hi), hd₁⟩
  have h2 : j + 1 ∈ m.facesAlong d :=
    ⟨m.faces[j], List.getElem?_eq_getElem hj, hiv _ (List.getElem_mem hj), hd₂⟩
  have := (Set.ncard_le_one_iff (facesAlong_finite m _)).mp (hoc d) h1 h2
  omega

theorem sides_perm_swap (hw : m.Watertight) : (allSides m).Perm ((allSides m).map Prod.swap) := by
  refine (List.perm_ext_iff_of_nodup (sides_nodup hw) ?_).mpr fun d => ?_
  · exact (sides_nodup hw).map Prod.swap_injective
  · obtain ⟨u, v⟩ := d
    simp only [List.mem_map, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨v, u, swap_mem_sides hw h, rfl, rfl⟩
    · rintro ⟨a, b, h, rfl, rfl⟩; exact swap_mem_sides hw h

/-- A sum over the directed sides of a watertight mesh of a quantity that changes sign with
the direction is 0. -/
theorem sum_sides_antisymm (hw : m.Watertight) (g : ℕ × ℕ → ℚ) (hg : ∀ d, g d.swap = - g d) :
    ((allSides m).map g).sum = 0 := by
  have h := ((sides_perm_swap hw).map g).sum_eq
  rw [List.map_map] at h
  have : ((allSides m).map (g ∘ Prod.swap)).sum = - ((allSides m).map g).sum := by
    rw [show g ∘ Prod.swap = fun d => - g d from funext hg, sum_map_neg']
  linarith

/-! ## Check 8 does not depend on the origin -/

variable (m)

/-- `t · (p × q)` for a directed side `p → q`. -/
def sideTerm (d : ℕ × ℕ) : ℚ :=
  match m.vertex d.1, m.vertex d.2 with
  | some p, some q => dot t (cross p q)
  | _, _ => 0

theorem sideTerm_swap (d : ℕ × ℕ) : sideTerm t m d.swap = - sideTerm t m d := by
  obtain ⟨u, v⟩ := d
  simp only [sideTerm, Prod.swap_prod_mk]
  cases m.vertex u <;> cases m.vertex v <;> simp [dot, cross]; ring

theorem faceVolume6_translate {f : Face} (hv : m.IndexValid f) :
    (translate t m).faceVolume6 f =
      m.faceVolume6 f + (f.directedEdges.map (sideTerm t m)).sum := by
  obtain ⟨p, hp⟩ := vertex_of_inRange m hv.1
  obtain ⟨q, hq⟩ := vertex_of_inRange m hv.2.1
  obtain ⟨r, hr⟩ := vertex_of_inRange m hv.2.2.1
  simp only [Mesh.faceVolume6, translate_vertex, hp, hq, hr, Option.map_some, Face.directedEdges,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sideTerm]
  simp only [dot, cross, tr]
  ring

theorem volume6_translate (hw : m.Watertight) : (translate t m).volume6 = m.volume6 := by
  have hiv := hw.1
  have hsum : ∀ l : List Face, (∀ f ∈ l, m.IndexValid f) →
      (l.map (translate t m).faceVolume6).sum =
        (l.map m.faceVolume6).sum + ((l.flatMap Face.directedEdges).map (sideTerm t m)).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons f l ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
      rw [faceVolume6_translate t m (hl f List.mem_cons_self),
        ih fun g hg => hl g (List.mem_cons_of_mem _ hg)]
      ring
  have := hsum m.faces hiv
  simp only [Mesh.volume6, translate] at this ⊢
  rw [this, show (m.faces.flatMap Face.directedEdges) = allSides m from rfl,
    sum_sides_antisymm hw _ (sideTerm_swap t m), add_zero]

/-- Moving a mesh changes no verdict. -/
theorem ok_translate : (check (translate t m)).ok = (check m).ok := by
  apply Bool.eq_iff_iff.mpr
  rw [check_ok_iff, check_ok_iff, translate_watertight, NoSelfIntersection, NoSelfIntersection,
    translate_selfIntersections, NoPinchedVertices, NoPinchedVertices, translate_pinched]
  constructor
  · rintro ⟨hw, hs, hp, ho⟩
    have hw' := (translate_watertight t m).mpr hw
    exact ⟨hw, hs, hp, by rw [Outward, ← volume6_translate t m hw]; exact ho⟩
  · rintro ⟨hw, hs, hp, ho⟩
    exact ⟨hw, hs, hp, by rw [Outward, volume6_translate t m hw]; exact ho⟩

/-! ## Reversing every face negates the volume -/

theorem flip_vertex (i : ℕ) : (flip m).vertex i = m.vertex i := by
  cases i <;> rfl

theorem volume6_flip : (flip m).volume6 = - m.volume6 := by
  have hf : ∀ f : Face, (flip m).faceVolume6 ⟨f.a, f.c, f.b⟩ = - m.faceVolume6 f := by
    intro f
    simp only [Mesh.faceVolume6, flip_vertex]
    cases m.vertex f.a <;> cases m.vertex f.b <;> cases m.vertex f.c <;> simp [dot, cross]; ring
  have h : (flip m).volume6 = (m.faces.map fun f => (flip m).faceVolume6 ⟨f.a, f.c, f.b⟩).sum := by
    simp only [Mesh.volume6]
    rw [show (flip m).faces = m.faces.map fun f => (⟨f.a, f.c, f.b⟩ : Face) from rfl, List.map_map]
    rfl
  rw [h, show (fun f : Face => (flip m).faceVolume6 ⟨f.a, f.c, f.b⟩) =
      fun f => - m.faceVolume6 f from funext hf, sum_map_neg']
  rfl

/-- A mesh with a positive volume, turned inside out, fails check 8. -/
theorem outward_flip (h : m.Outward) : ¬ (flip m).Outward := by
  rw [Outward, volume6_flip]; unfold Outward at h; linarith

end Certimesh.Check
