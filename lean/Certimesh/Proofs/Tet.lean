-- SPDX-License-Identifier: GPL-3.0-or-later
import Certimesh.Proofs.Main
import Certimesh.Check.Tet
import Certimesh.Spec.Tet

/-!
# The tet checker is correct

    theorem tetCheck_correct (m : TetMesh) : (tetCheck m).Correct m
-/

namespace Certimesh.Check

open Spec TetMesh

variable (m : TetMesh)

/-! ## Tet numbers -/

theorem mem_tnumbered {t : Tet} {k : ℕ} : (t, k) ∈ tnumbered m ↔ m.tet k = some t := by
  simp only [tnumbered, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨t', i⟩, h, rfl, rfl⟩
    exact List.mem_zipIdx_iff_getElem?.mp h
  · intro h
    cases k with
    | zero => simp [TetMesh.tet] at h
    | succ i => exact ⟨(t, i), List.mem_zipIdx_iff_getElem?.mpr h, rfl, rfl⟩

theorem tnumbered_snd_nodup : ((tnumbered m).map Prod.snd).Nodup := by
  have : (tnumbered m).map Prod.snd = (m.tets.zipIdx.map Prod.snd).map (· + 1) := by
    simp only [tnumbered, List.map_map]; rfl
  rw [this, List.zipIdx_map_snd 0]
  exact (List.nodup_range' (s := 0)).map (fun _ _ h => by omega)

theorem tnumbered_fst : (tnumbered m).map Prod.fst = m.tets := by
  simp [tnumbered, List.map_map, Function.comp_def]

theorem mem_tets_iff {t : Tet} : t ∈ m.tets ↔ ∃ k, m.tet k = some t := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, h⟩; exact ⟨i + 1, h⟩
  · rintro ⟨k, h⟩
    cases k with
    | zero => simp [TetMesh.tet] at h
    | succ i => exact ⟨i, h⟩

theorem tetsWhere_spec (p : Tet → Bool) :
    ListsExactly (tetsWhere m p) {k | ∃ t, m.tet k = some t ∧ p t = true} := by
  rw [tetsWhere, parFilter_eq]
  refine ⟨(tnumbered_snd_nodup m).sublist (List.filter_sublist.map _), fun k => ?_⟩
  simp only [List.mem_map, List.mem_filter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨t, k⟩, ⟨h, hp⟩, rfl⟩; exact ⟨t, (mem_tnumbered m).mp h, hp⟩
  · rintro ⟨t, h, hp⟩; exact ⟨(t, k), ⟨(mem_tnumbered m).mpr h, hp⟩, rfl⟩

/-! ## T1 -/

theorem tAllInRange_iff (t : Tet) :
    tAllInRange m.vertices.length t = true ↔ ∀ i ∈ t.corners, m.InRange i := by
  simp [tAllInRange, inRange, TetMesh.InRange]

theorem tDistinct_iff (t : Tet) : tDistinct t = true ↔ t.corners.Nodup := by
  simp only [tDistinct, Tet.corners, Bool.and_eq_true, bne_iff_ne, ne_eq, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
  tauto

theorem tIndexValid_iff (t : Tet) : tIndexValid m.vertices.length t = true ↔ m.IndexValid t := by
  rw [tIndexValid, Bool.and_eq_true, tAllInRange_iff, tDistinct_iff]; rfl

theorem indicesValid_iff :
    m.IndicesValid ↔ m.outOfRangeTets = ∅ ∧ m.repeatedIndexTets = ∅ := by
  simp only [IndicesValid, TetMesh.IndexValid, outOfRangeTets, repeatedIndexTets,
    Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq, mem_tets_iff]
  constructor
  · intro h
    exact ⟨fun k ⟨t, ht, hn⟩ => hn (h t ⟨k, ht⟩).1, fun k ⟨t, ht, hn⟩ => hn (h t ⟨k, ht⟩).2⟩
  · rintro ⟨h1, h2⟩ t ⟨k, ht⟩
    exact ⟨not_not.mp fun hn => h1 k ⟨t, ht, hn⟩, not_not.mp fun hn => h2 k ⟨t, ht, hn⟩⟩

/-! ## T2 -/

theorem vertexAt_tet (i : ℕ) : vertexAt m.vertices.toArray i = m.vertex i := by
  cases i <;> simp [vertexAt, TetMesh.vertex, Mesh.vertex]

theorem volume_any (P : ℚ → Bool) (t : Tet) :
    (volume m.vertices.toArray t).any P = true ↔ ∃ p q r s, m.vertex t.a = some p ∧
      m.vertex t.b = some q ∧ m.vertex t.c = some r ∧ m.vertex t.d = some s ∧
      P (vol6 p q r s) = true := by
  simp only [volume, vertexAt_tet]
  rcases m.vertex t.a with _ | p <;> rcases m.vertex t.b with _ | q <;>
    rcases m.vertex t.c with _ | r <;> rcases m.vertex t.d with _ | s <;> simp

theorem volume_spec (P : ℚ → Bool) (Q : ℚ → Prop) (hPQ : ∀ v, P v = true ↔ Q v) :
    ListsExactly (tetsWhere m fun t => tIndexValid m.vertices.length t &&
      (volume m.vertices.toArray t).any P) (m.tetsWithVolume Q) := by
  refine ⟨(tetsWhere_spec m _).1, fun k => ?_⟩
  rw [(tetsWhere_spec m _).2]
  simp only [Set.mem_ofPred_eq, Bool.and_eq_true, tIndexValid_iff, volume_any, hPQ,
    tetsWithVolume]
  constructor
  · rintro ⟨t, ht, hv, p, q, r, s, hp, hq, hr, hs, hP⟩
    exact ⟨t, p, q, r, s, ht, hv, hp, hq, hr, hs, hP⟩
  · rintro ⟨t, p, q, r, s, ht, hv, hp, hq, hr, hs, hP⟩
    exact ⟨t, ht, hv, p, q, r, s, hp, hq, hr, hs, hP⟩

/-! ## T3, T4: faces -/

/-- `x` is a corner of the face. -/
def FMem (f : Face) (x : ℕ) : Prop := x = f.a ∨ x = f.b ∨ x = f.c

theorem mem_key (f : Face) (x : ℕ) :
    FMem f x ↔ x = f.key.1 ∨ x = f.key.2.1 ∨ x = f.key.2.2 := by
  obtain ⟨a, b, c⟩ := f
  have e1 : ∀ u v : ℕ, min u v = if u ≤ v then u else v := fun u v => rfl
  have e2 : ∀ u v : ℕ, max u v = if u ≤ v then v else u := fun u v => rfl
  simp only [FMem, Face.key, e1, e2]
  split_ifs <;> omega

theorem mem_rot (f : Face) (x : ℕ) :
    FMem f x ↔ x = f.rot.1 ∨ x = f.rot.2.1 ∨ x = f.rot.2.2 := by
  obtain ⟨a, b, c⟩ := f
  simp only [FMem, Face.rot]
  split_ifs <;> dsimp only <;> omega

/-- A key that keeps the corners tells apart the four faces of a tet. -/
theorem faces_nodup (K : Face → ℕ × ℕ × ℕ)
    (hK : ∀ f x, FMem f x ↔ x = (K f).1 ∨ x = (K f).2.1 ∨ x = (K f).2.2) {t : Tet}
    (h : t.corners.Nodup) : (t.faces.map K).Nodup := by
  have tr : ∀ f g x, K f = K g → FMem g x → FMem f x := fun f g x he hx =>
    (hK f x).2 (he ▸ (hK g x).1 hx)
  simp only [Tet.corners, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at h
  simp only [Tet.faces, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
  refine ⟨⟨fun he => ?_, fun he => ?_, fun he => ?_⟩, ⟨fun he => ?_, fun he => ?_⟩, fun he => ?_⟩
  · have := tr _ _ t.a he (Or.inl rfl); simp only [FMem] at this; omega
  · have := tr _ _ t.a he (Or.inl rfl); simp only [FMem] at this; omega
  · have := tr _ _ t.a he (Or.inl rfl); simp only [FMem] at this; omega
  · have := tr _ _ t.b he (Or.inr (Or.inl rfl)); simp only [FMem] at this; omega
  · have := tr _ _ t.b he (Or.inr (Or.inr rfl)); simp only [FMem] at this; omega
  · have := tr _ _ t.c he (Or.inr (Or.inl rfl)); simp only [FMem] at this; omega

theorem key_nodup {t : Tet} (h : t.corners.Nodup) : (t.faces.map Face.key).Nodup :=
  faces_nodup _ mem_key h

theorem rot_nodup {t : Tet} (h : t.corners.Nodup) : (t.faces.map Face.rot).Nodup :=
  faces_nodup _ mem_rot h

theorem mem_tetFaces (key : Face → ℕ × ℕ × ℕ) (x : ℕ × ℕ × ℕ) (k : ℕ) :
    (x, k) ∈ tetFaces m.vertices.length m key ↔ k ∈ m.tetsWith key x := by
  simp only [tetFaces, List.mem_flatMap, List.mem_filter, List.mem_map, Prod.mk.injEq,
    tIndexValid_iff, tetsWith, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨t, k'⟩, ⟨ht, hv⟩, f, hf, rfl, rfl⟩
    exact ⟨t, (mem_tnumbered m).mp ht, hv, f, hf, rfl⟩
  · rintro ⟨t, ht, hv, f, hf, rfl⟩
    exact ⟨(t, k), ⟨(mem_tnumbered m).mpr ht, hv⟩, f, hf, rfl, rfl⟩

theorem tetFaces_nodup (key : Face → ℕ × ℕ × ℕ)
    (hkey : ∀ t : Tet, t.corners.Nodup → (t.faces.map key).Nodup) (x : ℕ × ℕ × ℕ) :
    (entries (tetFaces m.vertices.length m key) x).Nodup := by
  have := entries_flatMap_nodup ((tnumbered m).filter fun x => tIndexValid m.vertices.length x.1)
    (fun t => t.faces.map key) ((tnumbered_snd_nodup m).sublist (List.filter_sublist.map _))
    (fun y hy => hkey y.1 ((tIndexValid_iff m _).mp (List.mem_filter.mp hy).2).2) x
  simpa [tetFaces, List.map_map, Function.comp_def] using this

theorem faces_spec (key : Face → ℕ × ℕ × ℕ)
    (hkey : ∀ t : Tet, t.corners.Nodup → (t.faces.map key).Nodup) (c : ℕ) (hc : 0 < c)
    (le : (ℕ × ℕ × ℕ) × List ℕ → (ℕ × ℕ × ℕ) × List ℕ → Bool) :
    ListsWithFaces (((groups (tetFaces m.vertices.length m key)).filter
      fun x => c ≤ x.2.length).mergeSort le) {x | c ≤ (m.tetsWith key x).ncard}
      (m.tetsWith key) := by
  have := listsWithFaces_groups (tetFaces m.vertices.length m key) (m.tetsWith key)
    (mem_tetFaces m key) (tetFaces_nodup m key hkey) (fun n => decide (c ≤ n))
    (by simp; omega) le
  simpa using this

theorem ncard_tetsWith (key : Face → ℕ × ℕ × ℕ)
    (hkey : ∀ t : Tet, t.corners.Nodup → (t.faces.map key).Nodup) (x : ℕ × ℕ × ℕ) :
    (m.tetsWith key x).ncard = (entries (tetFaces m.vertices.length m key) x).length := by
  have hset : m.tetsWith key x = ↑(entries (tetFaces m.vertices.length m key) x).toFinset := by
    ext k; simp [mem_entries, mem_tetFaces]
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (tetFaces_nodup m key hkey x)]

/-! ## T5: the boundary -/

theorem zipIdx_filter_fst {α : Type} (p : α → Bool) (l : List α) (n : ℕ) :
    ((l.zipIdx n).filter fun y => p y.1).map Prod.fst = l.filter p := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih =>
    simp only [List.zipIdx_cons, List.filter_cons]
    split <;> simp [ih]

theorem boundary_eq :
    (boundaryFrom m.vertices.length m (group (tetFaces m.vertices.length m Face.key))).map
      Prod.fst = m.boundary := by
  simp only [boundaryFrom, TetMesh.boundary, List.map_flatMap]
  conv_rhs => rw [← tnumbered_fst m, List.flatMap_map]
  refine List.flatMap_congr fun x _ => ?_
  by_cases hv : m.IndexValid x.1
  · have hv' := (tIndexValid_iff m x.1).mpr hv
    simp only [hv, hv', ite_true, List.map_map]
    have := zipIdx_filter_fst (fun f : Face =>
      (((group (tetFaces m.vertices.length m Face.key))[f.key]?.map List.length) == some 1))
      x.1.faces 0
    simp only [Function.comp_def] at this ⊢
    rw [show (fun y : Face × ℕ => (y.1, x.2, y.2 + 1).1) = Prod.fst from rfl, this]
    refine List.filter_congr fun f _ => ?_
    rw [group_getElem?, ncard_tetsWith m Face.key (fun _ h => key_nodup h)]
    split <;> rename_i he
    · simp [he]
    · exact Bool.eq_iff_iff.mpr (by simp)
  · have hv' : tIndexValid m.vertices.length x.1 = false := by
      cases h : tIndexValid m.vertices.length x.1
      · rfl
      · exact absurd ((tIndexValid_iff m _).mp h) hv
    simp [hv, hv']

/-! ## The warning -/

theorem tIsolated_spec : ListsExactly (tIsolated m.vertices.length m) m.isolatedVertices := by
  have h := isolated_spec ⟨m.vertices, m.tets.flatMap fun t => [⟨t.a, t.b, t.c⟩, ⟨t.a, t.b, t.d⟩]⟩
  refine ⟨h.1, fun i => ?_⟩
  rw [tIsolated, h.2]
  simp only [Mesh.isolatedVertices, TetMesh.isolatedVertices, Mesh.InRange, TetMesh.InRange,
    Set.mem_ofPred_eq, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    Tet.corners]
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨hr, fun t ht => ?_⟩
    have h1 := h _ ⟨t, ht, Or.inl rfl⟩
    have h2 := h _ ⟨t, ht, Or.inr rfl⟩
    simp only at h1 h2
    omega
  · rintro ⟨hr, h⟩
    refine ⟨hr, fun f ⟨t, ht, hf⟩ => ?_⟩
    have := h t ht
    rcases hf with rfl | rfl <;> simp only <;> omega

/-! ## The main theorem -/

theorem tetCheck_correct : (tetCheck m).Correct m := by
  have neg : ∀ (b : Bool) (P : Prop), (b = true ↔ P) → ((!b) = true ↔ ¬P) := fun b P h => by
    rw [← h]; simp
  have h_oor : ListsExactly (tetCheck m).outOfRange m.outOfRangeTets := by
    have := tetsWhere_spec m fun t => !tAllInRange m.vertices.length t
    refine ⟨this.1, fun k => (this.2 k).trans ?_⟩
    simp only [Set.mem_ofPred_eq, outOfRangeTets, neg _ _ (tAllInRange_iff m _)]
  have h_rep : ListsExactly (tetCheck m).repeatedIndex m.repeatedIndexTets := by
    have := tetsWhere_spec m fun t => !tDistinct t
    refine ⟨this.1, fun k => (this.2 k).trans ?_⟩
    simp only [Set.mem_ofPred_eq, repeatedIndexTets, neg _ _ (tDistinct_iff _)]
  have h_flat : ListsExactly (tetCheck m).flat m.flatTets :=
    volume_spec m (· == 0) (· = 0) (by simp)
  have h_inv : ListsExactly (tetCheck m).inverted m.invertedTets :=
    volume_spec m (· < 0) (· < 0) (by simp)
  have h_nc : ListsWithFaces (tetCheck m).nonConforming m.nonConformingFaces
      (m.tetsWith Face.key) := faces_spec m Face.key (fun _ h => key_nodup h) 3 (by omega) _
  have h_mis : ListsWithFaces (tetCheck m).misoriented m.misorientedFaces
      (m.tetsWith Face.rot) := faces_spec m Face.rot (fun _ h => rot_nodup h) 2 (by omega) _
  have h_bnd : (tetCheck m).boundary = m.boundary := boundary_eq m
  have h_surf : (tetCheck m).surface = check m.surface := by
    simp only [tetCheck, tetCheckFrom, TetMesh.surface]
    rw [boundary_eq m]
  have h_sc : (tetCheck m).surface.Correct m.surface := h_surf ▸ check_correct m.surface
  have v1 : (tetCheck m).check1 = true ↔ m.IndicesValid := by
    rw [indicesValid_iff, TetReport.check1, Bool.and_eq_true, isEmpty_iff h_oor,
      isEmpty_iff h_rep]
  have v2 : (tetCheck m).check2 = true ↔ m.PositiveVolumes := by
    rw [PositiveVolumes, TetReport.check2, Bool.and_eq_true, isEmpty_iff h_flat,
      isEmpty_iff h_inv]
  have v3 : (tetCheck m).check3 = true ↔ m.Conforming := by
    rw [Conforming, TetReport.check3, isEmpty_iff' h_nc]
  have v4 : (tetCheck m).check4 = true ↔ m.OrientationConsistent := by
    rw [OrientationConsistent, TetReport.check4, isEmpty_iff' h_mis]
  have v5 : (tetCheck m).check5 = true ↔ m.surface.Watertight ∧ m.surface.NoSelfIntersection ∧
      m.surface.NoPinchedVertices ∧ m.surface.Outward := by
    rw [TetReport.check5, h_surf]; exact check_ok_iff _
  have vok : (tetCheck m).ok = true ↔ m.Valid := by
    rw [TetReport.ok, Valid]
    simp only [Bool.and_eq_true, v1, v2, v3, v4, v5, and_assoc]
  exact ⟨v1, v2, v3, v4, v5, vok, h_oor, h_rep, h_flat, h_inv, h_nc, h_mis, h_bnd, h_sc,
    tIsolated_spec m⟩

end Certimesh.Check
