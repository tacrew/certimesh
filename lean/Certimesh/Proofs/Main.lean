-- SPDX-License-Identifier: GPL-3.0-or-later
import Certimesh.Proofs.Intersect
import Certimesh.Proofs.Fan
import Certimesh.Check.Check

/-!
# The main theorem: `check` is correct

    theorem check_correct (m : Mesh) : (check m).Correct m
-/

namespace Certimesh.Check

open Spec Mesh

variable (m : Mesh)

/-! ## The main theorem -/

/-- The lists of checks 3, 4 and 7, which `checkWith` computes side by side. -/
theorem check_sides :
    (check m).boundary =
      sidesWhere m.vertices.length m (sortedSides m.vertices.length m edgeKeys) (· == 1) ∧
    (check m).nonManifold =
      sidesWhere m.vertices.length m (sortedSides m.vertices.length m edgeKeys) (3 ≤ ·) ∧
    (check m).misoriented =
      sidesWhere m.vertices.length m (sortedSides m.vertices.length m Face.directedEdges)
        (2 ≤ ·) ∧
    (check m).pinched = pinched m.vertices.length m := by
  simp only [check, checkWith, checkFrom, par2_eq, and_self]

theorem check_correct : (check m).Correct m := by
  -- the lists
  have h_oor : ListsExactly (check m).outOfRange m.outOfRangeFaces := by
    have h := facesWhere_spec m fun f => !allInRange m.vertices.length f
    have hs : {k | ∃ f, m.face k = some f ∧ (!allInRange m.vertices.length f) = true} =
        m.outOfRangeFaces := by
      ext k; simp [outOfRangeFaces, Bool.eq_false_iff, allInRange_iff]
    rw [hs] at h; exact h
  have h_rep : ListsExactly (check m).repeatedIndex m.repeatedIndexFaces := by
    have h := facesWhere_spec m fun f => !distinct f
    have hs : {k | ∃ f, m.face k = some f ∧ (!distinct f) = true} = m.repeatedIndexFaces := by
      ext k; simp [repeatedIndexFaces, Bool.eq_false_iff, distinct_iff]
    rw [hs] at h; exact h
  have h_deg : ListsExactly (check m).degenerate m.degenerateFaces := by
    have h := facesWhere_spec m fun f =>
      indexValid m.vertices.length f && degenerate (vertexAt m.vertices.toArray) f
    have hs : {k | ∃ f, m.face k = some f ∧
        (indexValid m.vertices.length f && degenerate (vertexAt m.vertices.toArray) f) = true} =
        m.degenerateFaces := by
      ext k; simp [degenerateFaces, indexValid_iff, degenerate_iff]
    rw [hs] at h; exact h
  have hnd_s : ∀ e, (entries (sides m.vertices.length m) e).Nodup :=
    entries_flatMap_nodup _ edgeKeys (good_snd_nodup m)
      fun x hx => edgeKeys_nodup (mem_good_distinct m hx)
  have hnd_d : ∀ d, (entries (directedSides m.vertices.length m) d).Nodup :=
    entries_flatMap_nodup _ Face.directedEdges (good_snd_nodup m)
      fun x hx => directedEdges_nodup (mem_good_distinct m hx)
  obtain ⟨c_bnd, c_nm, c_mis, c_pin⟩ := check_sides m
  have h_bnd : ListsWithFaces ((check m).boundary.map Report.unordered) m.boundaryEdges
      m.facesOn := by
    rw [c_bnd]
    have := listsWithFaces_unordered m (P := fun n => n == 1) rfl <| listsWithFaces_sidesWhere m
      edgeKeys edgeKeys_snd (facesOnKey m) (fun _ _ => mem_sides m) hnd_s (fun n => n == 1) rfl
    have hs : {e | (fun n => n == 1) (m.facesOn e).ncard = true} = m.boundaryEdges := by
      ext e; simp [boundaryEdges]
    rw [hs] at this; exact this
  have h_nm : ListsWithFaces ((check m).nonManifold.map Report.unordered) m.nonManifoldEdges
      m.facesOn := by
    rw [c_nm]
    have := listsWithFaces_unordered m (P := fun n => decide (3 ≤ n)) rfl <|
      listsWithFaces_sidesWhere m edgeKeys edgeKeys_snd (facesOnKey m) (fun _ _ => mem_sides m)
        hnd_s (fun n => decide (3 ≤ n)) rfl
    have hs : {e | (fun n => decide (3 ≤ n)) (m.facesOn e).ncard = true} = m.nonManifoldEdges := by
      ext e; simp [nonManifoldEdges]
    rw [hs] at this; exact this
  have h_mis : ListsWithFaces (check m).misoriented m.misorientedEdges m.facesAlong := by
    rw [c_mis]
    have := listsWithFaces_sidesWhere m Face.directedEdges directedEdges_snd m.facesAlong
      (fun _ _ => mem_directedSides m) hnd_d (fun n => decide (2 ≤ n)) rfl
    have hs : {d | (fun n => decide (2 ≤ n)) (m.facesAlong d).ncard = true} =
        m.misorientedEdges := by
      ext d; simp [misorientedEdges]
    rw [hs] at this; exact this
  -- the verdicts
  have v1 : (check m).check1 = true ↔ m.IndicesValid := by
    rw [indicesValid_iff, ← isEmpty_iff h_oor, ← isEmpty_iff h_rep, Report.check1,
      Bool.and_eq_true]
  have v2 : (check m).check2 = true ↔ m.NoDegenerateFaces := by
    rw [noDegenerateFaces_iff, ← isEmpty_iff h_deg, Report.check2]
  have e_bnd : (check m).boundary.isEmpty = true ↔ m.boundaryEdges = ∅ := by
    rw [← isEmpty_iff' h_bnd]; simp
  have e_nm : (check m).nonManifold.isEmpty = true ↔ m.nonManifoldEdges = ∅ := by
    rw [← isEmpty_iff' h_nm]; simp
  have v3 : (check m).check3 = true ↔ m.EdgeManifold := by
    rw [edgeManifold_iff, ← e_bnd, ← e_nm, Report.check3, Bool.and_eq_true]
  have v4 : (check m).check4 = true ↔ m.OrientationConsistent := by
    rw [orientationConsistent_iff, ← isEmpty_iff' h_mis, Report.check4]
  have v5 : (check m).check5 = true ↔ m.Watertight := by
    rw [Watertight, Report.check5, ← v1, ← v2, ← v3, ← v4, ← e_bnd]
    simp only [Bool.and_eq_true, and_assoc]
  have h_si : ListsExactly (check m).selfIntersections m.selfIntersections :=
    selfIntersections_spec m
  have v6 : (check m).check6 = true ↔ m.NoSelfIntersection := by
    rw [NoSelfIntersection, ← isEmpty_iff h_si, Report.check6]
  have h_pin : ListsExactly (check m).pinched m.pinchedVertices :=
    c_pin ▸ pinched_spec m
  have v7 : (check m).check7 = true ↔ m.NoPinchedVertices := by
    rw [NoPinchedVertices, ← isEmpty_iff h_pin, Report.check7]
  have h_vol : (check m).volumeSign = qsign m.volume6 := volumeSign_spec m
  have v8 : (check m).check8 = true ↔ m.Outward := by
    rw [Report.check8, h_vol, Mesh.Outward, qsign]
    split_ifs with h1 h2 <;> simp_all
  have vok : (check m).ok = true ↔
      m.Watertight ∧ m.NoSelfIntersection ∧ m.NoPinchedVertices ∧ m.Outward := by
    rw [Report.ok, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, v5, v6, v7, v8]
    simp only [and_assoc]
  exact ⟨v1, v2, v3, v4, v5, v6, v7, v8, vok, h_vol, h_oor, h_rep, h_deg, h_bnd, h_nm, h_mis,
    h_si, h_pin, isolated_spec m⟩

/-- Soundness and completeness of the overall verdict, spelled out. -/
theorem check_ok_iff : (check m).ok = true ↔
    m.Watertight ∧ m.NoSelfIntersection ∧ m.NoPinchedVertices ∧ m.Outward :=
  (check_correct m).2.2.2.2.2.2.2.2.1

/-! ## At most `n` pairs listed by check 6 -/

/-- `checkCapped` gives `check`'s report with check 6's list cut to its first `n` pairs, and
says whether pairs were left out. -/
theorem checkCapped_eq (n : ℕ) :
    checkCapped m n = ({ check m with selfIntersections := (check m).selfIntersections.take n },
      decide (n < (check m).selfIntersections.length)) := by
  rw [checkCapped, selfIntersectionsCapped_eq]; rfl

/-- When no pair was left out, the report is `check`'s, so `check_correct` holds for it. -/
theorem checkCapped_complete (n : ℕ) (h : (checkCapped m n).2 = false) :
    (checkCapped m n).1 = check m := by
  rw [checkCapped_eq] at h ⊢
  simp only [decide_eq_false_iff_not, not_lt] at h
  simp only [List.take_of_length_le h]

/-- Every pair listed intersects. -/
theorem checkCapped_sound (n : ℕ) {d : ℕ × ℕ} (h : d ∈ (checkCapped m n).1.selfIntersections) :
    d ∈ m.selfIntersections := by
  rw [checkCapped_eq] at h
  exact ((selfIntersections_spec m).2 d).mp (List.mem_of_mem_take h)

/-- With `n ≥ 1` the verdict is `check`'s. -/
theorem checkCapped_ok (n : ℕ) (hn : 0 < n) : (checkCapped m n).1.ok = (check m).ok := by
  rw [checkCapped_eq]
  have h6 : ((check m).selfIntersections.take n).isEmpty = (check m).selfIntersections.isEmpty := by
    cases (check m).selfIntersections with
    | nil => simp
    | cons x xs => obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; rfl
  simp only [Report.ok, Report.check1, Report.check2, Report.check3, Report.check4,
    Report.check5, Report.check6, Report.check7, Report.check8, h6]

end Certimesh.Check
