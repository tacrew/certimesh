-- SPDX-License-Identifier: GPL-3.0-or-later
import Certimesh.Spec.Report

/-!
# Facts about the spec alone

Each verdict is equivalent to its list of violations being empty, and the "no boundary edge"
clause of `Watertight` follows from `EdgeManifold`.
-/

namespace Certimesh.Spec.Mesh

variable (m : Mesh)

theorem mem_faces_iff {f : Face} : f ∈ m.faces ↔ ∃ k, m.face k = some f := by
  rw [List.mem_iff_getElem?]
  constructor
  · rintro ⟨i, h⟩; exact ⟨i + 1, h⟩
  · rintro ⟨k, h⟩
    cases k with
    | zero => simp [Mesh.face] at h
    | succ i => exact ⟨i, h⟩

theorem le_length_of_face {k : ℕ} {f : Face} (h : m.face k = some f) : k ≤ m.faces.length := by
  cases k with
  | zero => simp [Mesh.face] at h
  | succ i =>
    have := (List.getElem?_eq_some_iff.mp h).1
    omega

theorem facesOn_finite (e : Sym2 ℕ) : (m.facesOn e).Finite :=
  (Set.finite_le_nat m.faces.length).subset fun _ ⟨_, hf, _⟩ => m.le_length_of_face hf

theorem indicesValid_iff :
    m.IndicesValid ↔ m.outOfRangeFaces = ∅ ∧ m.repeatedIndexFaces = ∅ := by
  simp only [IndicesValid, IndexValid, outOfRangeFaces, repeatedIndexFaces,
    Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq, mem_faces_iff]
  constructor
  · intro h
    refine ⟨fun k ⟨f, hf, hn⟩ => ?_, fun k ⟨f, hf, hn⟩ => ?_⟩
    · obtain ⟨ha, hb, hc, -⟩ := h f ⟨k, hf⟩; exact hn ⟨ha, hb, hc⟩
    · exact hn (h f ⟨k, hf⟩).2.2.2
  · rintro ⟨h1, h2⟩ f ⟨k, hf⟩
    have r := not_not.mp fun hn => h1 k ⟨f, hf, hn⟩
    exact ⟨r.1, r.2.1, r.2.2, not_not.mp fun hn => h2 k ⟨f, hf, hn⟩⟩

theorem noDegenerateFaces_iff : m.NoDegenerateFaces ↔ m.degenerateFaces = ∅ := by
  simp only [NoDegenerateFaces, degenerateFaces, Set.eq_empty_iff_forall_notMem,
    Set.mem_ofPred_eq, mem_faces_iff]
  constructor
  · rintro h k ⟨f, hf, hv, hd⟩; exact h f ⟨k, hf⟩ hv hd
  · rintro h f ⟨k, hf⟩ hv hd; exact h k ⟨f, hf, hv, hd⟩

theorem edgeManifold_iff :
    m.EdgeManifold ↔ m.boundaryEdges = ∅ ∧ m.nonManifoldEdges = ∅ := by
  simp only [EdgeManifold, edges, boundaryEdges, nonManifoldEdges,
    Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · have := h e (Set.nonempty_of_ncard_ne_zero (by omega)); omega
    · have := h e (Set.nonempty_of_ncard_ne_zero (by omega)); omega
  · rintro ⟨h1, h3⟩ e he
    have := (Set.ncard_pos (m.facesOn_finite e)).mpr he
    have := h1 e
    have := h3 e
    omega

theorem orientationConsistent_iff : m.OrientationConsistent ↔ m.misorientedEdges = ∅ := by
  simp only [OrientationConsistent, misorientedEdges, Set.eq_empty_iff_forall_notMem,
    Set.mem_ofPred_eq, not_le]
  exact forall_congr' fun _ => Nat.lt_succ_iff.symm

/-- The last clause of `Watertight` is implied by `EdgeManifold`. -/
theorem watertight_iff : m.Watertight ↔
    m.IndicesValid ∧ m.NoDegenerateFaces ∧ m.EdgeManifold ∧ m.OrientationConsistent := by
  unfold Watertight
  constructor
  · rintro ⟨h1, h2, h3, h4, -⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4, ((m.edgeManifold_iff).mp h3).1⟩

end Certimesh.Spec.Mesh
