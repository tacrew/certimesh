import MeshCheck.Proofs.SpecLemmas
import MeshCheck.Proofs.Group

/-!
# The main theorem: `check` is correct

    theorem check_correct (m : Mesh) : (check m).Correct m
-/

namespace MeshCheck.Check

open Spec Mesh

variable (m : Mesh)

/-! ## Face numbers -/

theorem mem_numbered {f : Face} {k : ℕ} : (f, k) ∈ numbered m ↔ m.face k = some f := by
  simp only [numbered, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨f', i⟩, h, rfl, rfl⟩
    exact List.mem_zipIdx_iff_getElem?.mp h
  · intro h
    cases k with
    | zero => simp [Mesh.face] at h
    | succ i => exact ⟨(f, i), List.mem_zipIdx_iff_getElem?.mpr h, rfl, rfl⟩

theorem numbered_snd_nodup : ((numbered m).map Prod.snd).Nodup := by
  have : (numbered m).map Prod.snd = (m.faces.zipIdx.map Prod.snd).map (· + 1) := by
    simp only [numbered, List.map_map]; rfl
  rw [this, List.zipIdx_map_snd 0]
  exact (List.nodup_range' (s := 0)).map (fun _ _ h => by omega)

theorem facesWhere_spec (p : Face → Bool) :
    ListsExactly (facesWhere m p) {k | ∃ f, m.face k = some f ∧ p f = true} := by
  refine ⟨(numbered_snd_nodup m).sublist (List.filter_sublist.map _), fun k => ?_⟩
  simp only [facesWhere, List.mem_map, List.mem_filter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨f, k⟩, ⟨h, hp⟩, rfl⟩; exact ⟨f, (mem_numbered m).mp h, hp⟩
  · rintro ⟨f, h, hp⟩; exact ⟨(f, k), ⟨(mem_numbered m).mpr h, hp⟩, rfl⟩

/-! ## Boolean tests agree with the spec -/

theorem allInRange_iff (f : Face) : allInRange m.vertices.length f = true ↔
    m.InRange f.a ∧ m.InRange f.b ∧ m.InRange f.c := by
  simp [allInRange, inRange, Mesh.InRange, and_assoc]

theorem distinct_iff (f : Face) : distinct f = true ↔ f.Distinct := by
  simp [distinct, Face.Distinct, and_assoc]

theorem indexValid_iff (f : Face) : indexValid m.vertices.length f = true ↔ m.IndexValid f := by
  simp only [indexValid, Bool.and_eq_true, allInRange_iff, distinct_iff, Mesh.IndexValid, and_assoc]

theorem vertexAt_toArray (i : ℕ) : vertexAt m.vertices.toArray i = m.vertex i := by
  cases i <;> simp [vertexAt, Mesh.vertex]

theorem degenerate_iff (f : Face) : degenerate m.vertices.toArray f = true ↔ m.Degenerate f := by
  simp only [degenerate, vertexAt_toArray, Mesh.Degenerate]
  rcases m.vertex f.a with _ | p <;> rcases m.vertex f.b with _ | q <;>
    rcases m.vertex f.c with _ | r <;> simp

/-! ## Sides of faces -/

theorem edges_nodup {f : Face} (h : f.Distinct) : f.edges.Nodup := by
  obtain ⟨hab, hbc, hac⟩ := h
  simp [Face.edges]
  omega

theorem directedEdges_nodup {f : Face} (h : f.Distinct) : f.directedEdges.Nodup := by
  obtain ⟨hab, hbc, hac⟩ := h
  simp [Face.directedEdges]
  omega

/-- Each listed face contributes each of its distinct keys once, so the numbers paired with any
key are distinct. -/
theorem entries_flatMap_nodup {κ : Type} [BEq κ] [LawfulBEq κ] (xs : List (Face × ℕ))
    (g : Face → List κ) (hk : (xs.map Prod.snd).Nodup) (hg : ∀ x ∈ xs, (g x.1).Nodup) (e : κ) :
    (entries (xs.flatMap fun x => (g x.1).map (·, x.2)) e).Nodup := by
  induction xs with
  | nil => simp [entries]
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hk
    have hfirst : entries ((g x.1).map (·, x.2)) e = ((g x.1).filter (· == e)).map fun _ => x.2 := by
      simp [entries, List.filter_map, Function.comp_def, List.map_map]
    have hlen : ((g x.1).filter (· == e)).length ≤ 1 := by
      rw [← List.count_eq_length_filter]
      exact List.nodup_iff_count_le_one.mp (hg x (List.mem_cons_self ..)) e
    rw [List.flatMap_cons]
    simp only [entries, List.filter_append, List.map_append] at ih ⊢
    rw [List.nodup_append]
    refine ⟨?_, ih hk.2 fun y hy => hg y (List.mem_cons_of_mem _ hy), ?_⟩
    · change (entries ((g x.1).map (·, x.2)) e).Nodup
      rw [hfirst]
      match h : (g x.1).filter (· == e) with
      | [] => simp
      | [_] => simp
      | _ :: _ :: _ => rw [h] at hlen; simp at hlen
    · intro a ha b hb hab
      change a ∈ entries ((g x.1).map (·, x.2)) e at ha
      rw [hfirst] at ha
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp ha
      subst hab
      obtain ⟨⟨e', k⟩, hmem, hk'⟩ := List.mem_map.mp hb
      simp only [List.mem_filter, List.mem_flatMap, List.mem_map] at hmem
      obtain ⟨⟨y, hy, ⟨_, -, hyk⟩⟩, -⟩ := hmem
      simp only [Prod.mk.injEq] at hyk
      exact hk.1 (List.mem_map.mpr ⟨y, hy, by simp_all⟩)

theorem good_snd_nodup :
    (((numbered m).filter fun x => indexValid m.vertices.length x.1).map Prod.snd).Nodup :=
  (numbered_snd_nodup m).sublist (List.filter_sublist.map _)

theorem mem_good {x : Face × ℕ} :
    x ∈ (numbered m).filter (fun x => indexValid m.vertices.length x.1) ↔
      m.face x.2 = some x.1 ∧ m.IndexValid x.1 := by
  rw [List.mem_filter, ← mem_numbered, indexValid_iff]

theorem mem_good_distinct {x : Face × ℕ}
    (h : x ∈ (numbered m).filter (fun x => indexValid m.vertices.length x.1)) : x.1.Distinct :=
  ((mem_good m).mp h).2.2.2.2

theorem mem_sides {e : Sym2 ℕ} {k : ℕ} : (e, k) ∈ sides m.vertices.length m ↔ k ∈ m.facesOn e := by
  simp only [sides, List.mem_flatMap, List.mem_map, Prod.mk.injEq, mem_good, facesOn,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨f, k'⟩, ⟨hf, hv⟩, e', he, rfl, rfl⟩; exact ⟨f, hf, hv, he⟩
  · rintro ⟨f, hf, hv, he⟩; exact ⟨(f, k), ⟨hf, hv⟩, e, he, rfl, rfl⟩

theorem mem_directedSides {d : ℕ × ℕ} {k : ℕ} : (d, k) ∈ directedSides m.vertices.length m ↔ k ∈ m.facesAlong d := by
  simp only [directedSides, List.mem_flatMap, List.mem_map, Prod.mk.injEq, mem_good, facesAlong,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨f, k'⟩, ⟨hf, hv⟩, d', hd, rfl, rfl⟩; exact ⟨f, hf, hv, hd⟩
  · rintro ⟨f, hf, hv, hd⟩; exact ⟨(f, k), ⟨hf, hv⟩, d, hd, rfl, rfl⟩

/-! ## Grouped lists are exact -/

theorem listsWithFaces_groups {κ : Type} [BEq κ] [LawfulBEq κ] [Hashable κ]
    (xs : List (κ × ℕ)) (S : κ → Set ℕ) (hS : ∀ e k, (e, k) ∈ xs ↔ k ∈ S e)
    (hnd : ∀ e, (entries xs e).Nodup) (P : ℕ → Bool) (hP : P 0 = false)
    (le : κ × List ℕ → κ × List ℕ → Bool) :
    ListsWithFaces (((groups xs).filter fun x => P x.2.length).mergeSort le)
      {e | P (S e).ncard = true} S := by
  have hset : ∀ e, S e = ↑(entries xs e).toFinset := fun e => by
    ext k; simp [mem_entries, hS]
  have hcard : ∀ e, (S e).ncard = (entries xs e).length := fun e => by
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (hnd e)]
  have hperm := List.mergeSort_perm ((groups xs).filter fun x => P x.2.length) le
  refine ⟨⟨?_, fun e => ?_⟩, fun p hp => ?_⟩
  · exact (hperm.map _).nodup_iff.mpr ((groups_keys_nodup xs).sublist (List.filter_sublist.map _))
  · rw [(hperm.map _).mem_iff]
    simp only [List.mem_map, List.mem_filter, Set.mem_ofPred_eq, hcard]
    constructor
    · rintro ⟨⟨e', ks⟩, ⟨hmem, hp⟩, rfl⟩
      obtain ⟨-, rfl⟩ := mem_groups.mp hmem
      simpa [(List.mergeSort_perm _ _).length_eq] using hp
    · intro hp
      have hne : entries xs e ≠ [] := by
        intro h; rw [h] at hp; simp [hP] at hp
      exact ⟨(e, (entries xs e).reverse.mergeSort), ⟨mem_groups.mpr ⟨hne, rfl⟩,
        by simpa [(List.mergeSort_perm _ _).length_eq] using hp⟩, rfl⟩
  · rw [hperm.mem_iff, List.mem_filter] at hp
    obtain ⟨e, ks⟩ := p
    obtain ⟨-, rfl⟩ := mem_groups.mp hp.1
    have hp' := (List.mergeSort_perm (entries xs e).reverse (fun a b => decide (a ≤ b)))
    refine ⟨hp'.nodup_iff.mpr (List.nodup_reverse.mpr (hnd e)), fun k => ?_⟩
    rw [hp'.mem_iff, List.mem_reverse, mem_entries, hS]

/-! ## Isolated vertices -/

theorem mem_used (i : ℕ) :
    (usedVertices m).contains i = true ↔ ∃ f ∈ m.faces, i = f.a ∨ i = f.b ∨ i = f.c := by
  simp [usedVertices]

theorem isolated_spec : ListsExactly (isolated m.vertices.length m) m.isolatedVertices := by
  refine ⟨(List.nodup_range' (s := 1)).sublist List.filter_sublist, fun i => ?_⟩
  have hu := mem_used m i
  simp only [isolated, List.mem_filter, List.mem_range'_1, Bool.not_eq_true',
    Mesh.isolatedVertices, Mesh.InRange, Set.mem_ofPred_eq]
  rw [← Bool.not_eq_true, hu]
  simp only [not_exists, not_and, not_or]
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨h1, by omega⟩, fun f hf => h f hf⟩
  · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨h1, by omega⟩, fun f hf => h f hf⟩

/-! ## Verdicts from lists -/

theorem isEmpty_iff {α : Type} {l : List α} {s : Set α} (h : ListsExactly l s) :
    l.isEmpty = true ↔ s = ∅ := by
  rw [List.isEmpty_iff, Set.eq_empty_iff_forall_notMem, List.eq_nil_iff_forall_not_mem]
  exact forall_congr' fun x => not_congr (h.2 x)

theorem isEmpty_iff' {α : Type} {l : List (α × List ℕ)} {s : Set α} {F : α → Set ℕ}
    (h : ListsWithFaces l s F) : l.isEmpty = true ↔ s = ∅ := by
  rw [← isEmpty_iff h.1]; simp

/-! ## The main theorem -/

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
      indexValid m.vertices.length f && degenerate m.vertices.toArray f
    have hs : {k | ∃ f, m.face k = some f ∧
        (indexValid m.vertices.length f && degenerate m.vertices.toArray f) = true} =
        m.degenerateFaces := by
      ext k; simp [degenerateFaces, indexValid_iff, degenerate_iff]
    rw [hs] at h; exact h
  have hnd_s : ∀ e, (entries (sides m.vertices.length m) e).Nodup :=
    entries_flatMap_nodup _ Face.edges (good_snd_nodup m)
      fun x hx => edges_nodup (mem_good_distinct m hx)
  have hnd_d : ∀ d, (entries (directedSides m.vertices.length m) d).Nodup :=
    entries_flatMap_nodup _ Face.directedEdges (good_snd_nodup m)
      fun x hx => directedEdges_nodup (mem_good_distinct m hx)
  have h_bnd : ListsWithFaces (check m).boundary m.boundaryEdges m.facesOn := by
    have := listsWithFaces_groups (sides m.vertices.length m) m.facesOn (fun _ _ => mem_sides m) hnd_s
      (fun n => n == 1) rfl
      (fun x y => pairLe (sorted x.1) (sorted y.1))
    have hs : {e | (fun n => n == 1) (m.facesOn e).ncard = true} = m.boundaryEdges := by
      ext e; simp [boundaryEdges]
    rw [hs] at this; exact this
  have h_nm : ListsWithFaces (check m).nonManifold m.nonManifoldEdges m.facesOn := by
    have := listsWithFaces_groups (sides m.vertices.length m) m.facesOn (fun _ _ => mem_sides m) hnd_s
      (fun n => decide (3 ≤ n)) rfl
      (fun x y => pairLe (sorted x.1) (sorted y.1))
    have hs : {e | (fun n => decide (3 ≤ n)) (m.facesOn e).ncard = true} = m.nonManifoldEdges := by
      ext e; simp [nonManifoldEdges]
    rw [hs] at this; exact this
  have h_mis : ListsWithFaces (check m).misoriented m.misorientedEdges m.facesAlong := by
    have := listsWithFaces_groups (directedSides m.vertices.length m) m.facesAlong
      (fun _ _ => mem_directedSides m) hnd_d (fun n => decide (2 ≤ n)) rfl
      (fun x y => pairLe x.1 y.1)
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
  have v3 : (check m).check3 = true ↔ m.EdgeManifold := by
    rw [edgeManifold_iff, ← isEmpty_iff' h_bnd, ← isEmpty_iff' h_nm, Report.check3,
      Bool.and_eq_true]
  have v4 : (check m).check4 = true ↔ m.OrientationConsistent := by
    rw [orientationConsistent_iff, ← isEmpty_iff' h_mis, Report.check4]
  have v5 : (check m).check5 = true ↔ m.Watertight := by
    rw [Watertight, Report.check5, ← v1, ← v2, ← v3, ← v4, ← isEmpty_iff' h_bnd]
    simp only [Bool.and_eq_true, and_assoc]
  exact ⟨v1, v2, v3, v4, v5, h_oor, h_rep, h_deg, h_bnd, h_nm, h_mis, isolated_spec m⟩

/-- Soundness and completeness of the overall verdict, spelled out. -/
theorem check_ok_iff : (check m).ok = true ↔ m.Watertight := (check_correct m).2.2.2.2.1

end MeshCheck.Check
