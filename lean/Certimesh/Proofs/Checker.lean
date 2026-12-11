-- SPDX-License-Identifier: GPL-3.0-or-later
import Certimesh.Proofs.SpecLemmas
import Certimesh.Proofs.Runs
import Certimesh.Proofs.Par

/-!
# Checks 1–5 and the warning are computed exactly

Lemmas for the main theorem (`Proofs/Main.lean`).
-/

namespace Certimesh.Check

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
  rw [facesWhere, parFilter_eq]
  refine ⟨(numbered_snd_nodup m).sublist (List.filter_sublist.map _), fun k => ?_⟩
  simp only [List.mem_map, List.mem_filter, Set.mem_ofPred_eq]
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

theorem degenerate_iff (f : Face) : degenerate (vertexAt m.vertices.toArray) f = true ↔ m.Degenerate f := by
  simp only [degenerate, vertexAt_toArray, Mesh.Degenerate]
  rcases m.vertex f.a with _ | p <;> rcases m.vertex f.b with _ | q <;>
    rcases m.vertex f.c with _ | r <;> simp

/-! ## Sides of faces -/

theorem edgeKeys_nodup {f : Face} (h : f.Distinct) : (edgeKeys f).Nodup := by
  obtain ⟨hab, hbc, hac⟩ := h
  simp [edgeKeys, spair]
  omega

/-- The sorted pairs of `edgeKeys` are the sides of `Face.edges`. -/
theorem mem_edgeKeys {f : Face} {e : ℕ × ℕ} : e ∈ edgeKeys f ↔ e.1 ≤ e.2 ∧ s(e.1, e.2) ∈ f.edges := by
  obtain ⟨u, v⟩ := e
  simp only [edgeKeys, spair, Face.edges, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, Sym2.eq_iff]
  omega

theorem directedEdges_nodup {f : Face} (h : f.Distinct) : f.directedEdges.Nodup := by
  obtain ⟨hab, hbc, hac⟩ := h
  simp [Face.directedEdges]
  omega

/-- Each listed face contributes each of its distinct keys once, so the numbers paired with any
key are distinct. -/
theorem entries_flatMap_nodup {α κ : Type} [BEq κ] [LawfulBEq κ] (xs : List (α × ℕ))
    (g : α → List κ) (hk : (xs.map Prod.snd).Nodup) (hg : ∀ x ∈ xs, (g x.1).Nodup) (e : κ) :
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

/-- The faces on the edge named by the sorted pair `e` (none if `e` is not sorted). -/
def facesOnKey (e : ℕ × ℕ) : Set ℕ := {k | e.1 ≤ e.2 ∧ k ∈ m.facesOn s(e.1, e.2)}

/-- `(e, k)` for each side `e` of each index-valid face `k` (`n` = number of vertices): the
list the sorted array of packed sides stands for. -/
def sides (n : ℕ) (m : Mesh) : List ((ℕ × ℕ) × ℕ) :=
  ((numbered m).filter (fun x => indexValid n x.1)).flatMap
    fun x => (edgeKeys x.1).map (·, x.2)

/-- `(d, k)` for each directed side `d` of each index-valid face `k`, likewise. -/
def directedSides (n : ℕ) (m : Mesh) : List ((ℕ × ℕ) × ℕ) :=
  ((numbered m).filter (fun x => indexValid n x.1)).flatMap
    fun x => x.1.directedEdges.map (·, x.2)

theorem mem_sides {e : ℕ × ℕ} {k : ℕ} : (e, k) ∈ sides m.vertices.length m ↔ k ∈ facesOnKey m e := by
  simp only [sides, List.mem_flatMap, List.mem_map, Prod.mk.injEq, mem_good, facesOnKey,
    facesOn, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨f, k'⟩, ⟨hf, hv⟩, e', he, rfl, rfl⟩
    obtain ⟨hle, hmem⟩ := mem_edgeKeys.mp he
    exact ⟨hle, f, hf, hv, hmem⟩
  · rintro ⟨hle, f, hf, hv, he⟩
    exact ⟨(f, k), ⟨hf, hv⟩, e, mem_edgeKeys.mpr ⟨hle, he⟩, rfl, rfl⟩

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

/-! ## Sides grouped by sorting -/

/-- Face numbers are at most the number of faces. -/
theorem good_lt {x : Face × ℕ}
    (hx : x ∈ (numbered m).filter fun x => indexValid m.vertices.length x.1) :
    x.2 < m.faces.length + 1 := by
  obtain ⟨hf, -⟩ := (mem_good m).mp hx
  obtain ⟨f, k⟩ := x
  cases k with
  | zero => simp [Mesh.face] at hf
  | succ i =>
    simp only [Mesh.face] at hf
    have := (List.getElem?_eq_some_iff.mp hf).1
    simp only; omega

/-- Packed sides fit: their second vertex is at most the number of vertices, their face number
at most the number of faces. -/
theorem sides_bounds (key : Face → List (ℕ × ℕ))
    (hkey : ∀ f : Face, ∀ e ∈ key f, e.2 = f.a ∨ e.2 = f.b ∨ e.2 = f.c) :
    ∀ p ∈ ((numbered m).filter fun x => indexValid m.vertices.length x.1).flatMap
      (fun x => (key x.1).map (·, x.2)),
      p.1.2 < m.vertices.length + 1 ∧ p.2 < m.faces.length + 1 := by
  intro p hp
  simp only [List.mem_flatMap, List.mem_map] at hp
  obtain ⟨x, hx, e, he, rfl⟩ := hp
  obtain ⟨hf, hv⟩ := (mem_good m).mp hx
  obtain ⟨⟨-, ha⟩, ⟨-, hb⟩, ⟨-, hc⟩, -⟩ := hv
  refine ⟨?_, good_lt m hx⟩
  rcases hkey x.1 e he with h | h | h <;> simp only [h] <;> omega

theorem edgeKeys_snd (f : Face) : ∀ e ∈ edgeKeys f, e.2 = f.a ∨ e.2 = f.b ∨ e.2 = f.c := by
  intro e he
  simp only [edgeKeys, spair, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> simp only <;> omega

theorem directedEdges_snd (f : Face) :
    ∀ e ∈ f.directedEdges, e.2 = f.a ∨ e.2 = f.b ∨ e.2 = f.c := by
  intro e he
  simp only [Face.directedEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> simp

/-- The sides on a number of faces satisfying `P`, as `check` lists them from the sorted
array of packed sides, are exactly the sides `e` with `P (S e).ncard`, each with exactly its
faces `S e`. -/
theorem listsWithFaces_sidesWhere (key : Face → List (ℕ × ℕ))
    (hkey : ∀ f : Face, ∀ e ∈ key f, e.2 = f.a ∨ e.2 = f.b ∨ e.2 = f.c) (S : ℕ × ℕ → Set ℕ)
    (hS : ∀ e k, (e, k) ∈ ((numbered m).filter fun x => indexValid m.vertices.length x.1).flatMap
      (fun x => (key x.1).map (·, x.2)) ↔ k ∈ S e)
    (hnd : ∀ e, (entries (((numbered m).filter fun x => indexValid m.vertices.length x.1).flatMap
      (fun x => (key x.1).map (·, x.2))) e).Nodup)
    (P : ℕ → Bool) (hP : P 0 = false) :
    ListsWithFaces (sidesWhere m.vertices.length m (sortedSides m.vertices.length m key) P)
      {e | P (S e).ncard = true} S := by
  rw [sidesWhere_sortedSides]
  exact listsWithFaces_runs _ _ _ (fun p hp => (sides_bounds m key hkey p hp).1)
    (fun p hp => (sides_bounds m key hkey p hp).2) S hS hnd P hP

/-- Renaming the keys of a list by a map that is one-to-one on them. -/
theorem listsWithFaces_map {α β : Type} {l : List (α × List ℕ)} {S : Set α} {F : α → Set ℕ}
    {T : Set β} {G : β → Set ℕ} (φ : α → β)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, φ a = φ b → a = b)
    (hT : ∀ y, y ∈ T ↔ ∃ a ∈ S, φ a = y)
    (hF : ∀ a ∈ S, F a = G (φ a))
    (h : ListsWithFaces l S F) :
    ListsWithFaces (l.map fun x => (φ x.1, x.2)) T G := by
  obtain ⟨⟨hnd, hmem⟩, hfaces⟩ := h
  have hin : ∀ x ∈ l, x.1 ∈ S := fun x hx => (hmem _).mp (List.mem_map_of_mem hx)
  refine ⟨⟨?_, fun y => ?_⟩, fun p hp => ?_⟩
  · have he : (l.map fun x => (φ x.1, x.2)).map Prod.fst = (l.map Prod.fst).map φ := by
      simp [List.map_map, Function.comp_def]
    rw [he]
    exact hnd.map_on fun a ha b hb hab => hinj a ((hmem a).mp ha) b ((hmem b).mp hb) hab
  · rw [hT]
    simp only [List.map_map, Function.comp_def, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.1, hin x hx, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((hmem a).mpr ha)
      exact ⟨x, hx, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    rw [← hF _ (hin x hx)]
    exact hfaces x hx

/-- From edges as sorted pairs to edges as unordered pairs. -/
theorem listsWithFaces_unordered {l : List ((ℕ × ℕ) × List ℕ)} {P : ℕ → Bool} (hP : P 0 = false)
    (h : ListsWithFaces l {e | P (facesOnKey m e).ncard = true} (facesOnKey m)) :
    ListsWithFaces (l.map Report.unordered) {e | P (m.facesOn e).ncard = true} m.facesOn := by
  have hle : ∀ e : ℕ × ℕ, P (facesOnKey m e).ncard = true → e.1 ≤ e.2 := by
    intro e he
    by_contra hlt
    have h0 : facesOnKey m e = ∅ := by ext k; simp [facesOnKey, hlt]
    rw [h0, Set.ncard_empty, hP] at he
    exact Bool.false_ne_true he
  have hF : ∀ e : ℕ × ℕ, e.1 ≤ e.2 → facesOnKey m e = m.facesOn s(e.1, e.2) := by
    intro e he; ext k; simp [facesOnKey, he]
  refine listsWithFaces_map (fun e => s(e.1, e.2)) (fun a ha b hb hab => ?_) (fun y => ?_)
    (fun a ha => hF a (hle a ha)) h
  · have h1 := hle a ha
    have h2 := hle b hb
    rcases Sym2.eq_iff.mp hab with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Prod.ext h3 h4
    · exact Prod.ext (by omega) (by omega)
  · induction y using Sym2.ind with
    | _ u v =>
      have hs : s(min u v, max u v) = s(u, v) := by
        rcases le_total u v with huv | huv
        · simp [min_eq_left huv, max_eq_right huv]
        · simp [min_eq_right huv, max_eq_left huv, Sym2.eq_swap]
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hy
        refine ⟨(min u v, max u v), ?_, hs⟩
        rw [hF _ (by dsimp only; omega)]
        simpa [hs] using hy
      · rintro ⟨a, ha, hau⟩
        rw [← hau, ← hF a (hle a ha)]
        exact ha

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

end Certimesh.Check
