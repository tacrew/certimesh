-- SPDX-License-Identifier: GPL-3.0-or-later
import Certimesh.Proofs.Checker
import Certimesh.Check.Fan

/-!
# Check 7 is correct

    theorem pinched_spec : ListsExactly (pinched m.vertices.length m) m.pinchedVertices

First for any fan list `L` (`fanSplit_iff`), then for the fans built from the mesh.
-/

namespace Certimesh.Check

open Spec Mesh

/-! ## Fans in general -/

section Fan

variable (L : List (ℕ × ℕ × ℕ))

/-- Two fan entries share one of their other corners. -/
def Shares (x y : ℕ × ℕ × ℕ) : Prop :=
  x.2.1 = y.2.1 ∨ x.2.1 = y.2.2 ∨ x.2.2 = y.2.1 ∨ x.2.2 = y.2.2

/-- Faces `k` and `k'` of the fan share another corner. -/
def FanAdj (k k' : ℕ) : Prop := ∃ x ∈ L, ∃ y ∈ L, x.1 = k ∧ y.1 = k' ∧ Shares x y

theorem fanAdj_symm {k k' : ℕ} (h : FanAdj L k k') : FanAdj L k' k := by
  obtain ⟨x, hx, y, hy, rfl, rfl, h⟩ := h
  refine ⟨y, hy, x, hx, rfl, rfl, ?_⟩
  unfold Shares at *
  rcases h with h | h | h | h <;> simp [h]

theorem mem_linkOf (R : Std.HashSet ℕ) (w : ℕ) : (linkOf L R).contains w = true ↔
    ∃ x ∈ L, R.contains x.1 = true ∧ (w = x.2.1 ∨ w = x.2.2) := by
  simp only [linkOf, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_flatMap,
    List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, and_assoc]

theorem mem_grow (R : Std.HashSet ℕ) (k : ℕ) : (grow L R).contains k = true ↔
    ∃ x ∈ L, x.1 = k ∧ (R.contains x.1 = true ∨ ∃ y ∈ L, R.contains y.1 = true ∧ Shares y x) := by
  simp only [grow, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map,
    List.mem_filter, Bool.or_eq_true, mem_linkOf]
  constructor
  · rintro ⟨x, ⟨hx, h⟩, rfl⟩
    refine ⟨x, hx, rfl, ?_⟩
    rcases h with (h | ⟨y, hy, hR, h⟩) | ⟨y, hy, hR, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨y, hy, hR, by unfold Shares; omega⟩
    · exact Or.inr ⟨y, hy, hR, by unfold Shares; omega⟩
  · rintro ⟨x, hx, rfl, h⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rcases h with h | ⟨y, hy, hR, h⟩
    · exact Or.inl (Or.inl h)
    · unfold Shares at h
      rcases h with h | h | h | h
      · exact Or.inl (Or.inr ⟨y, hy, hR, Or.inl h.symm⟩)
      · exact Or.inr ⟨y, hy, hR, Or.inl h.symm⟩
      · exact Or.inl (Or.inr ⟨y, hy, hR, Or.inr h.symm⟩)
      · exact Or.inr ⟨y, hy, hR, Or.inr h.symm⟩

/-- What `reach` keeps true: it holds the start face, and only faces reachable from it. -/
def ReachInv (k₀ : ℕ) (R : Std.HashSet ℕ) : Prop :=
  R.contains k₀ = true ∧ ∀ k, R.contains k = true → Relation.ReflTransGen (FanAdj L) k₀ k

/-- Fan entries that share another corner with an entry of `R` are in `R`. -/
def Closed (R : Std.HashSet ℕ) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, R.contains x.1 = true → Shares x y → R.contains y.1 = true

theorem grow_inv {k₀ : ℕ} (h₀ : ∃ x ∈ L, x.1 = k₀) {R : Std.HashSet ℕ} (h : ReachInv L k₀ R) :
    ReachInv L k₀ (grow L R) := by
  refine ⟨?_, fun k hk => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := h₀
    exact (mem_grow L R _).mpr ⟨x, hx, rfl, Or.inl h.1⟩
  · obtain ⟨x, hx, rfl, hR | ⟨y, hy, hR, hs⟩⟩ := (mem_grow L R k).mp hk
    · exact h.2 _ hR
    · exact (h.2 _ hR).tail ⟨y, hy, x, hx, rfl, rfl, hs⟩

theorem grow_mono (R : Std.HashSet ℕ) {x : ℕ × ℕ × ℕ} (hx : x ∈ L) (h : R.contains x.1 = true) :
    (grow L R).contains x.1 = true :=
  (mem_grow L R _).mpr ⟨x, hx, rfl, Or.inl h⟩

theorem closed_of_stable {R : Std.HashSet ℕ}
    (h : (L.all fun x => !(grow L R).contains x.1 || R.contains x.1) = true) : Closed L R := by
  intro x hx y hy hR hs
  have hg : (grow L R).contains y.1 = true := (mem_grow L R _).mpr ⟨y, hy, rfl, Or.inr ⟨x, hx, hR, hs⟩⟩
  have := List.all_eq_true.mp h y hy
  simpa [hg] using this

theorem countP_lt {p q : ℕ × ℕ × ℕ → Bool} {l : List (ℕ × ℕ × ℕ)} (h : ∀ x ∈ l, p x → q x)
    {x : ℕ × ℕ × ℕ} (hx : x ∈ l) (hq : q x = true) (hp : p x = false) : l.countP p < l.countP q := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.countP_cons, List.countP_cons]
    have hmono : l.countP p ≤ l.countP q :=
      List.countP_mono_left fun y hy hpy => h y (List.mem_cons_of_mem _ hy) hpy
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [hq, hp]; omega
    · have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hx
      have ha := h a List.mem_cons_self
      split_ifs <;> simp_all

theorem reach_spec {k₀ : ℕ} (h₀ : ∃ x ∈ L, x.1 = k₀) :
    ∀ (fuel : ℕ) (R : Std.HashSet ℕ), ReachInv L k₀ R →
      L.length ≤ L.countP (fun x => R.contains x.1) + fuel →
      ReachInv L k₀ (reach L fuel R) ∧ Closed L (reach L fuel R) := by
  intro fuel
  induction fuel with
  | zero =>
    intro R hR hc
    refine ⟨hR, fun x _ y hy _ _ => ?_⟩
    have hall := List.countP_eq_length.mp (le_antisymm (List.countP_le_length) (by simpa using hc))
    exact hall y hy
  | succ fuel ih =>
    intro R hR hc
    simp only [reach]
    split
    · exact ⟨hR, closed_of_stable L ‹_›⟩
    · rename_i hns
      apply ih _ (grow_inv L h₀ hR)
      rw [Bool.not_eq_true, List.all_eq_false] at hns
      obtain ⟨x, hx, hxs⟩ := hns
      have hg : (grow L R).contains x.1 = true := by
        cases h1 : (grow L R).contains x.1 <;> simp_all
      have hr : R.contains x.1 = false := by
        cases h1 : R.contains x.1 <;> simp_all
      have := countP_lt (fun y hy => grow_mono L R hy) hx hg hr
      omega

theorem fanAdj_rtg_symm {a b : ℕ} (h : Relation.ReflTransGen (FanAdj L) a b) :
    Relation.ReflTransGen (FanAdj L) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (fanAdj_symm L hbc) ih

/-- The general shape of `fanSplit` on a nonempty fan, with `R` the result of `reach`. -/
theorem split_iff_of_reach {x₀ : ℕ × ℕ × ℕ} (h₀ : x₀ ∈ L) {R : Std.HashSet ℕ}
    (hinv : ReachInv L x₀.1 R) (hcl : Closed L R) :
    (L.any fun y => !R.contains y.1) = true ↔
      ∃ x ∈ L, ∃ y ∈ L, ¬ Relation.ReflTransGen (FanAdj L) x.1 y.1 := by
  have hall : ∀ k, Relation.ReflTransGen (FanAdj L) x₀.1 k → R.contains k = true := by
    intro k hk
    induction hk with
    | refl => exact hinv.1
    | tail _ hab ih =>
      obtain ⟨x, hx, y, hy, rfl, rfl, hs⟩ := hab
      exact hcl x hx y hy ih hs
  have hiff : ∀ y ∈ L, R.contains y.1 = true ↔ Relation.ReflTransGen (FanAdj L) x₀.1 y.1 :=
    fun y _ => ⟨hinv.2 _, hall _⟩
  simp only [List.any_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨y, hy, hn⟩
    refine ⟨x₀, h₀, y, hy, fun h => ?_⟩
    have := (hiff y hy).mpr h
    simp_all
  · rintro ⟨x, hx, y, hy, hn⟩
    by_contra hc
    push Not at hc
    have hr : ∀ z ∈ L, Relation.ReflTransGen (FanAdj L) x₀.1 z.1 := fun z hz => by
      apply (hiff z hz).mp
      have := hc z hz
      cases h : R.contains z.1
      · rw [h] at this; exact absurd this (by decide)
      · rfl
    exact hn ((fanAdj_rtg_symm L (hr x hx)).trans (hr y hy))

theorem fanSplit_iff : fanSplit L = true ↔
    ∃ x ∈ L, ∃ y ∈ L, ¬ Relation.ReflTransGen (FanAdj L) x.1 y.1 := by
  cases L with
  | nil => simp [fanSplit]
  | cons x₀ L' =>
    have h₀ : ∃ x ∈ x₀ :: L', x.1 = x₀.1 := ⟨x₀, List.mem_cons_self, rfl⟩
    have hinit : ReachInv (x₀ :: L') x₀.1 ((∅ : Std.HashSet ℕ).insert x₀.1) := by
      refine ⟨by simp, fun k hk => ?_⟩
      simp only [Std.HashSet.contains_insert, Std.HashSet.contains_empty, Bool.or_false,
        beq_iff_eq] at hk
      exact hk ▸ Relation.ReflTransGen.refl
    obtain ⟨hinv, hcl⟩ := reach_spec (x₀ :: L') h₀ (L'.length + 1) _ hinit
      (by simp only [List.length_cons]; omega)
    exact split_iff_of_reach (x₀ :: L') List.mem_cons_self hinv hcl

end Fan

/-! ## The fans of the mesh -/

/-- `(v, (k, w₁, w₂))` for each corner `v` of each index-valid face `k`: all fan entries. -/
def corners (n : ℕ) (m : Mesh) : List (ℕ × ℕ × ℕ × ℕ) :=
  ((numbered m).filter (fun x => indexValid n x.1)).flatMap fun (f, k) =>
    [(f.a, k, f.b, f.c), (f.b, k, f.c, f.a), (f.c, k, f.a, f.b)]

/-- `(v, k)` for each corner `v` of each index-valid face `k`: what `packedCorners` packs. -/
def cornerKeys (n : ℕ) (m : Mesh) : List (ℕ × ℕ) :=
  ((numbered m).filter (fun x => indexValid n x.1)).flatMap fun x =>
    [x.1.a, x.1.b, x.1.c].map (·, x.2)

variable (m : Mesh)

theorem packedCorners_eq (n f : ℕ) :
    packedCorners n m f = ((cornerKeys n m).map fun p => p.1 * f + p.2).toArray := by
  suffices ∀ (l : List (Face × ℕ)) (acc : Array ℕ), l.foldl (fun acc x =>
      if indexValid n x.1 then
        [x.1.a, x.1.b, x.1.c].foldl (fun acc v => acc.push (v * f + x.2)) acc
      else acc) acc = acc ++ ((((l.filter fun x => indexValid n x.1).flatMap
        fun x => [x.1.a, x.1.b, x.1.c].map (·, x.2))).map fun p => p.1 * f + p.2).toArray by
    rw [packedCorners, this, cornerKeys]; simp
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro acc
    rw [List.foldl_cons, ih]
    split <;> simp_all

theorem mem_cornerKeys {v k : ℕ} : (v, k) ∈ cornerKeys m.vertices.length m ↔
    ∃ f, m.face k = some f ∧ m.IndexValid f ∧ (v = f.a ∨ v = f.b ∨ v = f.c) := by
  simp only [cornerKeys, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨f, k'⟩, hg, v', hv', rfl, rfl⟩
    obtain ⟨hf, hv⟩ := (mem_good m).mp hg
    exact ⟨f, hf, hv, by rcases hv' with rfl | rfl | rfl <;> simp⟩
  · rintro ⟨f, hf, hv, h⟩
    exact ⟨(f, k), (mem_good m).mpr ⟨hf, hv⟩, v, by rcases h with rfl | rfl | rfl <;> simp,
      rfl, rfl⟩

theorem faceAt_toArray (k : ℕ) : faceAt m.faces.toArray k = m.face k := by
  cases k <;> simp [faceAt, Mesh.face]

theorem mem_corners {v k w₁ w₂ : ℕ} : (v, k, w₁, w₂) ∈ corners m.vertices.length m ↔
    ∃ f, m.face k = some f ∧ m.IndexValid f ∧
      ((v = f.a ∧ w₁ = f.b ∧ w₂ = f.c) ∨ (v = f.b ∧ w₁ = f.c ∧ w₂ = f.a) ∨
        (v = f.c ∧ w₁ = f.a ∧ w₂ = f.b)) := by
  simp only [corners, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨f, k'⟩, hg, h⟩
    obtain ⟨hf, hv⟩ := (mem_good m).mp hg
    refine ⟨f, ?_, hv, ?_⟩ <;> rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      subst_vars <;> simp_all
  · rintro ⟨f, hf, hv, h⟩
    refine ⟨(f, k), (mem_good m).mpr ⟨hf, hv⟩, ?_⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> simp [h1, h2, h3]

section Vertex

variable {m} {v : ℕ} {L : List (ℕ × ℕ × ℕ)}
  (hL : ∀ x, x ∈ L ↔ (v, x) ∈ corners m.vertices.length m)
include hL

theorem facesOn_fan (w k : ℕ) :
    k ∈ m.facesOn s(v, w) ↔ ∃ x ∈ L, x.1 = k ∧ (w = x.2.1 ∨ w = x.2.2) := by
  simp only [facesOn, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, hv, he⟩
    simp only [Face.edges, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff] at he
    rcases he with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨(k, f.b, f.c), (hL _).mpr ((mem_corners m).mpr ⟨f, hf, hv, by simp⟩), rfl, by simp⟩
    · exact ⟨(k, f.c, f.a), (hL _).mpr ((mem_corners m).mpr ⟨f, hf, hv, by simp⟩), rfl, by simp⟩
    · exact ⟨(k, f.c, f.a), (hL _).mpr ((mem_corners m).mpr ⟨f, hf, hv, by simp⟩), rfl, by simp⟩
    · exact ⟨(k, f.a, f.b), (hL _).mpr ((mem_corners m).mpr ⟨f, hf, hv, by simp⟩), rfl, by simp⟩
    · exact ⟨(k, f.a, f.b), (hL _).mpr ((mem_corners m).mpr ⟨f, hf, hv, by simp⟩), rfl, by simp⟩
    · exact ⟨(k, f.b, f.c), (hL _).mpr ((mem_corners m).mpr ⟨f, hf, hv, by simp⟩), rfl, by simp⟩
  · rintro ⟨⟨k', w₁, w₂⟩, hx, rfl, hw⟩
    obtain ⟨f, hf, hv, h⟩ := (mem_corners m).mp ((hL _).mp hx)
    refine ⟨f, hf, hv, ?_⟩
    simp only [Face.edges, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff]
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases hw with rfl | rfl <;> simp

theorem adjacentAt_fan : m.AdjacentAt v = FanAdj L := by
  funext k k'
  apply propext
  simp only [AdjacentAt, facesOn_fan hL]
  constructor
  · rintro ⟨w, ⟨x, hx, rfl, hw⟩, ⟨y, hy, rfl, hw'⟩⟩
    refine ⟨x, hx, y, hy, rfl, rfl, ?_⟩
    unfold Shares
    rcases hw with rfl | rfl <;> rcases hw' with h | h <;> simp [h]
  · rintro ⟨x, hx, y, hy, rfl, rfl, hs⟩
    rcases hs with h | h | h | h
    · exact ⟨x.2.1, ⟨x, hx, rfl, Or.inl rfl⟩, ⟨y, hy, rfl, Or.inl h⟩⟩
    · exact ⟨x.2.1, ⟨x, hx, rfl, Or.inl rfl⟩, ⟨y, hy, rfl, Or.inr h⟩⟩
    · exact ⟨x.2.2, ⟨x, hx, rfl, Or.inr rfl⟩, ⟨y, hy, rfl, Or.inl h⟩⟩
    · exact ⟨x.2.2, ⟨x, hx, rfl, Or.inr rfl⟩, ⟨y, hy, rfl, Or.inr h⟩⟩

theorem facesAt_fan (k : ℕ) : k ∈ m.facesAt v ↔ ∃ x ∈ L, x.1 = k := by
  simp only [facesAt, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, hv, h⟩
    rcases h with rfl | rfl | rfl
    · exact ⟨(k, f.b, f.c), (hL _).mpr ((mem_corners m).mpr ⟨f, hf, hv, by simp⟩), rfl⟩
    · exact ⟨(k, f.c, f.a), (hL _).mpr ((mem_corners m).mpr ⟨f, hf, hv, by simp⟩), rfl⟩
    · exact ⟨(k, f.a, f.b), (hL _).mpr ((mem_corners m).mpr ⟨f, hf, hv, by simp⟩), rfl⟩
  · rintro ⟨⟨k', w₁, w₂⟩, hx, rfl⟩
    obtain ⟨f, hf, hv, h⟩ := (mem_corners m).mp ((hL _).mp hx)
    refine ⟨f, hf, hv, ?_⟩
    rcases h with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> simp

theorem pinched_fan : v ∈ m.pinchedVertices ↔ fanSplit L = true := by
  rw [fanSplit_iff, ← adjacentAt_fan hL]
  simp only [pinchedVertices, Set.mem_ofPred_eq, facesAt_fan hL]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩; exact ⟨x, hx, y, hy, h⟩
  · rintro ⟨x, hx, y, hy, h⟩; exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩

end Vertex

/-- The fan built from a run of faces `ks` of `v` is the fan of `v`. -/
theorem mem_fanOf {v : ℕ} {ks : List ℕ}
    (hks : ∀ k, k ∈ ks ↔ (v, k) ∈ cornerKeys m.vertices.length m) :
    ∀ x, x ∈ fanOf m.faces.toArray v ks ↔ (v, x) ∈ corners m.vertices.length m := by
  rintro ⟨k, w₁, w₂⟩
  rw [mem_corners]
  simp only [fanOf, List.mem_filterMap, faceAt_toArray, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨k', hk', f, hf, rfl, hw⟩
    obtain ⟨f', hf', hv, hc⟩ := (mem_cornerKeys m).mp ((hks k').mp hk')
    rw [hf] at hf'
    cases hf'
    refine ⟨f, hf, hv, ?_⟩
    obtain ⟨-, -, -, hab, hbc, hac⟩ := hv
    simp only [others] at hw
    rcases hc with rfl | rfl | rfl
    · simp_all
    · simp only [Ne.symm hab, ite_false, ite_true, Prod.mk.injEq] at hw; simp_all
    · simp only [Ne.symm hac, Ne.symm hbc, ite_false, Prod.mk.injEq] at hw; simp_all
  · rintro ⟨f, hf, hv, h⟩
    refine ⟨k, (hks k).mpr ((mem_cornerKeys m).mpr ⟨f, hf, hv, ?_⟩), f, hf, rfl, ?_⟩
    · rcases h with ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ <;> simp [h]
    · obtain ⟨-, -, -, hab, hbc, hac⟩ := hv
      simp only [others]
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simp
      · simp [Ne.symm hab]
      · simp [Ne.symm hac, Ne.symm hbc]

theorem pinched_spec : ListsExactly (pinched m.vertices.length m) m.pinchedVertices := by
  have hb : ∀ p ∈ cornerKeys m.vertices.length m, p.2 < m.faces.length + 1 := by
    intro p hp
    simp only [cornerKeys, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨x, hx, v, -, rfl⟩ := hp
    exact good_lt m hx
  obtain ⟨hnd, hmem, hex⟩ := runs_packed (cornerKeys m.vertices.length m) _ hb
  have hpin : pinched m.vertices.length m =
      ((runs (m.faces.length + 1) (((cornerKeys m.vertices.length m).map
        fun p => p.1 * (m.faces.length + 1) + p.2).mergeSort fun a b => decide (a ≤ b))).filter
          fun r => fanSplit (fanOf m.faces.toArray r.1 r.2)).map Prod.fst := by
    rw [pinched, runsWhere_eq, Array.toList_mergeSort, packedCorners_eq, List.toList_toArray]
  rw [hpin]
  refine ⟨hnd.sublist (List.filter_sublist.map _), fun v => ?_⟩
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hQ⟩, rfl⟩
    exact (pinched_fan (mem_fanOf m (hmem r hr))).mpr hQ
  · intro hv
    by_cases h : ∃ r ∈ runs (m.faces.length + 1) (((cornerKeys m.vertices.length m).map
        fun p => p.1 * (m.faces.length + 1) + p.2).mergeSort fun a b => decide (a ≤ b)), r.1 = v
    · obtain ⟨r, hr, rfl⟩ := h
      exact ⟨r, ⟨hr, (pinched_fan (mem_fanOf m (hmem r hr))).mp hv⟩, rfl⟩
    · -- no corner at `v`: its fan is empty and does not fall apart
      exfalso
      have hL : ∀ x, x ∈ ([] : List (ℕ × ℕ × ℕ)) ↔ (v, x) ∈ corners m.vertices.length m := by
        rintro ⟨k, w₁, w₂⟩
        simp only [List.not_mem_nil, false_iff]
        intro hx
        obtain ⟨f, hf, hv', hc⟩ := (mem_corners m).mp hx
        exact h (hex v k ((mem_cornerKeys m).mpr ⟨f, hf, hv', by
          rcases hc with ⟨hc, -, -⟩ | ⟨hc, -, -⟩ | ⟨hc, -, -⟩ <;> simp [hc]⟩))
      have := (pinched_fan hL).mp hv
      simp [fanSplit] at this

/-! ## Check 8 -/

theorem volumeSign_spec : volumeSign (vertexAt m.vertices.toArray) m.faces = qsign m.volume6 := by
  have hf : ∀ f, faceVolume6 (vertexAt m.vertices.toArray) f = m.faceVolume6 f := fun f => by
    simp only [faceVolume6, Mesh.faceVolume6, vertexAt_toArray]; rfl
  have hfold : ∀ (l : List Face) (s : ℚ),
      l.foldl (fun s f => s + faceVolume6 (vertexAt m.vertices.toArray) f) s = s + (l.map m.faceVolume6).sum := by
    intro l
    induction l with
    | nil => simp
    | cons f l ih =>
      intro s
      rw [List.foldl_cons, ih, hf, List.map_cons, List.sum_cons, add_assoc]
  have hparts : ∀ (xs : List ℚ) (s : ℚ), xs.foldl (· + ·) s = s + xs.sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih => intro s; rw [List.foldl_cons, ih, List.sum_cons, add_assoc]
  have hsum : ∀ xs : List Face,
      ((chunks grain xs).map fun c => (c.map m.faceVolume6).sum).sum = (xs.map m.faceVolume6).sum := by
    intro xs
    conv_rhs => rw [← flatten_chunks grain xs]
    rw [List.map_flatten, List.sum_flatten, List.map_map]; rfl
  simp only [volumeSign, parMap_eq, hfold, zero_add]
  rw [hparts, zero_add, hsum]; rfl

end Certimesh.Check
