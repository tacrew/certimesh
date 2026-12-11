-- SPDX-License-Identifier: GPL-3.0-or-later
import Certimesh.Proofs.Geometry
import Certimesh.Proofs.Par

/-!
# Boxes and the bounding-volume tree

`query` of a well-formed tree returns exactly the items whose boxes overlap the query box, in
tree order, and `build` returns a well-formed tree holding exactly its input items. So no pair
is missed, whatever the tree looks like.
-/

namespace Certimesh.Check

open Spec

/-! ## Boxes -/

def Box.Contains (b : Box) (x : Point) : Prop :=
  b.lo.x ≤ x.x ∧ x.x ≤ b.hi.x ∧ b.lo.y ≤ x.y ∧ x.y ≤ b.hi.y ∧ b.lo.z ≤ x.z ∧ x.z ≤ b.hi.z

theorem IBox.sub_refl (b : IBox) : b.Sub b := by
  simp [IBox.Sub]

theorem IBox.sub_trans {a b c : IBox} (h1 : a.Sub b) (h2 : b.Sub c) : a.Sub c := by
  simp only [IBox.Sub] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem IBox.overlaps_mono {q b c : IBox} (h : b.Sub c) (ho : q.overlaps b = true) :
    q.overlaps c = true := by
  simp only [IBox.overlaps, IBox.Sub, Bool.and_eq_true, decide_eq_true_eq] at *
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := ho
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> omega

theorem IBox.sub_union_left (b c : IBox) : b.Sub (b.union c) := by
  simp only [IBox.Sub, IBox.union]; omega

theorem IBox.sub_union_right (b c : IBox) : c.Sub (b.union c) := by
  simp only [IBox.Sub, IBox.union]; omega

theorem Box.overlaps_of_contains {b c : Box} {x : Point} (hb : b.Contains x) (hc : c.Contains x) :
    b.overlaps c = true := by
  simp only [Box.Contains, Box.overlaps, Bool.and_eq_true, decide_eq_true_eq] at *
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> linarith

theorem comb_between {a b c u v w : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) :
    min u (min v w) ≤ a * u + b * v + c * w ∧ a * u + b * v + c * w ≤ max u (max v w) := by
  have m1 : min u (min v w) ≤ u := min_le_left _ _
  have m2 : min u (min v w) ≤ v := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min u (min v w) ≤ w := (min_le_right _ _).trans (min_le_right _ _)
  have M1 : u ≤ max u (max v w) := le_max_left _ _
  have M2 : v ≤ max u (max v w) := (le_max_left _ _).trans (le_max_right _ _)
  have M3 : w ≤ max u (max v w) := (le_max_right _ _).trans (le_max_right _ _)
  have e1 : ∀ t : ℚ, a * t + b * t + c * t = t := fun t => by
    rw [← add_mul, ← add_mul, hs, one_mul]
  have := e1 (min u (min v w))
  have := e1 (max u (max v w))
  have := mul_le_mul_of_nonneg_left m1 ha
  have := mul_le_mul_of_nonneg_left m2 hb
  have := mul_le_mul_of_nonneg_left m3 hc
  have := mul_le_mul_of_nonneg_left M1 ha
  have := mul_le_mul_of_nonneg_left M2 hb
  have := mul_le_mul_of_nonneg_left M3 hc
  constructor <;> linarith

theorem triBox_contains {x p q r : Point} (h : InTri x p q r) : (triBox p q r).Contains x := by
  obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := h
  obtain ⟨x1, x2⟩ := comb_between (u := p.x) (v := q.x) (w := r.x) ha hb hc hs
  obtain ⟨y1, y2⟩ := comb_between (u := p.y) (v := q.y) (w := r.y) ha hb hc hs
  obtain ⟨z1, z2⟩ := comb_between (u := p.z) (v := q.z) (w := r.z) ha hb hc hs
  exact ⟨x1, x2, y1, y2, z1, z2⟩

/-! ## The tree -/

namespace Tree

variable {α : Type}

theorem query_eq (q : IBox) : ∀ t : Tree α, t.WF →
    t.query q = ((t.items.filter fun x => q.overlaps x.1).map Prod.snd)
  | leaf xs, _ => rfl
  | node b l r, ⟨hsub, hl, hr⟩ => by
    simp only [query, items]
    split
    · rw [query_eq q l hl, query_eq q r hr, List.filter_append, List.map_append]
    · rename_i hno
      symm
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro x hx ho
      exact hno (IBox.overlaps_mono (hsub x hx) (by simpa using ho))

theorem queryOnto_eq (q : IBox) : ∀ (t : Tree α) (acc : List α), t.queryOnto q acc = t.query q ++ acc
  | leaf xs, acc => by
    simp only [queryOnto, query]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldr_cons, ih, List.filter_cons]
      split <;> simp_all
  | node b l r, acc => by
    simp only [queryOnto, query]
    split
    · rw [queryOnto_eq q l, queryOnto_eq q r, List.append_assoc]
    · rfl

theorem foldl_union_sub (xs : List (IBox × α)) (init : IBox) :
    init.Sub (xs.foldl (fun b y => b.union y.1) init) ∧
      ∀ x ∈ xs, x.1.Sub (xs.foldl (fun b y => b.union y.1) init) := by
  induction xs generalizing init with
  | nil => simp [IBox.sub_refl]
  | cons y ys ih =>
    obtain ⟨h1, h2⟩ := ih (init.union y.1)
    refine ⟨IBox.sub_trans (IBox.sub_union_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact IBox.sub_trans (IBox.sub_union_right _ _) h1
    · exact h2 x hx

theorem boxOf_sub (xs : List (IBox × α)) : ∀ x ∈ xs, x.1.Sub (boxOf xs) := by
  cases xs with
  | nil => simp
  | cons y ys =>
    intro x hx
    obtain ⟨h1, h2⟩ := foldl_union_sub ys y.1
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact h2 x hx

theorem build_items_perm (xs : List (IBox × α)) : (build xs).items.Perm xs := by
  fun_induction build xs with
  | case1 xs h => simp [items]
  | case2 xs h b ax s l r ihl ihr =>
    simp only [l, r, s, List.map_attach_eq_pmap, List.pmap_eq_map] at ihl ihr
    simp only [items, par2_eq]
    refine (ihl.append ihr).trans ?_
    rw [List.take_append_drop]
    have := List.mergeSort_perm (xs.map fun x => (centre2 x.1 ax, x))
      (fun u v => decide (u.1 ≤ v.1))
    simpa [List.map_map, Function.comp_def] using this.map Prod.snd

theorem build_wf (xs : List (IBox × α)) : (build xs).WF := by
  fun_induction build xs with
  | case1 xs h => simp [WF]
  | case2 xs h b ax s l r ihl ihr =>
    simp only [l, r, s, List.map_attach_eq_pmap, List.pmap_eq_map] at ihl ihr
    simp only [par2_eq]
    refine ⟨fun x hx => boxOf_sub xs x ?_, ihl, ihr⟩
    have hp := (build_items_perm (List.take (s.length / 2) s)).append
      (build_items_perm (List.drop (s.length / 2) s))
    rw [List.take_append_drop] at hp
    simp only [s, List.map_attach_eq_pmap, List.pmap_eq_map] at hp
    have := hp.mem_iff.mp hx
    have hs : (List.map Prod.snd ((List.map (fun a => (centre2 a.1 ax, a)) xs).mergeSort
        fun u v => decide (u.1 ≤ v.1))).Perm xs := by
      have := List.mergeSort_perm (xs.map fun x => (centre2 x.1 ax, x))
        (fun u v => decide (u.1 ≤ v.1))
      simpa [List.map_map, Function.comp_def] using this.map Prod.snd
    exact hs.mem_iff.mp this

/-- The query of a built tree returns, up to order, exactly the overlapping items. -/
theorem query_build_perm (xs : List (IBox × α)) (q : IBox) :
    ((build xs).query q).Perm ((xs.filter fun x => q.overlaps x.1).map Prod.snd) := by
  rw [query_eq q _ (build_wf xs)]
  exact ((build_items_perm xs).filter _).map _

end Tree

end Certimesh.Check
