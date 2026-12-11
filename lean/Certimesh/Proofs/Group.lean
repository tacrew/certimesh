-- SPDX-License-Identifier: GPL-3.0-or-later
import Certimesh.Check.Checker
import Certimesh.Spec.Report

/-!
# `group` and `groups` are correct

`entries xs e` is the list of numbers `k` with `(e, k) ∈ xs`, in order. The hash map built by
`group` maps `e` to that list reversed, and has no other keys.
-/

namespace Certimesh.Check

variable {κ β : Type} [BEq κ] [LawfulBEq κ] [Hashable κ]

/-- The numbers paired with `e` in `xs`, in order. -/
def entries (xs : List (κ × β)) (e : κ) : List β :=
  (xs.filter (·.1 == e)).map Prod.snd

omit [Hashable κ] in
theorem mem_entries {xs : List (κ × β)} {e : κ} {k : β} : k ∈ entries xs e ↔ (e, k) ∈ xs := by
  simp only [entries, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨e', k'⟩, ⟨h, rfl⟩, rfl⟩; exact h
  · intro h; exact ⟨(e, k), ⟨h, rfl⟩, rfl⟩

theorem foldl_group_getElem? (xs : List (κ × β)) (init : Std.HashMap κ (List β)) (e : κ) :
    (xs.foldl (fun g x => g.alter x.1 fun o => some (x.2 :: o.getD [])) init)[e]? =
      if entries xs e = [] then init[e]?
      else some ((entries xs e).reverse ++ init[e]?.getD []) := by
  induction xs generalizing init with
  | nil => simp [entries]
  | cons x xs ih =>
    rw [List.foldl_cons, ih, Std.HashMap.getElem?_alter]
    by_cases hx : x.1 = e
    · subst hx
      simp only [entries, List.filter_cons, beq_self_eq_true, ite_true, List.map_cons,
        reduceCtorEq, ite_false, List.reverse_cons]
      split <;> simp_all
      assumption
    · have : (x.1 == e) = false := by simpa using hx
      simp only [entries, List.filter_cons, this, Bool.false_eq_true, ite_false]

theorem group_getElem? (xs : List (κ × β)) (e : κ) :
    (group xs)[e]? = if entries xs e = [] then none else some (entries xs e).reverse := by
  simp [group, foldl_group_getElem?]

omit β in
theorem mem_groups {xs : List (κ × ℕ)} {e : κ} {ks : List ℕ} :
    (e, ks) ∈ groups xs ↔ entries xs e ≠ [] ∧ ks = (entries xs e).reverse.mergeSort := by
  simp only [groups, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨e', ks'⟩, h, rfl, rfl⟩
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, group_getElem?] at h
    split at h
    · simp at h
    · simp_all
  · rintro ⟨hne, rfl⟩
    refine ⟨(e, (entries xs e).reverse), ?_, rfl, rfl⟩
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some, group_getElem?]
    simp [hne]

omit β in
theorem groups_keys_nodup (xs : List (κ × ℕ)) : ((groups xs).map Prod.fst).Nodup := by
  have h := (Std.HashMap.distinct_keys_toList (m := group xs))
  simp only [groups, List.map_map, Function.comp_def]
  rw [List.Nodup, List.pairwise_map]
  exact h.imp fun hab => by simpa using hab

end Certimesh.Check
