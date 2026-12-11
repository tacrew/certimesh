-- SPDX-License-Identifier: GPL-3.0-or-later
import Certimesh.Check.Par
import Certimesh.Proofs.Tactics

/-! # The parallel list functions are the sequential ones -/

namespace Certimesh.Check

variable {α β : Type}

theorem flatten_chunks (n : ℕ) (xs : List α) : (chunks n xs).flatten = xs := by
  fun_induction chunks n xs with
  | case1 => rfl
  | case2 x xs ih => simp [ih]

theorem spawn_get {γ : Type} (f : Unit → γ) : (Task.spawn f).get = f () := rfl

/-- Pieces computed in parallel and joined in order: the same as on the whole list. -/
theorem par_eq (g : List α → List β) (hg : ∀ a b, g (a ++ b) = g a ++ g b) (hn : g [] = [])
    (xs : List α) :
    ((chunks grain xs).map fun c => Task.spawn fun _ => g c).flatMap Task.get = g xs := by
  have h : ∀ cs : List (List α), (cs.map fun c => Task.spawn fun _ => g c).flatMap Task.get =
      g cs.flatten := by
    intro cs
    induction cs with
    | nil => simp [hn]
    | cons c cs ih => simp only [List.map_cons, List.flatMap_cons, spawn_get, ih,
        List.flatten_cons, hg]
  rw [h, flatten_chunks]

theorem parFlatMap_eq (f : α → List β) (xs : List α) : parFlatMap f xs = xs.flatMap f :=
  par_eq (·.flatMap f) (fun _ _ => List.flatMap_append) rfl xs

theorem flatMapTake_go (f : α → List β) (n size : ℕ) (xs : List α) (acc : List β) :
    flatMapTake.go f n size xs acc = (acc ++ xs.flatMap f).take n := by
  induction h : xs.length using Nat.strong_induction_on generalizing xs size acc with
  | _ len ih =>
    unfold flatMapTake.go
    split
    · rename_i h
      rw [List.take_append_of_le_length h]
    · split
      · simp
      · rename_i x rest
        subst h
        rw [ih _ (by simp only [List.length_drop, List.length_cons]; omega) _ _ _ rfl,
          parFlatMap_eq]
        have e : (x :: rest).flatMap f =
            (x :: rest.take size).flatMap f ++ (rest.drop size).flatMap f := by
          rw [← List.flatMap_append]; simp
        rw [e, List.append_assoc]

theorem flatMapTake_eq (f : α → List β) (n : ℕ) (xs : List α) :
    flatMapTake f n xs = (xs.flatMap f).take n := by
  simp [flatMapTake, flatMapTake_go]

theorem parMap_eq (f : α → β) (xs : List α) : parMap f xs = xs.map f :=
  par_eq (·.map f) (fun _ _ => List.map_append) rfl xs

theorem parFilterMap_eq (f : α → Option β) (xs : List α) : parFilterMap f xs = xs.filterMap f :=
  par_eq (·.filterMap f) (fun _ _ => List.filterMap_append) rfl xs

theorem parFilter_eq (p : α → Bool) (xs : List α) : parFilter p xs = xs.filter p :=
  par_eq (·.filter p) (fun a b => List.filter_append a b) rfl xs

theorem par2_eq {γ : Type} (n : ℕ) (f : Unit → β) (g : Unit → γ) : par2 n f g = (f (), g ()) := by
  unfold par2; split <;> rfl

end Certimesh.Check
