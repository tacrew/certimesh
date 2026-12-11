-- SPDX-License-Identifier: GPL-3.0-or-later
import Certimesh.Proofs.Main

/-!
# The program checks the mesh its bits stand for

The program reads a file into a `CMesh` (coordinates as binary64 bit patterns) and reports
`c.check` (or `c.checkCapped k`). These are `check c.toMesh` and `checkCapped c.toMesh k`, so
`check_correct` holds for what the program prints (`CMesh.check_correct`). That `c.toMesh` is
the mesh in the file is the parsers' part (docs/proofs.md, "What is trusted").
-/

namespace Certimesh.Check

open Spec

namespace CMesh

variable (c : CMesh)

theorem toMesh_length : c.toMesh.vertices.length = c.n := by
  simp [toMesh, points]

theorem vertexAt_toMesh : vertexAt c.toMesh.vertices.toArray = c.get := by
  funext i
  cases i with
  | zero => rfl
  | succ j =>
    simp only [vertexAt, get, toMesh, points, List.getElem?_toArray, List.getElem?_map]
    split <;> simp [*]

/-- A running maximum started at `a` is `a` or the maximum started at 0. -/
theorem foldl_max (g : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    l.foldl (fun e i => max e (g i)) a = max a (l.foldl (fun e i => max e (g i)) 0) := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (max 0 (g x))]
    simp only [Nat.zero_max, Nat.max_assoc]

theorem foldl_max_chunks (g : ℕ → ℕ) (ls : List (List ℕ)) (a : ℕ) :
    (ls.map fun ch => ch.foldl (fun e i => max e (g i)) 0).foldl max a =
      ls.flatten.foldl (fun e i => max e (g i)) a := by
  induction ls generalizing a with
  | nil => simp
  | cons l ls ih =>
    rw [List.map_cons, List.foldl_cons, ih, List.flatten_cons, List.foldl_append, ← foldl_max]

theorem intScale_eq : c.intScale = Check.intScale c.toMesh := by
  rw [CMesh.intScale, Check.intScale, parMap_eq, foldl_max_chunks, flatten_chunks]
  simp only [toMesh, points, List.foldl_map]
  rfl

theorem scaled_eq (s : ℚ) : c.scaled s = scaleMesh s c.toMesh := by
  simp [scaled, scaleMesh, toMesh, points, parMap_eq]

/-- `checkFrom` reads only the faces of the mesh it is given. -/
theorem checkFrom_faces (n : ℕ) (get : ℕ → Option Point) (m : Mesh) (sis : List (ℕ × ℕ)) :
    checkFrom n get ⟨[], m.faces⟩ sis = checkFrom n get m sis := rfl

theorem check_eq : c.check = Check.check c.toMesh := by
  rw [CMesh.check, Check.check, checkWith, selfIntersections, intScale_eq, scaled_eq, toMesh_length,
    vertexAt_toMesh]
  exact checkFrom_faces _ _ c.toMesh _

theorem checkCapped_eq (k : ℕ) : c.checkCapped k = Check.checkCapped c.toMesh k := by
  simp only [CMesh.checkCapped, Check.checkCapped, selfIntersectionsCapped, selfIntersectionsTake,
    intScale_eq, scaled_eq, checkWith, toMesh_length, vertexAt_toMesh]
  rfl

/-- What the program reports for a file is correct for the mesh its bits stand for. -/
theorem check_correct : c.check.Correct c.toMesh := by
  rw [check_eq]; exact Check.check_correct c.toMesh

end CMesh

end Certimesh.Check
