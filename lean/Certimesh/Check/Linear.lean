-- SPDX-License-Identifier: GPL-3.0-or-later
module

@[expose] public section

/-!
# Exact feasibility of linear constraints

A constraint `Lin n` is `a · x + b = 0` (`eq`) or `a · x + b ≥ 0`, over `x : ℚⁿ`.
`feasible` eliminates the variables one by one: by substitution when an equality mentions the
variable, otherwise by Fourier–Motzkin (pair every lower bound with every upper bound).
Exponential in general; used here only for 6 variables and 11 constraints.
-/

namespace Certimesh.Check

local notation "ℕ" => Nat
local notation "ℚ" => Rat

structure Lin (n : ℕ) where
  a : Vector ℚ n
  b : ℚ
  eq : Bool

namespace Lin

variable {n : ℕ}

/-- `s c + t d`, with the given kind. -/
def comb (s : ℚ) (c : Lin n) (t : ℚ) (d : Lin n) (eq : Bool) : Lin n :=
  ⟨Vector.ofFn fun j => s * c.a[j.1] + t * d.a[j.1], s * c.b + t * d.b, eq⟩

/-- Remove variable `k`: afterwards no constraint mentions it, and the constraints are
satisfiable exactly when they were before. -/
def elim (k : Fin n) (cs : List (Lin n)) : List (Lin n) :=
  match cs.find? (fun (c : Lin n) => c.eq && c.a[k.1] != 0) with
  | some e => cs.map fun (c : Lin n) => comb 1 c (-(c.a[k.1] / e.a[k.1])) e c.eq
  | none =>
    let pos := cs.filter fun (c : Lin n) => !c.eq && 0 < c.a[k.1]
    let neg := cs.filter fun (c : Lin n) => !c.eq && c.a[k.1] < 0
    cs.filter (fun (c : Lin n) => c.eq || c.a[k.1] == 0) ++
      pos.flatMap fun (p : Lin n) => neg.map fun (q : Lin n) => comb (-q.a[k.1]) p p.a[k.1] q false

/-- Constant constraints (all coefficients 0) hold. -/
def constOk (c : Lin n) : Bool := if c.eq then c.b == 0 else 0 ≤ c.b

/-- Some `x : ℚⁿ` satisfies all constraints. -/
def feasible (cs : List (Lin n)) : Bool :=
  ((List.finRange n).foldl (fun cs k => elim k cs) cs).all constOk

end Lin

end Certimesh.Check
