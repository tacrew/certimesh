module

@[expose] public section

/-!
# Parallel `map` and friends

The list is cut into pieces, each piece is worked on in its own `Task`, and the results are
joined in order. As values these are just `List.map`, `List.flatMap`, … (`Proofs/Par.lean`):
`Task.spawn f` is `⟨f ()⟩` in the logic, and the runtime only decides when it is computed.
-/

namespace MeshCheck.Check

local notation "ℕ" => Nat

variable {α β : Type}

/-- `xs` cut into pieces of `n + 1` elements (the last may be shorter). -/
def chunks (n : ℕ) : List α → List (List α)
  | [] => []
  | x :: xs => (x :: xs.take n) :: chunks n (xs.drop n)
termination_by xs => xs.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- Elements per task. -/
def grain : ℕ := 255

/-- `xs.flatMap f`, the pieces computed in parallel. -/
def parFlatMap (f : α → List β) (xs : List α) : List β :=
  ((chunks grain xs).map fun c => Task.spawn fun _ => c.flatMap f).flatMap Task.get

/-- `xs.map f`, the pieces computed in parallel. -/
def parMap (f : α → β) (xs : List α) : List β :=
  ((chunks grain xs).map fun c => Task.spawn fun _ => c.map f).flatMap Task.get

/-- `xs.filterMap f`, the pieces computed in parallel. -/
def parFilterMap (f : α → Option β) (xs : List α) : List β :=
  ((chunks grain xs).map fun c => Task.spawn fun _ => c.filterMap f).flatMap Task.get

/-- `xs.filter p`, the pieces computed in parallel. -/
def parFilter (p : α → Bool) (xs : List α) : List α :=
  ((chunks grain xs).map fun c => Task.spawn fun _ => c.filter p).flatMap Task.get

/-- `(f (), g ())`; when `n ≥ 4096` (the size of the work, say) `f` runs in its own task while
`g` runs here. -/
def par2 {γ : Type} (n : ℕ) (f : Unit → β) (g : Unit → γ) : β × γ :=
  if 4096 ≤ n then
    let t := Task.spawn f
    let y := g ()
    (t.get, y)
  else (f (), g ())

end MeshCheck.Check
