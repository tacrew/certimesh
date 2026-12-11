-- SPDX-License-Identifier: GPL-3.0-or-later
module

public import Certimesh.Check.Checker
public import Certimesh.Check.Linear
public import Certimesh.Check.Par
public import Certimesh.Spec.Volume

@[expose] public section

/-!
# Check 6: self-intersections

1. Collect the proper faces (pass checks 1 and 2) with their corner positions.
2. Put their bounding boxes in a bounding-volume hierarchy; for each face, the tree returns
   exactly the faces whose boxes overlap its box (proved, whatever shape the tree has).
3. For each such pair, decide `Intersect` exactly:
   * try a few linear functions as certificates that the faces do not meet outside their
     shared part (any valid certificate is a proof);
   * otherwise decide a small linear program per non-shared corner (`Lin.feasible`).
-/

namespace Certimesh.Check

open Spec

local notation "ℕ" => Nat
local notation "ℤ" => Int
local notation "ℚ" => Rat

/-! ## Points -/

def Point.neg (u : Point) : Point := ⟨-u.x, -u.y, -u.z⟩

/-- A point with integer coordinates, for fast exact arithmetic. -/
structure IPoint where
  x : ℤ
  y : ℤ
  z : ℤ

def IPoint.toPoint (p : IPoint) : Point := ⟨p.x, p.y, p.z⟩
def IPoint.sub (p q : IPoint) : IPoint := ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩
def IPoint.neg (p : IPoint) : IPoint := ⟨-p.x, -p.y, -p.z⟩
def icross (u v : IPoint) : IPoint :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩
def idot (u v : IPoint) : ℤ := u.x * v.x + u.y * v.y + u.z * v.z
/-- `k u - v`. -/
def IPoint.smulSub (k : ℤ) (u v : IPoint) : IPoint := ⟨k * u.x - v.x, k * u.y - v.y, k * u.z - v.z⟩

/-- The point, if its coordinates are integers. -/
def _root_.Certimesh.Spec.Point.toIPoint? (p : Point) : Option IPoint :=
  if p.x.den = 1 ∧ p.y.den = 1 ∧ p.z.den = 1 then some ⟨p.x.num, p.y.num, p.z.num⟩ else none

/-- All coordinates multiplied by `s`. -/
def scaleMesh (s : ℚ) (m : Mesh) : Mesh :=
  { m with vertices := m.vertices.map fun p => ⟨s * p.x, s * p.y, s * p.z⟩ }

/-- A power of two that makes every coordinate of a mesh read from doubles an integer. -/
def intScale (m : Mesh) : ℚ :=
  2 ^ m.vertices.foldl (fun e p => max e (max (Nat.log2 p.x.den) (max (Nat.log2 p.y.den)
    (Nat.log2 p.z.den)))) 0

/-! ## Boxes and the tree -/

/-- An axis-aligned box `[lo, hi]`. -/
structure Box where
  lo : Point
  hi : Point

def Box.overlaps (b c : Box) : Bool :=
  b.lo.x ≤ c.hi.x && c.lo.x ≤ b.hi.x && b.lo.y ≤ c.hi.y && c.lo.y ≤ b.hi.y &&
    b.lo.z ≤ c.hi.z && c.lo.z ≤ b.hi.z

/-- An axis-aligned box with integer corners `(x₀, y₀, z₀)`, `(x₁, y₁, z₁)`: what the tree
holds (six machine-sized numbers, where a `Box` holds six rationals). -/
structure IBox where
  x₀ : ℤ
  y₀ : ℤ
  z₀ : ℤ
  x₁ : ℤ
  y₁ : ℤ
  z₁ : ℤ

def IBox.overlaps (b c : IBox) : Bool :=
  b.x₀ ≤ c.x₁ && c.x₀ ≤ b.x₁ && b.y₀ ≤ c.y₁ && c.y₀ ≤ b.y₁ && b.z₀ ≤ c.z₁ && c.z₀ ≤ b.z₁

def IBox.union (b c : IBox) : IBox :=
  ⟨min b.x₀ c.x₀, min b.y₀ c.y₀, min b.z₀ c.z₀, max b.x₁ c.x₁, max b.y₁ c.y₁, max b.z₁ c.z₁⟩

/-- `b` lies inside `c`. -/
def IBox.Sub (b c : IBox) : Prop :=
  c.x₀ ≤ b.x₀ ∧ c.y₀ ≤ b.y₀ ∧ c.z₀ ≤ b.z₀ ∧ b.x₁ ≤ c.x₁ ∧ b.y₁ ≤ c.y₁ ∧ b.z₁ ≤ c.z₁

/-- `b` scaled down by `s > 0` and rounded outward to integers. Boxes that overlap still do,
and the tree then compares small numbers instead of the large integers of the scaled mesh. -/
def Box.coarse (s : ℚ) (b : Box) : IBox :=
  let dn (x : ℚ) : ℤ := (x / s).floor
  let up (x : ℚ) : ℤ := -(-(x / s)).floor
  ⟨dn b.lo.x, dn b.lo.y, dn b.lo.z, up b.hi.x, up b.hi.y, up b.hi.z⟩

def triBox (p q r : Point) : Box :=
  ⟨⟨min p.x (min q.x r.x), min p.y (min q.y r.y), min p.z (min q.z r.z)⟩,
    ⟨max p.x (max q.x r.x), max p.y (max q.y r.y), max p.z (max q.z r.z)⟩⟩

inductive Tree (α : Type) where
  | leaf (items : List (IBox × α))
  | node (box : IBox) (l r : Tree α)

namespace Tree

variable {α : Type}

def items : Tree α → List (IBox × α)
  | leaf xs => xs
  | node _ l r => l.items ++ r.items

/-- Every item lies inside the box of each node above it. -/
def WF : Tree α → Prop
  | leaf _ => True
  | node b l r => (∀ x ∈ l.items ++ r.items, x.1.Sub b) ∧ l.WF ∧ r.WF

/-- The items whose boxes overlap `q`. -/
def query (q : IBox) : Tree α → List α
  | leaf xs => (xs.filter fun x => q.overlaps x.1).map Prod.snd
  | node b l r => if q.overlaps b then l.query q ++ r.query q else []

/-- `t.query q ++ acc`, without copying the results at each level. -/
def queryOnto (q : IBox) : Tree α → List α → List α
  | leaf xs, acc => xs.foldr (fun x acc => if q.overlaps x.1 then x.2 :: acc else acc) acc
  | node b l r, acc => if q.overlaps b then l.queryOnto q (r.queryOnto q acc) else acc

def boxOf : List (IBox × α) → IBox
  | [] => ⟨0, 0, 0, 0, 0, 0⟩
  | x :: xs => xs.foldl (fun b y => b.union y.1) x.1

/-- Twice the centre of a box along an axis (0, 1, 2). -/
def centre2 (b : IBox) : Fin 3 → ℤ
  | 0 => b.x₀ + b.x₁
  | 1 => b.y₀ + b.y₁
  | 2 => b.z₀ + b.z₁

def longestAxis (b : IBox) : Fin 3 :=
  let dx := b.x₁ - b.x₀
  let dy := b.y₁ - b.y₀
  let dz := b.z₁ - b.z₀
  if dy ≤ dx && dz ≤ dx then 0 else if dz ≤ dy then 1 else 2

/-- Split at the median along the longest axis until at most 8 items remain. The halves are
taken before they are built, so that no level keeps its whole list while the levels below
are built. -/
def build (xs : List (IBox × α)) : Tree α :=
  if h : xs.length ≤ 8 then leaf xs
  else
    let b := boxOf xs
    let ax := longestAxis b
    let s := ((xs.map fun x => (centre2 x.1 ax, x)).mergeSort fun u v => decide (u.1 ≤ v.1)).map
      Prod.snd
    let l := s.take (s.length / 2)
    let r := s.drop (s.length / 2)
    -- the two halves in parallel when they are large
    let lr := par2 xs.length (fun _ => build l) (fun _ => build r)
    node b lr.1 lr.2
termination_by xs.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_map, List.length_mergeSort, List.length_attach]
  all_goals omega

end Tree

/-! ## Faces to compare -/

/-- A face that passes checks 1 and 2, with its number and corner positions. -/
structure GoodFace where
  k : ℕ
  f : Face
  p : Point
  q : Point
  r : Point
  /-- The corners as integer points, if they are (shared with the other faces at them). Nothing
  else is kept per face: directions are worked out per pair (kept with every face, the normals
  alone took most of the memory, as large integers). -/
  ints : Option (IPoint × IPoint × IPoint)

def GoodFace.box (g : GoodFace) : Box := triBox g.p g.q g.r

def cornerInts : Option IPoint → Option IPoint → Option IPoint → Option (IPoint × IPoint × IPoint)
  | some a, some b, some c => some (a, b, c)
  | _, _, _ => none

def mkGoodFace (k : ℕ) (f : Face) (p q r : Point) : GoodFace :=
  ⟨k, f, p, q, r, cornerInts p.toIPoint? q.toIPoint? r.toIPoint?⟩

/-- Vertex number `i` (1-based) as an integer point, from the vertices' `toIPoint?`. -/
def ipointAt (ivs : Array (Option IPoint)) : ℕ → Option IPoint
  | 0 => none
  | i + 1 => ivs[i]?.bind id

/-- `mkGoodFace`, with the corners' integer points looked up instead of made again. -/
def goodFaces (m : Mesh) : List GoodFace :=
  let n := m.vertices.length
  let vs := m.vertices.toArray
  let ivs := vs.map Point.toIPoint?
  (numbered m) |> parFilterMap fun x =>
    if indexValid n x.1 && !degenerate (vertexAt vs) x.1 then
      match vertexAt vs x.1.a, vertexAt vs x.1.b, vertexAt vs x.1.c with
      | some p, some q, some r => some ⟨x.2, x.1, p, q, r,
          cornerInts (ipointAt ivs x.1.a) (ipointAt ivs x.1.b) (ipointAt ivs x.1.c)⟩
      | _, _, _ => none
    else none

def hasCorner (f : Face) (i : ℕ) : Bool := i == f.a || i == f.b || i == f.c

/-! ## One pair -/

/-- The offset that makes `y · z + c` ≥ 0 at the corners `a b c`, 0 at the lowest. -/
def offsetOn (a b c y : IPoint) : ℤ := -(min (idot y a) (min (idot y b) (idot y c)))

/-- Some direction in one of the lists passes `f`. The lists are built one at a time, each only
when the ones before hold none (cheap ones first; the last, with 18 cross products, is rarely
needed). -/
def anyOf (f : IPoint → Bool) : List (Unit → List IPoint) → Bool
  | [] => false
  | l :: ls => (l ()).any f || anyOf f ls

/-- The in-plane normals of the sides of `abc`, both ways: they separate faces in one plane
(flat parts of a model). Worked out per pair; kept with every face they took most of the
memory. -/
def sideNormals (a b c : IPoint) : List IPoint :=
  let m := icross (b.sub a) (c.sub a)
  let ds := [icross m (b.sub a), icross m (c.sub b), icross m (a.sub c)]
  ds ++ ds.map IPoint.neg

/-- Directions worth trying for a pair, from the shape of `g₁ = pqr` (corners numbered by
`f₁`) and the corners `abc` of `g₂` (numbered by `f₂`). Any list is safe: `certOk` checks
each. They are the normal of `g₁` both ways (`g₂` strictly on one side of its plane), and,
at a corner `v` the faces share, the plane through `v` parallel to `g₁`'s opposite side,
tilted about that line just enough to keep `g₂` on its far side (fans around a vertex). -/
def pairDirs (p q r : IPoint) (f₁ : Face) (a b c : IPoint) (f₂ : Face) : List IPoint :=
  let n := icross (q.sub p) (r.sub p)
  let atCorner (v e₁ e₂ : IPoint) (i : ℕ) : List IPoint :=
    if hasCorner f₂ i then
      let w₀ := icross n (e₂.sub e₁)
      let w := if idot w₀ (e₁.sub v) < 0 then w₀.neg else w₀
      -- the least `K ≥ 0` with `K s > w · (z - v)` at the corners `z` of `g₂` with `s > 0`,
      -- where `s = ±n · (z - v)`
      let tilt (sg : ℤ) : ℤ := [a, b, c].foldl (fun K z =>
        let s := sg * idot n (z.sub v)
        if 0 < s then max K (idot w (z.sub v) / s + 1) else K) 0
      [w.neg, IPoint.smulSub (tilt 1) n w, IPoint.smulSub (-tilt (-1)) n w]
    else []
  -- the corner planes first: with a corner shared, the normal (0 at every corner of `g₁`)
  -- never is a certificate
  atCorner p q r f₁.a ++ atCorner q r p f₁.b ++ atCorner r p q f₁.c ++ [n, n.neg]

/-- The cross products of a side of `pqr` with a side of `abc`, both ways: with the normals,
the directions that separate any two triangles that do not meet (skew sides, as on long
twisted faces, need these). -/
def edgeDirs (p q r a b c : IPoint) : List IPoint :=
  let es := [q.sub p, r.sub q, p.sub r]
  let fs := [b.sub a, c.sub b, a.sub c]
  es.flatMap fun e => fs.flatMap fun f => let y := icross e f; [y, y.neg]

/-- The values `dp dq dr` of a plane at the corners of a face numbered by `f₁` are all ≤ 0 or all
≥ 0, strictly at the corners the plane's face (numbered by `f₂`) does not have. -/
def apartBy (f₂ : Face) (dp dq dr : ℤ) (f₁ : Face) : Bool :=
  let below (d : ℤ) (i : ℕ) : Bool := if hasCorner f₂ i then d ≤ 0 else d < 0
  let above (d : ℤ) (i : ℕ) : Bool := if hasCorner f₂ i then 0 ≤ d else 0 < d
  (below dp f₁.a && below dq f₁.b && below dr f₁.c) || (above dp f₁.a && above dq f₁.b && above dr f₁.c)

/-- `g₁` lies on one side of the plane of `g₂ = abc`, strictly at the corners `g₂` does not
share: `g₂`'s normal `n` (either way, with the offset `∓ n · a`) is a certificate. The commonest
case (most pairs are neighbours), so it is tried first, by the signs of `n · (z - a)`: one
cross product and three dot products of small differences. -/
def planeApart (g₁ g₂ : GoodFace) : Bool :=
  match g₁.ints, g₂.ints with
  | some (p, q, r), some (a, b, c) =>
    let n := icross (b.sub a) (c.sub a)
    apartBy g₂.f (idot n (p.sub a)) (idot n (q.sub a)) (idot n (r.sub a)) g₁.f
  | _, _ => false

/-- The plane of a face: its normal and a corner. -/
def planeOf (g : GoodFace) : Option (IPoint × IPoint) :=
  g.ints.map fun (a, b, c) => (icross (b.sub a) (c.sub a), a)

/-- `planeApart g₂ g₁`, with `pl = planeOf g₁` worked out once for all the faces `g₂` compared
with `g₁`, and the corners of `g₂` that `g₁` has taken as 0 (they lie in the plane) instead of
worked out. -/
def apartFrom (pl : Option (IPoint × IPoint)) (f₁ : Face) (g₂ : GoodFace) : Bool :=
  match pl, g₂.ints with
  | some (n, o), some (a, b, c) =>
    let d (z : IPoint) (i : ℕ) : ℤ := if hasCorner f₁ i then 0 else idot n (z.sub o)
    apartBy f₁ (d a g₂.f.a) (d b g₂.f.b) (d c g₂.f.c) g₂.f
  | _, _ => false

/-- A direction `y` with offset `c` is a certificate when `y · z + c` is ≥ 0 on `g₂`, ≤ 0 at
the corners of `g₁` and < 0 at those `g₂` does not share. Then the faces meet only in the
shared part. The offset is the least that keeps `g₂` on the right side (`offsetOn`). The
directions tried are `g₂`'s normal (`planeApart`), then `pairDirs` (with `g₁`'s normal), the
side normals and `edgeDirs`. -/
def certOk (g₁ g₂ : GoodFace) : Bool :=
  planeApart g₁ g₂ ||
  match g₁.ints, g₂.ints with
  | some (p, q, r), some (a, b, c) =>
    let ok (y : IPoint) (c : ℤ) (z : IPoint) (i : ℕ) : Bool :=
      if hasCorner g₂.f i then idot y z + c ≤ 0 else idot y z + c < 0
    let okAll (y : IPoint) (c : ℤ) : Bool :=
      ok y c p g₁.f.a && ok y c q g₁.f.b && ok y c r g₁.f.c
    anyOf (fun y => okAll y (offsetOn a b c y))
      [fun _ => pairDirs p q r g₁.f a b c g₂.f,
        fun _ => sideNormals a b c, fun _ => sideNormals p q r, fun _ => edgeDirs p q r a b c]
  | _, _ => false

/-- The linear program for corner `i` (0, 1, 2) of `g₁`: variables `λ₀ λ₁ λ₂ μ₀ μ₁ μ₂ ≥ 0`
with `Σλ = Σμ`, `Σ λ·corner(g₁) = Σ μ·corner(g₂)` and `λᵢ = 1`. Feasible exactly when the
faces share a point whose weight on corner `i` of `g₁` is positive. -/
def lp (g₁ g₂ : GoodFace) (i : Fin 3) : List (Lin 6) :=
  let e (j : Fin 6) : Vector ℚ 6 := Vector.ofFn fun l => if l = j then 1 else 0
  let coord (c : Point → ℚ) : Lin 6 :=
    ⟨#v[c g₁.p, c g₁.q, c g₁.r, -c g₂.p, -c g₂.q, -c g₂.r], 0, true⟩
  (List.finRange 6).map (fun j => ⟨e j, 0, false⟩) ++
    [⟨#v[1, 1, 1, -1, -1, -1], 0, true⟩, coord Point.x, coord Point.y, coord Point.z,
      ⟨e (Fin.castLE (by omega) i), -1, true⟩]

/-- `det[b - a, c - a, d - a]`: six times the signed volume of `a b c d`. -/
def ivol (a b c d : IPoint) : ℤ := idot (icross (b.sub a) (c.sub a)) (d.sub a)

/-- The segment `a b` meets the closed triangle `t₀ t₁ t₂`, by signs alone (`n` is the
triangle's normal `(t₁ - t₀) × (t₂ - t₀)`). With `sa`, `sb` the volumes of `a`, `b` against the
triangle and `Wᵢ` those of the line `a b` against its sides, `ΣWᵢ = sb - sa` and
`Σ Wᵢ tᵢ = sb a - sa b`; so when `d = sb - sa ≠ 0` and `d sb`, `-d sa` and every `d Wᵢ` are
`≥ 0`, they are weights of one point of both. (It answers false for a segment in the plane.) -/
def segThrough (n a b t₀ t₁ t₂ : IPoint) : Bool :=
  let sa := idot n (a.sub t₀)
  let sb := idot n (b.sub t₀)
  let d := sb - sa
  d != 0 && 0 ≤ d * sb && d * sa ≤ 0 &&
    0 ≤ d * ivol a b t₁ t₂ && 0 ≤ d * ivol a b t₂ t₀ && 0 ≤ d * ivol a b t₀ t₁

/-- Faces with no vertex number in common that meet, found by `segThrough` for a side of one
and the other face. False tells nothing. -/
def sideMeets (g₁ g₂ : GoodFace) : Bool :=
  !hasCorner g₂.f g₁.f.a && !hasCorner g₂.f g₁.f.b && !hasCorner g₂.f g₁.f.c &&
    match g₁.ints, g₂.ints with
    | some (p, q, r), some (a, b, c) =>
      let n₁ := icross (q.sub p) (r.sub p)
      let n₂ := icross (b.sub a) (c.sub a)
      segThrough n₂ p q a b c || segThrough n₂ q r a b c || segThrough n₂ r p a b c ||
        segThrough n₁ a b p q r || segThrough n₁ b c p q r || segThrough n₁ c a p q r
    | _, _ => false

/-- The faces meet outside their shared part: `sideMeets` for most crossing pairs, else no
certificate and a feasible linear program. -/
def intersects (g₁ g₂ : GoodFace) : Bool :=
  if sideMeets g₁ g₂ then true
  else if certOk g₁ g₂ then false
  else
    (!hasCorner g₂.f g₁.f.a && Lin.feasible (lp g₁ g₂ 0)) ||
    (!hasCorner g₂.f g₁.f.b && Lin.feasible (lp g₁ g₂ 1)) ||
    (!hasCorner g₂.f g₁.f.c && Lin.feasible (lp g₁ g₂ 2))

/-- `intersects g₁ g₂`, first trying `g₁`'s plane `pl = planeOf g₁` (the faces meet as they do
the other way round): one to three dot products where `intersects` starts with a cross product
and three. -/
def intersectsNear (pl : Option (IPoint × IPoint)) (g₁ g₂ : GoodFace) : Bool :=
  !apartFrom pl g₁.f g₂ && intersects g₁ g₂

/-! ## All pairs -/

/-- `k` such that `2^k` brings the coordinates of the mesh below about `2^29` (0 if they are
already), for `Box.coarse`. -/
def coarseShift (m : Mesh) : ℕ :=
  let big := m.vertices.foldl (fun M p => max M (max p.x.num.natAbs
    (max p.y.num.natAbs p.z.num.natAbs))) 0
  Nat.log2 big - 28

/-- `(triBox a b c).coarse (2 ^ k)` for integer corners, by shifts (`x >>> k` is `⌊x / 2^k⌋`). -/
def iboxOf (k : ℕ) (a b c : IPoint) : IBox :=
  let dn (u v w : ℤ) : ℤ := min u (min v w) >>> k
  let up (u v w : ℤ) : ℤ := -((-(max u (max v w))) >>> k)
  ⟨dn a.x b.x c.x, dn a.y b.y c.y, dn a.z b.z c.z, up a.x b.x c.x, up a.y b.y c.y, up a.z b.z c.z⟩

/-- The face's box scaled down by `2^k`, for the tree. -/
def GoodFace.coarseBox (k : ℕ) (g : GoodFace) : IBox :=
  match g.ints with
  | some (a, b, c) => iboxOf k a b c
  | none => g.box.coarse (2 ^ k)

/-- The pairs `(g₁.k, k₂)`, `g₁.k < k₂`, of `g₁` and the faces in the tree that it meets, sorted. -/
def pairsWith (tree : Tree GoodFace) (s : ℕ) (g₁ : GoodFace) : List (ℕ × ℕ) :=
  let pl := planeOf g₁
  (((tree.queryOnto (g₁.coarseBox s) []).filter fun g₂ => decide (g₁.k < g₂.k) && intersectsNear pl g₁ g₂).map
    GoodFace.k).mergeSort.map (g₁.k, ·)

/-- Pairs `(k₁, k₂)`, `k₁ < k₂`, of intersecting proper faces, sorted. -/
def selfIntersectionsOf (m : Mesh) : List (ℕ × ℕ) :=
  let gs := goodFaces m
  let s := coarseShift m
  let tree := Tree.build (gs |> parMap fun g => (g.coarseBox s, g))
  gs |> parFlatMap (pairsWith tree s)

/-- The first `n` of `selfIntersectionsOf m`, without looking for the rest. -/
def selfIntersectionsTakeOf (m : Mesh) (n : ℕ) : List (ℕ × ℕ) :=
  let gs := goodFaces m
  let s := coarseShift m
  let tree := Tree.build (gs |> parMap fun g => (g.coarseBox s, g))
  gs |> flatMapTake (n := n) (pairsWith tree s)

/-- Check 6. Coordinates are first scaled to integers (scaling changes no answer). -/
def selfIntersections (m : Mesh) : List (ℕ × ℕ) := selfIntersectionsOf (scaleMesh (intScale m) m)

/-- The first `n` pairs of `selfIntersections m`, for meshes where listing every pair would
take too long. -/
def selfIntersectionsTake (m : Mesh) (n : ℕ) : List (ℕ × ℕ) :=
  selfIntersectionsTakeOf (scaleMesh (intScale m) m) n

/-- The first `n` pairs of `selfIntersections m`, and whether there are more. -/
def selfIntersectionsCapped (m : Mesh) (n : ℕ) : List (ℕ × ℕ) × Bool :=
  let l := selfIntersectionsTake m (n + 1)
  (l.take n, decide (n < l.length))

end Certimesh.Check
