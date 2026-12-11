-- SPDX-License-Identifier: GPL-3.0-or-later
import Certimesh.Proofs.Tactics
import Certimesh.Proofs.Linear
import Certimesh.Check.Intersect
import Certimesh.Spec.Intersect

/-!
# Geometry of one pair of faces

Point-level facts: barycentric coordinates in a non-degenerate triangle are unique; a valid
certificate rules out a bad intersection; a bad intersection exists exactly when one of the
small linear programs `lp` is feasible.
-/

namespace Certimesh.Check

open Spec

theorem pt_eq {p q : Point} : p = q ↔ p.x = q.x ∧ p.y = q.y ∧ p.z = q.z := by
  cases p; cases q; simp

/-! ## Point-level restatement of `Intersect` -/

def InTri (x p q r : Point) : Prop := ∃ a b c, IsConvexComb x p q r a b c

def InPart (x p q r : Point) (sa sb sc : Prop) : Prop :=
  ∃ a b c, IsConvexComb x p q r a b c ∧ (¬sa → a = 0) ∧ (¬sb → b = 0) ∧ (¬sc → c = 0)

/-- Triangles `pqr` and `p'q'r'` share a point outside the part of `pqr` spanned by the
corners marked shared (`sa sb sc`). -/
def Meets (p q r p' q' r' : Point) (sa sb sc : Prop) : Prop :=
  ∃ x, InTri x p q r ∧ InTri x p' q' r' ∧ ¬InPart x p q r sa sb sc

theorem intersect_iff (m : Mesh) {f₁ f₂ : Face} {p q r p' q' r' : Point}
    (h1 : m.vertex f₁.a = some p) (h2 : m.vertex f₁.b = some q) (h3 : m.vertex f₁.c = some r)
    (h4 : m.vertex f₂.a = some p') (h5 : m.vertex f₂.b = some q')
    (h6 : m.vertex f₂.c = some r') :
    m.Intersect f₁ f₂ ↔ Meets p q r p' q' r' (f₂.Has f₁.a) (f₂.Has f₁.b) (f₂.Has f₁.c) := by
  simp only [Mesh.Intersect, Mesh.InFace, Mesh.InSharedPart, Meets, InTri, InPart, h1, h2, h3,
    h4, h5, h6, Option.some.injEq]
  constructor
  · rintro ⟨x, ⟨_, _, _, a, b, c, rfl, rfl, rfl, hx1⟩, ⟨_, _, _, a', b', c', rfl, rfl, rfl, hx2⟩, hn⟩
    exact ⟨x, ⟨a, b, c, hx1⟩, ⟨a', b', c', hx2⟩, fun ⟨a, b, c, h⟩ => hn ⟨_, _, _, a, b, c, rfl, rfl, rfl, h⟩⟩
  · rintro ⟨x, ⟨a, b, c, hx1⟩, ⟨a', b', c', hx2⟩, hn⟩
    refine ⟨x, ⟨_, _, _, a, b, c, rfl, rfl, rfl, hx1⟩, ⟨_, _, _, a', b', c', rfl, rfl, rfl, hx2⟩, ?_⟩
    rintro ⟨_, _, _, a, b, c, rfl, rfl, rfl, h⟩
    exact hn ⟨a, b, c, h⟩

/-! ## Faces meet as they do the other way round -/

/-- A point at a corner `i` with weight `w`, written with the corners of `f` (`i` is one of
them unless `w = 0`), each weight kept only where `i` is that corner. -/
theorem corner_split (m : Mesh) {f : Face} {p q r : Point} (hp : m.vertex f.a = some p)
    (hq : m.vertex f.b = some q) (hr : m.vertex f.c = some r) {i : ℕ} {z : Point}
    (hz : m.vertex i = some z) {w : ℚ} (hw0 : 0 ≤ w) (hw : ¬f.Has i → w = 0) :
    ∃ α β γ : ℚ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = w ∧
      α * p.x + β * q.x + γ * r.x = w * z.x ∧ α * p.y + β * q.y + γ * r.y = w * z.y ∧
      α * p.z + β * q.z + γ * r.z = w * z.z ∧
      (α ≠ 0 → i = f.a) ∧ (β ≠ 0 → i = f.b) ∧ (γ ≠ 0 → i = f.c) := by
  by_cases ha : i = f.a
  · subst ha; rw [hp] at hz; cases hz
    exact ⟨w, 0, 0, hw0, le_refl _, le_refl _, by ring, by ring, by ring, by ring, fun _ => rfl,
      fun h => absurd rfl h, fun h => absurd rfl h⟩
  by_cases hb : i = f.b
  · subst hb; rw [hq] at hz; cases hz
    exact ⟨0, w, 0, le_refl _, hw0, le_refl _, by ring, by ring, by ring, by ring,
      fun h => absurd rfl h, fun _ => rfl, fun h => absurd rfl h⟩
  by_cases hc : i = f.c
  · subst hc; rw [hr] at hz; cases hz
    exact ⟨0, 0, w, le_refl _, le_refl _, hw0, by ring, by ring, by ring, by ring,
      fun h => absurd rfl h, fun h => absurd rfl h, fun _ => rfl⟩
  · obtain rfl := hw (by rintro (h | h | h) <;> contradiction)
    exact ⟨0, 0, 0, le_refl _, le_refl _, le_refl _, by ring, by ring, by ring, by ring,
      fun h => absurd rfl h, fun h => absurd rfl h, fun h => absurd rfl h⟩

/-- The part of `f₂` that `f₁` shares is the part of `f₁` that `f₂` shares: written with
`f₂`'s corners, each weight moves to the corner of `f₁` with the same number. -/
theorem inSharedPart_swap (m : Mesh) {f₁ f₂ : Face} {x : Point} (h1 : m.InFace f₁ x)
    (h : m.InSharedPart f₂ f₁ x) : m.InSharedPart f₁ f₂ x := by
  obtain ⟨p, q, r, -, -, -, hp, hq, hr, -⟩ := h1
  obtain ⟨p', q', r', a, b, c, hp', hq', hr', ⟨ha0, hb0, hc0, hsum, rfl⟩, za, zb, zc⟩ := h
  obtain ⟨α₁, β₁, γ₁, a1, b1, c1, s1, x1, y1, z1, ia1, ib1, ic1⟩ := corner_split m hp hq hr hp' ha0 za
  obtain ⟨α₂, β₂, γ₂, a2, b2, c2, s2, x2, y2, z2, ia2, ib2, ic2⟩ := corner_split m hp hq hr hq' hb0 zb
  obtain ⟨α₃, β₃, γ₃, a3, b3, c3, s3, x3, y3, z3, ia3, ib3, ic3⟩ := corner_split m hp hq hr hr' hc0 zc
  have zero {u v w : ℚ} {i : ℕ} (P : Prop) (hP : ¬P) (hu : u ≠ 0 → f₂.a = i)
      (hv : v ≠ 0 → f₂.b = i) (hw : w ≠ 0 → f₂.c = i) (e : f₂.Has i → P) : u + v + w = 0 := by
    have k (t : ℚ) (j : ℕ) (ht : t ≠ 0 → j = i) (hj : j = f₂.a ∨ j = f₂.b ∨ j = f₂.c) : t = 0 := by
      by_contra h0
      obtain rfl := ht h0
      exact hP (e hj)
    rw [k u f₂.a hu (Or.inl rfl), k v f₂.b hv (Or.inr (Or.inl rfl)), k w f₂.c hw (Or.inr (Or.inr rfl))]
    ring
  refine ⟨p, q, r, α₁ + α₂ + α₃, β₁ + β₂ + β₃, γ₁ + γ₂ + γ₃, hp, hq, hr,
    ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩, ?_, ?_, ?_⟩
  · simp only [comb, pt_eq]
    exact ⟨by linear_combination -x1 - x2 - x3, by linear_combination -y1 - y2 - y3,
      by linear_combination -z1 - z2 - z3⟩
  · exact fun hn => zero _ hn ia1 ia2 ia3 id
  · exact fun hn => zero _ hn ib1 ib2 ib3 id
  · exact fun hn => zero _ hn ic1 ic2 ic3 id

/-- Faces meet as they do the other way round. -/
theorem intersect_comm (m : Mesh) {f₁ f₂ : Face} (h : m.Intersect f₁ f₂) : m.Intersect f₂ f₁ := by
  obtain ⟨x, h1, h2, hn⟩ := h
  exact ⟨x, h2, h1, fun hs => hn (inSharedPart_swap m h1 hs)⟩

/-! ## Barycentric coordinates are unique -/

theorem lin_indep {u v : Point} (h : cross u v ≠ Point.zero) {s t : ℚ}
    (e1 : s * u.x + t * v.x = 0) (e2 : s * u.y + t * v.y = 0) (e3 : s * u.z + t * v.z = 0) :
    s = 0 ∧ t = 0 := by
  have hs1 : s * (u.y * v.z - u.z * v.y) = 0 := by linear_combination v.z * e2 - v.y * e3
  have hs2 : s * (u.z * v.x - u.x * v.z) = 0 := by linear_combination v.x * e3 - v.z * e1
  have hs3 : s * (u.x * v.y - u.y * v.x) = 0 := by linear_combination v.y * e1 - v.x * e2
  have ht1 : t * (u.y * v.z - u.z * v.y) = 0 := by linear_combination u.y * e3 - u.z * e2
  have ht2 : t * (u.z * v.x - u.x * v.z) = 0 := by linear_combination u.z * e1 - u.x * e3
  have ht3 : t * (u.x * v.y - u.y * v.x) = 0 := by linear_combination u.x * e2 - u.y * e1
  simp only [cross, Point.zero, ne_eq, Point.mk.injEq, not_and_or] at h
  rcases h with h | h | h
  · exact ⟨(mul_eq_zero.mp hs1).resolve_right h, (mul_eq_zero.mp ht1).resolve_right h⟩
  · exact ⟨(mul_eq_zero.mp hs2).resolve_right h, (mul_eq_zero.mp ht2).resolve_right h⟩
  · exact ⟨(mul_eq_zero.mp hs3).resolve_right h, (mul_eq_zero.mp ht3).resolve_right h⟩

theorem bary_unique {x p q r : Point} (hnd : cross (q.sub p) (r.sub p) ≠ Point.zero)
    {a b c a' b' c' : ℚ} (h : IsConvexComb x p q r a b c) (h' : IsConvexComb x p q r a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨-, -, -, hs, rfl⟩ := h
  obtain ⟨-, -, -, hs', he⟩ := h'
  simp only [comb, pt_eq] at he
  obtain ⟨ex, ey, ez⟩ := he
  have := lin_indep (s := b - b') (t := c - c') hnd
    (by simp only [Point.sub]; linear_combination ex - p.x * (hs - hs'))
    (by simp only [Point.sub]; linear_combination ey - p.y * (hs - hs'))
    (by simp only [Point.sub]; linear_combination ez - p.z * (hs - hs'))
  refine ⟨by linarith [this.1, this.2], by linarith [this.1], by linarith [this.2]⟩

/-! ## Certificates -/

theorem dot_comb (y p q r : Point) (a b c : ℚ) :
    dot y (comb a p b q c r) = a * dot y p + b * dot y q + c * dot y r := by
  simp only [dot, comb]; ring

/-- If `z ↦ y · z + c` is ≥ 0 on `p'q'r'`, ≤ 0 on `pqr` and < 0 at its unshared corners, the
triangles meet only in the shared part. -/
theorem not_meets_of_cert {p q r p' q' r' : Point} {sa sb sc : Prop} (y : Point) (c : ℚ)
    (h1 : 0 ≤ dot y p' + c) (h2 : 0 ≤ dot y q' + c) (h3 : 0 ≤ dot y r' + c)
    (ha : dot y p + c ≤ 0) (hb : dot y q + c ≤ 0) (hc : dot y r + c ≤ 0)
    (ha' : ¬sa → dot y p + c < 0) (hb' : ¬sb → dot y q + c < 0) (hc' : ¬sc → dot y r + c < 0) :
    ¬Meets p q r p' q' r' sa sb sc := by
  rintro ⟨x, ⟨a, b, c₀, ha0, hb0, hc0, hs, hx⟩, ⟨a', b', c', ha0', hb0', hc0', hs', hx'⟩, hn⟩
  have e1 : dot y x + c = a * (dot y p + c) + b * (dot y q + c) + c₀ * (dot y r + c) := by
    rw [hx, dot_comb]; linear_combination c * hs.symm
  have e2 : dot y x + c = a' * (dot y p' + c) + b' * (dot y q' + c) + c' * (dot y r' + c) := by
    rw [hx', dot_comb]; linear_combination c * hs'.symm
  have t1 : a * (dot y p + c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0 ha
  have t2 : b * (dot y q + c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb0 hb
  have t3 : c₀ * (dot y r + c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0 hc
  have u : 0 ≤ a' * (dot y p' + c) + b' * (dot y q' + c) + c' * (dot y r' + c) :=
    add_nonneg (add_nonneg (mul_nonneg ha0' h1) (mul_nonneg hb0' h2)) (mul_nonneg hc0' h3)
  have z1 : a * (dot y p + c) = 0 := by linarith
  have z2 : b * (dot y q + c) = 0 := by linarith
  have z3 : c₀ * (dot y r + c) = 0 := by linarith
  refine hn ⟨a, b, c₀, ⟨ha0, hb0, hc0, hs, hx⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact (mul_eq_zero.mp z1).resolve_right (ha' h).ne
  · exact (mul_eq_zero.mp z2).resolve_right (hb' h).ne
  · exact (mul_eq_zero.mp z3).resolve_right (hc' h).ne

/-! ## The linear programs -/

theorem lp_sat_iff (g₁ g₂ : GoodFace) (i : Fin 3) (z : Fin 6 → ℚ) :
    Lin.Sat (lp g₁ g₂ i) z ↔
      (∀ j, 0 ≤ z j) ∧ z 0 + z 1 + z 2 - z 3 - z 4 - z 5 = 0 ∧
      z 0 * g₁.p.x + z 1 * g₁.q.x + z 2 * g₁.r.x - z 3 * g₂.p.x - z 4 * g₂.q.x - z 5 * g₂.r.x = 0 ∧
      z 0 * g₁.p.y + z 1 * g₁.q.y + z 2 * g₁.r.y - z 3 * g₂.p.y - z 4 * g₂.q.y - z 5 * g₂.r.y = 0 ∧
      z 0 * g₁.p.z + z 1 * g₁.q.z + z 2 * g₁.r.z - z 3 * g₂.p.z - z 4 * g₂.q.z - z 5 * g₂.r.z = 0 ∧
      z (Fin.castLE (by omega) i) = 1 := by
  have he : ∀ j : Fin 6, Lin.val ⟨Vector.ofFn fun l => if l = j then 1 else 0, 0, false⟩ z = z j := by
    intro j; simp [Lin.val, Vector.getElem_ofFn, Finset.sum_ite_eq']
  have hi : ∀ (b : ℚ), Lin.val ⟨Vector.ofFn fun l => if l = Fin.castLE (by omega) i then 1 else 0,
      b, true⟩ z = z (Fin.castLE (by omega) i) + b := by
    intro b; simp [Lin.val, Vector.getElem_ofFn, Finset.sum_ite_eq']
  simp only [Lin.Sat, lp, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := h _ (Or.inl ⟨j, rfl⟩); simpa [Lin.Holds, he] using this
    · have := h _ (Or.inr (Or.inl rfl))
      simp [Lin.Holds, Lin.val, Fin.sum_univ_six] at this; linarith
    · have := h _ (Or.inr (Or.inr (Or.inl rfl)))
      simp [Lin.Holds, Lin.val, Fin.sum_univ_six] at this; linarith
    · have := h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      simp [Lin.Holds, Lin.val, Fin.sum_univ_six] at this; linarith
    · have := h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      simp [Lin.Holds, Lin.val, Fin.sum_univ_six] at this; linarith
    · have := h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
      simp only [Lin.Holds, hi, ite_true] at this; linarith
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ c hc
    rcases hc with ⟨j, rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · simpa [Lin.Holds, he] using h0 j
    · simp [Lin.Holds, Lin.val, Fin.sum_univ_six]; linarith
    · simp [Lin.Holds, Lin.val, Fin.sum_univ_six]; linarith
    · simp [Lin.Holds, Lin.val, Fin.sum_univ_six]; linarith
    · simp [Lin.Holds, Lin.val, Fin.sum_univ_six]; linarith
    · simp only [Lin.Holds, hi, ite_true]; linarith

/-- A bad intersection exists exactly when, for some corner of `g₁` that `g₂` does not share,
the linear program `lp g₁ g₂ i` is feasible. Needs `g₁` non-degenerate. -/
theorem meets_iff_lp (g₁ g₂ : GoodFace) (hnd : cross (g₁.q.sub g₁.p) (g₁.r.sub g₁.p) ≠ Point.zero)
    {sa sb sc : Prop} :
    Meets g₁.p g₁.q g₁.r g₂.p g₂.q g₂.r sa sb sc ↔
      (¬sa ∧ ∃ z, Lin.Sat (lp g₁ g₂ 0) z) ∨ (¬sb ∧ ∃ z, Lin.Sat (lp g₁ g₂ 1) z) ∨
        (¬sc ∧ ∃ z, Lin.Sat (lp g₁ g₂ 2) z) := by
  simp only [lp_sat_iff]
  constructor
  · rintro ⟨x, ⟨a, b, c, ha, hb, hc, hs, hx⟩, ⟨a', b', c', ha', hb', hc', hs', hx'⟩, hn⟩
    have key : (¬sa ∧ a ≠ 0) ∨ (¬sb ∧ b ≠ 0) ∨ (¬sc ∧ c ≠ 0) := by
      by_contra hcon
      simp only [not_or, not_and, not_not] at hcon
      exact hn ⟨a, b, c, ⟨ha, hb, hc, hs, hx⟩, hcon.1, hcon.2.1, hcon.2.2⟩
    rw [hx, pt_eq] at hx'
    simp only [comb] at hx'
    obtain ⟨ex, ey, ez⟩ := hx'
    -- divide all weights by the positive one
    have sol : ∀ w : ℚ, 0 < w →
        (∀ j, 0 ≤ ![a / w, b / w, c / w, a' / w, b' / w, c' / w] j) ∧
        ![a / w, b / w, c / w, a' / w, b' / w, c' / w] 0 +
          ![a / w, b / w, c / w, a' / w, b' / w, c' / w] 1 +
          ![a / w, b / w, c / w, a' / w, b' / w, c' / w] 2 -
          ![a / w, b / w, c / w, a' / w, b' / w, c' / w] 3 -
          ![a / w, b / w, c / w, a' / w, b' / w, c' / w] 4 -
          ![a / w, b / w, c / w, a' / w, b' / w, c' / w] 5 = 0 ∧
        a / w * g₁.p.x + b / w * g₁.q.x + c / w * g₁.r.x - a' / w * g₂.p.x - b' / w * g₂.q.x -
          c' / w * g₂.r.x = 0 ∧
        a / w * g₁.p.y + b / w * g₁.q.y + c / w * g₁.r.y - a' / w * g₂.p.y - b' / w * g₂.q.y -
          c' / w * g₂.r.y = 0 ∧
        a / w * g₁.p.z + b / w * g₁.q.z + c / w * g₁.r.z - a' / w * g₂.p.z - b' / w * g₂.q.z -
          c' / w * g₂.r.z = 0 := by
      intro w hw
      refine ⟨fun j => ?_, ?_, ?_, ?_, ?_⟩
      · fin_cases j <;> simp <;> positivity
      · simp; field_simp; linarith
      · field_simp; linarith
      · field_simp; linarith
      · field_simp; linarith
    rcases key with ⟨hsa, hne⟩ | ⟨hsb, hne⟩ | ⟨hsc, hne⟩
    · have hw : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
      obtain ⟨s0, s1, s2, s3, s4⟩ := sol a hw
      exact Or.inl ⟨hsa, _, s0, s1, by simpa using s2, by simpa using s3, by simpa using s4,
        by simp [hne]⟩
    · have hw : 0 < b := lt_of_le_of_ne hb (Ne.symm hne)
      obtain ⟨s0, s1, s2, s3, s4⟩ := sol b hw
      exact Or.inr (Or.inl ⟨hsb, _, s0, s1, by simpa using s2, by simpa using s3,
        by simpa using s4, by simp [hne]⟩)
    · have hw : 0 < c := lt_of_le_of_ne hc (Ne.symm hne)
      obtain ⟨s0, s1, s2, s3, s4⟩ := sol c hw
      exact Or.inr (Or.inr ⟨hsc, _, s0, s1, by simpa using s2, by simpa using s3,
        by simpa using s4, by simp [hne]⟩)
  · -- from a solution back to a point
    rintro (⟨hsi, z, h0, h1, h2, h3, h4, h5⟩ | ⟨hsi, z, h0, h1, h2, h3, h4, h5⟩ |
      ⟨hsi, z, h0, h1, h2, h3, h4, h5⟩) <;>
    · set S := z 0 + z 1 + z 2 with hS
      have hS1 : 1 ≤ S := by
        simp at h5
        have := h0 0; have := h0 1; have := h0 2
        linarith
      have hSpos : 0 < S := by linarith
      refine ⟨comb (z 0 / S) g₁.p (z 1 / S) g₁.q (z 2 / S) g₁.r,
        ⟨z 0 / S, z 1 / S, z 2 / S, div_nonneg (h0 0) hSpos.le, div_nonneg (h0 1) hSpos.le,
          div_nonneg (h0 2) hSpos.le, by field_simp; exact hS.symm, rfl⟩,
        ⟨z 3 / S, z 4 / S, z 5 / S, div_nonneg (h0 3) hSpos.le, div_nonneg (h0 4) hSpos.le,
          div_nonneg (h0 5) hSpos.le, by field_simp; linarith, ?_⟩, ?_⟩
      · simp only [comb, pt_eq]
        refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> linarith
      · rintro ⟨a, b, c, hcomb, hza, hzb, hzc⟩
        obtain ⟨ea, eb, ec⟩ := bary_unique hnd hcomb
          ⟨div_nonneg (h0 0) hSpos.le, div_nonneg (h0 1) hSpos.le, div_nonneg (h0 2) hSpos.le,
            by field_simp; exact hS.symm, rfl⟩
        simp at h5
        first
          | (have := hza hsi; rw [this, h5] at ea; field_simp at ea; simp at ea)
          | (have := hzb hsi; rw [this, h5] at eb; field_simp at eb; simp at eb)
          | (have := hzc hsi; rw [this, h5] at ec; field_simp at ec; simp at ec)

end Certimesh.Check
