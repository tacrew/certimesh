import MeshCheck.Proofs.Tree
import MeshCheck.Proofs.Checker
import Mathlib.Data.Rat.Floor

/-!
# Check 6 is computed exactly

`selfIntersections m` lists exactly the pairs in `m.selfIntersections`, each once.
-/

namespace MeshCheck.Check

open Spec Mesh

/-! ## Integer data of a face -/

theorem IPoint.toPoint_of {p : Point} {a : IPoint} (h : p.toIPoint? = some a) : a.toPoint = p := by
  unfold Point.toIPoint? at h
  split at h
  · rename_i hd
    obtain ⟨h1, h2, h3⟩ := hd
    cases h
    simp only [IPoint.toPoint, pt_eq]
    exact ⟨Rat.intCast_num_of_den_eq_one h1, Rat.intCast_num_of_den_eq_one h2,
      Rat.intCast_num_of_den_eq_one h3⟩
  · cases h

theorem idot_cast (y a : IPoint) : ((idot y a : ℤ) : ℚ) = dot y.toPoint a.toPoint := by
  simp [idot, dot, IPoint.toPoint]

theorem mk_ints {k : ℕ} {f : Face} {p q r : Point} {a b c : IPoint}
    (h : (mkGoodFace k f p q r).ints = some (a, b, c)) :
    a.toPoint = p ∧ b.toPoint = q ∧ c.toPoint = r := by
  simp only [mkGoodFace] at h
  unfold cornerInts at h
  split at h
  · rename_i a' b' c' ha hb hc
    cases h
    exact ⟨IPoint.toPoint_of ha, IPoint.toPoint_of hb, IPoint.toPoint_of hc⟩
  · cases h

theorem anyOf_sound {f : IPoint → Bool} {ls : List (Unit → List IPoint)}
    (h : anyOf f ls = true) : ∃ y, f y = true := by
  induction ls with
  | nil => simp [anyOf] at h
  | cons l ls ih =>
    simp only [anyOf, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨y, -, hy⟩ := List.any_eq_true.mp h
      exact ⟨y, hy⟩
    · exact ih h

/-! ## One pair -/

theorem hasCorner_iff (f : Face) (i : ℕ) : hasCorner f i = true ↔ f.Has i := by
  simp [hasCorner, Face.Has, or_assoc]

/-- One direction checked by `certOk`, for the corners `a b c` of `g₁` and `p' q' r'` of `g₂`. -/
def okAt (f₂ : Face) (y : IPoint) (c₀ : ℤ) (z : IPoint) (i : ℕ) : Bool :=
  if hasCorner f₂ i then decide (idot y z + c₀ ≤ 0) else decide (idot y z + c₀ < 0)

theorem okAt_sound {f₂ : Face} {y z : IPoint} {c₀ : ℤ} {i : ℕ} (hz : okAt f₂ y c₀ z i = true) :
    dot y.toPoint z.toPoint + c₀ ≤ 0 ∧ (¬f₂.Has i → dot y.toPoint z.toPoint + c₀ < 0) := by
  unfold okAt at hz
  rw [← idot_cast]
  by_cases hi : hasCorner f₂ i = true
  · simp only [hi, ite_true, decide_eq_true_eq] at hz
    exact ⟨by exact_mod_cast hz, fun hn => absurd ((hasCorner_iff _ _).mp hi) hn⟩
  · simp only [hi, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hz
    exact ⟨by exact_mod_cast hz.le, fun _ => by exact_mod_cast hz⟩

theorem cert_sound {f₁ f₂ : Face} {a b c : IPoint} {p' q' r' : Point} {y : IPoint} {c₀ : ℤ}
    (h1 : 0 ≤ dot y.toPoint p' + c₀) (h2 : 0 ≤ dot y.toPoint q' + c₀)
    (h3 : 0 ≤ dot y.toPoint r' + c₀)
    (ha : okAt f₂ y c₀ a f₁.a = true) (hb : okAt f₂ y c₀ b f₁.b = true)
    (hc : okAt f₂ y c₀ c f₁.c = true) :
    ¬Meets a.toPoint b.toPoint c.toPoint p' q' r' (f₂.Has f₁.a) (f₂.Has f₁.b) (f₂.Has f₁.c) := by
  obtain ⟨sa1, sa2⟩ := okAt_sound ha
  obtain ⟨sb1, sb2⟩ := okAt_sound hb
  obtain ⟨sc1, sc2⟩ := okAt_sound hc
  exact not_meets_of_cert y.toPoint c₀ h1 h2 h3 sa1 sb1 sc1 sa2 sb2 sc2

theorem offsetOn_le (a b c y : IPoint) :
    0 ≤ dot y.toPoint a.toPoint + offsetOn a b c y ∧ 0 ≤ dot y.toPoint b.toPoint + offsetOn a b c y ∧
      0 ≤ dot y.toPoint c.toPoint + offsetOn a b c y := by
  simp only [offsetOn, ← idot_cast]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> norm_cast <;> omega

theorem idot_sub (n z a : IPoint) : idot n z + -(idot n a) = idot n (z.sub a) := by
  simp only [idot, IPoint.sub]; ring

theorem idot_neg_sub (n z a : IPoint) : idot n.neg z + idot n a = -(idot n (z.sub a)) := by
  simp only [idot, IPoint.neg, IPoint.sub]; ring

/-- The normal of `abc` is orthogonal to its sides. -/
theorem idot_normal (a b c : IPoint) :
    idot (icross (b.sub a) (c.sub a)) (a.sub a) = 0 ∧ idot (icross (b.sub a) (c.sub a)) (b.sub a) = 0 ∧
      idot (icross (b.sub a) (c.sub a)) (c.sub a) = 0 := by
  simp only [idot, icross, IPoint.sub]; refine ⟨?_, ?_, ?_⟩ <;> ring

theorem planeApart_sound {k₁ k₂ : ℕ} {f₁ f₂ : Face} {p q r p' q' r' : Point}
    (h : planeApart (mkGoodFace k₁ f₁ p q r) (mkGoodFace k₂ f₂ p' q' r') = true) :
    ¬Meets p q r p' q' r' (f₂.Has f₁.a) (f₂.Has f₁.b) (f₂.Has f₁.c) := by
  unfold planeApart at h
  split at h
  · rename_i p₀ q₀ r₀ a b c h1 h2
    obtain ⟨rfl, rfl, rfl⟩ := mk_ints h1
    obtain ⟨rfl, rfl, rfl⟩ := mk_ints h2
    simp only [show (mkGoodFace k₂ f₂ a.toPoint b.toPoint c.toPoint).f = f₂ from rfl,
      show (mkGoodFace k₁ f₁ p₀.toPoint q₀.toPoint r₀.toPoint).f = f₁ from rfl,
      apartBy, Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨ha, hb, hc⟩ := idot_normal a b c
    set n := icross (b.sub a) (c.sub a)
    rcases h with ⟨⟨h₁, h₂⟩, h₃⟩ | ⟨⟨h₁, h₂⟩, h₃⟩
    · have on (z : IPoint) (hz : idot n (z.sub a) = 0) : 0 ≤ dot n.toPoint z.toPoint + ((-(idot n a) : ℤ) : ℚ) := by
        rw [← idot_cast]; exact_mod_cast (show (0 : ℤ) ≤ idot n z + -(idot n a) by rw [idot_sub, hz])
      have ok (z : IPoint) (i : ℕ) (hz : (if hasCorner f₂ i = true then decide (idot n (z.sub a) ≤ 0)
          else decide (idot n (z.sub a) < 0)) = true) : okAt f₂ n (-(idot n a)) z i = true := by
        unfold okAt; rw [idot_sub]; exact hz
      exact cert_sound (on a ha) (on b hb) (on c hc) (ok _ _ h₁) (ok _ _ h₂) (ok _ _ h₃)
    · have on (z : IPoint) (hz : idot n (z.sub a) = 0) : 0 ≤ dot n.neg.toPoint z.toPoint + ((idot n a : ℤ) : ℚ) := by
        rw [← idot_cast]; exact_mod_cast (show (0 : ℤ) ≤ idot n.neg z + idot n a by rw [idot_neg_sub, hz]; rfl)
      have ok (z : IPoint) (i : ℕ) (hz : (if hasCorner f₂ i = true then decide (0 ≤ idot n (z.sub a))
          else decide (0 < idot n (z.sub a))) = true) : okAt f₂ n.neg (idot n a) z i = true := by
        unfold okAt; rw [idot_neg_sub]
        by_cases hh : hasCorner f₂ i = true <;> simp only [hh, ite_true, Bool.false_eq_true, ite_false,
          decide_eq_true_eq] at hz ⊢ <;> omega
      exact cert_sound (on a ha) (on b hb) (on c hc) (ok _ _ h₁) (ok _ _ h₂) (ok _ _ h₃)
  · cases h

theorem certOk_sound {k₁ k₂ : ℕ} {f₁ f₂ : Face} {p q r p' q' r' : Point}
    (h : certOk (mkGoodFace k₁ f₁ p q r) (mkGoodFace k₂ f₂ p' q' r') = true) :
    ¬Meets p q r p' q' r' (f₂.Has f₁.a) (f₂.Has f₁.b) (f₂.Has f₁.c) := by
  unfold certOk at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · exact planeApart_sound h
  split at h
  · rename_i p₀ q₀ r₀ a b c h1 h2
    obtain ⟨rfl, rfl, rfl⟩ := mk_ints h1
    obtain ⟨rfl, rfl, rfl⟩ := mk_ints h2
    simp only [show (mkGoodFace k₂ f₂ a.toPoint b.toPoint c.toPoint).f = f₂ from rfl,
      show (mkGoodFace k₁ f₁ p₀.toPoint q₀.toPoint r₀.toPoint).f = f₁ from rfl] at h
    obtain ⟨y, hok⟩ := anyOf_sound h
    obtain ⟨h1, h2, h3⟩ := offsetOn_le a b c y
    simp only [Bool.and_eq_true] at hok
    exact cert_sound h1 h2 h3 hok.1.1 hok.1.2 hok.2
  · cases h

/-! ## A side through the other face -/

/-- `det[b - a, c - a, d - a]` over the rationals. -/
def vol (a b c d : Point) : ℚ := dot (cross (b.sub a) (c.sub a)) (d.sub a)

theorem ivol_cast (a b c d : IPoint) :
    ((ivol a b c d : ℤ) : ℚ) = vol a.toPoint b.toPoint c.toPoint d.toPoint := by
  simp only [ivol, vol, idot, icross, IPoint.sub, dot, cross, Point.sub, IPoint.toPoint]
  push_cast; ring

theorem side_cast (a t₀ t₁ t₂ : IPoint) :
    ((idot (icross (t₁.sub t₀) (t₂.sub t₀)) (a.sub t₀) : ℤ) : ℚ) =
      vol t₀.toPoint t₁.toPoint t₂.toPoint a.toPoint := by
  simp only [vol, idot, icross, IPoint.sub, dot, cross, Point.sub, IPoint.toPoint]
  push_cast; ring

/-- The volumes of the line `a b` against the sides of `t₀ t₁ t₂` add up to the difference of
those of `b` and `a` against the triangle. -/
theorem vol_sum (a b t₀ t₁ t₂ : Point) :
    vol a b t₁ t₂ + vol a b t₂ t₀ + vol a b t₀ t₁ = vol t₀ t₁ t₂ b - vol t₀ t₁ t₂ a := by
  simp only [vol, dot, cross, Point.sub]; ring

/-- ... and, as weights of the corners, give the point where the line meets the plane. -/
theorem vol_point (a b t₀ t₁ t₂ : Point) :
    vol a b t₁ t₂ * t₀.x + vol a b t₂ t₀ * t₁.x + vol a b t₀ t₁ * t₂.x =
        vol t₀ t₁ t₂ b * a.x - vol t₀ t₁ t₂ a * b.x ∧
      vol a b t₁ t₂ * t₀.y + vol a b t₂ t₀ * t₁.y + vol a b t₀ t₁ * t₂.y =
        vol t₀ t₁ t₂ b * a.y - vol t₀ t₁ t₂ a * b.y ∧
      vol a b t₁ t₂ * t₀.z + vol a b t₂ t₀ * t₁.z + vol a b t₀ t₁ * t₂.z =
        vol t₀ t₁ t₂ b * a.z - vol t₀ t₁ t₂ a * b.z := by
  simp only [vol, dot, cross, Point.sub]; refine ⟨?_, ?_, ?_⟩ <;> ring

/-- When `segThrough` holds, some point is a combination of `a b` and of `t₀ t₁ t₂` with
nonnegative weights (`u v` and `w₀ w₁ w₂`), the same positive total on both sides. -/
theorem segThrough_sound {a b t₀ t₁ t₂ : IPoint}
    (h : segThrough (icross (t₁.sub t₀) (t₂.sub t₀)) a b t₀ t₁ t₂ = true) :
    ∃ u v w₀ w₁ w₂ : ℚ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 < u + v ∧
      u + v = w₀ + w₁ + w₂ ∧
      u * a.toPoint.x + v * b.toPoint.x =
        w₀ * t₀.toPoint.x + w₁ * t₁.toPoint.x + w₂ * t₂.toPoint.x ∧
      u * a.toPoint.y + v * b.toPoint.y =
        w₀ * t₀.toPoint.y + w₁ * t₁.toPoint.y + w₂ * t₂.toPoint.y ∧
      u * a.toPoint.z + v * b.toPoint.z =
        w₀ * t₀.toPoint.z + w₁ * t₁.toPoint.z + w₂ * t₂.toPoint.z := by
  simp only [segThrough, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hd, hb⟩, ha⟩, h₀⟩, h₁⟩, h₂⟩ := h
  have cle : ∀ {x y : ℤ}, x ≤ y → (x : ℚ) ≤ y := fun h => by exact_mod_cast h
  have cne : ∀ {x : ℤ}, x ≠ 0 → (x : ℚ) ≠ 0 := fun h => by exact_mod_cast h
  have hd := cne hd
  have hb := cle hb
  have ha := cle ha
  have h₀ := cle h₀
  have h₁ := cle h₁
  have h₂ := cle h₂
  push_cast [side_cast, ivol_cast] at hd hb ha h₀ h₁ h₂
  set A := a.toPoint
  set B := b.toPoint
  set T₀ := t₀.toPoint
  set T₁ := t₁.toPoint
  set T₂ := t₂.toPoint
  set sa := vol T₀ T₁ T₂ A
  set sb := vol T₀ T₁ T₂ B
  set d := sb - sa
  have hd' : d ≠ 0 := hd
  have hb' : 0 ≤ d * sb := hb
  have ha' : d * sa ≤ 0 := ha
  have w₀' : 0 ≤ d * vol A B T₁ T₂ := h₀
  have w₁' : 0 ≤ d * vol A B T₂ T₀ := h₁
  have w₂' : 0 ≤ d * vol A B T₀ T₁ := h₂
  have hs := vol_sum A B T₀ T₁ T₂
  obtain ⟨px, py, pz⟩ := vol_point A B T₀ T₁ T₂
  refine ⟨d * sb, -(d * sa), d * vol A B T₁ T₂, d * vol A B T₂ T₀, d * vol A B T₀ T₁,
    hb', by linarith, w₀', w₁', w₂', ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 < d * d := mul_self_pos.mpr hd'
    linarith
  · linear_combination (-d) * hs
  · linear_combination (-d) * px
  · linear_combination (-d) * py
  · linear_combination (-d) * pz

/-- Nonnegative weights `l` on `g₁`'s corners, positive at corner `i`, and `m` on `g₂`'s, of
one point with one total, solve `lp g₁ g₂ i` once divided by the weight at `i`. -/
theorem lp_of_weights (g₁ g₂ : GoodFace) (i : Fin 3) (w : Fin 6 → ℚ) (h0 : ∀ j, 0 ≤ w j)
    (hs : w 0 + w 1 + w 2 - w 3 - w 4 - w 5 = 0)
    (hx : w 0 * g₁.p.x + w 1 * g₁.q.x + w 2 * g₁.r.x - w 3 * g₂.p.x - w 4 * g₂.q.x -
      w 5 * g₂.r.x = 0)
    (hy : w 0 * g₁.p.y + w 1 * g₁.q.y + w 2 * g₁.r.y - w 3 * g₂.p.y - w 4 * g₂.q.y -
      w 5 * g₂.r.y = 0)
    (hz : w 0 * g₁.p.z + w 1 * g₁.q.z + w 2 * g₁.r.z - w 3 * g₂.p.z - w 4 * g₂.q.z -
      w 5 * g₂.r.z = 0)
    (hi : 0 < w (Fin.castLE (by omega) i)) : ∃ z, Lin.Sat (lp g₁ g₂ i) z := by
  refine ⟨fun j => w j / w (Fin.castLE (by omega) i), ?_⟩
  rw [lp_sat_iff]
  refine ⟨fun j => div_nonneg (h0 j) hi.le, ?_, ?_, ?_, ?_, div_self hi.ne'⟩
  · linear_combination (w (Fin.castLE (by omega) i))⁻¹ * hs
  · linear_combination (w (Fin.castLE (by omega) i))⁻¹ * hx
  · linear_combination (w (Fin.castLE (by omega) i))⁻¹ * hy
  · linear_combination (w (Fin.castLE (by omega) i))⁻¹ * hz

/-- Faces sharing no corner meet when nonnegative weights `l` on `g₁`'s corners (positive
total) and `m` on `g₂`'s give one point with one total. -/
theorem meets_of_weights (g₁ g₂ : GoodFace)
    (hnd : cross (g₁.q.sub g₁.p) (g₁.r.sub g₁.p) ≠ Point.zero) {sa sb sc : Prop}
    (hsa : ¬sa) (hsb : ¬sb) (hsc : ¬sc) (l₀ l₁ l₂ m₀ m₁ m₂ : ℚ)
    (hl₀ : 0 ≤ l₀) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂) (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hpos : 0 < l₀ + l₁ + l₂) (hs : l₀ + l₁ + l₂ = m₀ + m₁ + m₂)
    (hx : l₀ * g₁.p.x + l₁ * g₁.q.x + l₂ * g₁.r.x = m₀ * g₂.p.x + m₁ * g₂.q.x + m₂ * g₂.r.x)
    (hy : l₀ * g₁.p.y + l₁ * g₁.q.y + l₂ * g₁.r.y = m₀ * g₂.p.y + m₁ * g₂.q.y + m₂ * g₂.r.y)
    (hz : l₀ * g₁.p.z + l₁ * g₁.q.z + l₂ * g₁.r.z = m₀ * g₂.p.z + m₁ * g₂.q.z + m₂ * g₂.r.z) :
    Meets g₁.p g₁.q g₁.r g₂.p g₂.q g₂.r sa sb sc := by
  rw [meets_iff_lp g₁ g₂ hnd]
  have h0 : ∀ j, 0 ≤ (![l₀, l₁, l₂, m₀, m₁, m₂] : Fin 6 → ℚ) j := by
    intro j; fin_cases j <;> simpa
  have go := fun i hi => lp_of_weights g₁ g₂ i ![l₀, l₁, l₂, m₀, m₁, m₂] h0
    (by simp only [Matrix.cons_val]; linarith) (by simp only [Matrix.cons_val]; linarith)
    (by simp only [Matrix.cons_val]; linarith) (by simp only [Matrix.cons_val]; linarith) hi
  rcases hl₀.lt_or_eq with h | h
  · exact Or.inl ⟨hsa, go 0 (by simpa using h)⟩
  rcases hl₁.lt_or_eq with h' | h'
  · exact Or.inr (Or.inl ⟨hsb, go 1 (by simpa using h')⟩)
  · exact Or.inr (Or.inr ⟨hsc, go 2 (by simp; linarith)⟩)

theorem sideMeets_sound {k₁ k₂ : ℕ} {f₁ f₂ : Face} {p q r p' q' r' : Point}
    (hnd : cross (q.sub p) (r.sub p) ≠ Point.zero)
    (h : sideMeets (mkGoodFace k₁ f₁ p q r) (mkGoodFace k₂ f₂ p' q' r') = true) :
    Meets p q r p' q' r' (f₂.Has f₁.a) (f₂.Has f₁.b) (f₂.Has f₁.c) := by
  have e : ∀ i, hasCorner f₂ i = false → ¬f₂.Has i := fun i hi hh => by
    rw [← hasCorner_iff] at hh; simp_all
  unfold sideMeets at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨ha₀, hb₀⟩, hc₀⟩, h⟩ := h
  have ha : ¬f₂.Has f₁.a := e _ ha₀
  have hb : ¬f₂.Has f₁.b := e _ hb₀
  have hc : ¬f₂.Has f₁.c := e _ hc₀
  clear ha₀ hb₀ hc₀ e
  split at h
  · rename_i a b c a' b' c' hint hint'
    obtain ⟨rfl, rfl, rfl⟩ := mk_ints hint
    obtain ⟨rfl, rfl, rfl⟩ := mk_ints hint'
    have M := meets_of_weights (mkGoodFace k₁ f₁ a.toPoint b.toPoint c.toPoint)
      (mkGoodFace k₂ f₂ a'.toPoint b'.toPoint c'.toPoint) hnd ha hb hc
    simp only [mkGoodFace] at M
    simp only [Bool.or_eq_true] at h
    rcases h with ((((h | h) | h) | h) | h) | h
    · obtain ⟨u, v, w₀, w₁, w₂, hu, hv, h₀, h₁, h₂, hp, hs, hx, hy, hz⟩ := segThrough_sound h
      exact M u v 0 w₀ w₁ w₂ hu hv le_rfl h₀ h₁ h₂ (by linarith) (by linarith)
        (by linear_combination hx) (by linear_combination hy) (by linear_combination hz)
    · obtain ⟨u, v, w₀, w₁, w₂, hu, hv, h₀, h₁, h₂, hp, hs, hx, hy, hz⟩ := segThrough_sound h
      exact M 0 u v w₀ w₁ w₂ le_rfl hu hv h₀ h₁ h₂ (by linarith) (by linarith)
        (by linear_combination hx) (by linear_combination hy) (by linear_combination hz)
    · obtain ⟨u, v, w₀, w₁, w₂, hu, hv, h₀, h₁, h₂, hp, hs, hx, hy, hz⟩ := segThrough_sound h
      exact M v 0 u w₀ w₁ w₂ hv le_rfl hu h₀ h₁ h₂ (by linarith) (by linarith)
        (by linear_combination hx) (by linear_combination hy) (by linear_combination hz)
    · obtain ⟨u, v, w₀, w₁, w₂, hu, hv, h₀, h₁, h₂, hp, hs, hx, hy, hz⟩ := segThrough_sound h
      exact M w₀ w₁ w₂ u v 0 h₀ h₁ h₂ hu hv le_rfl (by linarith) (by linarith)
        (by linear_combination -hx) (by linear_combination -hy) (by linear_combination -hz)
    · obtain ⟨u, v, w₀, w₁, w₂, hu, hv, h₀, h₁, h₂, hp, hs, hx, hy, hz⟩ := segThrough_sound h
      exact M w₀ w₁ w₂ 0 u v h₀ h₁ h₂ le_rfl hu hv (by linarith) (by linarith)
        (by linear_combination -hx) (by linear_combination -hy) (by linear_combination -hz)
    · obtain ⟨u, v, w₀, w₁, w₂, hu, hv, h₀, h₁, h₂, hp, hs, hx, hy, hz⟩ := segThrough_sound h
      exact M w₀ w₁ w₂ v 0 u h₀ h₁ h₂ hv le_rfl hu (by linarith) (by linarith)
        (by linear_combination -hx) (by linear_combination -hy) (by linear_combination -hz)
  · cases h

theorem intersects_iff {k₁ k₂ : ℕ} {f₁ f₂ : Face} {p q r p' q' r' : Point}
    (hnd : cross (q.sub p) (r.sub p) ≠ Point.zero) :
    intersects (mkGoodFace k₁ f₁ p q r) (mkGoodFace k₂ f₂ p' q' r') = true ↔
      Meets p q r p' q' r' (f₂.Has f₁.a) (f₂.Has f₁.b) (f₂.Has f₁.c) := by
  unfold intersects
  split
  · rename_i hs
    simp only [true_iff]
    exact sideMeets_sound hnd hs
  split
  · rename_i hc
    simp only [Bool.false_eq_true, false_iff]
    exact certOk_sound hc
  · have := meets_iff_lp (mkGoodFace k₁ f₁ p q r) (mkGoodFace k₂ f₂ p' q' r') hnd
      (sa := f₂.Has f₁.a) (sb := f₂.Has f₁.b) (sc := f₂.Has f₁.c)
    simp only [mkGoodFace] at this ⊢
    rw [this]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Lin.feasible_iff]
    have e : ∀ i, hasCorner f₂ i = false ↔ ¬f₂.Has i := fun i => by
      rw [← hasCorner_iff]; simp
    simp only [e, or_assoc]

/-! ## The faces compared -/

theorem not_degenerate_cross (m : Mesh) {f : Face} {p q r : Point} (hd : ¬m.Degenerate f)
    (ha : m.vertex f.a = some p) (hb : m.vertex f.b = some q) (hc : m.vertex f.c = some r) :
    cross (q.sub p) (r.sub p) ≠ Point.zero := fun h => hd ⟨p, q, r, ha, hb, hc, h⟩

theorem ipointAt_map {vs : Array Point} {i : ℕ} {p : Point} (h : vertexAt vs i = some p) :
    ipointAt (vs.map Point.toIPoint?) i = p.toIPoint? := by
  cases i with
  | zero => simp [vertexAt] at h
  | succ j => simp only [vertexAt] at h; simp [ipointAt, h]

theorem mem_goodFaces (m : Mesh) {g : GoodFace} : g ∈ goodFaces m ↔
    ∃ k f p q r, g = mkGoodFace k f p q r ∧ m.face k = some f ∧ m.Proper f ∧
      m.vertex f.a = some p ∧ m.vertex f.b = some q ∧ m.vertex f.c = some r := by
  simp only [goodFaces, parFilterMap_eq, List.mem_filterMap]
  constructor
  · rintro ⟨⟨f, k⟩, hmem, hg⟩
    split at hg
    · rename_i hv
      split at hg
      · rename_i p q r hp hq hr
        cases hg
        rw [ipointAt_map hp, ipointAt_map hq, ipointAt_map hr]
        rw [vertexAt_toArray] at hp hq hr
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv
        refine ⟨k, f, p, q, r, rfl, (mem_numbered m).mp hmem,
          ⟨(indexValid_iff m f).mp hv.1, fun hd => ?_⟩, hp, hq, hr⟩
        have := (degenerate_iff m f).mpr hd
        simp_all
      · cases hg
    · cases hg
  · rintro ⟨k, f, p, q, r, rfl, hf, ⟨hv, hd⟩, hp, hq, hr⟩
    refine ⟨(f, k), (mem_numbered m).mpr hf, ?_⟩
    have h1 : indexValid m.vertices.length f = true := (indexValid_iff m f).mpr hv
    have h2 : degenerate (vertexAt m.vertices.toArray) f = false := by
      cases h : degenerate (vertexAt m.vertices.toArray) f
      · rfl
      · exact absurd ((degenerate_iff m f).mp h) hd
    have hp₀ : vertexAt m.vertices.toArray f.a = some p := by rw [vertexAt_toArray]; exact hp
    have hq₀ : vertexAt m.vertices.toArray f.b = some q := by rw [vertexAt_toArray]; exact hq
    have hr₀ : vertexAt m.vertices.toArray f.c = some r := by rw [vertexAt_toArray]; exact hr
    simp only [h1, h2, Bool.not_false, Bool.and_self, ite_true, hp₀, hq₀, hr₀, ipointAt_map hp₀,
      ipointAt_map hq₀, ipointAt_map hr₀]
    rfl

theorem goodFaces_k_inj (m : Mesh) {g g' : GoodFace} (hg : g ∈ goodFaces m)
    (hg' : g' ∈ goodFaces m) (hk : g.k = g'.k) : g = g' := by
  obtain ⟨k, f, p, q, r, rfl, hf, -, hp, hq, hr⟩ := (mem_goodFaces m).mp hg
  obtain ⟨k', f', p', q', r', rfl, hf', -, hp', hq', hr'⟩ := (mem_goodFaces m).mp hg'
  have hkk : k = k' := by simpa [mkGoodFace] using hk
  subst hkk
  rw [hf] at hf'; cases hf'
  rw [hp] at hp'; cases hp'
  rw [hq] at hq'; cases hq'
  rw [hr] at hr'; cases hr'
  rfl

theorem goodFaces_k_nodup (m : Mesh) : ((goodFaces m).map GoodFace.k).Nodup := by
  have hnd : (goodFaces m).Nodup := by
    rw [goodFaces, parFilterMap_eq]
    apply List.Nodup.filterMap _ ((numbered_snd_nodup m).of_map _)
    intro x x' g hx hx'
    have k1 : g.k = x.2 := by
      simp only [Option.mem_def] at hx
      split at hx
      · split at hx
        · cases hx; rfl
        · cases hx
      · cases hx
    have k2 : g.k = x'.2 := by
      simp only [Option.mem_def] at hx'
      split at hx'
      · split at hx'
        · cases hx'; rfl
        · cases hx'
      · cases hx'
    have f1 : g.f = x.1 := by
      simp only [Option.mem_def] at hx
      split at hx
      · split at hx
        · cases hx; rfl
        · cases hx
      · cases hx
    have f2 : g.f = x'.1 := by
      simp only [Option.mem_def] at hx'
      split at hx'
      · split at hx'
        · cases hx'; rfl
        · cases hx'
      · cases hx'
    exact Prod.ext (f1.symm.trans f2) (k1.symm.trans k2)
  exact hnd.map_on fun g hg g' hg' hk => goodFaces_k_inj m hg hg' hk

/-! ## A face's own plane first -/

theorem IPoint.toPoint_inj {a b : IPoint} (h : a.toPoint = b.toPoint) : a = b := by
  cases a; cases b
  simp only [IPoint.toPoint, pt_eq, Int.cast_inj] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- A corner of the other face at vertex `i` lies in the plane of `p₀ q₀ r₀` when `i` is a
corner of `f` there, so `apartFrom` may take 0 for it. -/
theorem shared_dot (m : Mesh) {f : Face} {p q r w : Point} {p₀ q₀ r₀ z : IPoint} {i : ℕ}
    (hp : m.vertex f.a = some p) (hq : m.vertex f.b = some q) (hr : m.vertex f.c = some r)
    (e₁ : p₀.toPoint = p) (e₂ : q₀.toPoint = q) (e₃ : r₀.toPoint = r)
    (hi : m.vertex i = some w) (hz : z.toPoint = w) :
    (if hasCorner f i = true then (0 : ℤ) else idot (icross (q₀.sub p₀) (r₀.sub p₀)) (z.sub p₀)) =
      idot (icross (q₀.sub p₀) (r₀.sub p₀)) (z.sub p₀) := by
  split
  · rename_i hc
    obtain ⟨d₁, d₂, d₃⟩ := idot_normal p₀ q₀ r₀
    rcases (hasCorner_iff f i).mp hc with rfl | rfl | rfl
    · rw [hp] at hi; cases hi
      obtain rfl := IPoint.toPoint_inj (hz.trans e₁.symm); exact d₁.symm
    · rw [hq] at hi; cases hi
      obtain rfl := IPoint.toPoint_inj (hz.trans e₂.symm); exact d₂.symm
    · rw [hr] at hi; cases hi
      obtain rfl := IPoint.toPoint_inj (hz.trans e₃.symm); exact d₃.symm
  · rfl

/-- `apartFrom` rules a pair out only where `intersects` does. -/
theorem apartFrom_sound (m : Mesh) {g₁ g₂ : GoodFace} (hg₁ : g₁ ∈ goodFaces m)
    (hg₂ : g₂ ∈ goodFaces m) (h : apartFrom (planeOf g₁) g₁.f g₂ = true) :
    intersects g₁ g₂ = false := by
  obtain ⟨k, f, p, q, r, rfl, -, hpr, hp, hq, hr⟩ := (mem_goodFaces m).mp hg₁
  obtain ⟨k', f', p', q', r', rfl, -, -, hp', hq', hr'⟩ := (mem_goodFaces m).mp hg₂
  have hpa : planeApart (mkGoodFace k' f' p' q' r') (mkGoodFace k f p q r) = true := by
    unfold apartFrom planeOf at h
    unfold planeApart
    cases h₁ : (mkGoodFace k f p q r).ints with
    | none => simp [h₁] at h
    | some t =>
      obtain ⟨p₀, q₀, r₀⟩ := t
      cases h₂ : (mkGoodFace k' f' p' q' r').ints with
      | none => simp [h₂] at h
      | some t' =>
        obtain ⟨a, b, c⟩ := t'
        obtain ⟨e₁, e₂, e₃⟩ := mk_ints h₁
        obtain ⟨e₁', e₂', e₃'⟩ := mk_ints h₂
        simp only [h₁, h₂, Option.map_some] at h
        simp only [show (mkGoodFace k f p q r).f = f from rfl,
          show (mkGoodFace k' f' p' q' r').f = f' from rfl] at h ⊢
        rwa [shared_dot m hp hq hr e₁ e₂ e₃ hp' e₁', shared_dot m hp hq hr e₁ e₂ e₃ hq' e₂',
          shared_dot m hp hq hr e₁ e₂ e₃ hr' e₃'] at h
  have h1 := planeApart_sound hpa
  rw [← intersect_iff m hp' hq' hr' hp hq hr] at h1
  have h2 : ¬m.Intersect f f' := fun hI => h1 (intersect_comm m hI)
  rw [intersect_iff m hp hq hr hp' hq' hr'] at h2
  cases hi : intersects (mkGoodFace k f p q r) (mkGoodFace k' f' p' q' r')
  · rfl
  · exact absurd ((intersects_iff (not_degenerate_cross m hpr.2 hp hq hr)).mp hi) h2

theorem intersectsNear_eq (m : Mesh) {g₁ g₂ : GoodFace} (hg₁ : g₁ ∈ goodFaces m)
    (hg₂ : g₂ ∈ goodFaces m) : intersectsNear (planeOf g₁) g₁ g₂ = intersects g₁ g₂ := by
  unfold intersectsNear
  cases h : apartFrom (planeOf g₁) g₁.f g₂
  · simp
  · simp [apartFrom_sound m hg₁ hg₂ h]

/-! ## The list of pairs -/

theorem mem_query (m : Mesh) (bx : GoodFace → IBox) (g₁ g₂ : GoodFace) :
    g₂ ∈ (Tree.build ((goodFaces m).map fun g => (bx g, g))).query (bx g₁) ↔
      g₂ ∈ goodFaces m ∧ (bx g₁).overlaps (bx g₂) = true := by
  rw [(Tree.query_build_perm _ _).mem_iff]
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨b, g⟩, ⟨⟨g', hg', he⟩, ho⟩, rfl⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hg', ho⟩
  · rintro ⟨hg, ho⟩
    exact ⟨(bx g₂, g₂), ⟨⟨g₂, hg, rfl⟩, ho⟩, rfl⟩

theorem query_k_nodup (m : Mesh) (bx : GoodFace → IBox) (b : IBox) :
    (((Tree.build ((goodFaces m).map fun g => (bx g, g))).query b).map GoodFace.k).Nodup := by
  rw [((Tree.query_build_perm _ b).map _).nodup_iff, List.filter_map, List.map_map, List.map_map]
  exact (goodFaces_k_nodup m).sublist (List.filter_sublist.map _)

theorem vertex_of_inRange (m : Mesh) {i : ℕ} (h : m.InRange i) : ∃ p, m.vertex i = some p := by
  obtain ⟨h1, h2⟩ := h
  cases i with
  | zero => omega
  | succ j => exact ⟨m.vertices[j], List.getElem?_eq_getElem (by omega)⟩

theorem coarse_le {s u v : ℚ} (hs : 0 < s) (h : u ≤ v) :
    (((u / s).floor : ℤ) : ℚ) ≤ -(((-(v / s)).floor : ℤ) : ℚ) := by
  have h1 : (((u / s).floor : ℤ) : ℚ) ≤ u / s := Int.floor_le (u / s)
  have h2 : (((-(v / s)).floor : ℤ) : ℚ) ≤ -(v / s) := Int.floor_le (-(v / s))
  have h3 : u / s ≤ v / s := div_le_div_of_nonneg_right h hs.le
  linarith

theorem Box.overlaps_coarse {s : ℚ} (hs : 0 < s) {b c : Box} (h : b.overlaps c = true) :
    (b.coarse s).overlaps (c.coarse s) = true := by
  simp only [Box.overlaps, Box.coarse, IBox.overlaps, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have d := fun {u v : ℚ} (h : u ≤ v) =>
    decide_eq_true (show (u / s).floor ≤ -(-(v / s)).floor by exact_mod_cast coarse_le hs h)
  exact ⟨⟨⟨⟨⟨d h1, d h2⟩, d h3⟩, d h4⟩, d h5⟩, d h6⟩

/-- A shift is division by a power of two, rounded down. -/
theorem shiftRight_eq_floor (x : ℤ) (k : ℕ) : x >>> k = ⌊(x : ℚ) / 2 ^ k⌋ := by
  rw [Int.shiftRight_eq_div_pow, show ((2 : ℚ) ^ k) = ((2 ^ k : ℕ) : ℚ) by push_cast; rfl,
    Rat.floor_intCast_div_natCast]

theorem iboxOf_eq (k : ℕ) (a b c : IPoint) :
    iboxOf k a b c = (triBox a.toPoint b.toPoint c.toPoint).coarse (2 ^ k) := by
  simp only [iboxOf, Box.coarse, triBox, IPoint.toPoint, IBox.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [shiftRight_eq_floor] <;> push_cast <;>
    first | rfl | (rw [neg_div]; rfl)

theorem coarseBox_mk (k' : ℕ) (f : Face) (p q r : Point) (k : ℕ) :
    (mkGoodFace k' f p q r).coarseBox k = (triBox p q r).coarse (2 ^ k) := by
  unfold GoodFace.coarseBox
  split
  · rename_i a b c h
    obtain ⟨rfl, rfl, rfl⟩ := mk_ints h
    exact iboxOf_eq k a b c
  · rfl

theorem mkGoodFace_box (k : ℕ) (f : Face) (p q r : Point) :
    (mkGoodFace k f p q r).box = triBox p q r := rfl

theorem selfIntersectionsOf_spec (m : Mesh) :
    ListsExactly (selfIntersectionsOf m) m.selfIntersections := by
  constructor
  · -- no pair twice
    simp only [selfIntersectionsOf, parFlatMap_eq, parMap_eq]
    rw [List.nodup_flatMap]
    constructor
    · intro g₁ _
      refine List.Nodup.map (fun a b h => by simpa using h) ?_
      refine (List.mergeSort_perm _ _).nodup_iff.mpr ?_
      rw [Tree.queryOnto_eq, List.append_nil]
      exact (query_k_nodup m _ _).sublist (List.filter_sublist.map _)
    · have hp : (goodFaces m).Pairwise fun a b => a.k ≠ b.k := List.pairwise_map.mp (goodFaces_k_nodup m)
      refine hp.imp fun {a b} hab => ?_
      simp only [Function.onFun]
      rw [List.disjoint_iff_ne]
      intro x hx y hy hxy
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hy
      exact hab (Prod.mk.inj hxy).1
  · rintro ⟨k₁, k₂⟩
    simp only [selfIntersectionsOf, pairsWith, parFlatMap_eq, parMap_eq, List.mem_flatMap, List.mem_map, (List.mergeSort_perm _ _).mem_iff,
      List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq,
      Tree.queryOnto_eq, List.append_nil, mem_query m (fun g => g.coarseBox (coarseShift m)),
      Mesh.selfIntersections, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g₁, hg₁, _, ⟨g₂, ⟨⟨hg₂, -⟩, hlt, hint⟩, rfl⟩, rfl, rfl⟩
      rw [intersectsNear_eq m hg₁ hg₂] at hint
      obtain ⟨k, f, p, q, r, rfl, hf, hpr, hp, hq, hr⟩ := (mem_goodFaces m).mp hg₁
      obtain ⟨k', f', p', q', r', rfl, hf', hpr', hp', hq', hr'⟩ := (mem_goodFaces m).mp hg₂
      refine ⟨hlt, f, f', hf, hf', hpr, hpr', ?_⟩
      rw [intersect_iff m hp hq hr hp' hq' hr']
      exact (intersects_iff (not_degenerate_cross m hpr.2 hp hq hr)).mp hint
    · rintro ⟨hlt, f, f', hf, hf', hpr, hpr', hI⟩
      obtain ⟨p, hp⟩ := vertex_of_inRange m hpr.1.1
      obtain ⟨q, hq⟩ := vertex_of_inRange m hpr.1.2.1
      obtain ⟨r, hr⟩ := vertex_of_inRange m hpr.1.2.2.1
      obtain ⟨p', hp'⟩ := vertex_of_inRange m hpr'.1.1
      obtain ⟨q', hq'⟩ := vertex_of_inRange m hpr'.1.2.1
      obtain ⟨r', hr'⟩ := vertex_of_inRange m hpr'.1.2.2.1
      have hM := (intersect_iff m hp hq hr hp' hq' hr').mp hI
      obtain ⟨x, hx1, hx2, -⟩ := hM
      have hg₁ := (mem_goodFaces m).mpr ⟨_, _, _, _, _, rfl, hf, hpr, hp, hq, hr⟩
      have hg₂ := (mem_goodFaces m).mpr ⟨_, _, _, _, _, rfl, hf', hpr', hp', hq', hr'⟩
      refine ⟨mkGoodFace k₁ f p q r, hg₁, _, ⟨mkGoodFace k₂ f' p' q' r', ⟨⟨hg₂, ?_⟩, hlt, ?_⟩, rfl⟩,
        rfl, rfl⟩
      · rw [coarseBox_mk, coarseBox_mk]
        exact Box.overlaps_coarse (by positivity)
          (Box.overlaps_of_contains (triBox_contains hx1) (triBox_contains hx2))
      · rw [intersectsNear_eq m hg₁ hg₂]
        exact (intersects_iff (not_degenerate_cross m hpr.2 hp hq hr)).mpr
          ((intersect_iff m hp hq hr hp' hq' hr').mp hI)

/-! ## Scaling changes nothing -/

/-- `s p`. -/
def sc (s : ℚ) (p : Point) : Point := ⟨s * p.x, s * p.y, s * p.z⟩

theorem sc_inj {s : ℚ} (hs : s ≠ 0) {p q : Point} : sc s p = sc s q ↔ p = q := by
  simp only [sc, pt_eq, mul_right_inj' hs]

theorem comb_sc (s a b c : ℚ) (p q r : Point) :
    comb a (sc s p) b (sc s q) c (sc s r) = sc s (comb a p b q c r) := by
  simp only [comb, sc, pt_eq]; refine ⟨?_, ?_, ?_⟩ <;> ring

theorem isConvexComb_sc {s : ℚ} (hs : s ≠ 0) {x p q r : Point} {a b c : ℚ} :
    IsConvexComb (sc s x) (sc s p) (sc s q) (sc s r) a b c ↔ IsConvexComb x p q r a b c := by
  simp only [IsConvexComb, comb_sc, sc_inj hs]

theorem meets_sc {s : ℚ} (hs : s ≠ 0) {p q r p' q' r' : Point} {sa sb sc' : Prop} :
    Meets (sc s p) (sc s q) (sc s r) (sc s p') (sc s q') (sc s r') sa sb sc' ↔
      Meets p q r p' q' r' sa sb sc' := by
  have back : ∀ x, sc s (sc s⁻¹ x) = x := fun x => by
    simp only [sc, pt_eq]; field_simp; simp
  simp only [Meets, InTri, InPart]
  constructor
  · rintro ⟨x, h1, h2, h3⟩
    rw [← back x] at h1 h2 h3
    simp only [isConvexComb_sc hs] at h1 h2 h3
    exact ⟨_, h1, h2, h3⟩
  · rintro ⟨x, h1, h2, h3⟩
    refine ⟨sc s x, ?_, ?_, ?_⟩ <;> simpa only [isConvexComb_sc hs]

theorem scale_face (s : ℚ) (m : Mesh) (k : ℕ) : (scaleMesh s m).face k = m.face k := by
  cases k <;> rfl

theorem scale_vertex (s : ℚ) (m : Mesh) (i : ℕ) :
    (scaleMesh s m).vertex i = (m.vertex i).map (sc s) := by
  cases i <;> simp [Mesh.vertex, scaleMesh]; rfl

theorem scale_indexValid (s : ℚ) (m : Mesh) (f : Face) :
    (scaleMesh s m).IndexValid f ↔ m.IndexValid f := by
  simp [Mesh.IndexValid, Mesh.InRange, scaleMesh]

theorem cross_sc (s : ℚ) (p q r : Point) :
    cross ((sc s q).sub (sc s p)) ((sc s r).sub (sc s p)) = sc (s * s) (cross (q.sub p) (r.sub p)) := by
  simp only [cross, Point.sub, sc, pt_eq]; refine ⟨?_, ?_, ?_⟩ <;> ring

theorem scale_degenerate {s : ℚ} (hs : s ≠ 0) (m : Mesh) (f : Face) :
    (scaleMesh s m).Degenerate f ↔ m.Degenerate f := by
  have z : ∀ u : Point, sc (s * s) u = Point.zero ↔ u = Point.zero := fun u => by
    have := sc_inj (mul_ne_zero hs hs) (p := u) (q := Point.zero)
    rwa [show sc (s * s) Point.zero = Point.zero by simp [sc, Point.zero]] at this
  simp only [Mesh.Degenerate, scale_vertex, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, _, _, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, ⟨r, hr, rfl⟩, h⟩
    exact ⟨p, q, r, hp, hq, hr, (z _).mp (by rw [← cross_sc]; exact h)⟩
  · rintro ⟨p, q, r, hp, hq, hr, h⟩
    exact ⟨_, _, _, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩, ⟨r, hr, rfl⟩, by rw [cross_sc]; exact (z _).mpr h⟩

theorem scale_selfIntersections {s : ℚ} (hs : s ≠ 0) (m : Mesh) :
    (scaleMesh s m).selfIntersections = m.selfIntersections := by
  ext ⟨k₁, k₂⟩
  simp only [Mesh.selfIntersections, Set.mem_ofPred_eq, scale_face, Mesh.Proper,
    scale_indexValid, scale_degenerate hs]
  refine and_congr_right fun _ => exists_congr fun f => exists_congr fun f' => ?_
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hpr =>
    and_congr_right fun hpr' => ?_
  obtain ⟨p, hp⟩ := vertex_of_inRange m hpr.1.1
  obtain ⟨q, hq⟩ := vertex_of_inRange m hpr.1.2.1
  obtain ⟨r, hr⟩ := vertex_of_inRange m hpr.1.2.2.1
  obtain ⟨p', hp'⟩ := vertex_of_inRange m hpr'.1.1
  obtain ⟨q', hq'⟩ := vertex_of_inRange m hpr'.1.2.1
  obtain ⟨r', hr'⟩ := vertex_of_inRange m hpr'.1.2.2.1
  have sv : ∀ {i} {u : Point}, m.vertex i = some u → (scaleMesh s m).vertex i = some (sc s u) :=
    fun h => by rw [scale_vertex, h]; rfl
  rw [intersect_iff m hp hq hr hp' hq' hr', intersect_iff _ (sv hp) (sv hq) (sv hr) (sv hp')
    (sv hq') (sv hr'), meets_sc hs]

/-- Check 6 is computed exactly. -/
theorem selfIntersections_spec (m : Mesh) :
    ListsExactly (selfIntersections m) m.selfIntersections := by
  have h := selfIntersectionsOf_spec (scaleMesh (intScale m) m)
  rwa [scale_selfIntersections (by simp [intScale])] at h

theorem selfIntersectionsTakeOf_eq (m : Mesh) (n : ℕ) :
    selfIntersectionsTakeOf m n = (selfIntersectionsOf m).take n := by
  simp only [selfIntersectionsTakeOf, selfIntersectionsOf, flatMapTake_eq, parFlatMap_eq]

/-- The capped list is the first `n` pairs of the full one; the flag says whether it has more. -/
theorem selfIntersectionsCapped_eq (m : Mesh) (n : ℕ) :
    selfIntersectionsCapped m n =
      ((selfIntersections m).take n, decide (n < (selfIntersections m).length)) := by
  have e : selfIntersectionsTake m (n + 1) = (selfIntersections m).take (n + 1) :=
    selfIntersectionsTakeOf_eq _ _
  simp only [selfIntersectionsCapped, e, List.take_take, List.length_take, Prod.mk.injEq]
  constructor
  · rw [Nat.min_def]; simp
  · simp only [decide_eq_decide]; omega

end MeshCheck.Check
