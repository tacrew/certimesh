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
  split at h
  · rename_i a' b' c' ha hb hc
    cases h
    exact ⟨IPoint.toPoint_of ha, IPoint.toPoint_of hb, IPoint.toPoint_of hc⟩
  · cases h

theorem mk_dirs {k : ℕ} {f : Face} {p q r : Point} {y : IPoint} {c : ℤ}
    (h : (y, c) ∈ (mkGoodFace k f p q r).dirs) :
    0 ≤ dot y.toPoint p + c ∧ 0 ≤ dot y.toPoint q + c ∧ 0 ≤ dot y.toPoint r + c := by
  simp only [mkGoodFace] at h
  split at h
  · rename_i a b c' hint
    have hp := mk_ints (k := k) (f := f) (p := p) (q := q) (r := r) (a := a) (b := b) (c := c')
      (by simp [mkGoodFace, hint])
    obtain ⟨rfl, rfl, rfl⟩ := hp
    simp only [certDirs, List.mem_map] at h
    obtain ⟨y', -, hy⟩ := h
    simp only [Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl⟩ := hy
    simp only [← idot_cast]
    refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> norm_cast <;> omega
  · simp at h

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

theorem certOk_sound {k₁ k₂ : ℕ} {f₁ f₂ : Face} {p q r p' q' r' : Point}
    (h : certOk (mkGoodFace k₁ f₁ p q r) (mkGoodFace k₂ f₂ p' q' r') = true) :
    ¬Meets p q r p' q' r' (f₂.Has f₁.a) (f₂.Has f₁.b) (f₂.Has f₁.c) := by
  unfold certOk at h
  split at h
  · cases h
  · rename_i a b c hint
    obtain ⟨rfl, rfl, rfl⟩ := mk_ints hint
    simp only [show (mkGoodFace k₁ f₁ a.toPoint b.toPoint c.toPoint).f = f₁ from rfl,
      show (mkGoodFace k₂ f₂ p' q' r').f = f₂ from rfl, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨⟨y, c₀⟩, hd, hok⟩ := List.any_eq_true.mp h
      obtain ⟨h1, h2, h3⟩ := mk_dirs hd
      simp only [Bool.and_eq_true] at hok
      exact cert_sound h1 h2 h3 hok.1.1 hok.1.2 hok.2
    · split at h
      · cases h
      · rename_i a' b' c' hint'
        obtain ⟨rfl, rfl, rfl⟩ := mk_ints hint'
        obtain ⟨y, -, hok⟩ : ∃ y, True ∧ _ := by
          rcases Bool.or_eq_true _ _ ▸ h with h | h
          · obtain ⟨y, -, hok⟩ := List.any_eq_true.mp h
            exact ⟨y, trivial, hok⟩
          · obtain ⟨y, -, hok⟩ := List.any_eq_true.mp h
            exact ⟨y, trivial, hok⟩
        obtain ⟨h1, h2, h3⟩ := offsetOn_le a' b' c' y
        simp only [Bool.and_eq_true] at hok
        exact cert_sound h1 h2 h3 hok.1.1 hok.1.2 hok.2

theorem intersects_iff {k₁ k₂ : ℕ} {f₁ f₂ : Face} {p q r p' q' r' : Point}
    (hnd : cross (q.sub p) (r.sub p) ≠ Point.zero) :
    intersects (mkGoodFace k₁ f₁ p q r) (mkGoodFace k₂ f₂ p' q' r') = true ↔
      Meets p q r p' q' r' (f₂.Has f₁.a) (f₂.Has f₁.b) (f₂.Has f₁.c) := by
  unfold intersects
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
    have h2 : degenerate m.vertices.toArray f = false := by
      cases h : degenerate m.vertices.toArray f
      · rfl
      · exact absurd ((degenerate_iff m f).mp h) hd
    simp only [h1, h2, Bool.not_false, Bool.and_self, ite_true, vertexAt_toArray, hp, hq, hr]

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

/-! ## The list of pairs -/

theorem mem_query (m : Mesh) (bx : GoodFace → Box) (g₁ g₂ : GoodFace) :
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

theorem query_k_nodup (m : Mesh) (bx : GoodFace → Box) (b : Box) :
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
  simp only [Box.overlaps, Box.coarse, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have d := fun {u v : ℚ} (h : u ≤ v) => decide_eq_true (coarse_le hs h)
  exact ⟨⟨⟨⟨⟨d h1, d h2⟩, d h3⟩, d h4⟩, d h5⟩, d h6⟩

theorem coarseScale_pos (m : Mesh) : 0 < coarseScale m := by
  unfold coarseScale; positivity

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
    simp only [selfIntersectionsOf, parFlatMap_eq, parMap_eq, List.mem_flatMap, List.mem_map, (List.mergeSort_perm _ _).mem_iff,
      List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq,
      mem_query m (fun g => g.box.coarse (coarseScale m)),
      Mesh.selfIntersections, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g₁, hg₁, _, ⟨g₂, ⟨⟨hg₂, -⟩, hlt, hint⟩, rfl⟩, rfl, rfl⟩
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
      refine ⟨mkGoodFace k₁ f p q r, (mem_goodFaces m).mpr ⟨_, _, _, _, _, rfl, hf, hpr, hp, hq, hr⟩,
        _, ⟨mkGoodFace k₂ f' p' q' r', ⟨⟨(mem_goodFaces m).mpr ⟨_, _, _, _, _, rfl, hf', hpr', hp',
          hq', hr'⟩, ?_⟩, hlt, ?_⟩, rfl⟩, rfl, rfl⟩
      · rw [mkGoodFace_box, mkGoodFace_box]
        exact Box.overlaps_coarse (coarseScale_pos m)
          (Box.overlaps_of_contains (triBox_contains hx1) (triBox_contains hx2))
      · exact (intersects_iff (not_degenerate_cross m hpr.2 hp hq hr)).mpr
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

end MeshCheck.Check
