import MeshCheck.Check.Linear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# `Lin.feasible` decides satisfiability exactly
-/

namespace MeshCheck.Check.Lin

open Finset

variable {n : ℕ}

/-- The value `a · x + b`. -/
def val (c : Lin n) (x : Fin n → ℚ) : ℚ := ∑ j, c.a[j.1] * x j + c.b

/-- The constraint holds at `x`. -/
def Holds (c : Lin n) (x : Fin n → ℚ) : Prop := if c.eq then c.val x = 0 else 0 ≤ c.val x

def Sat (cs : List (Lin n)) (x : Fin n → ℚ) : Prop := ∀ c ∈ cs, c.Holds x

theorem val_comb (s : ℚ) (c : Lin n) (t : ℚ) (d : Lin n) (e : Bool) (x : Fin n → ℚ) :
    (comb s c t d e).val x = s * c.val x + t * d.val x := by
  simp only [val, comb, Vector.getElem_ofFn]
  have h : ∀ j : Fin n, (s * c.a[j.1] + t * d.a[j.1]) * x j =
      s * (c.a[j.1] * x j) + t * (d.a[j.1] * x j) := fun j => by ring
  simp only [h, sum_add_distrib, ← mul_sum]
  ring

@[simp] theorem comb_eq (s : ℚ) (c : Lin n) (t : ℚ) (d : Lin n) (e : Bool) :
    (comb s c t d e).eq = e := rfl

theorem holds_congr {c d : Lin n} {x y : Fin n → ℚ} (hv : c.val x = d.val y) (he : c.eq = d.eq) :
    c.Holds x ↔ d.Holds y := by
  simp [Holds, he, hv]

theorem val_update (c : Lin n) (x : Fin n → ℚ) (k : Fin n) (v : ℚ) :
    c.val (Function.update x k v) = c.val x + c.a[k.1] * (v - x k) := by
  simp only [val]
  have : ∀ j, c.a[j.1] * Function.update x k v j =
      c.a[j.1] * x j + if j = k then c.a[j.1] * (v - x k) else 0 := by
    intro j
    by_cases h : j = k
    · subst h; simp; ring
    · simp [h]
  simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

theorem comb_a (s : ℚ) (c : Lin n) (t : ℚ) (d : Lin n) (e : Bool) (j : Fin n) :
    (comb s c t d e).a[j.1] = s * c.a[j.1] + t * d.a[j.1] := by
  simp [comb]

/-- Between finitely many lower and upper bounds, each lower ≤ each upper, there is a point. -/
theorem exists_between_lists (L U : List ℚ) (h : ∀ l ∈ L, ∀ u ∈ U, l ≤ u) :
    ∃ t, (∀ l ∈ L, l ≤ t) ∧ ∀ u ∈ U, t ≤ u := by
  induction L with
  | nil =>
    clear h
    induction U with
    | nil => exact ⟨0, by simp, by simp⟩
    | cons u U ih =>
      obtain ⟨t, -, ht⟩ := ih
      refine ⟨min u t, by simp, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ht v hv)
  | cons l L ih =>
    obtain ⟨t, hl, hU⟩ := ih fun l' hl' u hu => h l' (List.mem_cons_of_mem _ hl') u hu
    refine ⟨max l t, ?_, ?_⟩
    · intro l' hl'
      rcases List.mem_cons.mp hl' with rfl | hl'
      · exact le_max_left _ _
      · exact (hl l' hl').trans (le_max_right _ _)
    · intro u hu
      exact max_le (h l List.mem_cons_self u hu) (hU u hu)

theorem holds_update_of_zero {c : Lin n} {k : Fin n} (hk : c.a[k.1] = 0) (x : Fin n → ℚ) (v : ℚ) :
    c.Holds (Function.update x k v) ↔ c.Holds x := by
  simp [Holds, val_update, hk]

theorem elim_sat_iff (k : Fin n) (cs : List (Lin n)) :
    (∃ x, Sat (elim k cs) x) ↔ ∃ x, Sat cs x := by
  unfold elim
  split
  · -- substitution with the equality `e`
    rename_i e he
    have hemem := List.mem_of_find?_eq_some he
    have hep := List.find?_some he
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hep
    obtain ⟨heq, hek⟩ := hep
    constructor
    · rintro ⟨x, hx⟩
      -- set x_k so that e holds
      refine ⟨Function.update x k (x k - e.val x / e.a[k.1]), fun c hc => ?_⟩
      have hc' := hx _ (List.mem_map_of_mem hc)
      have hval : c.val (Function.update x k (x k - e.val x / e.a[k.1])) =
          (comb 1 c (-(c.a[k.1] / e.a[k.1])) e c.eq).val x := by
        rw [val_comb, val_update]; field_simp; ring
      exact (holds_congr hval (comb_eq ..).symm).mpr hc'
    · rintro ⟨x, hx⟩
      refine ⟨x, fun c' hc' => ?_⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      have he := hx e hemem
      simp only [Holds, heq, ite_true] at he
      exact (holds_congr (c := comb 1 c (-(c.a[k.1] / e.a[k.1])) e c.eq) (by rw [val_comb, he]; ring)
        (comb_eq ..)).mpr (hx c hc)
  · -- Fourier–Motzkin
    rename_i hnone
    dsimp only
    have heq0 : ∀ c ∈ cs, c.eq = true → c.a[k.1] = 0 := by
      intro c hc hceq
      have := List.find?_eq_none.mp hnone c hc
      simpa [hceq] using this
    constructor
    · rintro ⟨x, hx⟩
      have hkeep : ∀ c ∈ cs, (c.eq || c.a[k.1] == 0) = true → c.Holds x := fun c hc h =>
        hx c (List.mem_append_left _ (List.mem_filter.mpr ⟨hc, h⟩))
      have hpair : ∀ p ∈ cs, p.eq = false → 0 < p.a[k.1] → ∀ q ∈ cs, q.eq = false →
          q.a[k.1] < 0 → 0 ≤ (-q.a[k.1]) * p.val x + p.a[k.1] * q.val x := by
        intro p hp hpe hpk q hq hqe hqk
        have := hx (comb (-q.a[k.1]) p p.a[k.1] q false) (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hpe, hpk]⟩,
            List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp [hqe, hqk]⟩, rfl⟩⟩))
        simpa only [Holds, comb_eq, Bool.false_eq_true, ite_false, val_comb] using this
      -- bounds on the new x_k
      obtain ⟨t, ht1, ht2⟩ := exists_between_lists
        ((cs.filter fun (c : Lin n) => !c.eq && 0 < c.a[k.1]).map
          fun (p : Lin n) => x k - p.val x / p.a[k.1])
        ((cs.filter fun (c : Lin n) => !c.eq && c.a[k.1] < 0).map
          fun (q : Lin n) => x k - q.val x / q.a[k.1])
        (by
          intro l hl u hu
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
          simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
            decide_eq_true_eq] at hp hq
          have h := hpair p hp.1 hp.2.1 hp.2.2 q hq.1 hq.2.1 hq.2.2
          have hpk := hp.2.2
          have hqk := hq.2.2
          rw [sub_le_sub_iff_left]
          have hd : q.val x / q.a[k.1] - p.val x / p.a[k.1] =
              (-q.a[k.1] * p.val x + p.a[k.1] * q.val x) / (q.a[k.1] * p.a[k.1]) := by
            have := hpk.ne'
            have := hqk.ne
            field_simp; ring
          have : (-q.a[k.1] * p.val x + p.a[k.1] * q.val x) / (q.a[k.1] * p.a[k.1]) ≤ 0 :=
            div_nonpos_iff.mpr (Or.inl ⟨h, (mul_neg_of_neg_of_pos hqk hpk).le⟩)
          linarith)
      refine ⟨Function.update x k t, fun c hc => ?_⟩
      by_cases hz : c.a[k.1] = 0
      · exact (holds_update_of_zero hz x t).mpr (hkeep c hc (by simp [hz]))
      · have hceq : c.eq = false := by
          by_contra h
          exact hz (heq0 c hc (by simpa using h))
        simp only [Holds, hceq, Bool.false_eq_true, ite_false, val_update]
        rcases lt_or_gt_of_ne hz with hneg | hpos
        · have := ht2 _ (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [hceq, hneg]⟩, rfl⟩)
          have h' : 0 ≤ (x k - c.val x / c.a[k.1] - t) * (-c.a[k.1]) :=
            mul_nonneg (by linarith) (by linarith)
          have : (x k - c.val x / c.a[k.1] - t) * (-c.a[k.1]) = c.val x + c.a[k.1] * (t - x k) := by
            field_simp; ring
          linarith
        · have := ht1 _ (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, by simp [hceq, hpos]⟩, rfl⟩)
          have h' : 0 ≤ (t - (x k - c.val x / c.a[k.1])) * c.a[k.1] :=
            mul_nonneg (by linarith) hpos.le
          have : (t - (x k - c.val x / c.a[k.1])) * c.a[k.1] = c.val x + c.a[k.1] * (t - x k) := by
            field_simp; ring
          linarith
    · rintro ⟨x, hx⟩
      refine ⟨x, fun c hc => ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · exact hx c (List.mem_filter.mp hc).1
      · obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
        simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_true_eq] at hp hq
        have h1 := hx p hp.1
        have h2 := hx q hq.1
        simp only [Holds, hp.2.1, hq.2.1, Bool.false_eq_true, ite_false] at h1 h2
        simp only [Holds, comb_eq, Bool.false_eq_true, ite_false, val_comb]
        have := hq.2.2
        have := hp.2.2
        nlinarith

theorem elim_a_k (k : Fin n) (cs : List (Lin n)) : ∀ c ∈ elim k cs, c.a[k.1] = 0 := by
  unfold elim
  split
  · rename_i e he
    have hep := List.find?_some he
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hep
    intro c hc
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hc
    rw [comb_a, neg_mul, div_mul_cancel₀ _ hep.2]; ring
  · rename_i hnone
    dsimp only
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨hc, h⟩ := List.mem_filter.mp hc
      by_cases hz : c.a[k.1] = 0
      · exact hz
      · have hceq : c.eq = true := by simpa [hz] using h
        have := List.find?_eq_none.mp hnone c hc
        simp [hceq, hz] at this
    · obtain ⟨p, -, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hc
      rw [comb_a]; ring

theorem elim_a_zero (k j : Fin n) (cs : List (Lin n)) (h : ∀ c ∈ cs, c.a[j.1] = 0) :
    ∀ c ∈ elim k cs, c.a[j.1] = 0 := by
  unfold elim
  split
  · rename_i e he
    intro c hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    rw [comb_a, h c0 hc0, h e (List.mem_of_find?_eq_some he)]; ring
  · dsimp only
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h c (List.mem_filter.mp hc).1
    · obtain ⟨p, hp, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
      rw [comb_a, h p (List.mem_filter.mp hp).1, h q (List.mem_filter.mp hq).1]; ring

theorem foldl_elim (ks : List (Fin n)) (cs : List (Lin n)) :
    ((∃ x, Sat (ks.foldl (fun cs k => elim k cs) cs) x) ↔ ∃ x, Sat cs x) ∧
      ∀ c ∈ ks.foldl (fun cs k => elim k cs) cs, ∀ j ∈ ks, c.a[j.1] = 0 := by
  induction ks generalizing cs with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨h1, h2⟩ := ih (elim k cs)
    refine ⟨h1.trans (elim_sat_iff k cs), fun c hc j hj => ?_⟩
    rcases List.mem_cons.mp hj with hjk | hj
    · -- zeros at k survive the later eliminations
      rw [hjk]
      have key : ∀ (ks : List (Fin n)) (cs : List (Lin n)), (∀ c ∈ cs, c.a[k.1] = 0) →
          ∀ c ∈ ks.foldl (fun cs k => elim k cs) cs, c.a[k.1] = 0 := by
        intro ks
        induction ks with
        | nil => simp
        | cons k' ks ih' => exact fun cs h => ih' _ (elim_a_zero k' k cs h)
      exact key ks (elim k cs) (elim_a_k k cs) c hc
    · exact h2 c hc j hj

theorem val_of_zero {c : Lin n} (h : ∀ j : Fin n, c.a[j.1] = 0) (x : Fin n → ℚ) : c.val x = c.b := by
  simp [val, h]

theorem feasible_iff (cs : List (Lin n)) : feasible cs = true ↔ ∃ x, Sat cs x := by
  obtain ⟨h1, h2⟩ := foldl_elim (List.finRange n) cs
  rw [← h1, feasible, List.all_eq_true]
  have hz : ∀ c ∈ (List.finRange n).foldl (fun cs k => elim k cs) cs, ∀ j : Fin n, c.a[j.1] = 0 :=
    fun c hc j => h2 c hc j (List.mem_finRange j)
  constructor
  · intro h
    refine ⟨0, fun c hc => ?_⟩
    have := h c hc
    simp only [constOk] at this
    simp only [Holds, val_of_zero (hz c hc)]
    split <;> simp_all
  · rintro ⟨x, hx⟩ c hc
    have := hx c hc
    simp only [Holds, val_of_zero (hz c hc)] at this
    simp only [constOk]
    split <;> simp_all

end MeshCheck.Check.Lin
