import MeshCheck.Check.Checker
import MeshCheck.Proofs.Group

/-!
# Sides grouped by sorting are exact

`sortedSides` packs each (side, face) into one number and sorts them; `runsWhere` reads the
sorted numbers as runs of one side each. Here: the runs of a sorted list are exactly the
sides with exactly their faces (`listsWithFaces_runs`), for any list of (side, face) entries
whose sides and faces fit the packing.
-/

namespace MeshCheck.Check

open Spec

/-- All runs of equal `x / f`, with the `x % f` of each (`runsWhere` keeps some of them). -/
def runs (f : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => []
  | x :: xs =>
    match runs f xs with
    | (k, vs) :: rest =>
      if x / f = k then (k, x % f :: vs) :: rest else (x / f, [x % f]) :: (k, vs) :: rest
    | [] => [(x / f, [x % f])]

/-! ## `runsWhere` keeps the runs satisfying `Q` -/

theorem foldr_runStep (Q : ℕ × List ℕ → Bool) (f : ℕ) (xs : List ℕ) :
    match xs.foldr (runStep Q f) (none, []) with
    | (some r, rs) => ∃ R, runs f xs = r :: R ∧ rs = R.filter Q
    | (none, rs) => xs = [] ∧ rs = [] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldr_cons]
    rcases hs : xs.foldr (runStep Q f) (none, []) with ⟨_ | ⟨k, vs⟩, rs⟩
    · rw [hs] at ih
      obtain ⟨rfl, rfl⟩ := ih
      exact ⟨[], by simp [runs], by simp⟩
    · rw [hs] at ih
      obtain ⟨R, hR, rfl⟩ := ih
      by_cases hx : x / f = k
      · simp only [runStep, hx, beq_self_eq_true, ite_true]
        exact ⟨R, by simp [runs, hR, hx], rfl⟩
      · simp only [runStep, beq_iff_eq, hx, ite_false]
        refine ⟨(k, vs) :: R, by simp [runs, hR, hx], ?_⟩
        simp only [keepRun, List.filter_cons]

theorem runsWhere_eq (Q : ℕ × List ℕ → Bool) (f : ℕ) (a : Array ℕ) :
    runsWhere Q f a = (runs f a.toList).filter Q := by
  have h := foldr_runStep Q f a.toList
  rw [Array.foldr_toList] at h
  unfold runsWhere
  rcases hs : a.foldr (runStep Q f) (none, []) with ⟨_ | r, rs⟩ <;> rw [hs] at h
  · obtain ⟨h1, rfl⟩ := h
    simp [h1, runs]
  · obtain ⟨R, hR, rfl⟩ := h
    simp only [hR, keepRun, List.filter_cons]

/-! ## The runs of a sorted list -/

/-- What the runs of `xs` are: keys increasing, each key's values those of the entries with
that key, and a key for each entry. -/
def RunsOf (f : ℕ) (xs : List ℕ) (rs : List (ℕ × List ℕ)) : Prop :=
  rs.Pairwise (fun a b => a.1 < b.1) ∧
  (∀ r ∈ rs, r.2 = (xs.filter fun x => x / f = r.1).map (· % f)) ∧
  (∀ K, (∃ r ∈ rs, r.1 = K) ↔ ∃ x ∈ xs, x / f = K)

theorem runsOf_runs (f : ℕ) {xs : List ℕ} (hs : xs.Pairwise (· ≤ ·)) :
    RunsOf f xs (runs f xs) := by
  induction xs with
  | nil => simp [RunsOf, runs]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hs
    obtain ⟨hpw, hval, hkey⟩ := ih hs.2
    have hle : ∀ y ∈ xs, x / f ≤ y / f := fun y hy => Nat.div_le_div_right (hs.1 y hy)
    rcases hr : runs f xs with _ | ⟨⟨k, vs⟩, rest⟩
    · -- no runs: `xs` is empty
      have hnil : xs = [] := by
        rcases xs with _ | ⟨y, ys⟩
        · rfl
        · obtain ⟨r, hr', -⟩ := (hkey (y / f)).mpr ⟨y, List.mem_cons_self .., rfl⟩
          simp [hr] at hr'
      subst hnil
      simp [RunsOf, runs]
    · rw [hr] at hpw hval hkey
      rw [List.pairwise_cons] at hpw
      -- every entry of `xs` has key at least `k`, and some has key `k`
      have hk : ∀ y ∈ xs, k ≤ y / f := by
        intro y hy
        obtain ⟨r, hr', hrk⟩ := (hkey (y / f)).mpr ⟨y, hy, rfl⟩
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact hrk.le
        · exact hrk ▸ (hpw.1 r hr').le
      obtain ⟨y₀, hy₀, hy₀k⟩ := (hkey k).mp ⟨(k, vs), List.mem_cons_self .., rfl⟩
      have hxk : x / f ≤ k := hy₀k ▸ hle y₀ hy₀
      have hvs := hval (k, vs) (List.mem_cons_self ..)
      simp only at hvs
      have hpk : ∀ r ∈ rest, k < r.1 := hpw.1
      have hrest : ∀ r ∈ rest, r.2 = (xs.filter fun x => x / f = r.1).map (· % f) :=
        fun r h => hval r (List.mem_cons_of_mem _ h)
      simp only [runs, hr]
      by_cases hx : x / f = k
      · simp only [hx, ite_true]
        refine ⟨List.pairwise_cons.mpr ⟨hpw.1, hpw.2⟩, fun r hr' => ?_, fun K => ?_⟩
        · rcases List.mem_cons.mp hr' with rfl | hr'
          · simpa [List.filter_cons, hx] using hvs
          · have := hpk r hr'
            rw [hrest r hr', List.filter_cons_of_neg (by simp; omega)]
        · have := hkey K
          simp only [List.mem_cons, exists_eq_or_imp] at this ⊢
          rw [this]
          constructor
          · exact Or.inr
          · rintro (h | h)
            · exact ⟨y₀, hy₀, by omega⟩
            · exact h
      · have hlt : x / f < k := lt_of_le_of_ne hxk hx
        simp only [hx, ite_false]
        refine ⟨?_, fun r hr' => ?_, fun K => ?_⟩
        · refine List.pairwise_cons.mpr ⟨fun r hr' => ?_, List.pairwise_cons.mpr hpw⟩
          rcases List.mem_cons.mp hr' with rfl | hr'
          · exact hlt
          · exact hlt.trans (hpk r hr')
        · rcases List.mem_cons.mp hr' with rfl | hr'
          · have : xs.filter (fun y => y / f = x / f) = [] :=
              List.filter_eq_nil_iff.mpr fun y hy => by have := hk y hy; simp; omega
            simp [this]
          · rcases List.mem_cons.mp hr' with rfl | hr'
            · simpa [List.filter_cons, hx] using hvs
            · have := hpk r hr'
              rw [hrest r hr', List.filter_cons_of_neg (by simp; omega)]
        · have := hkey K
          simp only [List.mem_cons, exists_eq_or_imp] at this ⊢
          rw [this]

/-! ## Packed pairs -/

/-- For pairs `(v, k)` packed as `v * f + k` (`k < f`) and sorted, the runs have distinct keys,
each run's values are exactly the `k` paired with its key, and every key paired with something
has a run. -/
theorem runs_packed (xs : List (ℕ × ℕ)) (f : ℕ) (hf : ∀ p ∈ xs, p.2 < f) :
    ((runs f ((xs.map fun p => p.1 * f + p.2).mergeSort fun a b => decide (a ≤ b))).map
      Prod.fst).Nodup ∧
    (∀ r ∈ runs f ((xs.map fun p => p.1 * f + p.2).mergeSort fun a b => decide (a ≤ b)),
      ∀ k, k ∈ r.2 ↔ (r.1, k) ∈ xs) ∧
    (∀ v k, (v, k) ∈ xs → ∃ r ∈ runs f ((xs.map fun p => p.1 * f + p.2).mergeSort
      fun a b => decide (a ≤ b)), r.1 = v) := by
  set zs := (xs.map fun p => p.1 * f + p.2).mergeSort fun a b => decide (a ≤ b) with hzs
  have hperm : zs.Perm (xs.map fun p => p.1 * f + p.2) := List.mergeSort_perm _ _
  have hsorted : zs.Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega)
      (xs.map fun p => p.1 * f + p.2)
    simpa using this
  obtain ⟨hpw, hval, hkey⟩ := runsOf_runs f hsorted
  have hdiv : ∀ p ∈ xs, (p.1 * f + p.2) / f = p.1 := fun p hp => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by have := hf p hp; omega),
      Nat.div_eq_of_lt (hf p hp), Nat.zero_add]
  have hmod : ∀ p ∈ xs, (p.1 * f + p.2) % f = p.2 := fun p hp => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf p hp)]
  refine ⟨(List.pairwise_map.mpr hpw).imp Nat.ne_of_lt, fun r hr k => ?_, fun v k h => ?_⟩
  · rw [hval r hr]
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, hperm.mem_iff]
    constructor
    · rintro ⟨x, ⟨⟨p, hp, rfl⟩, hk⟩, rfl⟩
      rw [hdiv p hp] at hk
      rw [hmod p hp, ← hk]
      exact hp
    · intro h
      exact ⟨r.1 * f + k, ⟨⟨_, h, rfl⟩, hdiv _ h⟩, hmod _ h⟩
  · exact (hkey _).mpr ⟨v * f + k, hperm.mem_iff.mpr (List.mem_map.mpr ⟨_, h, rfl⟩), hdiv _ h⟩

/-! ## Packed sides -/

theorem pack_div {w f : ℕ} {x : (ℕ × ℕ) × ℕ} (h : x.2 < f) :
    pack w f x / f = x.1.1 * w + x.1.2 := by
  rw [pack, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

theorem pack_mod {w f : ℕ} {x : (ℕ × ℕ) × ℕ} (h : x.2 < f) : pack w f x % f = x.2 := by
  rw [pack, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

theorem unpack_key {w : ℕ} {e : ℕ × ℕ} (h : e.2 < w) : unpack w (e.1 * w + e.2) = e := by
  obtain ⟨a, b⟩ := e
  simp only [unpack, Prod.mk.injEq]
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by simp at h; omega), Nat.div_eq_of_lt h,
      Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

theorem key_unpack (w K : ℕ) : (unpack w K).1 * w + (unpack w K).2 = K := by
  simp only [unpack]; exact Nat.div_add_mod' K w

/-- No entry twice when no side has a face twice. -/
theorem nodup_of_entries {xs : List ((ℕ × ℕ) × ℕ)} (h : ∀ e, (entries xs e).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x.1
    simp only [entries, List.filter_cons, beq_self_eq_true, ite_true, List.map_cons,
      List.nodup_cons] at hx
    refine List.nodup_cons.mpr ⟨fun hm => hx.1 ?_, ih fun e => ?_⟩
    · exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hm, by simp⟩, rfl⟩
    · exact (h e).sublist (((List.sublist_cons_self x xs).filter _).map _)

/-- The runs of the sorted packed entries `xs`, those on a number of faces satisfying `P`, are
exactly the sides `e` whose set `S e` of faces has a size satisfying `P`, each with exactly
those faces. -/
theorem listsWithFaces_runs (xs : List ((ℕ × ℕ) × ℕ)) (w f : ℕ)
    (hw : ∀ p ∈ xs, p.1.2 < w) (hf : ∀ p ∈ xs, p.2 < f)
    (S : ℕ × ℕ → Set ℕ) (hS : ∀ e k, (e, k) ∈ xs ↔ k ∈ S e)
    (hnd : ∀ e, (entries xs e).Nodup) (P : ℕ → Bool) (hP : P 0 = false) :
    ListsWithFaces
      (((runs f ((xs.map (pack w f)).mergeSort fun a b => decide (a ≤ b))).filter
        fun r => P r.2.length).map fun r => (unpack w r.1, r.2))
      {e | P (S e).ncard = true} S := by
  set zs := (xs.map (pack w f)).mergeSort fun a b => decide (a ≤ b) with hzs
  have hperm : zs.Perm (xs.map (pack w f)) := List.mergeSort_perm _ _
  have hsorted : zs.Pairwise (· ≤ ·) := by
    have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (fun a b c h1 h2 => by simp at *; omega) (fun a b => by simp; omega) (xs.map (pack w f))
    simpa using this
  obtain ⟨hpw, hval, hkey⟩ := runsOf_runs f hsorted
  have hmemz : ∀ x, x ∈ zs ↔ ∃ p ∈ xs, pack w f p = x := fun x => by
    rw [hperm.mem_iff, List.mem_map]
  -- the faces of a run are those of its side
  have hfaces : ∀ r ∈ runs f zs, ∀ k, k ∈ r.2 ↔ (unpack w r.1, k) ∈ xs := by
    intro r hr k
    rw [hval r hr]
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, hmemz]
    constructor
    · rintro ⟨x, ⟨⟨p, hp, rfl⟩, hk⟩, rfl⟩
      rw [pack_div (hf p hp)] at hk
      rw [pack_mod (hf p hp), ← hk, unpack_key (hw p hp)]
      exact hp
    · intro h
      refine ⟨pack w f (unpack w r.1, k), ⟨⟨_, h, rfl⟩, ?_⟩, pack_mod (hf _ h)⟩
      rw [pack_div (hf _ h), key_unpack]
  have hzn : zs.Nodup := by
    rw [hperm.nodup_iff]
    refine (nodup_of_entries hnd).map_on fun p hp q hq hpq => ?_
    have h1 := congrArg (· / f) hpq
    have h2 := congrArg (· % f) hpq
    simp only [pack_div (hf p hp), pack_div (hf q hq), pack_mod (hf p hp),
      pack_mod (hf q hq)] at h1 h2
    have := congrArg (unpack w) h1
    rw [unpack_key (hw p hp), unpack_key (hw q hq)] at this
    exact Prod.ext this h2
  have hnodup : ∀ r ∈ runs f zs, r.2.Nodup := by
    intro r hr
    rw [hval r hr]
    refine (hzn.filter _).map_on fun x hx y hy hxy => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    rw [← Nat.div_add_mod x f, ← Nat.div_add_mod y f, hx.2, hy.2, hxy]
  have hcard : ∀ r ∈ runs f zs, (S (unpack w r.1)).ncard = r.2.length := by
    intro r hr
    have : S (unpack w r.1) = ↑r.2.toFinset := by ext k; simp [← hS, hfaces r hr]
    rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup (hnodup r hr)]
  -- every side with a face has a run
  have hrun : ∀ e k, (e, k) ∈ xs → ∃ r ∈ runs f zs, unpack w r.1 = e := by
    intro e k h
    obtain ⟨r, hr, hrk⟩ := (hkey _).mpr ⟨pack w f (e, k), (hmemz _).mpr ⟨_, h, rfl⟩, rfl⟩
    refine ⟨r, hr, ?_⟩
    rw [hrk, pack_div (hf _ h), unpack_key (hw _ h)]
  have hinj : ∀ a b : ℕ, unpack w a = unpack w b → a = b := fun a b h => by
    rw [← key_unpack w a, ← key_unpack w b, h]
  refine ⟨⟨?_, fun e => ?_⟩, fun p hp => ?_⟩
  · rw [List.map_map]
    exact (hpw.sublist List.filter_sublist).map _ fun a b h heq =>
      (Nat.ne_of_lt h) (hinj _ _ (by simpa using heq))
  · simp only [List.map_map, List.mem_map, List.mem_filter, Function.comp_def,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, ⟨hr, hQ⟩, rfl⟩
      rw [hcard r hr]; exact hQ
    · intro h
      have h0 : (S e).ncard ≠ 0 := fun h0 => by rw [h0, hP] at h; exact absurd h (by simp)
      obtain ⟨k, hk⟩ := Set.nonempty_of_ncard_ne_zero h0
      obtain ⟨r, hr, rfl⟩ := hrun e k ((hS e k).mpr hk)
      exact ⟨r, ⟨hr, by rw [← hcard r hr]; exact h⟩, rfl⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    have hr' := (List.mem_filter.mp hr).1
    exact ⟨hnodup r hr', fun k => by rw [hfaces r hr', hS]⟩

/-! ## The program's arrays -/

theorem foldl_push {α : Type} (g : α → ℕ) (l : List α) (acc : Array ℕ) :
    l.foldl (fun acc e => acc.push (g e)) acc = acc ++ (l.map g).toArray := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => simp [ih]

theorem packedSides_eq (n : ℕ) (m : Mesh) (key : Face → List (ℕ × ℕ)) (w f : ℕ) :
    packedSides n m key w f = ((((numbered m).filter fun x => indexValid n x.1).flatMap
      fun x => (key x.1).map (·, x.2)).map (pack w f)).toArray := by
  suffices ∀ (l : List (Face × ℕ)) (acc : Array ℕ), l.foldl (fun acc x =>
      if indexValid n x.1 then (key x.1).foldl (fun acc e => acc.push (pack w f (e, x.2))) acc
      else acc) acc = acc ++ (((l.filter fun x => indexValid n x.1).flatMap
        fun x => (key x.1).map (·, x.2)).map (pack w f)).toArray by
    rw [packedSides, this]; simp
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro acc
    rw [List.foldl_cons, ih]
    split <;> simp_all [Function.comp_def]

/-- `sidesWhere` on `sortedSides` is the filtered runs of the sorted packed entries. -/
theorem sidesWhere_sortedSides (n : ℕ) (m : Mesh) (key : Face → List (ℕ × ℕ)) (P : ℕ → Bool) :
    sidesWhere n m (sortedSides n m key) P =
      ((runs (m.faces.length + 1) (((((numbered m).filter fun x => indexValid n x.1).flatMap
        fun x => (key x.1).map (·, x.2)).map (pack (n + 1) (m.faces.length + 1))).mergeSort
          fun a b => decide (a ≤ b))).filter fun r => P r.2.length).map
        fun r => (unpack (n + 1) r.1, r.2) := by
  rw [sidesWhere, runsWhere_eq, sortedSides, Array.toList_mergeSort, packedSides_eq,
    List.toList_toArray]

end MeshCheck.Check
