module

public import Essay.ExtremalSeparations

@[expose] public section

/-!
# Chapter 5: Direct-Sum Algebra, Corner-Bridge Linearity, and True Permutation Separation

Chapters 2 and 4 analyzed repeated-key access sequences on 2 and 3 keys. This module proves
both a general one-point corner-bridge theorem (giving `O(N)` linear cost on block-decomposable
permutations) and an infinite separation on **repetition-free permutations** `Σ_k ∈ S_{4k}`
(`greedyCost = 12k - 3` versus `geoOpt ≤ 11k - 3` for all `k ≥ 1`).
-/

namespace Essay

/-! ### One-Point Corner-Bridge Composition Theorem -/

private theorem corner_bridge_ordered {S₁ S₂ : Finset Point} {a b : ℕ}
    (hAS₁ : IsArborallySatisfied S₁) (hAS₂ : IsArborallySatisfied S₂)
    (hb₁ : ∀ p ∈ S₁, p.1 ≤ a ∧ p.2 ≤ b) (hc₁ : (a, b) ∈ S₁)
    (hb₂ : ∀ q ∈ S₂, a + 1 ≤ q.1 ∧ b + 1 ≤ q.2) (hc₂ : (a + 1, b + 1) ∈ S₂)
    {p q : Point}
    (hp : p ∈ S₁ ∪ {(a, b + 1)} ∪ S₂) (hq : q ∈ S₁ ∪ {(a, b + 1)} ∪ S₂)
    (hlt : p.2 < q.2) (hne : p.1 ≠ q.1) :
    ∃ r ∈ S₁ ∪ {(a, b + 1)} ∪ S₂, r ≠ p ∧ r ≠ q ∧ InClosedBox r p q := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  dsimp only at hlt hne
  simp only [Finset.mem_union, Finset.mem_singleton] at hp hq
  rcases hp with (hp₁ | hp_w) | hp₂
  · have hpb := hb₁ (px, py) hp₁
    dsimp only at hpb
    rcases hq with (hq₁ | hq_w) | hq₂
    · obtain ⟨r, hr₁, hrp, hrq, hbox⟩ := hAS₁ (px, py) hp₁ (qx, qy) hq₁ ⟨hne, by omega⟩
      exact ⟨r, Finset.mem_union_left _ (Finset.mem_union_left _ hr₁), hrp, hrq, hbox⟩
    · simp only [Prod.mk.injEq] at hq_w
      rcases hq_w with ⟨hqx, hqy⟩
      subst qx qy
      refine ⟨(a, b), Finset.mem_union_left _ (Finset.mem_union_left _ hc₁), ?_, ?_, ?_⟩
      · intro h; simp only [Prod.mk.injEq] at h; omega
      · intro h; simp only [Prod.mk.injEq] at h; omega
      · unfold InClosedBox; dsimp only; omega
    · have hqb := hb₂ (qx, qy) hq₂
      dsimp only at hqb
      refine ⟨(a, b + 1),
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)),
        ?_, ?_, ?_⟩
      · intro h; simp only [Prod.mk.injEq] at h; omega
      · intro h; simp only [Prod.mk.injEq] at h; omega
      · unfold InClosedBox; dsimp only; omega
  · simp only [Prod.mk.injEq] at hp_w
    rcases hp_w with ⟨hpx, hpy⟩
    subst px py
    rcases hq with (hq₁ | hq_w) | hq₂
    · have hqb := hb₁ (qx, qy) hq₁; dsimp only at hqb; omega
    · simp only [Prod.mk.injEq] at hq_w; omega
    · have hqb := hb₂ (qx, qy) hq₂
      dsimp only at hqb
      refine ⟨(a + 1, b + 1), Finset.mem_union_right _ hc₂, ?_, ?_, ?_⟩
      · intro h; simp only [Prod.mk.injEq] at h; omega
      · intro h; simp only [Prod.mk.injEq] at h; omega
      · unfold InClosedBox; dsimp only; omega
  · have hpb := hb₂ (px, py) hp₂
    dsimp only at hpb
    rcases hq with (hq₁ | hq_w) | hq₂
    · have hqb := hb₁ (qx, qy) hq₁; dsimp only at hqb; omega
    · simp only [Prod.mk.injEq] at hq_w; omega
    · obtain ⟨r, hr₂, hrp, hrq, hbox⟩ := hAS₂ (px, py) hp₂ (qx, qy) hq₂ ⟨hne, by omega⟩
      exact ⟨r, Finset.mem_union_right _ hr₂, hrp, hrq, hbox⟩

/-- **One-Point Corner-Bridge Composition Theorem**: Merging two diagonally separated arborally
satisfied sets carrying adjacent corners `(a, b) ∈ S₁` and `(a + 1, b + 1) ∈ S₂` via the single
bridge point `(a, b + 1)` preserves arboral satisfaction and adds exactly `1` point. -/
theorem arborallySatisfied_corner_bridge {S₁ S₂ : Finset Point} {a b : ℕ}
    (hAS₁ : IsArborallySatisfied S₁) (hAS₂ : IsArborallySatisfied S₂)
    (hb₁ : ∀ p ∈ S₁, p.1 ≤ a ∧ p.2 ≤ b) (hc₁ : (a, b) ∈ S₁)
    (hb₂ : ∀ q ∈ S₂, a + 1 ≤ q.1 ∧ b + 1 ≤ q.2) (hc₂ : (a + 1, b + 1) ∈ S₂) :
    IsArborallySatisfied (S₁ ∪ {(a, b + 1)} ∪ S₂) ∧
    (S₁ ∪ {(a, b + 1)} ∪ S₂).card = S₁.card + S₂.card + 1 := by
  refine ⟨?_, ?_⟩
  · intro p hp q hq hpq
    rcases lt_or_gt_of_ne hpq.2 with hlt | hgt
    · exact corner_bridge_ordered hAS₁ hAS₂ hb₁ hc₁ hb₂ hc₂ hp hq hlt hpq.1
    · obtain ⟨r, hr, hrq, hrp, hbox⟩ :=
        corner_bridge_ordered hAS₁ hAS₂ hb₁ hc₁ hb₂ hc₂ hq hp hgt hpq.1.symm
      exact ⟨r, hr, hrp, hrq, (inClosedBox_comm r p q).mpr hbox⟩
  · have hd₁ : Disjoint S₁ {(a, b + 1)} := by
      rw [Finset.disjoint_singleton_right]
      intro h; have := hb₁ _ h; dsimp only at this; omega
    have hd₂ : Disjoint (S₁ ∪ {(a, b + 1)}) S₂ := by
      rw [Finset.disjoint_left]
      rintro ⟨px, py⟩ hp₁ hp₂
      have hq := hb₂ (px, py) hp₂
      dsimp only at hq
      rw [Finset.mem_union, Finset.mem_singleton] at hp₁
      rcases hp₁ with hpS₁ | hp_eq
      · have hp := hb₁ (px, py) hpS₁; dsimp only at hp; omega
      · simp only [Prod.mk.injEq] at hp_eq; omega
    rw [Finset.card_union_of_disjoint hd₂, Finset.card_union_of_disjoint hd₁,
        Finset.card_singleton]
    omega

/-! ### Direct-Sum Permutation Family `combPermList k` (`[3, 0, 2, 1]^{\oplus k}`) -/

/-- Direct sum `xs ⊕ ys`: appends `ys` shifted upward in key value by `xs.length`. -/
def directSum (xs ys : List ℕ) : List ℕ :=
  xs ++ ys.map (· + xs.length)

@[simp]
theorem length_directSum (xs ys : List ℕ) :
    (directSum xs ys).length = xs.length + ys.length := by
  simp [directSum]

/-- `k`-fold direct sum of the 4-key permutation `[3, 0, 2, 1]`, producing a true permutation
of `{0, 1, ..., 4k - 1}` of length `4k`. -/
def combPermList : ℕ → List ℕ
  | 0 => []
  | k + 1 => directSum (combPermList k) [3, 0, 2, 1]

/-- Local 4-key offset `[3, 0, 2, 1]` indexed modulo 4. -/
def combOffset : ℕ → ℕ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | _ + 3 => 1

@[simp]
theorem length_combPermList (k : ℕ) : (combPermList k).length = 4 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [combPermList, ih]; omega

theorem combPermList_get (k : ℕ) :
    ∀ (t : ℕ) (ht : t < (combPermList k).length),
      (combPermList k)[t]'ht = 4 * (t / 4) + combOffset (t % 4) := by
  induction k with
  | zero => intro t ht; simp [combPermList] at ht
  | succ k ih =>
      intro t ht
      have hlen := length_combPermList k
      simp only [combPermList, directSum]
      by_cases hlt : t < (combPermList k).length
      · rw [List.getElem_append_left hlt]
        exact ih t hlt
      · rw [List.getElem_append_right (by omega)]
        have hrem : t - (combPermList k).length < 4 := by
          simp only [combPermList, directSum, List.length_append, List.length_map,
            List.length_cons, List.length_nil] at ht
          omega
        rw [List.getElem_map]
        have hdiv : t / 4 = k := by omega
        rw [hdiv]
        have hl0 : ([3, 0, 2, 1] : List ℕ)[0] = 3 := rfl
        have hl1 : ([3, 0, 2, 1] : List ℕ)[1] = 0 := rfl
        have hl2 : ([3, 0, 2, 1] : List ℕ)[2] = 2 := rfl
        have hl3 : ([3, 0, 2, 1] : List ℕ)[3] = 1 := rfl
        by_cases hd0 : t - (combPermList k).length = 0
        · have hm : t % 4 = 0 := by omega
          rw [hm]; simp only [hd0, hl0, combOffset]; omega
        · by_cases hd1 : t - (combPermList k).length = 1
          · have hm : t % 4 = 1 := by omega
            rw [hm]; simp only [hd1, hl1, combOffset]; omega
          · by_cases hd2 : t - (combPermList k).length = 2
            · have hm : t % 4 = 2 := by omega
              rw [hm]; simp only [hd2, hl2, combOffset]; omega
            · have hd3 : t - (combPermList k).length = 3 := by omega
              have hm : t % 4 = 3 := by omega
              rw [hm]; simp only [hd3, hl3, combOffset]; omega

/-- **True Permutation Theorem**: `combPermList k` has length `4k`, contains no duplicate
keys (`Nodup`), and hits every key in `{0, ..., 4k - 1}` exactly once. -/
theorem combPermList_is_permutation (k : ℕ) :
    (combPermList k).length = 4 * k ∧
    (combPermList k).Nodup ∧
    ∀ x : ℕ, x ∈ combPermList k ↔ x < 4 * k := by
  refine ⟨length_combPermList k, ?_, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ heq
    dsimp only at heq
    rw [combPermList_get k i hi, combPermList_get k j hj] at heq
    apply Fin.ext
    dsimp only
    have hi_mod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    have hj_mod : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hi_mod with hi_eq | hi_eq | hi_eq | hi_eq <;>
    rcases hj_mod with hj_eq | hj_eq | hj_eq | hj_eq <;>
    (rw [hi_eq, hj_eq] at heq; simp only [combOffset] at heq; omega)
  · intro x
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [combPermList_get k i hi]
      have hi4 : i < 4 * k := by rw [length_combPermList] at hi; exact hi
      have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
      rcases hmod with h | h | h | h <;> (rw [h]; simp only [combOffset]; omega)
    · intro hx
      have hx_mod : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      rcases hx_mod with hm | hm | hm | hm
      · have hidx : 4 * (x / 4) + 1 < (combPermList k).length := by
          rw [length_combPermList]; omega
        refine ⟨4 * (x / 4) + 1, hidx, ?_⟩
        rw [combPermList_get k _ hidx]
        have hd : (4 * (x / 4) + 1) / 4 = x / 4 := by omega
        have hr : (4 * (x / 4) + 1) % 4 = 1 := by omega
        rw [hd, hr]; simp only [combOffset]; omega
      · have hidx : 4 * (x / 4) + 3 < (combPermList k).length := by
          rw [length_combPermList]; omega
        refine ⟨4 * (x / 4) + 3, hidx, ?_⟩
        rw [combPermList_get k _ hidx]
        have hd : (4 * (x / 4) + 3) / 4 = x / 4 := by omega
        have hr : (4 * (x / 4) + 3) % 4 = 3 := by omega
        rw [hd, hr]; simp only [combOffset]; omega
      · have hidx : 4 * (x / 4) + 2 < (combPermList k).length := by
          rw [length_combPermList]; omega
        refine ⟨4 * (x / 4) + 2, hidx, ?_⟩
        rw [combPermList_get k _ hidx]
        have hd : (4 * (x / 4) + 2) / 4 = x / 4 := by omega
        have hr : (4 * (x / 4) + 2) % 4 = 2 := by omega
        rw [hd, hr]; simp only [combOffset]; omega
      · have hidx : 4 * (x / 4) + 0 < (combPermList k).length := by
          rw [length_combPermList]; omega
        refine ⟨4 * (x / 4) + 0, hidx, ?_⟩
        rw [combPermList_get k _ hidx]
        have hd : (4 * (x / 4) + 0) / 4 = x / 4 := by omega
        have hr : (4 * (x / 4) + 0) % 4 = 0 := by omega
        rw [hd, hr]; simp only [combOffset]; omega

/-! ### Offline Upper Bound `geoOpt (queryPoints (combPermList k)) ≤ 11k - 3` -/

/-- Shift a point set diagonally by `(dx, dy)`. -/
def shiftSet (dx dy : ℕ) (S : Finset Point) : Finset Point :=
  S.map (mapCoord (· + dx) (· + dy)
    (fun _ _ h => Nat.add_lt_add_right h dx)
    (fun _ _ h => Nat.add_lt_add_right h dy))

@[simp]
theorem card_shiftSet (dx dy : ℕ) (S : Finset Point) :
    (shiftSet dx dy S).card = S.card :=
  Finset.card_map _

theorem mem_shiftSet_iff {dx dy : ℕ} {S : Finset Point} {p : Point} :
    p ∈ shiftSet dx dy S ↔ dx ≤ p.1 ∧ dy ≤ p.2 ∧ (p.1 - dx, p.2 - dy) ∈ S := by
  rcases p with ⟨px, py⟩
  dsimp only
  simp only [shiftSet, Finset.mem_map, mapCoord, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨ax, ay⟩, haS, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    refine ⟨by omega, by omega, ?_⟩
    have hx : ax + dx - dx = ax := by omega
    have hy : ay + dy - dy = ay := by omega
    simpa [hx, hy] using haS
  · rintro ⟨hdx, hdy, hsub⟩
    refine ⟨(px - dx, py - dy), hsub, ?_⟩
    apply Prod.ext
    · dsimp only; omega
    · dsimp only; omega

theorem isArborallySatisfied_shiftSet (dx dy : ℕ) {S : Finset Point}
    (hAS : IsArborallySatisfied S) :
    IsArborallySatisfied (shiftSet dx dy S) :=
  (isArborallySatisfied_mapCoord_iff S _ _).mpr hAS

/-- Initial 9-point block witness on `[0, 3] × [0, 3]` carrying top-right corner `(3, 3)`. -/
def combBlockFirst : Finset Point :=
  {(2, 0), (3, 0), (0, 1), (1, 1), (2, 1), (2, 2), (1, 3), (2, 3), (3, 3)}

/-- Interior 10-point block witness on `[0, 3] × [0, 3]` carrying both `(0, 0)` and `(3, 3)`. -/
def combBlockMid : Finset Point :=
  {(0, 0), (2, 0), (3, 0), (0, 1), (1, 1), (2, 1), (2, 2), (1, 3), (2, 3), (3, 3)}

/-- Terminal 9-point block witness on `[0, 3] × [0, 3]` carrying bottom-left corner `(0, 0)`. -/
def combBlockLast : Finset Point :=
  {(0, 0), (2, 0), (3, 0), (0, 1), (1, 1), (2, 1), (2, 2), (1, 3), (2, 3)}

/-- Inductive prefix witness for `m + 1` blocks (`m ≥ 0`), ending with corner `(4m + 3, 4m + 3)`. -/
def combPrefixWitness : ℕ → Finset Point
  | 0 => combBlockFirst
  | m + 1 =>
      combPrefixWitness m ∪ {(4 * m + 3, (4 * m + 3) + 1)} ∪
        shiftSet (4 * m + 4) (4 * m + 4) combBlockMid

private theorem combPrefixWitness_props :
    ∀ m : ℕ,
      IsArborallySatisfied (combPrefixWitness m) ∧
      (combPrefixWitness m).card = 11 * m + 9 ∧
      (∀ p ∈ combPrefixWitness m, p.1 ≤ 4 * m + 3 ∧ p.2 ≤ 4 * m + 3) ∧
      (4 * m + 3, 4 * m + 3) ∈ combPrefixWitness m ∧
      queryPoints (combPermList (m + 1)) ⊆ combPrefixWitness m
  | 0 => by
      change IsArborallySatisfied combBlockFirst ∧
        combBlockFirst.card = 9 ∧
        (∀ p ∈ combBlockFirst, p.1 ≤ 3 ∧ p.2 ≤ 3) ∧
        (3, 3) ∈ combBlockFirst ∧
        queryPoints [3, 0, 2, 1] ⊆ combBlockFirst
      decide
  | m + 1 => by
      obtain ⟨hAS_m, hcard_m, hbnd_m, hcor_m, hsub_m⟩ := combPrefixWitness_props m
      let S₂ := shiftSet (4 * m + 4) (4 * m + 4) combBlockMid
      have hmid_AS : IsArborallySatisfied combBlockMid := by decide
      have hmid_card : combBlockMid.card = 10 := by decide
      have hmid_bnd : ∀ p ∈ combBlockMid, p.1 ≤ 3 ∧ p.2 ≤ 3 := by decide
      have hmid_00 : (0, 0) ∈ combBlockMid := by decide
      have hmid_33 : (3, 3) ∈ combBlockMid := by decide
      have hAS₂ : IsArborallySatisfied S₂ := isArborallySatisfied_shiftSet _ _ hmid_AS
      have hb₂ : ∀ q ∈ S₂, (4 * m + 3) + 1 ≤ q.1 ∧ (4 * m + 3) + 1 ≤ q.2 := by
        intro q hq
        rw [mem_shiftSet_iff] at hq
        omega
      have hc₂ : ((4 * m + 3) + 1, (4 * m + 3) + 1) ∈ S₂ := by
        rw [mem_shiftSet_iff]
        refine ⟨by omega, by omega, ?_⟩
        simpa using hmid_00
      obtain ⟨hAS_new, hcard_new⟩ :=
        arborallySatisfied_corner_bridge hAS_m hAS₂ hbnd_m hcor_m hb₂ hc₂
      have hS₂_card : S₂.card = 10 := by simp [S₂, hmid_card]
      have hcard_next : (combPrefixWitness (m + 1)).card = 11 * (m + 1) + 9 := by
        change (combPrefixWitness m ∪ {(4 * m + 3, (4 * m + 3) + 1)} ∪ S₂).card = _
        omega
      refine ⟨hAS_new, hcard_next, ?_, ?_, ?_⟩
      · rintro ⟨px, py⟩ hp
        dsimp only [combPrefixWitness] at hp
        simp only [Finset.mem_union, Finset.mem_singleton] at hp
        rcases hp with (hp₁ | hp_w) | hp₂
        · have := hbnd_m (px, py) hp₁; dsimp only at this ⊢; omega
        · simp only [Prod.mk.injEq] at hp_w; dsimp only; omega
        · rw [mem_shiftSet_iff] at hp₂
          have hm_b := hmid_bnd _ hp₂.2.2
          dsimp only at hp₂ hm_b ⊢
          omega
      · dsimp only [combPrefixWitness]
        apply Finset.mem_union_right
        rw [mem_shiftSet_iff]
        refine ⟨by omega, by omega, ?_⟩
        have hx : 4 * (m + 1) + 3 - (4 * m + 4) = 3 := by omega
        simpa [hx] using hmid_33
      · intro p hp
        unfold queryPoints at hp
        rcases Finset.mem_image.mp hp with ⟨⟨t, ht_mem⟩, _, rfl⟩
        dsimp only [combPrefixWitness]
        have ht : t < (combPermList (m + 2)).length := Finset.mem_range.mp ht_mem
        have ht_bound : t < 4 * m + 8 := by
          have := length_combPermList (m + 2); omega
        by_cases hlt : t < 4 * m + 4
        · apply Finset.mem_union_left
          apply Finset.mem_union_left
          apply hsub_m
          have ht_m1 : t < (combPermList (m + 1)).length := by
            rw [length_combPermList]; omega
          unfold queryPoints
          refine Finset.mem_image.mpr ⟨⟨t, Finset.mem_range.mpr ht_m1⟩,
            Finset.mem_attach _ _, ?_⟩
          apply Prod.ext
          · dsimp only
            rw [combPermList_get (m + 1) t ht_m1, combPermList_get (m + 2) t ht]
          · rfl
        · apply Finset.mem_union_right
          rw [mem_shiftSet_iff]
          dsimp only
          rw [combPermList_get (m + 2) t ht]
          have hdiv : t / 4 = m + 1 := by omega
          rw [hdiv]
          have hr_mod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
          refine ⟨by rcases hr_mod with h | h | h | h <;> (rw [h]; simp only [combOffset]; omega),
            by omega, ?_⟩
          match hr_eq : t - (4 * m + 4) with
          | 0 =>
              have hm : t % 4 = 0 := by omega
              rw [hm]; simp only [combOffset]
              have hx : 4 * (m + 1) + 3 - (4 * m + 4) = 3 := by omega
              rw [hx]; decide
          | 1 =>
              have hm : t % 4 = 1 := by omega
              rw [hm]; simp only [combOffset]
              have hx : 4 * (m + 1) + 0 - (4 * m + 4) = 0 := by omega
              rw [hx]; decide
          | 2 =>
              have hm : t % 4 = 2 := by omega
              rw [hm]; simp only [combOffset]
              have hx : 4 * (m + 1) + 2 - (4 * m + 4) = 2 := by omega
              rw [hx]; decide
          | 3 =>
              have hm : t % 4 = 3 := by omega
              rw [hm]; simp only [combOffset]
              have hx : 4 * (m + 1) + 1 - (4 * m + 4) = 1 := by omega
              rw [hx]; decide
          | n + 4 => omega

/-- **Offline Permutation Upper Bound (`geoOpt ≤ 11k - 3`)**: Every `combPermList k` (`k ≥ 1`)
admits an arborally satisfied superset of cardinality at most `11k - 3`. -/
theorem geoOpt_combPermList_le {k : ℕ} (hk : 1 ≤ k) :
    geoOpt (queryPoints (combPermList k)) ≤ 11 * k - 3 := by
  match k with
  | 0 => omega
  | 1 =>
      have hw : geoOpt (queryPoints [3, 0, 2, 1]) ≤ 8 := by
        let w1 : Finset Point :=
          {(2, 0), (3, 0), (0, 1), (1, 1), (2, 1), (2, 2), (1, 3), (2, 3)}
        have hsub : queryPoints [3, 0, 2, 1] ⊆ w1 := by decide
        have hAS : IsArborallySatisfied w1 := by decide
        have hc : w1.card = 8 := by decide
        simpa [hc] using geoOpt_le_card hsub hAS
      simpa [combPermList, directSum] using hw
  | m + 2 =>
      obtain ⟨hAS_m, hcard_m, hbnd_m, hcor_m, hsub_m⟩ := combPrefixWitness_props m
      let S_last := shiftSet (4 * m + 4) (4 * m + 4) combBlockLast
      have hlast_AS : IsArborallySatisfied combBlockLast := by decide
      have hlast_card : combBlockLast.card = 9 := by decide
      have hlast_00 : (0, 0) ∈ combBlockLast := by decide
      have hAS₂ : IsArborallySatisfied S_last := isArborallySatisfied_shiftSet _ _ hlast_AS
      have hb₂ : ∀ q ∈ S_last, (4 * m + 3) + 1 ≤ q.1 ∧ (4 * m + 3) + 1 ≤ q.2 := by
        intro q hq; rw [mem_shiftSet_iff] at hq; omega
      have hc₂ : ((4 * m + 3) + 1, (4 * m + 3) + 1) ∈ S_last := by
        rw [mem_shiftSet_iff]
        exact ⟨by omega, by omega, by simpa using hlast_00⟩
      obtain ⟨hAS_tot, hcard_tot⟩ :=
        arborallySatisfied_corner_bridge hAS_m hAS₂ hbnd_m hcor_m hb₂ hc₂
      have hS_last_card : S_last.card = 9 := by simp [S_last, hlast_card]
      let W_tot := combPrefixWitness m ∪ {(4 * m + 3, (4 * m + 3) + 1)} ∪ S_last
      have hsub_tot : queryPoints (combPermList (m + 2)) ⊆ W_tot := by
        intro p hp
        unfold queryPoints at hp
        rcases Finset.mem_image.mp hp with ⟨⟨t, ht_mem⟩, _, rfl⟩
        dsimp only [W_tot]
        have ht : t < (combPermList (m + 2)).length := Finset.mem_range.mp ht_mem
        have ht_bound : t < 4 * m + 8 := by
          have := length_combPermList (m + 2); omega
        by_cases hlt : t < 4 * m + 4
        · apply Finset.mem_union_left
          apply Finset.mem_union_left
          apply hsub_m
          have ht_m1 : t < (combPermList (m + 1)).length := by
            rw [length_combPermList]; omega
          unfold queryPoints
          refine Finset.mem_image.mpr ⟨⟨t, Finset.mem_range.mpr ht_m1⟩,
            Finset.mem_attach _ _, ?_⟩
          apply Prod.ext
          · dsimp only
            rw [combPermList_get (m + 1) t ht_m1, combPermList_get (m + 2) t ht]
          · rfl
        · apply Finset.mem_union_right
          rw [mem_shiftSet_iff]
          dsimp only
          rw [combPermList_get (m + 2) t ht]
          have hdiv : t / 4 = m + 1 := by omega
          rw [hdiv]
          have hr_mod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
          refine ⟨by rcases hr_mod with h | h | h | h <;> (rw [h]; simp only [combOffset]; omega),
            by omega, ?_⟩
          match hr_eq : t - (4 * m + 4) with
          | 0 =>
              have hm : t % 4 = 0 := by omega
              rw [hm]; simp only [combOffset]
              have hx : 4 * (m + 1) + 3 - (4 * m + 4) = 3 := by omega
              rw [hx]; decide
          | 1 =>
              have hm : t % 4 = 1 := by omega
              rw [hm]; simp only [combOffset]
              have hx : 4 * (m + 1) + 0 - (4 * m + 4) = 0 := by omega
              rw [hx]; decide
          | 2 =>
              have hm : t % 4 = 2 := by omega
              rw [hm]; simp only [combOffset]
              have hx : 4 * (m + 1) + 2 - (4 * m + 4) = 2 := by omega
              rw [hx]; decide
          | 3 =>
              have hm : t % 4 = 3 := by omega
              rw [hm]; simp only [combOffset]
              have hx : 4 * (m + 1) + 1 - (4 * m + 4) = 1 := by omega
              rw [hx]; decide
          | n + 4 => omega
      have hle : geoOpt (queryPoints (combPermList (m + 2))) ≤ W_tot.card :=
        geoOpt_le_card hsub_tot hAS_tot
      change W_tot.card = _ at hcard_tot
      omega

/-! ### Exact Online Greedy Cost `greedyCost (combPermList k) = 12k - 3` -/

private theorem greedyPrefix_succ_perm {xs : List ℕ} {t : ℕ} (ht : t < xs.length) :
    greedyPrefix xs (t + 1) = greedyPrefix xs t ∪ greedyRow (greedyPrefix xs t) xs[t] t := by
  simp only [greedyPrefix, ht, ↓reduceDIte]

private theorem greedyPrefix_append_perm (xs ys : List ℕ) :
    ∀ t : ℕ, t ≤ xs.length → greedyPrefix (xs ++ ys) t = greedyPrefix xs t
  | 0, _ => rfl
  | t + 1, hle => by
      have ht : t < xs.length := by omega
      have ht_app : t < (xs ++ ys).length := by simp; omega
      simp only [greedyPrefix, ht, ht_app, ↓reduceDIte,
        greedyPrefix_append_perm xs ys t (by omega), List.getElem_append_left ht]

private theorem comb_greedy_step0 {S : Finset Point} {m : ℕ} (hm : 1 ≤ m)
    (hbnd : ∀ p ∈ S, p.1 < 4 * m ∧ p.2 < 4 * m)
    (h_ne_top : (4 * m - 1, 4 * m - 1) ∉ S)
    (h_vis1 : (4 * m - 1, 4 * m - 2) ∈ S)
    (h_vis2 : (4 * m - 2, 4 * m - 1) ∈ S) :
    greedyRow S (4 * m + 3) (4 * m) =
      {(4 * m - 2, 4 * m), (4 * m - 1, 4 * m), (4 * m + 3, 4 * m)} := by
  ext ⟨wx, wy⟩
  rw [mem_greedyRow_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (hw_eq | ⟨hw2, ⟨px, py⟩, hpS, hp1, hpvis⟩)
    · exact Or.inr (Or.inr hw_eq)
    · dsimp only at hw2 hp1
      have hpb := hbnd (px, py) hpS
      dsimp only at hpb
      by_cases hpx2 : px = 4 * m - 2
      · left; exact Prod.ext (hp1.symm.trans hpx2) hw2
      · by_cases hpx1 : px = 4 * m - 1
        · right; left; exact Prod.ext (hp1.symm.trans hpx1) hw2
        · exfalso
          have hpx_lt : px < 4 * m - 2 := by omega
          have hne : (4 * m - 2, 4 * m - 1) ≠ (px, py) :=
            fun heq => by simp only [Prod.mk.injEq] at heq; omega
          apply hpvis.2 (4 * m - 2, 4 * m - 1) h_vis2 hne
          unfold InClosedBox; dsimp only; omega
  · rintro (hw_eq | hw_eq | hw_eq)
    · simp only [Prod.mk.injEq] at hw_eq
      rcases hw_eq with ⟨rfl, rfl⟩
      right
      refine ⟨rfl, (4 * m - 2, 4 * m - 1), h_vis2, rfl, ⟨by dsimp only; omega, ?_⟩⟩
      rintro ⟨rx, ry⟩ hrS hrne hbox
      have hrb := hbnd (rx, ry) hrS
      unfold InClosedBox at hbox
      dsimp only at hrb hbox
      have hrx_cases : rx = 4 * m - 2 ∨ rx = 4 * m - 1 := by omega
      rcases hrx_cases with hrx | hrx
      · have hry : ry = 4 * m - 1 := by omega
        exact hrne (Prod.ext hrx hry)
      · have hry : ry = 4 * m - 1 := by omega
        have heq_r : (rx, ry) = (4 * m - 1, 4 * m - 1) := Prod.ext hrx hry
        exact h_ne_top (heq_r ▸ hrS)
    · simp only [Prod.mk.injEq] at hw_eq
      rcases hw_eq with ⟨rfl, rfl⟩
      right
      refine ⟨rfl, (4 * m - 1, 4 * m - 2), h_vis1, rfl, ⟨by dsimp only; omega, ?_⟩⟩
      rintro ⟨rx, ry⟩ hrS hrne hbox
      have hrb := hbnd (rx, ry) hrS
      unfold InClosedBox at hbox
      dsimp only at hrb hbox
      have hrx : rx = 4 * m - 1 := by omega
      have hry_cases : ry = 4 * m - 2 ∨ ry = 4 * m - 1 := by omega
      rcases hry_cases with hry | hry
      · exact hrne (Prod.ext hrx hry)
      · have heq_r : (rx, ry) = (4 * m - 1, 4 * m - 1) := Prod.ext hrx hry
        exact h_ne_top (heq_r ▸ hrS)
    · exact Or.inl hw_eq

private theorem comb_greedy_step1 {S : Finset Point} {m : ℕ} (hm : 1 ≤ m)
    (hbnd : ∀ p ∈ S, p.1 < 4 * m ∧ p.2 < 4 * m) :
    let S₁ := S ∪ {(4 * m - 2, 4 * m), (4 * m - 1, 4 * m), (4 * m + 3, 4 * m)}
    greedyRow S₁ (4 * m) (4 * m + 1) =
      {(4 * m - 1, 4 * m + 1), (4 * m, 4 * m + 1), (4 * m + 3, 4 * m + 1)} := by
  intro S₁
  ext ⟨wx, wy⟩
  rw [mem_greedyRow_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (hw_eq | ⟨hw2, ⟨px, py⟩, hpS₁, hp1, hpvis⟩)
    · exact Or.inr (Or.inl hw_eq)
    · dsimp only at hw2 hp1
      simp only [S₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hpS₁
      rcases hpS₁ with hpS | (hp_eq | hp_eq | hp_eq)
      · exfalso
        have hpb := hbnd (px, py) hpS
        dsimp only at hpb
        have hr_mem : (4 * m - 1, 4 * m) ∈ S₁ := by simp [S₁]
        have hne : (4 * m - 1, 4 * m) ≠ (px, py) :=
          fun heq => by simp only [Prod.mk.injEq] at heq; omega
        apply hpvis.2 (4 * m - 1, 4 * m) hr_mem hne
        unfold InClosedBox; dsimp only; omega
      · exfalso
        simp only [Prod.mk.injEq] at hp_eq
        have hr_mem : (4 * m - 1, 4 * m) ∈ S₁ := by simp [S₁]
        have hne : (4 * m - 1, 4 * m) ≠ (px, py) :=
          fun heq => by simp only [Prod.mk.injEq] at heq; omega
        apply hpvis.2 (4 * m - 1, 4 * m) hr_mem hne
        unfold InClosedBox; dsimp only; omega
      · simp only [Prod.mk.injEq] at hp_eq
        left; exact Prod.ext (hp1.symm.trans hp_eq.1) hw2
      · simp only [Prod.mk.injEq] at hp_eq
        right; right; exact Prod.ext (hp1.symm.trans hp_eq.1) hw2
  · rintro (hw_eq | hw_eq | hw_eq)
    · simp only [Prod.mk.injEq] at hw_eq
      rcases hw_eq with ⟨rfl, rfl⟩
      right
      refine ⟨rfl, (4 * m - 1, 4 * m), by simp [S₁], rfl, ⟨by dsimp only; omega, ?_⟩⟩
      rintro ⟨rx, ry⟩ hrS₁ hrne hbox
      simp only [S₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hrS₁
      unfold InClosedBox at hbox
      dsimp only at hbox
      rcases hrS₁ with hrS | (hr_eq | hr_eq | hr_eq)
      · have hrb := hbnd (rx, ry) hrS; dsimp only at hrb; omega
      · simp only [Prod.mk.injEq] at hr_eq; omega
      · exact hrne hr_eq
      · simp only [Prod.mk.injEq] at hr_eq; omega
    · exact Or.inl hw_eq
    · simp only [Prod.mk.injEq] at hw_eq
      rcases hw_eq with ⟨rfl, rfl⟩
      right
      refine ⟨rfl, (4 * m + 3, 4 * m), by simp [S₁], rfl, ⟨by dsimp only; omega, ?_⟩⟩
      rintro ⟨rx, ry⟩ hrS₁ hrne hbox
      simp only [S₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hrS₁
      unfold InClosedBox at hbox
      dsimp only at hbox
      rcases hrS₁ with hrS | (hr_eq | hr_eq | hr_eq)
      · have hrb := hbnd (rx, ry) hrS; dsimp only at hrb; omega
      · simp only [Prod.mk.injEq] at hr_eq; omega
      · simp only [Prod.mk.injEq] at hr_eq; omega
      · exact hrne hr_eq

private theorem comb_greedy_step2 {S₁ : Finset Point} {m : ℕ} (hm : 1 ≤ m)
    (hbnd₁ : ∀ p ∈ S₁, (p.1 ≤ 4 * m - 1 ∨ p.1 = 4 * m + 3) ∧ p.2 ≤ 4 * m) :
    let S₂ := S₁ ∪ {(4 * m - 1, 4 * m + 1), (4 * m, 4 * m + 1), (4 * m + 3, 4 * m + 1)}
    greedyRow S₂ (4 * m + 2) (4 * m + 2) =
      {(4 * m, 4 * m + 2), (4 * m + 2, 4 * m + 2), (4 * m + 3, 4 * m + 2)} := by
  intro S₂
  ext ⟨wx, wy⟩
  rw [mem_greedyRow_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (hw_eq | ⟨hw2, ⟨px, py⟩, hpS₂, hp1, hpvis⟩)
    · exact Or.inr (Or.inl hw_eq)
    · dsimp only at hw2 hp1
      simp only [S₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hpS₂
      rcases hpS₂ with hpS₁ | (hp_eq | hp_eq | hp_eq)
      · have hpb := hbnd₁ (px, py) hpS₁
        dsimp only at hpb
        rcases hpb.1 with hle | heq3
        · exfalso
          have hr_mem : (4 * m, 4 * m + 1) ∈ S₂ := by simp [S₂]
          have hne : (4 * m, 4 * m + 1) ≠ (px, py) :=
            fun heq => by simp only [Prod.mk.injEq] at heq; omega
          apply hpvis.2 (4 * m, 4 * m + 1) hr_mem hne
          unfold InClosedBox; dsimp only; omega
        · right; right; exact Prod.ext (hp1.symm.trans heq3) hw2
      · exfalso
        simp only [Prod.mk.injEq] at hp_eq
        have hr_mem : (4 * m, 4 * m + 1) ∈ S₂ := by simp [S₂]
        have hne : (4 * m, 4 * m + 1) ≠ (px, py) :=
          fun heq => by simp only [Prod.mk.injEq] at heq; omega
        apply hpvis.2 (4 * m, 4 * m + 1) hr_mem hne
        unfold InClosedBox; dsimp only; omega
      · simp only [Prod.mk.injEq] at hp_eq
        left; exact Prod.ext (hp1.symm.trans hp_eq.1) hw2
      · simp only [Prod.mk.injEq] at hp_eq
        right; right; exact Prod.ext (hp1.symm.trans hp_eq.1) hw2
  · rintro (hw_eq | hw_eq | hw_eq)
    · simp only [Prod.mk.injEq] at hw_eq
      rcases hw_eq with ⟨rfl, rfl⟩
      right
      refine ⟨rfl, (4 * m, 4 * m + 1), by simp [S₂], rfl, ⟨by dsimp only; omega, ?_⟩⟩
      rintro ⟨rx, ry⟩ hrS₂ hrne hbox
      simp only [S₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hrS₂
      unfold InClosedBox at hbox
      dsimp only at hbox
      rcases hrS₂ with hrS₁ | (hr_eq | hr_eq | hr_eq)
      · have hrb := hbnd₁ (rx, ry) hrS₁; dsimp only at hrb; omega
      · simp only [Prod.mk.injEq] at hr_eq; omega
      · exact hrne hr_eq
      · simp only [Prod.mk.injEq] at hr_eq; omega
    · exact Or.inl hw_eq
    · simp only [Prod.mk.injEq] at hw_eq
      rcases hw_eq with ⟨rfl, rfl⟩
      right
      refine ⟨rfl, (4 * m + 3, 4 * m + 1), by simp [S₂], rfl, ⟨by dsimp only; omega, ?_⟩⟩
      rintro ⟨rx, ry⟩ hrS₂ hrne hbox
      simp only [S₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hrS₂
      unfold InClosedBox at hbox
      dsimp only at hbox
      rcases hrS₂ with hrS₁ | (hr_eq | hr_eq | hr_eq)
      · have hrb := hbnd₁ (rx, ry) hrS₁; dsimp only at hrb; omega
      · simp only [Prod.mk.injEq] at hr_eq; omega
      · simp only [Prod.mk.injEq] at hr_eq; omega
      · exact hrne hr_eq

private theorem comb_greedy_step3 {S₂ : Finset Point} {m : ℕ}
    (hbnd₂ : ∀ p ∈ S₂, (p.1 ≤ 4 * m ∨ p.1 = 4 * m + 3) ∧ p.2 ≤ 4 * m + 1) :
    let S₃ := S₂ ∪ {(4 * m, 4 * m + 2), (4 * m + 2, 4 * m + 2), (4 * m + 3, 4 * m + 2)}
    greedyRow S₃ (4 * m + 1) (4 * m + 3) =
      {(4 * m, 4 * m + 3), (4 * m + 1, 4 * m + 3), (4 * m + 2, 4 * m + 3)} := by
  intro S₃
  ext ⟨wx, wy⟩
  rw [mem_greedyRow_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (hw_eq | ⟨hw2, ⟨px, py⟩, hpS₃, hp1, hpvis⟩)
    · exact Or.inr (Or.inl hw_eq)
    · dsimp only at hw2 hp1
      simp only [S₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hpS₃
      rcases hpS₃ with hpS₂ | (hp_eq | hp_eq | hp_eq)
      · have hpb := hbnd₂ (px, py) hpS₂
        dsimp only at hpb
        rcases hpb.1 with hle | heq3
        · exfalso
          have hr_mem : (4 * m, 4 * m + 2) ∈ S₃ := by simp [S₃]
          have hne : (4 * m, 4 * m + 2) ≠ (px, py) :=
            fun heq => by simp only [Prod.mk.injEq] at heq; omega
          apply hpvis.2 (4 * m, 4 * m + 2) hr_mem hne
          unfold InClosedBox; dsimp only; omega
        · exfalso
          have hr_mem : (4 * m + 2, 4 * m + 2) ∈ S₃ := by simp [S₃]
          have hne : (4 * m + 2, 4 * m + 2) ≠ (px, py) :=
            fun heq => by simp only [Prod.mk.injEq] at heq; omega
          apply hpvis.2 (4 * m + 2, 4 * m + 2) hr_mem hne
          unfold InClosedBox; dsimp only; omega
      · simp only [Prod.mk.injEq] at hp_eq
        left; exact Prod.ext (hp1.symm.trans hp_eq.1) hw2
      · simp only [Prod.mk.injEq] at hp_eq
        right; right; exact Prod.ext (hp1.symm.trans hp_eq.1) hw2
      · exfalso
        simp only [Prod.mk.injEq] at hp_eq
        have hr_mem : (4 * m + 2, 4 * m + 2) ∈ S₃ := by simp [S₃]
        have hne : (4 * m + 2, 4 * m + 2) ≠ (px, py) :=
          fun heq => by simp only [Prod.mk.injEq] at heq; omega
        apply hpvis.2 (4 * m + 2, 4 * m + 2) hr_mem hne
        unfold InClosedBox; dsimp only; omega
  · rintro (hw_eq | hw_eq | hw_eq)
    · simp only [Prod.mk.injEq] at hw_eq
      rcases hw_eq with ⟨rfl, rfl⟩
      right
      refine ⟨rfl, (4 * m, 4 * m + 2), by simp [S₃], rfl, ⟨by dsimp only; omega, ?_⟩⟩
      rintro ⟨rx, ry⟩ hrS₃ hrne hbox
      simp only [S₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hrS₃
      unfold InClosedBox at hbox
      dsimp only at hbox
      rcases hrS₃ with hrS₂ | (hr_eq | hr_eq | hr_eq)
      · have hrb := hbnd₂ (rx, ry) hrS₂; dsimp only at hrb; omega
      · exact hrne hr_eq
      · simp only [Prod.mk.injEq] at hr_eq; omega
      · simp only [Prod.mk.injEq] at hr_eq; omega
    · exact Or.inl hw_eq
    · simp only [Prod.mk.injEq] at hw_eq
      rcases hw_eq with ⟨rfl, rfl⟩
      right
      refine ⟨rfl, (4 * m + 2, 4 * m + 2), by simp [S₃], rfl, ⟨by dsimp only; omega, ?_⟩⟩
      rintro ⟨rx, ry⟩ hrS₃ hrne hbox
      simp only [S₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hrS₃
      unfold InClosedBox at hbox
      dsimp only at hbox
      rcases hrS₃ with hrS₂ | (hr_eq | hr_eq | hr_eq)
      · have hrb := hbnd₂ (rx, ry) hrS₂; dsimp only at hrb; omega
      · simp only [Prod.mk.injEq] at hr_eq; omega
      · exact hrne hr_eq
      · simp only [Prod.mk.injEq] at hr_eq; omega

private theorem greedyExec_combPermList_invariant :
    ∀ k : ℕ, 1 ≤ k →
      let S := greedyExec (combPermList k)
      S.card = 12 * k - 3 ∧
      (∀ p ∈ S, p.1 < 4 * k ∧ p.2 < 4 * k) ∧
      (4 * k - 1, 4 * k - 1) ∉ S ∧
      (4 * k - 1, 4 * k - 2) ∈ S ∧
      (4 * k - 2, 4 * k - 1) ∈ S
  | 0, hk => by omega
  | 1, _ => by
      change (greedyExec [3, 0, 2, 1]).card = 9 ∧
        (∀ p ∈ greedyExec [3, 0, 2, 1], p.1 < 4 ∧ p.2 < 4) ∧
        (3, 3) ∉ greedyExec [3, 0, 2, 1] ∧
        (3, 2) ∈ greedyExec [3, 0, 2, 1] ∧
        (2, 3) ∈ greedyExec [3, 0, 2, 1]
      decide
  | k + 2, _ => by
      let m := k + 1
      have hm : 1 ≤ m := by dsimp [m]; omega
      obtain ⟨hcard_m, hbnd_m, hnot_top, hvis1, hvis2⟩ := greedyExec_combPermList_invariant m hm
      let xs := combPermList (m + 1)
      have hlen_m : (combPermList m).length = 4 * m := length_combPermList m
      have hlen_xs : xs.length = 4 * m + 4 := by
        change (combPermList (m + 1)).length = 4 * m + 4
        rw [length_combPermList]; omega
      have hpref0 : greedyPrefix xs (4 * m) = greedyExec (combPermList m) := by
        change greedyPrefix
            (combPermList m ++ ([3, 0, 2, 1] : List ℕ).map (· + (combPermList m).length))
            (4 * m) =
          greedyPrefix (combPermList m) (combPermList m).length
        rw [greedyPrefix_append_perm _ _ (4 * m) (by omega), hlen_m]
      let S := greedyExec (combPermList m)
      have hlt0 : 4 * m < xs.length := by omega
      have hlt1 : 4 * m + 1 < xs.length := by omega
      have hlt2 : 4 * m + 2 < xs.length := by omega
      have hlt3 : 4 * m + 3 < xs.length := by omega
      have hget0 : xs[4 * m]'hlt0 = 4 * m + 3 := by
        have := combPermList_get (m + 1) (4 * m) hlt0
        have hd : (4 * m) / 4 = m := by omega
        have hm0 : (4 * m) % 4 = 0 := by omega
        simpa [xs, hd, hm0, combOffset] using this
      have hget1 : xs[4 * m + 1]'hlt1 = 4 * m := by
        have := combPermList_get (m + 1) (4 * m + 1) hlt1
        have hd : (4 * m + 1) / 4 = m := by omega
        have hm1 : (4 * m + 1) % 4 = 1 := by omega
        simpa [xs, hd, hm1, combOffset] using this
      have hget2 : xs[4 * m + 2]'hlt2 = 4 * m + 2 := by
        have := combPermList_get (m + 1) (4 * m + 2) hlt2
        have hd : (4 * m + 2) / 4 = m := by omega
        have hm2 : (4 * m + 2) % 4 = 2 := by omega
        simpa [xs, hd, hm2, combOffset] using this
      have hget3 : xs[4 * m + 3]'hlt3 = 4 * m + 1 := by
        have := combPermList_get (m + 1) (4 * m + 3) hlt3
        have hd : (4 * m + 3) / 4 = m := by omega
        have hm3 : (4 * m + 3) % 4 = 3 := by omega
        simpa [xs, hd, hm3, combOffset] using this
      let R₀ : Finset Point := {(4 * m - 2, 4 * m), (4 * m - 1, 4 * m), (4 * m + 3, 4 * m)}
      let R₁ : Finset Point :=
        {(4 * m - 1, 4 * m + 1), (4 * m, 4 * m + 1), (4 * m + 3, 4 * m + 1)}
      let R₂ : Finset Point :=
        {(4 * m, 4 * m + 2), (4 * m + 2, 4 * m + 2), (4 * m + 3, 4 * m + 2)}
      let R₃ : Finset Point :=
        {(4 * m, 4 * m + 3), (4 * m + 1, 4 * m + 3), (4 * m + 2, 4 * m + 3)}
      have hpref1 : greedyPrefix xs (4 * m + 1) = S ∪ R₀ := by
        rw [greedyPrefix_succ_perm hlt0, hpref0, hget0,
            comb_greedy_step0 hm hbnd_m hnot_top hvis1 hvis2]
      have hpref2 : greedyPrefix xs (4 * m + 2) = S ∪ R₀ ∪ R₁ := by
        change greedyPrefix xs ((4 * m + 1) + 1) = _
        rw [greedyPrefix_succ_perm hlt1, hpref1, hget1, comb_greedy_step1 hm hbnd_m]
      have hbnd₁ : ∀ p ∈ S ∪ R₀, (p.1 ≤ 4 * m - 1 ∨ p.1 = 4 * m + 3) ∧ p.2 ≤ 4 * m := by
        rintro ⟨px, py⟩ hp
        rcases Finset.mem_union.mp hp with hpS | hpR₀
        · have := hbnd_m (px, py) hpS; dsimp only at this ⊢; omega
        · simp only [R₀, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpR₀
          dsimp only; omega
      have hpref3 : greedyPrefix xs (4 * m + 3) = S ∪ R₀ ∪ R₁ ∪ R₂ := by
        change greedyPrefix xs ((4 * m + 2) + 1) = _
        rw [greedyPrefix_succ_perm hlt2, hpref2, hget2, comb_greedy_step2 hm hbnd₁]
      have hbnd₂ : ∀ p ∈ S ∪ R₀ ∪ R₁, (p.1 ≤ 4 * m ∨ p.1 = 4 * m + 3) ∧ p.2 ≤ 4 * m + 1 := by
        rintro ⟨px, py⟩ hp
        rcases Finset.mem_union.mp hp with hp₁ | hpR₁
        · have := hbnd₁ (px, py) hp₁; dsimp only at this ⊢; omega
        · simp only [R₁, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpR₁
          dsimp only; omega
      have hpref4 : greedyExec xs = S ∪ R₀ ∪ R₁ ∪ R₂ ∪ R₃ := by
        unfold greedyExec
        rw [hlen_xs]
        change greedyPrefix xs ((4 * m + 3) + 1) = _
        rw [greedyPrefix_succ_perm hlt3, hpref3, hget3, comb_greedy_step3 hbnd₂]
      have hcR₀ : R₀.card = 3 := by
        dsimp only [R₀]
        rw [Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
        rw [Finset.card_pair]; intro h; simp only [Prod.mk.injEq] at h; omega
      have hcR₁ : R₁.card = 3 := by
        dsimp only [R₁]
        rw [Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
        rw [Finset.card_pair]; intro h; simp only [Prod.mk.injEq] at h; omega
      have hcR₂ : R₂.card = 3 := by
        dsimp only [R₂]
        rw [Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
        rw [Finset.card_pair]; intro h; simp only [Prod.mk.injEq] at h; omega
      have hcR₃ : R₃.card = 3 := by
        dsimp only [R₃]
        rw [Finset.card_insert_of_notMem
          (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
        rw [Finset.card_pair]; intro h; simp only [Prod.mk.injEq] at h; omega
      have hd0 : Disjoint S R₀ := by
        rw [Finset.disjoint_left]
        rintro ⟨px, py⟩ hpS hpR
        have := hbnd_m (px, py) hpS
        simp only [R₀, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpR
        dsimp only at this; omega
      have hd1 : Disjoint (S ∪ R₀) R₁ := by
        rw [Finset.disjoint_left]
        rintro ⟨px, py⟩ hp₁ hpR
        have := hbnd₁ (px, py) hp₁
        simp only [R₁, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpR
        dsimp only at this; omega
      have hd2 : Disjoint (S ∪ R₀ ∪ R₁) R₂ := by
        rw [Finset.disjoint_left]
        rintro ⟨px, py⟩ hp₂ hpR
        have := hbnd₂ (px, py) hp₂
        simp only [R₂, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpR
        dsimp only at this; omega
      have hd3 : Disjoint (S ∪ R₀ ∪ R₁ ∪ R₂) R₃ := by
        rw [Finset.disjoint_left]
        rintro ⟨px, py⟩ hp₃ hpR
        simp only [R₃, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpR
        rcases Finset.mem_union.mp hp₃ with hp₂ | hpR₂
        · have := hbnd₂ (px, py) hp₂; dsimp only at this; omega
        · simp only [R₂, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpR₂; omega
      have hcard_xs : (greedyExec xs).card = 12 * (m + 1) - 3 := by
        rw [hpref4, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
            Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd0,
            hcard_m, hcR₀, hcR₁, hcR₂, hcR₃]
        omega
      have hc1 : 4 * (k + 2) - 1 = 4 * m + 3 := by dsimp [m]; omega
      have hc2 : 4 * (k + 2) - 2 = 4 * m + 2 := by dsimp [m]; omega
      refine ⟨hcard_xs, ?_, ?_, ?_, ?_⟩
      · rintro ⟨px, py⟩ hp
        rw [hpref4] at hp
        simp only [R₀, R₁, R₂, R₃, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq] at hp
        rcases hp with (((hpS | hp_r) | hp_r) | hp_r) | hp_r
        · have := hbnd_m (px, py) hpS; dsimp [m] at this ⊢; omega
        all_goals dsimp [m] at hp_r ⊢; omega
      · change (4 * (k + 2) - 1, 4 * (k + 2) - 1) ∉ greedyExec xs
        rw [hc1, hpref4]
        intro hmem
        simp only [R₀, R₁, R₂, R₃, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with (((hpS | hp_r) | hp_r) | hp_r) | hp_r
        · have := hbnd_m _ hpS; dsimp only at this; omega
        all_goals omega
      · change (4 * (k + 2) - 1, 4 * (k + 2) - 2) ∈ greedyExec xs
        rw [hc1, hc2, hpref4]
        simp [R₂]
      · change (4 * (k + 2) - 2, 4 * (k + 2) - 1) ∈ greedyExec xs
        rw [hc1, hc2, hpref4]
        simp [R₃]

/-- **Exact Greedy Cost on True Permutations (`12k - 3`)**. -/
theorem greedyCost_combPermList {k : ℕ} (hk : 1 ≤ k) :
    greedyCost (combPermList k) = 12 * k - 3 := by
  cases k with
  | zero => omega
  | succ k => exact (greedyExec_combPermList_invariant (k + 1) (by omega)).1

/-- **True Permutation Separation Theorem**: For every `k ≥ 1`, `combPermList k` is a genuine
repetition-free permutation of `{0, ..., 4k - 1}` on which `greedyCost = 12k - 3` while
`geoOpt ≤ 11k - 3`, certifying an unbounded `≥ k = N/4` additive suboptimality gap on
permutations. -/
theorem true_permutation_separation {k : ℕ} (hk : 1 ≤ k) :
    (combPermList k).length = 4 * k ∧
    (combPermList k).Nodup ∧
    (∀ x : ℕ, x ∈ combPermList k ↔ x < 4 * k) ∧
    geoOpt (queryPoints (combPermList k)) ≤ 11 * k - 3 ∧
    greedyCost (combPermList k) = 12 * k - 3 ∧
    k ≤ greedyCost (combPermList k) - geoOpt (queryPoints (combPermList k)) := by
  obtain ⟨hlen, hnodup, hmem⟩ := combPermList_is_permutation k
  have hopt := geoOpt_combPermList_le hk
  have hgr := greedyCost_combPermList hk
  refine ⟨hlen, hnodup, hmem, hopt, hgr, ?_⟩
  omega

end Essay
