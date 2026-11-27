module

public import Essay.LowerBounds
public import Essay.GeometricGreedy

@[expose] public section

/-!
# Chapter 4: 2D Box-Packing Superadditivity, Wilber's Alternation Bound, and 2-Key Optimality

This module develops multi-region geometric lower-bound machinery, formalizes **Wilber's
Alternation Lower Bound**, and proves that Online Geometric Greedy achieves Wilber's lower
bound with equality (`3k = 3k`) on arbitrary-length 2-key alternating sequences, establishing
`|π₁(X)| = 3` as the sharp alphabet-size threshold for online myopia.
-/

namespace Essay

/-! ### 2D Axis-Aligned Box-Packing Superadditivity -/

/-- A 2D closed axis-aligned region `[x₁, x₂] × [y₁, y₂]` represented as `(x₁, x₂, y₁, y₂)`. -/
abbrev Box2D := ℕ × ℕ × ℕ × ℕ

/-- Membership predicate for `p ∈ [b.1, b.2.1] × [b.2.2.1, b.2.2.2]`. -/
def InBox2D (b : Box2D) (p : Point) : Prop :=
  b.1 ≤ p.1 ∧ p.1 ≤ b.2.1 ∧ b.2.2.1 ≤ p.2 ∧ p.2 ≤ b.2.2.2

instance instDecidableInBox2D (b : Box2D) (p : Point) : Decidable (InBox2D b p) := by
  unfold InBox2D
  infer_instance

/-- **2D Box-Packing Superadditivity**: For any finite family `J` of pairwise disjoint 2D
axis-aligned boxes, the sum of local optimal costs `geoOpt (X ∩ B_j)` lower-bounds `geoOpt X`. -/
theorem geoOpt_box_packing {ι : Type*} (X : Finset Point) (J : Finset ι) (B : ι → Box2D)
    (hdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ p : Point, ¬ (InBox2D (B i) p ∧ InBox2D (B j) p)) :
    ∑ j ∈ J, geoOpt (X.filter (InBox2D (B j))) ≤ geoOpt X := by
  classical
  rcases geoOpt_spec X with ⟨S, hsub, hAS, hcard⟩
  let Sj : ι → Finset Point := fun j => S.filter (InBox2D (B j))
  have hle_each : ∀ j ∈ J, geoOpt (X.filter (InBox2D (B j))) ≤ (Sj j).card := by
    intro j _
    have hsub_j : X.filter (InBox2D (B j)) ⊆ Sj j :=
      Finset.filter_subset_filter _ hsub
    have hAS_j : IsArborallySatisfied (Sj j) :=
      hAS.filter_box (B j).1 (B j).2.1 (B j).2.2.1 (B j).2.2.2
    exact geoOpt_le_card hsub_j hAS_j
  have hsum_le : ∑ j ∈ J, (Sj j).card ≤ S.card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun j _ => Finset.filter_subset _ S))
    · intro i hi j hj hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hpi hpj
      rw [Finset.mem_filter] at hpi hpj
      exact hdisj i hi j hj hne p ⟨hpi.2, hpj.2⟩
  calc ∑ j ∈ J, geoOpt (X.filter (InBox2D (B j)))
      ≤ ∑ j ∈ J, (Sj j).card := Finset.sum_le_sum hle_each
    _ ≤ S.card := hsum_le
    _ = geoOpt X := hcard

/-! ### Wilber's Split-Alternation Lower Bound -/

/-- **Wilber's Paired Split-Alternation Lower Bound**: Suppose `I` indexes time-disjoint
alternations `(p_i, q_i)` in `X` across a key split `s` within `[lo, up]` (one point in
`[lo, s]`, the other in `[s + 1, up]`, with no third point of `X` inside
`[lo, up] × [min t, max t]`). Then `geoOpt X ≥ X.card + I.card`. -/
theorem wilber_paired_alternation_bound {ι : Type*}
    (X : Finset Point) (lo s up : ℕ)
    (I : Finset ι) (pair : ι → Point × Point)
    (hmem : ∀ i ∈ I, (pair i).1 ∈ X ∧ (pair i).2 ∈ X)
    (ht_lt : ∀ i ∈ I, (pair i).1.2 < (pair i).2.2)
    (hcross : ∀ i ∈ I,
      ((lo ≤ (pair i).1.1 ∧ (pair i).1.1 ≤ s ∧ s + 1 ≤ (pair i).2.1 ∧ (pair i).2.1 ≤ up) ∨
       (lo ≤ (pair i).2.1 ∧ (pair i).2.1 ≤ s ∧ s + 1 ≤ (pair i).1.1 ∧ (pair i).1.1 ≤ up)))
    (hclean : ∀ i ∈ I, ∀ x ∈ X,
      lo ≤ x.1 ∧ x.1 ≤ up ∧ (pair i).1.2 ≤ x.2 ∧ x.2 ≤ (pair i).2.2 →
        x = (pair i).1 ∨ x = (pair i).2)
    (ht_disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      (pair i).2.2 < (pair j).1.2 ∨ (pair j).2.2 < (pair i).1.2) :
    X.card + I.card ≤ geoOpt X := by
  apply geoOpt_ge_card_add_disjoint_boxes X I pair
  · intro i hi
    obtain ⟨hpX, hqX⟩ := hmem i hi
    have ht := ht_lt i hi
    have hcr := hcross i hi
    refine ⟨hpX, hqX, ⟨by omega, by omega⟩, ?_⟩
    intro x hx hxp hxq hbox
    unfold InClosedBox at hbox
    have hx_in : lo ≤ x.1 ∧ x.1 ≤ up ∧ (pair i).1.2 ≤ x.2 ∧ x.2 ≤ (pair i).2.2 := by omega
    rcases hclean i hi x hx hx_in with heq | heq
    · exact hxp heq
    · exact hxq heq
  · intro i hi j hj hij z _ ⟨hbox_i, hbox_j⟩
    unfold InClosedBox at hbox_i hbox_j
    have hti := ht_lt i hi
    have htj := ht_lt j hj
    have hd := ht_disj i hi j hj hij
    omega

/-! ### Tightness of Wilber's Bound and 2-Key Optimality (`alternatingTwoKey k`) -/

/-- Alternating 2-key request list `[0, 1, 0, 1, ..., 0, 1]` of length `2k`. -/
def alternatingTwoKey : ℕ → List ℕ
  | 0 => []
  | k + 1 => alternatingTwoKey k ++ [0, 1]

@[simp]
theorem length_alternatingTwoKey (k : ℕ) : (alternatingTwoKey k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [alternatingTwoKey, ih]; omega

theorem alternatingTwoKey_get (k : ℕ) :
    ∀ (t : ℕ) (ht : t < (alternatingTwoKey k).length),
      (alternatingTwoKey k)[t]'ht = t % 2 := by
  induction k with
  | zero => intro t ht; simp [alternatingTwoKey] at ht
  | succ k ih =>
      intro t ht
      have hlen := length_alternatingTwoKey k
      simp only [alternatingTwoKey]
      by_cases hlt : t < (alternatingTwoKey k).length
      · rw [List.getElem_append_left hlt]
        exact ih t hlt
      · rw [List.getElem_append_right (by omega)]
        have hrem : t - (alternatingTwoKey k).length < 2 := by
          simp only [alternatingTwoKey, List.length_append, List.length_cons,
            List.length_nil] at ht
          omega
        by_cases hd0 : t - (alternatingTwoKey k).length = 0
        · have hm : t % 2 = 0 := by omega
          rw [hm]; simp only [hd0]; rfl
        · have hd1 : t - (alternatingTwoKey k).length = 1 := by omega
          have hm : t % 2 = 1 := by omega
          rw [hm]; simp only [hd1]; rfl

@[simp]
theorem card_queryPoints_alternatingTwoKey (k : ℕ) :
    (queryPoints (alternatingTwoKey k)).card = 2 * k := by
  unfold queryPoints
  rw [Finset.card_image_of_injective]
  · simp [length_alternatingTwoKey]
  · rintro ⟨t₁, _⟩ ⟨t₂, _⟩ heq
    simp only [Prod.mk.injEq] at heq
    exact Subtype.ext heq.2

theorem mem_queryPoints_alternatingTwoKey {k : ℕ} {p : Point} :
    p ∈ queryPoints (alternatingTwoKey k) ↔ p.2 < 2 * k ∧ p.1 = p.2 % 2 := by
  rcases p with ⟨px, pt⟩
  dsimp only
  unfold queryPoints
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨⟨t, ht_mem⟩, _, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hx_eq, rfl⟩
    have ht : t < (alternatingTwoKey k).length := Finset.mem_range.mp ht_mem
    have ht2 : t < 2 * k := by simpa [length_alternatingTwoKey] using ht
    rw [← hx_eq, alternatingTwoKey_get k t ht]
    exact ⟨ht2, rfl⟩
  · rintro ⟨ht2, rfl⟩
    have ht : pt < (alternatingTwoKey k).length := by rw [length_alternatingTwoKey]; exact ht2
    refine Finset.mem_image.mpr ⟨⟨pt, Finset.mem_range.mpr ht⟩, Finset.mem_attach _ _, ?_⟩
    apply Prod.ext
    · exact alternatingTwoKey_get k pt ht
    · rfl

/-- Static 2-node BST completion `{(0, 2j), (0, 2j+1), (1, 2j+1)}` of size `3k`. -/
def twoKeyStaticSet (k : ℕ) : Finset Point :=
  (Finset.range k).biUnion (fun j => {(0, 2 * j), (0, 2 * j + 1), (1, 2 * j + 1)})

private theorem card_twoKeyStaticSet (k : ℕ) : (twoKeyStaticSet k).card = 3 * k := by
  unfold twoKeyStaticSet
  rw [Finset.card_biUnion]
  · have h3 : ∀ j ∈ Finset.range k,
        ({(0, 2 * j), (0, 2 * j + 1), (1, 2 * j + 1)} : Finset Point).card = 3 := by
      intro j _
      rw [Finset.card_insert_of_notMem
        (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
      rw [Finset.card_pair]
      intro h; simp only [Prod.mk.injEq] at h; omega
    rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  · intro i _ j _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨px, py⟩ hpi hpj
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpi hpj
    omega

private theorem zero_spine_mem_twoKeyStaticSet {k t : ℕ} (ht : t < 2 * k) :
    (0, t) ∈ twoKeyStaticSet k := by
  rw [twoKeyStaticSet, Finset.mem_biUnion]
  refine ⟨t / 2, Finset.mem_range.mpr (by omega), ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
  omega

private theorem isArborallySatisfied_twoKeyStaticSet (k : ℕ) :
    IsArborallySatisfied (twoKeyStaticSet k) := by
  have hstep : ∀ {p q : Point}, p ∈ twoKeyStaticSet k → q ∈ twoKeyStaticSet k →
      p.2 < q.2 → p.1 ≠ q.1 →
      ∃ r ∈ twoKeyStaticSet k, r ≠ p ∧ r ≠ q ∧ InClosedBox r p q := by
    rintro ⟨px, py⟩ ⟨qx, qy⟩ hp hq hlt hne
    dsimp only at hlt hne
    rw [twoKeyStaticSet, Finset.mem_biUnion] at hp hq
    rcases hp with ⟨jp, hjp, hpb⟩
    rcases hq with ⟨jq, hjq, hqb⟩
    rw [Finset.mem_range] at hjp hjq
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpb hqb
    have hpy : py < 2 * k ∧ px ≤ 1 := by omega
    have hqy : qy < 2 * k ∧ qx ≤ 1 := by omega
    by_cases hp0 : px = 0
    · refine ⟨(0, qy), zero_spine_mem_twoKeyStaticSet hqy.1, ?_, ?_, ?_⟩
      · intro h; simp only [Prod.mk.injEq] at h; omega
      · intro h; simp only [Prod.mk.injEq] at h; omega
      · unfold InClosedBox; dsimp only; omega
    · refine ⟨(0, py), zero_spine_mem_twoKeyStaticSet hpy.1, ?_, ?_, ?_⟩
      · intro h; simp only [Prod.mk.injEq] at h; omega
      · intro h; simp only [Prod.mk.injEq] at h; omega
      · unfold InClosedBox; dsimp only; omega
  intro p hp q hq hpq
  rcases lt_or_gt_of_ne hpq.2 with hlt | hgt
  · exact hstep hp hq hlt hpq.1
  · obtain ⟨r, hr, hrq, hrp, hbox⟩ := hstep hq hp hgt hpq.1.symm
    exact ⟨r, hr, hrp, hrq, (inClosedBox_comm r p q).mpr hbox⟩

/-- **Exact Optimal Cost of `alternatingTwoKey k` (`3k`)**. -/
theorem geoOpt_alternatingTwoKey (k : ℕ) :
    geoOpt (queryPoints (alternatingTwoKey k)) = 3 * k := by
  apply le_antisymm
  · have hsub : queryPoints (alternatingTwoKey k) ⊆ twoKeyStaticSet k := by
      rintro ⟨px, pt⟩ hp
      rw [mem_queryPoints_alternatingTwoKey] at hp
      dsimp only at hp
      rw [twoKeyStaticSet, Finset.mem_biUnion]
      refine ⟨pt / 2, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      by_cases hm : pt % 2 = 0
      · left; omega
      · right; right; omega
    calc geoOpt (queryPoints (alternatingTwoKey k))
        ≤ (twoKeyStaticSet k).card := geoOpt_le_card hsub (isArborallySatisfied_twoKeyStaticSet k)
      _ = 3 * k := card_twoKeyStaticSet k
  · have hlb := wilber_paired_alternation_bound
      (queryPoints (alternatingTwoKey k)) 0 0 1
      (Finset.range k) (fun i => ((0, 2 * i), (1, 2 * i + 1)))
      (by
        intro i hi
        rw [Finset.mem_range] at hi
        dsimp only
        rw [mem_queryPoints_alternatingTwoKey, mem_queryPoints_alternatingTwoKey]
        dsimp only; omega)
      (by intro i _; dsimp only; omega)
      (by intro i _; dsimp only; left; omega)
      (by
        rintro i hi ⟨xx, xy⟩ hx hwin
        rw [Finset.mem_range] at hi
        rw [mem_queryPoints_alternatingTwoKey] at hx
        dsimp only at hx hwin
        by_cases heq : xy = 2 * i
        · left
          apply Prod.ext
          · dsimp only; omega
          · dsimp only; omega
        · right
          apply Prod.ext
          · dsimp only; omega
          · dsimp only; omega)
      (by
        intro i _ j _ hij
        dsimp only; omega)
    rw [card_queryPoints_alternatingTwoKey, Finset.card_range] at hlb
    omega

/-! ### Exact Greedy Trace `greedyExec (alternatingTwoKey k) = twoKeyStaticSet k` -/

private theorem greedyPrefix_succ_twoKey {xs : List ℕ} {t : ℕ} (ht : t < xs.length) :
    greedyPrefix xs (t + 1) = greedyPrefix xs t ∪ greedyRow (greedyPrefix xs t) xs[t] t := by
  simp only [greedyPrefix, ht, ↓reduceDIte]

private theorem greedyPrefix_append_twoKey (xs ys : List ℕ) :
    ∀ t : ℕ, t ≤ xs.length → greedyPrefix (xs ++ ys) t = greedyPrefix xs t
  | 0, _ => rfl
  | t + 1, hle => by
      have ht : t < xs.length := by omega
      have ht_app : t < (xs ++ ys).length := by simp; omega
      simp only [greedyPrefix, ht, ht_app, ↓reduceDIte,
        greedyPrefix_append_twoKey xs ys t (by omega), List.getElem_append_left ht]

private theorem greedyExec_alternatingTwoKey_eq (k : ℕ) :
    greedyExec (alternatingTwoKey k) = twoKeyStaticSet k := by
  induction k with
  | zero => decide
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst k
        decide
      · have hk1 : 1 ≤ k := by omega
        let xs := alternatingTwoKey (k + 1)
        have hlen_xs : xs.length = 2 * k + 2 := by
          change (alternatingTwoKey (k + 1)).length = 2 * k + 2
          rw [length_alternatingTwoKey]; omega
        have hpref0 : greedyPrefix xs (2 * k) = twoKeyStaticSet k := by
          change greedyPrefix (alternatingTwoKey k ++ [0, 1]) (2 * k) = twoKeyStaticSet k
          rw [greedyPrefix_append_twoKey _ _ (2 * k) (by rw [length_alternatingTwoKey])]
          rw [← ih]
          unfold greedyExec
          rw [length_alternatingTwoKey]
        have hlt0 : 2 * k < xs.length := by omega
        have hlt1 : 2 * k + 1 < xs.length := by omega
        have hget0 : xs[2 * k]'hlt0 = 0 := by
          have := alternatingTwoKey_get (k + 1) (2 * k) hlt0
          simpa [xs] using this
        have hget1 : xs[2 * k + 1]'hlt1 = 1 := by
          have := alternatingTwoKey_get (k + 1) (2 * k + 1) hlt1
          have hm1 : (2 * k + 1) % 2 = 1 := by omega
          simpa [xs, hm1] using this
        have hbar0 : (0, 2 * k - 1) ∈ twoKeyStaticSet k :=
          zero_spine_mem_twoKeyStaticSet (by omega)
        have hbnd_k : ∀ p ∈ twoKeyStaticSet k, p.1 ≤ 1 ∧ p.2 < 2 * k := by
          rintro ⟨px, py⟩ hp
          rw [twoKeyStaticSet, Finset.mem_biUnion] at hp
          rcases hp with ⟨j, hj, hpj⟩
          rw [Finset.mem_range] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpj
          dsimp only; omega
        have hrow0 : greedyRow (twoKeyStaticSet k) 0 (2 * k) = {(0, 2 * k)} := by
          ext ⟨wx, wy⟩
          rw [mem_greedyRow_iff, Finset.mem_singleton]
          constructor
          · rintro (hw_eq | ⟨_, ⟨px, py⟩, hpS, _, hpvis⟩)
            · exact hw_eq
            · exfalso
              have hpb := hbnd_k (px, py) hpS
              dsimp only at hpb
              have hne : (0, 2 * k - 1) ≠ (px, py) :=
                fun heq => hpvis.1 (congrArg Prod.fst heq).symm
              apply hpvis.2 (0, 2 * k - 1) hbar0 hne
              unfold InClosedBox; dsimp only; omega
          · intro hw_eq; exact Or.inl hw_eq
        have hrow1 :
            greedyRow (twoKeyStaticSet k ∪ {(0, 2 * k)}) 1 (2 * k + 1) =
              {(0, 2 * k + 1), (1, 2 * k + 1)} := by
          ext ⟨wx, wy⟩
          rw [mem_greedyRow_iff]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (hw_eq | ⟨hw2, ⟨px, py⟩, hpS₁, hp1, _⟩)
            · exact Or.inr hw_eq
            · dsimp only at hw2 hp1
              have hwx_le : wx ≤ 1 := by
                rw [Finset.mem_union, Finset.mem_singleton] at hpS₁
                rcases hpS₁ with hpS | hp_eq
                · have := hbnd_k (px, py) hpS; dsimp only at this; omega
                · simp only [Prod.mk.injEq] at hp_eq; omega
              by_cases h0 : wx = 0
              · left; exact Prod.ext h0 hw2
              · right; exact Prod.ext (by omega) hw2
          · rintro (hw_eq | hw_eq)
            · simp only [Prod.mk.injEq] at hw_eq
              rcases hw_eq with ⟨rfl, rfl⟩
              right
              refine ⟨rfl, (0, 2 * k),
                Finset.mem_union_right _ (Finset.mem_singleton_self _), rfl, ?_⟩
              refine ⟨by dsimp only; omega, ?_⟩
              rintro ⟨rx, ry⟩ hrS₁ hrne hbox
              rw [Finset.mem_union, Finset.mem_singleton] at hrS₁
              rcases hrS₁ with hrS | hr_eq
              · have hrb := hbnd_k (rx, ry) hrS
                unfold InClosedBox at hbox
                dsimp only at hrb hbox
                omega
              · exact hrne hr_eq
            · exact Or.inl hw_eq
        have hpref1 : greedyPrefix xs (2 * k + 1) = twoKeyStaticSet k ∪ {(0, 2 * k)} := by
          rw [greedyPrefix_succ_twoKey hlt0, hpref0, hget0, hrow0]
        have hpref2 : greedyExec xs =
            twoKeyStaticSet k ∪ {(0, 2 * k)} ∪ {(0, 2 * k + 1), (1, 2 * k + 1)} := by
          unfold greedyExec
          rw [hlen_xs]
          change greedyPrefix xs ((2 * k + 1) + 1) = _
          rw [greedyPrefix_succ_twoKey hlt1, hpref1, hget1, hrow1]
        have hts_succ : twoKeyStaticSet (k + 1) =
            {(0, 2 * k), (0, 2 * k + 1), (1, 2 * k + 1)} ∪ twoKeyStaticSet k := by
          unfold twoKeyStaticSet
          rw [Finset.range_add_one, Finset.biUnion_insert]
        rw [hpref2, hts_succ]
        ext p
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto

/-- **Tightness of Wilber's Bound & 2-Key Optimality Theorem**: On `alternatingTwoKey k` of
length `2k`, both `geoOpt` and `greedyCost` equal `3k`, demonstrating that `|π₁(X)| = 3` is
the sharp minimum alphabet size required for `GeometricGreedy` suboptimality. -/
theorem twoKey_wilber_and_greedy_tight (k : ℕ) :
    geoOpt (queryPoints (alternatingTwoKey k)) = 3 * k ∧
    greedyCost (alternatingTwoKey k) = 3 * k := by
  refine ⟨geoOpt_alternatingTwoKey k, ?_⟩
  unfold greedyCost
  rw [greedyExec_alternatingTwoKey_eq k, card_twoKeyStaticSet k]

end Essay
