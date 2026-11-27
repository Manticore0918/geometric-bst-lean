module

public import Essay.LowerBounds
public import Essay.CoordinateCollapse
public import Essay.GeometricGreedy

@[expose] public section

/-!
# Sharp Myopia Thresholds, `S_3` Census, and Infinite Periodic Separation (`6k` vs `5k`)

Combining the Steiner-Free Coordinate Collapse Theorem (`geoOpt_eq_computableGeoOpt`),
Time-Window Superadditivity (`geoOpt_time_split`), and Online Geometric Greedy (`greedyExec`),
this module establishes exact optimality regimes and scalable separation theorems.
-/

namespace Essay

/-! ### Order-Isomorphism Invariance of Unconstrained `geoOpt` -/

private theorem activeGrid_mapCoord (X : Finset Point) {f g : ℕ → ℕ}
    (hf : StrictMono f) (hg : StrictMono g) :
    activeGrid (X.map (mapCoord f g hf hg)) =
      (activeGrid X).map (mapCoord f g hf hg) := by
  ext ⟨x', y'⟩
  simp only [activeGrid, Finset.mem_product, Finset.mem_image, Finset.mem_map, mapCoord,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨_, ⟨a, haX, rfl⟩, rfl⟩, ⟨_, ⟨b, hbX, rfl⟩, rfl⟩⟩
    exact ⟨(a.1, b.2), ⟨⟨a, haX, rfl⟩, ⟨b, hbX, rfl⟩⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨⟨a, haX, hax⟩, ⟨b, hbX, hby⟩⟩, heq⟩
    dsimp only at hax hby
    simp only [Prod.mk.injEq] at heq
    subst x y
    exact ⟨⟨(f a.1, g a.2), ⟨a, haX, rfl⟩, heq.1⟩,
           ⟨(f b.1, g b.2), ⟨b, hbX, rfl⟩, heq.2⟩⟩

/-- **Order-Isomorphism Invariance of `geoOpt`**: Applying any strictly monotone coordinate
maps `f, g : ℕ → ℕ` leaves the unconstrained infinite-plane optimal cost `geoOpt` unchanged. -/
theorem geoOpt_mapCoord (X : Finset Point) {f g : ℕ → ℕ}
    (hf : StrictMono f) (hg : StrictMono g) :
    geoOpt (X.map (mapCoord f g hf hg)) = geoOpt X := by
  apply le_antisymm
  · rcases geoOpt_spec X with ⟨S, hsub, hAS, hcard⟩
    have hsub' : X.map (mapCoord f g hf hg) ⊆ S.map (mapCoord f g hf hg) :=
      Finset.map_subset_map.mpr hsub
    have hAS' : IsArborallySatisfied (S.map (mapCoord f g hf hg)) :=
      (isArborallySatisfied_mapCoord_iff S hf hg).mpr hAS
    calc geoOpt (X.map (mapCoord f g hf hg))
        ≤ (S.map (mapCoord f g hf hg)).card := geoOpt_le_card hsub' hAS'
      _ = geoOpt X := by rw [Finset.card_map, hcard]
  · obtain ⟨S', hsub', hgrid', hAS', hcard'⟩ :=
      exists_activeGrid_arboral_opt (X.map (mapCoord f g hf hg))
    rw [activeGrid_mapCoord X hf hg] at hgrid'
    let S := (activeGrid X).filter (fun p => mapCoord f g hf hg p ∈ S')
    have hmap_eq : S.map (mapCoord f g hf hg) = S' := by
      ext p'
      simp only [S, Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨p, ⟨_, hp'⟩, rfl⟩
        exact hp'
      · intro hp'
        rcases Finset.mem_map.mp (hgrid' hp') with ⟨p, hp_grid, rfl⟩
        exact ⟨p, ⟨hp_grid, hp'⟩, rfl⟩
    have hX_sub : X ⊆ S := by
      intro p hpX
      simp only [S, Finset.mem_filter]
      exact ⟨subset_activeGrid X hpX, hsub' (Finset.mem_map_of_mem _ hpX)⟩
    have hS_AS : IsArborallySatisfied S := by
      apply (isArborallySatisfied_mapCoord_iff S hf hg).mp
      simpa [hmap_eq] using hAS'
    calc geoOpt X ≤ S.card := geoOpt_le_card hX_sub hS_AS
      _ = (S.map (mapCoord f g hf hg)).card := (Finset.card_map _).symm
      _ = geoOpt (X.map (mapCoord f g hf hg)) := by rw [hmap_eq, hcard']

/-! ### Bounded-Extension Certificate Lemmas for Fast Exact `geoOpt` Proofs -/

/-- If no subset `E ⊆ activeGrid X \ X` of cardinality `≤ b` makes `X ∪ E` arborally
satisfied, then `geoOpt X > X.card + b`. -/
theorem geoOpt_gt_of_no_small_extension (X : Finset Point) (b : ℕ)
    (hno : ∀ j ∈ Finset.range (b + 1),
      ∀ E ∈ (activeGrid X \ X).powersetCard j, ¬ IsArborallySatisfied (X ∪ E)) :
    X.card + b < geoOpt X := by
  obtain ⟨S, hsub, hgrid, hAS, hcard⟩ := exists_activeGrid_arboral_opt X
  let E := S \ X
  have hdisj : Disjoint X E := disjoint_sdiff_self_right
  have hunion : X ∪ E = S := Finset.union_sdiff_of_subset hsub
  have hE_sub : E ⊆ activeGrid X \ X := Finset.sdiff_subset_sdiff hgrid (Finset.Subset.refl X)
  have hS_card : S.card = X.card + E.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  by_contra hle
  have hE_le : E.card < b + 1 := by omega
  have hmem_pow : E ∈ (activeGrid X \ X).powersetCard E.card :=
    Finset.mem_powersetCard.mpr ⟨hE_sub, rfl⟩
  have hAS_XE : IsArborallySatisfied (X ∪ E) := hunion.symm ▸ hAS
  exact hno E.card (Finset.mem_range.mpr hE_le) E hmem_pow hAS_XE

/-- Pivoted certificate lemma: if `(p, q)` is an empty unsatisfied box in `X`, every optimal
extension `E ⊆ activeGrid X \ X` must pick at least one witness `w` inside `InClosedBox · p q`,
leaving at most `b - 1` remaining points. This keeps `powersetCard` degree `≤ 2` even for
4-point `b = 3` lower bounds. -/
theorem geoOpt_gt_of_pivoted_extension (X : Finset Point) (p q : Point) (b : ℕ)
    (hempty : IsEmptyUnsatisfiedBox X p q)
    (hno : ∀ w ∈ (activeGrid X \ X).filter (fun w => InClosedBox w p q),
      ∀ j ∈ Finset.range b,
        ∀ F ∈ (activeGrid X \ insert w X).powersetCard j,
          ¬ IsArborallySatisfied (insert w X ∪ F)) :
    X.card + b < geoOpt X := by
  obtain ⟨S, hsub, hgrid, hAS, hcard⟩ := exists_activeGrid_arboral_opt X
  obtain ⟨hpX, hqX, hpq, hnoX⟩ := hempty
  obtain ⟨w, hwS, hwp, hwq, hwbox⟩ := hAS p (hsub hpX) q (hsub hqX) hpq
  have hwnotX : w ∉ X := fun hwX => hnoX w hwX hwp hwq hwbox
  have hw_cand : w ∈ (activeGrid X \ X).filter (fun w => InClosedBox w p q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hgrid hwS, hwnotX⟩, hwbox⟩
  let X' := insert w X
  have hX'_sub : X' ⊆ S := Finset.insert_subset hwS hsub
  let F := S \ X'
  have hdisj : Disjoint X' F := disjoint_sdiff_self_right
  have hunion : X' ∪ F = S := Finset.union_sdiff_of_subset hX'_sub
  have hF_sub : F ⊆ activeGrid X \ X' :=
    Finset.sdiff_subset_sdiff hgrid (Finset.Subset.refl X')
  have hX'_card : X'.card = X.card + 1 := Finset.card_insert_of_notMem hwnotX
  have hS_card : S.card = X.card + 1 + F.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hX'_card]
  by_contra hle
  have hF_lt : F.card < b := by omega
  have hF_pow : F ∈ (activeGrid X \ X').powersetCard F.card :=
    Finset.mem_powersetCard.mpr ⟨hF_sub, rfl⟩
  have hAS_XF : IsArborallySatisfied (X' ∪ F) := hunion.symm ▸ hAS
  exact hno w hw_cand F.card (Finset.mem_range.mpr hF_lt) F hF_pow hAS_XF

/-! ### Exact Optimality of `GeometricGreedy` for Length `≤ 2` -/

private theorem greedyPrefix_succ_of_lt {xs : List ℕ} {t : ℕ} (ht : t < xs.length) :
    greedyPrefix xs (t + 1) = greedyPrefix xs t ∪ greedyRow (greedyPrefix xs t) xs[t] t := by
  simp only [greedyPrefix, ht, ↓reduceDIte]

@[simp]
theorem greedyCost_nil : greedyCost [] = 0 := rfl

@[simp]
theorem queryPoints_nil : queryPoints [] = ∅ := by
  decide

@[simp]
theorem greedyCost_singleton (x : ℕ) : greedyCost [x] = 1 := by
  have hexec : greedyExec [x] = {(x, 0)} := by
    unfold greedyExec
    change greedyPrefix [x] 1 = {(x, 0)}
    rw [greedyPrefix_succ_of_lt (by simp)]
    have h0 : greedyPrefix [x] 0 = ∅ := rfl
    rw [h0, Finset.empty_union]
    ext ⟨px, py⟩
    simp [greedyRow, eq_comm]
  simp [greedyCost, hexec]

@[simp]
theorem queryPoints_singleton (x : ℕ) : queryPoints [x] = {(x, 0)} := by
  ext ⟨px, py⟩
  simp [queryPoints, eq_comm]

theorem queryPoints_pair (x₀ x₁ : ℕ) :
    queryPoints [x₀, x₁] = {(x₀, 0), (x₁, 1)} := by
  ext p
  simp only [queryPoints, List.length_cons, List.length_nil, Nat.reduceAdd,
    Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, ht, rfl⟩
    match t with
    | 0 => left; rfl
    | 1 => right; rfl
    | t + 2 => omega
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩

/-- **Length-2 Optimality Theorem**: For every pair of keys `x₀, x₁ : ℕ`, Online Geometric
Greedy achieves the exact unconstrained offline optimum `geoOpt`. -/
theorem greedyCost_pair_eq_geoOpt (x₀ x₁ : ℕ) :
    greedyCost [x₀, x₁] = geoOpt (queryPoints [x₀, x₁]) := by
  apply le_antisymm _ (geoOpt_le_greedyCost [x₀, x₁])
  rw [queryPoints_pair]
  have hp1 : greedyPrefix [x₀, x₁] 1 = {(x₀, 0)} := by
    rw [greedyPrefix_succ_of_lt (by simp)]
    have h0 : greedyPrefix [x₀, x₁] 0 = ∅ := rfl
    rw [h0, Finset.empty_union]
    ext ⟨px, py⟩
    simp [greedyRow, eq_comm]
  have hp2 : greedyExec [x₀, x₁] = {(x₀, 0)} ∪ greedyRow {(x₀, 0)} x₁ 1 := by
    unfold greedyExec
    change greedyPrefix [x₀, x₁] 2 = {(x₀, 0)} ∪ greedyRow {(x₀, 0)} x₁ 1
    rw [greedyPrefix_succ_of_lt (by simp), hp1]
    rfl
  by_cases h : x₀ = x₁
  · subst x₁
    have hrow : greedyRow {(x₀, 0)} x₀ 1 = {(x₀, 1)} := by
      ext ⟨px, py⟩
      rw [mem_greedyRow_iff, Finset.mem_singleton]
      constructor
      · rintro (heq | ⟨_, ⟨qx, qy⟩, hq, _, hqvis⟩)
        · exact heq
        · rw [Finset.mem_singleton, Prod.mk.injEq] at hq
          exact False.elim (hqvis.1 hq.1)
      · intro heq; exact Or.inl heq
    have hexec : greedyExec [x₀, x₀] = {(x₀, 0), (x₀, 1)} := by
      rw [hp2, hrow]
      ext p
      simp
    have hcard : ({(x₀, 0), (x₀, 1)} : Finset Point).card ≤ geoOpt {(x₀, 0), (x₀, 1)} :=
      card_le_geoOpt _
    simpa [greedyCost, hexec] using hcard
  · have hexec_sub : greedyExec [x₀, x₁] ⊆ {(x₀, 0), (x₀, 1), (x₁, 1)} := by
      rintro ⟨px, py⟩ hp
      rw [hp2, Finset.mem_union] at hp
      rcases hp with hp_first | hp_second
      · rw [Finset.mem_singleton] at hp_first
        simp [hp_first]
      · rw [mem_greedyRow_iff] at hp_second
        rcases hp_second with hp_eq | ⟨hw2, ⟨qx, qy⟩, hq, hq1, _⟩
        · simp [hp_eq]
        · rw [Finset.mem_singleton, Prod.mk.injEq] at hq
          dsimp only at hw2 hq1
          rcases hq with ⟨rfl, rfl⟩
          subst py px
          simp
    have hcard_le : greedyCost [x₀, x₁] ≤ 3 := by
      calc greedyCost [x₀, x₁] ≤ ({(x₀, 0), (x₀, 1), (x₁, 1)} : Finset Point).card :=
          Finset.card_le_card hexec_sub
        _ ≤ 3 := by
          refine (Finset.card_insert_le _ _).trans ?_
          refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
          simp
    have hlb : 3 ≤ geoOpt {(x₀, 0), (x₁, 1)} := by
      have hdisj := geoOpt_ge_card_add_disjoint_boxes
        ({(x₀, 0), (x₁, 1)} : Finset Point) ({0} : Finset ℕ)
        (fun _ => ((x₀, 0), (x₁, 1)))
        (by
          intro i _
          dsimp only
          refine ⟨by simp, by simp, ⟨h, by dsimp only; omega⟩, ?_⟩
          intro z hz hzp hzq _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hzp rfl
          · exact hzq rfl)
        (by intro i hi j hj hij; simp at hi hj; omega)
      have hc2 : ({(x₀, 0), (x₁, 1)} : Finset Point).card = 2 := by
        rw [Finset.card_pair]
        intro heq
        exact False.elim (by simpa using congrArg Prod.snd heq)
      simpa [hc2] using hdisj
    omega

/-! ### Sharp `n = 3` Myopia Threshold and `S_3` / `S_4` Extremal Census -/

/-- **Complete `S_3` Permutation Census**: Every permutation of `{0, 1, 2}` has infinite-plane
optimal cost `geoOpt = 5`; `GeometricGreedy` achieves `5` on `[0,1,2], [2,1,0], [1,0,2], [1,2,0]`
and incurs `6` precisely on the two split-last patterns `[0, 2, 1]` and `[2, 0, 1]`. -/
theorem s3_permutation_census :
    (geoOpt (queryPoints [0, 1, 2]) = 5 ∧ greedyCost [0, 1, 2] = 5) ∧
    (geoOpt (queryPoints [2, 1, 0]) = 5 ∧ greedyCost [2, 1, 0] = 5) ∧
    (geoOpt (queryPoints [1, 0, 2]) = 5 ∧ greedyCost [1, 0, 2] = 5) ∧
    (geoOpt (queryPoints [1, 2, 0]) = 5 ∧ greedyCost [1, 2, 0] = 5) ∧
    (geoOpt (queryPoints [0, 2, 1]) = 5 ∧ greedyCost [0, 2, 1] = 6) ∧
    (geoOpt (queryPoints [2, 0, 1]) = 5 ∧ greedyCost [2, 0, 1] = 6) := by
  simp only [geoOpt_eq_computableGeoOpt]
  decide

private def plusOptWitness : Finset Point :=
  plusConfig ∪ {(1, 1), (1, 2), (2, 2)}

private def comb4OptWitness : Finset Point :=
  queryPoints [0, 3, 1, 2] ∪ {(1, 0), (1, 1), (2, 1), (1, 3)}

/-- **4-Point Extremal Benchmarks**: Exact infinite-plane `geoOpt` versus `greedyCost` on
`plusConfig` (`[1, 0, 3, 2]`) and the 4-key comb `[0, 3, 1, 2]`. -/
theorem n4_extremal_benchmarks :
    geoOpt plusConfig = 7 ∧
    greedyCost [1, 0, 3, 2] = 8 ∧
    geoOpt (queryPoints [0, 3, 1, 2]) = 8 ∧
    greedyCost [0, 3, 1, 2] = 9 := by
  have hplus_le : geoOpt plusConfig ≤ 7 := by
    have hsub : plusConfig ⊆ plusOptWitness := by decide
    have hAS : IsArborallySatisfied plusOptWitness := by decide
    have hc : plusOptWitness.card = 7 := by decide
    simpa [hc] using geoOpt_le_card hsub hAS
  have hplus_gt : 6 < geoOpt plusConfig := by
    have hgt := geoOpt_gt_of_no_small_extension plusConfig 2 (by decide)
    have hc : plusConfig.card = 4 := by decide
    omega
  have hcomb_le : geoOpt (queryPoints [0, 3, 1, 2]) ≤ 8 := by
    have hsub : queryPoints [0, 3, 1, 2] ⊆ comb4OptWitness := by decide
    have hAS : IsArborallySatisfied comb4OptWitness := by decide
    have hc : comb4OptWitness.card = 8 := by decide
    simpa [hc] using geoOpt_le_card hsub hAS
  have hcomb_gt : 7 < geoOpt (queryPoints [0, 3, 1, 2]) := by
    have hgt := geoOpt_gt_of_pivoted_extension
      (queryPoints [0, 3, 1, 2]) (1, 2) (2, 3) 3 (by decide) (by decide)
    have hc : (queryPoints [0, 3, 1, 2]).card = 4 := by decide
    omega
  refine ⟨by omega, by decide, by omega, by decide⟩

/-! ### Infinite Periodic Separation (`greedyCost = 6k` vs `geoOpt = 5k`) -/

/-- Repeating the V-pattern `[0, 2, 1]` `k` times yields a request list of length `3k`. -/
def periodicVList : ℕ → List ℕ
  | 0 => []
  | k + 1 => periodicVList k ++ [0, 2, 1]

@[simp]
theorem length_periodicVList (k : ℕ) : (periodicVList k).length = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [periodicVList, ih]
      omega

theorem periodicVList_get (k : ℕ) :
    ∀ t : ℕ, (ht : t < (periodicVList k).length) →
      (periodicVList k)[t] =
        if t % 3 = 0 then 0 else if t % 3 = 1 then 2 else 1 := by
  induction k with
  | zero => intro t ht; simp [periodicVList] at ht
  | succ k ih =>
      intro t ht
      have hlen_succ : (periodicVList (k + 1)).length = 3 * k + 3 := by
        rw [length_periodicVList]; omega
      have hlen := length_periodicVList k
      simp only [periodicVList]
      by_cases hlt : t < (periodicVList k).length
      · rw [List.getElem_append_left hlt]
        exact ih t hlt
      · rw [List.getElem_append_right (by omega)]
        have hrem : t - (periodicVList k).length < 3 := by omega
        by_cases hd0 : t - (periodicVList k).length = 0
        · have hm : t % 3 = 0 := by omega
          rw [hm]
          simp only [hd0, ↓reduceIte]
          rfl
        · by_cases hd1 : t - (periodicVList k).length = 1
          · have hm1 : t % 3 = 1 := by omega
            rw [hm1]
            simp only [hd1, ↓reduceIte]
            rfl
          · have hd2 : t - (periodicVList k).length = 2 := by omega
            have hm2 : t % 3 = 2 := by omega
            rw [hm2]
            simp only [hd2]
            rfl

/-- Single 5-point static-root block on timestamps `[3j, 3j + 2]`. -/
def staticRootBlock (j : ℕ) : Finset Point :=
  {(0, 3 * j), (1, 3 * j), (1, 3 * j + 1), (2, 3 * j + 1), (1, 3 * j + 2)}

/-- The `5k`-point static-root arborally satisfied completion for `periodicVList k`. -/
def staticRootSet (k : ℕ) : Finset Point :=
  (Finset.range k).biUnion staticRootBlock

private theorem card_staticRootBlock (j : ℕ) : (staticRootBlock j).card = 5 := by
  unfold staticRootBlock
  rw [Finset.card_insert_of_notMem
    (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
  rw [Finset.card_insert_of_notMem
    (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
  rw [Finset.card_insert_of_notMem
    (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
  rw [Finset.card_insert_of_notMem
    (by simp only [Finset.mem_singleton, Prod.mk.injEq]; omega)]
  simp

private theorem snd_mem_staticRootBlock {j : ℕ} {p : Point} (hp : p ∈ staticRootBlock j) :
    3 * j ≤ p.2 ∧ p.2 ≤ 3 * j + 2 ∧ p.1 ≤ 2 := by
  unfold staticRootBlock at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem center_mem_staticRootSet {k t : ℕ} (ht : t < 3 * k) :
    (1, t) ∈ staticRootSet k := by
  rw [staticRootSet, Finset.mem_biUnion]
  refine ⟨t / 3, Finset.mem_range.mpr (by omega), ?_⟩
  unfold staticRootBlock
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · right; left
    apply Prod.ext
    · rfl
    · dsimp only; omega
  · right; right; left
    apply Prod.ext
    · rfl
    · dsimp only; omega
  · right; right; right; right
    apply Prod.ext
    · rfl
    · dsimp only; omega

theorem card_staticRootSet (k : ℕ) : (staticRootSet k).card = 5 * k := by
  induction k with
  | zero => simp [staticRootSet]
  | succ k ih =>
      rw [staticRootSet, Finset.range_add_one, Finset.biUnion_insert]
      have hdisj : Disjoint (staticRootBlock k) ((Finset.range k).biUnion staticRootBlock) := by
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rw [Finset.mem_biUnion] at hp₂
        rcases hp₂ with ⟨j, hj, hpj⟩
        rw [Finset.mem_range] at hj
        have b₁ := snd_mem_staticRootBlock hp₁
        have b₂ := snd_mem_staticRootBlock hpj
        omega
      rw [Finset.card_union_of_disjoint hdisj, card_staticRootBlock]
      change 5 + (staticRootSet k).card = 5 * (k + 1)
      omega

theorem isArborallySatisfied_staticRootSet (k : ℕ) :
    IsArborallySatisfied (staticRootSet k) := by
  have hstep : ∀ {p q : Point}, p ∈ staticRootSet k → q ∈ staticRootSet k →
      p.2 < q.2 → p.1 ≠ q.1 →
      ∃ r ∈ staticRootSet k, r ≠ p ∧ r ≠ q ∧ InClosedBox r p q := by
    rintro ⟨px, py⟩ ⟨qx, qy⟩ hp hq hlt hne
    dsimp only at hlt hne
    rw [staticRootSet, Finset.mem_biUnion] at hp hq
    rcases hp with ⟨jp, hjp, hpb⟩
    rcases hq with ⟨jq, hjq, hqb⟩
    rw [Finset.mem_range] at hjp hjq
    have bp := snd_mem_staticRootBlock hpb
    have bq := snd_mem_staticRootBlock hqb
    dsimp only at bp bq
    have htp : py < 3 * k := by omega
    have htq : qy < 3 * k := by omega
    by_cases hp1 : px = 1
    · refine ⟨(1, qy), center_mem_staticRootSet htq, ?_, ?_, ?_⟩
      · intro h; simp only [Prod.mk.injEq] at h; omega
      · intro h; simp only [Prod.mk.injEq] at h; omega
      · unfold InClosedBox; dsimp only; omega
    · refine ⟨(1, py), center_mem_staticRootSet htp, ?_, ?_, ?_⟩
      · intro h; simp only [Prod.mk.injEq] at h; omega
      · intro h; simp only [Prod.mk.injEq] at h; omega
      · unfold InClosedBox; dsimp only; omega
  intro p hp q hq hpq
  rcases lt_or_gt_of_ne hpq.2 with hlt | hgt
  · exact hstep hp hq hlt hpq.1
  · obtain ⟨r, hr, hrq, hrp, hbox⟩ := hstep hq hp hgt hpq.1.symm
    exact ⟨r, hr, hrp, hrq, (inClosedBox_comm r p q).mpr hbox⟩

theorem queryPoints_periodicVList_subset_staticRootSet (k : ℕ) :
    queryPoints (periodicVList k) ⊆ staticRootSet k := by
  intro p hp
  unfold queryPoints at hp
  rcases Finset.mem_image.mp hp with ⟨⟨t, ht_mem⟩, _, rfl⟩
  dsimp only
  have ht : t < (periodicVList k).length := Finset.mem_range.mp ht_mem
  rw [periodicVList_get k t ht]
  have ht3 : t < 3 * k := by simpa [length_periodicVList] using ht
  rw [staticRootSet, Finset.mem_biUnion]
  refine ⟨t / 3, Finset.mem_range.mpr (by omega), ?_⟩
  unfold staticRootBlock
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · rw [h0]
    left
    apply Prod.ext
    · rfl
    · dsimp only; omega
  · rw [h1]
    right; right; right; left
    apply Prod.ext
    · rfl
    · dsimp only; omega
  · rw [h2]
    right; right; right; right
    apply Prod.ext
    · rfl
    · dsimp only; omega

private theorem queryPoints_periodicVList_succ_split_lt (k : ℕ) :
    (queryPoints (periodicVList (k + 1))).filter (fun p => p.2 < 3 * k) =
      queryPoints (periodicVList k) := by
  ext ⟨x, t⟩
  simp only [Finset.mem_filter, queryPoints, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, Finset.mem_range]
  constructor
  · rintro ⟨⟨t', ht', heq⟩, hlt⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have ht_k : t' < (periodicVList k).length := by simpa [length_periodicVList] using hlt
    refine ⟨t', ht_k, ?_⟩
    rw [periodicVList_get (k + 1) t' ht', periodicVList_get k t' ht_k]
  · rintro ⟨t', ht', heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hlt : t' < 3 * k := by simpa [length_periodicVList] using ht'
    have ht_succ : t' < (periodicVList (k + 1)).length := by
      rw [length_periodicVList]; omega
    refine ⟨⟨t', ht_succ, ?_⟩, hlt⟩
    rw [periodicVList_get (k + 1) t' ht_succ, periodicVList_get k t' ht']

private theorem shiftTime_strictMono (c : ℕ) : StrictMono (fun t : ℕ => t + c) :=
  fun _ _ h => Nat.add_lt_add_right h c

private theorem queryPoints_periodicVList_succ_split_ge (k : ℕ) :
    (queryPoints (periodicVList (k + 1))).filter (fun p => 3 * k ≤ p.2) =
      (queryPoints [0, 2, 1]).map
        (mapCoord id (fun t => t + 3 * k) strictMono_id (shiftTime_strictMono (3 * k))) := by
  ext ⟨x, t⟩
  simp only [Finset.mem_filter, Finset.mem_map, mapCoord, Function.Embedding.coeFn_mk, id_eq]
  constructor
  · rintro ⟨hp, hge⟩
    unfold queryPoints at hp
    rcases Finset.mem_image.mp hp with ⟨⟨t', ht'_mem⟩, _, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hx_eq, rfl⟩
    have ht' : t' < 3 * (k + 1) := by
      simpa [length_periodicVList] using Finset.mem_range.mp ht'_mem
    refine ⟨(x, t' - 3 * k), ?_, ?_⟩
    · unfold queryPoints
      rw [Finset.mem_image]
      have hrem : t' - 3 * k < ([0, 2, 1] : List ℕ).length := by simp; omega
      refine ⟨⟨t' - 3 * k, Finset.mem_range.mpr hrem⟩, Finset.mem_attach _ _, ?_⟩
      apply Prod.ext
      · dsimp only
        rw [← hx_eq, periodicVList_get (k + 1) t' (Finset.mem_range.mp ht'_mem)]
        by_cases hd0 : t' - 3 * k = 0
        · have hm : t' % 3 = 0 := by omega
          rw [hm]; simp only [hd0]; rfl
        · by_cases hd1 : t' - 3 * k = 1
          · have hm1 : t' % 3 = 1 := by omega
            rw [hm1]; simp only [hd1]; rfl
          · have hd2 : t' - 3 * k = 2 := by simp at hrem; omega
            have hm2 : t' % 3 = 2 := by omega
            rw [hm2]; simp only [hd2]; rfl
      · rfl
    · apply Prod.ext
      · rfl
      · dsimp only; omega
  · rintro ⟨⟨x₀, r⟩, hr_mem, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    refine ⟨?_, by omega⟩
    unfold queryPoints at hr_mem ⊢
    rcases Finset.mem_image.mp hr_mem with ⟨⟨r', hr'_mem⟩, _, hreq⟩
    simp only [Prod.mk.injEq] at hreq
    rcases hreq with ⟨rfl, rfl⟩
    have hr' : r' < 3 := by simpa using Finset.mem_range.mp hr'_mem
    have ht_succ : r' + 3 * k < (periodicVList (k + 1)).length := by
      rw [length_periodicVList]; omega
    refine Finset.mem_image.mpr ⟨⟨r' + 3 * k, Finset.mem_range.mpr ht_succ⟩,
      Finset.mem_attach _ _, ?_⟩
    apply Prod.ext
    · dsimp only
      rw [periodicVList_get (k + 1) (r' + 3 * k) ht_succ]
      match r' with
      | 0 =>
          have hm : (0 + 3 * k) % 3 = 0 := by omega
          rw [hm]; rfl
      | 1 =>
          have hm1 : (1 + 3 * k) % 3 = 1 := by omega
          rw [hm1]; rfl
      | 2 =>
          have hm2 : (2 + 3 * k) % 3 = 2 := by omega
          rw [hm2]; rfl
      | n + 3 => omega
    · rfl

/-- **Exact Infinite-Plane Optimal Cost of `periodicVList k`**: `geoOpt = 5k` for all `k`. -/
theorem geoOpt_periodicVList (k : ℕ) :
    geoOpt (queryPoints (periodicVList k)) = 5 * k := by
  apply le_antisymm
  · calc geoOpt (queryPoints (periodicVList k))
        ≤ (staticRootSet k).card :=
          geoOpt_le_card (queryPoints_periodicVList_subset_staticRootSet k)
            (isArborallySatisfied_staticRootSet k)
      _ = 5 * k := card_staticRootSet k
  · induction k with
    | zero => simp
    | succ k ih =>
        have hsplit := geoOpt_time_split (queryPoints (periodicVList (k + 1))) (3 * k)
        rw [queryPoints_periodicVList_succ_split_lt k,
            queryPoints_periodicVList_succ_split_ge k,
            geoOpt_mapCoord] at hsplit
        have hbase : geoOpt (queryPoints [0, 2, 1]) = 5 := s3_permutation_census.2.2.2.2.1.1
        omega

/-! ### Full-Row Barrier Invariant for `greedyCost (periodicVList k) = 6k` -/

private theorem greedyRow_after_barrier_step0 {S : Finset Point} {k : ℕ} (hk : 1 ≤ k)
    (hbnd : ∀ p ∈ S, p.1 ≤ 2 ∧ p.2 < 3 * k)
    (hbar0 : (0, 3 * k - 1) ∈ S) :
    greedyRow S 0 (3 * k) = {(0, 3 * k)} := by
  ext ⟨wx, wy⟩
  rw [mem_greedyRow_iff, Finset.mem_singleton]
  constructor
  · rintro (hw_eq | ⟨_, ⟨px, py⟩, hpS, _, hpvis⟩)
    · exact hw_eq
    · exfalso
      have hp_bnd := hbnd (px, py) hpS
      dsimp only at hp_bnd
      have hne0 : (0, 3 * k - 1) ≠ (px, py) :=
        fun heq => hpvis.1 (congrArg Prod.fst heq).symm
      apply hpvis.2 (0, 3 * k - 1) hbar0 hne0
      unfold InClosedBox; dsimp only; omega
  · intro hw_eq
    exact Or.inl hw_eq

private theorem greedyRow_after_barrier_step1 {S : Finset Point} {k : ℕ} (hk : 1 ≤ k)
    (hbnd : ∀ p ∈ S, p.1 ≤ 2 ∧ p.2 < 3 * k)
    (hbar2 : (2, 3 * k - 1) ∈ S) :
    greedyRow (S ∪ {(0, 3 * k)}) 2 (3 * k + 1) = {(0, 3 * k + 1), (2, 3 * k + 1)} := by
  let S₁ := S ∪ {(0, 3 * k)}
  ext ⟨wx, wy⟩
  rw [mem_greedyRow_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (hw_eq | ⟨hw2, ⟨px, py⟩, hpS₁, hp1, hpvis⟩)
    · exact Or.inr hw_eq
    · dsimp only at hw2 hp1
      rw [Finset.mem_union, Finset.mem_singleton] at hpS₁
      rcases hpS₁ with hpS | hp_eq
      · exfalso
        have hp_bnd := hbnd (px, py) hpS
        dsimp only at hp_bnd
        have hr_mem : (2, 3 * k - 1) ∈ S₁ := Finset.mem_union_left _ hbar2
        have hne : (2, 3 * k - 1) ≠ (px, py) :=
          fun heq => hpvis.1 (congrArg Prod.fst heq).symm
        apply hpvis.2 (2, 3 * k - 1) hr_mem hne
        unfold InClosedBox; dsimp only; omega
      · simp only [Prod.mk.injEq] at hp_eq
        left
        exact Prod.ext (hp1.symm.trans hp_eq.1) hw2
  · rintro (hw_eq | hw_eq)
    · simp only [Prod.mk.injEq] at hw_eq
      rcases hw_eq with ⟨rfl, rfl⟩
      right
      refine ⟨rfl, (0, 3 * k), Finset.mem_union_right _ (Finset.mem_singleton_self _), rfl, ?_⟩
      refine ⟨by dsimp only; omega, ?_⟩
      rintro ⟨rx, ry⟩ hrS₁ hrne hbox
      rw [Finset.mem_union, Finset.mem_singleton] at hrS₁
      rcases hrS₁ with hrS | hr_eq
      · have hb_r := hbnd (rx, ry) hrS
        unfold InClosedBox at hbox
        dsimp only at hb_r hbox
        omega
      · exact hrne hr_eq
    · exact Or.inl hw_eq

private theorem greedyRow_after_barrier_step2 {S : Finset Point} {k : ℕ}
    (hbnd : ∀ p ∈ S, p.1 ≤ 2 ∧ p.2 < 3 * k) :
    greedyRow (S ∪ {(0, 3 * k)} ∪ {(0, 3 * k + 1), (2, 3 * k + 1)}) 1 (3 * k + 2) =
      {(0, 3 * k + 2), (1, 3 * k + 2), (2, 3 * k + 2)} := by
  let S₂ := S ∪ {(0, 3 * k)} ∪ {(0, 3 * k + 1), (2, 3 * k + 1)}
  have hbnd₂ : ∀ p ∈ S₂, p.1 ≤ 2 ∧ p.2 ≤ 3 * k + 1 := by
    rintro ⟨px, py⟩ hp
    simp only [S₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with (hpS | hp_eq) | (hp_eq | hp_eq)
    · have := hbnd (px, py) hpS; omega
    all_goals simp only [Prod.mk.injEq] at hp_eq; omega
  ext ⟨wx, wy⟩
  rw [mem_greedyRow_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (hw_eq | ⟨hw2, p, hpS₂, hp1, _⟩)
    · exact Or.inr (Or.inl hw_eq)
    · have hp_b := hbnd₂ p hpS₂
      have hcases : wx = 0 ∨ wx = 1 ∨ wx = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · left; exact Prod.ext h0 hw2
      · right; left; exact Prod.ext h1 hw2
      · right; right; exact Prod.ext h2 hw2
  · rintro (hw_eq | hw_eq | hw_eq)
    · simp only [Prod.mk.injEq] at hw_eq
      rcases hw_eq with ⟨rfl, rfl⟩
      right
      refine ⟨rfl, (0, 3 * k + 1), ?_, rfl, ⟨by dsimp only; omega, ?_⟩⟩
      · simp
      · rintro ⟨rx, ry⟩ hrS₂ hrne hbox
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hrS₂
        unfold InClosedBox at hbox
        dsimp only at hbox
        rcases hrS₂ with (hrS | hr_eq) | (hr_eq | hr_eq)
        · have hb_r := hbnd (rx, ry) hrS; dsimp only at hb_r; omega
        · simp only [Prod.mk.injEq] at hr_eq; omega
        · exact hrne hr_eq
        · simp only [Prod.mk.injEq] at hr_eq; omega
    · exact Or.inl hw_eq
    · simp only [Prod.mk.injEq] at hw_eq
      rcases hw_eq with ⟨rfl, rfl⟩
      right
      refine ⟨rfl, (2, 3 * k + 1), ?_, rfl, ⟨by dsimp only; omega, ?_⟩⟩
      · simp
      · rintro ⟨rx, ry⟩ hrS₂ hrne hbox
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hrS₂
        unfold InClosedBox at hbox
        dsimp only at hbox
        rcases hrS₂ with (hrS | hr_eq) | (hr_eq | hr_eq)
        · have hb_r := hbnd (rx, ry) hrS; dsimp only at hb_r; omega
        · simp only [Prod.mk.injEq] at hr_eq; omega
        · simp only [Prod.mk.injEq] at hr_eq; omega
        · exact hrne hr_eq

private theorem greedyPrefix_append_left (xs ys : List ℕ) :
    ∀ t : ℕ, t ≤ xs.length → greedyPrefix (xs ++ ys) t = greedyPrefix xs t
  | 0, _ => rfl
  | t + 1, hle => by
      have ht : t < xs.length := by omega
      have ht_app : t < (xs ++ ys).length := by simp; omega
      simp only [greedyPrefix, ht, ht_app, ↓reduceDIte,
        greedyPrefix_append_left xs ys t (by omega), List.getElem_append_left ht]

private theorem greedyExec_periodicVList_invariant :
    ∀ k : ℕ, 1 ≤ k →
      let S := greedyExec (periodicVList k)
      S.card = 6 * k ∧
      (∀ p ∈ S, p.1 ≤ 2 ∧ p.2 < 3 * k) ∧
      (0, 3 * k - 1) ∈ S ∧ (1, 3 * k - 1) ∈ S ∧ (2, 3 * k - 1) ∈ S
  | 0, hk => by omega
  | 1, _ => by
      change (greedyExec [0, 2, 1]).card = 6 ∧
        (∀ p ∈ greedyExec [0, 2, 1], p.1 ≤ 2 ∧ p.2 < 3) ∧
        (0, 2) ∈ greedyExec [0, 2, 1] ∧
        (1, 2) ∈ greedyExec [0, 2, 1] ∧
        (2, 2) ∈ greedyExec [0, 2, 1]
      decide
  | k + 2, _ => by
      let m := k + 1
      have hm : 1 ≤ m := by dsimp [m]; omega
      obtain ⟨hcard_m, hbnd_m, hbar0, _, hbar2⟩ := greedyExec_periodicVList_invariant m hm
      let xs := periodicVList (m + 1)
      have hlen_m : (periodicVList m).length = 3 * m := length_periodicVList m
      have hlen_xs : xs.length = 3 * m + 3 := by
        change (periodicVList (m + 1)).length = 3 * m + 3
        rw [length_periodicVList]; omega
      have hpref0 : greedyPrefix xs (3 * m) = greedyExec (periodicVList m) := by
        change greedyPrefix (periodicVList m ++ [0, 2, 1]) (3 * m) =
          greedyPrefix (periodicVList m) (periodicVList m).length
        rw [greedyPrefix_append_left _ _ (3 * m) (by omega), hlen_m]
      let S := greedyExec (periodicVList m)
      have hlt0 : 3 * m < xs.length := by omega
      have hlt1 : 3 * m + 1 < xs.length := by omega
      have hlt2 : 3 * m + 2 < xs.length := by omega
      have hget0 : xs[3 * m]'hlt0 = 0 := by
        have := periodicVList_get (m + 1) (3 * m) hlt0
        have hm0 : (3 * m) % 3 = 0 := by omega
        simpa [xs, hm0] using this
      have hget1 : xs[3 * m + 1]'hlt1 = 2 := by
        have := periodicVList_get (m + 1) (3 * m + 1) hlt1
        have hm0 : (3 * m + 1) % 3 ≠ 0 := by omega
        have hm1 : (3 * m + 1) % 3 = 1 := by omega
        simpa [xs, hm0, hm1] using this
      have hget2 : xs[3 * m + 2]'hlt2 = 1 := by
        have := periodicVList_get (m + 1) (3 * m + 2) hlt2
        have hm0 : (3 * m + 2) % 3 ≠ 0 := by omega
        have hm1 : (3 * m + 2) % 3 ≠ 1 := by omega
        simpa [xs, hm0, hm1] using this
      have hpref1 : greedyPrefix xs (3 * m + 1) = S ∪ {(0, 3 * m)} := by
        rw [greedyPrefix_succ_of_lt hlt0, hpref0, hget0,
            greedyRow_after_barrier_step0 hm hbnd_m hbar0]
      have hpref2 : greedyPrefix xs (3 * m + 2) =
          S ∪ {(0, 3 * m)} ∪ {(0, 3 * m + 1), (2, 3 * m + 1)} := by
        change greedyPrefix xs ((3 * m + 1) + 1) = _
        rw [greedyPrefix_succ_of_lt hlt1, hpref1, hget1,
            greedyRow_after_barrier_step1 hm hbnd_m hbar2]
      have hpref3 : greedyExec xs =
          S ∪ {(0, 3 * m)} ∪ {(0, 3 * m + 1), (2, 3 * m + 1)} ∪
            {(0, 3 * m + 2), (1, 3 * m + 2), (2, 3 * m + 2)} := by
        unfold greedyExec
        rw [hlen_xs]
        change greedyPrefix xs ((3 * m + 2) + 1) = _
        rw [greedyPrefix_succ_of_lt hlt2, hpref2, hget2,
            greedyRow_after_barrier_step2 hbnd_m]
      have hd1 : Disjoint S {(0, 3 * m)} := by
        rw [Finset.disjoint_singleton_right]
        intro hc; have := hbnd_m _ hc; dsimp only at this; omega
      have hd2 : Disjoint (S ∪ {(0, 3 * m)}) {(0, 3 * m + 1), (2, 3 * m + 1)} := by
        rw [Finset.disjoint_left]
        rintro ⟨px, py⟩ hp₁ hp₂
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert] at hp₁ hp₂
        rcases hp₁ with hpS | hp_eq <;> rcases hp₂ with hq_eq | hq_eq
        · have := hbnd_m _ hpS; simp only [Prod.mk.injEq] at hq_eq; dsimp only at this; omega
        · have := hbnd_m _ hpS; simp only [Prod.mk.injEq] at hq_eq; dsimp only at this; omega
        · simp only [Prod.mk.injEq] at hp_eq hq_eq; omega
        · simp only [Prod.mk.injEq] at hp_eq hq_eq; omega
      have hd3 : Disjoint (S ∪ {(0, 3 * m)} ∪ {(0, 3 * m + 1), (2, 3 * m + 1)})
          {(0, 3 * m + 2), (1, 3 * m + 2), (2, 3 * m + 2)} := by
        rw [Finset.disjoint_left]
        rintro ⟨px, py⟩ hp₁ hp₂
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
        rcases hp₁ with (hpS | hp_eq) | (hp_eq | hp_eq) <;> rcases hp₂ with hq_eq | hq_eq | hq_eq
        all_goals
          first
          | (have := hbnd_m _ hpS; simp only [Prod.mk.injEq] at hq_eq; dsimp only at this; omega)
          | (simp only [Prod.mk.injEq] at hp_eq hq_eq; omega)
      have hc_pair : ({(0, 3 * m + 1), (2, 3 * m + 1)} : Finset Point).card = 2 := by
        rw [Finset.card_pair]
        intro h; simp only [Prod.mk.injEq] at h; omega
      have hc_triple :
          ({(0, 3 * m + 2), (1, 3 * m + 2), (2, 3 * m + 2)} : Finset Point).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp)]
        rw [Finset.card_pair]
        intro h; simp only [Prod.mk.injEq] at h; omega
      have hcard_xs : (greedyExec xs).card = 6 * (m + 1) := by
        rw [hpref3, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
            Finset.card_union_of_disjoint hd1, hcard_m, Finset.card_singleton,
            hc_pair, hc_triple]
        omega
      have htop : 3 * (k + 2) - 1 = 3 * m + 2 := by dsimp [m]; omega
      refine ⟨hcard_xs, ?_, ?_, ?_, ?_⟩
      · rintro ⟨px, py⟩ hp
        rw [hpref3] at hp
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with ((hpS | hp_eq) | (hp_eq | hp_eq)) | (hp_eq | hp_eq | hp_eq)
        · have := hbnd_m (px, py) hpS; dsimp [m] at this ⊢; omega
        all_goals simp only [Prod.mk.injEq] at hp_eq; dsimp [m] at hp_eq ⊢; omega
      · change (0, 3 * (k + 2) - 1) ∈ greedyExec xs
        rw [htop, hpref3]; simp
      · change (1, 3 * (k + 2) - 1) ∈ greedyExec xs
        rw [htop, hpref3]; simp
      · change (2, 3 * (k + 2) - 1) ∈ greedyExec xs
        rw [htop, hpref3]; simp

/-- **Exact Greedy Cost of `periodicVList k`**: `greedyCost (periodicVList k) = 6k` for all `k`. -/
theorem greedyCost_periodicVList (k : ℕ) :
    greedyCost (periodicVList k) = 6 * k := by
  cases k with
  | zero => rfl
  | succ k => exact (greedyExec_periodicVList_invariant (k + 1) (by omega)).1

/-- **Main Periodic Separation Theorem**: For every `k ≥ 1`, `periodicVList k` has `3k`
requests, exact infinite-plane optimal cost `5k`, and online Geometric Greedy cost `6k`
(an unbounded additive gap of `k` and exact `6/5` multiplicative ratio). -/
theorem periodicV_exact_separation {k : ℕ} (hk : 1 ≤ k) :
    (periodicVList k).length = 3 * k ∧
    geoOpt (queryPoints (periodicVList k)) = 5 * k ∧
    greedyCost (periodicVList k) = 6 * k ∧
    greedyCost (periodicVList k) - geoOpt (queryPoints (periodicVList k)) = k ∧
    5 * greedyCost (periodicVList k) = 6 * geoOpt (queryPoints (periodicVList k)) := by
  refine ⟨length_periodicVList k, geoOpt_periodicVList k, greedyCost_periodicVList k, ?_, ?_⟩ <;>
    rw [geoOpt_periodicVList, greedyCost_periodicVList] <;> omega

end Essay
