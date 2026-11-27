module

public import Essay.ArboralBasic

@[expose] public section

/-!
# Steiner-Free Coordinate Collapse and Computability of Unconstrained `geoOpt`

This module proves that Steiner keys and Steiner timestamps outside `activeGrid X` can
never reduce the cardinality of an arborally satisfied superset, yielding constructive
computability (`computableGeoOpt`) of the infinite-plane optimum `geoOpt`.
-/

namespace Essay

/-- Map column `x₀` to `x₁` while leaving all other columns and all timestamps unchanged. -/
def collapsePt (x₀ x₁ : ℕ) (p : Point) : Point :=
  (if p.1 = x₀ then x₁ else p.1, p.2)

/-- Collapse column `x₀` into `x₁` across a finite point set `S`. -/
def collapseCol (x₀ x₁ : ℕ) (S : Finset Point) : Finset Point :=
  S.image (collapsePt x₀ x₁)

theorem card_collapseCol_le (x₀ x₁ : ℕ) (S : Finset Point) :
    (collapseCol x₀ x₁ S).card ≤ S.card :=
  Finset.card_image_le

theorem subset_collapseCol_of_not_mem_fst {x₀ : ℕ} (x₁ : ℕ) {X S : Finset Point}
    (hsub : X ⊆ S) (hx₀ : x₀ ∉ X.image Prod.fst) :
    X ⊆ collapseCol x₀ x₁ S := by
  intro ⟨px, py⟩ hp
  have hpS : (px, py) ∈ S := hsub hp
  have hne : px ≠ x₀ := by
    intro heq
    apply hx₀
    rw [← heq]
    exact Finset.mem_image_of_mem Prod.fst hp
  refine Finset.mem_image.mpr ⟨(px, py), hpS, ?_⟩
  simp [collapsePt, hne]

theorem snd_mem_of_mem_collapseCol {x₀ x₁ : ℕ} {S : Finset Point} {p' : Point}
    (hp' : p' ∈ collapseCol x₀ x₁ S) :
    p'.2 ∈ S.image Prod.snd := by
  rcases Finset.mem_image.mp hp' with ⟨p, hpS, rfl⟩
  change p.2 ∈ S.image Prod.snd
  exact Finset.mem_image_of_mem Prod.snd hpS

theorem fst_collapseCol_subset_erase {x₀ x₁ : ℕ} {S : Finset Point}
    (hne : x₀ ≠ x₁) (hx₁ : x₁ ∈ S.image Prod.fst) :
    (collapseCol x₀ x₁ S).image Prod.fst ⊆ (S.image Prod.fst).erase x₀ := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨p', hp', rfl⟩
  rcases Finset.mem_image.mp hp' with ⟨p, hpS, rfl⟩
  simp only [collapsePt]
  by_cases hp0 : p.1 = x₀
  · simp only [hp0, ↓reduceIte]
    exact Finset.mem_erase.mpr ⟨hne.symm, hx₁⟩
  · simp only [hp0, ↓reduceIte]
    exact Finset.mem_erase.mpr ⟨hp0, Finset.mem_image_of_mem Prod.fst hpS⟩

private theorem unique_preimage_collapsePt {x₀ x₁ : ℕ} {S : Finset Point} {u : Point}
    (hu_not1 : u.1 ≠ x₁) (hu_mem : u ∈ collapseCol x₀ x₁ S) :
    u ∈ S ∧ u.1 ≠ x₀ ∧ ∀ r ∈ S, collapsePt x₀ x₁ r = u → r = u := by
  rcases u with ⟨ux, uy⟩
  dsimp only at hu_not1 ⊢
  rcases Finset.mem_image.mp hu_mem with ⟨⟨px, py⟩, hpS, hpu⟩
  simp only [collapsePt, Prod.mk.injEq] at hpu
  have hp0 : px ≠ x₀ := by
    intro h0
    simp only [h0, ↓reduceIte] at hpu
    exact hu_not1 hpu.1.symm
  simp only [hp0, ↓reduceIte] at hpu
  rcases hpu with ⟨rfl, rfl⟩
  refine ⟨hpS, hp0, ?_⟩
  rintro ⟨rx, ry⟩ _ hru
  simp only [collapsePt, Prod.mk.injEq] at hru
  have hr0 : rx ≠ x₀ := by
    intro h0
    simp only [h0, ↓reduceIte] at hru
    exact hu_not1 hru.1.symm
  simp only [hr0, ↓reduceIte] at hru
  exact Prod.ext hru.1 hru.2

private theorem collapseCol_case_x1_left {x₀ x₁ : ℕ} {S : Finset Point}
    (hAS : IsArborallySatisfied S) (_hne : x₀ ≠ x₁)
    (hgap : ∀ s ∈ S, ¬ (min x₀ x₁ < s.1 ∧ s.1 < max x₀ x₁))
    {p' q' : Point} (hp' : p' ∈ collapseCol x₀ x₁ S) (hq' : q' ∈ collapseCol x₀ x₁ S)
    (hp1 : p'.1 = x₁) (hpq' : StrictlyUnaligned p' q') :
    ∃ r' ∈ collapseCol x₀ x₁ S, r' ≠ p' ∧ r' ≠ q' ∧ InClosedBox r' p' q' := by
  rcases p' with ⟨px, py⟩
  rcases q' with ⟨qx, qy⟩
  dsimp only at hp1
  subst px
  have hq_not1 : qx ≠ x₁ := hpq'.1.symm
  have hpy_ne_qy : py ≠ qy := hpq'.2
  obtain ⟨hqS, hq_not0, hq_uniq⟩ := unique_preimage_collapsePt hq_not1 hq'
  have hq_gap : ¬ (min x₀ x₁ < qx ∧ qx < max x₀ x₁) := hgap (qx, qy) hqS
  have hp_pre : (x₀, py) ∈ S ∨ (x₁, py) ∈ S := by
    rcases Finset.mem_image.mp hp' with ⟨⟨p0x, p0y⟩, hp0S, hp0eq⟩
    simp only [collapsePt, Prod.mk.injEq] at hp0eq
    rcases hp0eq with ⟨hp0x_eq, rfl⟩
    by_cases h0 : p0x = x₀
    · subst p0x; exact Or.inl hp0S
    · simp only [h0, ↓reduceIte] at hp0x_eq; subst p0x; exact Or.inr hp0S
  have hp_minmax : (min x₀ x₁, py) ∈ S ∨ (max x₀ x₁, py) ∈ S := by
    rcases le_total x₀ x₁ with hle | hle
    · simpa [min_eq_left hle, max_eq_right hle] using hp_pre
    · simpa [min_eq_right hle, max_eq_left hle, or_comm] using hp_pre
  have hq_side : qx < min x₀ x₁ ∨ max x₀ x₁ < qx := by omega
  rcases hq_side with hq_lt | hq_gt
  · -- Subcase B1: qx < min x₀ x₁
    by_cases hminS : (min x₀ x₁, py) ∈ S
    · have hun : StrictlyUnaligned (min x₀ x₁, py) (qx, qy) := ⟨by omega, hpy_ne_qy⟩
      obtain ⟨⟨rx, ry⟩, hrS, hrp, hrq, hbox⟩ := hAS (min x₀ x₁, py) hminS (qx, qy) hqS hun
      unfold InClosedBox at hbox
      dsimp only at hbox
      refine ⟨collapsePt x₀ x₁ (rx, ry), Finset.mem_image_of_mem _ hrS, ?_, ?_, ?_⟩
      · intro heq
        simp only [collapsePt, Prod.mk.injEq] at heq
        apply hrp
        apply Prod.ext
        · by_cases hr0 : rx = x₀ <;> simp [hr0] at heq <;> omega
        · exact heq.2
      · intro heq
        exact hrq (hq_uniq (rx, ry) hrS heq)
      · unfold InClosedBox
        simp only [collapsePt]
        by_cases hr0 : rx = x₀ <;> simp [hr0] <;> omega
    · have hmaxS : (max x₀ x₁, py) ∈ S := hp_minmax.resolve_left hminS
      have hun : StrictlyUnaligned (max x₀ x₁, py) (qx, qy) := ⟨by omega, hpy_ne_qy⟩
      obtain ⟨⟨rx, ry⟩, hrS, hrp, hrq, hbox⟩ := hAS (max x₀ x₁, py) hmaxS (qx, qy) hqS hun
      have hr_gap : ¬ (min x₀ x₁ < rx ∧ rx < max x₀ x₁) := hgap (rx, ry) hrS
      unfold InClosedBox at hbox
      dsimp only at hbox
      refine ⟨collapsePt x₀ x₁ (rx, ry), Finset.mem_image_of_mem _ hrS, ?_, ?_, ?_⟩
      · intro heq
        simp only [collapsePt, Prod.mk.injEq] at heq
        rcases heq with ⟨hrx_eq, rfl⟩
        have hrx_in : rx = x₀ ∨ rx = x₁ := by
          by_cases hr0 : rx = x₀
          · exact Or.inl hr0
          · simp only [hr0, ↓reduceIte] at hrx_eq; exact Or.inr hrx_eq
        have hrmax : rx = max x₀ x₁ := by
          by_contra hnotmax
          have hrmin : rx = min x₀ x₁ := by omega
          exact hminS (hrmin ▸ hrS)
        exact hrp (Prod.ext hrmax rfl)
      · intro heq
        exact hrq (hq_uniq (rx, ry) hrS heq)
      · unfold InClosedBox
        simp only [collapsePt]
        by_cases hr0 : rx = x₀ <;> simp [hr0] <;> omega
  · -- Subcase B2: max x₀ x₁ < qx
    by_cases hmaxS : (max x₀ x₁, py) ∈ S
    · have hun : StrictlyUnaligned (max x₀ x₁, py) (qx, qy) := ⟨by omega, hpy_ne_qy⟩
      obtain ⟨⟨rx, ry⟩, hrS, hrp, hrq, hbox⟩ := hAS (max x₀ x₁, py) hmaxS (qx, qy) hqS hun
      unfold InClosedBox at hbox
      dsimp only at hbox
      refine ⟨collapsePt x₀ x₁ (rx, ry), Finset.mem_image_of_mem _ hrS, ?_, ?_, ?_⟩
      · intro heq
        simp only [collapsePt, Prod.mk.injEq] at heq
        apply hrp
        apply Prod.ext
        · by_cases hr0 : rx = x₀ <;> simp [hr0] at heq <;> omega
        · exact heq.2
      · intro heq
        exact hrq (hq_uniq (rx, ry) hrS heq)
      · unfold InClosedBox
        simp only [collapsePt]
        by_cases hr0 : rx = x₀ <;> simp [hr0] <;> omega
    · have hminS : (min x₀ x₁, py) ∈ S := hp_minmax.resolve_right hmaxS
      have hun : StrictlyUnaligned (min x₀ x₁, py) (qx, qy) := ⟨by omega, hpy_ne_qy⟩
      obtain ⟨⟨rx, ry⟩, hrS, hrp, hrq, hbox⟩ := hAS (min x₀ x₁, py) hminS (qx, qy) hqS hun
      have hr_gap : ¬ (min x₀ x₁ < rx ∧ rx < max x₀ x₁) := hgap (rx, ry) hrS
      unfold InClosedBox at hbox
      dsimp only at hbox
      refine ⟨collapsePt x₀ x₁ (rx, ry), Finset.mem_image_of_mem _ hrS, ?_, ?_, ?_⟩
      · intro heq
        simp only [collapsePt, Prod.mk.injEq] at heq
        rcases heq with ⟨hrx_eq, rfl⟩
        have hrx_in : rx = x₀ ∨ rx = x₁ := by
          by_cases hr0 : rx = x₀
          · exact Or.inl hr0
          · simp only [hr0, ↓reduceIte] at hrx_eq; exact Or.inr hrx_eq
        have hrmin : rx = min x₀ x₁ := by
          by_contra hnotmin
          have hrmax : rx = max x₀ x₁ := by omega
          exact hmaxS (hrmax ▸ hrS)
        exact hrp (Prod.ext hrmin rfl)
      · intro heq
        exact hrq (hq_uniq (rx, ry) hrS heq)
      · unfold InClosedBox
        simp only [collapsePt]
        by_cases hr0 : rx = x₀ <;> simp [hr0] <;> omega

/-- **Single-Column Collapse Theorem**: If `x₀ ≠ x₁` and `S` has no point strictly between
columns `x₀` and `x₁`, collapsing column `x₀` into `x₁` preserves `IsArborallySatisfied`. -/
theorem IsArborallySatisfied.collapseCol {x₀ x₁ : ℕ} {S : Finset Point}
    (hAS : IsArborallySatisfied S) (hne : x₀ ≠ x₁)
    (hgap : ∀ s ∈ S, ¬ (min x₀ x₁ < s.1 ∧ s.1 < max x₀ x₁)) :
    IsArborallySatisfied (Essay.collapseCol x₀ x₁ S) := by
  intro p' hp' q' hq' hpq'
  by_cases hp1 : p'.1 = x₁
  · exact collapseCol_case_x1_left hAS hne hgap hp' hq' hp1 hpq'
  · by_cases hq1 : q'.1 = x₁
    · obtain ⟨r', hr', hrq', hrp', hbox'⟩ :=
        collapseCol_case_x1_left hAS hne hgap hq' hp' hq1 hpq'.symm
      exact ⟨r', hr', hrp', hrq', (inClosedBox_comm r' p' q').mpr hbox'⟩
    · rcases p' with ⟨px, py⟩
      rcases q' with ⟨qx, qy⟩
      obtain ⟨hpS, hp_not0, hp_uniq⟩ := unique_preimage_collapsePt hp1 hp'
      obtain ⟨hqS, hq_not0, hq_uniq⟩ := unique_preimage_collapsePt hq1 hq'
      dsimp only at hp1 hq1 hp_not0 hq_not0
      have hp_gap : ¬ (min x₀ x₁ < px ∧ px < max x₀ x₁) := hgap (px, py) hpS
      have hq_gap : ¬ (min x₀ x₁ < qx ∧ qx < max x₀ x₁) := hgap (qx, qy) hqS
      obtain ⟨⟨rx, ry⟩, hrS, hrp, hrq, hbox⟩ := hAS (px, py) hpS (qx, qy) hqS hpq'
      unfold InClosedBox at hbox
      dsimp only at hbox
      refine ⟨collapsePt x₀ x₁ (rx, ry), Finset.mem_image_of_mem _ hrS, ?_, ?_, ?_⟩
      · intro heq; exact hrp (hp_uniq (rx, ry) hrS heq)
      · intro heq; exact hrq (hq_uniq (rx, ry) hrS heq)
      · unfold InClosedBox
        simp only [collapsePt]
        by_cases hr0 : rx = x₀ <;> simp [hr0] <;> omega

/-- Inductively collapse all columns of `S` outside `X.image Prod.fst` while preserving
`X ⊆ S₁`, `IsArborallySatisfied S₁`, `S₁.card ≤ S.card`, and timestamps. -/
theorem collapse_cols_to_active :
    ∀ k : ℕ, ∀ {X S : Finset Point},
      X.Nonempty → X ⊆ S → IsArborallySatisfied S →
      (S.image Prod.fst \ X.image Prod.fst).card = k →
      ∃ S₁ : Finset Point,
        X ⊆ S₁ ∧ IsArborallySatisfied S₁ ∧ S₁.card ≤ S.card ∧
        S₁.image Prod.fst ⊆ X.image Prod.fst ∧
        S₁.image Prod.snd ⊆ S.image Prod.snd
  | 0, X, S, _, hsub, hAS, hk => by
      refine ⟨S, hsub, hAS, le_rfl, ?_, Finset.Subset.refl _⟩
      have hempty : S.image Prod.fst \ X.image Prod.fst = ∅ := Finset.card_eq_zero.mp hk
      exact Finset.sdiff_eq_empty_iff_subset.mp hempty
  | k + 1, X, S, hX, hsub, hAS, hk => by
      let A := X.image Prod.fst
      let K := S.image Prod.fst
      have hdiff_pos : 0 < (K \ A).card := by dsimp [K, A]; omega
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hdiff_pos
      obtain ⟨hx₀K, hx₀notA⟩ := Finset.mem_sdiff.mp hx₀
      have hex_x₁ :
          ∃ x₁ ∈ K, x₀ ≠ x₁ ∧ ∀ s ∈ S, ¬ (min x₀ x₁ < s.1 ∧ s.1 < max x₀ x₁) := by
        by_cases hgt : (K.filter (fun z => x₀ < z)).Nonempty
        · let x₁ := (K.filter (fun z => x₀ < z)).min' hgt
          have hx₁_mem := Finset.min'_mem (K.filter (fun z => x₀ < z)) hgt
          rw [Finset.mem_filter] at hx₁_mem
          refine ⟨x₁, hx₁_mem.1, by omega, ?_⟩
          intro s hsS hbet
          have hsK : s.1 ∈ K := Finset.mem_image_of_mem Prod.fst hsS
          have hs_gt : x₀ < s.1 := by omega
          have hmin_le : x₁ ≤ s.1 :=
            Finset.min'_le _ s.1 (Finset.mem_filter.mpr ⟨hsK, hs_gt⟩)
          omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hgt
          obtain ⟨qX, hqX⟩ := hX
          have hqA : qX.1 ∈ A := Finset.mem_image_of_mem Prod.fst hqX
          have hqK : qX.1 ∈ K := Finset.mem_image_of_mem Prod.fst (hsub hqX)
          have hq_ne : qX.1 ≠ x₀ := fun heq => hx₀notA (heq ▸ hqA)
          have hq_not_gt : ¬ (x₀ < qX.1) := by
            intro hlt
            have hmem : qX.1 ∈ K.filter (fun z => x₀ < z) := Finset.mem_filter.mpr ⟨hqK, hlt⟩
            rw [hgt] at hmem
            simp at hmem
          have hlt_nonempty : (K.filter (fun z => z < x₀)).Nonempty :=
            ⟨qX.1, Finset.mem_filter.mpr ⟨hqK, by omega⟩⟩
          let x₁ := (K.filter (fun z => z < x₀)).max' hlt_nonempty
          have hx₁_mem := Finset.max'_mem (K.filter (fun z => z < x₀)) hlt_nonempty
          rw [Finset.mem_filter] at hx₁_mem
          refine ⟨x₁, hx₁_mem.1, by omega, ?_⟩
          intro s hsS hbet
          have hsK : s.1 ∈ K := Finset.mem_image_of_mem Prod.fst hsS
          have hs_lt : s.1 < x₀ := by omega
          have hle_max : s.1 ≤ x₁ :=
            Finset.le_max' _ s.1 (Finset.mem_filter.mpr ⟨hsK, hs_lt⟩)
          omega
      obtain ⟨x₁, hx₁K, hne, hgap⟩ := hex_x₁
      let S' := collapseCol x₀ x₁ S
      have hsub' : X ⊆ S' := subset_collapseCol_of_not_mem_fst x₁ hsub hx₀notA
      have hAS' : IsArborallySatisfied S' := hAS.collapseCol hne hgap
      have hcard' : S'.card ≤ S.card := card_collapseCol_le x₀ x₁ S
      have hfst_sub : S'.image Prod.fst ⊆ K.erase x₀ := fst_collapseCol_subset_erase hne hx₁K
      have hsnd_sub : S'.image Prod.snd ⊆ S.image Prod.snd := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨p', hp', rfl⟩
        exact snd_mem_of_mem_collapseCol hp'
      have hsdiff_sub : S'.image Prod.fst \ A ⊆ (K \ A).erase x₀ := by
        intro z hz
        rw [Finset.mem_sdiff] at hz
        have hz_er : z ∈ K.erase x₀ := hfst_sub hz.1
        rw [Finset.mem_erase] at hz_er ⊢
        exact ⟨hz_er.1, Finset.mem_sdiff.mpr ⟨hz_er.2, hz.2⟩⟩
      have hcard_er : ((K \ A).erase x₀).card = k := by
        have := Finset.card_erase_of_mem hx₀
        dsimp [K, A] at this hk ⊢
        omega
      have hsdiff_eq : S'.image Prod.fst \ A = (K \ A).erase x₀ := by
        apply Finset.Subset.antisymm hsdiff_sub
        intro z hz
        rw [Finset.mem_erase] at hz
        obtain ⟨hz_ne0, hz_sdiff⟩ := hz
        obtain ⟨hzK, hznotA⟩ := Finset.mem_sdiff.mp hz_sdiff
        rcases Finset.mem_image.mp hzK with ⟨⟨px, py⟩, hpS, rfl⟩
        have hp' : (px, py) ∈ S' := by
          refine Finset.mem_image.mpr ⟨(px, py), hpS, ?_⟩
          simp [collapsePt, hz_ne0]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem Prod.fst hp', hznotA⟩
      have hk' : (S'.image Prod.fst \ X.image Prod.fst).card = k := by
        change (S'.image Prod.fst \ A).card = k
        rw [hsdiff_eq, hcard_er]
      obtain ⟨S₁, hsub₁, hAS₁, hcard₁, hfst₁, hsnd₁⟩ :=
        collapse_cols_to_active k hX hsub' hAS' hk'
      exact ⟨S₁, hsub₁, hAS₁, hcard₁.trans hcard', hfst₁, hsnd₁.trans hsnd_sub⟩

private theorem swapSet_image_fst (X : Finset Point) :
    (swapSet X).image Prod.fst = X.image Prod.snd := by
  ext y
  simp [swapSet]

private theorem swapSet_image_snd (X : Finset Point) :
    (swapSet X).image Prod.snd = X.image Prod.fst := by
  ext x
  simp [swapSet]

/-- **Steiner-Free Grid Localization Theorem**: Every arborally satisfied superset `S ⊇ X`
in `ℕ × ℕ` admits an arborally satisfied counterpart `S* ⊆ activeGrid X` with `|S*| ≤ |S|`. -/
theorem collapse_to_activeGrid {X S : Finset Point}
    (hsub : X ⊆ S) (hAS : IsArborallySatisfied S) :
    ∃ S_star : Finset Point,
      X ⊆ S_star ∧ S_star ⊆ activeGrid X ∧
        IsArborallySatisfied S_star ∧ S_star.card ≤ S.card := by
  by_cases hX : X.Nonempty
  · obtain ⟨S₁, hsub₁, hAS₁, hcard₁, hfst₁, _⟩ :=
      collapse_cols_to_active _ hX hsub hAS rfl
    have hX_swap : (swapSet X).Nonempty := by
      rcases hX with ⟨p, hp⟩
      exact ⟨p.swap, by simp [hp]⟩
    obtain ⟨S₂, hsub₂, hAS₂, hcard₂, hfst₂, hsnd₂⟩ :=
      collapse_cols_to_active _ hX_swap (swapSet_mono hsub₁) hAS₁.swap rfl
    refine ⟨swapSet S₂, ?_, ?_, hAS₂.swap, ?_⟩
    · have := swapSet_mono hsub₂
      simpa using this
    · intro p hp
      rw [activeGrid, Finset.mem_product]
      have hp_swap : p.swap ∈ S₂ := by simpa using hp
      have hp1 : p.swap.1 ∈ (swapSet X).image Prod.fst :=
        hfst₂ (Finset.mem_image_of_mem Prod.fst hp_swap)
      have hp2 : p.swap.2 ∈ (swapSet S₁).image Prod.snd :=
        hsnd₂ (Finset.mem_image_of_mem Prod.snd hp_swap)
      rw [swapSet_image_fst] at hp1
      rw [swapSet_image_snd] at hp2
      exact ⟨hfst₁ hp2, hp1⟩
    · simp only [card_swapSet] at hcard₂ ⊢
      exact hcard₂.trans hcard₁
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    subst hX
    exact ⟨∅, Finset.empty_subset _, Finset.empty_subset _,
      isArborallySatisfied_empty, Nat.zero_le _⟩

/-- Every finite point set `X` achieves `geoOpt X` inside `activeGrid X`. -/
theorem exists_activeGrid_arboral_opt (X : Finset Point) :
    ∃ S : Finset Point,
      X ⊆ S ∧ S ⊆ activeGrid X ∧ IsArborallySatisfied S ∧ S.card = geoOpt X := by
  rcases geoOpt_spec X with ⟨S₀, hsub₀, hAS₀, hcard₀⟩
  obtain ⟨S, hsub, hgrid, hAS, hle⟩ := collapse_to_activeGrid hsub₀ hAS₀
  have hge : geoOpt X ≤ S.card := geoOpt_le_card hsub hAS
  exact ⟨S, hsub, hgrid, hAS, by omega⟩

/-- The nonempty finite family of arborally satisfied supersets of `X` inside `activeGrid X`. -/
def validGridSupersets (X : Finset Point) : Finset (Finset Point) :=
  (activeGrid X).powerset.filter (fun S => X ⊆ S ∧ IsArborallySatisfied S)

theorem activeGrid_mem_validGridSupersets (X : Finset Point) :
    activeGrid X ∈ validGridSupersets X := by
  rw [validGridSupersets, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨Finset.Subset.refl _, subset_activeGrid X, isArborallySatisfied_activeGrid X⟩

theorem validGridSupersets_nonempty (X : Finset Point) :
    (validGridSupersets X).Nonempty :=
  ⟨activeGrid X, activeGrid_mem_validGridSupersets X⟩

/-- **Executable Exact Geometric BST Solver (`computableGeoOpt`)**. -/
def computableGeoOpt (X : Finset Point) : ℕ :=
  ((validGridSupersets X).image Finset.card).min'
    ((validGridSupersets_nonempty X).image Finset.card)

/-- **Computability Bridge Theorem**: `geoOpt X = computableGeoOpt X`. -/
theorem geoOpt_eq_computableGeoOpt (X : Finset Point) :
    geoOpt X = computableGeoOpt X := by
  apply le_antisymm
  · have hmin_mem :=
      Finset.min'_mem ((validGridSupersets X).image Finset.card)
        ((validGridSupersets_nonempty X).image Finset.card)
    rcases Finset.mem_image.mp hmin_mem with ⟨S, hS, hcard⟩
    rw [validGridSupersets, Finset.mem_filter] at hS
    calc geoOpt X ≤ S.card := geoOpt_le_card hS.2.1 hS.2.2
      _ = computableGeoOpt X := hcard
  · obtain ⟨S, hsub, hgrid, hAS, hcard⟩ := exists_activeGrid_arboral_opt X
    have hmem : S ∈ validGridSupersets X :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hgrid, hsub, hAS⟩
    have hle := Finset.min'_le ((validGridSupersets X).image Finset.card)
      S.card (Finset.mem_image_of_mem _ hmem)
    simpa [computableGeoOpt, hcard] using hle

end Essay
