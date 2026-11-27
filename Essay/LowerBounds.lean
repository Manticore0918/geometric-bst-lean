module

public import Essay.ArboralBasic

@[expose] public section

/-!
# Rectangle Lower Bounds, Exact Monotone Chain Cost, and Local Hitting Fallacy Audit

This module establishes unconditional combinatorial lower bounds on `geoOpt` and conducts a
machine-checked audit of rectangle-independence subtleties in the Geometric BST model.
-/

namespace Essay

/-- A pair `(p, q)` forms an **empty unsatisfied box** in `X` if `p, q ∈ X` are strictly
unaligned and no third point of `X` lies in `InClosedBox · p q`. -/
def IsEmptyUnsatisfiedBox (X : Finset Point) (p q : Point) : Prop :=
  p ∈ X ∧ q ∈ X ∧ StrictlyUnaligned p q ∧
    ∀ x ∈ X, x ≠ p → x ≠ q → ¬ InClosedBox x p q

instance instDecidableIsEmptyUnsatisfiedBox (X : Finset Point) (p q : Point) :
    Decidable (IsEmptyUnsatisfiedBox X p q) := by
  unfold IsEmptyUnsatisfiedBox
  infer_instance

/-- **Punctured-Disjoint Empty-Box Lower Bound**: Given any finite family `I` of empty
unsatisfied boxes in `X` such that no external point `z ∉ X` lies simultaneously in two
distinct boxes of `I`, every arborally satisfied superset `S ⊇ X` has `|S| ≥ |X| + |I|`. -/
theorem card_ge_add_disjoint_boxes {ι : Type*}
    {X S : Finset Point} (hsub : X ⊆ S) (hAS : IsArborallySatisfied S)
    (I : Finset ι) (pair : ι → Point × Point)
    (hempty : ∀ i ∈ I, IsEmptyUnsatisfiedBox X (pair i).1 (pair i).2)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ z : Point, z ∉ X →
      ¬ (InClosedBox z (pair i).1 (pair i).2 ∧ InClosedBox z (pair j).1 (pair j).2)) :
    X.card + I.card ≤ S.card := by
  classical
  have hex : ∀ i ∈ I, ∃ z ∈ S \ X, InClosedBox z (pair i).1 (pair i).2 := by
    intro i hi
    obtain ⟨hpX, hqX, hpq, hnoX⟩ := hempty i hi
    obtain ⟨z, hzS, hzp, hzq, hbox⟩ := hAS (pair i).1 (hsub hpX) (pair i).2 (hsub hqX) hpq
    have hznotX : z ∉ X := fun hzX => hnoX z hzX hzp hzq hbox
    exact ⟨z, Finset.mem_sdiff.mpr ⟨hzS, hznotX⟩, hbox⟩
  let f : ι → Point := fun i =>
    if hi : i ∈ I then Classical.choose (hex i hi) else (0, 0)
  have hf_spec : ∀ i (hi : i ∈ I), f i ∈ S \ X ∧ InClosedBox (f i) (pair i).1 (pair i).2 := by
    intro i hi
    simp only [f, hi, ↓reduceDIte]
    exact Classical.choose_spec (hex i hi)
  have hinj : Set.InjOn f I := by
    intro i hi j hj hij
    by_contra hne
    have hfi := hf_spec i hi
    have hfj := hf_spec j hj
    have hznotX : f i ∉ X := (Finset.mem_sdiff.mp hfi.1).2
    have hboxj : InClosedBox (f i) (pair j).1 (pair j).2 := by simpa [hij] using hfj.2
    exact hdisj i hi j hj hne (f i) hznotX ⟨hfi.2, hboxj⟩
  have himg_sub : I.image f ⊆ S \ X := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    exact (hf_spec i hi).1
  have hcard_le : I.card ≤ (S \ X).card := by
    calc I.card = (I.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (S \ X).card := Finset.card_le_card himg_sub
  have hsdiff : X.card + (S \ X).card = S.card := by
    have hd : Disjoint X (S \ X) := disjoint_sdiff_self_right
    have hu : X ∪ (S \ X) = S := Finset.union_sdiff_of_subset hsub
    rw [← Finset.card_union_of_disjoint hd, hu]
  omega

/-- Corollary lifting `card_ge_add_disjoint_boxes` directly to `geoOpt X`. -/
theorem geoOpt_ge_card_add_disjoint_boxes {ι : Type*}
    (X : Finset Point) (I : Finset ι) (pair : ι → Point × Point)
    (hempty : ∀ i ∈ I, IsEmptyUnsatisfiedBox X (pair i).1 (pair i).2)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ z : Point, z ∉ X →
      ¬ (InClosedBox z (pair i).1 (pair i).2 ∧ InClosedBox z (pair j).1 (pair j).2)) :
    X.card + I.card ≤ geoOpt X := by
  rcases geoOpt_spec X with ⟨S, hsub, hAS, hcard⟩
  rw [← hcard]
  exact card_ge_add_disjoint_boxes hsub hAS I pair hempty hdisj

/-! ### Exact Geometric BST Cost of Monotone Chains (`2n - 1`) -/

/-- The `n`-element monotone access chain `{(0, 0), (1, 1), ..., (n - 1, n - 1)}`. -/
def monotoneChain (n : ℕ) : Finset Point :=
  (Finset.range n).image (fun i => (i, i))

/-- The `(2n - 1)`-element bidiagonal staircase completing `monotoneChain n`. -/
def monotoneStaircase (n : ℕ) : Finset Point :=
  monotoneChain n ∪ (Finset.range (n - 1)).image (fun i => (i, i + 1))

@[simp]
theorem mem_monotoneChain {n : ℕ} {p : Point} :
    p ∈ monotoneChain n ↔ p.1 < n ∧ p.2 = p.1 := by
  rcases p with ⟨px, py⟩
  dsimp only
  unfold monotoneChain
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
    simp only [Finset.mem_range] at hi
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨hi, rfl⟩
  · rintro ⟨hlt, heq⟩
    subst py
    exact Finset.mem_image.mpr ⟨px, Finset.mem_range.mpr hlt, rfl⟩

@[simp]
theorem card_monotoneChain (n : ℕ) : (monotoneChain n).card = n := by
  unfold monotoneChain
  rw [Finset.card_image_of_injective]
  · exact Finset.card_range n
  · intro a b h
    simp only [Prod.mk.injEq] at h
    exact h.1

theorem subset_monotoneStaircase (n : ℕ) : monotoneChain n ⊆ monotoneStaircase n :=
  Finset.subset_union_left

theorem card_monotoneStaircase {n : ℕ} (hn : 1 ≤ n) :
    (monotoneStaircase n).card = 2 * n - 1 := by
  unfold monotoneStaircase
  have hdisj :
      Disjoint (monotoneChain n) ((Finset.range (n - 1)).image (fun i => (i, i + 1))) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [mem_monotoneChain] at hp₁
    rcases Finset.mem_image.mp hp₂ with ⟨i, _, rfl⟩
    simp at hp₁
  rw [Finset.card_union_of_disjoint hdisj, card_monotoneChain, Finset.card_image_of_injective]
  · rw [Finset.card_range]
    omega
  · intro a b h
    simp only [Prod.mk.injEq] at h
    exact h.1

theorem mem_monotoneStaircase_iff {n : ℕ} {p : Point} :
    p ∈ monotoneStaircase n ↔
      (p.1 < n ∧ p.2 = p.1) ∨ (p.1 < n - 1 ∧ p.2 = p.1 + 1) := by
  rcases p with ⟨px, py⟩
  unfold monotoneStaircase
  rw [Finset.mem_union, mem_monotoneChain]
  dsimp only
  refine or_congr_right ?_
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨i, hi, heq⟩
    simp only [Finset.mem_range] at hi
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨hi, rfl⟩
  · rintro ⟨hlt, heq⟩
    subst py
    exact Finset.mem_image.mpr ⟨px, Finset.mem_range.mpr hlt, rfl⟩

private theorem monotoneStaircase_step {n : ℕ} {p q : Point}
    (hp : p ∈ monotoneStaircase n) (hq : q ∈ monotoneStaircase n)
    (hlt : p.1 < q.1) (hne : p.2 ≠ q.2) :
    ∃ r ∈ monotoneStaircase n, r ≠ p ∧ r ≠ q ∧ InClosedBox r p q := by
  rcases p with ⟨px, py⟩
  rcases q with ⟨qx, qy⟩
  dsimp only at hlt hne
  rw [mem_monotoneStaircase_iff] at hp hq
  dsimp only at hp hq
  rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · refine ⟨(px, px + 1), ?_, ?_, ?_, ?_⟩
    · rw [mem_monotoneStaircase_iff]
      dsimp only
      right
      have hq1 : qx < n := by rcases hq with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      omega
    · intro h; simp only [Prod.mk.injEq] at h; omega
    · intro h; simp only [Prod.mk.injEq] at h; omega
    · unfold InClosedBox
      dsimp only
      rcases hq with ⟨_, hq2⟩ | ⟨_, hq2⟩ <;> omega
  · refine ⟨(px + 1, px + 1), ?_, ?_, ?_, ?_⟩
    · rw [mem_monotoneStaircase_iff]
      dsimp only
      left
      omega
    · intro h; simp only [Prod.mk.injEq] at h; omega
    · intro h
      simp only [Prod.mk.injEq] at h
      rcases hq with ⟨_, hq2⟩ | ⟨_, hq2⟩ <;> omega
    · unfold InClosedBox
      dsimp only
      rcases hq with ⟨_, hq2⟩ | ⟨_, hq2⟩ <;> omega

theorem isArborallySatisfied_monotoneStaircase (n : ℕ) :
    IsArborallySatisfied (monotoneStaircase n) := by
  intro p hp q hq hpq
  rcases lt_or_gt_of_ne hpq.1 with hlt | hgt
  · exact monotoneStaircase_step hp hq hlt hpq.2
  · obtain ⟨r, hr, hrq, hrp, hbox⟩ := monotoneStaircase_step hq hp hgt hpq.2.symm
    exact ⟨r, hr, hrp, hrq, (inClosedBox_comm r p q).mpr hbox⟩

/-- **Exact Geometric BST Cost of Monotone Chains**: For every `n ≥ 1`, the minimum
arborally satisfied superset of `{(0,0), ..., (n-1,n-1)}` in `ℕ × ℕ` has size `2n - 1`. -/
theorem geoOpt_monotoneChain {n : ℕ} (hn : 1 ≤ n) :
    geoOpt (monotoneChain n) = 2 * n - 1 := by
  apply le_antisymm
  · have hsub := subset_monotoneStaircase n
    have hAS := isArborallySatisfied_monotoneStaircase n
    calc geoOpt (monotoneChain n)
        ≤ (monotoneStaircase n).card := geoOpt_le_card hsub hAS
      _ = 2 * n - 1 := card_monotoneStaircase hn
  · have hlb := geoOpt_ge_card_add_disjoint_boxes
      (monotoneChain n) (Finset.range (n - 1)) (fun i => ((i, i), (i + 1, i + 1)))
      (by
        intro i hi
        simp only [Finset.mem_range] at hi
        dsimp only
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [mem_monotoneChain]; dsimp only; omega
        · rw [mem_monotoneChain]; dsimp only; omega
        · unfold StrictlyUnaligned; dsimp only; omega
        · rintro ⟨x₁, x₂⟩ hx hxp hxq hbox
          rw [mem_monotoneChain] at hx
          unfold InClosedBox at hbox
          dsimp only at hx hbox
          have hne1 : x₁ ≠ i ∨ x₂ ≠ i := by
            by_contra hc; push Not at hc; exact hxp (Prod.ext hc.1 hc.2)
          have hne2 : x₁ ≠ i + 1 ∨ x₂ ≠ i + 1 := by
            by_contra hc; push Not at hc; exact hxq (Prod.ext hc.1 hc.2)
          omega)
      (by
        intro i hi j hj hij ⟨z₁, z₂⟩ hznotX ⟨hboxi, hboxj⟩
        rw [mem_monotoneChain] at hznotX
        simp only [Finset.mem_range] at hi hj
        unfold InClosedBox at hboxi hboxj
        dsimp only at hznotX hboxi hboxj
        have hsum_i : z₁ + z₂ = 2 * i + 1 := by omega
        have hsum_j : z₁ + z₂ = 2 * j + 1 := by omega
        omega)
    rw [card_monotoneChain, Finset.card_range] at hlb
    omega

/-! ### Formal Audit of the Same-Sign Independent Rectangle Local Hitting Fallacy -/

/-- Two unaligned points `p, q` span a **positive-slope** rectangle (`+`-signed). -/
def IsPositiveSlope (p q : Point) : Prop :=
  (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)

instance instDecidableIsPositiveSlope (p q : Point) : Decidable (IsPositiveSlope p q) := by
  unfold IsPositiveSlope
  infer_instance

/-- Two rectangles `(p₁, q₁)` and `(p₂, q₂)` are **corner-independent** if neither corner
of either rectangle lies in the closed bounding box of the other. -/
def AreCornerIndependent (p₁ q₁ p₂ q₂ : Point) : Prop :=
  ¬ InClosedBox p₁ p₂ q₂ ∧ ¬ InClosedBox q₁ p₂ q₂ ∧
  ¬ InClosedBox p₂ p₁ q₁ ∧ ¬ InClosedBox q₂ p₁ q₁

instance instDecidableAreCornerIndependent (p₁ q₁ p₂ q₂ : Point) :
    Decidable (AreCornerIndependent p₁ q₁ p₂ q₂) := by
  unfold AreCornerIndependent
  infer_instance

/-- The 4-point skew-merged (`2143`) permutation `{(1, 0), (0, 1), (3, 2), (2, 3)}`. -/
def plusConfig : Finset Point := {(1, 0), (0, 1), (3, 2), (2, 3)}

/-- **Formal Audit Theorem**: On `plusConfig`, the rectangles `((0,1), (3,2))` and
`((1,0), (2,3))` are both empty unsatisfied boxes, both positive-slope (`+`-signed), and
mutually corner-independent, yet the single external point `(1, 1) ∉ plusConfig` lies inside
both closed boxes simultaneously. -/
theorem plusConfig_same_sign_shared_pierce :
    IsEmptyUnsatisfiedBox plusConfig (0, 1) (3, 2) ∧
    IsEmptyUnsatisfiedBox plusConfig (1, 0) (2, 3) ∧
    IsPositiveSlope (0, 1) (3, 2) ∧
    IsPositiveSlope (1, 0) (2, 3) ∧
    AreCornerIndependent (0, 1) (3, 2) (1, 0) (2, 3) ∧
    (1, 1) ∉ plusConfig ∧
    InClosedBox (1, 1) (0, 1) (3, 2) ∧
    InClosedBox (1, 1) (1, 0) (2, 3) := by
  decide

end Essay
