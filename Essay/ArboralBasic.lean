module

public import Mathlib.Tactic

@[expose] public section

/-!
# Foundations of Arborally Satisfied Point Sets (Geometry of Binary Search Trees)

This module develops the foundational discrete geometry of Binary Search Trees (BSTs)
introduced by Demaine, Harmon, Iacono, Kane, and Pătraşcu (SODA 2009), mechanized for
the first time in an interactive theorem prover.

## Main Definitions & Theorems
* `Essay.Point`: Planar space-time points `(x, t) ∈ ℕ × ℕ`.
* `Essay.IsArborallySatisfied`: Characterization of valid BST execution traces via
  non-empty axis-aligned bounding boxes for strictly unaligned point pairs, equipped
  with a constructive `Decidable` instance.
* `Essay.IsArborallySatisfied.filter_box` & `filter_timeIcc`: Hereditary closure of
  arboral satisfaction under arbitrary 2D axis-aligned sub-boxes and time windows.
* `Essay.isArborallySatisfied_swapSet` & `reflectY`: Dihedral symmetries encoding
  Key–Time Inversion Duality and Time-Reversal Duality.
* `Essay.isArborallySatisfied_mapCoord`: Invariance under strictly monotone coordinate
  embeddings (order-isomorphism / coordinate compression).
* `Essay.geoOpt`: Exact unconstrained optimal geometric BST cost over all finite subsets
  of the infinite grid `ℕ × ℕ`, together with quadratic upper bounds, transpose
  invariance (`geoOpt_swapSet`), and time-window superadditivity (`geoOpt_time_split`).
-/

namespace Essay

/-- A point `(x, t)` in the discrete key-time plane `ℕ × ℕ`, where `x` denotes key rank
and `t` denotes the execution timestamp. -/
abbrev Point := ℕ × ℕ

/-- Two points `p` and `q` are strictly unaligned if they share neither key (`x`) nor
timestamp (`t`), i.e., they span a non-degenerate axis-aligned rectangle. -/
def StrictlyUnaligned (p q : Point) : Prop :=
  p.1 ≠ q.1 ∧ p.2 ≠ q.2

instance instDecidableStrictlyUnaligned (p q : Point) : Decidable (StrictlyUnaligned p q) := by
  unfold StrictlyUnaligned
  infer_instance

/-- Point `r` lies in the closed axis-aligned bounding box spanned by `p` and `q`. -/
def InClosedBox (r p q : Point) : Prop :=
  (min p.1 q.1 ≤ r.1 ∧ r.1 ≤ max p.1 q.1) ∧
  (min p.2 q.2 ≤ r.2 ∧ r.2 ≤ max p.2 q.2)

instance instDecidableInClosedBox (r p q : Point) : Decidable (InClosedBox r p q) := by
  unfold InClosedBox
  infer_instance

/-- A finite point set `S ⊆ ℕ × ℕ` is **arborally satisfied** if every pair of strictly
unaligned points `p, q ∈ S` contains at least one third point `r ∈ S \ {p, q}` inside
its closed axis-aligned bounding box. -/
def IsArborallySatisfied (S : Finset Point) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, StrictlyUnaligned p q →
    ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ InClosedBox r p q

instance instDecidableIsArborallySatisfied (S : Finset Point) :
    Decidable (IsArborallySatisfied S) := by
  unfold IsArborallySatisfied
  infer_instance

theorem StrictlyUnaligned.symm {p q : Point} (h : StrictlyUnaligned p q) :
    StrictlyUnaligned q p :=
  ⟨h.1.symm, h.2.symm⟩

theorem strictUnaligned_comm (p q : Point) :
    StrictlyUnaligned p q ↔ StrictlyUnaligned q p :=
  ⟨StrictlyUnaligned.symm, StrictlyUnaligned.symm⟩

theorem inClosedBox_comm (r p q : Point) :
    InClosedBox r p q ↔ InClosedBox r q p := by
  simp [InClosedBox, min_comm, max_comm]

theorem inClosedBox_left (p q : Point) : InClosedBox p p q := by
  unfold InClosedBox
  omega

theorem inClosedBox_right (p q : Point) : InClosedBox q p q := by
  unfold InClosedBox
  omega

@[simp]
theorem isArborallySatisfied_empty : IsArborallySatisfied ∅ := by
  intro p hp
  simp at hp

@[simp]
theorem isArborallySatisfied_singleton (p : Point) : IsArborallySatisfied {p} := by
  intro a ha b hb hab
  simp only [Finset.mem_singleton] at ha hb
  subst ha hb
  exact False.elim (hab.1 rfl)

/-! ### Hereditary Box and Time-Slice Closure -/

/-- **Hereditary 2D Box Closure**: Intersecting an arborally satisfied point set with any
axis-aligned closed box `[x₁, x₂] × [y₁, y₂]` preserves arboral satisfaction. -/
theorem IsArborallySatisfied.filter_box {S : Finset Point}
    (hS : IsArborallySatisfied S) (x₁ x₂ y₁ y₂ : ℕ) :
    IsArborallySatisfied
      (S.filter (fun p => x₁ ≤ p.1 ∧ p.1 ≤ x₂ ∧ y₁ ≤ p.2 ∧ p.2 ≤ y₂)) := by
  intro p hp q hq hpq
  simp only [Finset.mem_filter] at hp hq
  rcases hS p hp.1 q hq.1 hpq with ⟨r, hrS, hrp, hrq, hbox⟩
  refine ⟨r, Finset.mem_filter.mpr ⟨hrS, ?_⟩, hrp, hrq, hbox⟩
  unfold InClosedBox at hbox
  omega

/-- **Hereditary Time-Window Closure**: Restricting an arborally satisfied execution trace
to any contiguous time interval `[t₁, t₂]` preserves arboral satisfaction. -/
theorem IsArborallySatisfied.filter_timeIcc {S : Finset Point}
    (hS : IsArborallySatisfied S) (t₁ t₂ : ℕ) :
    IsArborallySatisfied (S.filter (fun p => t₁ ≤ p.2 ∧ p.2 ≤ t₂)) := by
  intro p hp q hq hpq
  simp only [Finset.mem_filter] at hp hq
  rcases hS p hp.1 q hq.1 hpq with ⟨r, hrS, hrp, hrq, hbox⟩
  refine ⟨r, Finset.mem_filter.mpr ⟨hrS, ?_⟩, hrp, hrq, hbox⟩
  unfold InClosedBox at hbox
  omega

/-- **Strict Prefix Closure**: Restricting an arborally satisfied point set to timestamps `< t`
preserves arboral satisfaction. -/
theorem IsArborallySatisfied.filter_timeLt {S : Finset Point}
    (hS : IsArborallySatisfied S) (t : ℕ) :
    IsArborallySatisfied (S.filter (fun p => p.2 < t)) := by
  intro p hp q hq hpq
  simp only [Finset.mem_filter] at hp hq
  rcases hS p hp.1 q hq.1 hpq with ⟨r, hrS, hrp, hrq, hbox⟩
  refine ⟨r, Finset.mem_filter.mpr ⟨hrS, ?_⟩, hrp, hrq, hbox⟩
  unfold InClosedBox at hbox
  omega

/-! ### Dihedral Symmetries & Coordinate Order-Embeddings -/

/-- Transpose a point set across the main diagonal `(x, t) ↦ (t, x)`, encoding Demaine et al.'s
Key–Time Inversion operation. -/
def swapSet (S : Finset Point) : Finset Point :=
  S.map ⟨Prod.swap, Prod.swap_injective⟩

@[simp]
theorem card_swapSet (S : Finset Point) : (swapSet S).card = S.card :=
  Finset.card_map _

@[simp]
theorem mem_swapSet {S : Finset Point} {p : Point} :
    p ∈ swapSet S ↔ p.swap ∈ S := by
  rcases p with ⟨x, y⟩
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨⟨a, b⟩, hab, heq⟩
    simp only [Function.Embedding.coeFn_mk, Prod.swap_prod_mk, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact hab
  · intro h
    exact Finset.mem_map.mpr ⟨(y, x), h, rfl⟩

@[simp]
theorem swapSet_swapSet (S : Finset Point) : swapSet (swapSet S) = S := by
  ext ⟨x, y⟩
  simp [swapSet]

theorem swapSet_mono {X S : Finset Point} (h : X ⊆ S) : swapSet X ⊆ swapSet S :=
  Finset.map_subset_map.mpr h

theorem IsArborallySatisfied.swap {S : Finset Point} (hS : IsArborallySatisfied S) :
    IsArborallySatisfied (swapSet S) := by
  intro p hp q hq hpq
  rw [mem_swapSet] at hp hq
  have hpq' : StrictlyUnaligned p.swap q.swap := ⟨hpq.2, hpq.1⟩
  rcases hS p.swap hp q.swap hq hpq' with ⟨r, hrS, hrp, hrq, hbox⟩
  refine ⟨r.swap, ?_, ?_, ?_, ?_⟩
  · simp [hrS]
  · intro h; apply hrp; exact congrArg Prod.swap h
  · intro h; apply hrq; exact congrArg Prod.swap h
  · unfold InClosedBox at hbox ⊢
    exact ⟨hbox.2, hbox.1⟩

theorem isArborallySatisfied_swapSet_iff (S : Finset Point) :
    IsArborallySatisfied (swapSet S) ↔ IsArborallySatisfied S := by
  constructor
  · intro h
    have h' := h.swap
    simpa using h'
  · exact IsArborallySatisfied.swap

/-- Apply strictly monotone coordinate embeddings `f, g : ℕ → ℕ` to a point set. -/
def mapCoord (f g : ℕ → ℕ) (hf : StrictMono f) (hg : StrictMono g) : Point ↪ Point where
  toFun p := (f p.1, g p.2)
  inj' := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hf.injective h.1) (hg.injective h.2)

private theorem strictMono_between_iff {f : ℕ → ℕ} (hf : StrictMono f) (a b c : ℕ) :
    (min (f a) (f b) ≤ f c ∧ f c ≤ max (f a) (f b)) ↔ (min a b ≤ c ∧ c ≤ max a b) := by
  rcases le_total a b with hab | hab
  · have hfab : f a ≤ f b := hf.monotone hab
    simp [min_eq_left hab, max_eq_right hab, min_eq_left hfab, max_eq_right hfab, hf.le_iff_le]
  · have hfab : f b ≤ f a := hf.monotone hab
    simp [min_eq_right hab, max_eq_left hab, min_eq_right hfab, max_eq_left hfab, hf.le_iff_le]

/-- **Coordinate-Compression Invariance**: Arboral satisfaction is invariant under any pair
of strictly monotone coordinate maps `(x, t) ↦ (f x, g t)`. -/
theorem isArborallySatisfied_mapCoord_iff (S : Finset Point)
    {f g : ℕ → ℕ} (hf : StrictMono f) (hg : StrictMono g) :
    IsArborallySatisfied (S.map (mapCoord f g hf hg)) ↔ IsArborallySatisfied S := by
  constructor
  · intro h p hp q hq hpq
    have hpm : mapCoord f g hf hg p ∈ S.map (mapCoord f g hf hg) := Finset.mem_map_of_mem _ hp
    have hqm : mapCoord f g hf hg q ∈ S.map (mapCoord f g hf hg) := Finset.mem_map_of_mem _ hq
    have hpq' : StrictlyUnaligned (mapCoord f g hf hg p) (mapCoord f g hf hg q) :=
      ⟨fun h1 => hpq.1 (hf.injective h1), fun h2 => hpq.2 (hg.injective h2)⟩
    rcases h _ hpm _ hqm hpq' with ⟨r', hr', hrp', hrq', hbox'⟩
    rcases Finset.mem_map.mp hr' with ⟨r, hrS, rfl⟩
    refine ⟨r, hrS, ?_, ?_, ?_⟩
    · intro heq; subst heq; exact hrp' rfl
    · intro heq; subst heq; exact hrq' rfl
    · unfold InClosedBox at hbox' ⊢
      exact ⟨(strictMono_between_iff hf p.1 q.1 r.1).mp hbox'.1,
             (strictMono_between_iff hg p.2 q.2 r.2).mp hbox'.2⟩
  · intro h p' hp' q' hq' hpq'
    rcases Finset.mem_map.mp hp' with ⟨p, hpS, rfl⟩
    rcases Finset.mem_map.mp hq' with ⟨q, hqS, rfl⟩
    have hpq : StrictlyUnaligned p q :=
      ⟨fun h1 => hpq'.1 (congrArg f h1), fun h2 => hpq'.2 (congrArg g h2)⟩
    rcases h p hpS q hqS hpq with ⟨r, hrS, hrp, hrq, hbox⟩
    refine ⟨mapCoord f g hf hg r, Finset.mem_map_of_mem _ hrS, ?_, ?_, ?_⟩
    · intro heq; exact hrp ((mapCoord f g hf hg).injective heq)
    · intro heq; exact hrq ((mapCoord f g hf hg).injective heq)
    · unfold InClosedBox at hbox ⊢
      exact ⟨(strictMono_between_iff hf p.1 q.1 r.1).mpr hbox.1,
             (strictMono_between_iff hg p.2 q.2 r.2).mpr hbox.2⟩

/-- **Time-Reversal Duality**: Reflecting timestamps via `t ↦ T - t` (when all timestamps
are `≤ T`) preserves both cardinality and arboral satisfaction. -/
def reflectTime (T : ℕ) (S : Finset Point) : Finset Point :=
  S.image (fun p => (p.1, T - p.2))

theorem card_reflectTime {T : ℕ} {S : Finset Point} (hT : ∀ p ∈ S, p.2 ≤ T) :
    (reflectTime T S).card = S.card := by
  apply Finset.card_image_of_injOn
  intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
  simp only [Prod.mk.injEq] at heq
  have hy₁ := hT _ h₁
  have hy₂ := hT _ h₂
  ext <;> omega

theorem IsArborallySatisfied.reflectTime {T : ℕ} {S : Finset Point}
    (hS : IsArborallySatisfied S) (hT : ∀ p ∈ S, p.2 ≤ T) :
    IsArborallySatisfied (Essay.reflectTime T S) := by
  intro p' hp' q' hq' hpq'
  rcases Finset.mem_image.mp hp' with ⟨p, hpS, rfl⟩
  rcases Finset.mem_image.mp hq' with ⟨q, hqS, rfl⟩
  have hpT := hT p hpS
  have hqT := hT q hqS
  have hpq : StrictlyUnaligned p q := by
    unfold StrictlyUnaligned at hpq' ⊢
    omega
  rcases hS p hpS q hqS hpq with ⟨r, hrS, hrp, hrq, hbox⟩
  have hrT := hT r hrS
  refine ⟨(r.1, T - r.2), Finset.mem_image_of_mem _ hrS, ?_, ?_, ?_⟩
  · intro heq
    apply hrp
    simp only [Prod.mk.injEq] at heq
    ext <;> omega
  · intro heq
    apply hrq
    simp only [Prod.mk.injEq] at heq
    ext <;> omega
  · unfold InClosedBox at hbox ⊢
    omega

/-! ### Cartesian Grid Completion and Optimal Geometric BST Cost (`geoOpt`) -/

/-- Any full Cartesian product `A ×ˢ B` of finite coordinate sets is arborally satisfied. -/
theorem isArborallySatisfied_product (A B : Finset ℕ) :
    IsArborallySatisfied (A ×ˢ B) := by
  intro p hp q hq hpq
  simp only [Finset.mem_product] at hp hq
  refine ⟨(p.1, q.2), Finset.mem_product.mpr ⟨hp.1, hq.2⟩, ?_, ?_, ?_⟩
  · intro h
    apply hpq.2
    exact (congrArg Prod.snd h).symm
  · intro h
    apply hpq.1
    change (p.1, q.2).1 = q.1
    exact congrArg Prod.fst h
  · unfold InClosedBox
    omega

/-- The finite active grid `π₁(X) ×ˢ π₂(X)` spanned by the keys and timestamps of `X`. -/
def activeGrid (X : Finset Point) : Finset Point :=
  (X.image Prod.fst) ×ˢ (X.image Prod.snd)

theorem subset_activeGrid (X : Finset Point) : X ⊆ activeGrid X := by
  intro ⟨x, y⟩ h
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ h, Finset.mem_image_of_mem _ h⟩

theorem isArborallySatisfied_activeGrid (X : Finset Point) :
    IsArborallySatisfied (activeGrid X) :=
  isArborallySatisfied_product _ _

theorem card_activeGrid_le_sq (X : Finset Point) :
    (activeGrid X).card ≤ X.card ^ 2 := by
  rw [activeGrid, Finset.card_product, sq]
  exact Nat.mul_le_mul Finset.card_image_le Finset.card_image_le

/-- Predicate stating that `X` admits an arborally satisfied superset in `ℕ × ℕ` of size `k`. -/
def HasArboralSupersetOfCard (X : Finset Point) (k : ℕ) : Prop :=
  ∃ S : Finset Point, X ⊆ S ∧ IsArborallySatisfied S ∧ S.card = k

theorem exists_hasArboralSupersetOfCard (X : Finset Point) :
    ∃ k : ℕ, HasArboralSupersetOfCard X k :=
  ⟨(activeGrid X).card, activeGrid X, subset_activeGrid X, isArborallySatisfied_activeGrid X, rfl⟩

/-- **Offline Optimal Geometric BST Cost (`geoOpt`)**: The minimum cardinality of an
arborally satisfied superset `S ⊇ X` ranging over all finite subsets of the infinite
discrete plane `ℕ × ℕ`. -/
noncomputable def geoOpt (X : Finset Point) : ℕ :=
  letI := Classical.decPred (HasArboralSupersetOfCard X)
  Nat.find (exists_hasArboralSupersetOfCard X)

theorem geoOpt_spec (X : Finset Point) :
    ∃ S : Finset Point, X ⊆ S ∧ IsArborallySatisfied S ∧ S.card = geoOpt X := by
  classical
  exact Nat.find_spec (exists_hasArboralSupersetOfCard X)

theorem geoOpt_le_card {X S : Finset Point} (hsub : X ⊆ S) (hAS : IsArborallySatisfied S) :
    geoOpt X ≤ S.card := by
  classical
  exact Nat.find_min' (exists_hasArboralSupersetOfCard X) ⟨S, hsub, hAS, rfl⟩

theorem card_le_geoOpt (X : Finset Point) : X.card ≤ geoOpt X := by
  rcases geoOpt_spec X with ⟨S, hsub, _, hcard⟩
  rw [← hcard]
  exact Finset.card_le_card hsub

theorem geoOpt_le_activeGrid (X : Finset Point) : geoOpt X ≤ (activeGrid X).card :=
  geoOpt_le_card (subset_activeGrid X) (isArborallySatisfied_activeGrid X)

theorem geoOpt_le_sq (X : Finset Point) : geoOpt X ≤ X.card ^ 2 :=
  (geoOpt_le_activeGrid X).trans (card_activeGrid_le_sq X)

theorem geoOpt_mono {X Y : Finset Point} (h : X ⊆ Y) : geoOpt X ≤ geoOpt Y := by
  rcases geoOpt_spec Y with ⟨S, hYS, hAS, hcard⟩
  rw [← hcard]
  exact geoOpt_le_card (h.trans hYS) hAS

theorem geoOpt_eq_card_iff (X : Finset Point) :
    geoOpt X = X.card ↔ IsArborallySatisfied X := by
  constructor
  · intro h
    rcases geoOpt_spec X with ⟨S, hsub, hAS, hcard⟩
    have heq : X = S := Finset.eq_of_subset_of_card_le hsub (by omega)
    simpa [heq] using hAS
  · intro hAS
    exact le_antisymm (geoOpt_le_card (Finset.Subset.refl X) hAS) (card_le_geoOpt X)

@[simp]
theorem geoOpt_empty : geoOpt ∅ = 0 := by
  have h := (geoOpt_eq_card_iff ∅).mpr isArborallySatisfied_empty
  simpa using h

@[simp]
theorem geoOpt_singleton (p : Point) : geoOpt {p} = 1 := by
  have h := (geoOpt_eq_card_iff {p}).mpr (isArborallySatisfied_singleton p)
  simpa using h

/-- **Key–Time Inversion Theorem (Demaine et al. Duality)**: Transposing keys and timestamps
leaves the exact optimal geometric BST cost invariant. -/
theorem geoOpt_swapSet (X : Finset Point) : geoOpt (swapSet X) = geoOpt X := by
  apply le_antisymm
  · rcases geoOpt_spec X with ⟨S, hsub, hAS, hcard⟩
    calc geoOpt (swapSet X) ≤ (swapSet S).card := geoOpt_le_card (swapSet_mono hsub) hAS.swap
      _ = geoOpt X := by simp [hcard]
  · rcases geoOpt_spec (swapSet X) with ⟨S, hsub, hAS, hcard⟩
    have hsub' : X ⊆ swapSet S := by
      simpa using swapSet_mono hsub
    calc geoOpt X ≤ (swapSet S).card := geoOpt_le_card hsub' hAS.swap
      _ = geoOpt (swapSet X) := by simp [hcard]

/-- **Time-Window Superadditivity**: Splitting time at any threshold `t₀` gives superadditive
lower bounds on `geoOpt X`, directly implied by hereditary time-window closure. -/
theorem geoOpt_time_split (X : Finset Point) (t₀ : ℕ) :
    geoOpt (X.filter (fun p => p.2 < t₀)) + geoOpt (X.filter (fun p => t₀ ≤ p.2)) ≤
      geoOpt X := by
  rcases geoOpt_spec X with ⟨S, hsub, hAS, hcard⟩
  let S₁ := S.filter (fun p => p.2 < t₀)
  let S₂ := S.filter (fun p => t₀ ≤ p.2)
  have hsub₁ : X.filter (fun p => p.2 < t₀) ⊆ S₁ :=
    Finset.filter_subset_filter _ hsub
  have hsub₂ : X.filter (fun p => t₀ ≤ p.2) ⊆ S₂ :=
    Finset.filter_subset_filter _ hsub
  have hAS₁ : IsArborallySatisfied S₁ := hAS.filter_timeLt t₀
  have hAS₂ : IsArborallySatisfied S₂ := by
    intro p hp q hq hpq
    simp only [S₂, Finset.mem_filter] at hp hq
    rcases hAS p hp.1 q hq.1 hpq with ⟨r, hrS, hrp, hrq, hbox⟩
    refine ⟨r, Finset.mem_filter.mpr ⟨hrS, ?_⟩, hrp, hrq, hbox⟩
    unfold InClosedBox at hbox
    omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [S₁, S₂, Finset.mem_filter] at hp₁ hp₂
    omega
  have hunion : S₁ ∪ S₂ = S := by
    ext p
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hp
      by_cases hlt : p.2 < t₀
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, by omega⟩
  have hsum : S₁.card + S₂.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  calc
    geoOpt (X.filter (fun p => p.2 < t₀)) + geoOpt (X.filter (fun p => t₀ ≤ p.2))
      ≤ S₁.card + S₂.card := Nat.add_le_add (geoOpt_le_card hsub₁ hAS₁) (geoOpt_le_card hsub₂ hAS₂)
    _ = geoOpt X := by omega

end Essay
