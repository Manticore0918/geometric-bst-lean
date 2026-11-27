module

public import Essay.ArboralBasic

@[expose] public section

/-!
# Online Geometric Greedy (`GreedyFuture`): Soundness and Universal Lattice Minimality

This module formalizes the online row-by-row **Geometric Greedy** algorithm (`GreedyFuture`)
and proves both its universal row-minimality and its arboral soundness.
-/

namespace Essay

/-- Point `p ∈ S` is **directly visible** to `q` relative to `S` if `p.1 ≠ q.1` and no
point `r ∈ S \ {p}` lies in `InClosedBox r p q`. -/
def IsDirectVisible (S : Finset Point) (p q : Point) : Prop :=
  p.1 ≠ q.1 ∧ ∀ r ∈ S, r ≠ p → ¬ InClosedBox r p q

instance instDecidableIsDirectVisible (S : Finset Point) (p q : Point) :
    Decidable (IsDirectVisible S p q) := by
  unfold IsDirectVisible
  infer_instance

/-- **Online Geometric Greedy Row Operator (`greedyRow`)**. -/
def greedyRow (S : Finset Point) (x_t t : ℕ) : Finset Point :=
  insert (x_t, t)
    ((S.filter (fun p => IsDirectVisible S p (x_t, t))).image (fun p => (p.1, t)))

theorem query_mem_greedyRow (S : Finset Point) (x_t t : ℕ) :
    (x_t, t) ∈ greedyRow S x_t t :=
  Finset.mem_insert_self _ _

theorem snd_eq_of_mem_greedyRow {S : Finset Point} {x_t t : ℕ} {w : Point}
    (hw : w ∈ greedyRow S x_t t) : w.2 = t := by
  rw [greedyRow, Finset.mem_insert] at hw
  rcases hw with rfl | hw
  · rfl
  · rcases Finset.mem_image.mp hw with ⟨p, _, rfl⟩
    rfl

theorem mem_greedyRow_iff {S : Finset Point} {x_t t : ℕ} {w : Point} :
    w ∈ greedyRow S x_t t ↔
      w = (x_t, t) ∨ (w.2 = t ∧ ∃ p ∈ S, p.1 = w.1 ∧ IsDirectVisible S p (x_t, t)) := by
  rcases w with ⟨wx, wy⟩
  rw [greedyRow, Finset.mem_insert]
  refine or_congr_right ?_
  constructor
  · intro hw
    rcases Finset.mem_image.mp hw with ⟨p, hp, heq⟩
    rw [Finset.mem_filter] at hp
    simp only [Prod.mk.injEq] at heq
    exact ⟨heq.2.symm, p, hp.1, heq.1, hp.2⟩
  · rintro ⟨hwy, p, hpS, hp1, hpvis⟩
    refine Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hpvis⟩, ?_⟩
    exact Prod.ext hp1 hwy.symm

theorem disjoint_greedyRow {S : Finset Point} {x_t t : ℕ} (ht : ∀ p ∈ S, p.2 < t) :
    Disjoint S (greedyRow S x_t t) := by
  rw [Finset.disjoint_left]
  intro p hpS hpW
  have hlt := ht p hpS
  have heq := snd_eq_of_mem_greedyRow hpW
  omega

/-! ### Universal Row-Minimality of `greedyRow` -/

private theorem visible_forced_in_row {S W : Finset Point} {t : ℕ}
    (ht : ∀ p ∈ S, p.2 < t) (hW_row : ∀ w ∈ W, w.2 = t)
    (hAS : IsArborallySatisfied (S ∪ W))
    {p : Point} (hpS : p ∈ S) :
    ∀ d : ℕ, ∀ x' : ℕ, max p.1 x' - min p.1 x' = d →
      (x', t) ∈ W → IsDirectVisible S p (x', t) → (p.1, t) ∈ W := by
  rcases p with ⟨px, py⟩
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro x' hd hx'W hvis
    have hp_lt : py < t := ht (px, py) hpS
    have hun : StrictlyUnaligned (px, py) (x', t) := ⟨hvis.1, by dsimp only; omega⟩
    obtain ⟨⟨ux, uy⟩, huSW, hup, hux', hbox⟩ :=
      hAS (px, py) (Finset.mem_union_left _ hpS) (x', t) (Finset.mem_union_right _ hx'W) hun
    rcases Finset.mem_union.mp huSW with huS | huW
    · exact False.elim (hvis.2 (ux, uy) huS hup hbox)
    · have hu2 : uy = t := hW_row (ux, uy) huW
      subst uy
      have hu_ne_x' : ux ≠ x' := fun heq => hux' (Prod.ext heq rfl)
      by_cases hup1 : ux = px
      · subst ux; exact huW
      · unfold InClosedBox at hbox
        dsimp only at hd hbox hvis ⊢
        have hd_lt : max px ux - min px ux < d := by omega
        have hu_vis : IsDirectVisible S (px, py) (ux, t) := by
          refine ⟨Ne.symm hup1, ?_⟩
          rintro ⟨rx, ry⟩ hrS hrp hrbox
          apply hvis.2 (rx, ry) hrS hrp
          unfold InClosedBox at hrbox ⊢
          dsimp only at hrbox ⊢
          omega
        exact ih (max px ux - min px ux) hd_lt ux rfl huW hu_vis

/-- **Universal Row-Minimality Theorem**: For *every* valid online row extension `W` at
timestamp `t` containing `(x_t, t)` such that `S ∪ W` is arborally satisfied,
`greedyRow S x_t t ⊆ W`. -/
theorem greedyRow_subset_of_arborallySatisfied {S W : Finset Point} {x_t t : ℕ}
    (ht : ∀ p ∈ S, p.2 < t) (hW_row : ∀ w ∈ W, w.2 = t)
    (hxW : (x_t, t) ∈ W) (hAS : IsArborallySatisfied (S ∪ W)) :
    greedyRow S x_t t ⊆ W := by
  rintro ⟨wx, wy⟩ hw
  rw [mem_greedyRow_iff] at hw
  rcases hw with hw_eq | ⟨hwy, ⟨px, py⟩, hpS, hp1, hpvis⟩
  · rw [hw_eq]; exact hxW
  · dsimp only at hwy hp1
    subst wy wx
    exact visible_forced_in_row ht hW_row hAS hpS _ x_t rfl hxW hpvis

/-! ### Arboral Soundness of `greedyRow` -/

private theorem greedyRow_satisfies_cross_pair {S : Finset Point} {x_t t : ℕ}
    (hS : IsArborallySatisfied S) (ht : ∀ p ∈ S, p.2 < t)
    {a b : Point} (ha : a ∈ S) (hb : b ∈ greedyRow S x_t t)
    (hab : StrictlyUnaligned a b) :
    ∃ r ∈ S ∪ greedyRow S x_t t, r ≠ a ∧ r ≠ b ∧ InClosedBox r a b := by
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by_⟩
  have ha_lt : ay < t := ht (ax, ay) ha
  have hb2 : by_ = t := snd_eq_of_mem_greedyRow hb
  subst by_
  have hab_x : ax ≠ bx := hab.1
  by_cases hexS : ∃ r ∈ S, r ≠ (ax, ay) ∧ InClosedBox r (ax, ay) (bx, t)
  · obtain ⟨⟨rx, ry⟩, hrS, hra, hbox⟩ := hexS
    have hrb : (rx, ry) ≠ (bx, t) := by
      intro heq
      have hry : ry = t := congrArg Prod.snd heq
      have := ht (rx, ry) hrS
      dsimp only at this
      omega
    exact ⟨(rx, ry), Finset.mem_union_left _ hrS, hra, hrb, hbox⟩
  · have hnoS : ∀ r ∈ S, r ≠ (ax, ay) → ¬ InClosedBox r (ax, ay) (bx, t) :=
      fun r hrS hra hbox => hexS ⟨r, hrS, hra, hbox⟩
    rw [mem_greedyRow_iff] at hb
    rcases hb with hb_eq | ⟨_, ⟨px, py⟩, hpS, hp1, hpvis⟩
    · simp only [Prod.mk.injEq] at hb_eq
      rcases hb_eq with ⟨hbx, _⟩
      subst bx
      have havis : IsDirectVisible S (ax, ay) (x_t, t) := ⟨hab_x, hnoS⟩
      have haW : (ax, t) ∈ greedyRow S x_t t := by
        rw [mem_greedyRow_iff]
        exact Or.inr ⟨rfl, (ax, ay), ha, rfl, havis⟩
      refine ⟨(ax, t), Finset.mem_union_right _ haW, ?_, ?_, ?_⟩
      · intro heq; simp only [Prod.mk.injEq] at heq; omega
      · intro heq; simp only [Prod.mk.injEq] at heq; exact hab_x heq.1
      · unfold InClosedBox; dsimp only; omega
    · dsimp only at hp1
      subst bx
      have hp_lt : py < t := ht (px, py) hpS
      have hp_ne_xt : px ≠ x_t := hpvis.1
      by_cases hxt_eq_a : x_t = ax
      · refine ⟨(x_t, t), Finset.mem_union_right _ (query_mem_greedyRow S x_t t), ?_, ?_, ?_⟩
        · intro heq; simp only [Prod.mk.injEq] at heq; omega
        · intro heq; simp only [Prod.mk.injEq] at heq; omega
        · unfold InClosedBox; dsimp only; omega
      · have h3cases :
            ((ax < x_t ∧ x_t < px) ∨ (px < x_t ∧ x_t < ax)) ∨
            ((px < ax ∧ ax < x_t) ∨ (x_t < ax ∧ ax < px)) ∨
            ((ax < px ∧ px < x_t) ∨ (x_t < px ∧ px < ax)) := by
          omega
        rcases h3cases with hmid_xt | hmid_a | hmid_p
        · refine ⟨(x_t, t), Finset.mem_union_right _ (query_mem_greedyRow S x_t t), ?_, ?_, ?_⟩
          · intro heq; simp only [Prod.mk.injEq] at heq; omega
          · intro heq; simp only [Prod.mk.injEq] at heq; omega
          · unfold InClosedBox; dsimp only; omega
        · by_cases hpy : py ≤ ay
          · exfalso
            apply hpvis.2 (ax, ay) ha (fun h => hab_x (congrArg Prod.fst h))
            unfold InClosedBox; dsimp only; omega
          · have hun_ap : StrictlyUnaligned (ax, ay) (px, py) := ⟨hab_x, by dsimp only; omega⟩
            obtain ⟨⟨qx, qy⟩, hqS, hqa, _, hqbox⟩ := hS (ax, ay) ha (px, py) hpS hun_ap
            exfalso
            apply hnoS (qx, qy) hqS hqa
            unfold InClosedBox at hqbox ⊢
            dsimp only at hqbox ⊢
            omega
        · by_cases hay : ay ≤ py
          · exfalso
            apply hnoS (px, py) hpS (fun h => hab_x (congrArg Prod.fst h).symm)
            unfold InClosedBox; dsimp only; omega
          · have havis : IsDirectVisible S (ax, ay) (x_t, t) := by
              refine ⟨Ne.symm hxt_eq_a, ?_⟩
              rintro ⟨zx, zy⟩ hzS hza hzbox
              unfold InClosedBox at hzbox
              dsimp only at hzbox
              by_cases hz_ab : min ax px ≤ zx ∧ zx ≤ max ax px
              · apply hnoS (zx, zy) hzS hza
                unfold InClosedBox; dsimp only; omega
              · have hzp : (zx, zy) ≠ (px, py) := by
                  intro heq
                  simp only [Prod.mk.injEq] at heq
                  omega
                apply hpvis.2 (zx, zy) hzS hzp
                unfold InClosedBox; dsimp only; omega
            have haW : (ax, t) ∈ greedyRow S x_t t := by
              rw [mem_greedyRow_iff]
              exact Or.inr ⟨rfl, (ax, ay), ha, rfl, havis⟩
            refine ⟨(ax, t), Finset.mem_union_right _ haW, ?_, ?_, ?_⟩
            · intro heq; simp only [Prod.mk.injEq] at heq; omega
            · intro heq; simp only [Prod.mk.injEq] at heq; exact hab_x heq.1
            · unfold InClosedBox; dsimp only; omega

/-- **Arboral Soundness Theorem**: Extending an arborally satisfied prefix `S ⊆ ℕ × [0, t)`
with `greedyRow S x_t t` yields an arborally satisfied set. -/
theorem IsArborallySatisfied.union_greedyRow {S : Finset Point} {x_t t : ℕ}
    (hS : IsArborallySatisfied S) (ht : ∀ p ∈ S, p.2 < t) :
    IsArborallySatisfied (S ∪ greedyRow S x_t t) := by
  intro a ha b hb hab
  rcases Finset.mem_union.mp ha with haS | haW <;>
  rcases Finset.mem_union.mp hb with hbS | hbW
  · obtain ⟨r, hrS, hra, hrb, hbox⟩ := hS a haS b hbS hab
    exact ⟨r, Finset.mem_union_left _ hrS, hra, hrb, hbox⟩
  · exact greedyRow_satisfies_cross_pair hS ht haS hbW hab
  · obtain ⟨r, hrSW, hrb, hra, hbox⟩ :=
      greedyRow_satisfies_cross_pair hS ht hbS haW hab.symm
    exact ⟨r, hrSW, hra, hrb, (inClosedBox_comm r a b).mpr hbox⟩
  · exfalso
    have ha2 := snd_eq_of_mem_greedyRow haW
    have hb2 := snd_eq_of_mem_greedyRow hbW
    exact hab.2 (ha2.trans hb2.symm)

/-! ### Executable Multi-Step Online Geometric Greedy (`greedyExec`) -/

/-- Convert a sequence of requested keys `xs : List ℕ` into space-time points. -/
def queryPoints (xs : List ℕ) : Finset Point :=
  (Finset.range xs.length).attach.image
    (fun ⟨t, ht⟩ => (xs[t]'(Finset.mem_range.mp ht), t))

/-- Prefix execution of Online Geometric Greedy up to step `k`. -/
def greedyPrefix (xs : List ℕ) : ℕ → Finset Point
  | 0 => ∅
  | t + 1 =>
      let prev := greedyPrefix xs t
      if ht : t < xs.length then
        prev ∪ greedyRow prev xs[t] t
      else
        prev

/-- Complete execution of Online Geometric Greedy (`GreedyFuture`) on `xs`. -/
def greedyExec (xs : List ℕ) : Finset Point :=
  greedyPrefix xs xs.length

/-- Total point-cost of Online Geometric Greedy on `xs`. -/
def greedyCost (xs : List ℕ) : ℕ :=
  (greedyExec xs).card

theorem snd_lt_of_mem_greedyPrefix (xs : List ℕ) :
    ∀ t : ℕ, ∀ p ∈ greedyPrefix xs t, p.2 < t
  | 0, p, hp => by simp [greedyPrefix] at hp
  | t + 1, p, hp => by
      simp only [greedyPrefix] at hp
      split_ifs at hp with ht
      · rcases Finset.mem_union.mp hp with hp_prev | hp_row
        · have := snd_lt_of_mem_greedyPrefix xs t p hp_prev
          omega
        · have := snd_eq_of_mem_greedyRow hp_row
          omega
      · have := snd_lt_of_mem_greedyPrefix xs t p hp
        omega

theorem isArborallySatisfied_greedyPrefix (xs : List ℕ) :
    ∀ t : ℕ, IsArborallySatisfied (greedyPrefix xs t)
  | 0 => isArborallySatisfied_empty
  | t + 1 => by
      simp only [greedyPrefix]
      split_ifs with ht
      · exact (isArborallySatisfied_greedyPrefix xs t).union_greedyRow
          (snd_lt_of_mem_greedyPrefix xs t)
      · exact isArborallySatisfied_greedyPrefix xs t

/-- **Soundness of `greedyExec`**. -/
theorem isArborallySatisfied_greedyExec (xs : List ℕ) :
    IsArborallySatisfied (greedyExec xs) :=
  isArborallySatisfied_greedyPrefix xs xs.length

private theorem greedyPrefix_mono_step (xs : List ℕ) (t : ℕ) :
    greedyPrefix xs t ⊆ greedyPrefix xs (t + 1) := by
  simp only [greedyPrefix]
  split_ifs
  · exact Finset.subset_union_left
  · exact Finset.Subset.refl _

private theorem greedyPrefix_mono (xs : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    greedyPrefix xs a ⊆ greedyPrefix xs b := by
  induction hab with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (greedyPrefix_mono_step xs _)

theorem queryPoints_subset_greedyExec (xs : List ℕ) :
    queryPoints xs ⊆ greedyExec xs := by
  intro p hp
  unfold queryPoints at hp
  rcases Finset.mem_image.mp hp with ⟨⟨t, ht_mem⟩, _, rfl⟩
  have ht : t < xs.length := Finset.mem_range.mp ht_mem
  have hmem_step : (xs[t], t) ∈ greedyPrefix xs (t + 1) := by
    simp only [greedyPrefix, ht, ↓reduceDIte]
    exact Finset.mem_union_right _ (query_mem_greedyRow _ _ _)
  exact greedyPrefix_mono xs (Nat.succ_le_of_lt ht) hmem_step

/-- **Online Feasibility Bound**: `geoOpt (queryPoints xs) ≤ greedyCost xs`. -/
theorem geoOpt_le_greedyCost (xs : List ℕ) :
    geoOpt (queryPoints xs) ≤ greedyCost xs :=
  geoOpt_le_card (queryPoints_subset_greedyExec xs) (isArborallySatisfied_greedyExec xs)

end Essay
