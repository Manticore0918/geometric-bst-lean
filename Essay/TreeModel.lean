module

public import Essay.GeometricGreedy

@[expose] public section

/-!
# Chapter 3: Operational Binary Search Trees, Rotations, and Tree-to-Geometry Equivalence

Chapters 1–2 developed the planar theory of arborally satisfied point sets axiomatically.
This module closes the foundational bridge back to pointer-based data structures by
formalizing concrete inductive Binary Search Trees (`BST`), left/right pointer rotations
(`rotLeft`, `rotRight`), root-connected subtree accesses, and **Demaine, Harmon, Iacono,
Kane, and Pătraşcu's Operational-to-Geometric Soundness Theorem** (SODA 2009, Lemma 2.1):

## Main Definitions & Theorems
1. `Essay.BST`, `BST.IsValid`, `BST.rotRight`, `BST.rotLeft`: Concrete binary search trees
   with machine-checked key preservation and BST search-order preservation under rotations.
2. `Essay.BST.dichotomy_lt` & `dichotomy_gt`: Fundamental structural dichotomy of valid BSTs:
   for any `a < b` in `T`, either `a` lies in `b`'s subtree or `b` has an ancestor `w ∈ [a, b)`.
3. `Essay.ValidBSTExec` & `Essay.isArborallySatisfied_bstTrace`: Every valid dynamic BST
   execution rearranging root-connected touched subtrees generates an **arborally satisfied**
   space-time trace.
4. `Essay.geoOpt_le_bstExec_cost`: Unconstrained `geoOpt (queryPoints xs)` lower-bounds the
   total node-touch cost `∑ t, |U_t|` of every valid dynamic BST algorithm serving `xs`.
-/

namespace Essay

/-- Inductive pointer-style Binary Search Tree over `ℕ` keys. -/
inductive BST : Type
  | leaf : BST
  | node (left : BST) (key : ℕ) (right : BST) : BST
  deriving DecidableEq, Repr

namespace BST

/-- Finite set of keys stored in a `BST`. -/
def keys : BST → Finset ℕ
  | .leaf => ∅
  | .node l k r => insert k (l.keys ∪ r.keys)

/-- Standard Binary Search Tree ordering invariant: all keys in `left` are `< key` and all
keys in `right` are `> key`, recursively. -/
def IsValid : BST → Prop
  | .leaf => True
  | .node l k r =>
      l.IsValid ∧ r.IsValid ∧ (∀ x ∈ l.keys, x < k) ∧ (∀ x ∈ r.keys, k < x)

instance instDecidableIsValid : (t : BST) → Decidable t.IsValid
  | .leaf => isTrue trivial
  | .node l k r => by
      unfold IsValid
      letI := instDecidableIsValid l
      letI := instDecidableIsValid r
      infer_instance

/-! ### Left and Right Tree Rotations -/

/-- Right rotation at the root: `(a, x, (b, y, c)) ← ((a, x, b), y, c)`. -/
def rotRight : BST → BST
  | .node (.node a x b) y c => .node a x (.node b y c)
  | t => t

/-- Left rotation at the root: `((a, x, b), y, c) ← (a, x, (b, y, c))`. -/
def rotLeft : BST → BST
  | .node a x (.node b y c) => .node (.node a x b) y c
  | t => t

@[simp]
theorem keys_rotRight (t : BST) : t.rotRight.keys = t.keys := by
  cases t with
  | leaf => rfl
  | node l y c =>
      cases l with
      | leaf => rfl
      | node a x b =>
          ext z
          simp only [rotRight, keys, Finset.mem_insert, Finset.mem_union]
          tauto

@[simp]
theorem keys_rotLeft (t : BST) : t.rotLeft.keys = t.keys := by
  cases t with
  | leaf => rfl
  | node a x r =>
      cases r with
      | leaf => rfl
      | node b y c =>
          ext z
          simp only [rotLeft, keys, Finset.mem_insert, Finset.mem_union]
          tauto

@[simp]
theorem rotLeft_rotRight (a b c : BST) (x y : ℕ) :
    (BST.node (.node a x b) y c).rotRight.rotLeft = .node (.node a x b) y c :=
  rfl

@[simp]
theorem rotRight_rotLeft (a b c : BST) (x y : ℕ) :
    (BST.node a x (.node b y c)).rotLeft.rotRight = .node a x (.node b y c) :=
  rfl

/-- **Rotation Validity (Right)**: Right rotation preserves the BST ordering invariant. -/
theorem IsValid.rotRight {t : BST} (h : t.IsValid) : t.rotRight.IsValid := by
  cases t with
  | leaf => exact trivial
  | node l y c =>
      cases l with
      | leaf => exact h
      | node a x b =>
          obtain ⟨⟨ha, hb, hax, hbx⟩, hc, hly, hcy⟩ := h
          have hxy : x < y := hly x (by simp [keys])
          refine ⟨ha, ⟨hb, hc, ?_, hcy⟩, hax, ?_⟩
          · intro z hz
            exact hly z (by simp [keys, hz])
          · intro z hz
            simp only [keys, Finset.mem_insert, Finset.mem_union] at hz
            rcases hz with rfl | hzb | hzc
            · exact hxy
            · exact hbx z hzb
            · have := hcy z hzc; omega

/-- **Rotation Validity (Left)**: Left rotation preserves the BST ordering invariant. -/
theorem IsValid.rotLeft {t : BST} (h : t.IsValid) : t.rotLeft.IsValid := by
  cases t with
  | leaf => exact trivial
  | node a x r =>
      cases r with
      | leaf => exact h
      | node b y c =>
          obtain ⟨ha, ⟨hb, hc, hby, hcy⟩, hax, hxr⟩ := h
          have hxy : x < y := hxr y (by simp [keys])
          refine ⟨⟨ha, hb, hax, ?_⟩, hc, ?_, hcy⟩
          · intro z hz
            exact hxr z (by simp [keys, hz])
          · intro z hz
            simp only [keys, Finset.mem_insert, Finset.mem_union] at hz
            rcases hz with rfl | hza | hzb
            · exact hxy
            · have := hax z hza; omega
            · exact hby z hzb

/-! ### Subtree Keys and the Ancestor–Descendant Interval Dichotomy -/

/-- Keys contained in the subtree rooted at key `v` within `T` (empty if `v ∉ T.keys`). -/
def subtreeKeys : BST → ℕ → Finset ℕ
  | .leaf, _ => ∅
  | .node l k r, v =>
      if v = k then insert k (l.keys ∪ r.keys)
      else if v < k then l.subtreeKeys v
      else r.subtreeKeys v

theorem subtreeKeys_subset_keys : ∀ (t : BST) (v : ℕ), t.subtreeKeys v ⊆ t.keys
  | .leaf, _ => Finset.Subset.refl ∅
  | .node l k r, v => by
      simp only [subtreeKeys, keys]
      split_ifs with hvk hlt
      · exact Finset.Subset.refl _
      · intro z hz
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (subtreeKeys_subset_keys l v hz))
      · intro z hz
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (subtreeKeys_subset_keys r v hz))

theorem self_mem_subtreeKeys :
    ∀ {t : BST} {v : ℕ}, t.IsValid → v ∈ t.keys → v ∈ t.subtreeKeys v
  | .leaf, _, _, hv => by simp [keys] at hv
  | .node l k r, v, ⟨hl, hr, hlk, hrk⟩, hv => by
      simp only [keys, Finset.mem_insert, Finset.mem_union] at hv
      rcases hv with rfl | hvl | hvr
      · simp [subtreeKeys]
      · have hlt : v < k := hlk v hvl
        have hne : v ≠ k := by omega
        simp only [subtreeKeys, hne, hlt, ↓reduceIte]
        exact self_mem_subtreeKeys hl hvl
      · have hgt : k < v := hrk v hvr
        have hne : v ≠ k := by omega
        have hnotlt : ¬ (v < k) := by omega
        simp only [subtreeKeys, hne, hnotlt, ↓reduceIte]
        exact self_mem_subtreeKeys hr hvr

/-- **Left BST Interval Dichotomy**: In any valid BST `t`, for keys `a, b ∈ t.keys` with
`a < b`, either `a` is a descendant of `b`, or `b` has an ancestor `w` in `[a, b)`. -/
theorem dichotomy_lt :
    ∀ {t : BST} {a b : ℕ}, t.IsValid → a ∈ t.keys → b ∈ t.keys → a < b →
      a ∈ t.subtreeKeys b ∨ ∃ w ∈ t.keys, b ∈ t.subtreeKeys w ∧ a ≤ w ∧ w < b
  | .leaf, _, _, _, ha, _, _ => by simp [keys] at ha
  | .node l k r, a, b, ⟨hl, hr, hlk, hrk⟩, ha, hb, hab => by
      have ha_cases : a = k ∨ a ∈ l.keys ∨ a ∈ r.keys := by
        simpa [keys, Finset.mem_insert, Finset.mem_union] using ha
      have hb_cases : b = k ∨ b ∈ l.keys ∨ b ∈ r.keys := by
        simpa [keys, Finset.mem_insert, Finset.mem_union] using hb
      rcases hb_cases with rfl | hbl | hbr
      · left
        simpa [subtreeKeys, keys] using ha
      · have hbk : b < k := hlk b hbl
        have hak : a < k := by omega
        have hal : a ∈ l.keys := by
          rcases ha_cases with rfl | hal | har
          · omega
          · exact hal
          · have := hrk a har; omega
        have hb_ne : b ≠ k := by omega
        rcases dichotomy_lt hl hal hbl hab with ha_sub | ⟨w, hwl, hb_sub, haw, hwb⟩
        · left
          simpa [subtreeKeys, hb_ne, hbk] using ha_sub
        · right
          have hwk : w < k := hlk w hwl
          have hw_ne : w ≠ k := by omega
          refine ⟨w, by simp [keys, hwl], ?_, haw, hwb⟩
          simpa [subtreeKeys, hw_ne, hwk] using hb_sub
      · have hkb : k < b := hrk b hbr
        by_cases hak : a ≤ k
        · right
          refine ⟨k, by simp [keys], ?_, hak, hkb⟩
          simpa [subtreeKeys, keys] using hb
        · have hka : k < a := by omega
          have har : a ∈ r.keys := by
            rcases ha_cases with rfl | hal | har
            · omega
            · have := hlk a hal; omega
            · exact har
          have hb_ne : b ≠ k := by omega
          have hb_not_lt : ¬ (b < k) := by omega
          rcases dichotomy_lt hr har hbr hab with ha_sub | ⟨w, hwr, hb_sub, haw, hwb⟩
          · left
            simpa [subtreeKeys, hb_ne, hb_not_lt] using ha_sub
          · right
            have hkw : k < w := hrk w hwr
            have hw_ne : w ≠ k := by omega
            have hw_not_lt : ¬ (w < k) := by omega
            refine ⟨w, by simp [keys, hwr], ?_, haw, hwb⟩
            simpa [subtreeKeys, hw_ne, hw_not_lt] using hb_sub

/-- **Right BST Interval Dichotomy**: Symmetric counterpart for `b < a`. -/
theorem dichotomy_gt :
    ∀ {t : BST} {a b : ℕ}, t.IsValid → a ∈ t.keys → b ∈ t.keys → b < a →
      a ∈ t.subtreeKeys b ∨ ∃ w ∈ t.keys, b ∈ t.subtreeKeys w ∧ b < w ∧ w ≤ a
  | .leaf, _, _, _, ha, _, _ => by simp [keys] at ha
  | .node l k r, a, b, ⟨hl, hr, hlk, hrk⟩, ha, hb, hba => by
      have ha_cases : a = k ∨ a ∈ l.keys ∨ a ∈ r.keys := by
        simpa [keys, Finset.mem_insert, Finset.mem_union] using ha
      have hb_cases : b = k ∨ b ∈ l.keys ∨ b ∈ r.keys := by
        simpa [keys, Finset.mem_insert, Finset.mem_union] using hb
      rcases hb_cases with rfl | hbl | hbr
      · left
        simpa [subtreeKeys, keys] using ha
      · have hbk : b < k := hlk b hbl
        by_cases hka : k ≤ a
        · right
          refine ⟨k, by simp [keys], ?_, hbk, hka⟩
          simpa [subtreeKeys, keys] using hb
        · have hak : a < k := by omega
          have hal : a ∈ l.keys := by
            rcases ha_cases with rfl | hal | har
            · omega
            · exact hal
            · have := hrk a har; omega
          have hb_ne : b ≠ k := by omega
          rcases dichotomy_gt hl hal hbl hba with ha_sub | ⟨w, hwl, hb_sub, hbw, hwa⟩
          · left
            simpa [subtreeKeys, hb_ne, hbk] using ha_sub
          · right
            have hwk : w < k := hlk w hwl
            have hw_ne : w ≠ k := by omega
            refine ⟨w, by simp [keys, hwl], ?_, hbw, hwa⟩
            simpa [subtreeKeys, hw_ne, hwk] using hb_sub
      · have hkb : k < b := hrk b hbr
        have hka : k < a := by omega
        have har : a ∈ r.keys := by
          rcases ha_cases with rfl | hal | har
          · omega
          · have := hlk a hal; omega
          · exact har
        have hb_ne : b ≠ k := by omega
        have hb_not_lt : ¬ (b < k) := by omega
        rcases dichotomy_gt hr har hbr hba with ha_sub | ⟨w, hwr, hb_sub, hbw, hwa⟩
        · left
          simpa [subtreeKeys, hb_ne, hb_not_lt] using ha_sub
        · right
          have hkw : k < w := hrk w hwr
          have hw_ne : w ≠ k := by omega
          have hw_not_lt : ¬ (w < k) := by omega
          refine ⟨w, by simp [keys, hwr], ?_, hbw, hwa⟩
          simpa [subtreeKeys, hw_ne, hw_not_lt] using hb_sub

/-- A subset `U ⊆ t.keys` is **root-connected** (`IsUpwardClosed`) if touching any key `x ∈ U`
also touches every ancestor `w` whose subtree contains `x` (including the root of `t`). -/
def IsUpwardClosed (t : BST) (U : Finset ℕ) : Prop :=
  ∀ w ∈ t.keys, ∀ x ∈ t.subtreeKeys w, x ∈ U → w ∈ U

theorem root_mem_of_isUpwardClosed {l r : BST} {k : ℕ} {U : Finset ℕ}
    (hsub : U ⊆ (BST.node l k r).keys) (hne : U.Nonempty)
    (hup : (BST.node l k r).IsUpwardClosed U) :
    k ∈ U := by
  obtain ⟨x, hxU⟩ := hne
  have hx_keys : x ∈ (BST.node l k r).keys := hsub hxU
  exact hup k (by simp [keys]) x (by simpa [subtreeKeys, keys] using hx_keys) hxU

/-- If `U` is upward-closed in `t`, `a ∈ U`, and `b ∈ t.keys \ U`, then `a` cannot lie in
`t.subtreeKeys b`. -/
theorem not_mem_subtreeKeys_of_upwardClosed {t : BST} {U : Finset ℕ} {a b : ℕ}
    (hup : t.IsUpwardClosed U) (hb_keys : b ∈ t.keys) (haU : a ∈ U) (hb_notU : b ∉ U) :
    a ∉ t.subtreeKeys b :=
  fun ha_sub => hb_notU (hup b hb_keys a ha_sub haU)

end BST

/-! ### Dynamic BST Executions and Demaine et al.'s Soundness Theorem -/

/-- A valid `m`-step dynamic BST execution over key universe `K`:
1. Every tree `Ts t` (`t ≤ m`) is a valid BST with key set `K`;
2. At each step `t < m`, the touched node set `Us t ⊆ K` is root-connected in `Ts t`;
3. Every untouched node `v ∈ K \ Us t` preserves its exact descendant set into `Ts (t + 1)`. -/
structure ValidBSTExec (m : ℕ) (K : Finset ℕ) (Ts : ℕ → BST) (Us : ℕ → Finset ℕ) : Prop where
  trees_valid : ∀ t ≤ m, (Ts t).IsValid ∧ (Ts t).keys = K
  touched_upward : ∀ t < m, Us t ⊆ K ∧ (Ts t).IsUpwardClosed (Us t)
  untouched_preserved : ∀ t < m, ∀ v ∈ K, v ∉ Us t →
    (Ts (t + 1)).subtreeKeys v = (Ts t).subtreeKeys v

/-- Space-time trace `⋃_{t=0}^{m-1} (Us t × {t})` of a dynamic BST execution. -/
def bstTrace (m : ℕ) (Us : ℕ → Finset ℕ) : Finset Point :=
  (Finset.range m).biUnion (fun t => (Us t).image (fun x => (x, t)))

theorem mem_bstTrace_iff {m : ℕ} {Us : ℕ → Finset ℕ} {p : Point} :
    p ∈ bstTrace m Us ↔ p.2 < m ∧ p.1 ∈ Us p.2 := by
  rcases p with ⟨px, pt⟩
  dsimp only
  rw [bstTrace, Finset.mem_biUnion]
  constructor
  · rintro ⟨t, ht_mem, hp_img⟩
    rcases Finset.mem_image.mp hp_img with ⟨x, hxU, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨Finset.mem_range.mp ht_mem, hxU⟩
  · rintro ⟨ht, hxU⟩
    exact ⟨pt, Finset.mem_range.mpr ht, Finset.mem_image_of_mem _ hxU⟩

theorem card_bstTrace (m : ℕ) (Us : ℕ → Finset ℕ) :
    (bstTrace m Us).card = ∑ t ∈ Finset.range m, (Us t).card := by
  unfold bstTrace
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl ?_
    intro t _
    exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  · intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
    simp only [Prod.mk.injEq] at heq
    exact hne heq.2.symm

private theorem untouched_subtree_invariant {m : ℕ} {K : Finset ℕ}
    {Ts : ℕ → BST} {Us : ℕ → Finset ℕ} (hexec : ValidBSTExec m K Ts Us)
    {b : ℕ} (hbK : b ∈ K) {t₁ : ℕ} :
    ∀ t₂ : ℕ, t₁ ≤ t₂ → t₂ ≤ m → (∀ s, t₁ ≤ s → s < t₂ → b ∉ Us s) →
      (Ts t₂).subtreeKeys b = (Ts t₁).subtreeKeys b := by
  intro t₂ hle
  induction hle with
  | refl => intros; rfl
  | @step t₂ hle ih =>
      intro ht₂_m hnotU
      have ht₂_lt : t₂ < m := by omega
      have hb_not_t₂ : b ∉ Us t₂ := hnotU t₂ hle (by omega)
      rw [hexec.untouched_preserved t₂ ht₂_lt b hbK hb_not_t₂]
      exact ih (by omega) (fun s hs₁ hs₂ => hnotU s hs₁ (by omega))

private theorem bstTrace_satisfies_ordered {m : ℕ} {K : Finset ℕ}
    {Ts : ℕ → BST} {Us : ℕ → Finset ℕ} (hexec : ValidBSTExec m K Ts Us)
    {p q : Point} (hp : p ∈ bstTrace m Us) (hq : q ∈ bstTrace m Us)
    (ht_lt : p.2 < q.2) (hx_ne : p.1 ≠ q.1) :
    ∃ r ∈ bstTrace m Us, r ≠ p ∧ r ≠ q ∧ InClosedBox r p q := by
  rcases p with ⟨a, t₁⟩
  rcases q with ⟨b, t₂⟩
  dsimp only at ht_lt hx_ne
  rw [mem_bstTrace_iff] at hp hq
  dsimp only at hp hq
  obtain ⟨ht₁_m, ha_U1⟩ := hp
  obtain ⟨ht₂_m, hb_U2⟩ := hq
  have haK : a ∈ K := (hexec.touched_upward t₁ ht₁_m).1 ha_U1
  have hbK : b ∈ K := (hexec.touched_upward t₂ ht₂_m).1 hb_U2
  by_contra hno_ex
  have hno : ∀ r ∈ bstTrace m Us, r ≠ (a, t₁) → r ≠ (b, t₂) → ¬ InClosedBox r (a, t₁) (b, t₂) :=
    fun r hr hrp hrq hbox => hno_ex ⟨r, hr, hrp, hrq, hbox⟩
  -- For every s in [t₁, t₂), b cannot be touched at step s
  have hb_untouched : ∀ s, t₁ ≤ s → s < t₂ → b ∉ Us s := by
    intro s hs₁ hs₂ hb_Us
    have hbs_mem : (b, s) ∈ bstTrace m Us := by
      rw [mem_bstTrace_iff]
      exact ⟨by omega, hb_Us⟩
    apply hno (b, s) hbs_mem
    · intro heq; simp only [Prod.mk.injEq] at heq; exact hx_ne.symm heq.1
    · intro heq; simp only [Prod.mk.injEq] at heq; omega
    · unfold InClosedBox; dsimp only; omega
  -- In Ts t₁, a cannot lie in b's subtree (else b ∈ Us t₁ by upward closure!)
  have ha_not_sub1 : a ∉ (Ts t₁).subtreeKeys b :=
    BST.not_mem_subtreeKeys_of_upwardClosed (hexec.touched_upward t₁ ht₁_m).2
      ((hexec.trees_valid t₁ (by omega)).2 ▸ hbK) ha_U1 (hb_untouched t₁ le_rfl ht_lt)
  -- Transport non-descendance from t₁ to t₂
  have hsub_eq : (Ts t₂).subtreeKeys b = (Ts t₁).subtreeKeys b :=
    untouched_subtree_invariant hexec hbK t₂ (by omega) (by omega) hb_untouched
  have ha_not_sub2 : a ∉ (Ts t₂).subtreeKeys b := hsub_eq ▸ ha_not_sub1
  -- Apply BST Interval Dichotomy at Ts t₂
  obtain ⟨hval2, hkeys2⟩ := hexec.trees_valid t₂ (by omega)
  have ha_k2 : a ∈ (Ts t₂).keys := hkeys2 ▸ haK
  have hb_k2 : b ∈ (Ts t₂).keys := hkeys2 ▸ hbK
  rcases lt_or_gt_of_ne hx_ne with hab | hba
  · rcases BST.dichotomy_lt hval2 ha_k2 hb_k2 hab with ha_sub2 | ⟨w, hw_k2, hb_subw, haw, hwb⟩
    · exact ha_not_sub2 ha_sub2
    · have hw_U2 : w ∈ Us t₂ :=
        (hexec.touched_upward t₂ ht₂_m).2 w hw_k2 b hb_subw hb_U2
      have hw_mem : (w, t₂) ∈ bstTrace m Us := by
        rw [mem_bstTrace_iff]; exact ⟨ht₂_m, hw_U2⟩
      apply hno (w, t₂) hw_mem
      · intro heq; simp only [Prod.mk.injEq] at heq; omega
      · intro heq; simp only [Prod.mk.injEq] at heq; omega
      · unfold InClosedBox; dsimp only; omega
  · rcases BST.dichotomy_gt hval2 ha_k2 hb_k2 hba with ha_sub2 | ⟨w, hw_k2, hb_subw, hbw, hwa⟩
    · exact ha_not_sub2 ha_sub2
    · have hw_U2 : w ∈ Us t₂ :=
        (hexec.touched_upward t₂ ht₂_m).2 w hw_k2 b hb_subw hb_U2
      have hw_mem : (w, t₂) ∈ bstTrace m Us := by
        rw [mem_bstTrace_iff]; exact ⟨ht₂_m, hw_U2⟩
      apply hno (w, t₂) hw_mem
      · intro heq; simp only [Prod.mk.injEq] at heq; omega
      · intro heq; simp only [Prod.mk.injEq] at heq; omega
      · unfold InClosedBox; dsimp only; omega

/-- **Demaine et al.'s Operational-to-Geometric Soundness Theorem**: The space-time trace
of *every* valid dynamic BST execution is arborally satisfied. -/
theorem isArborallySatisfied_bstTrace {m : ℕ} {K : Finset ℕ}
    {Ts : ℕ → BST} {Us : ℕ → Finset ℕ} (hexec : ValidBSTExec m K Ts Us) :
    IsArborallySatisfied (bstTrace m Us) := by
  intro p hp q hq hpq
  rcases lt_or_gt_of_ne hpq.2 with hlt | hgt
  · exact bstTrace_satisfies_ordered hexec hp hq hlt hpq.1
  · obtain ⟨r, hr, hrq, hrp, hbox⟩ :=
      bstTrace_satisfies_ordered hexec hq hp hgt hpq.1.symm
    exact ⟨r, hr, hrp, hrq, (inClosedBox_comm r p q).mpr hbox⟩

/-- **Fundamental Lower-Bound Bridge (`geoOpt_le_bstExec_cost`)**: For every valid dynamic
BST execution serving request sequence `xs`, `geoOpt (queryPoints xs)` never exceeds the
total number of nodes touched across all `xs.length` steps. -/
theorem geoOpt_le_bstExec_cost {xs : List ℕ} {K : Finset ℕ}
    {Ts : ℕ → BST} {Us : ℕ → Finset ℕ}
    (hexec : ValidBSTExec xs.length K Ts Us)
    (hserve : ∀ (t : ℕ) (ht : t < xs.length), xs[t]'ht ∈ Us t) :
    geoOpt (queryPoints xs) ≤ ∑ t ∈ Finset.range xs.length, (Us t).card := by
  have hsub : queryPoints xs ⊆ bstTrace xs.length Us := by
    intro p hp
    unfold queryPoints at hp
    rcases Finset.mem_image.mp hp with ⟨⟨t, ht_mem⟩, _, rfl⟩
    have ht : t < xs.length := Finset.mem_range.mp ht_mem
    rw [mem_bstTrace_iff]
    exact ⟨ht, hserve t ht⟩
  rw [← card_bstTrace xs.length Us]
  exact geoOpt_le_card hsub (isArborallySatisfied_bstTrace hexec)

end Essay
