# Mechanized Geometry of Binary Search Trees in Lean 4

Complete 5-chapter interactive-theorem-prover formalization of the **Geometry of Binary Search Trees** (Demaine, Harmon, Iacono, Kane, and Pătraşcu, SODA 2009; Wilber, SICOMP 1989), developed in **Lean 4 (`v4.36.0`)** with **Mathlib (`v4.36.0`)**, containing **zero `sorry`s** and **zero custom axioms**.

## 5-Chapter Architecture (`Essay/`)

* **Chapter 1 — Foundations & Symmetries (`Essay/ArboralBasic.lean`)**: Planar space-time points, decidable arboral satisfaction (`IsArborallySatisfied`), hereditary 2D box/time-window closure (`filter_box`, `filter_timeIcc`), dihedral symmetries (`swapSet`, `reflectTime`), strictly monotone coordinate embeddings (`isArborallySatisfied_mapCoord_iff`), Key–Time Inversion (`geoOpt_swapSet`), and Time-Window Superadditivity (`geoOpt_time_split`).
* **Chapter 2 — Steiner-Free Localization & Online Geometric Greedy (`Essay/CoordinateCollapse.lean`, `Essay/GeometricGreedy.lean`)**: Adjacent-Gap Column Collapse (`IsArborallySatisfied.collapseCol`), Steiner-Free Grid Localization (`exists_activeGrid_arboral_opt`), constructive computability bridge (`geoOpt_eq_computableGeoOpt`), and Online Geometric Greedy (`GreedyFuture`) Universal Row-Minimality (`greedyRow_subset_of_arborallySatisfied`) + Arboral Soundness (`IsArborallySatisfied.union_greedyRow`).
* **Chapter 3 — Operational BSTs, Rotations & Geometric Equivalence (`Essay/TreeModel.lean`)**: Inductive pointer-based `BST`, key and ordering preservation of `rotRight`/`rotLeft`, BST Ancestor–Descendant Interval Dichotomy (`dichotomy_lt`, `dichotomy_gt`), and Demaine et al.'s Operational-to-Geometric Soundness Theorem (`isArborallySatisfied_bstTrace`, `geoOpt_le_bstExec_cost`).
* **Chapter 4 — Box-Packing, Wilber's Bound & Dual Myopia Thresholds (`Essay/LowerBounds.lean`, `Essay/WilberLowerBound.lean`)**: Punctured-Disjoint Empty-Box Lower Bound, exact monotone chain cost `2n - 1` (`geoOpt_monotoneChain`), `2143` monochrome shared-pierce audit (`plusConfig_same_sign_shared_pierce`), 2D Box-Packing Superadditivity (`geoOpt_box_packing`), Wilber's Paired Split-Alternation Bound (`wilber_paired_alternation_bound`), and 2-Key Tightness & Greedy Optimality (`twoKey_wilber_and_greedy_tight`).
* **Chapter 5 — Direct-Sum Algebra, Corner-Bridge Linearity & True Permutation Separations (`Essay/ExtremalSeparations.lean`, `Essay/PermutationTheory.lean`)**: Order-isomorphism invariance (`geoOpt_mapCoord`), length-`≤ 2` optimality, complete `S_3` & `n = 4` extremal census, periodic 3-key separation `6k` vs. `5k` (`periodicV_exact_separation`), One-Point Corner-Bridge Composition (`arborallySatisfied_corner_bridge`), and repetition-free True Permutation Separation `12k - 3` vs. `≤ 11k - 3` on `combPermList k ∈ S_{4k}` (`true_permutation_separation`).
* **Manuscripts (`paper/`)**: `paper/main.tex` (English monograph) and `paper/paper_zh.md` (5-chapter Chinese dissertation text).

## Verification

```bash
lake build
```
