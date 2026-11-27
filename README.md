# Mechanized Geometry of Binary Search Trees in Lean 4

First interactive-theorem-prover formalization of the **Geometry of Binary Search Trees** (Demaine, Harmon, Iacono, Kane, and Pătraşcu, SODA 2009; Wilber, SICOMP 1989; Lucas, 1988; Munro, ESA 2000), developed in **Lean 4 (`v4.36.0`)** with **Mathlib (`v4.36.0`)** across **8 core modules (`4,073` lines in `Essay/`, `4,083` lines total)**, with **zero `sorry`s** and **zero custom axioms**.

## Repository Structure (`Essay/`)

* **Foundations & Symmetries (`Essay/ArboralBasic.lean`, 427 lines)** — Planar space-time points, decidable arboral satisfaction (`IsArborallySatisfied`), hereditary 2D box/time-window closure (`IsArborallySatisfied.filter_box`, `filter_timeIcc`), dihedral symmetries (`swapSet`, `IsArborallySatisfied.reflectTime`), strictly monotone coordinate embeddings (`isArborallySatisfied_mapCoord_iff`), Key–Time Inversion (`geoOpt_swapSet`), and Time-Window Superadditivity (`geoOpt_time_split`).
* **Steiner-Free Localization & Online Geometric Greedy (`Essay/CoordinateCollapse.lean`, 410 lines; `Essay/GeometricGreedy.lean`, 313 lines)** — Closer-preimage Adjacent-Gap Column Collapse (`IsArborallySatisfied.collapseCol`), Steiner-Free Grid Localization (`exists_activeGrid_arboral_opt`), constructive computability bridge (`geoOpt_eq_computableGeoOpt`), and Online Geometric Greedy (`GreedyFuture`) via `IsDirectVisible` with Universal Row-Minimality (`greedyRow_subset_of_arborallySatisfied`) and Arboral Soundness (`IsArborallySatisfied.union_greedyRow`).
* **Operational BSTs & Trace Soundness (`Essay/TreeModel.lean`, 461 lines)** — Inductive pointer-based `BST`, key and ordering preservation of `rotRight`/`rotLeft` (`BST.IsValid.rotRight`, `BST.IsValid.rotLeft`), BST Ancestor–Descendant Interval Dichotomy (`BST.dichotomy_lt`, `BST.dichotomy_gt`), upward-closed non-descendance (`BST.not_mem_subtreeKeys_of_upwardClosed`), and Demaine et al.'s Operational-to-Geometric Trace Soundness Theorem (`isArborallySatisfied_bstTrace`, `geoOpt_le_bstExec_cost`).
* **Box-Packing, Single-Split Alternation Bounds & Dual Thresholds (`Essay/LowerBounds.lean`, 279 lines; `Essay/WilberLowerBound.lean`, 402 lines)** — Punctured-Disjoint Empty-Box Lower Bound (`geoOpt_ge_card_add_disjoint_boxes`), exact monotone chain cost `2n - 1` (`geoOpt_monotoneChain`), `2143` monochrome shared-pierce audit (`plusConfig_same_sign_shared_pierce`), 2D Box-Packing Superadditivity (`geoOpt_box_packing`), Single-Split Time-Disjoint Wilber Alternation Bound (`wilber_paired_alternation_bound`), and 2-Key Tightness & Greedy Optimality (`twoKey_wilber_and_greedy_tight`).
* **Corner-Bridge Linearity & True Permutation Separations (`Essay/ExtremalSeparations.lean`, 842 lines; `Essay/PermutationTheory.lean`, 939 lines)** — Order-isomorphism invariance (`geoOpt_mapCoord`), length-`≤ 2` optimality (`greedyCost_pair_eq_geoOpt`), complete `S_3` & `n = 4` extremal census (`s3_permutation_census`, `n4_extremal_benchmarks`), periodic 3-key separation `6k` vs. `5k` (`periodicV_exact_separation`), One-Point Corner-Bridge Composition (`arborallySatisfied_corner_bridge`), and repetition-free True Permutation Separation `12k - 3` vs. `≤ 11k - 3` on `combPermList k ∈ S_{4k}` (`true_permutation_separation`).
* **Manuscripts (`paper/`)** — `paper/main.tex` (English research paper) and `paper/paper_zh.md` (Chinese summary).

## Verification

```bash
lake build
```
