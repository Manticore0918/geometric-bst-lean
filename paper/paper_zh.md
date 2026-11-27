# 二叉搜索树几何理论的机械化证明：操作轨迹可靠性、Steiner 坍缩、交替下界与真置换分离定理（基于 Lean 4）

> **形式化代码库**：`d:\essay\Essay\`（共 8 个核心 Lean 4 模块，4,073 行核心代码，含入口模块 `Essay.lean` 共 4,083 行；`Lean v4.36.0 + Mathlib v4.36.0`，全库 `0 sorry`、`0 自定义公理`）  
> **英文论文 LaTeX 源码**：`d:\essay\paper\main.tex`

---

## 核心定位与相关形式化工作对比

Sleator 与 Tarjan（1985）提出的**动态最优性猜想（Dynamic Optimality Conjecture）**是数据结构与在线算法领域最核心的公开问题之一。Demaine、Harmon、Iacono、Kane 与 Pătraşcu（SODA 2009）提出**二叉搜索树的几何模型（Geometry of Binary Search Trees）**，将指针旋转执行轨迹映射为离散时空网格 $\mathbb{N}\times\mathbb{N}$ 上的**树满足点集（Arborally Satisfied Sets）**，并将 Lucas（1988）与 Munro（2000）的贪心 BST 策略重述为逐行在线几何算子 `GreedyFuture`。

在定理证明领域，前人已在指针树与一维在线算法方向积累了重要成果：Hirai 与 Yamamoto（JFP 2011）在 Coq 中验证了权平衡树旋转条件；Nipkow 与 Brinkop（JAR 2019）在 Isabelle/HOL AFP 中建立了势能法均摊分析框架并验证了 Splay Tree；Haslbeck 与 Nipkow（FSTTCS 2016）形式化了在线列表更新（Move-To-Front）的竞争比分析；Lean 4 的 `CSLib`（2026）也构建了算法与树结构验证基础设施。然而，**Demaine 等人的二维平面树满足几何模型、无穷网格 $\mathsf{GeoOPT}$ 局域化以及在线几何贪心算法，此前在任何交互式定理证明器中均未曾被机械化**。

本文在 Lean 4 中从第一性原理完成了该几何框架的首次无 `sorry` 形式化，将手写证明中常被省略的坐标局域化、未触碰子树传输与空框边界条件全部转化为严格的内核级定理。

---

## 全库模块与核心定理对照总表

| 章节 | 主题 | 对应代码模块 | 标志性机器验证定理 |
| :--- | :--- | :--- | :--- |
| **第 2 节** | 树满足点集公理、二面体对偶与遗传封闭性 | `ArboralBasic.lean` | `IsArborallySatisfied.filter_box`, `geoOpt_swapSet`, `geoOpt_time_split` |
| **第 3 节** | 无 Steiner 坐标坍缩、可计算性与在线几何贪心泛最小性 | `CoordinateCollapse.lean`<br/>`GeometricGreedy.lean` | `IsArborallySatisfied.collapseCol`, `geoOpt_eq_computableGeoOpt`, `greedyRow_subset_of_arborallySatisfied`, `IsArborallySatisfied.union_greedyRow` |
| **第 4 节** | 指针二叉搜索树、旋转不变量与操作到几何轨迹可靠性 | `TreeModel.lean` | `BST.IsValid.rotLeft/rotRight`, `BST.dichotomy_lt/gt`, `BST.not_mem_subtreeKeys_of_upwardClosed`, `isArborallySatisfied_bstTrace`, `geoOpt_le_bstExec_cost` |
| **第 5 节** | 二维框装填、单分割线不交交替下界与双维度短视阈值 | `LowerBounds.lean`<br/>`WilberLowerBound.lean` | `geoOpt_monotoneChain`, `plusConfig_same_sign_shared_pierce`, `geoOpt_box_packing`, `wilber_paired_alternation_bound`, `twoKey_wilber_and_greedy_tight` |
| **第 6 节** | 置换直和代数、单点角桥接线性上界与真置换分离定理 | `ExtremalSeparations.lean`<br/>`PermutationTheory.lean` | `geoOpt_mapCoord`, `s3_permutation_census`, `periodicV_exact_separation`, `arborallySatisfied_corner_bridge`, `combPermList_is_permutation`, `true_permutation_separation` |

---

## 第 2 节：树满足几何基础、二面体对称与时间窗超可加性（`ArboralBasic.lean`）

* 定义平面时空点 $(x, t) \in \mathbb{N}\times\mathbb{N}$、严格不共线谓词 `StrictlyUnaligned` 与闭轴对齐框 `InClosedBox`，给出树满足性 `IsArborallySatisfied` 的构造性 `Decidable` 实例。
* 证明二维任意闭矩形截断遗传性 `IsArborallySatisfied.filter_box`，推出时间切分超可加性：
  $$\mathsf{GeoOPT}(X_{<t_0}) + \mathsf{GeoOPT}(X_{\ge t_0}) \le \mathsf{GeoOPT}(X)$$
* 证明矩阵转置（键值–时间互换）与有界时间反转（`IsArborallySatisfied.reflectTime`）保持树满足性与基数不变，确立**键值–时间求逆对偶定理** `geoOpt_swapSet`：$\mathsf{GeoOPT}(X^\top) = \mathsf{GeoOPT}(X)$。

---

## 第 3 节：无 Steiner 坐标局域化与在线几何贪心算法（`CoordinateCollapse.lean`, `GeometricGreedy.lean`）

* **相邻空隙列坍缩引理（`IsArborallySatisfied.collapseCol`）**：利用“近邻原像优先”策略证明，若开区间 $(\min(x_0,x_1), \max(x_0,x_1))$ 内无 $S$ 的点，则将列 $x_0$ 并入列 $x_1$ 严格保持树满足性且基数不增。
* **活跃网格局域化与可计算桥接定理（`exists_activeGrid_arboral_opt`, `geoOpt_eq_computableGeoOpt`）**：当 $X \neq \emptyset$ 且存在外部列 $x_0 \in \pi_1(S)\setminus\pi_1(X)$ 时，每次选取 $x_0$ 在**当前占据列集 $\pi_1(S)$** 中的最近邻列 $x_1 \in \pi_1(S)$（保证两列之间严格无空隙点），即可在不破坏 $X \subseteq S$ 的前提下使 $|\pi_1(S)\setminus\pi_1(X)|$ 严格减 $1$；配合 `swapSet` 转置消去外部行后，证明无穷平面无约束最优值必在有限活跃网格 $\pi_1(X)\times\pi_2(X)$ 内取到，精确等于可执行函数 `computableGeoOpt X`（支持直接调用 Lean 内核 `decide` 反射验证具体点集的无穷平面精确最优值），并导出严格单调保序嵌入不变性 `geoOpt_mapCoord`。
* **在线几何贪心（`GreedyFuture`）的偏序泛最小性与可靠性**：基于直接可见谓词 `IsDirectVisible` 定义逐行算子 `greedyRow`，证明其在每一时刻 $t$ 都是所有合法在线行扩张偏序集中的**唯一最小元**（`greedyRow_subset_of_arborallySatisfied`），且合并后严格保持树满足性（`IsArborallySatisfied.union_greedyRow`）。以下对请求序列 $xs$ 简记 $\mathsf{GeoOPT}(xs) := \mathsf{GeoOPT}(\mathsf{queryPoints}(xs))$。

---

## 第 4 节：指针二叉搜索树与操作到几何轨迹可靠性（`TreeModel.lean`）

在指针树层面建立归纳数据类型 `BST`（`leaf` 与 `node left key right`）：
1. **左右旋不变量（`BST.IsValid.rotRight`, `BST.IsValid.rotLeft`）**：证明标准指针右旋与左旋严格保持键值集合 `keys` 与二叉搜索序不变量 `BST.IsValid`，且互为逆运算。
2. **BST 祖先–后代区间二分引理（`BST.dichotomy_lt`, `BST.dichotomy_gt`）**：在任意合法 BST $T$ 中，对任意 $a < b \in T.\mathsf{keys}$，要么 $a \in T.\mathsf{subtreeKeys}(b)$，要么 $b$ 存在落在半开区间 $[a, b)$ 内的祖先节点 $w$。
3. **操作到几何轨迹可靠性定理（`isArborallySatisfied_bstTrace`, `geoOpt_le_bstExec_cost`）**：形式化 Demaine et al. (SODA 2009) Lemma 2.1——对任意每步触摸根连通子集（`BST.IsUpwardClosed`，配合 `BST.not_mem_subtreeKeys_of_upwardClosed`）并保持未触碰节点子树集合不变的合法动态 BST 执行序列 $(T_t, U_t)$，其时空轨迹 $\bigsqcup_{t=0}^{m-1}(U_t \times \{t\})$ 恒为树满足集，从而对一切合法指针 BST 算法严格成立下界：
   $$\mathsf{GeoOPT}(xs) \le \sum_{t=0}^{|xs|-1} |U_t|.$$
   *注*：此处完成的是从指针树到平面几何的**下界可靠性方向**；反之将任意树满足点集以 $O(1)$ 常数因子编译回旋转树的模拟定理（DHIKP Theorem 2.2）留作后续形式化工作。

---

## 第 5 节：二维框装填、单分割线交替下界与双维度短视阈值（`LowerBounds.lean`, `WilberLowerBound.lean`）

1. **二维框装填超可加性（`geoOpt_box_packing`）**：对任意两两不交的二维闭矩形族 $\{B_j\}_{j \in J}$，证明 $\sum_{j \in J} \mathsf{GeoOPT}(X \cap B_j) \le \mathsf{GeoOPT}(X)$。
2. **去核不交空框下界与 `2143` 审计（`geoOpt_monotoneChain`, `plusConfig_same_sign_shared_pierce`）**：证明对一切 $n \ge 1$，$\mathsf{GeoOPT}(M_n) = 2n - 1$；并在十字交错构型 $X_+ = \{(1,0),(0,1),(3,2),(2,3)\}$ 上机器验证两个正斜率、角独立空框 $[0,3]\times[1,2]$ 与 $[1,2]\times[0,3]$ 可被单一外部点 $(1,1)\notin X_+$ 同时刺穿，从形式层面解释了为何完整独立矩形下界必须依赖全局级联替换而非局部 1-对-1 命中集。
3. **单分割线时间不交 Wilber 交替下界（`wilber_paired_alternation_bound`）**：固定分割点 $s \in [\mathit{lo}, \mathit{up})$，若跨分割线查询点对族 $\{(p^{(i)}, q^{(i)})\}_{i \in I}$ 满足时间窗 $[p^{(i)}_2, q^{(i)}_2]$ 两两不交，且满足洁净性前提（每个窗口 $[\mathit{lo}, \mathit{up}] \times [p^{(i)}_2, q^{(i)}_2]$ 内除 $p^{(i)}, q^{(i)}$ 外不含 $X$ 的第三点），则 $|X| + |I| \le \mathsf{GeoOPT}(X)$。（相较于 Wilber 1989 同时汇总整棵静态参考树全部 $\Theta(n)$ 层重叠分割线以证 $\Omega(n\log n)$ 的完整定理，该单分割线不交归约已足以精确刻画双键序列紧性。）
4. **双键交替序列紧性与字母表阈值（`twoKey_wilber_and_greedy_tight`）**：在长度为 $2k$ 的双键交替序列 $A^{(k)} = [0,1,0,1,\dots,0,1]$ 上，严格证明对一切 $k \in \mathbb{N}$：
   $$\mathsf{GeoOPT}(A^{(k)}) = 3k = \mathsf{greedyCost}(A^{(k)}).$$
   结合第 6 节三键周期序列上的 $6k > 5k$ 分离，从**序列长度（$m=3$）**与**字母表规模（$|\pi_1(X)|=3$）**两个维度刻画了在线贪心出现次优性的最小阈值。

---

## 第 6 节：单点角桥接线性上界与真置换分离定理（`ExtremalSeparations.lean`, `PermutationTheory.lean`）

1. **小规模精确普查与三键周期分离（`s3_permutation_census`, `periodicV_exact_separation`）**：证明长度 $\le 2$ 序列恒最优，完成 $S_3$ 全排列与 $n=4$ 极值基准机器认证，并在三键周期序列 $R^{(k)} = [0,2,1]^k$ 上证得精确闭式分离 $\mathsf{greedyCost}(R^{(k)}) = 6k$ vs $\mathsf{GeoOPT}(R^{(k)}) = 5k$。
2. **单点角桥接复合定理（`arborallySatisfied_corner_bridge`）**：设 $S_1 \subseteq [0, a]\times[0, b]$ 与 $S_2 \subseteq [a+1,\infty)\times[b+1,\infty)$ 均树满足且分别包含相邻角点 $(a, b) \in S_1$ 与 $(a+1, b+1) \in S_2$，则添加单一桥接点 $(a, b+1)$ 后 $S_1 \cup \{(a, b+1)\} \cup S_2$ 依然树满足，基数为 $|S_1| + |S_2| + 1$，给出直和可分解置换的 $O(N)$ 线性上界机制。
3. **无重复键真置换分离定理（`combPermList_is_permutation`, `true_permutation_separation`）**：定义四元梳块直和序列 $\Sigma_k := [3, 0, 2, 1]^{\oplus k}$（长度 $N = 4k$）：
   * 证明 $\Sigma_k$ 无重复键（`Nodup`）且双射覆盖 $\{0, 1, \dots, 4k-1\}$，为严格置换 $\Sigma_k \in S_{4k}$；
   * 串联首块 9 点见证（`combBlockFirst`）、$k-2$ 个内部 10 点见证（`combBlockMid`）与末块 9 点见证（`combBlockLast`），证得对一切 $k \ge 1$ 有离线见证上界 $\mathsf{GeoOPT}(\Sigma_k) \le 11k - 3$（例如 $k=2$ 时给出 19 点离线见证，$\mathsf{GeoOPT}(\Sigma_2) \le 19$）；
   * 证明在线几何贪心在每块末尾恒缺失右上角点 $(4m-1, 4m-1) \notin S$，导致后续每块恒被迫付出 $12$ 点，精确满足 $\mathsf{greedyCost}(\Sigma_k) = 12k - 3$，在真置换群 $S_{4k}$ 上机器认证了 $\ge k = N/4$ 的线性发散间隙与 $\ge \frac{12}{11}$ 的渐近乘性分离。
