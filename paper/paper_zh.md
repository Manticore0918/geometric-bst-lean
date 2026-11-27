# 二叉搜索树几何理论的完整机械化体系：指针等价性、Steiner 坍缩、Wilber 下界与真置换分离定理（五章完整博士论文版）

> **形式化代码库**：`d:\essay\Essay\`（共 8 个核心 Lean 4 模块，3,582 行核心证明代码，`Lean v4.36.0 + Mathlib v4.36.0`，全库 `0 sorry`、`0 自定义公理`）  
> **英文完整版 LaTeX 源码**：`d:\essay\paper\main.tex`

---

## 为什么之前只有第 1–2 章？本完整版补齐了哪三大核心拼图？

一篇合格的理论计算机博士大论文不能只停留在“平面点集公理化 + 重复访问 3 个键的周期例子”，评审委员会通常会追问三个深水区问题：
1. **模型保真度（第 3 章补齐）**：平面上的“树满足点集”到底凭什么等价于真实带左右旋转的指针二叉搜索树？如果不把真实的 `BST` 树结构、左右旋与子树重排形式化出来，几何下界就无法严格传导回指针算法！
2. **经典下界体系与字母表相变（第 4 章补齐）**：经典数据结构文献中最重要的 **Wilber 交错下界（Wilber 1989）** 与多区域框装填（Box-Packing）如何在几何模型下机械化？最少需要几个不同的键才会让在线贪心落后于离线最优？
3. **无重复键“真置换（True Permutations $\pi \in S_N$）”上的分离与块分解线性上界（第 5 章补齐）**：之前 $6k$ vs $5k$ 的序列反复查询同一组键 `{0,1,2}`；而在动态最优性主文献中，标准输入是**每个键只访问一次的真置换 $\pi \in S_N$**！在绝不重复访问任何键的前提下，`GreedyFuture` 是否依然存在 $\Theta(N)$ 的发散差距与常数因子劣势？直和可分解置换（$\pi_1 \oplus \pi_2$）又为何能避开 $\Omega(N \log N)$ 最坏下界实现 $O(N)$ 线性开销？

本完整五章体系在 Lean 4 中将上述三块核心拼图全部用 `0 sorry` 机器证明彻底补齐。

---

## 全书五章结构与 Lean 4 模块总表

| 章节 | 主题 | 对应代码模块 | 标志性机器验证定理 |
| :--- | :--- | :--- | :--- |
| **第一章** | 树满足点集公理、二面体对偶与遗传封闭性 | `ArboralBasic.lean` | `filter_box`, `geoOpt_swapSet`, `geoOpt_time_split` |
| **第二章** | 无 Steiner 坐标坍缩、可计算性与在线几何贪心泛最小性 | `CoordinateCollapse.lean`<br/>`GeometricGreedy.lean` | `IsArborallySatisfied.collapseCol`, `geoOpt_eq_computableGeoOpt`, `greedyRow_subset_of_arborallySatisfied`, `union_greedyRow` |
| **第三章** | 指针二叉搜索树、旋转不变量与操作–几何等价定理 | `TreeModel.lean` | `BST.IsValid.rotLeft/rotRight`, `BST.dichotomy_lt/gt`, `isArborallySatisfied_bstTrace`, `geoOpt_le_bstExec_cost` |
| **第四章** | 二维框装填、Wilber 交错下界与双维度相变阈值 | `LowerBounds.lean`<br/>`WilberLowerBound.lean` | `geoOpt_monotoneChain`, `plusConfig_same_sign_shared_pierce`, `geoOpt_box_packing`, `wilber_paired_alternation_bound`, `twoKey_wilber_and_greedy_tight` |
| **第五章** | 置换直和代数、单点角桥接线性上界与真置换无穷分离 | `ExtremalSeparations.lean`<br/>`PermutationTheory.lean` | `s3_permutation_census`, `periodicV_exact_separation`, `arborallySatisfied_corner_bridge`, `combPermList_is_permutation`, `true_permutation_separation` |

---

## 第一章：树满足几何基础、二面体对称与时间窗超可加性（`ArboralBasic.lean`）

* 定义平面时空点 $(x, t) \in \mathbb{N}\times\mathbb{N}$、严格不共线谓词 `StrictlyUnaligned` 与闭轴对齐框 `InClosedBox`，给出树满足性 `IsArborallySatisfied` 的构造性可判定实例。
* 证明二维任意闭矩形截断遗传性 `IsArborallySatisfied.filter_box`，推出时间切分超可加性：
  $$\mathsf{GeoOPT}(X_{<t_0}) + \mathsf{GeoOPT}(X_{\ge t_0}) \le \mathsf{GeoOPT}(X)$$
* 证明矩阵转置（键值–时间互换）与有界时间反转对称性，确立 Demaine 等人的**键值–时间求逆对偶定理** `geoOpt_swapSet`：$\mathsf{GeoOPT}(X^\top) = \mathsf{GeoOPT}(X)$。

---

## 第二章：无 Steiner 坐标局域化与在线几何贪心算法（`CoordinateCollapse.lean`, `GeometricGreedy.lean`）

* **相邻空隙列坍缩引理（`collapseCol`）**：利用“近邻原像优先”策略证明将无中间点的外部列并入相邻活跃列保持树满足性且基数不增。
* **活跃网格局域化与可计算桥接定理（`exists_activeGrid_arboral_opt`, `geoOpt_eq_computableGeoOpt`）**：证明无穷平面 $\mathbb{N}\times\mathbb{N}$ 上的无约束最优值必在有限活跃网格 $\pi_1(X)\times\pi_2(X)$ 内达到，从而严格等价于可执行搜索 `computableGeoOpt X`，并导出严格单调保序嵌入不变性 `geoOpt_mapCoord`。
* **在线几何贪心（`GreedyFuture`）的偏序泛最小性与可靠性**：证明单步算子 `greedyRow` 在每一时刻 $t$ 都是所有合法在线行扩张偏序集中的**唯一最小元**（`greedyRow_subset_of_arborallySatisfied`），且合并后严格保持树满足性（`union_greedyRow`）。

---

## 第三章：指针二叉搜索树、旋转操作与操作–几何基本等价定理（`TreeModel.lean`）

本章在纯树指针层面建立归纳数据类型 `BST`（`leaf` 与 `node left key right`）：
1. **左右旋不变量（`BST.IsValid.rotRight`, `rotLeft`）**：证明标准指针右旋与左旋严格保持键值集合 `keys` 与二叉搜索序不变量 `IsValid`，且互为逆运算。
2. **BST 祖先–后代区间二分引理（`BST.dichotomy_lt`, `dichotomy_gt`）**：在任意合法 BST $T$ 中，对任意 $a < b \in T.\mathsf{keys}$，要么 $a$ 位于以 $b$ 为根的子树内部，要么 $b$ 存在一个落在半开区间 $[a, b)$ 内的祖先节点 $w$。
3. **Demaine et al. 操作–几何可靠性主定理（`isArborallySatisfied_bstTrace`, `geoOpt_le_bstExec_cost`）**：对任意每步触摸根连通子集（`IsUpwardClosed`）并保持未触碰悬挂子树不变的合法动态 BST 执行序列 $(T_t, U_t)$，其时空轨迹 $\bigsqcup_{t=0}^{m-1}(U_t \times \{t\})$ **恒为树满足集**，从而对一切合法指针 BST 算法严格成立：
   $$\mathsf{GeoOPT}(\mathsf{queryPoints}(xs)) \le \sum_{t=0}^{|xs|-1} |U_t|.$$

---

## 第四章：二维框装填、Wilber 交错下界与双维度短视相变（`LowerBounds.lean`, `WilberLowerBound.lean`）

1. **二维框装填超可加性（`geoOpt_box_packing`）**：对任意两两不交的二维闭矩形族 $\{B_j\}_{j \in J}$，证明 $\sum_{j \in J} \mathsf{GeoOPT}(X \cap B_j) \le \mathsf{GeoOPT}(X)$。
2. **去核不交空框下界与单调链精确解（`geoOpt_monotoneChain`）**：证明对一切 $n \ge 1$，$\mathsf{GeoOPT}(M_n) = 2n - 1$；并在 `2143` 构型上完成同号角独立空矩形被单点 $(1,1)$ 同时穿刺的形式化审计（`plusConfig_same_sign_shared_pierce`）。
3. **Wilber 配对分割交错下界（`wilber_paired_alternation_bound`）**：将跨分割线 $s \in [\mathit{lo}, \mathit{hi})$ 的时间不交交替访问形式化为通用下界工具。
4. **双键交替序列上 Wilber 下界的紧性与贪心全局最优性（`twoKey_wilber_and_greedy_tight`）**：在长度为 $2k$ 的二元交替序列 $A^{(k)} = [0,1,0,1,\dots,0,1]$ 上，严格证明对一切 $k \in \mathbb{N}$：
   $$\mathsf{GeoOPT}\bigl(\mathsf{queryPoints}(A^{(k)})\bigr) = 3k = \mathsf{greedyCost}(A^{(k)}).$$
   结合第 5 章三键序列上的 $6k > 5k$ 分离，这同时从**序列长度（$m=3$）**与**键值字母表规模（$|\pi_1(X)|=3$）**两个维度锁死了在线贪心短视性的精确相变边界！

---

## 第五章：直和分解代数、单点角桥接线性上界与真置换无穷分离定理（`ExtremalSeparations.lean`, `PermutationTheory.lean`）

1. **小规模精确普查与三键周期分离（`s3_permutation_census`, `periodicV_exact_separation`）**：完成长度 $\le 2$ 最优性、$S_3$ 全排列与 $n=4$ 极值基准认证，并在三键周期序列 $R^{(k)}$ 上证得精确等式 $\mathsf{greedyCost}(R^{(k)}) = 6k$ vs $\mathsf{GeoOPT}(R^{(k)}) = 5k$。
2. **单点角桥接复合定理（`arborallySatisfied_corner_bridge`）**：设 $S_1 \subseteq [0, a]\times[0, b]$ 与 $S_2 \subseteq [a+1,\infty)\times[b+1,\infty)$ 均树满足且分别包含对角衔接角点 $(a, b) \in S_1$ 与 $(a+1, b+1) \in S_2$，则只需添加**唯一一个桥接点 $(a, b+1)$**，$S_1 \cup \{(a, b+1)\} \cup S_2$ 即保持树满足性，总基数恰为 $|S_1| + |S_2| + 1$。这直接给出了可直和分解置换类（$\pi_1 \oplus \dots \oplus \pi_k$）的 $O(N)$ 线性上界机制。
3. **无重键“真置换”无穷分离主定理（`combPermList_is_permutation`, `true_permutation_separation`）**：定义四元梳块直和序列 $\Sigma_k := [3, 0, 2, 1]^{\oplus k}$（长度 $N = 4k$）：
   * 严格证明 $\Sigma_k$ 无重复元素（`Nodup`）且双射覆盖 $\{0, 1, \dots, 4k-1\}$，是**纯正的真置换 $\Sigma_k \in S_{4k}$**；
   * 利用单点角桥接定理串联首块（9 点）、$k-2$ 个内部块（10 点）与末块（9 点），严格证出对一切 $k \ge 1$，离线最优代价满足 $\mathsf{GeoOPT}(\Sigma_k) \le 11k - 3$；
   * 证明在线几何贪心在每个块末尾始终缺失右上角点 $(4m-1, 4m-1) \notin S$，导致下一块首步暴露双可见点，每个后续块恒被迫付出 $3+3+3+3 = 12$ 个点，精确满足：
     $$\mathsf{greedyCost}(\Sigma_k) = 12k - 3 \qquad (\forall k \ge 1).$$
   * 由此在**绝无重复访问的真置换群 $S_{4k}$** 上严格确立了 $\ge k = N/4$ 的无界线性发散间隙与 $\ge \frac{12}{11}$ 的渐近乘性分离！
