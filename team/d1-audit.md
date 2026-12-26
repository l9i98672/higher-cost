# D1 deck 证明审计：Proposition 1–9、文献关系与 Lean 引理设计

- 审计对象：`D1_DECK_PROOF_ATTEMPT.md`（2026-12-23）
- 审计人：d1-audit（task-52）
- 日期：2026-12-23
- 范围：定义、常数项、重数、边界条件、反例、循环证明；与 vertex-deleted / polynomial deck / subgraph component polynomial / reconstruction 文献的关系；最容易形式化的 1–2 个 Lean 引理。
- 计算说明：收到 lead「不要穷举、尽快完成报告」的消息后，**没有再启动任何计算**。下文 §6 记录的是收到该消息**之前**已经完成的一个轻量本地复核（Python + networkx，只枚举 n≤15 的树并筛直径 4，共 402 棵，秒级完成）；之后没有再做任何新搜索或扩展。
- **同日稍晚补记**：`d1-counterexample.md` 的 Theorem 2 随后给出了「所有直径 ≤4 树 D1 完备」的非计算证明。本报告 §8 已对 Lemma 1、Theorem 2 完成审计：**均正确**；并核对了一个笔误（`(1,0)` 的个数应是 `A+z=n−1−p`，而 `A=n−1−k`）。因此 §2.10 的 center-card matching conjecture 对直径 4 不再是必经之路。

## 0. 结论速览

| 条目 | 结论 | 审计意见 |
|---|---|---|
| Prop 1 | 真（n>2） | 证明完整。**n>2 是必要的**：n=2 时 `D1(K2)=D1(2K1)={2,2}`。 |
| Prop 2 | 真（n≥3） | 证明里「degree multiset gives `{n-s_i}`」按多重集理解是**错的**（见 §2.2）；结论可修。n=2 若不排除，字面为假（K2 对 2K1）。 |
| Prop 3 | 真（n≥3；n=1,2 另论） | 小边界：证明用了 n>2 的 Prop 1；star 含 K1、K2。 |
| Prop 4 | 真（加 n≥3） | n=1,2 需分别处理；n≥3 时 m 区分 path/cycle。 |
| Prop 5 | 真 | 直接由 Prop 1；「threshold graphs 是 unigraph」正确。 |
| Prop 6 | 真 | 两项卡片多项式复核一致；证明要补一句「最大指数 2 的卡片唯一」才能从单张卡推出 deck 不等。 |
| Prop 7 | 真 | `a_i=0` 时 1 的重数账（令 `z=#{i:a_i=0}`）需补一句；补后证明完整。 |
| Prop 8 | 真 | 假设偏强但不影响正确性；提取论证对任意 admissible k 都成立。 |
| Prop 9 | 真 | **小错**：二次方程的根是 `2^a,2^b`，不是 `a,b`；再取 log₂。其余正确。 |
| Conjecture（center-card） | 未发现反例 | n≤15 的 402 棵直径-4 树轻量复核全部通过；这不是证明。 |

**总评：没有发现 Proposition 1–9 在「n≥3」全局假设下的结论层面反例，也没有循环证明；所有证明只依赖 Prop 1 或直接计算。** 需要改的是一处证明错误（Prop 2）、一个全局边界条件（n≥3，原因是 n=2 反例）、Prop 9 的措辞，以及若干可读性/状态更新问题。

---

## 1. 定义与边界条件

### 1.1 `P_G` 的基本检查

对有限简单图 `G`，`P_G(x)=Σ_{S⊆V(G)} x^{e(G[S])}`，`n=|V(G)|`，`m=e(G)`。

- **常数项**：`[x^0]P_G` = 独立集个数，恒 ≥1（至少 `∅`），所以 `P_G` 永远不是零多项式。
- **最高次项**：取 `S=V(G)` 得 `x^m`，而任何 `S` 有 `e(G[S])≤m`，故最大指数 = `m`。**最高次系数**是 `2^{i(G)}`，其中 `i(G)` 为孤立点个数：要取满 m 条边，S 必须包含所有非孤立点，孤立点可任取。因此最高次系数不必是 1（draft 没有假设它是 1，没问题；但写证明时别误用）。
- **`P_G(1)=2^n`**：每个 `S` 贡献 1。于是每张卡单独就能给出 `n-1`（`2^{n-1}` 的 2-adic 指数）；deck 的基数给出 n 也成立（但需多重集）。
- **顶点删除**：`e(G-v)=m-d(v)`，简单图无自环所以成立。`P_{G-v}` 的最高指数 = `e(G-v)`；最高次系数 = `2^{i(G-v)}` ≥1，所以最高指数确实取到。
- **deck 必须是多重集**：若把 `D1(G)` 写成集合，传递图（所有卡相同）会丢掉 n。draft 用了 multiset，正确；Tittmann 等人在 Q 的定理里写的是 set，但证明里是**按 v 的带重数求和**，读文献时别被措辞误导。

### 1.2 「D1 determines G」的严格含义与全局边界

建议把「D1 determines G」明确写成：

> 对任意有限简单图 `H`，若 `D1(H)=D1(G)`（多项式多重集相等），则 `H≅G`。

在这个全局含义下，**n≥3 必须写成全局假设**（draft 只有一句「For n=1,2 the deck is trivial; we ignore those cases below」，但 Prop 2–5 的陈述本身没有带这个条件）。

- n=1：唯一图，deck = `{1}`，平凡。
- **n=2：这是真正的反例，不只是「trivial」**。`K2` 的两张卡都是 `P_{K1}=2`；`2K1` 的两张卡也都是 `P_{K1}=2`。所以
  `D1(K2)=D1(2K1)={2,2}`，但 `K2≇2K1`。
  这同时说明：
  - Prop 1 的 `n>2` 条件不能放松；
  - Prop 2 若不排除 n=2，字面上为假（K2 是 complete multipartite，2K1 不是，却同 deck）；
  - 如果 Prop 3/4/5 的「determines」是全局含义，n=2 时也分别被 `2K1` 击穿（同理，n=2 的唯一树/连通图是 K2；K2 是 unigraph）。在「只在树类内比较」的读法下 Prop 3/4 不受影响，但 Prop 5 仍依赖 Prop 1 的 n>2。
- 建议在 §1 末尾直接写：**以下 Section 2–6 及 Conjecture 一律假设 `n≥3`**（直径 4 的树自动 n≥5，Prop 6 的 n=6，Prop 9 的 n≥7）。

**循环性检查**：Prop 2–9 只使用 Prop 1（或直接计算），没有反向依赖；Prop 6 独立算卡；不存在循环。唯一的小问题是**编号顺序**：当前文档顺序是 §1, §2, §5, §6, §3, §4，且 Prop 6 引用「§3」在文后；建议重排为 §1→§2→§3→§4→§5→§6，或至少把引用改成显式小节标题。

---

## 2. 逐命题审计

### 2.1 Proposition 1 — 真，n>2 是 sharp 的

`M_v := deg P_{G-v}=e(G-v)=m-d(v)`。于是
`Σ_v M_v = n m − Σ_v d(v) = n m − 2m = (n−2)m`
（用握手引理，docs 已用）。`n>2` 时 `n−2 ∈ {1,2,...}`，唯一得到 `m`，再 `d(v)=m−M_v`。deck 是多重集，求和按 n 张卡计重数，正确。

补充：

- n=2 时 `(n−2)m=0` 丢失 m，且确有 K2 对 2K1 的反例（§1.2）。
- n=1 时仅有唯一图；公式 `M_v=0`，m=0 也对，但无意义。
- 「最大指数」等于多项式 `natDegree`，因为最高次系数非零（= `2^{i(G-v)}`）。

### 2.2 Proposition 2 — 结论真，**证明有一处实质错误**

**错误句子**：「A vertex in part i has degree `n-s_i`; hence the degree multiset gives the multiset `{n-s_i}`」。

反例：`K_{2,3}`（n=5，parts 2,3）。度多重集是 `{3,3,2,2,2}`，而 `{n-s_i}`（每个 part 一次）是 `{2,3}`。左边 n 个元素，右边 k 个元素，作为多重集根本不等。错误在于：part i 有 `s_i` 个顶点，每个都贡献一次 `n−s_i`，而相同大小的不同 part 还会合并同一次数。

**修复**：令 `μ_d := #{v : deg(v)=d}`，`a_s := # {parts of size s}`。complete multipartite 中 part 大小 s 里的每个顶点度数都是 `n−s`，因此

```
μ_{n−s} = s · a_s        (s = 1,...,n; 允许 k=1 时 s=n)
```

所以 `a_s = μ_{n−s}/s` 由度数多重集（连同 n）唯一确定；part-size 多重集是 `{s repeated a_s times}`，从而 complete multipartite 图唯一。以 `K_{2,3}` 为例：`μ_2=3, μ_3=2`，s=3 时 `a_3=3/3=1`，s=2 时 `a_2=2/2=1` → `{2,3}`。`K_n` 的检验：`μ_{n−1}=n`，s=1 得 `a_1=n`，即 n 个 size-1 part。

另外 n=2 的 K2 对 2K1 说明本命题必须在 n≥3 下陈述（若「determines」是全局含义）。

### 2.3 Proposition 3 — 真（n≥3）

- 直径 ≤2 的树是 star（含 K1、K2）；n≤2 单独显然，n≥3 时 star 由 n 决定。
- 直径 3 的树是 double star，中心边两端各附 `a,b≥1` 个叶子。度多重集 `{a+1,b+1,1^{a+b}}`；其中度数 ≥2 的项正好给出 `{a+1,b+1}`（a,b≥1 保证非叶顶点度数 ≥2），减 1 得无序对 `{a,b}`，double star 唯一。
- 小边界：直径 ≤2 的证明依赖 Prop 1 的 n>2；n=1,2 分别只有 K1、K2。全局 n≥3 假设下无问题。

### 2.4 Proposition 4 — 真（n≥3）

连通且 Δ≤2 的简单图是 path 或 cycle（严格说 n=1,2 时只有 path：P1, P2；cycle 需 n≥3）。n≥3 时 path 有 `m=n−1`，cycle 有 `m=n`；由 Prop 1 的 n,m 可区分，同类中又只有一种（n 给定）。正确。n=1,2 已包含在「ignore small cases」的意图内，但最好显式写出。

### 2.5 Proposition 5 — 真

由 Prop 1 得度序列；若该度序列是 unigraph（唯一简单图实现），由 Prop 1 立刻得 `D1(G)` 决定同构类。无问题。备注：阈值图确实是 unigraph；「complete bipartite」也是 unigraph（Prop 2 已覆盖）；「all graphs whose degree sequence is realizable by a unique unlabeled graph」是同义反复。建议在 Prop 5 中明确「unigraph = 在所有简单图中唯一」，避免与「在树类内唯一」混淆。

### 2.6 Proposition 6 — 真；数值复核一致

两棵树：`T1={(0,4),(1,0),(1,2),(1,3),(4,5)}`，`T2={(0,3),(0,5),(1,0),(1,2),(3,4)}`。均 n=6, m=5，度序列 `(1,1,1,2,2,3)`，直径 4，非 isomorphic；各自唯一度 3 顶点。

- `T1 − 度3顶点`: 剩下 `P3 ⊔ 2K1`，`P = 4·(5+2x+x²) = 20+8x+4x²`。正确。
- `T2 − 度3顶点`: 剩下 `2K2 ⊔ K1`，`P = 2·(3+x)² = 18+12x+2x²`。正确。
- 完整复核（用 `P_G(1)=2^5=32` 校验过）：

  | T1 删点 | 度 | 多项式 | T2 删点 | 度 | 多项式 |
  |---|---|---|---|---|---|
  | 0 | 2 | `15+11x+5x²+x³` | 0 | 3 | `18+12x+2x²` |
  | 1 | 3 | `20+8x+4x²` | 1 | 2 | `16+10x+4x²+2x³` |
  | 2 | 1 | `13+10x+6x²+2x³+x⁴` | 2 | 1 | `14+9x+5x²+3x³+x⁴` |
  | 3 | 1 | `13+10x+6x²+2x³+x⁴` | 3 | 2 | `16+10x+4x²+2x³` |
  | 4 | 2 | `18+6x+6x²+2x³` | 4 | 1 | `14+9x+5x²+3x³+x⁴` |
  | 5 | 1 | `14+9x+5x²+3x³+x⁴` | 5 | 1 | `13+10x+6x²+2x³+x⁴` |

- **逻辑要补一句**：deck 是无标号多重集，不是「指定了度 3 顶点的带标号卡」。这里可行，是因为 m=5 时卡的最大指数 = `5−d(v)`；最大指数 2 的卡唯一对应度 3 顶点。若 `D1(T1)=D1(T2)`，两边唯一的最大指数 2 的卡必须相等，但 `20+8x+4x² ≠ 18+12x+2x²`，矛盾。draft 的「these cards are comparable inside the respective deck」正是指这个，但建议写清楚「唯一可识别」。
- 「strictly stronger」：D1 决定度序列（Prop 1），上面又给出同度序列但 D1 不同的对，故严格更强。正确。

### 2.7 Proposition 7 — 真；补一处重数说明

`T` 直径 4，中心 c 的度为 k，邻居的叶数 `a_1,...,a_k≥0`（0 允许：该邻居本身是叶子）。度多重集：
`D(T) = {k} ∪ {a_i+1 : i=1..k} ∪ {1^{Σ a_i}}`（作为多重集并；`a_i=0` 时 `a_i+1=1` 本来就在 `{a_i+1}` 里）。

**重数账**：令 `z=#{i : a_i=0}`。D 中 1 的总数是 `Σ a_i + z`。`L=n−1−k=Σ a_i`。从 D 中删掉一个 k 和 L 个 1 后，剩下 k 个元素中：1 的个数为 `(Σa_i+z)−Σa_i=z`，其余 `k−z` 个数是 `a_i+1>1`。这恰好就是 `{a_i+1}_{i=1}^k`。所以提取正确；不管删的是哪个同值的 k（中心度数并列最大值时），只看多重集值无影响。随后 `a_i` 由剩余数值减 1 得到，`T` 由 `k` 与无序多重集 `{a_i}` 唯一决定。成立。

小提醒：重建出的 `{a_i}` 必须至少有两个正数才是直径 4（真实 T 满足）；表达时不必作为算法检查，因为输入就是真实 T 的 D。

### 2.8 Proposition 8 — 真；假设偏强

设 k admissible 即存在非负 `a_i` 使 `D(T)={k}∪{a_i+1}∪{1^{Σa_i}}`。上面 §2.7 的重数账对任何 admissible k 都成立：删一个 k 与 `S=n−1−k` 个 1 后，剩余 k 项就是 `{a_i+1}`，再减 1 得 `{a_i}`。若 D 只有一个 admissible k，它必是实际中心度（实际中心度一定 admissible），于是由 k 和 `{a_i}` 重建 T。正确，且「degree sequence alone」也对。

- 该假设只要求「方程在多重集层面只有一解」；若存在别的 k 也满足方程但不对应任何直径-4 树的中心，它也会破坏唯一性假设。因此这是**充分但偏强**的条件，不影响正确性；若要加强定理可改成「唯一能作为直径-4 树中心度的 k」。
- Prop 8 不覆盖所有 Prop 7 情形（例如 T2 的 k=3 是唯一的 admissible，但 Prop 7 已先覆盖）；也不覆盖 T1（D 有两个 admissible：k=2 与 k=3）。

### 2.9 Proposition 9 — 真；修正措辞

`T` 直径 4、中心度 2、两个邻居各至少 2 个叶子：`a,b≥2`。度序列 `{2, a+1, b+1, 1^{a+b}}`。中心是**唯一**度 2 顶点（`a+1,b+1≥3`，叶子度 1），故 deck 中最大指数 `m−2` 的卡唯一，就是中心卡（这里用 `M_v=m−d(v)`；`m`、`n` 由 Prop 1 得，`m=n−1`）。删中心：
`T−c = K_{1,a} ⊔ K_{1,b}`，`P = F_a F_b`，`F_r(x)=2^r+(1+x)^r`。检查：

- `F_r(0)=2^r+1`，`F_r(1)=2^{r+1}`，`deg F_r=r`，首项系数 1。故 `deg C_2=a+b=A`，`C_2(0)=(2^a+1)(2^b+1)=2^{a+b}+2^a+2^b+1`（常数项正确），`C_2(1)=2^{a+b+2}=2^{n−1}`（与卡的总顶点数一致）。
- `2^a+2^b=C_2(0)−2^A−1` 且 `2^a·2^b=2^A`。**注意**：`X²−(2^a+2^b)X+2^A` 的两个根是 `2^a` 和 `2^b`，不是 `a,b`。原文「the unordered pair `{a,b}` is determined as the two roots」是措辞错误；正确写法是「根为 `2^a,2^b`，取 log₂ 得 `{a,b}`」。命题仍真。
- **与 Prop 7/8 的关系**：该类 `center deg 2` 不可能是最大度（邻居度 ≥3），故不在 Prop 7。它也不在 Prop 8：对 `a,b≥2`，D 的 admissible k 集合是 `{2, a+1, b+1}`（若 a=b 则两个不同值）——三者都可直接验证：
  - k=2：删一个 2 与 `a+b` 个 1，剩 `{a+1,b+1}`，`a`-值 `{a,b}`，和 = `a+b`；
  - k=a+1：删一个 a+1 与 `b+1` 个 1，剩 `{2,b+1,1^{a−1}}`，`a`-值 `{1,b,0^{a−1}}`，和 = `b+1=n−1−k`；
  - k=b+1 对称。
  
  所以该类有多个 admissible，Prop 8 不适用。draft 说它「genuinely new relative to Prop 7」正确，也可补一句相对 Prop 8 也新。Prop 9 的证明不依赖 Conjecture。

### 2.10 Conjecture（center-card matching）的良定义与几点结构说明

1. **给定 k，`{a_i}` 唯一**：D 和 admissible k 固定后，删去一个 k 和 `S=n−1−k` 个 1，剩 k 个数减 1 就是 `{a_i}`（§2.7 的账）。所以「admissible candidate k」对应的 `C_k` 良定义，不会因分拆方式不同而变。
2. **`deg C_k = Σa_i = n−1−k`**。因此不同 k 给出不同次数的 `C_k`，`C_k` 之间不会相等；一个错误的 k 若「击中」deck，只可能是它等于某个**度为 k 的顶点**的卡。故 Conjecture 等价于：对每个 admissible k≠实际中心度，`C_k ∉ {P_{T-v} : d(v)=k}`。
3. **实际中心度总在 admissible 集合中**，且 `C_k=P_{T-c}` 是卡，所以「至少一个 k 命中」自动成立；Conjecture 的实质是「没有错误的 k 命中」。
4. **与 Prop 9 独立**：Prop 9 已直接证明该类，不依赖 Conjecture。Conjecture 若真，给出的是对所有直径-4 树统一的重建算法：从 D 求 admissible k → 对每个候选算 `C_k` → 查 deck 中是否出现 → 唯一命中即中心度，再读 `{a_i}`。
5. **已知证据**：draft 的「n≤11，83 棵」经复核为真；见 §6，另把同一轻量检查扩到 n≤15（402 棵）也全部通过。仍只是有限证据，不是证明。

---

## 3. 常数项 / 重数 / 边界检查清单

- `P_G` 常数项 = 独立集数 ≥1；最高次项系数 = `2^{#isolated}` ≥1；`natDegree P_G = m`；`P_G(1)=2^n`。全部正确。
- 每张卡 `P_{G-v}` 的 `natDegree = m−d(v)`；`n` 由 deck 基数（多重集）或 `P_{G-v}(1)=2^{n−1}` 得到。正确。
- Prop 6 的「唯一度 3 顶点 ⇔ 唯一最大指数 2 的卡」：对 n=6,m=5 成立，数值已复核。
- Prop 7/8 的「删一个 k、删 L 个 1」：需要 `z=#{i:a_i=0}` 的账（§2.7）；draft 没写，但结论对。Rmk：`L=n−1−k=Σa_i` 不是「删掉所有 1」；若 `z>0` 还会留下 z 个 1，恰是 `a_i=0` 对应的 `a_i+1=1`。
- Prop 9：`C_2(0)`、`deg C_2`、`C_2(1)` 检查正确；二次方程根的对象写错（应为 `2^a,2^b`）。
- `D1` 若写成集合会丢重数（传递图上只剩 1 张卡）；必须是多重集。Tittmann 的 Q 定理用 set 陈述但证明对 v 带重数求和，不影响其结论。
- 全局边界：**n≥3**。n=1 平凡；**n=2 反例 K2 vs 2K1**；这不仅是 Prop 1 的限制，也应在 Prop 2–5 的陈述中写出来（否则 Prop 2 在 n=2 字面为假）。
- 反例搜索现状：项目已有的 n≤9 全图、n≤17 全树穷举均无碰撞；本审计没有发现新的反例，也没有发现可证明「D1 对所有图完备」的论据。不要把「未发现反例」写成「成立」。

---

## 4. 文献关系（含 URL）

> 下面只列检索中确认过的文献；检索非穷尽。**D1 这套「诱导边数多项式 deck」本身**（把 `G−v ↔ P_{G−v}` 作为研究对象）我没有找到现成定理；不要据此宣称新颖性。项目 `ORIGINALITY_SEARCH.md` 已有「不构成 novelty claim」的提醒。

### 4.1 D1 最接近的既有对象：subgraph component polynomial 的 diag 特化

- Tittmann, Averbouch, Makowsky, *The enumeration of vertex induced subgraphs with respect to the number of components*, European J. Combin. **32** (2011) 954–974. arXiv: <https://arxiv.org/abs/0812.4147>（DOI: 10.1016/j.ejc.2011.03.017）。
  他们定义
  `Q(G;x,y) = Σ_{X⊆V} x^{|X|} y^{k(G[X])}`（`k` 连通分量数），并证明 **Theorem 27**：对 `n≥3`，`Q(G;x,y)` 由它的 vertex-deleted polynomial deck `{Q(G−v;x,y):v∈V}` 唯一决定。证明先用 `x^{n−1}y^j` 的最小重复 y 幂读出 `k(G)`，再用积分公式
  `Q(G;x,y)=x^n [ y^ω + ∫_0^{1/x} t^{n−1} Σ_v Q(G−v;1/t,y) dt ]`。
  **与 D1 的关系**：对森林 `F`（特别是 `G` 为树时每张卡 `G−v` 是森林），有 `e(F[S])=|S|−k(F[S])`，因此
  `P_F(x) = Q(F; x, x^{−1})`（把 `|X|` 记作 x、`k` 记作 x^{−1} 的对角特化）。
  所以树的 D1 deck 正是 `{Q(G−v; x, x^{−1})}`，**不是** Theorem 27 需要的完整二元 deck；完整 `Q` 的重建不能直接推出 D1 完备，也不能反过来。Theorem 27 重建的是不变量 Q，不是图 G；`Q` 本身也不是树的完全不变量（该文 Proposition 3：存在唯一一对 10 个顶点的非同构树有相同 Q）。因此 D1 ⊂ Q-deck（信息更少），不能把 Theorem 27 当作 D1 的证明。
- 同一文作者的 **Note on the subgraph component polynomial**（Hou, Liao, arXiv: <https://arxiv.org/abs/1311.6856>）研究 Q 区分图的家族（paths, cycles, complete bipartite 等），是 Q 的区分力背景，不是 deck 结果。
- Tittmann, *Graph Polynomials: The Eternal Book*（2024，ResearchGate: <https://www.researchgate.net/publication/377572474_Graph_Polynomials_The_Eternal_Book>）§3.4 定义 **induced subgraph polynomial**
  `ψ(G;x,y,z)=Σ_{W⊆V} x^{|W|} y^{k(G[W])} z^{iso(G[W])}`，
  §3.4.2 有与 Q 平行的 reconstruction 性质（把 `ψ(G−v;x,y,z)` 的多重集称为 polynomial reconstruction deck，并用同样的积分技巧）。同样：`ψ` 跟踪 `|W|` 与 `k`，对森林 `P_F(x)=ψ(F;x,x^{−1},1)`；对一般有环图，`e=|W|−k+cyclomatic`，`P` **不是** ψ 的特化。该书的 §3.4.2 只能作为「图多项式 deck 重建」的方法论参考，不能直接覆盖 D1（尤其不能覆盖一般图）。
- 以上也回应了任务里的「vertex-deleted subgraph polynomial」：文献中更常见的是「对某个图多项式取 vertex-deleted **polynomial deck**」（如 Q 的 deck、characteristic polynomial deck），并没有看到一个统一固定含义的「vertex-deleted subgraph polynomial」对象。D1 属于这一类：`D1(G) = {P_{G−v} : v∈V}`。

### 4.2 与 reconstruction / deck 文献的关系

- 经典 reconstruction conjecture（Kelly 1942；Ulam 1960）：n≥3 的简单图由 vertex-deleted subgraph 的**同构类多重集**（deck）决定。综述与近期视角：
  - *Shuffling the Deck: Invariant Theory and the Graph Reconstruction Conjecture*, Dufresne, Jeronimo, Kenkel, Lindo, Villamizar，arXiv: <https://arxiv.org/abs/2604.16567>（2026；expository，讨论用多项式区分 deck 的不变量理论方法）。它讨论的是「能区分 deck 的多项式也能区分原图」这一代数路线，与 D1 的 P 不是同一个多项式。
  - *The polynomial reconstruction problem: The first 50 years*, Sciriha, Stanić, Discrete Math. **346**(6) (2023) 113349，<https://www.sciencedirect.com/science/article/abs/pii/S0012365X23000353>（以及公开 PDF: <https://research.matf.bg.ac.rs/bitstream/123456789/1281/2/PolyReconREV.pdf>）。综述的是 **PRP**：特征多项式 `φ(G)` 能否由 `{φ(G−v)}`（p-deck）重建；这是「重建一个不变量」，不是「由某个不变量 deck 重建图」。
  - Thatte, *Kocay's lemma, Whitney's theorem, and some polynomial invariant reconstruction problems*, arXiv: <https://arxiv.org/abs/math/0507375>（2005；Electron. J. Combin.）。方法上说明很多图多项式可以由经典 deck 重建；是「deck → 不变量」方向。
- **方向要写对**：
  - 若两图的经典 deck 相同，则每张卡 `G−v≅H−v` 故 `P_{G−v}=P_{H−v}`，从而 `D1(G)=D1(H)`。所以 **「deck 等价」⇒「D1 等价」**，于是 **「D1 完备（对所有图）」⇒ reconstruction conjecture**。D1 完备是比 reconstruction 更强的论断（它把经典 deck 压缩成多项式多重集后仍要求完备），不是 reconstruction 的推论。
  - 反过来，reconstruction conjecture 只关心经典 deck 是否决定图，**不**推出 D1 完备；PRP 更不推出 D1。一个 D1 碰撞若经典 deck 不同，不构成 reconstruction 的反例。
  - 因此 draft §4「D1 completeness for all trees and all simple graphs remains open in this project」可以说；但不宜写成「公开问题」或「literature open」——先标注「项目内状态」，并注明上面的 implications。就检索而言，我没有找到 D1 完备性的已发表证明或反例。
- **induced edge statistics** 背景：`P_G` 的系数 `[x^k]P_G` 就是「诱导边数恰为 k 的顶点子集数」，等价于按边数汇总的诱导子图统计（项目 `ORIGINALITY_SEARCH.md` 已列 edge-statistics/induced-subgraph-counts 文献，如 Alon 等的 edge-statistics 工作 arXiv:1805.06848 与 <https://arxiv.org/abs/2407.07051>）。D1 用的是 deck（每删一点一张 P），而不是单个顶点子集的 k-均匀统计；检索中未见把两者合并研究的直接文献。

---

## 5. 最容易形式化的 1–2 个 Lean 引理

### 5.1 环境与已验证事实

- 工作区 `lean/mathlib4` 是 mathlib v4.36.0 且有 olean 构建；`higher-cost/` 目录本身**没有 `.lake`**（本次未在其上构建，也未改它）。
- 下列代码片段在临时文件中用 mathlib4 的 `lake env lean` 编译通过（exit 0，无警告）。API 名称以 mathlib v4.36.0 为准：
  - vertex deletion 用 `G.induce ({v}ᶜ : Set V)`（顶点类型 `↥{v}ᶜ`）；
  - `G.deleteIncidenceSet v` 保留 V 但孤立 v，便于边计数；
  - 关键已有引理：`SimpleGraph.card_edgeFinset_induce_compl_singleton`、`SimpleGraph.card_edgeFinset_deleteIncidenceSet`、`SimpleGraph.sum_degrees_eq_twice_card_edges`、`SimpleGraph.degree_le_card_edgeFinset`（在 `Mathlib/Combinatorics/SimpleGraph/DeleteEdges.lean`、`DegreeSum.lean`、`Finite.lean`；disjoint sum `G ⊕g H` 在 `Sum.lean`）。

### 5.2 引理 A（最优先、最容易，已编译）

**Prop 1 的算术内核**：把每张卡的最高指数换成 `e(G−v)`，得到 `(n−2)m` 的线性计数。这个引理不需要多项式多重集、不需要图重构，完全靠有限集计数，是最容易落地的第一块。

```lean
import Mathlib
open SimpleGraph
namespace D1Audit
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Proposition 1, one-card form: deleting `v` removes exactly `deg v` edges. -/
theorem card_edgeFinset_induce_compl_eq (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.induce ({v}ᶜ : Set V)).edgeFinset.card = G.edgeFinset.card - G.degree v := by
  rw [G.card_edgeFinset_induce_compl_singleton v, G.card_edgeFinset_deleteIncidenceSet v]

/-- Proposition 1, counting core: the sum of the top exponents `e(G - v)` of the
deck cards is `(n - 2) * e(G)`. -/
theorem sum_card_edgeFinset_induce_compl (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 2 ≤ Fintype.card V) :
    ∑ v : V, (G.induce ({v}ᶜ : Set V)).edgeFinset.card
      = (Fintype.card V - 2) * G.edgeFinset.card := by
  have hcard : ∀ v : V, (G.induce ({v}ᶜ : Set V)).edgeFinset.card
      = G.edgeFinset.card - G.degree v := fun v => card_edgeFinset_induce_compl_eq G v
  have h1 : ∑ v : V, ((G.edgeFinset.card - G.degree v) + G.degree v)
      = Fintype.card V * G.edgeFinset.card := by
    calc
      ∑ v : V, ((G.edgeFinset.card - G.degree v) + G.degree v)
          = ∑ _v : V, G.edgeFinset.card := by
              refine Finset.sum_congr rfl ?_
              intro v _
              exact Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)
      _ = Fintype.card V * G.edgeFinset.card := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges] at h1
  have h2 : Fintype.card V * G.edgeFinset.card
      = (Fintype.card V - 2) * G.edgeFinset.card + 2 * G.edgeFinset.card := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h]
  rw [h2] at h1
  rw [Finset.sum_congr rfl (fun v _ => hcard v)]
  omega

end D1Audit
```

可用于 Prop 1 的后续步骤：定义 `natDegree`/最高指数并从 deck 读出；`n≥3` 时 `(n−2)` 可除；把 `M_v` 的映射写成 `Multiset`。注意 Lean 的自然数减法用 `Nat.sub_add_cancel` 等处理，不要直接对 ℕ 用 `Finset.sum_sub_distrib`（需要 `SubtractionCommMonoid`；`omega` 在上面的写法里收尾即可）。

### 5.3 引理 B（第二块：把定义对象落下，已编译）

**`P_G` 的 Lean 定义 + 一个 sanity check**。`P_G(1)=2^n` 既验证定义，也给出「每张卡已知 `n−1`」的第二种方式；下一步可形式化 `(P G).natDegree = G.edgeFinset.card`（最高次系数为 `2^{#isolated}`，非零；需处理 Finset 上的多项式次数/系数）。

```lean
namespace D1Audit
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The induced-edge-count polynomial `P_G(x) = ∑_{S ⊆ V} x^{e(G[S])}`. -/
noncomputable def P (G : SimpleGraph V) [DecidableRel G.Adj] : Polynomial ℕ :=
  ∑ S : Finset V, (Polynomial.X : Polynomial ℕ) ^ (G.induce (S : Set V)).edgeFinset.card

omit [DecidableEq V] in
/-- Sanity check: `P_G(1) = 2^{|V|}`, so each card also reveals `n - 1`. -/
theorem eval_one_P (G : SimpleGraph V) [DecidableRel G.Adj] :
    (P G).eval 1 = 2 ^ Fintype.card V := by
  rw [P, show (∑ S : Finset V, (Polynomial.X : Polynomial ℕ) ^
        (G.induce (S : Set V)).edgeFinset.card).eval 1
      = Polynomial.evalRingHom 1 (∑ S : Finset V, (Polynomial.X : Polynomial ℕ) ^
        (G.induce (S : Set V)).edgeFinset.card) from rfl]
  rw [map_sum]
  simp

end D1Audit
```

建议下一步的 deck 定义（尚未编译，但语法上沿用上面的 `P`）：

```lean
noncomputable def D1 (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset (Polynomial ℕ) :=
  Finset.univ.val.map (fun v : V => P (G.induce ({v}ᶜ : Set V)))
```

这样「D1 决定 m 与度序列」可以写成 `D1 G = D1 H → ...` 的定理；需要 `Multiset` 的计数/求和引理。更远的目标 `P` 的可乘性（`P (G ⊕g H) = P G * P H`）与 star 公式 `P (K_{1,a}) = 2^a + (1+x)^a` 是 Conjecture 的代数基础，但工作量明显大于 A/B，先做 A/B。

> 工程参考：社区有 Lean 4 的 reconstruction-conjecture 项目（`SamuelSchlesinger/reconstruction-conjecture`），其 README 将 `SameDeck.card_edgeFinset_eq` 列为已证（edge count 可由 deck 恢复）。未完整审计，但可作为 deck/边计数 API 的参考：<https://github.com/SamuelSchlesinger/reconstruction-conjecture>。

---

## 6. 轻量复核记录（收到「不要穷举」消息之前已完成，之后未再计算）

- 环境：随 Python 3.12 的临时 venv 中安装 networkx 3.7（只写临时目录，未改仓库）；脚本遍历 `networkx.generators.nonisomorphic_trees(n)`，n=3..15，过滤直径 4 的树。
- 直径-4 树棵数：n=5..15 分别为 1, 2, 5, 8, 14, 21, 32, 45, 65, 88, 121；**到 n=11 累计 83 棵**，与 draft §5 一致；到 n=15 累计 **402 棵**。
- 对每棵直径-4 树检查并通过（0 个异常）：
  1. 中心度 k 确实在 admissible 集合中，且按「删一个 k + `n−1−k` 个 1」提取出的 `{a_i}` 等于真实邻居叶数；
  2. 中心卡公式 `C_k=P_{T-c}` 与 `∏F_{a_i}` 一致；
  3. **Conjecture**：admissible k 中「`C_k` 出现在 D1(T)」的恰为实际中心度；
  4. Prop 7（中心度为最大度时，由 `k=Δ` 与提取的 `{a_i}` 重建的树与 T 同构）；Prop 8（admissible 唯一时同上）；Prop 9（a,b 的常数项/二次方程恢复与 D1 一致）。
- 另复核了 Prop 6 的 T1/T2：度序列、直径、删点后卡多项式（§2.6 表）全部与 draft 一致；`P(1)=32` 校验。
- 这仅是**有限、小规模**的验证，不是证明；按 lead 要求未再扩展或做其他枚举。

---

## 7. 建议的修改清单（按优先级）

1. **全局加 `n≥3`**，并在 §1 写明确 n=2 碰撞 `D1(K2)=D1(2K1)={2,2}`（说明 n>2 的必要性）。Prop 2–5 的陈述各自带上条件，或开篇声明「以下默认 n≥3」。
2. **重写 Prop 2 的证明**：用 `μ_{n−s}=s·a_s`、`a_s=μ_{n−s}/s` 取代「degree multiset gives `{n−s_i}`」；可附 `K_{2,3}` 检查。
3. **修正 Prop 9 措辞**：二次方程根是 `2^a,2^b`，再取 log₂ 得 `{a,b}`；同时可注明该类 admissible 集合含 `{2,a+1,b+1}`，故相对 Prop 7 和 Prop 8 都是新的。
4. **Prop 7/8 补重数说明**：令 `z=#{i:a_i=0}`，说明删 `L=Σa_i` 个 1 后仍余 z 个 1，剩余恰为 `{a_i+1}`。
5. **Prop 6 补一句**：「m=5，故最大指数 2 的卡唯一，属于度 3 顶点；两 deck 若相等则该卡必须相等，但计算不同」。
6. **更新 §4 Status**：「Propositions 1-4 are proved here」已过时；在修好 Prop 2 后改为「Prop 1–9 proved (non-formalized)」，并保留「all trees/all graphs D1 completeness 仍只是项目内 open」。同时重排编号顺序（当前 §5, §6 在 §3, §4 之前），避免交叉引用「§3」指向文后。
7. **文献引用**：在 D1 定义附近加一小段 Q/ψ 的关系（`P_F = Q(F;x,x^{−1}) = ψ(F;x,x^{−1},1)` 对森林成立；Q-deck 重建定理不等价于 D1 完备；D1 完备蕴含 reconstruction conjecture）。列出上述 URL，并把「open」限定在项目内。
8. 其余无数学内容要改：Prop 1 的证明、Prop 3–5 的结论、Prop 6 的数值、Prop 8 的证明、Prop 9 的计算都成立；Conjecture 未被反例击中，但只到 n≤15 的有限证据。

---

## 8. 补记（同日稍晚）：`d1-counterexample.md` 的 Lemma 1 与 Theorem 2 审计

对象：`higher-cost/team/d1-counterexample.md`（d1-counterexample，task-51）。只审计重点 Lemma 1 与 Theorem 2，并核对 lead 指出的笔误；没有运行计算。§3–§5 的例证不在本次重点内，未独立重算（§4 的 `M` 例子另行手算核对，见 §8.4）。

### 8.1 结论

- **Lemma 1：正确。** `P_{T-v}` 的最高项系数确实是 `2^{l(v)}`，其中 `l(v)` 是 v 在 T 中的叶子邻居数；`d(v)` 由最高指数 `e(T−v)=n−1−d(v)` 读出，`l(v)` 由最高项系数取 log₂ 读出。证明没有漏洞。`n>2` 其实是保守条件：该引理对 n≥1 也成立（n=1：`P_{∅}=1=2^0`；n=2：`P_{K1}=2=2^1`），保留它无害。
- **Theorem 2：正确。** 证明只用 D1 导出的配对多重集 `M(T)={(d(v),l(v)):v∈V(T)}`；删去全部 `(1,0)` 后，中心对 `(k,z)` 是剩余多重集中唯一满足 `d−l≥2` 的元素（值恰为 `p≥2`）。由它恢复 `k` 与完整的 `{a_i}`，从而恢复 T。没有循环依赖、没有搜索、没有用 center-card conjecture。
- **Corollary 3：正确**（与直径 ≤3 的已证情形合并；小阶树 n≤2 单独显然）。
- **笔误核实：lead 的怀疑正确。** `d1-counterexample.md` 第 66 行 `A+z = n−1−k` 是错的。令 `p=#{i:a_i>0}`、`z=#{i:a_i=0}=k−p`、`A=Σa_i`，则
  `n = 1 + k + A = 1 + p + z + A`。
  因此
  `#{(1,0) 在 M(T) 中} = A + z = n − 1 − p`，
  而
  `A = n − 1 − k`。
  第 66 行应改为 `#(1,0)=A+z=n−1−p`（或分两句：`A=n−1−k` 且 `#(1,0)=A+z=n−1−p`）。**该笔误不影响 Theorem 2 的证明**：后文只用 `(k,z)=(p+z,z)`、`k−z=p≥2` 删 `(1,0)` 之后的结构，没有用到这个错等式；只是把两件事（A 与 `#(1,0)`）黏在了一起。

### 8.2 Lemma 1 逐点核查

设 `F=T−v`，`l(v)=# {u∈N_T(v) : deg_T(u)=1}`。

1. 最高指数：T 是树，`e(T−v)=e(T)−d(v)=(n−1)−d(v)`。draft 写 `n−1−d(v)`，正确。n 由 D1 的 deck 基数给出（其实单张卡也有 `P_{T-v}(1)=2^{n−1}`，可独立读出 n−1）。
2. 最高项系数的计数解释：`[x^{e(F)}]P_F = # {S⊆V(F) : e(F[S])=e(F)}`。F 是森林，设其连通分支为 `C_1,...,C_r`（每个是树）。对每个分支：
   - 若 `|C|≥2`：`C[S]` 是 `|S|` 个顶点的森林，`e(C[S])≤|S|−1`。若 `S⊊V(C)` 则 `|S|≤|C|−1`，故 `e(C[S])≤|S|−1≤|C|−2<|C|−1=e(C)`。所以取满 `|C|−1` 条边只能 `S=V(C)`：恰好 1 种。
   - 若 `|C|=1`：`∅` 与 `{c}` 都诱导 0 条边，恰好 2 种。
   各分支的边数和是 `e(F)`，所以 `S` 取满 `e(F)` 条边必须每个分支都取满。最高项系数 = `2^{#{isolated components of F}}`。正确（draft 的「only subset … is V(C)」成立；补一句「否则 |S|≤|C|−1」更稳）。
3. 孤立分支 ↔ 叶子邻居：`T−v` 的分支与 v 的邻居 u 一一对应；u 所在分支只有 `{u}` 当且仅当 u 在 T 中除 v 外没有别的邻居，即 `deg_T(u)=1`，即 u 是 T 的叶子。故孤立分支数 `i(F)=l(v)`。正确。
4. 边界 `e(F)=0`：F 无边时「最高项」是常数项。例如 v 是星 K_{1,k} 的中心时，F 有 k 个孤立点，`[x^0]P_F=(1+1)^k=2^k=2^{l(v)}`，也吻合。draft 没漏这种情形。
5. 传递到 `M(T)`：每个卡 `P_{T-v}` 给出 `(d(v),l(v))`；把 n 张卡逐一映到 pair 即得多重集 `M(T)`（重数保留）。draft 的「Hence D1 determines the paired multiset M(T)」正确。

### 8.3 Theorem 2 逐点核查

1. **结构参数化**：直径 4 的树有唯一中心 c，`ecc(c)=2`，故每个非邻居顶点距 c 为 2；邻居 `u_1,...,u_k` 的除 c 外邻居只能是叶子（否则到 c 距离 3）。设 `a_i≥0` 是 u_i 上的叶数；则 `n=1+k+A`，`T` 由 k 和 `{a_i}` 的无序多重集唯一决定。正确。
2. **`p≥2`**：若 p=0，T 是星，直径 ≤2；若 p=1，只有一个分支能到距离 2，任何两点距离 ≤3（深度 2 的叶子到别的分支叶子走 c，长度 3；同一分支内 ≤2）。与直径 4 矛盾。故 `p≥2`。正确。
3. **配对清单（含重数）**：
   - `a_i>0` 的 `u_i`：度 `a_i+1`；其叶子邻居正好是它的 `a_i` 个叶子（c 的度 k≥p≥2，不是叶子），故对为 `(a_i+1,a_i)`，差为 1。正确。
   - 中心 c：度 k；其叶子邻居恰是那些 `a_i=0` 的 `u_i`（它们本身是叶子），故它贡献 `(k,z)`，其中 `z=#{i:a_i=0}=k−p`；即 `(k,z)=(p+z,z)`，`k−z=p≥2`。
   - 叶子：n≥5 时每个叶子度 1、唯一邻居不是叶子，所以 `l=0`，贡献 `(1,0)`；反之 `(1,0)` 的顶点必是度 1 的叶子。叶子总数 = `Σa_i`（挂在 u_i 下的）+ `z`（本身是叶子的零分支邻居）= `A+z`。**这里 `A+z=n−1−p`，不是 `n−1−k`**（见 §8.1）。
   - 所以 `M(T)` 删去全部 `(1,0)` 后 `R = {(a_i+1,a_i):a_i>0} ∪ {(k,z)}`，重数为 `p` 个分支对 + 1 个中心对；没有遗漏其他顶点（非叶顶点只有中心与 p 个正分支顶点）。
4. **中心的唯一识别**：R 中分支对的 `d−l=1`；中心对 `d−l=p≥2`。所以 `(k,z)` 是 R 中唯一满足 `d−l≥2` 的元素，且 `d−l` 直接给出 p。注意这里识别不靠度数大小（`deg(c)=k` 可能与某个 `a_i+1` 并列），所以避开了 draft 中 Prop 7 需要的「中心为最大度」假设；这也是 Theorem 2 覆盖所有直径 4 树的关键。正确。
5. **恢复完整多重集**：删去中心对后剩下 p 个 `(a_i+1,a_i)`（`a_i>0`），第二坐标给出所有正 `a_i`（映射 `a↦(a+1,a)` 单射，重数保留）；`z=k−p` 给出 0 的个数。于是 `{a_i}` 的完整多重集（含重数）恢复，T 由它和 k 唯一决定。正确。
6. **无循环 / 无隐藏假设**：Lemma 1 只依赖 P 的定义与森林计数；Theorem 2 只依赖 Lemma 1 与 D1 的 deck 基数。没有用 Prop 1 的 `n>2` 条件（deck 基数直接给 n），没有用 center-card matching conjecture，也没有用搜索。`M(T)` 是比 D1 弱得多的不变量却已足够，这一点的逻辑成立。
7. **与旧定理的关系**：Theorem 2 覆盖所有直径 4 树，因此确实「subsumes Proposition 7–9」；旧证明仍各自正确，可作为更初等/特例的检查。`D1_DECK_PROOF_ATTEMPT.md` 的 Conjecture 对直径 4 完备性不再是必需（Theorem 2 给出直接算法：由 D1 算 `M(T)` → 删 `(1,0)` → 取唯一 `d−l≥2` 的对 → 读 `k,p,z` 与正 `a_i`）。报告 §3–§5 的小例证（P 在 n=10 树、n=11 caterpillar 上不单射等）本次未重算，不影响上述审计。

### 8.4 顺手手算核对与修改建议

- §4 的 `M` 例子 `(1,0,2,3)` 与 `(1,2,0,3)`：两者均为 10 个顶点、非互为反转；配对多重集确为 `(4,3)+(4,2)+(2,1)+(2,0)+6(1,0)`。手算方法：端点核心点贡献 `(a_i+1,a_i)`，内部核心点贡献 `(a_i+2,a_i)`，叶子贡献 `(1,0)`，逐位置汇总即得。无误。
- `d1-counterexample.md` 第 66 行：把 `A+z = n-1-k` 改为 `A+z = n-1-p`（并另写 `A=n-1-k`）。例如文中的 `k=3,(a_1,a_2,a_3)=(2,1,0)`：`n=7, A=3, p=2, z=1`，`#(1,0)=4=n−1−p`，而 `n−1−k=3=A`，正好显示原式少了一个 z。
- Lemma 1 第 26–29 行可补半句「若 `S⊊V(C)` 则 `|S|≤|C|−1`，故 `e(C[S])≤|S|−1≤|C|−2`」，让「only subset」的论证显式。
- Lemma 1 的 `n>2` 可删（或注明对所有 n 成立）；不影响任何后续。
- 文档标题里的 "and a failure of `P`-based leaf induction" 与摘要的小例证是另一条线（反例/陷阱），与 Theorem 2 的主结论要分开读；若以后有人把 §3 的 `P`-碰撞误读成 D1 反例，可加一句「这些都不是 D1 碰撞，D1 都区分它们」。draft 已有此说明，保留即可。
- 更新 `D1_DECK_PROOF_ATTEMPT.md` 的 Status：可写「直径 ≤4 由 `d1-counterexample.md` Theorem 2 证明；Prop 7–9 作为特例保留；all trees/all graphs 仍只是项目内 open」。

---

### 附：文献 URL 一览

- Tittmann–Averbouch–Makowsky, *The enumeration of vertex induced subgraphs with respect to the number of components*: <https://arxiv.org/abs/0812.4147>（ar5iv 全文 <https://ar5iv.labs.arxiv.org/html/0812.4147>，Theorem 27 在 §7 Reconstruction）
- Hou–Liao, *Note on the subgraph component polynomial*: <https://arxiv.org/abs/1311.6856>
- Tittmann, *Graph Polynomials: The Eternal Book*（2024）: <https://www.researchgate.net/publication/377572474_Graph_Polynomials_The_Eternal_Book>
- Sciriha–Stanić, *The polynomial reconstruction problem: The first 50 years*: <https://www.sciencedirect.com/science/article/abs/pii/S0012365X23000353>
- Thatte, *Kocay's lemma, Whitney's theorem, and some polynomial invariant reconstruction problems*: <https://arxiv.org/abs/math/0507375>
- Dufresne–Jeronimo–Kenkel–Lindo–Villamizar, *Shuffling the Deck: Invariant Theory and the Graph Reconstruction Conjecture*: <https://arxiv.org/abs/2604.16567>
- Lean reconstruction 项目参考：<https://github.com/SamuelSchlesinger/reconstruction-conjecture>
