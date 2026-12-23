# 有限可达/安全博弈与交替不动点

`game_semantics.py` 是一个有限双人博弈原型：

- 顶点由两个玩家拥有；
- `attractor(graph, owners, target, player=p)` 计算玩家 `p` 能强制到达
  `target` 的区域：
  - 在 `p` 的顶点，存在一个后继已在区域中即可；
  - 在对手顶点，所有后继都必须在区域中；
  - 从 `target` 开始迭代最小不动点。
- `safety_region(graph, owners, bad, player=p)` 是玩家 `p` 能强制避免
  `bad` 的区域，等于顶点全集减去对手到 `bad` 的吸引域。

因此：

\[
\text{可达吸引域} = \text{最小不动点（存在/全称交替）},
\]
\[
\text{安全获胜域} = \text{最大不动点的补集形式}.
\]

`test_game_semantics.py` 检查存在/全称条件、安全补集和非法输入，共 4 个测试。
这是有限求值算法；一般交替最小/最大不动点（\(\mu\)-演算）和无限游戏
策略还未形式化。

`mu_calculus.py` 已提供有限模态 μ-演算原型（并/交、`Diamond`/`Box`、
嵌套 `Lfp`/`Gfp`），见 `MU_CALCULUS.md`；完整的一般嵌套不动点 Lean
形式化仍未完成。

## 策略提取

`game_semantics.py` 还提供：

- `attractor_ranks`：记录吸引域中每个顶点被加入时的迭代层数；
- `winning_strategy`：在玩家控制且非目标的获胜顶点选择层数严格下降的后继，
  给出位置无关（memoryless）的策略片段。

测试覆盖了层数严格下降。`lean/GameSemantics.lean` 已形式化同一有限
吸引域的最小不动点与安全补集；Lean 中的完整策略正确性和一般嵌套
（交替）不动点仍未形式化。

## Ranked strategy certificate（Lean）

新增 `StrategyCertificate.lean`：

- `RankedStrategy`：区域、自然数 rank、玩家/对手的后继严格下降条件；
- `RankedStrategy.strategy`：提取 memoryless 策略；
- `ranked_strategy_winning`：任何从区域出发、按该策略进行的无限 play
  必然到达目标（否则 rank 给出严格下降的自然数序列，矛盾）。

这是策略正确性的证书定理；从 `leastAttr` 构造 rank 证书仍未形式化。

## 从吸引域提取证书

新增 `AttractorStrategy.lean`：

- `attrIter`：从 `∅` 迭代 `attrStep`；
- 证明迭代终会固定，并等于 `leastAttr`；
- `attrRank`：顶点首次进入迭代的层数；
- `attractorCertificate`：由 `leastAttr` 自动构造 `RankedStrategy`；
- `attractor_strategy_winning`：提取的 memoryless 策略保证可达目标。

这完成了有限可达博弈中“最小不动点 → rank 证书 → 策略正确性”的闭环。
