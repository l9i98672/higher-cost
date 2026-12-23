# 无限状态博弈与超限吸引域

`lean/InfiniteGame.lean` 把有限可达博弈推广到任意状态类型：

- `SetGame V`：`owner : V → Bool`、`succ : V → Set V`；
- `setAttrStep G p T X`：
  - 目标 `T`；
  - 玩家顶点存在后继在 `X`；
  - 对手顶点所有后继在 `X`；
- `setAttrHom`：作为 `Set V →o Set V` 的单调前置算子；
- `infiniteAttr`：`OrderHom.lfp`，无限状态可达吸引域；
- `infiniteAttr_fixed` / `infiniteAttr_least` / `target_subset_infiniteAttr`；
- `infiniteAttr_at_some_ordinal`：某个序数阶段的 `lfpApprox` 到达它；
- `infiniteSafety`：对手吸引域的补集。

这给出了无限状态下的**语义固定点与超限近似**；位置无关策略在无限
博弈中的形式化还需要选择/良基排名与额外假设，尚未声称完成。

`InfiniteStrategyCertificate.lean` 已给出一个 **自然数 rank** 的无限博弈
策略证书：

- `SetRankedStrategy`：任意状态类型上的区域与 rank；
- `SetRankedStrategy.strategy`：memoryless 策略；
- `infinite_ranked_strategy_winning`：沿策略的无限 play 必达目标。

这是充分条件型的策略 soundness；一般的超限秩策略提取和任意无限吸引域
的策略完备性仍未形式化。

`OrdinalStrategyCertificate.lean` 进一步把 rank 推广到 `Ordinal.{0}`：

- `OrdinalRankedStrategy`；
- `ordinal_ranked_strategy_winning`：若 rank 沿 play 严格下降，则不可能
  永远不到达目标（使用 Mathlib 的序数良基性）。

这一阶段是**证书 soundness**；下面的文件进一步完成了从无限吸引域自动
提取序数 rank 证书。

`InfiniteAttractorStrategy.lean` 现已完成自动提取：

- `gameApprox`：`OrdinalApprox.lfpApprox` 的无限吸引域近似；
- `attrOrdinalRank`：顶点首次进入近似的序数层数；
- `infiniteAttractorCertificate`：从 `infiniteAttr` 自动构造
  `OrdinalRankedStrategy`；
- `infiniteAttractor_strategy_winning`：提取的策略保证到达目标。

注意：`OrdinalStrategyCertificate.lean` 的 rank 类型已从 `Ordinal.{0}` 推广为
与状态类型同宇宙的 `Ordinal.{u}`。
