# 最大不动点与安全语义

`lean/GreatestFixedPoint.lean` 开始第 2 个方向：从最小不动点/可达性转向
最大不动点/安全性。

对完备格上的单调映射 \(F:\alpha\to\alpha\)：

- `safety_invariant_le_gfp`：若 \(X\le F(X)\)，则
  \[
  X\le F.\mathrm{gfp}.
  \]
  也就是说，所有安全不变式都包含在最大不动点中；
- `transfinite_gfpApprox_zero` / `add_one` / `limit`：最大不动点的序数近似
  满足对偶的后继与极限规则；
- `transfinite_gfpApprox_exists_eq_gfp`：某个序数阶段到达
  \[
  F.\mathrm{gfp}.
  \]

这是最小不动点结论的对偶；它还没有覆盖交替最小/最大不动点或完整游戏语义。

## 有限博弈原型

`game_semantics.py` 已实现有限双人可达/安全博弈：

- `attractor`：玩家到目标的最小不动点吸引域，按顶点归属使用存在/全称后继；
- `safety_region`：补集形式的最大安全获胜域；
- `test_game_semantics.py`：4 个测试通过。

后续才是 Lean 中的一般交替固定点与策略形式化。
