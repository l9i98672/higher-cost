# 统一的代价语义地图

本项目把“集合的代价”按算子条件和层级分成以下语义。它们不是互相替代的
同一定理，而是在不同假设下唯一确定的对象。

## 1. 确定性像语义

给定 `T : α → α`，定义

```
Cost_T(S) = T[S]
```

f2toy `COST_SEMANTICS.md` 已固定此语义。对任意 `(U,T)` 唯一；
`Cost_T(Cost_T(S)) = T[T[S]]`，`Cost_T^n(S) = {T^n(s) : s ∈ S}`。

## 2. 有限单调最小不动点

有限 `Finset α` 上，单调 `F`：

- `OmegaClosure.lean`：`finite_monotone_least_fixed_point`，最小不动点存在；
- 从 `∅` 开始的膨胀迭代 `X ↦ X ∪ F(X)` 到达它；
- 有限性给出有限步证书。

## 3. 幂集提升塔

`liftOperator F A = {F(S) : S ∈ A}`：

- `PowerSetLift.lean`：迭代、复合、单元素轨道；
- `Hierarchy.lean`：轨道族
  `orbitFamily F S = {T | ∃ n, (liftOperator F)^[n] {S} = {T}}`；
- `prototype.CostTower`：可执行的 `L_0, L_1, L_2, ...` 提升塔；
- `PowerTower.lean`：Lean 依赖类型塔和提升单元素轨道定理；
- `TuringModel.lean`：有限支撑纸带图灵机的集合编码与一步代价算子；
- `liftOperator_monotone`：提升对任意 `F` 都单调（对家族包含关系）；
- `liftOperator_singleton_fixed`：单元素不动点提升为单元素不动点。

这把“直接迭代 F”和“在代价集合的幂集层继续求代价”统一为同一个有限塔。

## 4. 非单调轨道族

对任意 `F`，`OrbitFamily.lean` 定义
`orbitFamily F S = {F^[n] S : n ∈ ℕ}`，证明它是最小 `F`-封闭集。

- 有限底层类型时轨道族有限；
- 可以有循环而没有固定点（`NonMonotone.lean` 的补集算子）；
- 不能选出唯一“最终集合”，但轨道族本身由 `(F,S)` 唯一确定。

## 5. 关系生成的可达闭包

关系 `R` 给出 `relationStep R S = {y | ∃ x ∈ S, R x y}`：

- `RelationCost.lean`：单调、保持空集/并/任意并；
- `Reachability.lean`：有限集合上 `X ↦ S ∪ relationStep R X` 有最小不动点，
  即从 `S` 可达的闭包；
- 这是所有集合值算子中一个有结构、可证明最小固定点的子类。
- `OmegaReach.lean` / `ClosureLFP.lean` / `ReachabilityKleene.lean` 把
  关系可达闭包同时刻画为有限迭代之并、`OrderHom.lfp` 和某个超限阶段。
- `omegaReach R` 本身满足闭包算子的三条公理：单调、广延、幂等。
- `ClosureOperator.lean` 把这些公理打包成可复用的 `ClosureOperator α` 结构。
- `UnionPreserving.lean` 说明有限集合上的关系像算子正好是保持空集与并的算子。
- `MonotoneClosure.lean` 把闭包构造推广到任意单调 `F : Set α →o Set α`：
  `monotoneClosure F S = lfp (X ↦ S ∪ F X)`，并证明闭包三公理。
- `MonotoneClosureOrdinal.lean` 说明某个超限阶段可达到该单调闭包。

## 6. ω-连续与超限迭代

- `KleeneIteration.lean`：完备格上 ω-连续单调 `F`
  \[
  F.\mathrm{lfp}=\bigsqcup_n F^{[n]}(\bot);
  \]
- `TransfiniteIteration.lean`：完备格上单调 `F` 的序数近似
  \(X_0=x,\ X_{\alpha+1}=F(X_\alpha)\)，极限处取上确界，某个序数阶段
  到达最小不动点；
- 前者是 Mathlib `fixedPoints.lfp_eq_sSup_iterate` 的封装，后者是
  `OrdinalApprox.lfpApprox` 的封装；
- 二者都使用非构造性/序数语义，不是有限步停机算法。

## 7. 不可判定边界

任意图灵可计算规则可以编码停机问题；因此无限系统的停机、最终稳定、
语义等价等一般不可判定。`UNDECIDABILITY.md` 区分：

- 有限全集 + 有限步数：可穷举；
- 完备格/单调/连续：可证明固定点存在，但不提供通用停机算法；
- 一般可计算无限规则：不可判定。

## 8. 尚未解决

- 一般非单调集合值算子的“唯一代价语义”：目前只有轨道族这一规范对象，
  以及按需选择的投影/提升；
- 关系闭包与超限迭代在统一类型层面的互相翻译；
- 不可判定性本身在 Lean 中的完整形式化；
- 超出有限/序数语义的更高阶类型塔。
