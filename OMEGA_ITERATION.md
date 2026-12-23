# 有限与 ω-迭代：第一版工作笔记

## 1. 固定点迭代

对集合值算子 `C : Set U → Set U` 和初值 `S`，定义普通迭代

```
X_0 = S
X_{n+1} = C(X_n).
```

`prototype.iterate_to_fixed_point(C, S)` 检测是否出现 `C(X_n) = X_n`。
这只给出有限步预算内的证据：`stabilized=False` 表示预算耗尽，不表示永不收敛。

在有限全集 `U` 上，`P(U)` 有 `2^|U|` 个元素；任意自映射最终周期（f2toy 的
`SetCost.lean` 已形式化）。若额外假设 `C` 单调且 `S ⊆ C(S)`，则轨道是递增链，
至多 `2^|U|` 步到达固定点。

## 2. 膨胀闭包（ω-迭代的有限前缀）

为了处理不一定从 `S ⊆ C(S)` 开始的单调算子，定义膨胀算子

```
X_0 = S
X_{n+1} = X_n ∪ C(X_n).
```

`prototype.omega_closure(C, S)` 迭代此序列。它总是递增的，所以在有限全集上
一定稳定；若 `C` 单调，稳定集合 `X` 满足 `C(X) ⊆ X`，是从 `S` 出发的最小
后固定点（post-fixed point）。有限偏序上的这一论证不需要真正的无限极限。

若 `C` 非单调，`X_n ∪ C(X_n)` 仍可迭代并稳定，但得到的稳定点只保证
`C(X) ⊆ X`，不保证是“最小固定点”；因此不能把它当作一般集合值算子的唯一
不动点语义。

## 3. 无限和超限迭代

在无限完备格 `L` 上，对单调 `C : L → L`，标准的 Kleene/超限迭代写为

```
X_0 = ⊥
X_{α+1} = C(X_α)
X_λ = sup_{α<λ} X_α       （λ 为极限序数）
```

若 `C` 连续（保持有向上确界），则最小固定点是某个 `X_α`（可能需 `α > ω`）。
若不连续，或 `C` 不单调，则极限步骤没有唯一选择。

这解释了两条边界：

1. 有限集合上的 ω-闭包是**可判定的有限计算**；
2. 无限集合上的真正超限迭代需要新的拓扑/序假设，并且通常不能由有限
   `max_steps` 证明。

## 4. 停机与不可判定性

若 `C` 是任意图灵可计算函数，判定是否存在 `n` 使 `C^n(S)` 到达固定点
（或判定所有轨道的性质）一般不可判定。有限全集上的“最终周期”结论不能
推广成任意无限系统的停机判定算法。

当前原型只实现有限前缀；它的价值是：

- 提供可执行的小例；
- 明确区分 `stabilized=True` 的有限证书和真正无限语义；
- 为下一步在 Lean 中形式化有限单调闭包和 `ω`-迭代假设做准备。

## 5. 下一步

1. 在 Lean 中形式化“有限单调膨胀轨道的闭包是后固定点，并在
   `2^|U|` 步内稳定”；
2. 定义 `ω`-迭代的抽象结构（限制在有限幂集，或使用 Mathlib 的
   `OmegaCompletePartialOrder` / `Ordinal`）；
3. 研究幂集提升塔与 `lift` 的交换恒等式；
4. 把不可判定性只作为边界记录，不声称提供停机判定器。

## 6. 已完成的 Lean 形式化

`lean/OmegaClosure.lean` 已本地编译通过，包含：

- `finite_inflate_eventually_fixed`：有限类型上 `X ↦ X ∪ F X` 的轨道最终固定；
- `finite_inflate_least_postfixed`：若 `F` 单调，稳定集包含于任何包含初值的
  后固定点 `Y`（`F Y ⊆ Y`），且 `F X ⊆ X`；
- `finite_monotone_least_fixed_point`：有限集合格上的单调 `F` 有最小不动点，
  由从 `∅` 开始的膨胀迭代到达；
- 没有形式化超限迭代或停机不可判定性。

## 7. 幂集提升的恒等式

`lean/PowerSetLift.lean` 已本地编译通过，形式化了：

- `liftOperator_iterate_apply`：\((L(F))^{[n]}(A)=A.image(F^{[n]})\)；
- `liftOperator_comp`：\(L(F\circ G)=L(F)\circ L(G)\)；
- `liftOperator_iterate_singleton`：\((L(F))^{[n]}(\{S\})=\{F^{[n]}(S)\}\)。

这把“代价的代价”中每一层的幂集提升与原来的有限迭代对齐；它不涉及无限极限。

## 8. Kleene 固定点定理

`lean/KleeneIteration.lean` 已本地编译通过，给出完备格上 ω-连续算子的
命名形式：

```
OrderHom.lfp F = ⨆ n, F^[n] ⊥
```

这是 Mathlib `fixedPoints.lfp_eq_sSup_iterate` 的封装。它说明在完备格和
ω-连续性条件下，ω-迭代的上确界就是最小不动点；超过 ω 的情形和非单调
情形还没有形式化。

## 9. 真正的超限迭代

`lean/TransfiniteIteration.lean` 已本地编译通过，使用 Mathlib 的
`OrdinalApprox.lfpApprox`：

- `transfinite_lfpApprox_zero`：\(X_0=x\)；
- `transfinite_lfpApprox_add_one`：后继步 \(X_{\alpha+1}=F(X_\alpha)\)；
- `transfinite_lfpApprox_limit`：在极限序数处取此前所有阶段的并/上确界；
- `transfinite_lfpApprox_exists_eq_lfp`：某个序数阶段到达最小不动点 \(F.\mathrm{lfp}\)。

这说明超过 \(\omega\) 的迭代在 **完备格 + 单调算子** 的语义下可以被形式化；
但它使用的是非构造性的序数理论，不是有限步算法，也不能判定任意图灵机停机。

## 10. 非单调情形与轨道族

`lean/NonMonotone.lean` 形式化了 `Finset Bool` 上的补集算子：
两步回到原集合，且没有固定点。没有单调性时，轨道可以循环，不能保证
最小不动点，也不能给循环中的某个状态赋予“唯一最终代价”。

可选的规范对象是完整轨道族
\(\mathrm{Orbit}_C(S)=\{C^n(S):n\in\mathbb N\}\)；有限 `U` 上它由
`(C, S)` 唯一确定，但它是“集合的集合”，与单个代价集合类型不同。
继续求“代价的代价”时必须明确采用哪种投影或幂集提升，见 `NONMONOTONE.md`。

`lean/OrbitFamily.lean` 进一步把完整轨道族定义为
\(\mathrm{orbitFamily}(F,S)=\{F^{[n]}S:n\in\mathbb N\}\)，并证明它是包含
\(S\) 且对 \(F\) 封闭的最小集合；这对任意集合值算子都成立，不要求单调性。

`lean/Hierarchy.lean` 把这个轨道族与幂集提升对齐：

```
orbitFamily F S = {T | ∃ n, (liftOperator F)^[n] {S} = {T}}.
```

这把“直接迭代 F”和“在幂集提升塔中迭代单元素族”统一起来。

`lean/RelationCost.lean` 还形式化了由关系 \(R\) 生成的一类集合值算子
`image_R(S) = {y | ∃ x ∈ S, (x,y) ∈ R}`：它单调并保持任意并，因此是
一个具有明确最小不动点/可达闭包语义的子类；补集算子说明一般算子未必如此。

`lean/Reachability.lean` 进一步在有限集合上定义 `relationStep R S`，并证明
`X ↦ S ∪ relationStep R X` 的最小固定点是包含 `S` 且对关系后继封闭的
可达闭包。

`lean/OmegaReach.lean` 则把同一结论推广到任意集合：对关系像算子，
\[
\mathrm{omegaReach}(R,S)=\bigcup_{n:\mathbb N}(\operatorname{image}_R)^{[n]}(S)
\]
是包含 `S` 且对关系封闭的最小集合，不需要有限性假设。这把关系闭包、
\(\omega\)-迭代和最小不动点放入了同一个定理链。
