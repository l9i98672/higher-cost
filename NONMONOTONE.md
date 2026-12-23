# 非单调算子：没有唯一极限，但轨道仍然存在

## 有限非单调轨道

有限全集 `U` 上，`P(U)` 是有限集合，因此任意 `C : P(U) → P(U)`
的轨道最终周期（这与 f2toy 的 `SetCost.lean` 中一般有限类型结论一致）。
但周期不一定是固定点。

具体例子：在 `Finset Bool` 上取补集

```
complement S = {false, true} \ S.
```

它没有固定点，且从任意集合出发都有周期 2：

```
{true} → {false} → {true}.
```

Lean 中的 `lean/NonMonotone.lean` 已形式化：

- `complementSet_iterate_two`：两步回到原集合；
- `complementSet_no_fixed_point`：没有任何固定点；
- `complementSet_not_monotone`：补集算子不单调；
- `complementSet_not_union_preserving`：不保持并。

## 为什么没有唯一极限

- 对单调算子，膨胀迭代有最小后固定点，`ω`-连续时 Kleene 迭代有最小不动点；
- 对非单调算子，轨道可以在多个状态之间循环，没有“更大/更小”的单调链；
- 除非额外指定拓扑/极限规则/选择规则，否则不能把某个循环状态当作唯一“最终代价”。

## 可选的规范语义：轨道族

虽然不能唯一选出“最终”集合，但可以直接把**完整轨道族**作为语义：

```
Orbit_C(S) = { C^n(S) | n ∈ ℕ }.
```

在有限 `U` 上这是有限集合，且由 `(C, S)` 唯一确定；它包含所有周期/前缀，
不会人为丢掉循环。`prototype.orbit_set` 返回不同状态集合，
`cycle_states` 返回周期部分。

但轨道族与“单个代价集合”类型不同：若要继续求“代价的代价”，必须先明确：

1. 是对轨道中的每个集合分别应用同一个 `C`；
2. 还是把轨道族当作新的全集，使用幂集提升 `lift(C)`；
3. 还是只取 `min`/`max`/最坏周期等标量投影。

这三个选择在非单调情形不等价；因此“代价的代价”只有相对于选定结构才唯一。

## Lean 的轨道族定理

`lean/OrbitFamily.lean` 已形式化轨道族

```
orbitFamily F S = {F^[n] S : n ∈ ℕ}
```

- `orbitFamily_closed`：它对 `F` 封闭；
- `orbitFamily_least`：它包含于任何包含 `S` 且对 `F` 封闭的集合；
- `orbitFamily_finite`：有限底层类型时它有限。

因此即使没有单调性，轨道族也是一个由 `(F, S)` 唯一确定的规范集合；
它不一定包含最小不动点，但完整记录了所有有限迭代。
