# 幂集提升塔的可执行表示

`prototype.CostTower` 把一个基础集合算子 `C` 的幂集提升按层级打包：

```
L_0 = C
L_{n+1}(A) = { L_n(S) | S ∈ A }
```

- `level(depth)` 返回 `lift^depth(C)`；
- `apply(depth, state)` 在对应层级应用一次；
- `iterate(depth, state, steps)` 迭代；
- `orbit(depth, state, max_steps=...)` 返回有限轨道。

例如取 `C(S) = {|S|}`：

```
L_0({0,1}) = {2}
L_1({{0,1}}) = {{2}}
L_2({{{0,1}}}) = {{{2}}}
```

这对应 `Hierarchy.lean` 中的定理

```
(liftOperator F)^[n] {S} = {F^[n] S}
```

以及轨道族桥接

```
orbitFamily F S =
  {T | ∃ n, (liftOperator F)^[n] {S} = {T}}.
```

`CostTower` 是有限、可执行的表示；它不自动处理无限层级或超限迭代。

## Lean 的依赖类型塔

`lean/PowerTower.lean` 已编译通过，定义

```lean
PowerTower β : ℕ → Type
```

并证明 `liftAt_iteratedSingleton`：把 `F` 提升到第 `n` 层后，
单元素族的迭代轨道对应 `F S` 的单元素轨道。
