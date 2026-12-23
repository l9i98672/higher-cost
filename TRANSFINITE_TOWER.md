# 无限/超限类型塔：边界记录

当前已形式化的是有限层塔：

```
PowerTower β 0 = β
PowerTower β (n+1) = Finset (PowerTower β n)
```

并证明了 `liftAt` 与单元素轨道 `iteratedSingleton` 的对应。

把 `n : ℕ` 替换为序数并不是简单地将递归扩展：

1. 后继层可以取 `Finset`；
2. 极限序数层需要构造一个能容纳此前所有层的类型（例如 `Sigma`/`ULift`
   或累积层级），否则无法在类型论中直接取“层级的并”；
3. 类型宇宙和累积类型塔的构造会改变 `Type u` 的编码，而且极限层的
   `Finset`/算子提升需要新的类型类；
4. 因此“对固定集合格上的算子做序数迭代”和“构造序数索引的类型塔”是
   两个不同问题：前者已在 `TransfiniteIteration.lean` 中完成（使用
   Mathlib 的序数近似），后者尚未解决。

## 一个原始超限类型塔

`lean/OrdinalTower.lean` 定义了一个序数索引的类型族：

```lean
OrdinalTower β o : Type (u + 1)
```

- `OrdinalTower β 0 = ULift β`；
- `OrdinalTower β (a + 1) = Finset (OrdinalTower β a)`；
- 极限序数 `a`：`Sigma (fun b : Set.Iio a => OrdinalTower β b.1)`。

这是一个实际的序数索引类型塔构造，但仍只是一个**原始类型塔**：

- 极限层使用 `Sigma` 标签并集，不是带规范嵌入的累积层级；
- 还没有把成本算子/升降映射沿塔提升；
- 有限层塔仍由 Python `CostTower` 与 Lean `PowerTower` 承担。

`lean/OrdinalTowerBridge.lean` 定义了映射

```lean
powerTowerToOrdinal : PowerTower β n → OrdinalTower β n
```

把有限层塔的每一层映射进对应的序数塔层；该映射的注入性、算子提升的
相容性仍未证明。

还定义了有限层上的函数提升：

- `powerTowerMap F`：在每一层逐点应用 `Finset.image`；
- `powerTowerMap_eq_liftAt`：它与已有 `liftAt` 相等。
- `powerTowerMap_iteratedSingleton`：它把单元素族
  `iteratedSingleton S n` 映到 `iteratedSingleton (F S) n`。
- `powerTowerMap_comp`：逐层提升与基础映射复合相容。
- `powerTowerMap_id`：逐层提升保持恒等映射。

尝试把 `ordinalTowerMap` 与 `powerTowerToOrdinal` 做直接相容性等式时，
遇到依赖类型转换（`cast`/`Eq.mp`）的改写障碍；该定理仍开放，未以
`sorry` 保留。

`OrdinalTower.lean` 还包含：

- `ordinalTowerSucc`：后继层的单元素映射 `x ↦ {x}`，并证明其注入性；
- `ordinalTowerLimitIncl`：极限层的 `Sigma` 标签嵌入。

极限层映射也证明了注入性：

- `ordinalTowerSucc_injective`；
- `ordinalTowerLimitIncl_injective`。

这些仍是原始塔上的层级映射；完整的累积嵌入和算子提升相容性仍未完成。

`ordinalTowerMap` 已给出一个基础算子提升构造：

```lean
ordinalTowerMap β f o : OrdinalTower β o → OrdinalTower β o
```

它在后继层逐点用 `Finset.image` 提升函数，在极限层通过 `Sigma` 标签
递归作用；但还没有证明它和有限层 `liftAt` 的相容性。

已拆出零层与后继层的具体计算规则：

- `ordinalTowerMap_zero`；
- `ordinalTowerMap_add_one`。
- `ordinalTowerMap_cast`：塔映射和层索引等式之间的类型转换相容。
