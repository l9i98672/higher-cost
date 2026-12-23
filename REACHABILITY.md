# 有限关系可达闭包

对有限集合上的关系 `R`，定义关系步

```
relationStep R S = { y | ∃ x ∈ S, R x y }.
```

`lean/Reachability.lean` 形式化了：

- `relationStep_monotone`：关系步单调；
- `finite_relation_least_fixed_point`：有限关系存在最小固定点
  `X = S ∪ relationStep R X`；
- `reachOperator_fixed_closed`：这样的 `X` 包含 `S` 且对 `R` 的后继封闭。

因此，对关系生成的一类集合值代价算子，“从 `S` 可达的全部状态”可以
严格表示为最小不动点；这与任意非单调集合值算子的轨道族不同。
