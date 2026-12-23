# 有限轨道的可判定算法

`finite_decision.py` 提供一个明确终止的有限过程：

```
decide_finite_orbit(operator, start, universe=U)
```

给定有限全集 `U`、`start ⊆ U` 和保持 `U` 的算子，穷举上限设为

\[
2^{|U|},
\]

因为 `P(U)` 共有这么多子集。迭代到第一次重复时返回：

- 起始集合和轨道中的不同状态；
- `cycle_start`、`cycle_length`；
- 有限步证书 `bound`。

若算子离开有限全集或起点不在全集内，抛出 `ValueError`；理论上有限过程
不会出现“预算耗尽仍未重复”的情况。

`test_finite_decision.py` 检查了补集循环、膨胀闭包和非法输入，共 3 个测试。

## 边界

这是**有限可判定算法**，不是通用图灵机停机判定器。它依赖：

- 显式有限全集；
- 对子集封闭的算子；
- `2^|U|` 的指数级预算。

对无限可计算规则，相关停机/稳定问题仍一般不可判定；见
`UNDECIDABILITY.md`。
