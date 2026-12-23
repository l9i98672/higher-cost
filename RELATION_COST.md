# 关系生成的集合值代价算子

任意集合值运算符不一定单调；一类自然子类是**关系像算子**。给定关系
\(R \subseteq \alpha \times \alpha\)，定义

```
image_R(S) = { y | ∃ x ∈ S, (x, y) ∈ R }.
```

`lean/RelationCost.lean` 形式化了它的基本性质：

- `relationImage_monotone`：它单调；
- `relationImage_empty`：空集送到空集；
- `relationImage_union`：它保持集合的并；
- `relationImage_iUnion`：它保持任意集合族的并。

因此关系像算子在有限/无限集合上都是并连续的，适合用最小不动点表达
“从初值可达的全部状态”；这是集合值代价的一个有结构、可分析的子类，
但不是所有集合值算子的语义。

例如 `NonMonotone.lean` 中的补集算子是反例：它既不单调，也不保持并。

`OmegaReach.lean` 进一步证明：由关系像生成的算子，其可达闭包就是
\(\bigcup_n (\operatorname{image}_R)^{[n]}(S)\)，且它是包含初值且对关系
封闭的最小集合。这个结论不需要有限性假设。

`ClosureLFP.lean` 再把它与完备格上的最小不动点统一：
`(reachHom R S).lfp = omegaReach R S`。
