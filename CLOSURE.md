# 关系闭包作为 `OrderHom.lfp`

对关系 `R` 和初值 `S`，定义集合上的单调算子

```
reachHom R S X = S ∪ relationImage R X.
```

`lean/ClosureLFP.lean` 证明：

```
(reachHom R S).lfp = omegaReach R S.
```

也就是说，可达闭包的三种定义已经连起来：

1. 关系像的有限迭代之并；
2. 包含 `S` 且对关系封闭的最小集合；
3. 单调算子 `X ↦ S ∪ image_R(X)` 的最小不动点。

这一步使用了 Mathlib 完备格上的 `OrderHom.lfp`，因此不是有限计算算法，
而是对关系像这类并连续算子的语义刻画。

`ReachabilityKleene.lean` 又把同一闭包接到迭代视角：

- `omegaReach R S = ⋃ n, (reachHom R S)^[n] ∅`（从空集开始的 ω-迭代）；
- 某个序数阶段 `lfpApprox (reachHom R S) ⊥ a` 等于 `omegaReach R S`。

因此对关系可达闭包：

\[
\text{有限迭代之并}
\;=\;
\text{数学意义下的 } \omega\text{-迭代}
\;=\;
\text{OrderHom.lfp}
\;=\;
\text{某个超限阶段}.
\]

`OmegaReach.lean` 还证明了 `omegaReach R` 是一个标准的闭包算子：

- `omegaReach_monotone`：单调；
- `subset_omegaReach`：广延（extensive）；
- `omegaReach_idempotent`：幂等；
- `omegaReach_closure`：以上三条的合并陈述。

因此关系可达闭包同时是闭包算子、最小不动点和迭代极限。

`ClosureOperator.lean` 把闭包算子的三条公理打包成一个结构
`ClosureOperator α`，并给出关系可达闭包的实例 `omegaReachClosure R`。

`MonotoneClosure.lean` 进一步推广到任意单调集合映射
\(F:\mathcal P(\alpha)\to\mathcal P(\alpha)\)：

\[
\operatorname{cl}_F(S)
=\operatorname{lfp}\bigl(X\mapsto S\cup F(X)\bigr).
\]

它证明 `cl_F` 单调、广延、幂等，并打包为 `monotoneClosureOperator F`。
关系可达闭包是这一构造的特例。

`MonotoneClosureOrdinal.lean` 还给出序数近似版本：

```lean
∃ a : Ordinal,
  lfpApprox (closeStep F S) ⊥ a = monotoneClosure F S
```

因此一般单调闭包同样处于 ω/超限迭代的框架中。
