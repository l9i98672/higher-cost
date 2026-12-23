# 两层嵌套不动点的 Lean 语义

`lean/NestedFixedPoint.lean` 研究：

\[
\operatorname{lfp} X.\operatorname{gfp}Y.F(X,Y)
\quad\text{和}\quad
\operatorname{gfp} X.\operatorname{lfp}Y.F(X,Y),
\]

其中 \(F:\mathcal P(\alpha)\times\mathcal P(\alpha)\to\mathcal P(\alpha)\)
单调。

形式化构造：

- `innerGfp F hF`：固定外层 `X` 后内层的最大不动点；
- `innerGfp_monotone`：内层 gfp 对外层参数单调；
- `nestedLfp`：对 `X` 再取最小不动点；
- `nestedLfp_fixed`：外层固定点性质；
- `innerLfp` / `innerLfp_monotone` / `nestedGfp` / `nestedGfp_fixed`：
  对偶的 `gfp-lfp` 构造。

这是 **两层语义嵌套**，不是完整的语法、求值器和任意深度 μ-演算的
Lean 形式化；任意深度语法和求值器目前仍由 Python `mu_calculus.py` 原型承担。
