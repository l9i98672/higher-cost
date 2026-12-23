# OpenAI 2026-12-14 后续论文：Simultaneous adelic comparison and arithmetic tensor geometry

检索时间：2026-12-21

## 来源

- OpenAI, *Simultaneous adelic comparison and arithmetic tensor geometry*,
  2026-12-14, 162 页。
- 官方目录：
  https://github.com/openai/math/tree/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026
- 本地 PDF：`tmp/atg/simultaneous_adelic_paper.pdf`
- 本地 README 摘录：`tmp/atg/online_adelic_readme.md`

## Theorem 1.3 的要点（p.3）

论文给出一个 Q 上的几何张量泛函 `H`，并对每个素数 `p` 给出局部泛函
(`v, P_1`) 的 Borel 概率律。缩放定义为

\[
P_\lambda(T;x)=\lambda P_1(T;x/\lambda),\qquad \lambda>0.
\]

对每个非零、整系数的放置张量 `T` 和每个 `λ>0`，在证据分支持上都有

\[
P_\lambda(T)\le H(T),
\]

并且总期望亏损满足

\[
\sum_p \mathbb E_{\lambda,p}[H(T)-P_\lambda(T)]
\le \lambda h_\infty(T).
\]

这里的 `h∞` 是所有数域嵌入下对数 Frobenius 范数的平均。论文强调：

- 每个素数上“一个概率律对所有张量和所有尺度同时有效”；
- 可以在同一个实现上计算整个构造中的多个张量，包括不同尺度；
- 开头的 rank/height 例子：两点相距 1 的矩阵，`H(T)=log q`，
  局部值由 Smith 因子的 `|d_j|_p` 控制。

## 与 2026-12-11 ATG 及本项目的关系

- 2026-12-11 的 `Arithmetic tensor geometry`（104 页，`tmp/atg/paper.pdf`）
  是 `Definition 5.1`、`Theorem 2.1` 和谱函数/数域传递的来源；
- 12-14 这篇是官方后续，重点是**同时 adelic comparison**：全局几何泛函与
  每个素数的局部概率律同时比较；
- 它和第 16 节的传递理论属于相邻但不同的路线；当前 `higher-cost` 只形式化了
  Dec 11 版本的 Definition 5.1、Theorem 2.1 的部分结果与块模型，
  尚未形式化 Dec 14 的 `H`、局部概率律或 Theorem 1.3；
- 现阶段不要把它接入 `Theorem 16.4/16.7` 的 Lean 陈述中，先用文献笔记
  理清定理依赖，避免把两个版本的假设混在一起。

## 相关外部论文

- arXiv:2612.21913（Pengbin Feng, 142 页, 2026-12-14）：
  *Arithmetic Tensor Geometry and the Cost of Sharing Information*，
  独立整理与应用扩展，不是 OpenAI 官方稿。
  https://arxiv.org/abs/2612.21913
- arXiv:2612.25854（Burc Gokden, 124 页, 2026-12）：
  *Tensor Restriction and Next-Token Response in Power Law Graph Attention*，
  有 Lean 4 / Mathlib 4.37 的形式化与 proof map。
  https://github.com/burcgokden/PLDR-LLM-Tensor-Geometry

## 下一步（研究侧）

1. 读 Dec 14 的 Theorem 1.3、第 4 节和第 7 节，整理其与 Dec 11
   Theorem 16.4/16.7 的差异；
2. 先完成 Dec 11 `Theorem 2.1` 的主定理拼装；
3. 再决定是扩展 Dec 11 的谱函数/传递理论，还是转向 Dec 14 的 adelic
   comparison；不要同时开两个大工程。

## 已开始的 Lean 预热（2026-12-23）

`lean/AdelicPrelude.lean` 已完成标量部分：

- `padicAbs p q = p^(-padicValRat p q)`；
- 有理数有限素数乘积公式 `prod_padicAbs_rat`；
- 全素数 `tsum` 版本 `scalar_adelic_tsum_zero`；
- `scalar_adelic_sum_zero`：λ=1 的 `∑_v -log|c|_v = 0`。

这还不是 Theorem 1.3：`H`、局部概率律 `P_λ`、期望亏损与
数域位点权重都未形式化。

`lean/AdelicFunctor.lean` 继续预热：

- `scalar_loss_eq_zero` / `scalar_loss_tsum_zero`：任意 λ 的标量损失；
- `soft` 与抽象 `TensorFunctional` 接口；
- `value_sharedLabel : W * log q`（从直接和规则推出）；
- 还没有 placement 几何、`W(S)=½∫h_S`、局部概率律或 `H`。
