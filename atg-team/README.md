# ATG 小组工作摘要

这一目录是 2026-12-21 关于 ATG Definition 5.1 / Theorem 16.4 的理论
依赖与定义层小组产出。

## 1. 源文依赖图

`source-dependencies.md`

- 给出 Definition 5.1、Definition 16.1、Theorem 1.1、16.4、16.7 的精确
  陈述和直接依赖；
- 确认 Definition 5.1 本身不含 `Δ`、`w`、谱泛函或平面几何，是纯 dyadic
  线性代数渐近定义；
- 确认源文并不要求 `X,Y` 同格式；`atg_compare.py`/`atg_tensor.py` 已按
  该发现修正；
- 列出 minimal scope M1：先做 Definition 5.1 定义层与小引理，不承诺
  Theorem 1.1/16.4/16.7。

## 2. Lean 定义层

`definition-layer.md` 的完整 324 行 Lean 代码已提取并加入主项目：

- `lean/ATGTensor.lean`；
- `ModularLE`、`IsWitness`、`DyadicHeightLE`、`tensorPower`、
  `directCopies`、`restrict`、`HighError`、`LowError`；
- 已证 `modularLE_refl` 和 `modularLE_zero`；
- 已在 Mathlib 4.36.0 下本地编译通过。

`dyadic height` 的定义按源文“分母与绝对值 ≤ 2^h”处理；此前
`atg_compare.py` 的分子口径已由 lead 修正。

## 3. 有限实验

`finite-exploration.md`、`finite_experiments.py`、
`finite_experiments_results.json`

- 最终 **1234/1234** 断言通过（42 个检查组）；
- 显式见证族：自反、零源、dyadic 标量缩放、任意 dyadic `X ⪯ I_d` 等；
- 零目标判据：`X ⪯_M 0 ⇔ X = 0`（对 dyadic 矩阵给出逐项证明）；
- 给出 copy 预算、high/low error、block 和固定参数 mod-2 穷举结果；
- 明确有限见证不能判定渐近 `⪯_M`。

## 尚未证明

ATG Lemma 5.2–5.4、Theorem 5.8、Theorem 8.1、Theorem 1.1、
Theorem 16.4 / 16.7 及完整谱函数/数域传递理论均未形式化。

## 4. Theorem 2.1 的后续尝试

`rank-bound-attempt.md`（task-41）：

- 证明 `rank_bound_no_high_error`：Theorem 2.1 在 `Y=I_r`、`G=0` 时的
  显示界；
- 证明 `sub_rank_le_frobSq_one_sub`、`abs_det_le_frob`、
  `exists_submatrix_det_ne_zero` 及行列式展开辅助引理；
- 完整代码已集成到 `lean/ATGRankBound.lean`；
- 一般 `G≠0` 的整除展开和主定理拼装未完成；
- 报告 §3.2 的印刷公式因子疑点经 lead 对照原始 LaTeX 源核验后已撤销：
  原文实际公式是 \(s_0(q-L_0)/(q+b)\)，此前是 PDF 文本抽取误读。

## 5. Theorem 2.1 整除展开引理

`divisibility-attempt.md`（task-42）：

- 完整证明并编译了整除展开引理：
  `det_eq_int_mul_pow` / `det_eq_int_mul_zpow` / `pow_le_abs_det`；
- 代码已集成到 `lean/ATGDivisibility.lean`；
- 还缺主定理拼装（minor 下界、Frobenius 上界、取 `log₂` 解出 `R`）。

## 6. Theorem 2.1 identity-flattening 主定理

`assembly-attempt.md`（task-43）：

- 证明并编译 `rank_bound_identity`：`Y=I_r`、一般 `G` 的 Theorem 2.1；
- 报告明确：一般共享指标乘积 `Y` 到 `I_r` 的归约仍未形式化；
- 完整代码已集成到 `lean/ATGAssembly.lean`。

## 7. 一般 Y 归约（部分完成）

`general-y-attempt.md`（task-44）：

- 完成并编译 `ATG.GeneralY`（558 行）：块型 `J⊗I_r`、二站点共享指标
  乘积的完整 Theorem 2.1、删零行列嵌入接口；
- 任意一般割的组合归约（`RowOK`/`ColOK`、admissible 行列识别）仍未证；
- 完整代码已集成到 `lean/ATGGeneralY.lean`。

## 8. 任意一般割的矩阵层归约

`general-cut-attempt.md`（task-45）：

- 完成 `ATG.GeneralCut`（553 行）并编译通过；
- 证明任意有限割的 `rank_bound_generalCut` /
  `rank_bound_generalCut_prod`，包括 `RowOK`/`ColOK` 等价与
  `cutFlattening_on_OK`；
- 仍未与 `ATGTensor.Tensor` 的抽象展开 API 做桥接；
- 代码已集成到 `lean/ATGGeneralCut.lean`。

## 9. ATGTensor 抽象值层桥接

`tensor-bridge-attempt.md`（task-46）：

- 定义共享指标乘积张量 `sharedY`；
- 证明 `cutFlatten_sharedY`、`frobSq_cutFlatten`、`norm_cutFlatten`；
- 证明 Tensor 值层 `rank_bound_generalCut_tensor` /
  `rank_bound_generalCut_tensor_error`；
- 代码已集成到 `lean/ATGTensorBridge.lean`；
- 剩余：`sharedY` 的 `tensorPower` / `directCopies` / `restrict`
  代数表达与 `D_I(d)` 定义。

## 10. D_I(d) 与张量乘积代数

`tensor-algebra-attempt.md`（task-47）：

- 定义 `sharedD I d`（= `D_I(d)`）与 `tensorProduct`；
- 证明 `sharedY_eq_tensorProduct` 及 Frobenius 乘积公式；
- 证明与 `tensorPower` / `directCopies` / `restrict` 的基本连接；
- 代码已集成到 `lean/ATGTensorAlgebra.lean`。

## 11. Dec 14 标量 adelic 预热

`adelic-prelude-attempt.md`（task-48）：

- 用 `padicValRat` 定义 `padicAbs`；
- 证明有理数乘积公式与全素数 `tsum` 版本；
- 证明 `scalar_adelic_sum_zero`（λ=1 的标量 adelic 等式）；
- 主 Theorem 1.3 的 H、局部概率律和期望亏损仍未形式化；
- 代码已集成到 `lean/AdelicPrelude.lean`。

## 12. 刻度 λ 标量损失与抽象 tensor functional 接口

`adelic-functor-attempt.md`（task-49）：

- 证明任意 λ 的标量损失等式与全素数 `tsum` 版本；
- 定义 `soft` 与 `TensorFunctional` 抽象接口；
- 证明 `value_sharedLabel : W * log q`；
- 未做 placement 几何、mean width 和局部概率律；
- 代码已集成到 `lean/AdelicFunctor.lean`。
