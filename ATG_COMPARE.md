# Definition 5.1 的有限见证检查器

`atg_compare.py` 是 ATG `Definition 5.1` 的两位点 **有限见证检查器**，
不是对渐近量词的判定算法。

## 检查内容

对两个两位点矩阵 \(X,Y\)，给定一个候选见证：

- 张量幂 `X^n`、`Y^n`（矩阵 Kronecker 幂）；
- `copies` 份 `Y^n` 的 direct sum；
- 两个位点的 restriction 映射 `left`、`right`：
  \[
  P=\operatorname{left}\cdot \operatorname{directSum}(Y^n)\cdot\operatorname{right}^{T};
  \]
- high error `G`：每个 entry 属于 `2^{c n} ℤ`；
- low error `L`：每个 entry 绝对值不超过 `2^{-c n}`；
- `X^n = P + G + L`；
- restriction 映射的 dyadic height 上界；
- `copies ≤ 2^{ε n}`。

当 `ε` 是 `Fraction` 时，这个上界按有理数指数精确检查
`copies^den ≤ 2^(num*n)`，避免浮点边界误差；浮点数仍可用于快速筛查。

`check_witness` 检查一个**给定见证**是否满足这些有限条件。
同时它拒绝 \(X\) 或 \(Y\) 中含有非 dyadic entry 的输入。
`dyadic_height` 按源文口径检查“分母与**绝对值**都不超过 \(2^h\)”，
并允许 \(X,Y\) 的格式不同（限制映射可以是矩形映射）。

## 已测内容

`test_atg_compare.py` 覆盖：

- dyadic height；
- Kronecker 幂；
- direct sum 和 restriction；
- equality witness；
- high error 的整除失败；
- low error 太大；
- copy 数超过 `2^{εn}`。
- 有理数 `ε` 下的精确 copy 预算。
- 零张量到任意同格式张量的零映射见证。
- 非 dyadic 输入被拒绝。
- `n=2` 的单位矩阵 equality witness；
- 负的 height constant 被拒绝。
- 不同格式的 `I_4 ⪯ I_2`（`copies=2`）见证。

## 边界

- 不是 `X ⪯_M Y` 的判定过程；
- 不搜索所有 restriction 映射或 direct copies；
- 不证明“对所有 ε,c 和足够大的 n”存在见证；
- 目前只处理两位点矩阵，不含 ATG 的谱函数、陪域基一般化和数域算术部分。

这一步只是把 Definition 5.1 的**有限证据结构**落成可核查代码，
以便后续做更接近渐近定义的实验。

## 任意位点数版本

`atg_tensor.py` 把同一检查器推广到任意有限个位点：

- `Tensor`：任意秩的稠密 rational tensor；
- `tensor_power`：每个位点的 Kronecker 幂；
- `direct_sum_copies`：所有位点同时取 direct sum；
- `restrict`：每个位点分别施加线性映射；
- `check_witness`：检查 Definition 5.1 的有限见证；
- `test_atg_tensor.py` 覆盖 3 位点对角张量、direct sum、restriction 和
  `n=1` / `n=2` equality witness。

## Lean 定义层

`lean/ATGTensor.lean` 已把 Definition 5.1 的定义层落成 Lean：

- `Tensor Idx`：任意有限位点指标族上的有理张量；
- `DyadicHeightLE`、`IsDyadicTensor`、`TensorHeightLE`；
- `tensorPower`、`directCopies`、`restrict`；
- `frobeniusNormSq`、`frobeniusNorm`、`FrobeniusErrorLE`；
- `frobeniusNormSq_eq_zero_iff`；
- `FrobeniusErrorLE_mono_epsilon`；
- `HighError`、`LowError`；
- `IsWitness`、`ModularLE`；
- `modularLE_refl`、`modularLE_zero`。
- `isWitness_mono_height`、`isWitness_mono_epsilon`：有限见证对高度常数和
  `ε` 的单调性。

尚未证明 ATG 的 Lemma 5.2–5.4、Theorem 5.8/8.1/1.1/16.4/16.7。
