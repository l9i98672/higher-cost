# Theorem 2.1 的有限 rank-bound 探测

`atg_rank_probe.py` 对 ATG Theorem 2.1 的显示不等式做小规模数值检查：

若

\[
Y=Z+G+E,
\]

其中 \(Z\in 2^{-b}\mathbb Z\)、\(G\in 2^q\mathbb Z\)、\(\|E\|_F\le
\epsilon\|Y\|_F\)，则对固定 cut 的 flattening rank \(R\) 有

\[
R\ge
\frac{(1-\epsilon^2)rq-\log_2(1+\epsilon/\sqrt{1-\epsilon^2})}{q+b}.
\]

## 当前探测

- \(Y\) 取块共享指标矩阵 `I_d ⊗ J_{a×b}`；
- 随机在 \(Y\) 上加 dyadic 扰动得到 \(Z\)，分别取 \(G=0\) 和随机非零高误差
  \(G\in2^q\mathbb Z\)，并检查误差上界；
- 两种情况下各有 108 个参数组合、1137 个被检查样本，全部满足 rank 不等式；
- 另有跳过样本（误差超过 \(\epsilon\|Y\|_F\)，不属于定理假设）。

## 边界

- 只检查构造出来的小例子，不是 Theorem 2.1 的证明；
- 只覆盖块型 \(Y\)，未覆盖一般共享指标乘积；
- 仍没有证明奇异值/行列式论证；随机高误差只覆盖采样样例。

## Lean 侧已证特例

`lean/BlockClosure.lean` 已证明块型张量的 flattening rank：

```lean
blockTensor_rank :
  Matrix.rank (blockTensor d a b) = d
```

（要求 `a,b > 0`）。这给出了 Theorem 2.1 中 `r` 在块模型上的严格计算；
定理 2.1 的两误差 rank 不等式本身仍未证明。

在同一文件里还证明了零误差特例：

```lean
blockTensor_zero_error_rank_bound
```

取 `Y = Z = blockTensor d a b`、`G = E = 0`、`ε = 0`，结论退化为
`d*q/(q+b_scale) ≤ d`，并已用 `blockTensor_rank` 把右侧识别为
flattening rank。这是 Theorem 2.1 的特例，不是完整定理。

## 通向 Theorem 2.1 主定理拼装的 Frobenius 工具

`ATGRankBound.lean` 新增：

- `frobSq_submatrix_le`：对单射行/列索引，子矩阵的平方 Frobenius
  范数不超过原矩阵；
- `frobSq_one_submatrix_le`：单位矩阵的子矩阵平方 Frobenius 范数
  不超过子矩阵阶数 `s`。

这两个引理对应原文 minor 上界中
`||I_r.submatrix||_F^2 ≤ s` 与子矩阵范数不超过原范数的步骤；
主定理仍缺后续拼装。

进一步已证 `abs_det_one_sub_le`：若 `√(‖E‖_F²) ≤ ε√r`，且
`row,col` 单射，则

\[
|\det((I_r-E).submatrix row col)|
\le (1+\epsilon\sqrt r/\sqrt s)^s.
\]

它把 Mathlib 的 Frobenius 范数三角不等式、子矩阵范数比较和
`abs_det_le_frob` 接到了原文的 minor 上界；主定理还差与
`pow_le_abs_det` 的合并和 `log₂` 拼装。

另外新增：

- `rank_lower_of_pow_le`：从
  `2^{q(s-R)}/2^{bR} ≤ C^s` 取以 2 为底的对数，推出
  `s(q - log₂ C)/(q+b) ≤ R`；
- `minor_bound_of_det_le`：把 `pow_le_abs_det` 与任意
  `|det| ≤ U` 接口化，供主定理拼装使用。
- `rank_lower_of_det_bounds`：把 determinant 下界、上界和 log₂
  转换合在一个接口中；剩余拼装步骤见 `ASSEMBLY.md`。

## Identity-flattening 主定理

`lean/ATGAssembly.lean` 已证明 `rank_bound_identity`：

```lean
theorem rank_bound_identity
    (hq : 1 ≤ q) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hZ : Z ∈ 2^{-b}ℤ) (hG : G ∈ 2^qℤ)
    (hE : √(frobSq (1 - (Z + G))) ≤ ε√r) :
    (1 - ε^2) * r * (q - log₂(1 + ε/√(1-ε^2))) / (q + b)
      ≤ rank Z
```

这覆盖了 `Y=I_r`、一般 `G` 的 Theorem 2.1；仍需一般共享指标乘积
`Y` 到 `I_r` 分块的归约。

## 一般 Y 的已证子类

`lean/ATGGeneralY.lean`：

- 完全证明二站点共享指标乘积 `twoSiteY = J ⊗ I_C` 以及
  `rank_bound_twoSite_prod`；
- 证明块型 `J_{A×B} ⊗ I_C` 的 `rank_bound_of_blockMatrix`；
- 给出删零行列的嵌入接口 `rank_bound_of_block_embedding`。

任意一般割的多站点组合归约仍未完成。

## 任意有限割（矩阵层）

`lean/ATGGeneralCut.lean` 现已证明 `rank_bound_generalCut` 与
`rank_bound_generalCut_prod`：对任意有限站点集、任意割
`S1 ⊔ S2 = X` 和 `SharedFamily`，显式展平 `cutFlattening` 满足
Theorem 2.1 的显示界。剩余工作是把 `ATGTensor.Tensor` 的抽象 API
桥接到这一矩阵层展平。

`lean/ATGTensorBridge.lean` 已完成值层桥接：

- `sharedY`：共享指标乘积张量的 0/1 乘积基公式；
- `cutFlatten_sharedY`：展平与 `cutFlattening` 相等；
- `frobSq_cutFlatten` / `norm_cutFlatten`：张量与矩阵的 Frobenius
  平方/范数相等；
- `rank_bound_generalCut_tensor`：Tensor 值层的 Theorem 2.1。

仍未把 `sharedY` 写成 `tensorPower` / `directCopies` / `restrict`
的代数表达式，也未在 `ATGTensor.lean` 中定义 `D_I(d)`。

## 因子代数已完成

`lean/ATGTensorAlgebra.lean` 定义：

- `sharedD I d`：共享指标因子 `D_I(d)`；
- `tensorProduct`：有限族张量乘积；
- `sharedY_eq_tensorProduct`：`sharedY F` 是各因子
  `sharedD (F.supp ν) (F.dim ν)` 的张量积；
- `tensorPower_eq_tensorProduct`、`directCopies_eq_directSum`、
  `tensorPower_restrict` 等连接。

因此任意有限割的共享指标乘积的 Theorem 2.1 value layer 已经完成。
