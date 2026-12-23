# 一个能落地的 ATG 接口：等分块等价关系

`atg_bridge.py` 给出一个**严格有限、但很小**的接口，而不是把任意集合值
算子等同于 ATG 张量。

## 构造

令 \(n=da\)，把 \(n\) 个索引点分成 \(d\) 个大小都为 \(a\) 的块，定义
等价关系

\[
R(i,j)\iff \lfloor i/a\rfloor=\lfloor j/a\rfloor.
\]

它的布尔矩阵是

\[
I_d\otimes J_a,
\]

其中 \(J_a\) 是全 1 矩阵。这恰好是一个共享指标乘积：

- 点在两个位点上的 joint 指标，维数为 \(d\)；
- 左位点的 singleton 指标，维数为 \(a\)；
- 右位点的 singleton 指标，维数为 \(a\)。

按 ATG 的 `Δ` 约定，singleton 的 `Δ` 为 0，因此

\[
w = \operatorname{dist}(x_0,x_1)\log_2 d.
\]

## 对应的集合值算子

关系像算子为

\[
C_R(S)=\bigcup_{i\in S}\,[i]_R,
\]

也就是“把与 \(S\) 相交的所有块并起来”。这个算子：

- 广延；
- 单调；
- 幂等；
- 保持并；
- 是一个闭包算子。

所以在这个具体子类中，`C_R` 的布尔关系矩阵确实可以严格写成 ATG 的
共享指标张量乘积。这是目前能给出的、非空洞的有限桥。

## 矩形版本

还可以允许左右位点的维数不同：若

\[
n_{\text{rows}}=da,\qquad n_{\text{cols}}=db,
\]

关系

\[
R(i,j)\iff \lfloor i/a\rfloor=\lfloor j/b\rfloor
\]

的矩阵是矩形的 `I_d ⊗ J_{a×b}`。它对应：

- joint 指标维数 \(d\)，支持两个位点；
- 左 singleton 指标维数 \(a\)；
- 右 singleton 指标维数 \(b\)。

`atg_bridge.py` 用实际的 Kronecker 乘积构造
`D_{0,1}(d) ⊗ D_{\{0\}}(a) ⊗ D_{\{1\}}(b)`，并在测试中验证它与
矩形块关系矩阵逐项相等。

## 边界

- 只覆盖**等大块的等价关系饱和算子**，不是任意关系矩阵或任意集合值
  算子；
- 这里使用的是布尔关系矩阵/布尔半环，不是标准 ATG 的域上谱理论；
- 还没有进入 ATG 的 `⪯_M` 渐近比较、high/low error 和数域算术部分；
- 还不能声称与 `lfp/gfp` 或 μ-演算的迭代有对应；
- `w` 不一定反映算子复杂度：`a=1` 时是恒等关系，但 cost 为
  `log2 n`；`a=n` 时关系是全集，cost 却是 0。

工具和测试：

- `atg_bridge.py`：构造关系、指标结构和 cost；
- `test_atg_bridge.py`：验证矩阵模式、cost 公式、闭包性质和 Kronecker
  构造。

## Lean 形式化对应

`lean/BlockClosure.lean` 把闭包侧形式化：

- `blockRelation d a`：`Fin d × Fin a` 上同块等价关系；
- `blockClose d a S`：取与 `S` 相交的所有块；
- `blockClose_eq_relationImage`：它确实是关系像；
- `blockClose_monotone` / `blockClose_extensive` /
  `blockClose_idempotent` / `blockClose_union` / `blockClose_empty`；
- `blockClosure d a : ClosureOperator (Fin d × Fin a)`。
- `blockClose_eq_omegaReach`：块饱和闭包等于关系
  `blockRelation d a` 的 `omegaReach` 关系闭包，把手写块闭包接到
  `OmegaReach`/`ClosureOperator` 的通用关系闭包理论上。
- `blockClose_iUnion` / `blockImageRect_iUnion`：块闭包和矩形关系像
  不仅保持二元并，还保持任意族的并（任意 `iUnion`），对应项目里
  “保持并算子”的主线。

同一文件也形式化了矩形 `0/1` 张量侧：

- `blockRelationRect d a b`：矩形块关系；
- `blockTensor d a b`：显式定义
  \[
  T(x,y)=\begin{cases}1,&x.1=y.1,\\0,&x.1\ne y.1;\end{cases}
  \]
- `blockTensor_eq_one_iff`；
- `mem_blockRelationRect_iff_tensor`：张量非零项与矩形块关系一致。
- `jointIdentity` / `onesMatrix` / `productMatrix`；
- `blockTensor_eq_product`：
  \[
  \operatorname{blockTensor}(d,a,b)
  =\operatorname{jointIdentity}(d)\otimes\operatorname{onesMatrix}(a,b).
  \]
- `blockTensor_row_eq_iff`：两行相等当且仅当 joint 块坐标相同；这给出
  块张量独立 joint 值的行结构。
- `blockTensor_rank`：当 \(a,b>0\) 时，
  \[
  \operatorname{rank}_{\mathbb Z}
  (\operatorname{blockTensor} d a b)=d.
  \]
  这是 Theorem 2.1 中块型共享指标乘积的 flattening rank \(r\) 的
  形式化特例。
- `blockImageRect d a b`：矩形关系像算子
  \[
  S\mapsto\{y:\exists x\in S,\ x.1=y.1\},
  \]
  以及 `blockImageRect_monotone`、`blockImageRect_union` 和
  `blockImageRect_empty`。这说明矩形关系像同样保持并、空集且单调。
- `binaryLog d` / `blockCost d distance`：
  \[
  \operatorname{blockCost}(d,L)=L\cdot \log_2 d;
  \]
  `blockCost_zero_distance`、`blockCost_dilate`、`blockCost_one` 给出
  零距离、缩放和一维退化的代价性质。
- `twoSiteDelta` / `twoSiteIndexCost` / `twoSiteBlockIndexCost_eq`：
  显式按指标支撑求和——joint 支撑贡献 `distance * log2 d`，两个 singleton
  支撑贡献 0——并证明其和等于 `blockCost`。这把源文的指标级代价公式
  落到了 Lean。
- `binaryLog_mul` / `blockCost_tensorProduct`：对正的 joint 维数，
  两个共享指标乘积的 cost 相加：
  \[
  \operatorname{blockCost}(mn,L)
  =\operatorname{blockCost}(m,L)+\operatorname{blockCost}(n,L).
  \]
  这是有限块模型中源文“costs add under tensor product”的对应。
- `binaryLog_two` / `blockCost_two`：`binaryLog 2 = 1`，因此
  `blockCost 2 distance = distance`。
- `blockCost_mono_distance`：当 `binaryLog d ≥ 0` 时，cost 对距离单调。
- `binaryLog_nonneg` / `blockCost_mono_distance_of_one_le`：
  对 `d ≥ 1` 自动有 `binaryLog d ≥ 0`，因此直接得到 cost 对距离单调。

这给出了 `I_d⊗J_{a×b}` 的有限 `0/1` 张量形式化；ATG 的谱函数/price
和算术误差定理仍未在 Lean 中形式化。
