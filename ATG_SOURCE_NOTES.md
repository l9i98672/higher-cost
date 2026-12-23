# ATG 一手源文定义与候选对照

来源：OpenAI，*Arithmetic tensor geometry*（2026-12-09，104 页），
[GitHub 预印本目录](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026)
与 [paper.pdf](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)。
本表用 `pypdf` 抽取页面后核对；页码为 PDF 页码。

## 一手定义摘录

| 概念 | 源文定义/位置 | 备注 |
|---|---|---|
| 位点集合 `S` | p.2：非空有限平面点集；每个点有一个有限维向量空间及指定基 | 位点是张量因子所在位置，不是状态空间本身 |
| tensor restriction | p.2：在每个点分别施加线性映射 | 同一点的因子先合并 |
| 共享指标 `I` | p.2：非空 `I ⊆ S` | `I` 是一组共享该指标的点 |
| `Δ(I)` | p.2：`I` 凸包半周长；两点时是距离，单点时为 0 | 平面情形 |
| `D_I(d)` | p.2：`Σ_{j=1}^d ⊗_{x∈I} e_j`，其余点用单位因子 | 记录一个共享指标 |
| wire | p.2：`|I| = 2` 的 `D_I(d)` | 一条线共享一个指标 |
| `w(Y)` | p.2：对独立共享指标乘积 `Y = ⊗_ν D_{Iν}(dν)` 有 `w(Y) = Σ_ν Δ(Iν) log dν` | 二进制对数；论文叫 weighted wire length / cost，不是对所有张量直接套此公式 |
| `H` 谱函数 | p.2–3，Theorem 1.1：`H(D_I(d)) = Δ(I) log d`，且对张量 restriction 单调、对张量积乘性、对某些 direct sum 加性 | 任意张量的 `H` 不应直接等同于 `w` 公式 |
| 算术版本 | p.1、p.4、第 16 节：允许 dyadic 近似和 `2^q` 整除误差，再把下界用于数域上的同时逼近 | 这是 ATG 的 arithmetic 部分，不是一个纯组合/Boolean 结论 |

### 比较关系与算术证书（补充）

| 定义/定理 | 源文内容 | 页码 |
|---|---|---|
| `Definition 5.1`（modular comparison `⪯_M`） | 两个定义在同一组至少两个点上的 dyadic 张量 `X,Y`；对每个 `ε>0`、正整数 `c`，足够大的 `n` 存在 `Y^n` 的至多 `2^{εn}` 个 direct copies 的 restriction `P_n`，使 `X^n = P_n + G_n + L_n`，其中 `(G_n)_i ∈ 2^{cn}Z`、`|(L_n)_i| ≤ 2^{-cn}`；restriction 映射的 dyadic 高度为 `O_{X,Y,c,ε}(n)` | p.12 |
| high/low error | `G_n` 叫 high error，`L_n` 叫 low error；两项允许同时出现 | p.12 |
| `Definition 16.1`（polynomial certificate） | `V` 的 bound `u` 证书是一个整系数多项式张量 `Φ` 和一个参数赋值 `z`，满足 `V=Φ(z)`，且对所有复赋值 `z'` 都有 `P(Φ(z'))≤u`；次数、系数 ℓ1 范数、参数大小有统一 poly 界 | p.76 |
| `Theorem 16.4`（Archimedean transfer） | 在数域 `K` 上排除一类高大小张量 `T`：所有嵌入有 `w+1` 证书、在特殊嵌入处逼近 `X` 到 `2^{-P^{1/5}}`、在总权重 `ρ>0` 的其他阿基米德位有 `w-g` 证书且 `ρQ≥H/g^4`；并给出整除/同余版本 | p.79 |
| `Theorem 16.7`（finite-place transfer） | 将阿基米德位的下界换成固定素数上方局部多项式逼近；需要局部逼近、复嵌上的证书和参数空间测度条件 | p.82 |

这些定义的关键点：`Definition 5.1` 的 `⪯_M` 已经是对**张量幂**的渐近比较，
不是单个集合值算子的普通复合；`Theorem 16.4/16.7` 的核心是数域迹、
阿基米德/有限位同时逼近和整除误差，而不是集合的布尔关系。

## 候选映射（仅接口，不是定理）

| ATG 对象 | `higher-cost` 中的候选对象 | 状态 |
|---|---|---|
| 位点 `S` | 有限状态空间 `α` 的元素 | 只能作为候选；状态不是几何点，需要额外布置 |
| 共享指标 `I` | `α` 的一个子集 / 关系中的共享标签 | 需要构造共享超图，不能默认 |
| wire 乘积 `Y` | 保并关系算子的关系矩阵/布尔张量 | 布尔矩阵不一定是 ATG 的 `D_I(d)` 乘积；只是张量类比 |
| `w(Y)` | 集合值代价 | **没有已知等式**；`w` 只在共享指标乘积上定义，且依赖几何布置 |
| 任意 `C : P(α) → P(α)` | 图张量 `T_C[S,T] = 1_{T=C(S)}` | 可编码成 `2^n×2^n` 张量，但 `w` 公式不适用；price 信息退化 |
| 保并关系像算子 | 布尔矩阵 / 关系复合 | 关系复合=布尔矩阵乘法是严格事实（`UnionPreserving.lean`），但是布尔半环，不是标准 ATG 的域上理论 |
| `lfp/gfp`、μ-演算 | 动态迭代语义 | 目前没有 ATG 版本的对应定理 |

此外，`Definition 5.1` 和 `16.1` 进一步说明：标准 ATG 的“比较”是
**张量幂之间的渐近 restriction + high/low 误差**，不是把任意函数图
当作一个张量后直接取某个固定 price。这一点不能省略。

## 目前能确定与不能确定

**可以严格说的：**

- `w(Y)` 对**共享指标乘积**是其各指标贡献之和；这是源文定义。
- 有限保并集合值算子恰好是关系像算子；关系复合是布尔矩阵乘法。这是
  `UnionPreserving.lean` 的既有结果。

**还不能说的：**

- 任意集合值算子可以等同于 ATG 张量；
- 集合值代价等于 `w`/ATG price；
- 可达闭包或最小不动点对应 ATG 的算术下界；
- 任何 BSD/abc/ERH/Schanuel 结论。

## 下一步的工具体验

1. 对 `paper.pdf` 的 `Definition 5.1`、`Definition 16.1`、Theorem 16.4
   再做逐条抽取，确认“arithmetic”部分到底需要哪些额外数据；
2. 用 `scipy.spatial.ConvexHull` 实现 `Δ(I)` 的小例子；
3. 用 `networkx`/`numpy` 做保并算子的布尔矩阵幂实验；
4. 尝试把关系矩阵写成 ATG 共享指标乘积，并记录哪些关系做不到；
5. 只有在第 4 步出现稳定对应后，再考虑 Lean 形式化。

## 已做的工具体验

`atg_toy.py` 实现了：

- 平面凸包半周长 `delta`（两点取距离，单点取 0）；
- 共享指标乘积的 `weighted_wire_length`；
- 布尔关系复合、幂和有限可达闭包。

`test_atg_toy.py` 验证了：

- 单位等边三角形一个共享 bit 的 cost 是 `1.5`；
- 单位正方形四个点共享一个 2-bit 指标的 cost 是 `2 * 2 = 4`；
- 关系 `0→1→2→2` 的可达闭包是 `0→1,0→2,1→2,2→2`。

这只是源文公式和布尔矩阵两边的工具自检，不构成两者之间的新定理。

## 有限可表示性探测

`atg_probe.py` 检查两个位点上的 0/1 矩阵能否是共享指标乘积：

- **固定标准基**：一个乘积必须形如
  \[
  I_d\otimes J_a,\qquad a d=n,
  \]
  其中 `J_a` 是全 1 矩阵；
- **允许两个位点各自做可逆基变换**：只剩秩障碍——矩阵秩必须是 `n` 的正因数。

枚举结果（仅 0/1 矩阵）：

| `n` | 全部矩阵 | 固定基可表示 | 允许局部基变换后满足秩条件 |
|---:|---:|---:|---:|
| 2 | 16 | 2 | 15 |
| 3 | 512 | 2 | 223 |
| 4 | 65,536 | 3 | 29,535 |

这说明：即使只考虑两个位点的 0/1 关系矩阵，固定基下通常也不能写成 ATG
共享指标乘积；允许局部线性基变换后也只是秩整除条件，不等同于任意
关系矩阵就是 ATG 张量。该探测是有限线性代数检查，不是 ATG 下界定理。

## 目前能落地的子类

`atg_bridge.py` 给出一个非空洞的有限子类：\(n=da\) 时的等大块等价关系
矩阵 `I_d ⊗ J_a`，其关系像闭包算子为“取与输入相交的块的并”。它的
ATG 共享指标结构是 joint 指标 `d` 加两个 singleton 指标 `a`，cost 为
`dist * log2 d`。详见 `ATG_BRIDGE.md`。

## 定义 5.1 的有限见证工具

`atg_compare.py` 实现了 Definition 5.1 的有限证据检查：矩阵张量幂、
direct copies 的 direct sum、两个位点的 restriction、high error 整除、
low error 绝对值上界和 dyadic height 上界。它检查给定见证，不是渐近
关系的判定过程；详见 `ATG_COMPARE.md`。
`atg_tensor.py` 把同一验证推广到任意有限位点数和任意秩张量。

## Theorem 2.1 的公式核验（2026-12-21）

从原文 LaTeX 源 `tmp/atg/main.tex` 第 457–473 行重新核对，Theorem 2.1 的
实际排版是

\[
R\ \ge\
(1-\epsilon^2)r\,
\frac{q-\log_2\bigl(1+\epsilon/\sqrt{1-\epsilon^2}\bigr)}{q+b}.
\]

也就是 \(s_0(q-L_0)/(q+b)\)，其中 \(s_0=(1-\epsilon^2)r\)，
\(L_0=\log_2(1+\epsilon/\sqrt{1-\epsilon^2})\)；它与证明末尾的
\(s(q-L(s))/(q+b)\) 代入 \(s\ge s_0\) 一致。

先前由 PDF 文本抽取读成“\((1-\epsilon^2)rq-\log_2(\cdots)\) 除以
\(q+b\)”是抽取时丢失分式分组造成的**排版误读**，不是原文公式问题。
`atg-team/rank-bound-attempt.md` §3.2 的疑点据此撤销。

另：`ATGRankBound.lean` 的 `rank_bound_no_high_error` 证明了
\(Y=I_r,G=0\) 时更强的 \(R\ge(1-\epsilon^2)r\)，因此其陈述中的
显示界也成立；它比原文印刷界更强。

## 2026-12-21 的外部更新

- OpenAI 于 2026-12-14 发布后续论文
  *Simultaneous adelic comparison and arithmetic tensor geometry*（162 页），
  给出对所有代数整数张量、所有正尺度同时成立的几何—局部比较
  （Theorem 1.3）。PDF 已下载到 `tmp/atg/simultaneous_adelic_paper.pdf`；
  尚未形式化。
- 独立预印本 arXiv:2612.21913（Pengbin Feng，142 页）是 ATG 的整理与应用扩展，
  不是官方稿；引用其证明性主张前需要重核。
- 其他外部读本、可视化、Lean 项目和 Python 同类工具见 `ONLINE_RESEARCH.md`。
- Dec 14 论文的 Theorem 1.3 笔记与当前形式化对照见
  `SIMULTANEOUS_ADELIC_NOTES.md` 和 `STATEMENT_MAP.md`。
