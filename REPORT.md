# 集合值代价语义：有限闭包、轨道族与超限迭代

**项目：** `higher-cost`  
**状态：** 研究总结（2026-12-20）；独立于已发布的 `f2toy 0.63.0`  
**性质：** 研究笔记/总结，不是经过同行评审的论文

## 摘要

本项目研究一个集合值代价算子的迭代语义：给定有限或一般的集合
\(C:\mathcal P(\alpha)\to\mathcal P(\alpha)\)，对一个集合 \(S\) 求代价，
其代价仍是一个集合，然后可以再次求代价。我们区分了四类情形：

1. 有限状态：轨道最终周期；
2. 单调且满足适当完备性：最小不动点、闭包算子、Kleene/超限迭代；
3. 关系生成（保持并）：可达闭包 = ω-并 = `OrderHom.lfp` = 某个序数阶段；
4. 一般非单调算子：可能无固定点而只形成循环，只能保留完整轨道族。

上述结果均以 Lean 4.36.0 + Mathlib v4.36.0 文件形式给出并本地编译，
另有 Python 有限原型、有限判定算法和 55 个测试。本文汇总定义、定理、
证明思路、边界以及未解决的问题。

后续工作已扩展到抽象解释、两人博弈、任意深度 μ-演算和序数索引的
原始类型塔；这些扩展的结果与边界见第 9 节，较早的正文保留原有的
有限/单调闭包与可达性主线。

---

## 1. 定义与基本对象

设 \(\alpha\) 为一个类型（在有限情形通常有 `Fintype α` 和
`DecidableEq α`）。一个**集合值代价算子**是

\[
C:\mathcal P(\alpha)\to\mathcal P(\alpha).
\]

在有限原型中，我们用 `Finset α` 表示集合，因此算子写作
`Finset α → Finset α`；Lean 中则使用集合类型 `Set α`，在有限部分使用
`Finset α`。两者分别适用于一般闭包理论与可枚举的有限计算。

对 `F : Finset α → Finset α`，定义：

- **迭代：** \(F^{[0]}(S)=S,\ F^{[n+1]}(S)=F(F^{[n]}(S))\)；
- **轨道族：**
  \[
  \operatorname{orbitFamily}(F,S)=\{F^{[n]}(S):n\in\mathbb N\};
  \]
- **幂集提升：**
  \[
  L(F)(A)=\{F(S):S\in A\}
  \]
  作用于集合族 \(A\subseteq\mathcal P(\alpha)\)；
- **膨胀：**
  \[
  \operatorname{inflate}_F(X)=X\cup F(X).
  \]

关系 \(R\subseteq\alpha\times\alpha\) 生成关系像算子

\[
\operatorname{image}_R(S)=\{y:\exists x\in S,\ (x,y)\in R\}.
\]

## 2. 有限情形

### 2.1 轨道最终周期

**定理（`FiniteOrbit.lean`）：**
若 \(\alpha\) 是有限类型，`F : Finset α → Finset α`，则存在
\(\mu,p>0\)，使得对所有 \(n\ge\mu\)：

\[
F^{[n+p]}(S)=F^{[n]}(S).
\]

证明使用有限集合类型上的抽屉原理：无限序列
\((F^{[n]}(S))_{n\in\mathbb N}\) 必有两个下标给出相同集合，再应用
迭代得到周期。

### 2.2 有限单调闭包

**定理（`OmegaClosure.lean`）：**

- `finite_inflate_eventually_fixed`：有限类型上任意 \(F\) 的
  \(X\mapsto X\cup F(X)\) 轨道最终固定；
- `finite_inflate_least_postfixed`：若 \(F\) 单调，稳定集是包含初值的
  最小后固定点（\(F(X)\subseteq X\)）；
- `finite_monotone_least_fixed_point`：有限集合格上的单调 \(F\) 有最小
  不动点，从 \(\emptyset\) 开始的膨胀迭代可到达它。

这里“最小不动点”是 \(F(X)=X\) 的最小集合，而不是任意后固定点。

## 3. 幂集提升与轨道族

### 3.1 提升恒等式

`PowerSetLift.lean` 证明：

- \(L(F)\) 对任意 \(F\) 单调（对集合族包含序）；
- \(L(F\circ G)=L(F)\circ L(G)\)；
- \((L(F))^{[n]}(A)=A.\mathrm{image}(F^{[n]})\)；
- \((L(F))^{[n]}(\{S\})=\{F^{[n]}(S)\}\)；
- 单元素不动点提升为单元素不动点。

`PowerTower.lean` 进一步定义依赖类型塔

```lean
PowerTower β 0 = β
PowerTower β (n+1) = Finset (PowerTower β n)
```

以及把基础算子提升到第 \(n\) 层的 `liftAt`，并证明
`liftAt_iteratedSingleton`：

\[
\operatorname{liftAt}(F,n)(\operatorname{iteratedSingleton}(S,n))
=\operatorname{iteratedSingleton}(F(S),n).
\]

### 3.2 轨道族与提升的桥接

`OrbitFamily.lean` 定义

\[
\operatorname{orbitFamily}(F,S)=\{F^{[n]}(S):n\in\mathbb N\}
\]

并证明：

- 它是包含 \(S\) 且对 \(F\) 封闭的最小集合；
- 有限底层类型时它有限；
- `Hierarchy.lean`：
  \[
  \operatorname{orbitFamily}(F,S)
  =\{T:\exists n,\ (L(F))^{[n]}(\{S\})=\{T\}\}.
  \]

这把“直接迭代 \(F\)”和“在幂集提升塔中迭代单元素族”统一起来。

## 4. 关系像算子与可达闭包

### 4.1 关系像保持并

`RelationCost.lean` 在集合层面证明 `image_R`：

- 单调；
- 保持空集；
- 保持二元并和任意并。

### 4.2 有限可达闭包

`Reachability.lean` 在有限集合上定义

\[
\operatorname{relationStep}(R,S)
=\{y:\exists x\in S,\ R(x,y)\}
\]

并证明 `X ↦ S ∪ relationStep(R,X)` 有最小不动点 \(X\)，该 \(X\) 包含
\(S\) 且对关系后继封闭。

### 4.3 ω-并、最小不动点和超限阶段

`OmegaReach.lean`、`ClosureLFP.lean`、`ReachabilityKleene.lean` 在任意集合
层面给出完整统一：

\[
\operatorname{omegaReach}(R,S)
=\bigcup_{n\in\mathbb N}(\operatorname{image}_R)^{[n]}(S),
\]

且：

- \(S\subseteq\operatorname{omegaReach}(R,S)\)；
- \(\operatorname{image}_R(\operatorname{omegaReach}(R,S))
  \subseteq\operatorname{omegaReach}(R,S)\)；
- 它包含于任意包含 \(S\) 且对 \(R\) 封闭的集合；
- 令 \(\operatorname{reachHom}(R,S)(X)=S\cup\operatorname{image}_R(X)\)，
  则
  \[
  (\operatorname{reachHom}(R,S)).\mathrm{lfp}
  =\operatorname{omegaReach}(R,S);
  \]
- \(\operatorname{omegaReach}(R,S)
  =\bigcup_n(\operatorname{reachHom}(R,S))^{[n]}(\emptyset)\)；
- 某个序数阶段
  \(\operatorname{lfpApprox}(\operatorname{reachHom}(R,S))(\bot)(a)\)
  等于 \(\operatorname{omegaReach}(R,S)\)。

`OmegaReach.lean` 还证明 `omegaReach R` 满足闭包算子三公理：
单调、广延、幂等，并打包到 `ClosureOperator.lean` 的结构中。

### 4.4 保持并算子的刻画

`UnionPreserving.lean` 证明：有限底层类型上，若
`C : Finset α → Finset α` 满足

\[
C(\emptyset)=\emptyset,\qquad C(S\cup T)=C(S)\cup C(T),
\]

则用

\[
R_C(x,y)\iff y\in C(\{x\})
\]

生成的关系像算子与 \(C\) 完全相同。因此保持空集与并的有限算子正好是
关系像算子。补集算子不单调且不保持并，是反例。

## 5. 一般单调闭包

`MonotoneClosure.lean` 对任意单调集合映射
`F : Set α →o Set α` 定义

\[
\operatorname{closeStep}_F(S)(X)=S\cup F(X),\qquad
\operatorname{monotoneClosure}_F(S)
=\operatorname{lfp}(\operatorname{closeStep}_F(S)).
\]

证明其具有闭包算子三公理，并打包为 `monotoneClosureOperator F`。
`MonotoneClosureOrdinal.lean` 证明某个序数阶段
`lfpApprox (closeStep F S) ⊥ a` 到达该闭包。

关系像算子的可达闭包是这一构造的特例。

## 6. 非单调情形

`NonMonotone.lean` 在 `Finset Bool` 上定义补集算子

\[
\operatorname{complement}(S)=\{\text{false},\text{true}\}\setminus S.
\]

证明：

- 两步回到原集合；
- 没有固定点；
- 不单调；
- 不保持并。

因此非单调算子不一定有唯一最终集合。可选的规范对象是完整轨道族：
它由 \((F,S)\) 唯一确定，并包含所有循环/前缀；但它是集合的集合，
不是单个代价集合。若要继续求“代价的代价”，必须明确选择逐元素应用、
幂集提升或标量投影，不能默认它们等价。

## 7. 有限判定与不可判定边界

### 7.1 有限可判定

`finite_decision.py` 实现：

```python
decide_finite_orbit(operator, start, universe=U)
```

预算为 \(2^{|U|}\)，返回循环/固定点证书；若起点不在全集或算子离开全集，
抛出 `ValueError`。测试覆盖补集循环、膨胀闭包和非法输入。

这与 Lean 的 `FiniteOrbit.lean` 一致：有限状态下，轨道最终周期是可穷举
的有限事实。

### 7.2 无限不可判定边界

`UNDECIDABILITY.md` 记录：

- 对任意图灵可计算规则，停机、最终稳定、算子语义等价一般不可判定；
- 直观归约是：图灵机停机 ⇔ 编码配置轨道到达停机固定点；
- 本项目**没有**提供通用停机判定器，也没有把 `max_steps` 耗尽当作
  永不终止的证明；
- 不可判定性本身的完整 Lean 形式化仍是未来目标。

`TURING_MODEL.md` 对应的 `TuringModel.lean` 给出有限支撑纸带图灵机的
集合编码，并证明编码一步是 `CostOperator`、其迭代等于机器步进；这证明了
“集合值算子可以表达计算”的有限方向，不声称一般停机可判定。

## 8. 已形式化结果总表

| 文件 | 主要内容 |
|---|---|
| `OmegaClosure.lean` | 有限膨胀闭包、最小后固定点、有限单调最小不动点 |
| `PowerSetLift.lean` | 幂集提升的迭代、复合、单调、单元素固定点 |
| `KleeneIteration.lean` | 完备格 ω-连续 Kleene 固定点公式 |
| `TransfiniteIteration.lean` | 序数近似的后继、极限、到达最小不动点 |
| `NonMonotone.lean` | 补集算子的周期 2、无固定点、非单调、不保持并 |
| `OrbitFamily.lean` | 任意算子轨道族的最小封闭集性质与有限性 |
| `Hierarchy.lean` | 轨道族与单元素幂集提升迭代的桥接 |
| `RelationCost.lean` | 关系像算子单调、保持并/任意并 |
| `Reachability.lean` | 有限关系可达闭包为最小不动点 |
| `OmegaReach.lean` | 关系闭包 = ω-并、最小关系闭包、闭包三公理 |
| `ClosureLFP.lean` | `reachHom` 的 `OrderHom.lfp` 等于 `omegaReach` |
| `ReachabilityKleene.lean` | 关系闭包 = 可达算子的迭代之并 = 某个序数阶段 |
| `FiniteOrbit.lean` | 有限类型 `Finset` 自映射最终周期 |
| `ClosureOperator.lean` | 闭包算子结构及关系实例 |
| `MonotoneClosure.lean` | 任意单调 `F` 的最小闭包及闭包三公理 |
| `MonotoneClosureOrdinal.lean` | 一般单调闭包的序数阶段刻画 |
| `UnionPreserving.lean` | 有限保持并算子恰好是关系像算子 |
| `PowerTower.lean` | 依赖类型幂集塔与提升单元素轨道定理 |
| `TuringModel.lean` | 有限支撑纸带图灵机的集合编码与一步代价算子 |
| `AbstractInterpretation.lean` | 区间域的 α/γ、Galois 连接、有限步抽象 soundness |
| `AbstractFixedPoint.lean` | 完备格上一般抽象固定点 soundness |
| `GreatestFixedPoint.lean` | 安全不变式、最大不动点与序数 `gfpApprox` 极限 |
| `ExtendedIntervalLattice.lean` | 扩展整数区间完备格、Galois 连接与固定点 soundness 实例化 |
| `GameSemantics.lean` | 有限可达博弈吸引域的最小不动点与安全补集 |
| `StrategyCertificate.lean` | ranked strategy certificate 与 memoryless 策略正确性 |
| `AttractorStrategy.lean` | 从有限吸引域自动提取 ranked strategy certificate |
| `InfiniteGame.lean` | 一般状态类型上的吸引域 `lfp` 与超限阶段 |
| `NestedFixedPoint.lean` | 两层交替固定点 `lfp-gfp` / `gfp-lfp` |
| `InfiniteStrategyCertificate.lean` | 无限博弈的自然数 rank 策略证书 |
| `OrdinalStrategyCertificate.lean` | 无限博弈的序数 rank 策略证书 |
| `InfiniteAttractorStrategy.lean` | 从无限吸引域自动提取序数 rank 证书 |
| `GameMuFormula.lean` | 博弈吸引域的 μ-演算公式表示 |
| `MuCalculusSemantics.lean` | 任意深度 μ-演算语法与集合格语义 |
| `MuCalculusFixedPoint.lean` | 单调体假设下的固定点与极值定理 |
| `MuCalculusMonotone.lean` | 语法单调性、自动固定点定理 |
| `MuCalculusFinite.lean` | 有限状态 `Finset` 语义包装 |
| `OrdinalTower.lean` | 原始序数索引类型塔、层级映射与基础映射提升 |
| `OrdinalTowerBridge.lean` | 有限幂集塔到序数塔的映射与有限层函数提升 |
| `BlockClosure.lean` | 块等价闭包、关系像、矩形块张量及其 Kronecker 分解 |
| `ATGTensor.lean` | ATG Definition 5.1 的 Lean 定义层（`IsWitness`、`ModularLE` 等） |

## 9. 后续扩展：抽象解释、博弈与 μ-演算

### 9.1 抽象解释

`AbstractInterpretation.lean` 在有限集合与区间域之间定义 `alpha` / `gamma`，
证明 `interval_galois_connection`，并给出 `abstract_step_sound` 与有限步
`abstract_iterate_sound`。`AbstractFixedPoint.lean` 在一般完备格上证明：
若 `F`、`F#` 单调且 `alpha (F x) <= F# (alpha x)`，则
`alpha (lfp F) <= lfp F#`。

原始有限 `Interval` 还没有 `CompleteLattice` 实例。`ExtendedIntervalLattice.lean`
改用 `ExtInt = WithBot (WithTop ℤ)` 和
`ExtInterval = OrderDual ExtInt × ExtInt`，自动获得完备格，并证明
`extInterval_galois_connection` 及 `extAbstract_fixedpoint_sound`。

### 9.2 有限与无限博弈

- `GreatestFixedPoint.lean`：安全不变式 `X <= F X -> X <= F.gfp`，以及
  `gfpApprox` 的零/后继/极限与序数到达。
- `GameSemantics.lean`：有限可达吸引域的最小不动点、固定点与安全性
  （对手吸引域的补集）。
- `StrategyCertificate.lean` / `AttractorStrategy.lean`：从有限吸引域
  提取严格下降的自然数 rank，证明提取的 memoryless 策略必然到达目标。
- `InfiniteGame.lean`：任意状态类型的 `SetGame`，吸引域作为集合格的
  `OrderHom.lfp`，并证明某个序数阶段的 `lfpApprox` 到达它。
- `InfiniteStrategyCertificate.lean` / `OrdinalStrategyCertificate.lean`：
  自然数 rank 与序数 rank 的策略证书 soundness。
- `InfiniteAttractorStrategy.lean`：用 `lfpApprox` 的首次进入层数自动
  构造序数 rank 证书并证明策略到达目标。
- `NestedFixedPoint.lean`：两层嵌套的 `lfp-gfp` / `gfp-lfp` 语义。
- `GameMuFormula.lean`：把吸引域写成
  `lfp X. T ∪ (Owner_p ∩ ◇X) ∪ (Owner_opp ∩ □X)` 并证明其 `muEval` 等于
  `infiniteAttr`。

### 9.3 任意深度 μ-演算

- `MuCalculusSemantics.lean`：变量、常量、并/交、`Diamond`/`Box`、
  `Lfp`/`Gfp` 的任意深度语法；`lfp` 定义为前置固定点集合的 `sInf`，
  `gfp` 定义为后置固定点集合的 `sSup`。
- `MuCalculusMonotone.lean`：由于语法没有否定构造，证明环境单调性，
  并得到无需额外单调性假设的 `muEval_lfp_fixed_auto` /
  `muEval_gfp_fixed_auto`；`MuCalculusFixedPoint.lean` 另给出极值性质。
- `MuCalculusFinite.lean`：有限状态类型的 `Finset` 包装及回到 `muEval`
  的规范定理；但仍不是可执行的固定点迭代器。

Python 侧的 `mu_calculus.py` 对有限图实现了嵌套最小/最大不动点原型，
`test_mu_calculus.py` 覆盖可达性、安全性和嵌套游戏吸引域。
`game_semantics.py` 与 `test_game_semantics.py` 则实现并测试有限吸引域
和 rank 递减的策略片段。

### 9.4 序数索引类型塔

`OrdinalTower.lean` 定义原始类型塔
`OrdinalTower β o : Type (u+1)`：零层为 `ULift β`，后继层为 `Finset`，
极限层为 `Sigma` 标签并集。它提供：

- 零/后继/极限层的 `ordinalTower_*` 等式；
- `ordinalTowerSucc` 与 `ordinalTowerLimitIncl`，并证明二者注入；
- `ordinalTowerMap`（基础映射的逐层提升），以及零层/后继层的计算规则和
  `ordinalTowerMap_cast` 类型转换自然性。

`OrdinalTowerBridge.lean` 定义有限层到序数塔的映射 `powerTowerToOrdinal`，
以及有限层函数提升 `powerTowerMap`，证明：

- `powerTowerMap_eq_liftAt`；
- `powerTowerMap_iteratedSingleton`；
- `powerTowerMap_comp`；
- `powerTowerMap_id`。

尚未证明 `ordinalTowerMap` 与 `powerTowerToOrdinal` 的直接相容性；
原因是依赖类型 `cast` 的改写障碍。极限层目前只是 `Sigma` 标签并集，
还不是带规范累积嵌入的完整塔。

### 9.5 ATG 接口（探索性）

标准 ATG 以欧氏空间点位上的张量为对象；对共享指标乘积
\(Y=\bigotimes_\nu D_{I_\nu}(d_\nu)\) 有
\[
w(Y)=\sum_\nu\Delta(I_\nu)\log_2 d_\nu.
\]
`ATG_SOURCE_NOTES.md` 已从一手论文抽取定义页码；`Definition 5.1`
说明 `⪯_M` 比较的是张量幂的渐近近似，`Definition 16.1` 和
`Theorem 16.4/16.7` 则加入了数域和 high/low 误差，不能把它简化成
普通集合值算子的迭代。

有限工具结果：

- `atg_toy.py`：平面凸包半周长、共享指标 cost、布尔关系幂/闭包；
- `atg_probe.py`：2 位点 0/1 矩阵的固定基共享指标乘积与秩障碍；
  固定基下只有极少数矩阵可表示；
- `atg_bridge.py`：等大块/矩形块等价关系
  `I_d⊗J_{a×b}` 的有限桥，关系像闭包算子通过布尔矩阵给出。

`BlockClosure.lean` 形式化了该有限桥的闭包、关系像、矩形块张量
`blockTensor = jointIdentity ⊗ onesMatrix`、矩形关系像以及
`blockCost = distance * log2 d`。这只是块等价子类；一般集合值算子、
ATG 谱函数和算术误差定理仍未接通。

针对 ATG Theorem 2.1 的准备：`BlockClosure.lean` 已证块张量的
flattening rank `blockTensor_rank` 等于 joint 维数 `d`；
`ATGTensor.lean` 已定义 Frobenius 范数、`FrobeniusErrorLE` 和
Definition 5.1 的有限见证层。`atg_rank_probe.py` 的有限数值探测
（G=0 与非零高误差各 1137 个样本）只用于 sanity check，不是证明。

`ATGRankBound.lean` 已形式化 `rank_bound_no_high_error`：`Y=I_r`、`G=0`
时的 Theorem 2.1 显示界；`ATGAssembly.lean` 进一步证明了 `Y=I_r`、一般
`G` 的 `rank_bound_identity`。一般共享指标乘积的归约仍未完成。
`ATGGeneralY.lean` 又完成了块型 `J⊗I_r` 与二站点共享指标乘积的
完整 Theorem 2.1，以及删零行列嵌入接口；任意一般割仍开放。
`ATGGeneralCut.lean` 完成任意有限割的矩阵层归约
（`rank_bound_generalCut` / `rank_bound_generalCut_prod`）；仍缺
`ATGTensor.Tensor` 抽象 API 与矩阵层展平的桥接。
`ATGTensorBridge.lean` 已补上 `ATGTensor.Tensor` 值层桥接：定义
`sharedY`，证明 `cutFlatten_sharedY`、`frobSq_cutFlatten`、
`rank_bound_generalCut_tensor`。仍缺 `tensorPower`/`directCopies`/
`restrict` 的代数表达和 `D_I(d)` 定义。
`ATGTensorAlgebra.lean` 已定义 `D_I(d)`（`sharedD`）与
`tensorProduct`，并证明 `sharedY_eq_tensorProduct`；Theorem 2.1
的 value layer 现在覆盖任意有限割的共享指标乘积。
`AdelicPrelude.lean` 完成 Dec 14 官方后续的标量预热：有理数 p-adic
局部绝对值、有限/全素数乘积公式与 `scalar_adelic_sum_zero`。主
Theorem 1.3 的 H、局部概率律与期望亏损仍未形式化。
`AdelicFunctor.lean` 进一步证明任意 λ 的标量损失等式，并给出抽象的
`TensorFunctional` 接口、`soft` 和 `value_sharedLabel : W log q`；
placement 几何、`W(S)` 定义、局部概率律和 Theorem 1.3 仍开放。
后续已补齐 `ATGDivisibility.lean` 的整除展开引理
（`det_eq_int_mul_pow` / `pow_le_abs_det`）；主定理拼装仍未完成。
后续还补了 minor 上界工具 `frobSq_submatrix_le` 和
`frobSq_one_submatrix_le`。
并已证 `abs_det_one_sub_le`：将 Frobenius 三角不等式接到
`|det((I-E).submatrix)| ≤ (1+ε√r/√s)^s`。
还补了 `rank_lower_of_pow_le`（取 log₂ 的代数接口）和
`minor_bound_of_det_le`（上下界接口）。
`ASSEMBLY.md` 记录了 identity flattening 的剩余拼装脚本；一般共享指标
乘积的归约仍未做。
之后核对原始 LaTeX 源确认：Theorem 2.1 实际是
`s₀(q−L₀)/(q+b)`；此前 PDF 文本抽取丢失分式分组，导致报告 §3.2 的
印刷公式疑点；该疑点已撤销。Lean 的 `rank_bound_no_high_error` 证明的
其实是更强的 `R ≥ s₀`。

2026-12-21 的小组冲刺把 Definition 5.1 的定义层落成 Lean
（`ATGTensor.lean`），并给出源文依赖图和 1234 条有限见证实验；这些
仍不是 Theorem 1.1/16.4/16.7 的证明。

## 10. 边界与未解决问题

1. **一般非单调集合值算子没有唯一“最终代价”**。轨道族是规范对象，但
   它比单个集合高一个类型层级。
2. **不可判定性尚未在 Lean 中完整形式化**。目前只有归约说明和边界文档。
3. **超限迭代使用 Mathlib 的非构造性序数理论**，不是有限步算法；
   一般非单调/不连续情形没有唯一极限规则。
4. **序数索引类型塔的 Lean 版本**目前是原始塔（极限层为 `Sigma` 标签并集），
   还没有规范累积嵌入、完整注入链和算子提升的相容性定理。
5. **本项目不是 ATG/BSD 研究**：它与 `f2toy` 的有限代价玩具及先前阅读的
   算术张量几何没有形式化联系，也不声称参与任何 BSD 证明。

## 11. 复现

Python：

```powershell
cd higher-cost
python -m unittest discover -s . -q
```

当前为 55 个测试。

Lean（需 Lean 4.36.0 和 Mathlib v4.36.0）：

```powershell
lake env lean <path>\higher-cost\lean\OmegaClosure.lean
```

各文件均已在本地编译；`lean/` 下也提供 `lakefile.toml` 和
`lean-toolchain`。`f2toy 0.63.0` 的独立收尾内容包括
`COST_SEMANTICS.md`、`TuringCost.lean` 和 `cost_semantics.py`。

## 12. 下一步

- 为 μ-演算实现一个 Lean 内可执行的有限图求值器（当前只有语义 `Finset`
  包装和 Python 原型）；
- 证明 `ordinalTowerMap` 与 `powerTowerToOrdinal` 的直接相容性，并补上
  规范累积嵌入和算子提升相容性；
- 在 Lean 中形式化足够强的小型计算模型，并尝试把停机不可判定性作为
  独立定理陈述；
- 为一般非单调算子寻找更细的语义分类（轨道族/闭包/并保持性）；
- 将文档与 Lean 结果整理成可提交的论文式稿件。
