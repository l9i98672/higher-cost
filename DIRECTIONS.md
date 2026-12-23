# 研究路线记录（2026-12-20）

本文件记录已讨论过的后续方向，避免下一步只凭临时兴趣漂移。

## 1. 抽象解释 / Galois 连接（当前首选）

- 具体域：集合值代价 `Finset α` / `Set α`；
- 抽象域：区间、上下界或有限格；
- 目标：定义 `α ⊣ γ`，证明抽象迭代对具体迭代的 soundness；
- 已有基础：`ClosureOperator`、`MonotoneClosure`、`ClosureLFP`；
- 下一步：有限区间抽象原型 + Lean `GaloisConnection` 定理。
- 已完成：区间 Galois 连接、有限步 soundness、一般完备格固定点
  soundness，以及扩展整数区间完备格上的实例化。

## 2. 最小/最大不动点与游戏语义（已开始）

- `lfp`：可达性/有限代价；
- `gfp`：安全性与无限行为；
- 交替最小/最大不动点：对抗者、程序、\(\mu\)-演算；
- 需要对偶 `gfpApprox`、游戏语义和更强的无限迭代理论。
- 已完成第一版：`GreatestFixedPoint.lean` 的安全不变式与
  `gfpApprox` 序数近似；交替固定点/完整游戏语义仍待做。
- 已加入 `game_semantics.py` 有限可达/安全博弈吸引域原型与测试。
- 已加入 `GameSemantics.lean` 有限吸引域最小不动点形式化，以及 Python
  `attractor_ranks`/`winning_strategy` 策略原型；交替嵌套不动点仍待做。
- 已加入 `mu_calculus.py` 有限模态 μ-演算（含嵌套 Lfp/Gfp）原型与测试。
- 已加入 `StrategyCertificate.lean` 的 ranked strategy certificate 与
  memoryless 策略 soundness；从吸引域提取 rank 证书仍待做。
- 已加入 `AttractorStrategy.lean`：从 `leastAttr` 自动提取 rank certificate，
  并证明提取的策略保证到达目标。
- 已加入 `InfiniteGame.lean`（无限状态吸引域 lfp/超限阶段）与
  `NestedFixedPoint.lean`（两层 lfp-gfp / gfp-lfp）；任意深度 Lean
  求值器和无限博弈策略仍开放。
- 已加入 `MuCalculusSemantics.lean` 的任意深度语法与 `Set` 格语义；
  正性单调性定理、有限图 Lean 求值器、无限博弈策略仍开放。
- 已加入 `MuCalculusFixedPoint.lean`：显式单调性假设下的固定点与极值定理；
  语法正性定理、有限图 Lean 求值器仍开放。
- 已加入 `MuCalculusMonotone.lean`：所有公式环境单调与自动固定点定理；
  Lean 有限图求值器、序数 rank 自动提取、类型塔仍开放。
- 已加入 `GameMuFormula.lean`：将无限博弈吸引域表示为 μ-演算公式；
  有限图求值器、序数 rank 自动提取、类型塔仍开放。
- 已加入 `InfiniteAttractorStrategy.lean`：从 `infiniteAttr` 自动提取序数
  rank 证书并证明策略保证到达目标；有限图求值器、类型塔仍开放。
- 已加入 `OrdinalTower.lean`：原始序数索引类型塔（后继 Finset、极限 Sigma）；
  Lean 有限图求值器和带规范嵌入/算子提升的超限塔仍开放。
- 已加入 `OrdinalTowerBridge.lean`：有限 `PowerTower` 到序数塔的逐层映射；
  Lean 有限图求值器仍开放。
- 已加入 `ordinalTowerSucc`（后继单元素注入映射）与
  `ordinalTowerLimitIncl`（极限标签包含，注入性已证）；有限图求值器仍开放。
- 已加入 `ordinalTowerMap`：基础映射沿序数塔逐层提升；与有限 `liftAt`
  的相容性仍开放。
- 已加入 `ordinalTowerMap_zero` / `ordinalTowerMap_add_one` 的层级计算规则。
- 已加入 `ordinalTowerMap_cast`：索引等式下的类型转换自然性。
- 已加入 `powerTowerMap` 与 `powerTowerMap_eq_liftAt`；`ordinalTowerMap`
  和 `powerTowerToOrdinal` 的直接相容性仍因依赖类型转换而开放。
- 已加入 `powerTowerMap_iteratedSingleton`：有限塔提升与单元素轨道相容。
- 已加入 `powerTowerMap_comp`：有限塔提升与基础映射复合相容。
- 已加入 `powerTowerMap_id`：有限塔提升保持恒等映射。
- 已加入 `MuCalculusFinite.lean` 的有限状态 `Finset` 包装；可执行求值器
  和 `ordinalTowerMap` 直接相容性仍开放。
- 已记录 `ATG_INTERFACE.md`：标准 ATG 与保并关系算子/布尔张量的最小
  接口；任意集合值算子的图张量 price 退化，算术 ATG 部分仍开放。
- 已下载并抽取 ATG 一手源文，新增 `ATG_SOURCE_NOTES.md`（定义页码、
  候选映射与不可声称的边界）；工具链先用 pypdf + 原文逐页核对。
- 已加入 `atg_toy.py` 与 `test_atg_toy.py`：平面凸包 cost、布尔关系
  幂/闭包工具自检。
- 已加入 `atg_probe.py` / `test_atg_probe.py`：2 位点 0/1 矩阵的固定基
  共享指标乘积与局部基变换秩障碍探测。
- 已加入 `atg_bridge.py` / `test_atg_bridge.py`：等大块等价关系的闭包算子
  与 `I_d⊗J_a` 共享指标乘积的有限桥；现已扩展到矩形 `I_d⊗J_{a×b}`
  和显式 Kronecker 因子构造，测试总数更新为 39。
- 已加入 `BlockClosure.lean`：块等价关系闭包算子的 Lean 形式化对应。
- 已在同一文件加入矩形 `blockTensor` 及其和 `blockRelationRect` 的
  `0/1` 项对应；ATG 谱函数/price 与算术误差仍未形式化。
- 已证明 `blockTensor_eq_product`：`blockTensor` 等于
  `jointIdentity d ⊗ onesMatrix a b`；ATG 谱函数/price 仍开放。
- 已加入矩形关系像 `blockImageRect` 及单调/并/空集定理；ATG 谱函数/price
  仍开放。
- 已加入 `blockCost`（`distance * log2 d`）及零距离/缩放/`d=1` 性质；
  完整 ATG 谱函数与算术误差仍开放。
- 已证 `blockClose_eq_omegaReach`：块闭包等于块关系的 `omegaReach`；
  通用关系闭包理论连通。
- 已证 `twoSiteBlockIndexCost_eq`：显式 joint + singleton 指标代价之和
  等于 `blockCost`。
- 已证 `binaryLog_mul` / `blockCost_tensorProduct`：有限块模型的张量积
  cost 可加性。
- 已证 `blockClose_iUnion` / `blockImageRect_iUnion`：块闭包与矩形关系像
  保持任意族的并。
- 已证 `binaryLog_two` / `blockCost_two`：一比特退化为距离。
- 已证 `blockCost_mono_distance`：非负对数维数下 cost 对距离单调。
- 已证 `binaryLog_nonneg` 及 `d ≥ 1` 时的 cost 单调性。
- 已加入 `atg_compare.py` / `test_atg_compare.py`：Definition 5.1
  的有限见证检查器；支持有理数 ε 的精确 copy 预算和 dyadic 输入检查；
  测试总数更新为 47。
- 已加入 `atg_tensor.py` / `test_atg_tensor.py`：任意有限位点数的
  Definition 5.1 有限见证检查器；测试总数更新为 51。
- 根据团队实验修正：`dyadic_height` 改用绝对值口径，见证检查器允许
  `X,Y` 不同格式；测试总数更新为 52。
- 已加入小组产出 `atg-team/`（依赖图、Definition 5.1 Lean 定义层设计、
  1234 条有限实验）并集成 `lean/ATGTensor.lean`；ATG 核心定理仍未证明。
- 已在 `ATGTensor.lean` 加入 `isWitness_mono_height` 与
  `isWitness_mono_epsilon`。
- 已加入 `atg_rank_probe.py`：Theorem 2.1 rank bound 的有限数值探测
  （G=0 与非零高误差各 1137 个被检查样本通过）；测试总数更新为 55。
- 已证 `blockTensor_row_eq_iff`：块张量两行相等 iff joint 块坐标一致。
- 已证 `blockTensor_rank`：块型张量的 flattening rank = joint 维数 `d`；
  Theorem 2.1 的两误差不等式仍未证明。
- 已在 `ATGTensor.lean` 定义 `frobeniusNormSq`/`frobeniusNorm`/
  `FrobeniusErrorLE` 及基本性质。
- 已证 `frobeniusNormSq_eq_zero_iff`：平方范数为零 iff 张量为零。
- 已证 `blockTensor_zero_error_rank_bound`：Theorem 2.1 的零误差块张量
  特例。
- 已集成 `ATGRankBound.lean`（`Y=I_r, G=0` 的 Theorem 2.1 显示界及
  行列式/子矩阵引理）；一般 `G≠0` 整除展开和印刷公式因子问题仍开放。
- 已证 `ATGRankBound.frobSq_eq_zero_iff`：矩阵平方 Frobenius 范数为零
  iff 矩阵为零。
- 已证 `ATGRankBound.frobSq_submatrix_le` 与
  `frobSq_one_submatrix_le`：用于 Theorem 2.1 minor 上界的子矩阵
  Frobenius 范数工具。
- 已证 `ATGRankBound.abs_det_one_sub_le`：把 Frobenius 范数三角不等式
  与 `abs_det_le_frob` 合成 `I_r - E` 的 minor 上界。
- 已证 `ATGRankBound.rank_lower_of_pow_le` 与
  `ATGDivisibility.minor_bound_of_det_le`：log₂ 数值拼装与上下界接口。
- 已证 `ATGRankBound.rank_lower_of_det_bounds` 并写入 `ASSEMBLY.md`；
  主定理仍开放。
- 已集成 `ATGAssembly.lean`：证明 `Y=I_r`、一般 `G` 的
  `rank_bound_identity`；一般共享指标归约仍开放。
- 已集成 `ATGGeneralY.lean`：证明二站点共享指标乘积、块型 `J⊗I_r`
  和删零行列嵌入接口；任意一般割的组合归约仍开放。
- 已集成 `ATGGeneralCut.lean`：完成任意有限割的矩阵层 Theorem 2.1
  归约；剩余 `ATGTensor.Tensor` 抽象 API 桥接。
- 已集成 `ATGTensorBridge.lean`：完成 `Tensor` 值层桥接、Frobenius
  范数桥接和 `sharedY` 的展平；剩余 `tensorPower`/`restrict` 代数表达。
- 已集成 `ATGTensorAlgebra.lean`：定义 `D_I(d)`/`tensorProduct`，证明
  `sharedY_eq_tensorProduct`；Theorem 2.1 value layer 完成。
- 已集成 `AdelicPrelude.lean`：有理数 p-adic 局部值与标量乘法公式；
  下一步是 Dec 14 Theorem 1.3 的几何泛函/概率律/数域位点权重。
- 已集成 `AdelicFunctor.lean`：任意 λ 标量损失等式与抽象
  `TensorFunctional`/`value_sharedLabel` 接口；几何 placement 和
  局部概率律仍未做。
- 核对 `tmp/atg/main.tex` 确认 Theorem 2.1 公式为
  `(1-ε²)r (q-log₂(...))/(q+b)`；此前 PDF 抽取导致的印刷公式疑点撤销。
- 已证 `ATGRankBound.det_row_scale`：行列式行缩放辅助引理。
- 已证明并集成 `ATGDivisibility.lean`：Theorem 2.1 的整除展开引理
  （`det_eq_int_mul_pow`、`pow_le_abs_det`）；主定理拼装仍开放。
- 已加入 `InfiniteStrategyCertificate.lean` 的自然数 rank 无限博弈策略
  证书 soundness；一般超限 rank、完备策略提取仍开放。
- 已加入 `OrdinalStrategyCertificate.lean` 的序数 rank 策略证书 soundness；
  从无限吸引域自动提取序数 rank 仍开放。
- 已记录 `TRANSFINITE_TOWER.md`：有限幂集塔已形式化；序数索引类型塔与
  超限策略仍为开放问题。

## 3. 加权/非确定性自动机与半环提升

- 集合值代价作为半环元素；
- 并 = 非确定性选择，Minkowski 和 = 顺序组合；
- 最短路径、加权自动机、热带半环；
- 偏应用，适合把代价语义做成算法工具。

## 4. 停机不可判定性的完整形式化

- 先形式化足够强的小型图灵机/部分递归函数模型；
- 再证明一般停机或最终稳定问题不可判定；
- 工程量较大，先保留在 `UNDECIDABILITY.md` 作为边界目标。

## 当前决定

先做第 1 项抽象解释的原型，并以 Lean 的 Galois 连接定理为下一里程碑；
第 2、3 项作为后续理论/应用分支，第 4 项作为长期边界目标。
