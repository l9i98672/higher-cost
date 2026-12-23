# higher-cost Lean statement map

这是一个**人工维护**的论文陈述 ↔ Lean 声明对照表，不是机器检查过的
`correspondence.json`。它的作用是把已有形式化结果放在同一张图上，方便后续
对照 OpenAI ATG 的 Definition 5.1 / Theorem 2.1 和社区形式化项目。

机器可读版本是 `statement_map.json`，由 `verify_statement_map.py` 检查：

```powershell
python verify_statement_map.py
python -m unittest test_statement_map.py -v
```

检查器会确认 `lean_file`、Lean 声明名、`source_file`、LaTeX
`\label{...}` 和状态合法；它**不检查数学陈述的等价性**，
也不是 Lean 证明检查器。

来源基线：OpenAI, *Arithmetic tensor geometry*, 2026-12-11（104 页），
以及 2026-12-14 官方后续 `Simultaneous adelic comparison...`（尚未形式化）。

| 来源陈述 | Lean 文件 | 关键声明 | 状态 |
|---|---|---|---|
| Definition 5.1: dyadic tensor comparison | `lean/ATGTensor.lean` | `ModularLE`, `IsWitness`, `DyadicHeightLE`, `tensorPower`, `directCopies`, `restrict`, `HighError`, `LowError` | 定义层已实现；带 `modularLE_refl`, `modularLE_zero` 与见证单调性 |
| Definition 5.1: finite witness | `lean/ATGTensor.lean` | `isWitness_mono_height`, `isWitness_mono_epsilon` | 已证 |
| Frobenius 范数与误差 | `lean/ATGTensor.lean` | `frobeniusNormSq`, `frobeniusNorm`, `FrobeniusErrorLE`, `frobeniusNormSq_eq_zero_iff`, `FrobeniusErrorLE_mono_epsilon` | 定义/基础性质 |
| Theorem 2.1 rank bound, `Y=I_r, G=0` | `lean/ATGRankBound.lean` | `rank_bound_no_high_error`, `sub_rank_le_frobSq_one_sub` | 已证更强形式 `R ≥ (1-ε²)r`（见文件注释） |
| Theorem 2.1 determinant/Frobenius tools | `lean/ATGRankBound.lean` | `abs_det_le_frob`, `exists_submatrix_det_ne_zero`, `det_row_scale`, `det_eq_sum_perm`, `det_add_eq_sum_powerset`, `frobSq_eq_zero_iff` | 已证 |
| Theorem 2.1 divisibility expansion | `lean/ATGDivisibility.lean` | `det_eq_int_mul_pow`, `det_eq_int_mul_zpow`, `pow_le_abs_det` | 已证 |
| Theorem 2.1 full rank inequality | `lean/ATGTensorBridge.lean` | `rank_bound_generalCut_tensor`, `rank_bound_generalCut_tensor_error`, `frobSq_cutFlatten`, `cutFlatten_sharedY`；因子代数见 `ATGTensorAlgebra.lean` | 已证 value layer：任意有限割的共享指标乘积；`D_I(d)`/`tensorProduct` 已定义 |
| Theorem 2.1, `Y=I_r`, general `G` | `lean/ATGAssembly.lean` | `rank_bound_identity`, `rank_lower_of_minor`, `rank_lower_of_frob_error` | 已证；仍缺一般 `Y` 归约 |
| Theorem 2.1, block 型 / 二站点割 | `lean/ATGGeneralY.lean` | `rank_bound_of_jBlock`, `rank_bound_of_blockMatrix`, `rank_bound_twoSite`, `rank_bound_of_block_embedding` | 已证；任意一般割仍开放 |
| Block-tensor toy bridge | `lean/BlockClosure.lean` | `blockTensor_rank`, `blockTensor_row_eq_iff`, `blockTensor_zero_error_rank_bound` | 块型子类已证 |
| Dec 14 `H`, local laws, Theorem 1.3 | 未落地 | — | **未证** |
| Dec 14 scalar equality `∑_v -log|c|_v = 0` | `lean/AdelicPrelude.lean` | `padicAbs`, `prod_padicAbs_rat`, `log_product_formula`, `scalar_adelic_sum_zero`, `scalar_adelic_tsum_zero` | λ=1 标量情形已证；完整 Theorem 1.3 仍开放 |
| Dec 14 Definition 1.2 / shared-label interface | `lean/AdelicFunctor.lean` | `scalar_loss_tsum_zero`, `soft`, `TensorFunctional`, `value_sharedLabel` | 抽象接口与 `W log q` 已证；placement 几何/局部概率律仍开放 |
| Definition 16.1 polynomial certificate | 未落地 | — | **未证** |

## 与外部 proof map 的关系

`burcgokden/PLDR-LLM-Tensor-Geometry` 使用 `correspondence.json`、
`pdf-labels.json` 和 `verify_correspondence.py`，把论文 theorem 映射到
Lean 声明并自动检查。`higher-cost` 目前只有这份人工表；若要升级为机器检查，
下一步应增加 JSON 字段：

- `source_label`
- `source_page`
- `lean_file`
- `lean_declaration`
- `status`（formalized / partial / open）
- `notes`

不要在没有实际检查 Lean 环境的情况下把 `partial` 标成 `formalized`。
