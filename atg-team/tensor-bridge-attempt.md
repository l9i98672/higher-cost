# ATG `Tensor` 抽象层 ↔ `ATGGeneralCut` 矩阵层桥接（`ATG.TensorBridge`）

- 任务板：`task-46`（owner：`atg-general-y`）
- 日期：2026-12-23
- 输入（只读）：`higher-cost/lean/ATGTensor.lean`、`higher-cost/lean/ATGGeneralCut.lean`（当前主库，提交 `ea768b9`）、`higher-cost/lean/ATGGeneralY.lean`、`higher-cost/atg-team/general-cut-attempt.md`、`higher-cost/atg-team/general-y-attempt.md`。
- **一句话结论**：**task-46 的 4 项目标全部完成并编译通过**：在 `namespace ATG.TensorBridge` 中从 `SharedFamily F` 定义了共享指标乘积张量 `sharedY F : HigherCost.ATG.Tensor (fun x => Loc F x)`（0/1 乘积基公式，并证明它是单指标指示子的乘积、取值 0/1、是 dyadic tensor）；定义了任意割上的展平 `cutFlatten F hcover : Tensor ... → Matrix (RowIdx F S1) (ColIdx F S2) ℝ`，证明 `cutFlatten_sharedY`（`cutFlatten (sharedY F) = cutFlattening`）；证明了 Frobenius 平方与范数的矩阵↔张量等式 `frobSq_cutFlatten`、`norm_cutFlatten` 以及 `cutFlatten` 的线性（`cutFlatten_add`/`cutFlatten_sub`）；并把 `rank_bound_generalCut_prod` 包装为 `ATGTensor` 值层的 `rank_bound_generalCut_tensor`（及误差写成 `FrobeniusErrorLE (sharedY F - (Z + G)) ε (sharedY F)` 的推论 `rank_bound_generalCut_tensor_error`）。全部 Lean 代码**无 `sorry`、无 `axiom`、无 `admit`、无 `native_decide`**，Lean 4.36.0 + Mathlib v4.36.0 下 `lean TensorBridge.lean` 退出码 0、输出为空。工作区内**只新增本报告文件**；未改动任何主 lean 文件或 `lakefile.toml`。

---

## 1. 定义与定理（`namespace ATG.TensorBridge`，293 行，完整代码见 §6）

代码只 `import Mathlib`、`import ATGTensor`、`import ATGGeneralCut`；`open ATG.GeneralCut`、`open ATG.GeneralY`、`open ATG.RankBound`、`open Classical`。`Tensor`、`frobeniusNormSq`、`frobeniusNorm`、`FrobeniusErrorLE`、`IsDyadicTensor`、`HighError` 均取自 `HigherCost.ATG`（`ATGTensor.lean`）。

| # | Lean 名称 | 陈述（简写） | 任务项 |
|---|---|---|---|
| 1 | `sharedIndexFactor (ν : ι) (α : (x : X) → Loc F x) : ℚ` | 单个共享指标 `ν` 的指示子：`α` 在 `supp ν` 上的 `ν`-坐标全相等则 1，否则 0（即 `D_{supp ν}(dim ν)` 的乘积基取值） | 1 |
| 2 | `sharedY F : HigherCost.ATG.Tensor (fun x : X => Loc F x)` | `fun α => if ∀ ν, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν), α x ⟨ν, hx⟩ = j then 1 else 0` | 1 |
| 3 | `sharedY_apply`, `sharedY_eq_prod` | `sharedY_apply` 定义展开；`sharedY F α = ∏ ν : ι, sharedIndexFactor F ν α`：确实是共享指标因子的乘积 | 1 |
| 4 | `sharedY_eq_zero_or_one`, `isDyadicTensor_sharedY` | `sharedY F α = 0 ∨ = 1`；`HigherCost.ATG.IsDyadicTensor (sharedY F)` | 1 / 补充 |
| 5 | `combine F hcover ρ κ : (x : X) → Loc F x` | 把行指派 `ρ` 与列指派 `κ` 拼成完整指派：`x ∈ S1` 处读 `ρ`，否则读 `κ`（用 `hcover : S1 ∪ S2 = univ`） | 2 |
| 6 | `cutFlatten F hcover T : Matrix (RowIdx F S1) (ColIdx F S2) ℝ` | `fun ρ κ => ((T (combine F hcover ρ κ) : ℚ) : ℝ)` | 2 |
| 7 | `fullEquiv F hdisj hcover : ((x : X) → Loc F x) ≃ RowIdx F S1 × ColIdx F S2` | 完整指派 ≃ 行指派 × 列指派（需要 `hdisj : Disjoint S1 S2` 与 `hcover`）；`toFun α = (α|S1, α|S2)`，`invFun = combine` | 3 |
| 8 | `cutFlatten_sharedY F hcover` | `cutFlatten F hcover (sharedY F) = cutFlattening F hcover`（只需 `hcover`） | 2 |
| 9 | `cutFlatten_add`, `cutFlatten_sub` | `cutFlatten (T + U) = cutFlatten T + cutFlatten U`；`cutFlatten (T - U) = cutFlatten T - cutFlatten U` | 3 / 4 |
| 10 | `frobSq_cutFlatten F hdisj hcover T` | `frobSq (cutFlatten F hcover T) = ((HigherCost.ATG.frobeniusNormSq T : ℚ) : ℝ)` | 3 |
| 11 | `norm_cutFlatten F hdisj hcover T` | `Real.sqrt (frobSq (cutFlatten F hcover T)) = HigherCost.ATG.frobeniusNorm T` | 3 |
| 12 | `rank_bound_generalCut_tensor F hdisj hcover hq hε0 hε1 hY hEq hErr hZ hG` | **`ATGTensor` 值层的 Theorem 2.1**（见 §1.1） | 4 |
| 13 | `rank_bound_generalCut_tensor_error F hdisj hcover hq hε0 hε1 hErr hZ hG` | 同上，误差假设直接写成 `FrobeniusErrorLE (sharedY F - (Z + G)) ε (sharedY F)` | 4 |
| 14 | `highError_one_iff q G` | `HigherCost.ATG.HighError 1 q G ↔ ∀ α, ∃ k : ℤ, G α = (k : ℚ) * (2 : ℚ)^q` | 补充 |

### 1.1 张量层 Theorem 2.1 原文

```lean
theorem rank_bound_generalCut_tensor (hdisj : Disjoint S1 S2) (hcover : S1 ∪ S2 = Finset.univ)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Y Z G E : HigherCost.ATG.Tensor (fun x : X => Loc F x)}
    (hY : Y = sharedY F)
    (hEq : Y = Z + G + E)
    (hErr : HigherCost.ATG.FrobeniusErrorLE E ε Y)
    (hZ : ∀ α, ∃ k : ℤ, Z α = (k : ℚ) / (2 : ℚ) ^ b)
    (hG : ∀ α, ∃ k : ℤ, G α = (k : ℚ) * (2 : ℚ) ^ q) :
    (1 - ε ^ 2) * ((∏ ν : CrossIdx F S1 S2, F.dim ν.1 : ℕ) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank (cutFlatten F hcover Z) : ℝ)
```

```lean
theorem rank_bound_generalCut_tensor_error (hdisj : Disjoint S1 S2)
    (hcover : S1 ∪ S2 = Finset.univ)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : HigherCost.ATG.Tensor (fun x : X => Loc F x)}
    (hErr : HigherCost.ATG.FrobeniusErrorLE (sharedY F - (Z + G)) ε (sharedY F))
    (hZ : ∀ α, ∃ k : ℤ, Z α = (k : ℚ) / (2 : ℚ) ^ b)
    (hG : ∀ α, ∃ k : ℤ, G α = (k : ℚ) * (2 : ℚ) ^ q) :
    (1 - ε ^ 2) * ((∏ ν : CrossIdx F S1 S2, F.dim ν.1 : ℕ) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank (cutFlatten F hcover Z) : ℝ)
```

这两个定理的 `F : SharedFamily X ι`、`{X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]` 是 section variables，在 Lean 中作为隐式参数自动出现在定理类型中。

---

## 2. 证明要点

1. **`sharedY_eq_prod`**：`sharedY` 的谓词“所有 `ν` 各自有常值 `j_ν`”等价于每个单指标指示子 `sharedIndexFactor F ν α = 1`；若谓词成立，右侧 `∏` 每项为 1；若失败，取一个失败指标 `ν₀`，右侧因子为 0，乘积为 0。
2. **`cutFlatten_sharedY`**：按矩阵外延取 `ρ, κ`。关键等价是
   `combine F hcover ρ κ x ⟨ν, hx⟩ = cutValue F hcover ρ κ ν x hx`（当 `x ∈ S1` 与 `x ∉ S1` 时分别由 `combine` 与 `cutValue` 的定义直接化简，后者用 `mem_S2_of_not_mem_S1 hcover`）。因此 `sharedY F` 在 `combine` 处的谓词与 `cutFlattening` 的谓词一致，两侧 `if` 都取 0 或 1，`simp` 收尾。注意这一步**不需要** `hdisj`，只需要 `hcover`。
3. **`frobSq_cutFlatten`**：利用 `Fintype.sum_prod_type` 与 `fullEquiv F hdisj hcover`，把矩阵的逐项平方和重排为完整指派空间上的平方和：
   `frobSq (cutFlatten T) = ∑ p : RowIdx × ColIdx, ((T (fullEquiv.symm p) : ℚ) : ℝ)^2 = ∑ α, ((T α : ℚ) : ℝ)^2 = ((∑ α, (T α)^2 : ℚ) : ℝ) = ((frobeniusNormSq T : ℚ) : ℝ)`。
   第二步是 `Fintype.sum_equiv (fullEquiv ...).symm`，第三步用 `push_cast` 把有理数和的强制转换推进到每一项。`fullEquiv` 的 `right_inv` 对 `S2` 一侧需要 `x.1 ∉ S1`，由 `hdisj` 提供；所以 **Frobenius 等式需要 `hdisj` 与 `hcover` 同时成立**。
4. **`norm_cutFlatten`**：由 `frobSq_cutFlatten` 与 `frobeniusNorm` 的定义（`Real.sqrt (frobeniusNormSq T : ℝ)`）直接得到。
5. **`rank_bound_generalCut_tensor`**：
   - 令 `Zmat := cutFlatten F hcover Z`、`Gmat := cutFlatten F hcover G`。
   - **整除性转移**：对 `Z`，`hZ (combine F hcover i j)` 给出 `k` 使 `Z (combine i j) = (k:ℚ)/(2:ℚ)^b`；代入 `Zmat i j` 后 `push_cast` 化为 `(k:ℝ)/(2:ℝ)^b`；`G` 同理。
   - **误差等式**：由 `hY : Y = sharedY F` 与 `cutFlatten_sharedY` 得 `cutFlatten Y = cutFlattening`；由 `hEq`、`cutFlatten_add` 两次与 `abel` 得
     `cutFlattening - (Zmat + Gmat) = cutFlatten E`；再用 `norm_cutFlatten` 把 `hErr : FrobeniusErrorLE E ε Y` 改写成矩阵层的 `√frobSq(cutFlattening − (Zmat+Gmat)) ≤ ε √frobSq(cutFlattening)`。
   - 调用已编译的 `ATG.GeneralCut.rank_bound_generalCut_prod`，结论中的 `Matrix.rank Zmat` 即 `Matrix.rank (cutFlatten F hcover Z)`。
   - `rank_bound_generalCut_tensor_error`：取 `Y := sharedY F`、`E := sharedY F - (Z + G)`，`hEq` 是逐点的交换环恒等式（`funext α; ring`），直接套用主定理。

---

## 3. 任务清单对照

| 任务要求 | 状态 | 对应声明 |
|---|---|---|
| 1) 从 `SharedFamily F` 定义共享指标乘积张量 `sharedY F : Tensor (fun x => Loc F x)`（0/1 乘积基公式） | ✅ | `sharedY`, `sharedY_apply`, `sharedY_eq_prod`, `sharedY_eq_zero_or_one`, `isDyadicTensor_sharedY` |
| 2) 定义 `cutFlatten` 把 `Tensor (fun x => Loc F x)` 映到 `Matrix (RowIdx F S1) (ColIdx F S2) ℝ`，证 `cutFlatten (sharedY F) = cutFlattening ...` | ✅ | `combine`, `cutFlatten`, `cutFlatten_sharedY` |
| 3) 证明 Frobenius 平方/范数矩阵↔张量（足够用于 `FrobeniusErrorLE`） | ✅ | `frobSq_cutFlatten`, `norm_cutFlatten`, `cutFlatten_add`, `cutFlatten_sub` |
| 4) 把 `rank_bound_generalCut` 包装成 `ATGTensor` 值层的 Theorem 2.1（明确 `SharedFamily` 假设） | ✅ | `rank_bound_generalCut_tensor`, `rank_bound_generalCut_tensor_error` |

---

## 4. 边界与没有做的事项

1. **值层桥接，不含张量运算层的等式**：`sharedY` 按 `∏_ν D_{supp ν}(dim ν)` 的**乘积基坐标公式**定义（`sharedY_eq_prod` 说明它是单指标 0/1 因子之积），没有进一步用 `ATGTensor.tensorPower`/`directCopies`/`restrict` 等运算把 `sharedY` 证明成某个 `tensorPower` 或 `restrict` 表达式（任务未要求；`D_I(d)` 本身也未在 `ATGTensor.lean` 中定义）。
2. **`LowError` 未用到**：定理 2.1 的假设只有 `2^{-b}ℤ`（低精度分母）、`2^qℤ`（divisible error）与 `FrobeniusErrorLE`。`hG` 的固定尺度条件与 `HigherCost.ATG.HighError 1 q G` 的等价性由 `highError_one_iff` 证明；`hZ` 的 `2^{-b}ℤ` 条件是矩阵层 `rank_bound_generalCut` 所需的逐项形式。
3. **`fullEquiv`/`frobSq_cutFlatten`/`norm_cutFlatten` 需要 `hdisj`**（`Disjoint S1 S2`）与 `hcover`；`cutFlatten_sharedY` 只需要 `hcover`。`rank_bound_generalCut_tensor` 的假设同时给出 `hdisj` 与 `hcover`，符合割的定义。
4. **按任务约束没有改主 lean 文件/ `lakefile.toml`**：`TensorBridge.lean` 未加入 `higher-cost/lean`。若 lead 要并入，把 §6 原样存为 `higher-cost/lean/ATGTensorBridge.lean`，在 `lakefile.toml` 的 `defaultTargets` 与 `[[lean_lib]]` 加入 `ATGTensorBridge` 即可（它只 `import Mathlib`、`import ATGTensor`、`import ATGGeneralCut`，三者均已在主库中）。

---

## 5. 编译与公理检查记录（证据）

- 环境：Lean 4.36.0（`C:\Users\李\AppData\Local\lean\4.36.0\bin\lean.exe`），Mathlib v4.36.0（`C:\Users\李\Documents\deepseek-harness\default-workspace\lean\mathlib4`）。
- 临时编译目录：`%TEMP%\atg_tensor_bridge`（不属于交付物）。其中放入当前主库的 `ATGGeneralCut.lean`、`ATGTensor.lean` 原样文件（以及由当前主库 `ATGRankBound.lean`/`ATGDivisibility.lean`/`ATGAssembly.lean`/`ATGGeneralY.lean` 编出的 `.olean`），先编出 `ATGGeneralCut.olean`（exit 0）与 `ATGTensor.olean`（exit 0），再把 §6 代码原样存为 `TensorBridge.lean`。
- 复现命令（PowerShell，`$tmp` 为临时目录、`$m` 为 Mathlib 根目录）：

```powershell
$paths = @($tmp, "$m\.lake\build\lib\lean")
Get-ChildItem "$m\.lake\packages" -Directory | ForEach-Object {
  $p = Join-Path $_.FullName '.lake\build\lib\lean'
  if (Test-Path $p) { $paths += $p }
}
$env:LEAN_PATH = ($paths -join ';')
Push-Location $tmp
# 先确保当前主库模块的 olean 存在（已有可跳过）
lean -o ATGGeneralCut.olean ATGGeneralCut.lean   # exit 0
lean -o ATGTensor.olean ATGTensor.lean             # exit 0
lean TensorBridge.lean                              # exit 0，stdout/stderr 均为空
lean -o TensorBridge.olean TensorBridge.lean        # exit 0，stdout/stderr 均为空
Pop-Location
```

- 结果（2026-12-23）：
  - `lean TensorBridge.lean`：**exit 0，输出为空（无 error、无 warning）**；文件 **293 行**。
  - `Select-String -Pattern '\b(sorry|axiom|admit|native_decide)\b' TensorBridge.lean`：**0 条匹配**。
  - 从本报告 §6 原样抽取代码块存为新的 `TensorBridge.lean` 重新编译：**exit 0，输出为空**；随后 `import TensorBridge` 的 `Axioms.lean` 检查通过。
  - 公理检查（对全部 17 个声明逐条 `#print axioms`，包括 `sharedY`、`cutFlatten`、`fullEquiv`、`cutFlatten_sharedY`、`frobSq_cutFlatten`、`norm_cutFlatten`、`rank_bound_generalCut_tensor`、`rank_bound_generalCut_tensor_error`、`isDyadicTensor_sharedY`、`highError_one_iff` 等）：**全部只依赖** `[propext, Classical.choice, Quot.sound]`，无自定义 axiom，也无 `Lean.ofReduceBool` / `sorryAx`。
- 工作区改动：只新增 `higher-cost/atg-team/tensor-bridge-attempt.md`（本文件）；`git status --short` 仅此一项，未改任何主 lean 文件或 `lakefile.toml`。

---

## 6. 完整可编译 Lean 代码（`TensorBridge.lean`，293 行，原样取自实际编译的文件）

```lean
import Mathlib
import ATGTensor
import ATGGeneralCut

/-!
# Bridge between `ATGTensor.Tensor` and the matrix-level general-cut theorem

Companion Lean source for task-46: see `higher-cost/atg-team/tensor-bridge-attempt.md`.
For a shared-index family `F : SharedFamily X ι` we define the product tensor
`sharedY F : Tensor (fun x => Loc F x)` in the product basis, flatten a tensor
across an arbitrary cut `S1 | S2`, prove that flattening commutes with the
tensor definition (`cutFlatten_sharedY`), relate Frobenius norms
(`frobSq_cutFlatten`, `norm_cutFlatten`), and package the matrix-level
`rank_bound_generalCut` as a tensor-level Theorem 2.1 statement.
-/

open Matrix
open Classical
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ATG.TensorBridge

open ATG.GeneralCut
open ATG.GeneralY
open ATG.RankBound

section Bridge

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
variable (F : SharedFamily X ι) {S1 S2 : Finset X}

/-! ## 1. The shared-index product tensor -/

/-- Indicator of one shared index `ν`: it contributes `1` iff all coordinates
of `ν` over its support `supp ν` agree. (This is `D_{supp ν}(dim ν)` evaluated
in the product basis.) -/
noncomputable def sharedIndexFactor (ν : ι) (α : (x : X) → Loc F x) : ℚ :=
  if (∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν), α x ⟨ν, hx⟩ = j) then 1 else 0

/-- The shared-index product tensor `Y = ∏_ν D_{supp ν}(dim ν)` on the finite
site set `X`, in the product basis: its `0/1` entry is `1` iff, for every
index `ν`, all coordinates of `ν` over `supp ν` agree. -/
noncomputable def sharedY : HigherCost.ATG.Tensor (fun x : X => Loc F x) :=
  fun α => if (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
      α x ⟨ν, hx⟩ = j) then (1 : ℚ) else 0

lemma sharedY_apply (α : (x : X) → Loc F x) :
    sharedY F α = if (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
      α x ⟨ν, hx⟩ = j) then (1 : ℚ) else 0 := rfl

/-- `sharedY F` is the product of the individual shared-index indicators. -/
lemma sharedY_eq_prod (α : (x : X) → Loc F x) :
    sharedY F α = ∏ ν : ι, sharedIndexFactor F ν α := by
  classical
  unfold sharedY sharedIndexFactor
  by_cases h : (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν), α x ⟨ν, hx⟩ = j)
  · have hval : ∀ ν : ι, (if (∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
        α x ⟨ν, hx⟩ = j) then (1 : ℚ) else 0) = 1 := by
      intro ν
      rw [ite_eq_left (h ν)]
    rw [ite_eq_left h]
    rw [Finset.prod_congr rfl (fun ν _ => hval ν)]
    simp
  · have hnot : ∃ ν : ι, ¬ (∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
        α x ⟨ν, hx⟩ = j) := by
      by_contra h'
      push Not at h'
      exact h h'
    obtain ⟨ν, hν⟩ := hnot
    rw [ite_eq_right h]
    exact (Finset.prod_eq_zero (Finset.mem_univ ν) (ite_eq_right hν)).symm

lemma sharedY_eq_zero_or_one (α : (x : X) → Loc F x) :
    sharedY F α = 0 ∨ sharedY F α = 1 := by
  unfold sharedY
  split_ifs <;> simp

/-! ## 2. Flattening a tensor across a cut -/

/-- Combine a row assignment on `S1` and a column assignment on `S2` into a full
assignment on `X` (using `S1 ∪ S2 = univ` to read `S2`-coordinates). -/
noncomputable def combine (hcover : S1 ∪ S2 = Finset.univ)
    (ρ : RowIdx F S1) (κ : ColIdx F S2) : (x : X) → Loc F x :=
  fun x => if hx : x ∈ S1 then ρ ⟨x, hx⟩
    else κ ⟨x, mem_S2_of_not_mem_S1 hcover hx⟩

/-- Flatten a rational tensor on `(x : X) → Loc F x` across the cut `S1 | S2`:
the `(ρ, κ)`-entry is the tensor value at the combined assignment. -/
noncomputable def cutFlatten (hcover : S1 ∪ S2 = Finset.univ)
    (T : HigherCost.ATG.Tensor (fun x : X => Loc F x)) :
    Matrix (RowIdx F S1) (ColIdx F S2) ℝ :=
  fun ρ κ => ((T (combine F hcover ρ κ) : ℚ) : ℝ)

/-- The full assignment space is equivalent to pairs `(row assignment, column
assignment)` when `S1` and `S2` are disjoint and cover `X`. -/
noncomputable def fullEquiv (hdisj : Disjoint S1 S2) (hcover : S1 ∪ S2 = Finset.univ) :
    ((x : X) → Loc F x) ≃ RowIdx F S1 × ColIdx F S2 where
  toFun α := (fun x => α x.1, fun x => α x.1)
  invFun p := combine F hcover p.1 p.2
  left_inv α := by
    funext x
    by_cases hx : x ∈ S1 <;> simp [combine, hx]
  right_inv p := by
    rcases p with ⟨ρ, κ⟩
    apply Prod.ext
    · funext x
      simp [combine, x.2]
    · funext x
      have hxnot : x.1 ∉ S1 := not_mem_S1_of_mem_S2 hdisj x.2
      simp [combine, hxnot]

/-- Flattening the shared-index product tensor gives the matrix-level
`cutFlattening`. -/
theorem cutFlatten_sharedY (hcover : S1 ∪ S2 = Finset.univ) :
    cutFlatten F hcover (sharedY F) = cutFlattening F hcover := by
  ext ρ κ
  have hiff : (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
        combine F hcover ρ κ x ⟨ν, hx⟩ = j) ↔
      (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
        cutValue F hcover ρ κ ν x hx = j) := by
    constructor
    · intro H ν
      obtain ⟨j, hj⟩ := H ν
      refine ⟨j, fun x hx => ?_⟩
      have h := hj x hx
      rw [← h]
      by_cases hxS : x ∈ S1 <;> simp [cutValue, combine, hxS]
    · intro H ν
      obtain ⟨j, hj⟩ := H ν
      refine ⟨j, fun x hx => ?_⟩
      have h := hj x hx
      rw [← h]
      by_cases hxS : x ∈ S1 <;> simp [cutValue, combine, hxS]
  simp only [cutFlatten, sharedY]
  rw [cutFlattening_apply]
  simp only [hiff]
  by_cases hP : (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
      cutValue F hcover ρ κ ν x hx = j)
  · simp [hP]
  · simp [hP]

/-! ## 3. Frobenius norm and linearity of `cutFlatten` -/

lemma cutFlatten_add (hcover : S1 ∪ S2 = Finset.univ)
    (T U : HigherCost.ATG.Tensor (fun x : X => Loc F x)) :
    cutFlatten F hcover (T + U) = cutFlatten F hcover T + cutFlatten F hcover U := by
  ext ρ κ
  simp [cutFlatten]

lemma cutFlatten_sub (hcover : S1 ∪ S2 = Finset.univ)
    (T U : HigherCost.ATG.Tensor (fun x : X => Loc F x)) :
    cutFlatten F hcover (T - U) = cutFlatten F hcover T - cutFlatten F hcover U := by
  ext ρ κ
  simp [cutFlatten]

/-- Squared Frobenius norms agree: the matrix Frobenius square of the flattening
of `T` equals the tensor Frobenius square of `T` (cast from `ℚ` to `ℝ`). -/
theorem frobSq_cutFlatten (hdisj : Disjoint S1 S2) (hcover : S1 ∪ S2 = Finset.univ)
    (T : HigherCost.ATG.Tensor (fun x : X => Loc F x)) :
    frobSq (cutFlatten F hcover T) = ((HigherCost.ATG.frobeniusNormSq T : ℚ) : ℝ) := by
  classical
  have h1 : frobSq (cutFlatten F hcover T) =
      ∑ p : RowIdx F S1 × ColIdx F S2,
        ((T ((fullEquiv F hdisj hcover).symm p) : ℚ) : ℝ) ^ 2 := by
    unfold frobSq
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun ρ _ => Finset.sum_congr rfl (fun κ _ => ?_))
    simp [cutFlatten, fullEquiv]
  have h2 : (∑ p : RowIdx F S1 × ColIdx F S2,
        ((T ((fullEquiv F hdisj hcover).symm p) : ℚ) : ℝ) ^ 2) =
      ∑ α : (x : X) → Loc F x, ((T α : ℚ) : ℝ) ^ 2 :=
    Fintype.sum_equiv (fullEquiv F hdisj hcover).symm
      (fun p => ((T ((fullEquiv F hdisj hcover).symm p) : ℚ) : ℝ) ^ 2)
      (fun α => ((T α : ℚ) : ℝ) ^ 2) (fun _ => rfl)
  have h3 : (∑ α : (x : X) → Loc F x, ((T α : ℚ) : ℝ) ^ 2) =
      ((∑ α : (x : X) → Loc F x, (T α) ^ 2 : ℚ) : ℝ) := by
    push_cast
    rfl
  rw [h1, h2, h3]
  rfl

/-- Frobenius norms agree between a tensor and its cut flattening. -/
theorem norm_cutFlatten (hdisj : Disjoint S1 S2) (hcover : S1 ∪ S2 = Finset.univ)
    (T : HigherCost.ATG.Tensor (fun x : X => Loc F x)) :
    Real.sqrt (frobSq (cutFlatten F hcover T)) = HigherCost.ATG.frobeniusNorm T := by
  rw [frobSq_cutFlatten F hdisj hcover T]
  rfl

/-! ## 4. Tensor-level Theorem 2.1 for arbitrary cuts -/

/-- **ATG Theorem 2.1 (p.6) at the `ATGTensor.Tensor` level for arbitrary
cuts.**  Let `F` be a shared-index family on a finite site set `X`, and let
`S1 ⊔ S2 = X` be a cut.  Suppose the rational tensors `Y, Z, G, E` on the
product basis satisfy `Y = sharedY F`, `Y = Z + G + E`,
`‖E‖_F ≤ ε‖Y‖_F` (`FrobeniusErrorLE E ε Y`), `Z ∈ 2^{-b}ℤ`, `G ∈ 2^qℤ`
entrywise.  Then the rank of the cut flattening of `Z` satisfies the Theorem
2.1 bound with `r = ∏_{ν crossing} d_ν`. -/
theorem rank_bound_generalCut_tensor (hdisj : Disjoint S1 S2) (hcover : S1 ∪ S2 = Finset.univ)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Y Z G E : HigherCost.ATG.Tensor (fun x : X => Loc F x)}
    (hY : Y = sharedY F)
    (hEq : Y = Z + G + E)
    (hErr : HigherCost.ATG.FrobeniusErrorLE E ε Y)
    (hZ : ∀ α, ∃ k : ℤ, Z α = (k : ℚ) / (2 : ℚ) ^ b)
    (hG : ∀ α, ∃ k : ℤ, G α = (k : ℚ) * (2 : ℚ) ^ q) :
    (1 - ε ^ 2) * ((∏ ν : CrossIdx F S1 S2, F.dim ν.1 : ℕ) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank (cutFlatten F hcover Z) : ℝ) := by
  classical
  let Zmat : Matrix (RowIdx F S1) (ColIdx F S2) ℝ := cutFlatten F hcover Z
  let Gmat : Matrix (RowIdx F S1) (ColIdx F S2) ℝ := cutFlatten F hcover G
  have hZmat : ∀ i j, ∃ k : ℤ, Zmat i j = (k : ℝ) / (2 : ℝ) ^ b := by
    intro i j
    obtain ⟨k, hk⟩ := hZ (combine F hcover i j)
    refine ⟨k, ?_⟩
    simp only [Zmat, cutFlatten, hk]
    push_cast
    rfl
  have hGmat : ∀ i j, ∃ k : ℤ, Gmat i j = (k : ℝ) * (2 : ℝ) ^ q := by
    intro i j
    obtain ⟨k, hk⟩ := hG (combine F hcover i j)
    refine ⟨k, ?_⟩
    simp only [Gmat, cutFlatten, hk]
    push_cast
    rfl
  have hEeq : cutFlattening F hcover - (Zmat + Gmat) = cutFlatten F hcover E := by
    have hYmat : cutFlatten F hcover Y = cutFlattening F hcover := by
      rw [hY]
      exact cutFlatten_sharedY F hcover
    rw [← hYmat, hEq, cutFlatten_add, cutFlatten_add]
    simp only [Zmat, Gmat]
    abel
  have hErr' : Real.sqrt (frobSq (cutFlattening F hcover - (Zmat + Gmat))) ≤
      ε * Real.sqrt (frobSq (cutFlattening F hcover)) := by
    rw [hEeq, norm_cutFlatten F hdisj hcover E]
    have hYsymm : cutFlattening F hcover = cutFlatten F hcover Y := by
      rw [hY]
      exact (cutFlatten_sharedY F hcover).symm
    rw [hYsymm]
    rw [norm_cutFlatten F hdisj hcover Y]
    exact hErr
  have hmain := rank_bound_generalCut_prod F hdisj hcover hq hε0 hε1 hZmat hGmat hErr'
  simpa [Zmat] using hmain

/-- Tensor-level Theorem 2.1 in the `Y = Z + G + (Y - (Z+G))` form: the error
hypothesis is stated directly as `FrobeniusErrorLE (sharedY F - (Z + G)) ε (sharedY F)`. -/
theorem rank_bound_generalCut_tensor_error (hdisj : Disjoint S1 S2)
    (hcover : S1 ∪ S2 = Finset.univ)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : HigherCost.ATG.Tensor (fun x : X => Loc F x)}
    (hErr : HigherCost.ATG.FrobeniusErrorLE (sharedY F - (Z + G)) ε (sharedY F))
    (hZ : ∀ α, ∃ k : ℤ, Z α = (k : ℚ) / (2 : ℚ) ^ b)
    (hG : ∀ α, ∃ k : ℤ, G α = (k : ℚ) * (2 : ℚ) ^ q) :
    (1 - ε ^ 2) * ((∏ ν : CrossIdx F S1 S2, F.dim ν.1 : ℕ) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank (cutFlatten F hcover Z) : ℝ) := by
  classical
  apply rank_bound_generalCut_tensor F hdisj hcover hq hε0 hε1
    (Y := sharedY F) (E := sharedY F - (Z + G)) rfl ?_ hErr hZ hG
  funext α
  change sharedY F α = Z α + G α + (sharedY F α - (Z α + G α))
  ring

/-! ## 5. Small compatibility lemmas with the `ATGTensor` definitions -/

/-- `sharedY F` is a dyadic tensor (its entries are `0` or `1`). -/
lemma isDyadicTensor_sharedY : HigherCost.ATG.IsDyadicTensor (sharedY F) := by
  intro α
  rcases sharedY_eq_zero_or_one F α with h | h
  · rw [h]
    exact ⟨0, 0, by norm_num⟩
  · rw [h]
    exact ⟨1, 0, by norm_num⟩

/-- The fixed-scale condition `G ∈ 2^q ℤ` is `ATGTensor.HighError 1 q`. -/
lemma highError_one_iff (q : ℕ) (G : HigherCost.ATG.Tensor (fun x : X => Loc F x)) :
    HigherCost.ATG.HighError 1 q G ↔
      ∀ α, ∃ k : ℤ, G α = (k : ℚ) * (2 : ℚ) ^ q := by
  constructor
  · intro h α
    obtain ⟨k, hk⟩ := h α
    exact ⟨k, by simpa using hk⟩
  · intro h α
    obtain ⟨k, hk⟩ := h α
    exact ⟨k, by simpa using hk⟩

end Bridge

end ATG.TensorBridge
```
