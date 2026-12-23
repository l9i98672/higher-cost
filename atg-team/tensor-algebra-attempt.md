# ATG 共享指标乘积的代数表达：`D_I(d)`、`tensorProduct` 与 `tensorPower`/`directCopies`/`restrict` 连接

- 任务板：`task-47`（owner：`atg-general-y`）
- 日期：2026-12-23
- 输入（只读）：`higher-cost/lean/ATGTensor.lean`、`higher-cost/lean/ATGTensorBridge.lean`（主库，提交 `4f9ce9d`）、`higher-cost/lean/ATGGeneralCut.lean`、`higher-cost/atg-team/tensor-bridge-attempt.md`、`higher-cost/atg-team/general-cut-attempt.md`。
- **一句话结论**：**task-47 的目标全部完成并编译通过**：在 `namespace ATG.TensorAlgebra` 中定义了共享指标因子 `D_I(d)`（Lean 名 `sharedD`，0/1 乘积基张量）和有限张量积 `tensorProduct`，证明了 `sharedY F = tensorProduct (fun ν => sharedD (supp ν) (dim ν))`（经基重排 `reshuffle`，即 `sharedY_eq_tensorProduct`），并给出 `tensorProduct` 的基础性质（0/1 乘积公式、Frobenius 平方与范数乘性），以及它与现有 `ATGTensor` 运算的连接：`tensorPower_eq_tensorProduct`、`directSum` + `directCopies_eq_directSum`、`restrict_id`、`restrict_mul`、`kronPower` + `tensorPower_restrict`。全部 Lean 代码**无 `sorry`、无 `axiom`、无 `admit`、无 `native_decide`**，Lean 4.36.0 + Mathlib v4.36.0 下 `lean TensorAlgebra.lean` 退出码 0、输出为空（324 行）。工作区内**只新增本报告文件**；未改动任何主 lean 文件或 `lakefile.toml`。

---

## 1. 定义与结果（`namespace ATG.TensorAlgebra`，324 行，完整代码见 §5）

代码只 `import Mathlib`、`import ATGTensor`、`import ATGTensorBridge`；`open HigherCost.ATG`、`open ATG.TensorBridge`、`open ATG.GeneralCut`、`open Classical`。

| # | Lean 名称 | 陈述（简写） | 类别 |
|---|---|---|---|
| 1 | `IndexBasis (I : Finset X) (d : ℕ) (x : X)` | `(x ∈ I) → Fin d`：单个共享指标在位点 `x` 贡献的局部基（`x∈I` 时为 `Fin d`，否则为单点空乘积） | 定义 |
| 2 | `sharedD (I : Finset X) (d : ℕ) : Tensor (fun x => IndexBasis I d x)` | `fun β => if ∃ j : Fin d, ∀ x (hx : x ∈ I), β x hx = j then 1 else 0`，即 **`D_I(d)`** 的乘积基 0/1 张量 | 定义 |
| 3 | `sharedD_apply`, `sharedD_eq_zero_or_one`, `isDyadicTensor_sharedD` | 定义展开；取值 `0` 或 `1`；是 dyadic tensor | 基础性质 |
| 4 | `tensorProduct (T : ∀ ν : κ, Tensor (B ν)) : Tensor (fun x => (ν : κ) → B ν x)` | `fun α => ∏ ν, T ν (fun x => α x ν)`，有限族张量积（允许各因子局部基不同） | 定义 |
| 5 | `tensorProduct_apply` | `tensorProduct T α = ∏ ν, T ν (fun x => α x ν)` | 基础性质 |
| 6 | `tensorProduct_ite` | 若每个因子是谓词 `P ν` 的 0/1 指示子，则 `tensorProduct` 是 `∀ ν, P ν (fun x => α x ν)` 的 0/1 指示子 | 基础性质 |
| 7 | `tensorProduct_eq_zero_or_one` | `0/1` 值张量的张量积仍只取 `0` 或 `1` | 基础性质 |
| 8 | `frobeniusNormSq_tensorProduct` | `frobeniusNormSq (tensorProduct T) = ∏ ν, frobeniusNormSq (T ν)` | Frobenius 乘性 |
| 9 | `frobeniusNorm_tensorProduct` | `frobeniusNorm (tensorProduct T) = ∏ ν, frobeniusNorm (T ν)` | Frobenius 乘性 |
| 10 | `tensorPower_eq_tensorProduct` | `tensorPower T n = tensorProduct (fun _ : Fin n => T)`（`rfl`） | 连接 `tensorPower` |
| 11 | `reshuffle F` | `((x : X) → Loc F x) ≃ ((x : X) → (ν : ι) → IndexBasis (F.supp ν) (F.dim ν) x)`，`toFun α x ν hx := α x ⟨ν, hx⟩` | 基重排 |
| 12 | `sharedYProduct F` | `fun α => tensorProduct (fun ν : ι => sharedD (F.supp ν) (F.dim ν)) (reshuffle F α)` | 定义 |
| 13 | `sharedY_eq_tensorProduct` | **`sharedY F = sharedYProduct F`**，即 `sharedY F α = tensorProduct (fun ν => sharedD (F.supp ν) (F.dim ν)) (reshuffle F α)` | **主结果** |
| 14 | `sharedY_eq_tensorProduct_apply` | 上式逐点形式 | 主结果（逐点） |
| 15 | `sharedD_factor_eq_sharedIndexFactor` | `sharedD (F.supp ν) (F.dim ν) (fun x hx => α x ⟨ν, hx⟩) = sharedIndexFactor F ν α`（`rfl`）：`sharedD` 的因子就是 `TensorBridge` 的单指标因子 | 一致性 |
| 16 | `directSum (T : κ → Tensor B)` | `Tensor (fun i => κ × B i)`：对角直和（所有位点 copy 指标相同 `c` 时取 `T c`，否则 0） | 定义 |
| 17 | `directCopies_eq_directSum` | `directCopies k T = directSum (fun _ : Fin k => T)` | 连接 `directCopies` |
| 18 | `restrict_id` | `restrict (fun i => 1) T = T` | `restrict` 性质 |
| 19 | `restrict_mul` | `restrict Bm (restrict A T) = restrict (fun i => Bm i * A i) T` | `restrict` 性质 |
| 20 | `kronPower A n` | `fun i t s => ∏ j : Fin n, A i (t j) (s j)`：局部矩阵的逐点 Kronecker 幂 | 定义 |
| 21 | `tensorPower_restrict` | `tensorPower (restrict A T) n = restrict (fun i => kronPower A n i) (tensorPower T n)` | `tensorPower` ↔ `restrict` |

### 1.1 关键陈述原文

```lean
noncomputable def sharedD (I : Finset X) (d : ℕ) :
    Tensor (fun x : X => IndexBasis I d x) :=
  fun β => if (∃ j : Fin d, ∀ x (hx : x ∈ I), β x hx = j) then (1 : ℚ) else 0

noncomputable def tensorProduct {κ : Type*} [Fintype κ] {B : κ → X → Type*}
    (T : ∀ ν, Tensor (B ν)) :
    Tensor (fun x => (ν : κ) → B ν x) :=
  fun α => ∏ ν, T ν (fun x => α x ν)

theorem sharedY_eq_tensorProduct (F : SharedFamily X ι) :
    sharedY F = sharedYProduct F

theorem sharedY_eq_tensorProduct_apply (F : SharedFamily X ι) (α : (x : X) → Loc F x) :
    sharedY F α =
      tensorProduct (fun ν : ι => sharedD (F.supp ν) (F.dim ν)) (reshuffle F α)

theorem frobeniusNormSq_tensorProduct {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : κ → X → Type*} [∀ ν x, Fintype (B ν x)] [∀ ν x, DecidableEq (B ν x)]
    (T : ∀ ν, Tensor (B ν)) :
    frobeniusNormSq (tensorProduct T) = ∏ ν, frobeniusNormSq (T ν)

theorem tensorPower_restrict {Idx Idx' : ι → Type w}
    [∀ i, Fintype (Idx i)] [∀ i, DecidableEq (Idx i)]
    [∀ i, Fintype (Idx' i)] [∀ i, DecidableEq (Idx' i)]
    (A : ∀ i, Matrix (Idx' i) (Idx i) ℚ) (T : Tensor Idx) (n : ℕ) :
    tensorPower (restrict A T) n =
      restrict (fun i => kronPower A n i) (tensorPower T n)
```

---

## 2. 证明要点

1. **`sharedD` 就是 `D_I(d)`**：在位点 `x ∈ I` 有一个 `Fin d` 坐标，`x ∉ I` 的局部基是单点集（空乘积 `Unit`）；条目 `1` 当且仅当存在 `j` 使所有 `x ∈ I` 的坐标都等于 `j`，即 `D_I(d) = ∑_{j<d} ⊗_{x∈I} e_j` 在乘积基下的读数。`sharedD_eq_zero_or_one` 直接由 `if` 取两个分支得到；`isDyadicTensor_sharedD` 说明 0、1 都是 dyadic。
2. **`tensorProduct_ite`**：`∏ ν, (if P ν ... then 1 else 0)` 若所有谓词成立则每项为 1、乘积为 1；若某个 `ν₀` 失败，该因子为 0、乘积为 0（`Finset.prod_eq_zero`）。`tensorProduct_eq_zero_or_one` 同理按“有零因子/全为 1”分类。
3. **Frobenius 乘性**：`frobeniusNormSq (tensorProduct T) = ∑ α, (∏ ν, T ν (α_ν))^2`。用 `Equiv.piComm` 把 `α : (x : X) → (ν : κ) → B ν x` 重排为 `β : (ν : κ) → (x : X) → B ν x`，并用 `Finset.prod_pow` 把平方放进乘积；再用 `Fintype.prod_sum` 把 `∏ ν, ∑ β, (T ν β)^2` 展开为 `∑ β, ∏ ν, (T ν (β ν))^2`。`frobeniusNorm_tensorProduct` 对两边开方：先把有理数乘积的强制转换推进到各因子（`push_cast`），再用 `Real.sqrt_prod`（因子非负由 `frobeniusNormSq_nonneg` 给出）。
4. **`sharedY F = tensorProduct (D_{supp ν})`**：`TensorBridge.sharedY_eq_prod` 已证 `sharedY F α = ∏ ν, sharedIndexFactor F ν α`。在 `reshuffle F α` 下，第 `ν` 个因子 `sharedD (supp ν) (dim ν) (fun x hx => α x ⟨ν, hx⟩)` 与 `sharedIndexFactor F ν α` 按定义相同（`sharedD_factor_eq_sharedIndexFactor`，`rfl`）。因此逐项比较即得 `sharedY_eq_tensorProduct`。`reshuffle` 的逆把 `(ν : ι) → (hx : x ∈ supp ν) → Fin (dim ν)` 收回到对子类型 `{ν // x ∈ supp ν}` 的函数；两侧的 `left_inv`/`right_inv` 均按 `rfl` 成立。
5. **`tensorPower`**：`tensorPower T n` 与 `tensorProduct (fun _ : Fin n => T)` 的定义体逐字相同（都是 `fun x => ∏ j : Fin n, X (fun i => x i j)`），故为 `rfl`。
6. **`directCopies`**：`directCopies k T` 的公式是“所有位点共用 copy 指标 `c` 时取 `T`，否则 0”。定义通用对角直和 `directSum (T : κ → Tensor B)`（`if h : ∃ c, ∀ i, (x i).1 = c then T (choose h) ... else 0`），取常值族 `fun _ : Fin k => T` 时 `T (choose h)` beta 化为 `T`，两分支分别由 `simp` 化简，得 `directCopies_eq_directSum`。
7. **`restrict_id`**：对 `t : (i) → Idx i`，只有 `s = t` 的项存活（`1` 的矩阵元是 Kronecker delta，`Finset.sum_eq_single t`），其值为 `(∏ i, 1) * T t = T t`。
8. **`restrict_mul`**：展开定义后先对每个 `s` 用 `Finset.mul_sum` 把外层乘积乘进内层和，再交换两重和（`Finset.sum_comm`），把 `T t` 提出并用 `Finset.sum_mul`；每个位点上用 `Finset.prod_mul_distrib` 合并 `Bm i * A i`；最后用 `Fintype.prod_sum`（方向 `.symm`）把 `∏ i, ∑ k, Bm i (u i) k * A i k (t i)` 写回 `∑ s, ∏ i, Bm i (u i) (s i) * A i (s i) (t i)`，而 `Matrix.mul_apply` 与其定义一致（尾步 `rfl`）。
9. **`tensorPower_restrict`**：展开后左边是 `∏ j, ∑ s, (∏ i, A i (t i j) (s i)) * T s`。用 `Fintype.prod_sum` 把 `∏_{j : Fin n}` 的和写成对 `S : (j : Fin n) → (i : ι) → Idx i` 的和；再用 `Equiv.piComm` 把 `S` 重排为 `S' : (i : ι) → Fin n → Idx i`；对每个 `S` 用 `Finset.prod_mul_distrib` 分开 `A` 的乘积与 `T` 的乘积，用 `Finset.prod_comm` 交换 `∏ j ∏ i` 为 `∏ i ∏ j`。右边正好是 `restrict (fun i => kronPower A n i) (tensorPower T n)` 展开后的形式。

---

## 3. 做到了哪里、还缺什么（精确边界）

**已完成（相对 `tensor-bridge-attempt.md` 的剩余代数缺口）**：

- 显式定义了 `D_I(d)`（`sharedD`），并给出一般有限族张量积 `tensorProduct` 与乘法/0-1/Frobenius 基础性质；
- 证 `sharedY F` 是各指标因子 `sharedD (F.supp ν) (F.dim ν)` 的张量积（`sharedY_eq_tensorProduct`），完成 `ATGTensor` 值层 `sharedY` 定义与共享指标乘积公式的代数连接；
- 将 `tensorPower`、`directCopies`、`restrict` 三者与上述结构连接：
  - `tensorPower T n = tensorProduct (fun _ : Fin n => T)`（同因子重复的张量积特例）；
  - `directCopies k T = directSum (fun _ : Fin k => T)`（对角直和，不是张量积）；
  - `restrict` 的恒等、复合（矩阵乘法）及与 `tensorPower` 的交换律（`tensorPower_restrict`，局部矩阵取 `kronPower`）。

**没有做 / 精确边界**：

1. **没有把 `sharedY F` 写成有限个 `tensorPower` / `directCopies` / `restrict` 的复合表达式**。原因是它们语义不同：`tensorPower T n` 只能把**同一个**张量 `T` 复制 `n` 次到同一组位点上，而 `sharedY F = ∏_ν D_{supp ν}(dim ν)` 的各因子有**不同支撑 `supp ν`、不同维数 `dim ν`、不同局部基**；`directCopies` 是对角副本（共享 copy 指标并对角选取），不是张量积；`restrict` 是位点线性变换，不能改变“哪些指标在哪些位点出现”的组合结构。正确的统一运算就是 `tensorProduct`（允许 `T : ∀ ν, Tensor (B ν)` 的依赖族与乘积局部基）；`tensorPower`、`directCopies` 分别在“常值族/对角副本”下是它的特例与对偶（直和）运算，`restrict` 则与之满足交换律。这是代数结构上的真实限制，不是未完成的证明义务。
2. **没有把单个 `sharedD` 写成 `tensorPower` 或 `restrict` 的某个简单组合**：若 `|I| = k`，`D_I(d)` 形式上就是把同一个全 1 向量/`∑ e_j` 结构分摊到 `k` 个位点；`tensorPower` 会复制整个张量而不是只把一个标量因子放到多个位点。可通过额外的“单点张量 → 多站点张量”的抬升映射（需要先在 `I` 上选基点再由张量积抬升）表达，但这不是现有 `ATGTensor` API 的直接操作，且对 `sharedY F` 的代数表达不是必需。
3. **没有涉及 `tensorPower` 与 `directCopies`/`restrict` 之间的全部组合律**（例如 `directCopies` 与 `tensorPower` 的分配关系、`restrict` 与 `directCopies` 的交换），也没有涉及 `IsWitness`/`ModularLE` 层面的等式；这些超出 task-47 的范围。
4. **按任务约束没有改主 lean 文件 / `lakefile.toml`**：`TensorAlgebra.lean` 未加入 `higher-cost/lean`。并入时把 §5 原样存为 `higher-cost/lean/ATGTensorAlgebra.lean` 并在 `lakefile.toml` 的 `defaultTargets` 与 `[[lean_lib]]` 加入 `ATGTensorAlgebra` 即可（它只 `import Mathlib`、`import ATGTensor`、`import ATGTensorBridge`，两者均已在主库中）。

---

## 4. 编译与公理检查记录（证据）

- 环境：Lean 4.36.0（`C:\Users\李\AppData\Local\lean\4.36.0\bin\lean.exe`），Mathlib v4.36.0（`C:\Users\李\Documents\deepseek-harness\default-workspace\lean\mathlib4`）。
- 临时编译目录：`%TEMP%\atg_tensor_algebra`（不属于交付物）。其中放入当前主库的 `ATGTensorBridge.lean` 原样文件及由当前主库 `ATGRankBound.lean`/`ATGDivisibility.lean`/`ATGAssembly.lean`/`ATGGeneralY.lean`/`ATGGeneralCut.lean`/`ATGTensor.lean` 编出的 `.olean`，先编出 `ATGTensorBridge.olean`（exit 0），再把 §5 的代码原样存为 `TensorAlgebra.lean`。
- 复现命令（PowerShell，`$tmp` 为临时目录、`$m` 为 Mathlib 根目录）：

```powershell
$paths = @($tmp, "$m\.lake\build\lib\lean")
Get-ChildItem "$m\.lake\packages" -Directory | ForEach-Object {
  $p = Join-Path $_.FullName '.lake\build\lib\lean'
  if (Test-Path $p) { $paths += $p }
}
$env:LEAN_PATH = ($paths -join ';')
Push-Location $tmp
lean -o ATGTensorBridge.olean ATGTensorBridge.lean   # exit 0
lean TensorAlgebra.lean                               # exit 0，stdout/stderr 均为空
lean -o TensorAlgebra.olean TensorAlgebra.lean        # exit 0，stdout/stderr 均为空
Pop-Location
```

- 结果（2026-12-23）：
  - `lean TensorAlgebra.lean`：**exit 0，输出为空（无 error、无 warning）**；文件 **324 行**。
  - `Select-String -Pattern '\b(sorry|axiom|admit|native_decide)\b' TensorAlgebra.lean`：**0 条匹配**。
  - 从本报告 §5 原样抽取代码块存为新的 `TensorAlgebra.lean` 重新编译：**exit 0，输出为空**；随后 `import TensorAlgebra` 的 `Axioms.lean` 检查通过。
  - 公理检查（对全部 23 个声明逐条 `#print axioms`，包括 `sharedD`、`tensorProduct`、`frobeniusNormSq_tensorProduct`、`sharedY_eq_tensorProduct`、`tensorPower_eq_tensorProduct`、`directSum`、`directCopies_eq_directSum`、`restrict_id`、`restrict_mul`、`kronPower`、`tensorPower_restrict` 等）：**全部只依赖** `[propext, Classical.choice, Quot.sound]`，无自定义 axiom，也无 `Lean.ofReduceBool` / `sorryAx`。
- 工作区改动：只新增 `higher-cost/atg-team/tensor-algebra-attempt.md`（本文件）；`git status --short` 仅此一项，未改任何主 lean 文件或 `lakefile.toml`。

---

## 5. 完整可编译 Lean 代码（`TensorAlgebra.lean`，324 行，原样取自实际编译的文件）

```lean
import Mathlib
import ATGTensor
import ATGTensorBridge

/-!
# Tensor algebra for shared-index products (`ATGTensor` API)

Companion Lean source for task-47: see `higher-cost/atg-team/tensor-algebra-attempt.md`.
Defines the shared-index factor `D_I(d)` (`sharedD`), the finite tensor product
`tensorProduct`, the diagonal direct sum `directSum`, and proves that the
shared-index product tensor `sharedY F` is the tensor product of the factors
`sharedD (supp ν) (dim ν)`.  Also records basic relations with the existing
`ATGTensor` operations `tensorPower`, `directCopies` and `restrict`.
-/

open Classical
set_option linter.unusedSectionVars false

namespace ATG.TensorAlgebra

open HigherCost.ATG
open ATG.TensorBridge
open ATG.GeneralCut

/-! ## 1. The shared-index factor `D_I(d)` -/

section SingleIndex

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Local basis at a site `x` contributed by one shared index with support `I`
and dimension `d`: `Fin d` if `x ∈ I`, and a singleton type (the empty product)
otherwise. -/
abbrev IndexBasis (I : Finset X) (d : ℕ) (x : X) : Type :=
  (x ∈ I) → Fin d

/-- The shared-index factor `D_I(d)` on the finite site set `X`, in its product
basis: entry `1` iff the coordinates at all sites of `I` take the same value
`j : Fin d`, and `0` otherwise.  Sites outside `I` carry the singleton basis and
do not affect the value. -/
noncomputable def sharedD (I : Finset X) (d : ℕ) :
    Tensor (fun x : X => IndexBasis I d x) :=
  fun β => if (∃ j : Fin d, ∀ x (hx : x ∈ I), β x hx = j) then (1 : ℚ) else 0

lemma sharedD_apply (I : Finset X) (d : ℕ) (β : (x : X) → IndexBasis I d x) :
    sharedD I d β =
      if (∃ j : Fin d, ∀ x (hx : x ∈ I), β x hx = j) then (1 : ℚ) else 0 := rfl

lemma sharedD_eq_zero_or_one (I : Finset X) (d : ℕ) (β : (x : X) → IndexBasis I d x) :
    sharedD I d β = 0 ∨ sharedD I d β = 1 := by
  unfold sharedD
  split_ifs <;> simp

lemma isDyadicTensor_sharedD (I : Finset X) (d : ℕ) :
    IsDyadicTensor (sharedD (X := X) I d) := by
  intro β
  rcases sharedD_eq_zero_or_one I d β with h | h
  · rw [h]
    exact ⟨0, 0, by norm_num⟩
  · rw [h]
    exact ⟨1, 0, by norm_num⟩

end SingleIndex

/-! ## 2. Tensor product of a finite family of tensors -/

section TensorProduct

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Tensor product of a finite family of tensors on the same site set `X`,
with local bases `B ν x`, on the product local bases `fun x => (ν : κ) → B ν x`:
entry `∏ ν, T ν (fun x => α x ν)`. -/
noncomputable def tensorProduct {κ : Type*} [Fintype κ] {B : κ → X → Type*}
    (T : ∀ ν, Tensor (B ν)) :
    Tensor (fun x => (ν : κ) → B ν x) :=
  fun α => ∏ ν, T ν (fun x => α x ν)

@[simp] lemma tensorProduct_apply {κ : Type*} [Fintype κ] {B : κ → X → Type*}
    (T : ∀ ν, Tensor (B ν)) (α : (x : X) → (ν : κ) → B ν x) :
    tensorProduct T α = ∏ ν, T ν (fun x => α x ν) := rfl

/-- Tensor product of `0/1`-valued tensors is the `0/1` indicator of the
conjunction of the component predicates. -/
lemma tensorProduct_ite {κ : Type*} [Fintype κ] {B : κ → X → Type*}
    {P : ∀ ν, ((x : X) → B ν x) → Prop}
    (α : (x : X) → (ν : κ) → B ν x) :
    tensorProduct (fun ν => fun β => if P ν β then (1 : ℚ) else 0) α =
      if (∀ ν, P ν (fun x => α x ν)) then (1 : ℚ) else 0 := by
  unfold tensorProduct
  by_cases h : ∀ ν, P ν (fun x => α x ν)
  · have h1 : (∏ ν, (if P ν (fun x => α x ν) then (1 : ℚ) else 0)) = 1 := by
      refine Finset.prod_eq_one (fun ν _ => ?_)
      rw [ite_eq_left (h ν)]
    rw [h1, ite_eq_left h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨ν0, hν0⟩ := h
    have h0 : (if P ν0 (fun x => α x ν0) then (1 : ℚ) else 0) = 0 := by
      rw [ite_eq_right hν0]
    have hprod : (∏ ν : κ, (if P ν (fun x => α x ν) then (1 : ℚ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ν0) h0
    exact hprod

lemma tensorProduct_eq_zero_or_one {κ : Type*} [Fintype κ] {B : κ → X → Type*}
    {T : ∀ ν, Tensor (B ν)} (hT : ∀ ν β, T ν β = 0 ∨ T ν β = 1)
    (α : (x : X) → (ν : κ) → B ν x) :
    tensorProduct T α = 0 ∨ tensorProduct T α = 1 := by
  unfold tensorProduct
  by_cases h0 : ∃ ν, T ν (fun x => α x ν) = 0
  · obtain ⟨ν0, hν0⟩ := h0
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ ν0) hν0)
  · push Not at h0
    refine Or.inr (Finset.prod_eq_one (fun ν _ => ?_))
    rcases hT ν (fun x => α x ν) with h | h
    · exact absurd h (h0 ν)
    · exact h

/-- The squared Frobenius norm of a tensor product is the product of the
squared Frobenius norms of its factors. -/
theorem frobeniusNormSq_tensorProduct {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : κ → X → Type*} [∀ ν x, Fintype (B ν x)] [∀ ν x, DecidableEq (B ν x)]
    (T : ∀ ν, Tensor (B ν)) :
    frobeniusNormSq (tensorProduct T) = ∏ ν, frobeniusNormSq (T ν) := by
  classical
  unfold frobeniusNormSq
  refine Eq.trans ?_ (Fintype.prod_sum
    (fun (ν : κ) (β : (x : X) → B ν x) => (T ν β) ^ 2)).symm
  refine Fintype.sum_equiv (Equiv.piComm (fun (x : X) (ν : κ) => B ν x)) _ _ (fun α => ?_)
  simp only [tensorProduct]
  rw [Finset.prod_pow]
  rfl

/-- The Frobenius norm of a tensor product is the product of the Frobenius
norms of its factors. -/
theorem frobeniusNorm_tensorProduct {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : κ → X → Type*} [∀ ν x, Fintype (B ν x)] [∀ ν x, DecidableEq (B ν x)]
    (T : ∀ ν, Tensor (B ν)) :
    frobeniusNorm (tensorProduct T) = ∏ ν, frobeniusNorm (T ν) := by
  classical
  unfold frobeniusNorm
  rw [frobeniusNormSq_tensorProduct T]
  push_cast
  rw [Real.sqrt_prod _ (fun ν _ => by exact_mod_cast frobeniusNormSq_nonneg (T ν))]

/-- `tensorPower T n` is the `n`-fold tensor product of `T` with itself. -/
theorem tensorPower_eq_tensorProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Idx : ι → Type*} [∀ i, Fintype (Idx i)] [∀ i, DecidableEq (Idx i)]
    (T : Tensor Idx) (n : ℕ) :
    tensorPower T n = tensorProduct (fun _ : Fin n => T) := rfl

end TensorProduct

/-! ## 3. `sharedY F` as the tensor product of the factors `D_{supp ν}(dim ν)` -/

section SharedYProduct

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- Reindex the full product basis `(x : X) → Loc F x` by moving the index
`ν : ι` outermost: at each site `x`, a coordinate of `ν` exists only when
`x ∈ F.supp ν`. -/
def reshuffle (F : SharedFamily X ι) :
    ((x : X) → Loc F x) ≃
      ((x : X) → (ν : ι) → IndexBasis (F.supp ν) (F.dim ν) x) where
  toFun α x ν hx := α x ⟨ν, hx⟩
  invFun β x := fun ν => β x ν.1 ν.2
  left_inv α := by
    funext x ν
    rfl
  right_inv β := by
    funext x ν hx
    rfl

/-- The shared-index product tensor `∏_ν sharedD (supp ν) (dim ν)` in the local
bases `Loc F x` of the family `F`. -/
noncomputable def sharedYProduct (F : SharedFamily X ι) :
    Tensor (fun x : X => Loc F x) :=
  fun α => tensorProduct (fun ν : ι => sharedD (F.supp ν) (F.dim ν)) (reshuffle F α)

/-- **`sharedY F` is the tensor product of the shared-index factors.** -/
theorem sharedY_eq_tensorProduct (F : SharedFamily X ι) :
    sharedY F = sharedYProduct F := by
  funext α
  rw [sharedY_eq_prod F α]
  unfold sharedYProduct tensorProduct
  refine Finset.prod_congr rfl (fun ν _ => ?_)
  rfl

lemma sharedY_eq_tensorProduct_apply (F : SharedFamily X ι) (α : (x : X) → Loc F x) :
    sharedY F α =
      tensorProduct (fun ν : ι => sharedD (F.supp ν) (F.dim ν)) (reshuffle F α) :=
  congrFun (sharedY_eq_tensorProduct F) α

/-- The factors `sharedD (supp ν) (dim ν)` are directly the single-index
indicator factors of `sharedY`. -/
lemma sharedD_factor_eq_sharedIndexFactor (F : SharedFamily X ι) (ν : ι)
    (α : (x : X) → Loc F x) :
    sharedD (F.supp ν) (F.dim ν) (fun x hx => α x ⟨ν, hx⟩) =
      sharedIndexFactor F ν α := rfl

end SharedYProduct

/-! ## 4. Diagonal direct sum and `directCopies` -/

section DirectSum

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Diagonal direct sum of a finite family of tensors with the same local bases
`B`: the entry is `T c` on the diagonal copy `c` (when all sites carry the same
copy index) and `0` off the diagonal. -/
noncomputable def directSum {κ : Type*} [Fintype κ] {B : X → Type*}
    (T : κ → Tensor B) : Tensor (fun i => κ × B i) :=
  fun x => if h : ∃ c : κ, ∀ i, (x i).1 = c then
    T (Classical.choose h) (fun i => (x i).2) else 0

/-- `directCopies k T` is the diagonal direct sum of `k` copies of `T`. -/
theorem directCopies_eq_directSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Idx : ι → Type*} [∀ i, Fintype (Idx i)] [∀ i, DecidableEq (Idx i)]
    (k : ℕ) (T : Tensor Idx) :
    directCopies k T = directSum (fun _ : Fin k => T) := by
  funext x
  by_cases h : ∃ c : Fin k, ∀ i, (x i).1 = c
  · simp [directCopies, directSum, h]
  · simp [directCopies, directSum, h]

end DirectSum

/-! ## 5. Basic properties of `restrict` -/

section Restrict

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Restriction by identity local matrices is the identity. -/
theorem restrict_id {Idx : ι → Type*} [∀ i, Fintype (Idx i)] [∀ i, DecidableEq (Idx i)]
    (T : Tensor Idx) :
    restrict (fun i => (1 : Matrix (Idx i) (Idx i) ℚ)) T = T := by
  funext t
  unfold restrict
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hne
    have hex : ∃ i, t i ≠ s i := by
      by_contra h
      push Not at h
      apply hne
      funext i
      exact (h i).symm
    obtain ⟨i, hi⟩ := hex
    have hzero : (∏ j, (1 : Matrix (Idx j) (Idx j) ℚ) (t j) (s j)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi]
    rw [hzero, zero_mul]
  · intro ht
    exact absurd (Finset.mem_univ t) ht

universe w

/-- Composition of site-wise restrictions corresponds to multiplication of the
local matrices: `restrict B (restrict A T) = restrict (B * A) T`. -/
theorem restrict_mul {Idx₀ Idx₁ Idx₂ : ι → Type w}
    [∀ i, Fintype (Idx₀ i)] [∀ i, DecidableEq (Idx₀ i)]
    [∀ i, Fintype (Idx₁ i)] [∀ i, DecidableEq (Idx₁ i)]
    [∀ i, Fintype (Idx₂ i)] [∀ i, DecidableEq (Idx₂ i)]
    (A : ∀ i, Matrix (Idx₁ i) (Idx₀ i) ℚ)
    (Bm : ∀ i, Matrix (Idx₂ i) (Idx₁ i) ℚ)
    (T : Tensor Idx₀) :
    restrict Bm (restrict A T) = restrict (fun i => Bm i * A i) T := by
  funext u
  unfold restrict
  calc (∑ s : (∀ i, Idx₁ i), (∏ i, Bm i (u i) (s i)) *
        (∑ t : (∀ i, Idx₀ i), (∏ i, A i (s i) (t i)) * T t))
      = ∑ s : (∀ i, Idx₁ i), ∑ t : (∀ i, Idx₀ i),
          (∏ i, Bm i (u i) (s i)) * ((∏ i, A i (s i) (t i)) * T t) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.mul_sum]
    _ = ∑ t : (∀ i, Idx₀ i), ∑ s : (∀ i, Idx₁ i),
          (∏ i, Bm i (u i) (s i)) * ((∏ i, A i (s i) (t i)) * T t) :=
        Finset.sum_comm
    _ = ∑ t : (∀ i, Idx₀ i),
          (∑ s : (∀ i, Idx₁ i), ∏ i, Bm i (u i) (s i) * A i (s i) (t i)) * T t := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.prod_mul_distrib]
        ring
    _ = ∑ t : (∀ i, Idx₀ i),
          (∏ i, ∑ k : Idx₁ i, Bm i (u i) k * A i k (t i)) * T t := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        congr 1
        exact (Fintype.prod_sum (fun i (k : Idx₁ i) => Bm i (u i) k * A i k (t i))).symm
    _ = ∑ t : (∀ i, Idx₀ i), (∏ i, (Bm i * A i) (u i) (t i)) * T t := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rfl

/-- Site-wise Kronecker power of a family of local matrices. -/
def kronPower {Idx Idx' : ι → Type w}
    (A : ∀ i, Matrix (Idx' i) (Idx i) ℚ) (n : ℕ) :
    ∀ i, Matrix (Fin n → Idx' i) (Fin n → Idx i) ℚ :=
  fun i t s => ∏ j : Fin n, A i (t j) (s j)

/-- `tensorPower` and `restrict` commute, with the local matrices replaced by
their site-wise Kronecker powers. -/
theorem tensorPower_restrict {Idx Idx' : ι → Type w}
    [∀ i, Fintype (Idx i)] [∀ i, DecidableEq (Idx i)]
    [∀ i, Fintype (Idx' i)] [∀ i, DecidableEq (Idx' i)]
    (A : ∀ i, Matrix (Idx' i) (Idx i) ℚ) (T : Tensor Idx) (n : ℕ) :
    tensorPower (restrict A T) n =
      restrict (fun i => kronPower A n i) (tensorPower T n) := by
  funext t
  unfold tensorPower restrict kronPower
  rw [Fintype.prod_sum (fun (j : Fin n) (s : (i : ι) → Idx i) =>
    (∏ i, A i (t i j) (s i)) * T s)]
  refine Fintype.sum_equiv (Equiv.piComm (fun (j : Fin n) (i : ι) => Idx i)) _ _ (fun S => ?_)
  simp only [Equiv.piComm_apply]
  rw [Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_comm

end Restrict

end ATG.TensorAlgebra
```
