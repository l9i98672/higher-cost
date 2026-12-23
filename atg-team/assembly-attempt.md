# ATG Theorem 2.1 主定理拼装报告（identity flattening：`Y = I_r`、一般 `G`）

- 任务板：`task-43`（owner：`atg-assembly`）
- 日期：2026-12-21
- 输入（只读）：`higher-cost/ASSEMBLY.md`、`higher-cost/lean/ATGRankBound.lean`、
  `higher-cost/lean/ATGDivisibility.lean`、`higher-cost/atg-team/rank-bound-attempt.md`、
  `higher-cost/atg-team/divisibility-attempt.md`；另对照 `tmp/atg/main.tex` 第 457–473 行核对显示公式。
- **一句话结论**：**完整证明并编译了 ATG Theorem 2.1 在 identity flattening `Y = I_r`、一般 `G`（允许 `G ≠ 0`）情形下的 rank 下界主定理** `rank_bound_identity`，另含两个独立可复用的已编译子引理 `rank_lower_of_frob_error`、`rank_lower_of_minor`。全部 Lean 代码**无 `sorry`、无 `axiom`、无 `admit`、无 `native_decide`**，在 Lean 4.36.0 + Mathlib v4.36.0 下 `lean` 退出码 0、无任何 error/warning。工作区内只新增了本文件；未改动任何主 lean 文件。

---

## 1. 目标与已证结论

原论文 Theorem 2.1（p.6，`tmp/atg/main.tex` L457–473）的显示界为

\[
R \ge (1-\varepsilon^2) r \cdot \frac{q-\log_2\!\bigl(1+\varepsilon/\sqrt{1-\varepsilon^2}\bigr)}{q+b}.
\]

在 identity flattening 情形 `Y = I_r` 下，记 `B := Z + G`、`s := rank B`、`R := rank Z`、`s₀ := (1−ε²) r`、`L₀ := log₂(1 + ε/√(1−ε²))`，假设 `0 ≤ ε < 1`、`q ≥ 1`，`Z` 逐项属于 `2^{-b} ℤ`，`G` 逐项属于 `2^q ℤ`，且 `‖1 − B‖_F ≤ ε √r`（代码中写成 `Real.sqrt (frobSq (1 - (Z + G))) ≤ ε * Real.sqrt r`）。本报告在 Lean 中证明的精确陈述是：

```lean
theorem rank_bound_identity {r b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (Fin r) (Fin r) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (1 - (Z + G))) ≤ ε * Real.sqrt (r : ℝ)) :
    (1 - ε ^ 2) * (r : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ)
```

（`namespace ATG.Assembly`，完整代码见 §5。）

- 这是论文中带乘法因子 `s₀ (q − L₀)/(q + b)` 的公式（不是 `rank_bound_no_high_error` 里的加性形式 `(s₀ q − L₀)/(q+b)`）。
- 与已有的 `rank_bound_no_high_error`（`G = 0`）互补：这里 `G` 任意（只要逐项是 `2^q` 的整数倍），且不需要单独假设 `Z` 的 dyadic 条件之外的东西。
- 本定理是矩阵层（`Y = I_r`）的完整拼装；**一般共享指标乘积 `Y` 的归约未包含在内**，见 §3。

---

## 2. 已证内容与证明结构（全部已编译）

全部在 `namespace ATG.Assembly` 下，代码见 §5。

| Lean 名称 | 陈述（简写） | 证明要点 |
|---|---|---|
| `rank_lower_of_frob_error` | 对任意 `B : Matrix (Fin r) (Fin r) ℝ`，若 `√(frobSq (1 − B)) ≤ ε√r`，则 `(1 − ε²) r ≤ rank B` | 平方去掉 `sqrt`：`frobSq (1−B) ≤ ε² r`；`sub_rank_le_frobSq_one_sub B` 给 `r − rank B ≤ frobSq (1−B)`；用 `rank B ≤ r`（`Matrix.rank_le_card_width`）做 `Nat.cast_sub`；`nlinarith` 收尾 |
| `rank_lower_of_minor` | 若 `q ≥ 1`、`Z ∈ 2^{-b}ℤ`、`G ∈ 2^qℤ`、`√(frobSq (1 − (Z+G))) ≤ ε√r`、`s := rank (Z+G) > 0`、`rank Z ≤ s`，则 `R ≥ s (q − log₂(1 + ε√r/√s))/(q+b)` | 选 nonzero `s×s` minor → 子矩阵继承整除性/秩界 → `pow_le_abs_det` 下界 + `abs_det_one_sub_le` 上界 → `rank_lower_of_det_bounds` |
| `rank_bound_identity` | 上面 §1 的主定理：`s₀ (q − L₀)/(q+b) ≤ rank Z` | `s ≥ s₀` + 分情况：`q ≤ L₀` 时右端 `≤ 0`；`q > L₀` 时再分 `r = 0`、`R ≤ s`、`R > s`；`R ≤ s` 用 `rank_lower_of_minor` + 单调性；`R > s` 用 `R ≥ s ≥ s₀` 与 `s₀(q−L₀)/(q+b) ≤ s₀` |

### 2.1 `rank_lower_of_frob_error`（Frobenius 误差 → 秩下界）

```lean
lemma rank_lower_of_frob_error {r : ℕ} {ε : ℝ} {B : Matrix (Fin r) (Fin r) ℝ}
    (hE : Real.sqrt (frobSq (1 - B)) ≤ ε * Real.sqrt (r : ℝ)) :
    (1 - ε ^ 2) * (r : ℝ) ≤ (Matrix.rank B : ℝ)
```

由 `Real.sqrt` 平方单调性得 `frobSq (1 − B) ≤ ε² r`；结合 `sub_rank_le_frobSq_one_sub`（`((r − rank B : ℕ) : ℝ) ≤ frobSq (1 − B)`）与 `Nat.cast_sub` 得到。它是 `s ≥ s₀` 的 Lean 版本，没有引入额外假设。

### 2.2 `rank_lower_of_minor`（minor 上下界合并）

```lean
lemma rank_lower_of_minor {r b q : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    {Z G : Matrix (Fin r) (Fin r) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (1 - (Z + G))) ≤ ε * Real.sqrt (r : ℝ))
    (hs : 0 < Matrix.rank (Z + G))
    (hRs : Matrix.rank Z ≤ Matrix.rank (Z + G)) :
    (Matrix.rank (Z + G) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε * Real.sqrt (r : ℝ) / Real.sqrt (Matrix.rank (Z + G) : ℝ)) /
          Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ)
```

对应 `ASSEMBLY.md` 的步骤 2–6，已在 Lean 中全部打通：

1. **minor 选取**：`exists_submatrix_det_ne_zero B (hsdef.symm)` 取单射 `row col : Fin s → Fin r`，使 `(B.submatrix row col).det ≠ 0`，其中 `B := Z + G`、`s := rank B`。
2. **子矩阵继承**：定义 `Zs := Z.submatrix row col`、`Gs := G.submatrix row col`。`hBsub : B.submatrix row col = Zs + Gs`；`hdet' : (Zs + Gs).det ≠ 0`；`hZsub` / `hGsub` 直接由 `hZ (row i) (col j)` / `hG (row i) (col j)` 得到；`hRsub : rank Zs ≤ rank Z` 由 `Matrix.rank_submatrix_le Z row col` 得到；`hRs' : rank Z ≤ s` 由分支假设 `hRs : rank Z ≤ rank (Z+G)` 改写得到。
3. **行列式下界**：`ATG.Divisibility.pow_le_abs_det hZsub hGsub hRsub hRs' hdet'` 给出
   `2^(q * (s − rank Z)) / 2^(b * rank Z) ≤ |(Zs + Gs).det|`。
4. **行列式上界**：对 `E := 1 − B` 用 `abs_det_one_sub_le`（需要 `hE' : √(frobSq (1 − B)) ≤ ε√r`，由 `hE` 经 `hB : B = Z + G` 改写）：
   `|((1 − (1 − B)).submatrix row col).det| ≤ (1 + ε√r/√s)^s`；用 `(1 − (1 − B)) = B`（`abel`）与 `hBsub` 转化为
   `|(Zs + Gs).det| ≤ (1 + ε√r/√s)^s`。
5. **合并**：`rank_lower_of_det_bounds`（`C := 1 + ε√r/√s`、`D := (Zs + Gs).det`）直接得到 `s (q − log C/log 2)/(q + b) ≤ R`。其中 `hden : 0 < q + b` 由 `q ≥ 1`、`b ≥ 0` 给出。

### 2.3 `rank_bound_identity`（主定理拼装）

记 `s₀ := (1 − ε²) r`、`L₀ := log(1 + ε/√(1−ε²))/log 2`。

1. **基本量**：`h1ε : 0 < 1 − ε²`（由 `0 ≤ ε < 1`，`nlinarith`）；`hden : 0 < q + b`；`s₀ ≥ 0`；`L₀ ≥ 0`（`Real.log_nonneg` + `div_nonneg`，因 `ε/√(1−ε²) ≥ 0`）。
2. **平凡分支 `q − L₀ ≤ 0`**：此时 `s₀ (q − L₀) ≤ 0`，除以正数 `q + b` 后仍 `≤ 0 ≤ rank Z`。这就避免了在 `q < L₀` 时去比较 `s(q − L(s))` 与 `s₀(q − L₀)`。
3. **`q − L₀ > 0` 分支**：
   - 若 `r = 0`，则 `s₀ = 0`，目标退化为 `0 ≤ rank Z`，`simp` 关闭。
   - 若 `r > 0`，则 `s₀ > 0`。由 `rank_lower_of_frob_error`（`B := Z + G`）得 `s₀ ≤ rank (Z+G)`，故 `s := rank (Z+G) > 0`（作为自然数与实数均为正）。
4. **`R ≤ s` 分支**：
   - 用 `rank_lower_of_minor` 得 `hmain : s (q − L(s))/(q+b) ≤ R`，其中 `L(s) := log(1 + ε√r/√s)/log 2`。
   - 由 `s₀ ≤ s` 与 `Real.sqrt_le_sqrt`、`Real.sqrt_mul` 得 `√(1−ε²)·√r ≤ √s`；结合 `ε ≥ 0` 与 `r > 0` 得 `ε√r/√s ≤ ε/√(1−ε²)`（用 `div_le_div_iff₀` 交叉相乘 + `mul_le_mul_of_nonneg_left` 证明）。
   - 由 `Real.log_le_log`（`1 + x` 为正）与 `div_le_div_of_nonneg_right` 得 `L(s) ≤ L₀`。
   - 因 `q − L₀ > 0`，有 `s (q − L(s)) ≥ s (q − L₀) ≥ s₀ (q − L₀)`（分别用 `mul_le_mul_of_nonneg_left` 与 `mul_le_mul_of_nonneg_right`）。
   - 同除以 `q + b > 0`（`div_le_div_of_nonneg_right`），再与 `hmain` 传递，得 `s₀(q − L₀)/(q+b) ≤ R`。
5. **`R > s` 分支**：`hR_gt : s < R`（`Nat.lt_of_not_le hRs`），于是 `s₀ ≤ s ≤ R`。另一方面由 `L₀ ≥ 0` 得 `q − L₀ ≤ q ≤ q + b`，故
   `s₀ (q − L₀)/(q+b) ≤ s₀`（`div_le_iff₀` + `mul_le_mul_of_nonneg_left`）；传递得 `s₀(q − L₀)/(q+b) ≤ R`。

### 2.4 与 `ASSEMBLY.md` 计划的一处修正：不能无条件用“单调性”

`ASSEMBLY.md` 第 33–34 行写的是“用 `s ≥ s₀` 与 `s * (q − log₂(1 + ε√(r/s)))` 的单调性”。**这个函数在 `s ≥ s₀` 上并不总是单调的**：例如取 `r = 100`、`ε = 0.99`、`q = 1`、`b = 0`，则 `s₀ = 1.99`、`L₀ ≈ 3.003`，而
`f(s) = s (1 − log₂(1 + 9.9/√s))` 满足 `f(1.99) ≈ −3.986`，但 `f(10) ≈ −10.465`，先下降后上升。
修正方法是：先分 `q − L₀ ≤ 0`（此时目标右端 `≤ 0`，平凡成立）；在 `q − L₀ > 0` 时，由 `L(s) ≤ L₀ < q` 得 `q − L(s) ≥ q − L₀ > 0`，从而 `s(q − L(s)) ≥ s₀(q − L₀)` 成立，单调性论证才有效。代码正是按此实现的（不需要 `f` 的导数或全局单调性）。

---

## 3. 未证 / 不在本次范围内（精确边界）

1. **一般共享指标乘积 `Y` → 单个 `I_r` block 的归约未形式化**。原定理的一般情形还需要：
   - 把 `Y` 的展平按内部指标分成 `I_r` 的多个 block（`J ⊗ I_r`，删去零行列后）；
   - `‖Y‖_F² = r · (#blocks)` 以及 block 上 Frobenius 误差平方和的分解；
   - 由 `‖E‖_F ≤ ε‖Y‖_F` 用 averaging/pigeonhole 选出 `E₀` 使 `‖E₀‖_F² ≤ ε² r`（即 `√(frobSq E₀) ≤ ε√r`）。
   这些都不在本次代码中。
2. **`ATGTensor` 桥接未形式化**：`ATGTensor.lean` 的 `Tensor Idx`、`frobeniusNormSq`（ℚ 值）、`FrobeniusErrorLE` 与本报告 `Matrix (Fin r) (Fin r) ℝ` / `frobSq` 之间的同构/传输没有写。
3. **在 identity flattening 的矩阵层陈述内部没有剩余缺口**：`rank_bound_identity` 的全部假设与结论都已在 Lean 中完整证明并编译通过。
4. 代码没有并入 `higher-cost/lean` 主库（任务要求不改主 lean 文件）：目前只在本报告 §5 中；若要合并，可新建 `lean/ATGAssembly.lean`（内容即 §5，`import ATGRankBound` / `import ATGDivisibility` 会直接解析）并把它加入 `lakefile.toml` 的 `defaultTargets` 与 `lean_lib`。

---

## 4. 编译与公理检查记录（证据）

- 工具链：Lean 4.36.0，Mathlib v4.36.0（位于 `C:\Users\李\Documents\deepseek-harness\default-workspace\lean\mathlib4`）。`higher-cost/lean` 目录没有自己的 `.lake`，所以本次把三个 `.lean` 文件复制到 `%TEMP%\atg_assembly_attempt\`，用显式 `LEAN_PATH`（临时目录 + Mathlib 的 `.lake/build/lib/lean` + 各可用的 `.lake/packages/*/.lake/build/lib/lean`）直接调用 `lean` 编译出 `.olean`。
- 复现命令（PowerShell，`$tmp` 中先放 `ATGRankBound.lean`、`ATGDivisibility.lean` 与 §5 的 `Assembly.lean`）：

```powershell
$m = 'C:\Users\李\Documents\deepseek-harness\default-workspace\lean\mathlib4'
$tmp = Join-Path $env:TEMP 'atg_assembly_attempt'
$paths = @($tmp, "$m\.lake\build\lib\lean")
Get-ChildItem "$m\.lake\packages" -Directory | ForEach-Object {
  $p = Join-Path $_.FullName '.lake\build\lib\lean'
  if (Test-Path $p) { $paths += $p }
}
$env:LEAN_PATH = ($paths -join ';')
Push-Location $tmp
lean -o ATGRankBound.olean ATGRankBound.lean        # exit 0, ~15.3 s
lean -o ATGDivisibility.olean ATGDivisibility.lean  # exit 0, ~14.6 s
lean -o Assembly.olean Assembly.lean                # exit 0, ~14.7 s，输出为空
Pop-Location
```

- 结果：
  - 原始 `ATGRankBound.lean`：exit 0；原始 `ATGDivisibility.lean`：exit 0；
  - `Assembly.lean`：**exit 0，输出为空**（无 error、无 warning）；
  - 在同一临时目录用 `Axioms.lean`（`import Assembly` + `#print axioms`）检查，输出：

  ```text
  'ATG.Assembly.rank_lower_of_frob_error' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ATG.Assembly.rank_lower_of_minor' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ATG.Assembly.rank_bound_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

  均为 Lean/Mathlib 标准公理，**没有 `sorryAx`**。
- 对最终 `Assembly.lean` 做正则扫描 `sorry|admit|native_decide|axiom`：**无匹配**。文件 207 行，与下面 §5 的代码块逐字一致。

---

## 5. 完整 Lean 代码（已实际编译通过，207 行）

```lean
import Mathlib
import ATGRankBound
import ATGDivisibility

open Matrix
open scoped RealInnerProductSpace

namespace ATG.Assembly

open ATG.RankBound

/-- If `B = 1 - E` with `‖E‖_F ≤ ε √r`, then `rank B ≥ (1 - ε^2) r`. -/
lemma rank_lower_of_frob_error {r : ℕ} {ε : ℝ}
    {B : Matrix (Fin r) (Fin r) ℝ}
    (hE : Real.sqrt (frobSq (1 - B)) ≤ ε * Real.sqrt (r : ℝ)) :
    (1 - ε ^ 2) * (r : ℝ) ≤ (Matrix.rank B : ℝ) := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hs : Real.sqrt (frobSq (1 - B)) ^ 2 ≤ (ε * Real.sqrt (r : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hE 2
  rw [Real.sq_sqrt (frobSq_nonneg _), mul_pow, Real.sq_sqrt hr0] at hs
  have hfr : Matrix.rank B ≤ r := by simpa using Matrix.rank_le_card_width B
  have h := sub_rank_le_frobSq_one_sub B
  have hcast : ((r - Matrix.rank B : ℕ) : ℝ) = (r : ℝ) - (Matrix.rank B : ℝ) := by
    rw [Nat.cast_sub hfr]
  rw [hcast] at h
  nlinarith

/-- Determinant-bound assembly: when `R = rank Z ≤ s = rank (Z + G)` and `s > 0`,
the minor comparison gives
`R ≥ s (q - log₂(1 + ε √r / √s)) / (q + b)`. -/
lemma rank_lower_of_minor {r b q : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    {Z G : Matrix (Fin r) (Fin r) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (1 - (Z + G))) ≤ ε * Real.sqrt (r : ℝ))
    (hs : 0 < Matrix.rank (Z + G))
    (hRs : Matrix.rank Z ≤ Matrix.rank (Z + G)) :
    (Matrix.rank (Z + G) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε * Real.sqrt (r : ℝ) / Real.sqrt (Matrix.rank (Z + G) : ℝ)) /
          Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  classical
  set B : Matrix (Fin r) (Fin r) ℝ := Z + G with hB
  set s : ℕ := Matrix.rank B with hsdef
  have hsB : 0 < s := by rwa [hsdef]
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hden : 0 < (q : ℝ) + (b : ℝ) := by linarith
  -- pick a nonzero `s × s` minor of `B`
  obtain ⟨row, col, hrow, hcol, hdet⟩ :=
    exists_submatrix_det_ne_zero B (show Matrix.rank B = s from hsdef.symm)
  let Zs : Matrix (Fin s) (Fin s) ℝ := Z.submatrix row col
  let Gs : Matrix (Fin s) (Fin s) ℝ := G.submatrix row col
  have hBsub : B.submatrix row col = Zs + Gs := by
    rw [hB]
    rfl
  have hdet' : (Zs + Gs).det ≠ 0 := by
    rw [← hBsub]
    exact hdet
  have hZsub : ∀ i j, ∃ k : ℤ, Zs i j = (k : ℝ) / (2 : ℝ) ^ b :=
    fun i j => hZ (row i) (col j)
  have hGsub : ∀ i j, ∃ k : ℤ, Gs i j = (k : ℝ) * (2 : ℝ) ^ q :=
    fun i j => hG (row i) (col j)
  have hRsub : Matrix.rank Zs ≤ Matrix.rank Z := Matrix.rank_submatrix_le Z row col
  have hRs' : Matrix.rank Z ≤ s := by
    simpa [hsdef, hB] using hRs
  -- lower bound from divisibility
  have hLower :
      (2 : ℝ) ^ (q * (s - Matrix.rank Z)) / (2 : ℝ) ^ (b * Matrix.rank Z) ≤
        |(Zs + Gs).det| :=
    ATG.Divisibility.pow_le_abs_det hZsub hGsub hRsub hRs' hdet'
  -- upper bound from Frobenius norm of the minor
  have hE' : Real.sqrt (frobSq (1 - B)) ≤ ε * Real.sqrt (r : ℝ) := by
    rwa [hB]
  have hUpper0 := abs_det_one_sub_le (r := r) (s := s) hsB row col hrow hcol
    (E := 1 - B) (eps := ε) hE'
  have h1B : (1 : Matrix (Fin r) (Fin r) ℝ) - (1 - B) = B := by abel
  have hUpper :
      |(Zs + Gs).det| ≤ (1 + ε * Real.sqrt (r : ℝ) / Real.sqrt (s : ℝ)) ^ s := by
    simpa [hBsub, h1B] using hUpper0
  have hmain := rank_lower_of_det_bounds (s := s) (R := Matrix.rank Z) (b := b) (q := q)
    (C := 1 + ε * Real.sqrt (r : ℝ) / Real.sqrt (s : ℝ)) (D := (Zs + Gs).det)
    hsB hRs' hden hLower hUpper
  simpa [hsdef, hB] using hmain

/-- **ATG Theorem 2.1 (p.6) for identity flattening `Y = I_r`, general `G`.**

Let `Z` have `2^{-b} ℤ` entries, `G` have `2^q ℤ` entries, and
`‖1 - (Z + G)‖_F ≤ ε √r`, with `q ≥ 1`, `0 ≤ ε < 1`, `b, q : ℕ`.
Then, for `R = rank Z`,
`(1 - ε^2) r (q - log₂(1 + ε/√(1 - ε^2))) / (q + b) ≤ R`. -/
theorem rank_bound_identity {r b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (Fin r) (Fin r) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (1 - (Z + G))) ≤ ε * Real.sqrt (r : ℝ)) :
    (1 - ε ^ 2) * (r : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  classical
  have h1ε : 0 < 1 - ε ^ 2 := by nlinarith
  have hden : 0 < (q : ℝ) + (b : ℝ) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith
  set s0 : ℝ := (1 - ε ^ 2) * (r : ℝ) with hs0def
  set L0 : ℝ := Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2 with hL0def
  have hs0_nonneg : 0 ≤ s0 := by
    rw [hs0def]; exact mul_nonneg (le_of_lt h1ε) (Nat.cast_nonneg r)
  have hL0_nonneg : 0 ≤ L0 := by
    rw [hL0def]
    apply div_nonneg _ (le_of_lt (Real.log_pos (by norm_num)))
    apply Real.log_nonneg
    have hsqrtpos : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.mpr h1ε
    have hnon : 0 ≤ ε / Real.sqrt (1 - ε ^ 2) := div_nonneg hε0 (le_of_lt hsqrtpos)
    linarith
  -- If `q ≤ L0`, the right-hand side is non-positive.
  by_cases hqL : (q : ℝ) - L0 ≤ 0
  · have hnum_nonpos : s0 * ((q : ℝ) - L0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs0_nonneg hqL
    have hleft_nonpos : s0 * ((q : ℝ) - L0) / ((q : ℝ) + (b : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum_nonpos (le_of_lt hden)
    exact hleft_nonpos.trans (Nat.cast_nonneg (Matrix.rank Z))
  have hqLpos : 0 < (q : ℝ) - L0 := not_le.mp hqL
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · -- `r = 0`: `s0 = 0`.
    subst hr0
    have hs0zero : s0 = 0 := by rw [hs0def]; simp
    rw [hs0zero]
    simp
  · -- `r > 0`, so `s0 > 0`.
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
    have hs0_pos : 0 < s0 := by
      rw [hs0def]; exact mul_pos h1ε hrR
    have hs0_le_s : s0 ≤ (Matrix.rank (Z + G) : ℝ) := by
      have h := rank_lower_of_frob_error (r := r) (ε := ε) (B := Z + G) hE
      simpa [hs0def] using h
    have hs_pos_nat : 0 < Matrix.rank (Z + G) := by
      have : (0 : ℝ) < (Matrix.rank (Z + G) : ℝ) := lt_of_lt_of_le hs0_pos hs0_le_s
      exact_mod_cast this
    have hs_pos_R : (0 : ℝ) < (Matrix.rank (Z + G) : ℝ) := by exact_mod_cast hs_pos_nat
    by_cases hRs : Matrix.rank Z ≤ Matrix.rank (Z + G)
    · -- main minor branch: `R ≤ s`.
      have hmain := rank_lower_of_minor (r := r) (b := b) (q := q) hq hZ hG hE hs_pos_nat hRs
      have hsqrt_s_pos : 0 < Real.sqrt (Matrix.rank (Z + G) : ℝ) := Real.sqrt_pos.mpr hs_pos_R
      have hsqrt_r_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hrR
      have hsqrt1ε_pos : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.mpr h1ε
      have hsqrt_ge : Real.sqrt (1 - ε ^ 2) * Real.sqrt (r : ℝ) ≤
          Real.sqrt (Matrix.rank (Z + G) : ℝ) := by
        have h := Real.sqrt_le_sqrt hs0_le_s
        have hs0eq : Real.sqrt s0 = Real.sqrt (1 - ε ^ 2) * Real.sqrt (r : ℝ) := by
          rw [hs0def]; exact Real.sqrt_mul (le_of_lt h1ε) (r : ℝ)
        rwa [hs0eq] at h
      have hx_le : ε * Real.sqrt (r : ℝ) / Real.sqrt (Matrix.rank (Z + G) : ℝ) ≤
          ε / Real.sqrt (1 - ε ^ 2) := by
        rw [div_le_div_iff₀ hsqrt_s_pos hsqrt1ε_pos]
        calc ε * Real.sqrt (r : ℝ) * Real.sqrt (1 - ε ^ 2)
            = ε * (Real.sqrt (1 - ε ^ 2) * Real.sqrt (r : ℝ)) := by ring
          _ ≤ ε * Real.sqrt (Matrix.rank (Z + G) : ℝ) :=
              mul_le_mul_of_nonneg_left hsqrt_ge hε0
      have hlog_le :
          Real.log (1 + ε * Real.sqrt (r : ℝ) / Real.sqrt (Matrix.rank (Z + G) : ℝ)) ≤
            Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) := by
        apply Real.log_le_log
        · have hx0 : 0 ≤ ε * Real.sqrt (r : ℝ) / Real.sqrt (Matrix.rank (Z + G) : ℝ) :=
            div_nonneg (mul_nonneg hε0 (le_of_lt hsqrt_r_pos)) (le_of_lt hsqrt_s_pos)
          linarith
        · linarith
      have hLs_le : Real.log (1 + ε * Real.sqrt (r : ℝ) / Real.sqrt (Matrix.rank (Z + G) : ℝ)) /
            Real.log 2 ≤ L0 := by
        rw [hL0def]
        exact div_le_div_of_nonneg_right hlog_le (le_of_lt (Real.log_pos (by norm_num)))
      have hsR_nonneg : (0 : ℝ) ≤ (Matrix.rank (Z + G) : ℝ) := le_of_lt hs_pos_R
      have hstep1 :
          (Matrix.rank (Z + G) : ℝ) * ((q : ℝ) - L0) ≤
            (Matrix.rank (Z + G) : ℝ) *
              ((q : ℝ) - Real.log (1 + ε * Real.sqrt (r : ℝ) /
                Real.sqrt (Matrix.rank (Z + G) : ℝ)) / Real.log 2) := by
        apply mul_le_mul_of_nonneg_left _ hsR_nonneg
        linarith
      have hstep2 :
          s0 * ((q : ℝ) - L0) ≤ (Matrix.rank (Z + G) : ℝ) * ((q : ℝ) - L0) :=
        mul_le_mul_of_nonneg_right hs0_le_s (le_of_lt hqLpos)
      have hdiv : s0 * ((q : ℝ) - L0) / ((q : ℝ) + (b : ℝ)) ≤
          (Matrix.rank (Z + G) : ℝ) *
              ((q : ℝ) - Real.log (1 + ε * Real.sqrt (r : ℝ) /
                Real.sqrt (Matrix.rank (Z + G) : ℝ)) / Real.log 2) /
            ((q : ℝ) + (b : ℝ)) :=
        div_le_div_of_nonneg_right (hstep2.trans hstep1) (le_of_lt hden)
      exact hdiv.trans hmain
    · -- `R > s`: then `R ≥ s ≥ s0`, and the bound is at most `s0`.
      have hR_gt : Matrix.rank (Z + G) < Matrix.rank Z := Nat.lt_of_not_le hRs
      have hR_ge_s0 : s0 ≤ (Matrix.rank Z : ℝ) := by
        have hcast : (Matrix.rank (Z + G) : ℝ) ≤ (Matrix.rank Z : ℝ) := by
          exact_mod_cast le_of_lt hR_gt
        exact hs0_le_s.trans hcast
      have hfrac : s0 * ((q : ℝ) - L0) / ((q : ℝ) + (b : ℝ)) ≤ s0 := by
        rw [div_le_iff₀ hden]
        have hqLb : (q : ℝ) - L0 ≤ (q : ℝ) + (b : ℝ) := by
          have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
          linarith
        exact mul_le_mul_of_nonneg_left hqLb hs0_nonneg
      exact hfrac.trans hR_ge_s0

end ATG.Assembly
```

---

## 6. 改动范围与状态

- 工作区内只新增了本文件：`higher-cost/atg-team/assembly-attempt.md`。未改 `higher-cost/lean/**`、`higher-cost/*.py`、`tmp/atg/**` 或 `lakefile.toml`。
- 编译临时文件位于 `%TEMP%\atg_assembly_attempt\`（`ATGRankBound.lean/.olean`、`ATGDivisibility.lean/.olean`、`Assembly.lean/.olean`、`Axioms.lean`、`Checks.lean`），不属于交付物。
- 任务状态：`task-43` 完成——identity flattening（`Y = I_r`、一般 `G`）矩阵层主定理的完整 Lean 证明；剩余未证项为一般共享指标乘积 `Y` 的 block 归约与 `ATGTensor` 桥接（§3）。
