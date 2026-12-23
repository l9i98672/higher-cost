# ATG Definition 5.1 的 Lean 定义层设计

状态：**设计 + 已实际编译的代码骨架**（只到定义层和几个 sanity lemma，不是 104 页定理的任何证明）。
任务板：`task-39`。范围：只写本文件，不改 `higher-cost/lean`、`atg_compare.py` 或论文抽取件。

主要依据：

- `higher-cost/ATG_SOURCE_NOTES.md`（Definition 5.1 摘录，p.12）；
- `higher-cost/atg_compare.py` / `higher-cost/atg_tensor.py` 的有限见证检查器；
- `higher-cost/atg-team/source-dependencies.md` §1.2（队内对 p.12 原文的逐句抽取，含 dyadic height 的原文措辞和“同一组点、局部维数可以不同”的提醒）；我没有重新打开 paper.pdf，源文细节以这份队内抽取和 `ATG_SOURCE_NOTES.md` 为准；
- `higher-cost/lean/BlockClosure.lean` 的现有风格（`import Mathlib`、`namespace HigherCost`、`ℚ`/`ℝ`、小引理配套）。

**一句话结论**：Definition 5.1 的定义层不需要张量积的抽象 Mathlib API，也不涉及 `Δ`、`w`、谱泛函或平面几何；“位点 → 有限基指标族”的 basis-index 表示 + 有理数 + `Real.rpow` 就够。下面的完整 Lean 代码块已用 Lean 4.36.0 + Mathlib v4.36.0 原样编译通过（无 error、无 warning、无 `sorry`/`axiom`），并证明了两个 sanity 定理 `modularLE_refl`、`modularLE_zero`。

---

## 0. 定义映射总表

| 源文对象（p.12） | Lean 名字 | 实现要点 |
|---|---|---|
| 有限位点集 `S`，`|S| ≥ 2` | `ι : Type u`，`[Fintype ι]`；`2 ≤ Fintype.card ι` 作为 `ModularLE` 的合取项 | 站点类型任意有限类型；两点情形取 `ι = Fin 2` |
| 每点有指定基的有限维空间 | `Idx : ι → Type v`，`[∀ i, Fintype (Idx i)]` | `Idx i` 是位点 `i` 处的基指标类型（基标签），不直接记维数 `d i` |
| 位点集上的张量 | `abbrev Tensor Idx := ((i : ι) → Idx i) → ℚ` | 一个 entry 就是给每个位点指定一个基标签 |
| dyadic entry | `IsDyadic q : Prop := ∃ a : ℤ, ∃ e : ℕ, q = a / 2^e` | 与 `atg_compare.py` 的“分母是 2 的幂”一致 |
| dyadic height ≤ h | `DyadicHeightLE q h : Prop := ∃ e ≤ h, ∃ a : ℤ, q = a / 2^e ∧ |q| ≤ 2^h` | 按原文口径：最简分母与绝对值都 ≤ 2^h；同时强制该 entry 是 dyadic |
| 整个张量 dyadic | `IsDyadicTensor T := ∀ x, IsDyadic (T x)` | 只放在 `ModularLE` 前提里，不放在有限见证 `IsWitness` 里 |
| 映射矩阵逐项高度界 | `MatrixHeightLE A h := ∀ a b, DyadicHeightLE (A a b) h`；见证里用 `∀ i, MatrixHeightLE (A i) (C * n)` | 逐项取最大 height，符合 “对映射逐项取最大 height” |
| 张量幂 `X^{⊗n}` | `tensorPower X n : Tensor (fun i => Fin n → Idx i)`，entry = `∏ j : Fin n, X (fun i => x i j)` | 每个位点的基变成 `n` 元组；不需要 `Fin (d^n)` 的展平编码 |
| `k` 个 direct copies | `directCopies k T : Tensor (fun i => Fin k × Idx i)`，所有位点共享同一个 copy 指标时取 `T` 的 entry，否则取 0 | 对应 `atg_compare.py` 的 `direct_sum_copies`；k = 1 时就是 `T`（`directCopies_one`） |
| 逐点 restriction（可矩形映射） | `restrict A T : Tensor Idx'`，`(restrict A T) t = ∑ s, (∏ i, A i (t i) (s i)) * T s`，`A i : Matrix (Idx' i) (Idx i) ℚ` | 目标指标族 `Idx'` 与源指标族 `Idx` 可以不同；X 与 Y 的局部维数因而可以不同 |
| high error `G_n` | `HighError c n G := ∀ x, ∃ m : ℤ, G x = m * 2^(c*n)` | `(G_n)_i ∈ 2^{cn} ℤ` |
| low error `L_n` | `LowError c n L := ∀ x, |L x| ≤ (2^(c*n))⁻¹` | `|(L_n)_i| ≤ 2^{-cn}`；与 `G_n` 同时出现在同一坐标分解里 |
| 固定 `ε, n, c, C` 的有限见证 | `IsWitness X Y ε n c C : Prop` | `∃ k A G L, 1 ≤ k ∧ k ≤ 2^{εn} ∧ 高度界 ∧ HighError ∧ LowError ∧ X^n = P + G + L` |
| 渐近比较 `X ⪯_M Y` | `ModularLE X Y : Prop` | `2 ≤ |ι| ∧ dyadic X ∧ dyadic Y ∧ ∀ ε>0, ∀ c∈ℕ_{>0}, ∃ N C, ∀ n ≥ N, IsWitness X Y ε n c C` |

`ModularLE` 展开后的量词顺序（`P := restrict A (directCopies k (tensorPower Y n))`）：

```
ModularLE X Y  ⟺  2 ≤ Fintype.card ι
                  ∧ IsDyadicTensor X
                  ∧ IsDyadicTensor Y
                  ∧ ∀ ε : ℝ, 0 < ε →
                    ∀ c : ℕ, 0 < c →
                    ∃ N C : ℕ, ∀ n : ℕ, N ≤ n →
                      ∃ k A G L,
                        1 ≤ k ∧ (k : ℝ) ≤ (2 : ℝ) ^ (ε * n)
                        ∧ (∀ i, MatrixHeightLE (A i) (C * n))
                        ∧ HighError c n G ∧ LowError c n L
                        ∧ tensorPower X n = P + G + L
```

其中 `A : ∀ i, Matrix (Fin n → IdxX i) (Fin k × (Fin n → IdxY i)) ℚ`，`G L : Tensor (fun i => Fin n → IdxX i)`。

---

## 1. 关键设计决定与理由

### 1.1 张量表示：basis-index 族，而不是维度函数 `Fin (d i)`

`Tensor Idx := ((i : ι) → Idx i) → ℚ` 直接用每个位点的基标签类型当指标。相比 `d : ι → ℕ` + `((i) → Fin (d i)) → ℚ`：

- `tensorPower X n` 的指标族就是 `fun i => Fin n → Idx i`，不用引入并证明 `Fin (d i ^ n) ≃ (Fin n → Fin (d i))`（Mathlib 里有 `finFunctionFinEquiv`，但会带来 cast / 展平顺序的噪音）；
- `directCopies k T` 的指标族是 `fun i => Fin k × Idx i`，copy 指标在各点共享，定义只有一行；
- `restrict` 可以同时接受两个不同的指标族 `Idx'`（目标）和 `Idx`（源），于是 **X 与 Y 在同一点集上但局部维数可以不同**，符合原文（`source-dependencies.md` §1.2 第 1 条；Python 检查器只检查了 `X.shape == Y.shape` 的“同格式”子情形）；
- 没有用 Mathlib 的抽象 `TensorProduct` / `LinearMap`：ATG 的张量是“指定基下的多维数组”，restriction 是逐点矩阵作用，在基指标层定义最直接，Mathlib 依赖也最少。

两点情形（`ι = Fin 2`，`Idx 0 = Fin r`，`Idx 1 = Fin c`）与 `atg_compare.py` 的关系：

- `Idx (a, b)` 对应矩阵第 `a` 行第 `b` 列；`tensorPower X n` 对应 Kronecker 幂（把 `Fin n → Fin r` 与 `Fin (r^n)` 用 `finFunctionFinEquiv` 展平，基标签顺序一致；这个等价没有在 Lean 里证明，只是语义说明）；
- `directCopies k` 对应 `c*k` 阶的块对角 `direct_sum_copies`；
- `restrict A T` 给 `left * T * rightᵀ`：`A 0 = left`（`t₀ × s₀`）、`A 1 = right`（`t₁ × s₁`），
  `(restrict A T) (t₀,t₁) = Σ_{s₀,s₁} left(t₀,s₀) · right(t₁,s₁) · T(s₀,s₁)`。

### 1.2 dyadic height：采用原文口径，并说明与 `atg_compare.py` 的差别

> **Lead 后续修正**：团队实验发现 `atg_compare.dyadic_height` 原来用分子
> 而非绝对值口径；现已改为与原文一致。本节下面的“另一种归一化”比较
> 是冲刺当时的状态，保留作历史记录；当前 Python/Lean 口径已对齐。

- 原文（`source-dependencies.md` §1.2 转录）：一个 dyadic number 的 **height 至多为 `h`**，如果它在最简形式下的分母与绝对值都不超过 `2^h`；对映射逐项取最大 height。
- 对 dyadic `q`，这等价于
  `DyadicHeightLE q h := ∃ e ≤ h, ∃ a : ℤ, q = a / 2^e ∧ |q| ≤ 2^h`（`e ≤ h` 保证最简分母整除 `2^e`，故 ≤ `2^h`；反之取最简分母的指数）。
  它同时蕴含 `q` 是 dyadic，所以“restriction maps 具有 dyadic entries”不需要另加前提。
- **`atg_compare.py` 的 `dyadic_height` 是另一种数值归一化**：它返回 `max(log2 den, ⌈log2 |num|⌉)`（`num/den` 最简）。与原文口径的关系（`q` dyadic 时）：
  - `atg_compare.dyadic_height q ≤ h  ⇒  DyadicHeightLE q h`（因为 `|q| ≤ |num| ≤ 2^h`）；
  - `DyadicHeightLE q h  ⇒  atg_compare.dyadic_height q ≤ 2h`（因为 `|num| = |q|·den ≤ 2^h·2^h`）。
  所以两种口径的线性高度界 `C·n` 只差因子 2，**`O(n)` 意义下等价**。例：`3/2` 的 Python height 是 2、原文口径最小 h 是 1；`5/4` 是 3 vs 2。Lean 定义跟原文走；Python 的数值是有限见证检查器的实现约定。
- `dyadicHeight q` 定义为 `sInf {h | DyadicHeightLE q h}`（`ℕ` 上有 `Nat.sInf_mem`/`Nat.sInf_le`）。对非 dyadic 的 `q` 取 junk 值 0，所以只陈述了带 `IsDyadic q` 前提的 `dyadicHeight_le_iff`。

### 1.3 渐近量词：常数 `C` 在 `∀ n` 之前、`∃` 见证在 `∀ n` 之后

原文：“restriction maps 具有 dyadic entries，其 height 为 `O_{X,Y,c,ε}(n)`”。展开为

```
∀ ε > 0, ∀ c ∈ ℤ_{>0}, ∃ N, ∀ n ≥ N, ∃ (k, A, G, L), height(A) ≤ C_{X,Y,c,ε} · n
```

`C` 只依赖 `X,Y,c,ε`、**不依赖 `n`**，因此 Lean 把 `∃ C` 提到 `∀ n ≥ N` 之前：`∃ N C : ℕ, ∀ n ≥ N, IsWitness X Y ε n c C`。
`N` 和 `C` 都是自然数；`n` 同时用于张量幂、误差尺度、副本预算和高度界（同一个 `n`）。
`c` 取 `ℕ` 且 `0 < c`（原文写“正整数 c”）；`ε : ℝ` 用 `Real.rpow` 写 `(k : ℝ) ≤ (2 : ℝ) ^ (ε * n)`。若以后核对原文发现 `c` 允许非整数，需要把 `2^{cn} ℤ` 的整除条件换成相应版本，不能直接把 `c` 改成 `ℝ`。

### 1.4 copies 数：要求 `1 ≤ k`，与“至多”的 0 copies 约定等价

原文说 “at most `2^{εn}` direct copies”，允许 0 个副本；Python 检查器要求 `copies ≥ 1`。Lean 采用 `1 ≤ k`，理由：对 `n ≥ 0` 和 `ε > 0` 有 `2^{εn} ≥ 1`；一个 k = 0 的见证把 `P_n` 取成 0 张量，那么 k = 1 + 全零 restriction maps 也给出 `P_n = 0`，零映射的 height 是 0（`dyadicHeightLE_zero`），同样满足任何线性高度界。故 `1 ≤ k` 不改变 `ModularLE` 的外延。`k = 0` 在 `directCopies` 的定义里仍有意义（得到零张量），只是 `IsWitness` 不允许。

### 1.5 high / low error 不是互斥的“截断”

`IsWitness` 中 `G_n` 和 `L_n` 是两个独立的张量，同时出现在 `X^n = P + G + L` 里；没有对同一坐标要求“要么高误差要么低误差”。`HighError` 的 `m : ℤ` 乘 `2^{cn}`、`LowError` 用 `ℚ` 上的 `|·|` 与逆元 `(2^{cn})⁻¹`。

### 1.6 类型类：`DecidableEq ι` 是 Mathlib 的依赖函数 `Fintype` 实例要求的

`Fintype ((i : ι) → Idx i)` 的 Mathlib 实例 `Pi.instFintype` 需要 `[DecidableEq ι]`（索引类型可判定相等），所以 `restrict`/`ModularLE`/`IsWitness` 带 `[DecidableEq ι]`；`Fin k` 自动有实例。`tensorPower` 本身不需要任何实例参数。
`set_option linter.unusedSectionVars false` 只是让骨架里 section 变量的冗余提醒闭嘴；实际落盘时可以按 `#check` 的精简签名重排 section 后删掉。

---

## 2. 完整 Lean 代码（已编译，原样可用）

> 本代码块与验证时使用的临时副本逐字相同；用 Lean 4.36.0 + Mathlib v4.36.0 编译，输出为空（无 error / warning）。
> 若以后采纳：另存为 `higher-cost/lean/ATGTensor.lean`，在 `lakefile.toml` 的 `defaultTargets` 加 `"ATGTensor"`，并加 `[[lean_lib]] name = "ATGTensor"` + `allowNonModules = true`（与现有文件一致）。

```lean
import Mathlib

/-!
# ATG Definition 5.1: a finite, compilable definition layer

Design candidate for `higher-cost/lean/ATGTensor.lean` (to be wired into the
lakefile later).  It contains the definition layer plus small sanity lemmas;
no statement of the 104-page ATG theorem is attempted.
-/

set_option linter.unusedSectionVars false

namespace HigherCost.ATG

universe u v

/-! ## 1. Dyadic rationals and their height -/

/-- A rational is dyadic if it can be written as an integer over a power of two. -/
def IsDyadic (q : ℚ) : Prop :=
  ∃ (a : ℤ) (e : ℕ), q = (a : ℚ) / (2 : ℚ) ^ e

/-- `q` is dyadic of height at most `h` in the sense of the paper (p.12):
`q = a / 2^e` with `e ≤ h` and `a : ℤ`, and `|q| ≤ 2^h`.
For dyadic `q` this means that both the reduced denominator and `|q|` are at
most `2^h`.  (This is the paper's normalisation, not the exact numerical
normalisation of `atg_compare.dyadic_height`; see the design note.) -/
def DyadicHeightLE (q : ℚ) (h : ℕ) : Prop :=
  ∃ e ≤ h, ∃ a : ℤ, q = (a : ℚ) / (2 : ℚ) ^ e ∧ |q| ≤ (2 : ℚ) ^ h

private lemma nat_le_two_pow : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := nat_le_two_pow n
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]
      omega

lemma dyadicHeightLE_mono {q : ℚ} {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂)
    (H : DyadicHeightLE q h₁) : DyadicHeightLE q h₂ := by
  obtain ⟨e, he, a, ha, hb⟩ := H
  exact ⟨e, le_trans he hh, a, ha,
    le_trans hb (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hh)⟩

lemma dyadicHeightLE_zero (h : ℕ) : DyadicHeightLE 0 h :=
  ⟨0, Nat.zero_le h, 0, by simp, by simp⟩

lemma dyadicHeightLE_one (h : ℕ) : DyadicHeightLE 1 h := by
  refine ⟨0, Nat.zero_le h, 1, by norm_num, ?_⟩
  simpa using one_le_pow₀ (a := (2 : ℚ)) (by norm_num : (1 : ℚ) ≤ 2)

lemma isDyadic_iff_exists_dyadicHeightLE {q : ℚ} :
    IsDyadic q ↔ ∃ h : ℕ, DyadicHeightLE q h := by
  constructor
  · rintro ⟨a, e, rfl⟩
    refine ⟨max e a.natAbs, e, le_max_left _ _, a, rfl, ?_⟩
    have h2e : (1 : ℚ) ≤ (2 : ℚ) ^ e := one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2)
    have hdiv : |(a : ℚ) / (2 : ℚ) ^ e| ≤ |(a : ℚ)| := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ e)]
      exact div_le_self (abs_nonneg _) h2e
    have ha : |(a : ℚ)| = (a.natAbs : ℚ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have han : (a.natAbs : ℚ) ≤ (2 : ℚ) ^ a.natAbs := by
      exact_mod_cast nat_le_two_pow a.natAbs
    calc |(a : ℚ) / (2 : ℚ) ^ e| ≤ |(a : ℚ)| := hdiv
      _ = (a.natAbs : ℚ) := ha
      _ ≤ (2 : ℚ) ^ a.natAbs := han
      _ ≤ (2 : ℚ) ^ max e a.natAbs :=
          pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (le_max_right _ _)
  · rintro ⟨h, e, _, a, ha, _⟩
    exact ⟨a, e, ha⟩

/-- The dyadic height of a rational: the least valid height bound.
For non-dyadic rationals this takes the junk value `0`. -/
noncomputable def dyadicHeight (q : ℚ) : ℕ :=
  sInf {h : ℕ | DyadicHeightLE q h}

/-- For dyadic rationals, `dyadicHeight` is the least valid height bound. -/
theorem dyadicHeight_le_iff {q : ℚ} (hq : IsDyadic q) {h : ℕ} :
    dyadicHeight q ≤ h ↔ DyadicHeightLE q h := by
  constructor
  · intro H
    have hne : ({h : ℕ | DyadicHeightLE q h}).Nonempty := by
      obtain ⟨h', hh'⟩ := isDyadic_iff_exists_dyadicHeightLE.mp hq
      exact ⟨h', hh'⟩
    exact dyadicHeightLE_mono H (Nat.sInf_mem hne)
  · intro H
    exact Nat.sInf_le H

/-! ## 2. Tensors indexed by finite basis sets -/

/-- A tensor on a finite site type `ι`, with finite basis index type `Idx i`
at site `i`; entries are rational numbers. -/
abbrev Tensor {ι : Type u} (Idx : ι → Type v) : Type (max u v) :=
  ((i : ι) → Idx i) → ℚ

/-- A tensor is dyadic when all its entries are dyadic rationals. -/
def IsDyadicTensor {ι : Type u} {Idx : ι → Type v} (T : Tensor Idx) : Prop :=
  ∀ x, IsDyadic (T x)

/-- Entrywise dyadic height bound for a tensor. -/
def TensorHeightLE {ι : Type u} {Idx : ι → Type v} (T : Tensor Idx) (h : ℕ) : Prop :=
  ∀ x, DyadicHeightLE (T x) h

/-- Entrywise dyadic height bound for a matrix. -/
def MatrixHeightLE {α β : Type*} (A : Matrix α β ℚ) (h : ℕ) : Prop :=
  ∀ a b, DyadicHeightLE (A a b) h

/-- High error at precision `c` and exponent `n`: every entry lies in `2^(c*n) ℤ`. -/
def HighError {ι : Type u} {Idx : ι → Type v} (c n : ℕ) (G : Tensor Idx) : Prop :=
  ∀ x, ∃ m : ℤ, G x = (m : ℚ) * (2 : ℚ) ^ (c * n)

/-- Low error at precision `c` and exponent `n`: every entry has absolute value
at most `2^(-c*n)`. -/
def LowError {ι : Type u} {Idx : ι → Type v} (c n : ℕ) (L : Tensor Idx) : Prop :=
  ∀ x, |L x| ≤ ((2 : ℚ) ^ (c * n))⁻¹

section TensorOps

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {Idx : ι → Type v} [∀ i, Fintype (Idx i)] [∀ i, DecidableEq (Idx i)]

/-- Tensor (Kronecker) power: at site `i` the basis is the set of `n`-tuples
of old basis labels, and the entry is the product of the `n` entries of `X`. -/
noncomputable def tensorPower (X : Tensor Idx) (n : ℕ) :
    Tensor (fun i => Fin n → Idx i) :=
  fun x => ∏ j : Fin n, X (fun i => x i j)

/-- `k` diagonal direct copies of `T`: the copy index is shared by all sites. -/
noncomputable def directCopies (k : ℕ) (T : Tensor Idx) :
    Tensor (fun i => Fin k × Idx i) :=
  fun x => if ∃ c : Fin k, ∀ i, (x i).1 = c then T (fun i => (x i).2) else 0

/-- Site-wise restriction: apply the linear map `A i` at site `i`.
`A i` has shape (target basis) × (source basis); the result is indexed by the
target bases. -/
noncomputable def restrict {Idx' : ι → Type v} [∀ i, Fintype (Idx' i)]
    [∀ i, DecidableEq (Idx' i)]
    (A : ∀ i, Matrix (Idx' i) (Idx i) ℚ) (T : Tensor Idx) : Tensor Idx' :=
  fun t => ∑ s : (∀ i, Idx i), (∏ i, A i (t i) (s i)) * T s

end TensorOps

section Witness

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {IdxX IdxY : ι → Type v}
  [∀ i, Fintype (IdxX i)] [∀ i, DecidableEq (IdxX i)]
  [∀ i, Fintype (IdxY i)] [∀ i, DecidableEq (IdxY i)]

/-- Finite witness predicate for Definition 5.1 at exponent `n`, precision `c`,
copy-budget exponent `ε` and height constant `C`.
The tensors `X` and `Y` live on the same sites but may have different local
basis sizes; `A i` maps the `k` direct copies of `Y^n` at site `i` to the
`X^n` basis at site `i`. -/
def IsWitness (X : Tensor IdxX) (Y : Tensor IdxY) (ε : ℝ) (n c C : ℕ) : Prop :=
  ∃ (k : ℕ) (A : ∀ i, Matrix (Fin n → IdxX i) (Fin k × (Fin n → IdxY i)) ℚ)
    (G L : Tensor (fun i => Fin n → IdxX i)),
    1 ≤ k ∧ (k : ℝ) ≤ (2 : ℝ) ^ (ε * n) ∧
    (∀ i, MatrixHeightLE (A i) (C * n)) ∧
    HighError c n G ∧ LowError c n L ∧
    tensorPower X n = restrict A (directCopies k (tensorPower Y n)) + G + L

/-- ATG Definition 5.1 ("modular comparison"): `X` is modularly dominated by `Y`.
Both tensors live on the same finite site set, which has at least two sites,
and both are dyadic.  For every `ε > 0` and every positive integer `c` there are
`N C : ℕ` such that for every `n ≥ N` a finite witness exists; `C` is the
constant in the linear height bound for the restriction maps. -/
def ModularLE (X : Tensor IdxX) (Y : Tensor IdxY) : Prop :=
  2 ≤ Fintype.card ι ∧ IsDyadicTensor X ∧ IsDyadicTensor Y ∧
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 0 < c →
    ∃ N C : ℕ, ∀ n : ℕ, N ≤ n → IsWitness X Y ε n c C

end Witness

/-! ## 3. Small sanity lemmas -/

section Sanity

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {Idx : ι → Type v} [∀ i, Fintype (Idx i)] [∀ i, DecidableEq (Idx i)]

lemma tensorPower_zero (X : Tensor Idx) :
    tensorPower X 0 = fun _ => 1 := by
  funext x
  simp [tensorPower]

lemma tensorPower_one (X : Tensor Idx) :
    tensorPower X 1 = fun x => X (fun i => x i 0) := by
  funext x
  simp [tensorPower]

lemma directCopies_one (T : Tensor Idx) :
    directCopies 1 T = fun x => T (fun i => (x i).2) := by
  funext x
  have h : ∃ c : Fin 1, ∀ i, (x i).1 = c := ⟨0, fun i => Subsingleton.elim _ _⟩
  simp [directCopies, h]

lemma directCopies_apply_of_eq (T : Tensor Idx) {k : ℕ}
    {x : (i : ι) → Fin k × Idx i} {c : Fin k} (hc : ∀ i, (x i).1 = c) :
    directCopies k T x = T (fun i => (x i).2) := by
  have h : ∃ c : Fin k, ∀ i, (x i).1 = c := ⟨c, hc⟩
  simp [directCopies, h]

lemma directCopies_apply_of_not (T : Tensor Idx) {k : ℕ}
    {x : (i : ι) → Fin k × Idx i} (hc : ¬ ∃ c : Fin k, ∀ i, (x i).1 = c) :
    directCopies k T x = 0 := by
  simp [directCopies, hc]

lemma restrict_zero {Idx' : ι → Type v} [∀ i, Fintype (Idx' i)]
    [∀ i, DecidableEq (Idx' i)]
    (A : ∀ i, Matrix (Idx' i) (Idx i) ℚ) :
    restrict A (0 : Tensor Idx) = 0 := by
  funext t
  simp [restrict]

lemma restrict_add {Idx' : ι → Type v} [∀ i, Fintype (Idx' i)]
    [∀ i, DecidableEq (Idx' i)]
    (A : ∀ i, Matrix (Idx' i) (Idx i) ℚ) (T U : Tensor Idx) :
    restrict A (T + U) = restrict A T + restrict A U := by
  funext t
  simp [restrict, mul_add, Finset.sum_add_distrib]

/-- Applying the diagonal-copy projection to one direct copy recovers the tensor. -/
lemma restrict_diag_one (T : Tensor Idx) :
    restrict (fun i => (fun (t : Idx i) (s : Fin 1 × Idx i) =>
      if s.1 = 0 ∧ s.2 = t then (1 : ℚ) else 0)) (directCopies 1 T) = T := by
  funext t
  rw [directCopies_one]
  simp only [restrict]
  rw [Finset.sum_eq_single (fun i => ((0 : Fin 1), t i))]
  · have hprod : (∏ i : ι,
        (if ((0 : Fin 1), t i).1 = 0 ∧ ((0 : Fin 1), t i).2 = t i then (1 : ℚ) else 0)) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      simp
    rw [hprod, one_mul]
  · intro s _ hne
    have hex : ∃ i, (s i).2 ≠ t i := by
      by_contra h
      push Not at h
      apply hne
      funext i
      exact Prod.ext (Subsingleton.elim _ _) (h i)
    obtain ⟨i, hi⟩ := hex
    have hprod : (∏ j : ι,
        (if (s j).1 = 0 ∧ (s j).2 = t j then (1 : ℚ) else 0)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
    rw [hprod, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Sanity check: modular comparison is reflexive on dyadic tensors
over a site set of cardinality at least two. -/
theorem modularLE_refl (X : Tensor Idx) (hcard : 2 ≤ Fintype.card ι)
    (hX : IsDyadicTensor X) : ModularLE X X := by
  refine ⟨hcard, hX, hX, ?_⟩
  intro ε hε c hc
  refine ⟨1, 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := hn
  let A : ∀ i, Matrix (Fin n → Idx i) (Fin 1 × (Fin n → Idx i)) ℚ :=
    fun i t s => if s.1 = 0 ∧ s.2 = t then (1 : ℚ) else 0
  refine ⟨1, A, 0, 0, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · have hnonneg : 0 ≤ ε * (n : ℝ) :=
      mul_nonneg (le_of_lt hε) (Nat.cast_nonneg n)
    have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hnonneg
    simpa using this
  · intro i t s
    show DyadicHeightLE (if s.1 = 0 ∧ s.2 = t then (1 : ℚ) else 0) (1 * n)
    by_cases h : s.1 = 0 ∧ s.2 = t
    · simp only [h]
      refine ⟨0, Nat.zero_le (1 * n), 1, by norm_num, ?_⟩
      simpa using one_le_pow₀ (a := (2 : ℚ)) (by norm_num : (1 : ℚ) ≤ 2) (n := 1 * n)
    · simp only [h]
      exact dyadicHeightLE_zero _
  · intro x
    exact ⟨0, by simp⟩
  · intro x
    simp
  · rw [restrict_diag_one]
    simp

/-- Sanity check: the zero tensor is modularly dominated by every dyadic tensor.
One direct copy with the zero restriction maps gives `P = 0`. -/
theorem modularLE_zero (Y : Tensor Idx) (hcard : 2 ≤ Fintype.card ι)
    (hY : IsDyadicTensor Y) : ModularLE (0 : Tensor Idx) Y := by
  refine ⟨hcard, fun x => ⟨0, 0, by simp⟩, hY, ?_⟩
  intro ε hε c hc
  refine ⟨1, 0, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := hn
  let A : ∀ i, Matrix (Fin n → Idx i) (Fin 1 × (Fin n → Idx i)) ℚ :=
    fun _ _ _ => 0
  refine ⟨1, A, 0, 0, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · have hnonneg : 0 ≤ ε * (n : ℝ) :=
      mul_nonneg (le_of_lt hε) (Nat.cast_nonneg n)
    have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hnonneg
    simpa using this
  · intro i t s
    show DyadicHeightLE (0 : ℚ) (0 * n)
    exact dyadicHeightLE_zero _
  · intro x
    exact ⟨0, by simp⟩
  · intro x
    simp
  · have hzero : tensorPower (0 : Tensor Idx) n = 0 := by
      funext x
      simp only [tensorPower, Pi.zero_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn1⟩ : Fin n)) (by simp)
    rw [hzero]
    have hι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀⟩ := hι
    funext t
    simp only [restrict, Pi.zero_apply, Pi.add_apply]
    rw [Finset.sum_eq_zero]
    · simp
    · intro s _
      have hprod : (∏ i : ι, A i (t i) (s i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [A])
      rw [hprod, zero_mul]

end Sanity

end HigherCost.ATG
```

---

## 3. Mathlib 前置

### 3.1 本定义层实际用到的（`import Mathlib` 整体导入即可，都已在 v4.36.0 编译通过）

| 结构 / 引理 | 用在哪里 | 备注 |
|---|---|---|
| `Matrix α β ℚ`（= `α → β → ℚ`，`Mathlib.LinearAlgebra.Matrix.Defs`） | `restrict` 的 `A i : Matrix (Idx' i) (Idx i) ℚ`、`MatrixHeightLE` | 只需要矩阵的类型和函数式应用；没用到乘法、det、rank |
| `Fintype`、`Fintype.card`、`Fintype.card_pos_iff`、`Finset.univ` | `Fintype.card ι`、`sInf` 旁、`sum`/`prod` 的范围 | |
| `Pi.instFintype`（依赖函数 `Fintype ((i : ι) → Idx i)`） | `restrict` 里的 `∑ s : (∀ i, Idx i)` | **需要 `[DecidableEq ι]`**（索引类型，不是 `Idx i`） |
| `Finset.sum`、`Finset.prod`、`Finset.sum_eq_single`、`Finset.sum_eq_zero`、`Finset.sum_add_distrib`、`Finset.prod_eq_zero`、`Finset.prod_eq_one`、`Finset.mem_univ` | `restrict`、`tensorPower`、`restrict_diag_one`、`modularLE_zero` | `Mathlib.Algebra.BigOperators.*` |
| `ℚ`、`ℤ`、`ℕ`、`ℝ` 及强制转换；`|·|` on `ℚ`（`abs_div`、`abs_of_pos`、`abs_nonneg`、`div_le_self`）；`Int.abs_eq_natAbs`、`Int.cast_abs`、`Int.cast_natCast`、`exact_mod_cast` | dyadic height 的算术 | |
| `pow_succ`、`pow_le_pow_right₀`、`one_le_pow₀`、`Nat.one_le_two_pow` | height 单调性、`isDyadic_iff_exists_dyadicHeightLE`、`modularLE_refl` | |
| `Real.rpow` 记号 `(2 : ℝ) ^ (ε * n)` 与 `Real.one_le_rpow` | `IsWitness` 的副本预算、`modularLE_refl`/`modularLE_zero` 中验证 `1 ≤ 2^{εn}` | `Mathlib.Analysis.SpecialFunctions.Pow.Real` |
| `sInf`（`Set ℕ` 上）、`Nat.sInf_le`、`Nat.sInf_mem` | `dyadicHeight` 以及 `dyadicHeight_le_iff` | `ℕ` 的 `InfSet` 实例 |
| `Subsingleton.elim`、`Prod.ext`、`funext`、`by_contra`、`push Not`、`omega`、`positivity`、`norm_num`、`simp`、`calc` | 证明杂项（`tactic` 由 `import Mathlib` 带入） | |

`#check @ModularLE` / `@IsWitness` 实际签名显示需要的实例参数只有 `[Fintype ι] [DecidableEq ι]`、`[∀ i, Fintype (IdxX i)]`、`[∀ i, DecidableEq (IdxX i)]`、`[∀ i, Fintype (IdxY i)]`（`IdxY` 的 `DecidableEq` 被 Lean 自动省掉了）；具体以 `#check` 为准。

### 3.2 本层**没有**用到、也不需要引入的 Mathlib 结构

- 抽象 `TensorProduct` / `LinearMap` / `Module`：定义在基指标层完成，不需要抽象张量积 API；
- `Matrix.det`、`Matrix.rank`、`LinearMap.rank` 等线性代数定理：属于 Lemma 5.2 及之后的证明，不在定义层；
- `Filter` / `Filter.Tendsto` / `Asymptotics.IsBigO`：`∀ ε>0, ∀ c>0, ∃ N C, ∀ n ≥ N, ...` 是手工展开的“最终成立”形式，比起 `Asymptotics.IsBigO` 更贴合原文的顺序，也避免为 `O(n)` 再引入过滤器的依赖；若以后要做 Lemma 5.2 可以再桥接；
- `ZMod`、`PadicValNat`、`padicValNat`：2-adic 赋值是 Lemma 5.2（semiring preorder）的证明工具，不是定义层的需要；
- `Polynomial` / `MvPolynomial` / 复分析 / 谱理论：只和 Definition 16.1、Theorem 16.4/16.7 或 Theorem 1.1 有关，与 Definition 5.1 定义层无关。

### 3.3 后续证明（未做）可能还需要的 Mathlib

只列方向，均**未验证、未在本层使用**：`Asymptotics.IsBigO` / `Filter.Eventually`（把 `∃ N C` 的写法与 `O(n)` 连接）、`Matrix.rank` 或 `LinearMap.finrank`（展平秩）、`PadicValNat`（2-adic 赋值）、`Real.rpow_le_rpow`（副本预算的单调性）。真正证明 Lemma 5.2–5.4 或 Theorem 1.1 的 Mathlib 缺口远不止这些，本文不声称可证。

---

## 4. 与 `atg_compare.py` / `atg_tensor.py` 的对应

`atg_compare.py` 的 `check_witness` 是“同格式两位点矩阵”的有限见证检查器，字段与本层的关系：

| Python 检查器 | Lean 本层 | 差别 |
|---|---|---|
| `n`, `epsilon`, `c`, `copies`, `left`, `right`, `G`, `L`, `height_constant` | `IsWitness X Y ε n c C` 的 `k`, `A 0/1`, `G`, `L`, `C` | Lean 的 `IsWitness` 对每个 `n` 存在，`C` 在 `∀ n` 之前固定（渐近定义的要求） |
| `shape(X) == shape(Y)` 才通过 | `IdxX` 与 `IdxY` 可不同 | Lean 按原文允许局部维数不同；同格式是 `IdxX = IdxY` 的特例 |
| `matrix_height(left) ≤ height_constant * n`，逐项 `dyadic_height ≤ h` | `MatrixHeightLE (A i) (C * n)`，逐项 `DyadicHeightLE` | height 口径不同，最多差因子 2（`O(n)` 等价）；Python 的精确值不是原文口径 |
| `X`,`Y` 非 dyadic 直接拒绝 | `ModularLE` 要求 `IsDyadicTensor X`、`IsDyadicTensor Y`；`IsWitness` 本身不检查 | 有限见证条件与“比较关系前提”分开，便于做 `IsWitness` 的纯展开引理 |
| `copies >= 1` | `1 ≤ k` | 一致 |
| `copies ≤ 2^(ε n)`（`Fraction` 精确或浮点） | `(k : ℝ) ≤ (2 : ℝ) ^ (ε * n)` | Lean 用 `Real.rpow` 的实数不等式；不涉及浮点 |
| `X^n = P + G + L`，`P = left * M * right^T`，`M = direct_sum_copies(k, Y^n)` | `tensorPower X n = restrict A (directCopies k (tensorPower Y n)) + G + L` | 两点同格式时公式一致；“只检查给定见证、不搜索”这一点也一致 |

`atg_tensor.py` 的任意位点数版本对应 `ι` 为任意有限类型、`Idx` 任意有限基族；Python 的 `Tensor.shape` 顺序展平等价在 Lean 侧没有形式化（见 §6 未证明清单）。

---

## 5. 编译与核对记录（证据）

### 5.1 Lean 编译

- 工具链：`higher-cost/lean/lean-toolchain` 指定 `leanprover/lean4:v4.36.0`；本机 `C:\Users\李\Documents\deepseek-harness\default-workspace\lean\mathlib4` 已有构建好的 Mathlib v4.36.0（`Mathlib.olean` 存在）。
- 命令（从 mathlib4 目录运行，PATH 含 Lean 4.36.0 的 `bin` 和 MinGit）：

  ```
  cd <workspace>\lean\mathlib4
  lake env lean <本文件 §2 代码块抽取出的 .lean 文件>
  ```

- 结果：**输出为空**（没有 error、没有 warning；`set_option linter.unusedSectionVars false` 之外无其它 linter 关闭）。文件无 `sorry`，无 `axiom`。
- 公理检查（对同一份抽取文件追加 `#print axioms`）：
  - `HigherCost.ATG.modularLE_refl` → `[propext, Classical.choice, Quot.sound]`
  - `HigherCost.ATG.modularLE_zero` → `[propext, Classical.choice, Quot.sound]`
  - `HigherCost.ATG.dyadicHeight_le_iff` → `[propext, Classical.choice, Quot.sound]`
  - `HigherCost.ATG.restrict_diag_one` → `[propext, Classical.choice, Quot.sound]`
  均为 Lean/Mathlib 标准公理，**没有 `sorryAx`**。
- 说明：本文件 §2 代码块是从临时文件原样拷入的；在交付前另从本 md 的代码块抽取并再编译一次（见下）。

### 5.2 dyadic height 口径的数值核对（Python，仅作为旁证）

用 `atg_compare.py` 的 `dyadic_height` 对 `q = num/den`（`den ∈ {1,2,4,8,16}`，`num ∈ [-40,40]`，`h ∈ 0..8`，共 3645 个 `(q,h)` 对）检查：

- 对 dyadic `q`，原文口径 `∃ e ≤ h, ∃ a ∈ ℤ, q = a/2^e ∧ |q| ≤ 2^h` 与“最简分母 ≤ 2^h 且 |q| ≤ 2^h”逐对一致：0 mismatch（非 dyadic 的 `q` 不在定义域内，不计）；
- `dyadic_height(q) ≤ h ⇒` 原文口径：0 反例；
- 原文口径 `⇒ dyadic_height(q) ≤ 2h`：0 反例；
- 边界例子：`3/2`：Python 2，原文最小 1；`5/4`：Python 3，原文最小 2；`3`：均为 2；`1/2`：均为 1。

所以把 Python 的 `matrix_height` 上限换成 Lean 的 `MatrixHeightLE` 时，线性高度界的常数至多乘 2，不影响 Definition 5.1 的 `O(n)` 语义。

### 5.3 运算定义的小数值抽查（`#eval`，临时可计算副本）

把 `tensorPower`/`directCopies`/`restrict` 的 `noncomputable` 临时去掉、`Idx2 := fun _ : Fin 2 => Fin 2`（`abbrev`）后，用两位点矩阵 `X2 = [[1,2],[3,4]]`：

- `tensorPower X2 2` 在 `(site0 = (0,1), site1 = (0,1))` 的 entry 为 `X2[0,0]·X2[1,1] = 4`（实际输出 4）；
- `directCopies 2 X2` 在 copy 下标相同（都为 1）、基标签 `(site0=1, site1=0)` 时得 `X2[1,0] = 3`（输出 3）；
- `directCopies 2 X2` 在两个位点 copy 下标不同（0 vs 1）时得 0（输出 0）；
- 两站点都施加恒等矩阵的 `restrict` 在 `(site0=1, site1=0)` 得 3（输出 3）。

这只验证定义的运行行为，不构成任何定理；正式代码里的 `noncomputable` 保留（因为不打算把 `Fintype` 实例都换成可计算实现，且定义是 Prop 层）。

### 5.4 本 md 代码块抽取再编译

用脚本从本文件抓取唯一的 ```` ```lean ```` 代码块，写入临时 `.lean` 文件后重跑 `lake env lean`：**输出为空**（无 error、无 warning）；抽取出的 324 行与临时验证文件逐字相同（`identical: True`）。同时在抽取文件末尾追加 `#print axioms` 复核，公理仍是 `[propext, Classical.choice, Quot.sound]`。

---

## 6. 未证明 / 限制 / 不能声称的

1. **只做了定义层 + sanity 定理**。没有证明 ATG 的任何实质定理：Lemma 5.2（`⪯_M` 的半环预序）、Lemma 5.3（spectral comparison）、Lemma 5.4、Theorem 5.8、Theorem 8.1、Theorem 1.1、Theorem 16.4/16.7 均未形式化。`modularLE_refl`、`modularLE_zero` 只是自反性与零目标这两个定义级展开。
2. **代码尚未成为项目模块**：按任务范围只写了本 md，没改 `higher-cost/lean`，所以没有 `ATGTensor.lean` 源文件和 `lakefile.toml` 目标。代码块本身已在 Lean 4.36.0 + Mathlib v4.36.0 下验证可编译；要进入 `lake build`，需要按 §2 的说明落盘并加 lakefile 条目。
3. **没有 Lean 侧的 `atg_compare.py` 桥接定理**：Python 检查器和 Lean 的 `IsWitness` 的“对应”是文档级的公式对齐；没有形式化 `two-site flattening ≃ atg_compare.tensor_power`，也没有证明“Python 检查通过 ⇒ Lean 的某个 `IsWitness`”。height 口径差因子 2 只在文档和 Python 数值核对中说明，未在 Lean 里证明。
4. **原文细节的依赖**：dyadic height 的“最简分母和绝对值 ≤ 2^h”以及“X、Y 局部维数可不同”来自 `atg-team/source-dependencies.md` §1.2 对 `paper.txt` 的转录；我没有重新核对 `paper.pdf`。如果该转录有误，`DyadicHeightLE` 和 `IsWitness` 的 `A` 类型需要相应调整。
5. **`c` 只允许正整数**（`c : ℕ, 0 < c`），`ε` 是正实数；若原文 `c` 的定义不同，需要改 `HighError`。`ε n` 使用 `Real.rpow`，只对 `ε > 0` 使用（`n ≥ 0` 时 `2^{εn} ≥ 1`）。
6. **`ModularLE` 内嵌了 `2 ≤ Fintype.card ι`**：位点数 < 2 时 `ModularLE X Y` 为假（恒假，不满足前提），这是按原文“至少两个点”的定义域约定，不是 bug；下游使用时需要先解构合取项拿 `hcard`。
7. **`dyadicHeight` 对非 dyadic `q` 取 junk 值 0**；`dyadicHeight_le_iff` 和 `isDyadic_iff_exists_dyadicHeightLE` 都只在 dyadic 前提下说明意义。`IsWitness` 不检查 X/Y 是否 dyadic（在 `ModularLE` 里检查）；`DyadicHeightLE` 自带 dyadic 性，所以映射的 dyadic entries 条件已被 `MatrixHeightLE` 包含。
8. **`Tensor` 不要求各点基非空**（`Idx i` 可以是空类型，此时张量类型退化为单点/零张量）；原文的“有限维向量空间”通常非零维，但定义层不需要这个假设；若需要可在 `ModularLE` 再加 `∀ i, Nonempty (Idx i)`。
9. **没有做可判定性/计算性包装**：`IsWitness` 是 `Prop`，没有 `Decidable` 实例，也没有“检查器算法”；`tensorPower` 等标了 `noncomputable` 以容纳任意 `Fintype` 实例。`#eval` 抽查只在临时可计算副本里做了。
10. **`tensorPower` 与 `atg_compare.tensor_power` 的坐标顺序**未在 Lean 里固定：Lean 侧是函数指标（无展平），Python 侧是行主序展平；两者只差一个 `finFunctionFinEquiv` 式的重标号，本文档只做了语义说明。
11. **没有证明 `k ≥ 1` 与允许 `k = 0` 的外延等价**：§1.4 给了数学论证（对 `n ≥ 0` 有 `2^{εn} ≥ 1`，零映射 height 0），但没有在 Lean 里陈述成定理；如需可在后续加 `modularLE_witness_zero_copies_iff` 之类的小引理。

---

## 7. 建议的下一步（未做，供 lead 排期）

1. 把 §2 代码块另存为 `higher-cost/lean/ATGTensor.lean`，加 `lakefile.toml` 目标并 `lake build`，把本 md §6 第 2 条消掉。
2. 写两位点同格式桥接：固定 `ι = Fin 2`、`Idx 0 = Fin r`、`Idx 1 = Fin c`，证明 `restrict` 的公式等于 `A 0 * M * (A 1)ᵀ`，并说明 `tensorPower` 与 `atg_compare.tensor_power` 的一致性；纯有限和展开，规模小。
3. 证明 `IsWitness` 的字段投影引理（纯定义展开）和 `ModularLE` 的传递性等**只属于 Lemma 5.2 的代数部分**；不要把 Lemma 5.3 之后的谱/几何内容排进近期承诺。
4. 若要改 height 口径以便直接复用 Python 检查器，可另加一个 `PyHeightLE q h`（按 `max(log2 den, ceilLog2 |num|)`）并证明与 `DyadicHeightLE` 的因子 2 关系，而不是改主定义。

---

### 抽取编译记录

- 2026-12-21：从本文件抽取代码块（324 行）→ 临时文件 `atg_definition_layer_from_md.lean` → 在 `default-workspace/lean/mathlib4` 下运行 `lake env lean`：**输出为空**（无 error、无 warning）。
- 与先前编译过的临时候选文件做字符串比较：`identical = True`。
- 复跑 `#print axioms modularLE_refl / modularLE_zero / dyadicHeight_le_iff / restrict_diag_one`：都只有 `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`。
- 抽取脚本只是用于验证本 md 的工具，放在工作区临时目录，不属于交付物；交付物只有本文件。
