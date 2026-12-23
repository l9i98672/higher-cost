# Dec 14 论文标量预热：`ℚ` 上的 p-adic 局部绝对值与乘积公式

- 任务板：`task-48`（owner：`atg-general-y`）
- 日期：2026-12-23
- 输入（只读）：`tmp/atg/simultaneous_adelic_main.tex`（OpenAI 2026-12-14《Simultaneous adelic comparison and arithmetic tensor geometry》，第 93–103、189–195、243–244 行）、`higher-cost/SIMULTANEOUS_ADELIC_NOTES.md`、主库其余 ATG 文件（未改动）。
- **一句话结论**：**标量预热形式化完成并编译通过**。在 `namespace ATG.AdelicPrelude` 中用 Mathlib 的 `padicValRat` 定义了有理数的 `p`-adic 局部绝对值 `padicAbs p q = p ^ (-(padicValRat p q))`（满足 `|p|_p = p⁻¹`），证明了整数与非零有理数的**有限素数乘积公式** `|q|_∞ · ∏_{p | num·den} |q|_p = 1`（等价形式 `∏ |q|_p = |q|_∞⁻¹`）、它的**对数形式** `log|q|_∞ + ∑_p -v_p(q) log p = 0`，以及 Dec 14 论文中的**标量等式** `-log |c|_∞ + ∑_p -log |c|_p = 0`（有限和版本与 `∑' p : Nat.Primes` 的 `tsum` 版本）。全部代码**无 `sorry`、无 `axiom`、无 `admit`、无 `native_decide`**，Lean 4.36.0 + Mathlib v4.36.0 下 `lean AdelicPrelude.lean` 退出码 0、输出为空（330 行）。**没有**触碰主 Theorem 1.3 的 `H`、局部概率律 `P_λ`、期望或数域位点权重。工作区内**只新增本报告文件**；未改主 lean 文件或 `lakefile.toml`。

---

## 1. 论文中的标量陈述（对照源文）

- 第 93–103 行（引言）：对整数矩阵 `T`（秩 `q>0`，Smith 因子 `d_j`），写 `|p|_p = p^{-1}`，则
  `∑_p log(q / ∑_{j=1}^q |d_j|_p^λ) ≤ λ log ‖T‖_F`；
  “At finite scale each Smith factor contributes `p^{-λ ord_p(d_j)}`. **For a scalar the inequality is the product formula.**”
- 第 189–195 行：`v | p` 处的局部泛函使用赋值 `−λ log|·|_v`，且 `|p|_v = p^{-1}`。
- 第 243–244 行：“For an integral scalar `c ≠ 0` the loss is `−λ log|c|_v`, giving **equality in the sum by the product formula**.”

即对标量 `c ∈ ℚ^×`，各局部损失之和为 `∑_v (−log|c|_v) = 0`（λ=1；λ>0 时乘以 λ 即可）。本报告把这部分标量底座完整形式化，但不涉及 `H`、概率律或 Theorem 1.3 的整体陈述。

---

## 2. 定义与已证定理（`namespace ATG.AdelicPrelude`，330 行，完整代码见 §6）

代码只 `import Mathlib`；`open Classical`。`padicValRat : ℕ → ℚ → ℤ` 取自 Mathlib（`padicValRat_def p q : padicValRat p q = ↑(padicValInt p q.num) - ↑(multiplicity p q.den)`），其乘法/除法/逆/整数/自然数取值的引理见 `Mathlib.NumberTheory.Padics.PadicVal.Basic`。

| # | Lean 名称 | 陈述（简写） | 作用 |
|---|---|---|---|
| 1 | `padicAbs (p : ℕ) (q : ℚ) : ℝ` | `(p : ℝ) ^ (-(padicValRat p q))` | `p`-adic 局部绝对值；`padicAbs_self` 证 `|p|_p = (p:ℝ)⁻¹` |
| 2 | `archAbs (q : ℚ) : ℝ` | `|(q : ℝ)|` | 阿基米德绝对值 |
| 3 | `padicAbs_pos`, `padicAbs_ne_zero` | `0 < p → 0 < padicAbs p q`；`padicAbs p q ≠ 0` | 丢番图性质 |
| 4 | `padicAbs_zero`, `padicAbs_one`, `padicAbs_neg` | `padicAbs p 0 = 1`（约定见 §4），`padicAbs p 1 = 1`，`padicAbs p (-q) = padicAbs p q` | 基本值 |
| 5 | `padicAbs_mul`, `padicAbs_inv`, `padicAbs_div` | 对素数 `p` 与非零 `q,r`：`|qr|_p = |q|_p |r|_p`；`|q⁻¹|_p = |q|_p⁻¹`；`|q/r|_p = |q|_p/|r|_p` | 局部乘性 |
| 6 | `padicValRat_of_int_eq_multiplicity`, `padicValRat_of_nat_eq_multiplicity` | `padicValRat p (n:ℚ) = (multiplicity p n.natAbs : ℤ)`；`padicValRat p (d:ℚ) = (multiplicity p d : ℤ)` | 数值 ↔ 素因子重数 |
| 7 | `padicAbs_self` | 素数 `p`：`padicAbs p (p:ℚ) = (p:ℝ)⁻¹`，即论文的 `|p|_p = p^{-1}` | 归一化核验 |
| 8 | `padicAbs_int_eq_one_of_not_dvd`, `padicAbs_nat_eq_one_of_not_dvd` | 素数 `p ∤ n` 时 `padicAbs p (n:ℚ) = 1`；`p ∤ d` 时 `padicAbs p (d:ℚ) = 1` | 有限支撑 |
| 9 | `prod_padicAbs_int` | `n ≠ 0 → ∏ p ∈ n.natAbs.primeFactors, padicAbs p (n:ℚ) = ((n.natAbs : ℝ))⁻¹` | 整数乘积公式 |
| 10 | `prod_padicAbs_rat` | `q ≠ 0 → |(q:ℝ)| * ∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p q = 1` | **有限素数乘积公式** |
| 11 | `prod_padicAbs_rat_eq_inv` | `∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p q = (|(q:ℝ)|)⁻¹` | 等价形式 |
| 12 | `log_product_formula` | `q ≠ 0 → Real.log |(q:ℝ)| + ∑ p ∈ P(q), (-(padicValRat p q : ℝ) * Real.log p) = 0` | **对数乘积公式** |
| 13 | `scalar_adelic_sum_zero` | `q ≠ 0 → -Real.log |(q:ℝ)| + ∑ p ∈ P(q), -Real.log (padicAbs p q) = 0` | **标量 adelic 等式 `∑_v -log|c|_v = 0`**（有限和） |
| 14 | `scalar_adelic_sum_zero_archAbs` | 同上，用 `archAbs q` 写无穷位 | 记号变体 |
| 15 | `scalar_adelic_tsum_zero` | `q ≠ 0 → -Real.log |(q:ℝ)| + ∑' p : Nat.Primes, -Real.log (padicAbs (p:ℕ) q) = 0` | **全素数 `tsum` 版本**（被加项有限支撑） |

其中记号 `P(q) := (q.num.natAbs * q.den).primeFactors`（`q.num/q.den` 为既约分数）。对 `p ∉ P(q)`，`padicValRat p q = 0`、`padicAbs p q = 1`、`-log |q|_p = 0`，所以 `scalar_adelic_sum_zero` 中的有限和确实等于“所有有限位点之和”（无穷多个 1 的项贡献 0）；`scalar_adelic_tsum_zero` 用 `tsum_eq_sum` 把 `∑' p : Nat.Primes` 显式化为同一有限和。这就给出了论文第 243–244 行的标量等式 `∑_v -log|c|_v = 0` 在 `ℚ` 上的精确形式（无穷位 + 全部素数位）。

### 2.1 关键陈述原文

```lean
noncomputable def padicAbs (p : ℕ) (q : ℚ) : ℝ :=
  (p : ℝ) ^ (-(padicValRat p q))

lemma padicAbs_self {p : ℕ} (hp : Nat.Prime p) : padicAbs p (p : ℚ) = (p : ℝ)⁻¹

theorem prod_padicAbs_rat {q : ℚ} (hq : q ≠ 0) :
    |(q : ℝ)| * ∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p q = 1

theorem log_product_formula {q : ℚ} (hq : q ≠ 0) :
    Real.log |(q : ℝ)| + ∑ p ∈ (q.num.natAbs * q.den).primeFactors,
      -(padicValRat p q : ℝ) * Real.log (p : ℝ) = 0

theorem scalar_adelic_sum_zero {q : ℚ} (hq : q ≠ 0) :
    -Real.log |(q : ℝ)| + ∑ p ∈ (q.num.natAbs * q.den).primeFactors,
      -Real.log (padicAbs p q) = 0

theorem scalar_adelic_tsum_zero {q : ℚ} (hq : q ≠ 0) :
    -Real.log |(q : ℝ)| + ∑' p : Nat.Primes, -Real.log (padicAbs (p : ℕ) q) = 0
```

---

## 3. 证明要点

1. **局部乘性**：`padicValRat.mul`（Mathlib，需 `[Fact p.Prime]`）给 `v_p(qr) = v_p(q)+v_p(r)`，取负指数后用 `zpow_add₀ (p ≠ 0)` 得 `padicAbs_mul`；`padicValRat.inv` 与 `zpow_neg`、`inv_inv` 给 `padicAbs_inv`；除法由 `q/r = q * r⁻¹` 得 `padicAbs_div`。
2. **整数的 `p`-进值**：`padicValRat.of_int`、`padicValInt.of_ne_one_ne_zero`、`Int.multiplicity_natAbs` 给 `padicValRat p (n:ℚ) = (multiplicity p n.natAbs : ℤ)`；对自然数用 `padicValRat.of_nat`。若 `p ∤ n`，`multiplicity_eq_zero_of_not_dvd` 给重数 0，从而 `padicAbs p n = 1`。
3. **整数乘积公式**：用 Mathlib 的 `Nat.prod_primeFactors_pow_factorization (hn : n.natAbs ≠ 0)`：`|n| = ∏_{p | |n|} p ^ v_p(|n|)`；而 `padicAbs p n = (p ^ v_p(|n|))⁻¹`（`Nat.factorization_def` 把 `factorization` 换成 `multiplicity`，再用 `zpow_neg`、`zpow_natCast`）；用 `Finset.prod_inv_distrib` 取逆即得 `∏_p padicAbs p n = |n|⁻¹`。
4. **有理数乘积公式**：写 `q = q.num / q.den`（既约，`Rat.num_div_den`；`q.num.natAbs` 与 `q.den` 互素：`Rat.reduced`）。由 `Nat.primeFactors_mul`，`P(q) = P(num) ∪ P(den)`。在 `P(q)` 上 `padicAbs p q = padicAbs p (q.num:ℚ) / padicAbs p (q.den:ℚ)`（`padicAbs_div`）。分子乘积中，对 `p ∈ P(q) \ P(num)` 的 `p` 有 `p | q.den`，若它同时整除 `q.num.natAbs` 就与 `Rat.reduced` 矛盾（`Nat.dvd_gcd` 与 `hcop.gcd_eq_one` 得 `p | 1`，与 `Nat.Prime.not_dvd_one` 矛盾），故 `padicAbs p (q.num:ℚ) = 1`，用 `Finset.prod_subset` 把乘积缩到 `P(num)` 上，得 `|q.num.natAbs|⁻¹`；分母同理得 `|q.den|⁻¹`。于是
   `∏_{p∈P(q)} |q|_p = (q.num.natAbs)⁻¹ / (q.den)⁻¹ = q.den / q.num.natAbs = |q|⁻¹`，因为 `|(q:ℝ)| = |q.num|/q.den = q.num.natAbs/q.den`（`Rat.cast_def`, `abs_div`, `abs_of_pos`）。乘以 `|(q:ℝ)|` 得 1。
5. **对数形式**：对 `prod_padicAbs_rat` 两边取 `Real.log`；用 `Real.log_mul`（`|q| ≠ 0` 且乘积非零，后者由 `Finset.prod_ne_zero_iff` 与 `padicAbs_pos`）、`Real.log_prod`、`Real.log_zpow` 得 `log|q| + ∑_p v_p(q)⁻¹ 的对数 = 0`，逐项化为 `-(v_p(q):ℝ) * Real.log p`。
6. **标量 adelic 等式**：`scalar_adelic_sum_zero` 将上式各项取负（`← Finset.sum_neg_distrib`、`← neg_add`）；`scalar_adelic_tsum_zero` 取有限集合 `s = P(q).attach.image (fun p => ⟨p.1, prime_of_mem⟩ : Nat.Primes)`，对 `p ∉ s` 证明 `padicAbs p.1 q = 1`（用 `∤` 的乘法分解与 8），再用 `tsum_eq_sum`、`Finset.sum_image`、`Finset.sum_attach` 化回有限和。

---

## 4. 精确边界与未做部分

**已做**：`ℚ` 上全部非零标量的 p-adic 局部绝对值、乘性/逆/除法、整除性消失、整数与有理数有限素数乘积公式、对数形式、`∑_v -log|c|_v = 0` 的有限和与全素数 `tsum` 两种写法。这只依赖 Mathlib 的 `padicValRat`（底层为 `padicValInt` 与 `multiplicity`）与本项目无关，是自包含标量底座。

**没做（超出 task-48，或需要更大工程）**：

1. **没有形式化 Dec 14 的 Theorem 1.3 或其 `H`／局部概率律 `P_λ`／期望亏损**：本文件只含标量恒等式；`SIMULTANEOUS_ADELIC_NOTES.md` 第 14–53 行列出的主定理依赖（几何张量泛函、每个素数上的 Borel 概率律、数域嵌入平均高度等）均未触及。也不声称完成 Theorem 1.3。
2. **只做了 `ℚ`**：没有做一般数域 `K` 的位点、归一化权重 `n_v = [K_v:ℚ_{v_0}]/[K:ℚ]`、非阿基米德/阿基米德位的统一；没有定义 `ℚ_p`、`ℝ`、`ℂ` 局部域本身或 `v | p` 的位点关系。乘积公式只在有理数域上（论文 Theorem 1.3 的标量情形先在 `ℚ` 上验证）。
3. **零点约定**：对 `q = 0`，`padicValRat p 0 = 0`，所以本文件的 `padicAbs p 0 = 1`（junk 值），而论文的零张量绝对值是 0；所有定理都带 `hq : q ≠ 0`。没有形式化 `q = 0` 的 `|0|_v = 0`。
4. **λ 缩放**：论文的损失是 `-λ log|c|_v`（λ > 0）。本文件写的是 λ=1 的 `-log|c|_v`；对任意 `λ : ℝ`，`-λ log|q|_∞ + ∑_p -λ log|q|_p = 0` 可由现有等式乘以 λ 立即得到，但未单独加这个推论。
5. **没有修改主 lean 文件或 `lakefile.toml`**：`AdelicPrelude.lean` 未加入 `higher-cost/lean`。并入时把 §6 原样存为 `higher-cost/lean/AdelicPrelude.lean`，在 `lakefile.toml` 的 `defaultTargets` 与 `[[lean_lib]]` 加入 `AdelicPrelude` 即可（只 `import Mathlib`）。

---

## 5. 编译与公理检查记录（证据）

- 环境：Lean 4.36.0（`C:\Users\李\AppData\Local\lean\4.36.0\bin\lean.exe`），Mathlib v4.36.0（`C:\Users\李\Documents\deepseek-harness\default-workspace\lean\mathlib4`）。
- 临时编译目录：`%TEMP%\atg_adelic_prelude`（不属于交付物）；将 §6 的代码原样存为 `AdelicPrelude.lean`，用显式 `LEAN_PATH`（临时目录 + Mathlib 与各包的 `.lake/build/lib/lean`）直接调用 `lean`。
- 复现命令（PowerShell，`$tmp` 为临时目录、`$m` 为 Mathlib 根目录）：

```powershell
$paths = @($tmp, "$m\.lake\build\lib\lean")
Get-ChildItem "$m\.lake\packages" -Directory | ForEach-Object {
  $p = Join-Path $_.FullName '.lake\build\lib\lean'
  if (Test-Path $p) { $paths += $p }
}
$env:LEAN_PATH = ($paths -join ';')
Push-Location $tmp
lean AdelicPrelude.lean                       # exit 0，stdout/stderr 均为空
lean -o AdelicPrelude.olean AdelicPrelude.lean # exit 0，stdout/stderr 均为空
Pop-Location
```

- 结果（2026-12-23）：
  - `lean AdelicPrelude.lean`：**exit 0，输出为空（无 error、无 warning）**；文件 **330 行**。
  - `Select-String -Pattern '\b(sorry|axiom|admit|native_decide)\b' AdelicPrelude.lean`：**0 条匹配**。
  - 从本报告 §6 原样抽取代码块存为新的 `AdelicPrelude.lean` 重新编译：**exit 0，输出为空**；随后 `import AdelicPrelude` 的 `Axioms.lean` 检查通过。
  - 公理检查（对全部 22 个声明逐条 `#print axioms`，包括 `padicAbs`、`archAbs`、`padicAbs_mul`、`padicAbs_div`、`padicAbs_self`、`prod_padicAbs_int`、`prod_padicAbs_rat`、`prod_padicAbs_rat_eq_inv`、`log_product_formula`、`scalar_adelic_sum_zero`、`scalar_adelic_sum_zero_archAbs`、`scalar_adelic_tsum_zero` 等）：**全部只依赖** `[propext, Classical.choice, Quot.sound]`，无自定义 axiom，也无 `Lean.ofReduceBool` / `sorryAx`。
- 工作区改动：只新增 `higher-cost/atg-team/adelic-prelude-attempt.md`（本文件）；`git status --short` 仅此一项，未改任何主 lean 文件或 `lakefile.toml`。

---

## 6. 完整可编译 Lean 代码（`AdelicPrelude.lean`，330 行，原样取自实际编译的文件）

```lean
import Mathlib

/-!
# Scalar adelic prelude: `p`-adic absolute values and the product formula for `ℚ`

Companion Lean source for task-48 (see `higher-cost/atg-team/adelic-prelude-attempt.md`).
Using Mathlib's `padicValRat`, this defines the local absolute values
`padicAbs p q = p ^ (-padicValRat p q)` (normalised so that `|p|_p = p⁻¹`) and proves:

* multiplicativity / division / inverse formulas for `padicAbs`;
* the finite-prime product formula for nonzero rationals:
  `|q|_∞ * ∏_{p | num * den} |q|_p = 1`, equivalently
  `∏_{p | num * den} |q|_p = |q|_∞⁻¹`;
* its logarithmic form `log |q|_∞ + ∑_p -v_p(q) log p = 0`;
* the scalar equality `-log |c|_∞ + ∑_p -log |c|_p = 0` appearing in the Dec 14 paper.

It does **not** touch Theorem 1.3's global `H` or the local probability laws.
-/

open Classical
set_option linter.unusedSectionVars false

namespace ATG.AdelicPrelude

/-! ## 1. Definitions and basic properties -/

/-- The `p`-adic absolute value of a rational `q`, normalised by `|p|_p = p⁻¹`:
`|q|_p = p ^ (-padicValRat p q)`.  (For `q = 0` this takes the junk value `1`;
all theorems below assume `q ≠ 0`.) -/
noncomputable def padicAbs (p : ℕ) (q : ℚ) : ℝ :=
  (p : ℝ) ^ (-(padicValRat p q))

/-- The archimedean absolute value of a rational. -/
noncomputable def archAbs (q : ℚ) : ℝ := |(q : ℝ)|

lemma padicAbs_pos {p : ℕ} (hp : 0 < p) (q : ℚ) : 0 < padicAbs p q := by
  unfold padicAbs
  exact zpow_pos (by exact_mod_cast hp) _

lemma padicAbs_ne_zero {p : ℕ} (hp : 0 < p) (q : ℚ) : padicAbs p q ≠ 0 :=
  ne_of_gt (padicAbs_pos hp q)

@[simp] lemma padicAbs_zero (p : ℕ) : padicAbs p 0 = 1 := by
  simp [padicAbs]

@[simp] lemma padicAbs_one (p : ℕ) : padicAbs p 1 = 1 := by
  simp [padicAbs]

lemma padicAbs_neg (p : ℕ) (q : ℚ) : padicAbs p (-q) = padicAbs p q := by
  simp [padicAbs]

lemma padicAbs_mul {p : ℕ} (hp : Nat.Prime p) {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) :
    padicAbs p (q * r) = padicAbs p q * padicAbs p r := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  unfold padicAbs
  rw [padicValRat.mul hq hr, neg_add, zpow_add₀ (by exact_mod_cast hp.ne_zero)]

lemma padicAbs_inv {p : ℕ} (hp : Nat.Prime p) (q : ℚ) :
    padicAbs p q⁻¹ = (padicAbs p q)⁻¹ := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  unfold padicAbs
  rw [padicValRat.inv q, neg_neg, zpow_neg, inv_inv]

lemma padicAbs_div {p : ℕ} (hp : Nat.Prime p) {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) :
    padicAbs p (q / r) = padicAbs p q / padicAbs p r := by
  rw [div_eq_mul_inv, div_eq_mul_inv, padicAbs_mul hp hq (inv_ne_zero hr), padicAbs_inv hp r]

/-! ## 2. Valuations of integers and naturals -/

/-- For an integer `n`, `padicValRat p (n : ℚ)` is the multiplicity of `p` in
`|n|`. -/
lemma padicValRat_of_int_eq_multiplicity {p : ℕ} (n : ℤ) :
    padicValRat p (n : ℚ) = (multiplicity p n.natAbs : ℤ) := by
  rw [padicValRat.of_int, padicValInt.of_ne_one_ne_zero, Int.multiplicity_natAbs]

/-- For a natural `d`, `padicValRat p (d : ℚ)` is the multiplicity of `p` in `d`. -/
lemma padicValRat_of_nat_eq_multiplicity (p d : ℕ) :
    padicValRat p (d : ℚ) = (multiplicity p d : ℤ) := by
  rw [padicValRat.of_nat]

/-- Normalisation: `|p|_p = p⁻¹` for a prime `p`. -/
lemma padicAbs_self {p : ℕ} (hp : Nat.Prime p) : padicAbs p (p : ℚ) = (p : ℝ)⁻¹ := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  unfold padicAbs
  rw [padicValRat_of_nat_eq_multiplicity p p, Nat.Prime.multiplicity_self]
  simp

/-- An integer not divisible by `p` has `|n|_p = 1`. -/
lemma padicAbs_int_eq_one_of_not_dvd {p : ℕ} {n : ℤ}
    (hnd : ¬ p ∣ n.natAbs) : padicAbs p (n : ℚ) = 1 := by
  have hval : padicValRat p (n : ℚ) = 0 := by
    rw [padicValRat_of_int_eq_multiplicity n]
    have h0 : multiplicity p n.natAbs = 0 := multiplicity_eq_zero_of_not_dvd hnd
    rw [h0]
    simp
  unfold padicAbs
  rw [hval]
  simp

/-- A natural not divisible by `p` has `|d|_p = 1`. -/
lemma padicAbs_nat_eq_one_of_not_dvd {p d : ℕ} (hnd : ¬ p ∣ d) :
    padicAbs p (d : ℚ) = 1 := by
  have hval : padicValRat p (d : ℚ) = 0 := by
    rw [padicValRat_of_nat_eq_multiplicity p d]
    have h0 : multiplicity p d = 0 := multiplicity_eq_zero_of_not_dvd hnd
    rw [h0]
    simp
  unfold padicAbs
  rw [hval]
  simp

/-! ## 3. Product formula for nonzero integers -/

/-- For a nonzero integer `n`, the product of `|n|_p` over the prime divisors of
`|n|` equals `|n|⁻¹`. -/
theorem prod_padicAbs_int {n : ℤ} (hn : n ≠ 0) :
    (∏ p ∈ n.natAbs.primeFactors, padicAbs p (n : ℚ)) = ((n.natAbs : ℝ))⁻¹ := by
  have hnabs : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hprod : (n.natAbs : ℝ) =
      ∏ p ∈ n.natAbs.primeFactors, (p : ℝ) ^ (n.natAbs.factorization p) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hnabs)
  have hterm : ∀ p ∈ n.natAbs.primeFactors,
      padicAbs p (n : ℚ) = ((p : ℝ) ^ n.natAbs.factorization p)⁻¹ := by
    intro p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    unfold padicAbs
    rw [padicValRat_of_int_eq_multiplicity n, ← Nat.factorization_def n.natAbs hpp,
      zpow_neg, zpow_natCast]
  rw [Finset.prod_congr rfl hterm, Finset.prod_inv_distrib, ← hprod]

/-! ## 4. Product formula for nonzero rationals -/

/-- The finite-prime product formula for nonzero rationals:
`|q|_∞ * ∏_{p | q.num * q.den} |q|_p = 1`. -/
theorem prod_padicAbs_rat {q : ℚ} (hq : q ≠ 0) :
    |(q : ℝ)| * ∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p q = 1 := by
  have hn : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hnabs : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hd : q.den ≠ 0 := (Rat.den_pos q).ne'
  have hP : (q.num.natAbs * q.den).primeFactors =
      q.num.natAbs.primeFactors ∪ q.den.primeFactors :=
    Nat.primeFactors_mul hnabs hd
  have hcop : q.num.natAbs.Coprime q.den := Rat.reduced q
  have hqabs : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, abs_div]
    have hdenpos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast Rat.den_pos q
    rw [abs_of_pos hdenpos]
    congr 1
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hterm : ∀ p ∈ (q.num.natAbs * q.den).primeFactors,
      padicAbs p q = padicAbs p (q.num : ℚ) / padicAbs p (q.den : ℚ) := by
    intro p hp
    have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hqnum : ((q.num : ℚ)) ≠ 0 := by exact_mod_cast hn
    have hqden : ((q.den : ℚ)) ≠ 0 := by exact_mod_cast hd
    calc padicAbs p q = padicAbs p ((q.num : ℚ) / (q.den : ℚ)) := by
          rw [Rat.num_div_den q]
      _ = padicAbs p (q.num : ℚ) / padicAbs p (q.den : ℚ) :=
          padicAbs_div (p := p) (q := ((q.num : ℚ))) (r := ((q.den : ℚ))) hpp hqnum hqden
  have hPprod : ∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p q =
      (∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p (q.num : ℚ)) /
        (∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p (q.den : ℚ)) := by
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
  have hsubN : q.num.natAbs.primeFactors ⊆ (q.num.natAbs * q.den).primeFactors := by
    rw [hP]
    exact Finset.subset_union_left
  have hdropN : ∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p (q.num : ℚ) =
      ∏ p ∈ q.num.natAbs.primeFactors, padicAbs p (q.num : ℚ) := by
    symm
    refine Finset.prod_subset hsubN (fun p hpP hpn => ?_)
    have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hpP).1
    have hpd : p ∈ q.den.primeFactors := by
      have hmem := hpP
      rw [hP] at hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact absurd h hpn
      · exact h
    have hpdiv_d : p ∣ q.den := (Nat.mem_primeFactors.mp hpd).2.1
    have hnotdiv : ¬ p ∣ q.num.natAbs := by
      intro hpdiv_n
      have hgcd : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hpdiv_n hpdiv_d
      rw [hcop.gcd_eq_one] at hgcd
      exact hpp.not_dvd_one hgcd
    exact padicAbs_int_eq_one_of_not_dvd hnotdiv
  have hsubD : q.den.primeFactors ⊆ (q.num.natAbs * q.den).primeFactors := by
    rw [hP]
    exact Finset.subset_union_right
  have hdropD : ∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p (q.den : ℚ) =
      ∏ p ∈ q.den.primeFactors, padicAbs p (q.den : ℚ) := by
    symm
    refine Finset.prod_subset hsubD (fun p hpP hpd => ?_)
    have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hpP).1
    have hpn : p ∈ q.num.natAbs.primeFactors := by
      have hmem := hpP
      rw [hP] at hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact h
      · exact absurd h hpd
    have hpdiv_n : p ∣ q.num.natAbs := (Nat.mem_primeFactors.mp hpn).2.1
    have hnotdiv : ¬ p ∣ q.den := by
      intro hpdiv_d
      have hgcd : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hpdiv_n hpdiv_d
      rw [hcop.gcd_eq_one] at hgcd
      exact hpp.not_dvd_one hgcd
    exact padicAbs_nat_eq_one_of_not_dvd hnotdiv
  have hN : ∏ p ∈ q.num.natAbs.primeFactors, padicAbs p (q.num : ℚ) =
      ((q.num.natAbs : ℝ))⁻¹ := prod_padicAbs_int hn
  have hD : ∏ p ∈ q.den.primeFactors, padicAbs p (q.den : ℚ) = ((q.den : ℝ))⁻¹ := by
    have h := prod_padicAbs_int (n := (q.den : ℤ)) (by exact_mod_cast hd)
    simpa using h
  have hval : ∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p q =
      ((q.num.natAbs : ℝ))⁻¹ / ((q.den : ℝ))⁻¹ := by
    rw [hPprod, hdropN, hdropD, hN, hD]
  have hdens : ((q.den : ℝ)) ≠ 0 := by exact_mod_cast hd
  have hnums : (q.num.natAbs : ℝ) ≠ 0 := by exact_mod_cast hnabs
  rw [hval, hqabs]
  field_simp

/-- Equivalent form: `∏_{p | num * den} |q|_p = |q|_∞⁻¹`. -/
theorem prod_padicAbs_rat_eq_inv {q : ℚ} (hq : q ≠ 0) :
    ∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p q = (|(q : ℝ)|)⁻¹ := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have h := prod_padicAbs_rat hq
  field_simp [abs_ne_zero.mpr hq0] at h ⊢
  rw [← h]

/-! ## 5. Logarithmic form and the scalar adelic equality -/

/-- Logarithmic product formula: `log |q|_∞ + ∑_{p | num * den} -v_p(q) log p = 0`. -/
theorem log_product_formula {q : ℚ} (hq : q ≠ 0) :
    Real.log |(q : ℝ)| + ∑ p ∈ (q.num.natAbs * q.den).primeFactors,
      -(padicValRat p q : ℝ) * Real.log (p : ℝ) = 0 := by
  have h := congrArg Real.log (prod_padicAbs_rat hq)
  rw [Real.log_one] at h
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hprod_ne : (∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp =>
      padicAbs_ne_zero (Nat.Prime.pos (Nat.mem_primeFactors.mp hp).1) q)
  rw [Real.log_mul (abs_ne_zero.mpr hq0) hprod_ne,
    Real.log_prod (fun p hp =>
      padicAbs_ne_zero (Nat.Prime.pos (Nat.mem_primeFactors.mp hp).1) q)] at h
  have hsum : ∑ p ∈ (q.num.natAbs * q.den).primeFactors, Real.log (padicAbs p q) =
      ∑ p ∈ (q.num.natAbs * q.den).primeFactors,
        -(padicValRat p q : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_congr rfl (fun p hp => ?_)
    unfold padicAbs
    rw [Real.log_zpow]
    push_cast
    ring
  rwa [hsum] at h

/-- The scalar equality of the Dec 14 paper: for a nonzero rational `c`,
`-log |c|_∞ + ∑_{p | num * den} -log |c|_p = 0` (the sum over all places, with
only finitely many nonzero terms; the archimedean place is separated out). -/
theorem scalar_adelic_sum_zero {q : ℚ} (hq : q ≠ 0) :
    -Real.log |(q : ℝ)| + ∑ p ∈ (q.num.natAbs * q.den).primeFactors,
      -Real.log (padicAbs p q) = 0 := by
  have h := log_product_formula hq
  have hsum : ∑ p ∈ (q.num.natAbs * q.den).primeFactors, -Real.log (padicAbs p q) =
      -∑ p ∈ (q.num.natAbs * q.den).primeFactors,
        -(padicValRat p q : ℝ) * Real.log (p : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    congr 1
    unfold padicAbs
    rw [Real.log_zpow]
    push_cast
    ring
  rw [hsum, ← neg_add, h, neg_zero]

/-- The same scalar equality written with `archAbs`. -/
theorem scalar_adelic_sum_zero_archAbs {q : ℚ} (hq : q ≠ 0) :
    -Real.log (archAbs q) + ∑ p ∈ (q.num.natAbs * q.den).primeFactors,
      -Real.log (padicAbs p q) = 0 :=
  scalar_adelic_sum_zero hq

/-- The scalar equality with the finite-prime sum written as a `tsum` over all
primes (the summand is finitely supported). -/
theorem scalar_adelic_tsum_zero {q : ℚ} (hq : q ≠ 0) :
    -Real.log |(q : ℝ)| + ∑' p : Nat.Primes, -Real.log (padicAbs (p : ℕ) q) = 0 := by
  classical
  let P := (q.num.natAbs * q.den).primeFactors
  let g : P → Nat.Primes := fun p => ⟨p.1, (Nat.mem_primeFactors.mp p.2).1⟩
  have hginj : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun z : Nat.Primes => z.1) h
  let s : Finset Nat.Primes := P.attach.image g
  have hterm_zero : ∀ p : Nat.Primes, p ∉ s → -Real.log (padicAbs (p : ℕ) q) = 0 := by
    intro p hp
    have hn : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
    have hnabs : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
    have hd : q.den ≠ 0 := (Rat.den_pos q).ne'
    have hPne : q.num.natAbs * q.den ≠ 0 := Nat.mul_ne_zero hnabs hd
    have hnot : p.1 ∉ P := by
      intro hpP
      apply hp
      refine Finset.mem_image.mpr ⟨⟨p.1, hpP⟩, Finset.mem_attach _ _, ?_⟩
      exact Subtype.ext rfl
    have hnotdvd : ¬ p.1 ∣ q.num.natAbs * q.den := by
      intro hdvd
      exact hnot (Nat.mem_primeFactors.mpr ⟨p.2, hdvd, hPne⟩)
    have hqnum : ((q.num : ℚ)) ≠ 0 := by exact_mod_cast hn
    have hqden : ((q.den : ℚ)) ≠ 0 := by exact_mod_cast hd
    have hA : padicAbs p.1 (q.num : ℚ) = 1 :=
      padicAbs_int_eq_one_of_not_dvd (fun h => hnotdvd (dvd_mul_of_dvd_left h _))
    have hB : padicAbs p.1 (q.den : ℚ) = 1 :=
      padicAbs_nat_eq_one_of_not_dvd (fun h => hnotdvd (dvd_mul_of_dvd_right h _))
    have hval : padicAbs p.1 q = 1 := by
      calc padicAbs p.1 q = padicAbs p.1 ((q.num : ℚ) / (q.den : ℚ)) := by
            rw [Rat.num_div_den q]
        _ = padicAbs p.1 (q.num : ℚ) / padicAbs p.1 (q.den : ℚ) :=
            padicAbs_div (p := p.1) (q := ((q.num : ℚ))) (r := ((q.den : ℚ))) p.2 hqnum hqden
        _ = 1 := by rw [hA, hB]; simp
    rw [hval]
    simp
  have ht : ∑' p : Nat.Primes, -Real.log (padicAbs (p : ℕ) q) =
      ∑ p ∈ s, -Real.log (padicAbs (p : ℕ) q) :=
    tsum_eq_sum hterm_zero
  have hs : ∑ p ∈ s, -Real.log (padicAbs (p : ℕ) q) =
      ∑ p ∈ P, -Real.log (padicAbs p q) := by
    dsimp only [s]
    rw [Finset.sum_image (f := fun p : Nat.Primes => -Real.log (padicAbs (p : ℕ) q))]
    · exact Finset.sum_attach P (fun p : ℕ => -Real.log (padicAbs p q))
    · intro a _ b _ h
      exact hginj h
  rw [ht, hs]
  exact scalar_adelic_sum_zero hq

end ATG.AdelicPrelude
```
