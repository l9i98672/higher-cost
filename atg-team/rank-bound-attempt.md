# ATG Theorem 2.1（rank bound）形式化尝试报告

> **Lead 核验（2026-12-21）**：已下载原论文的 LaTeX 源
> `tmp/atg/main.tex`。第 457–473 行明确写的是
> \((1-\epsilon^2)r\,(q-\log_2(1+\epsilon/\sqrt{1-\epsilon^2}))/(q+b)\)，
> 与证明推导的 \(s_0(q-L_0)/(q+b)\) 一致。下面 §3.2 的“印刷公式因子”疑点
> 是 PDF 文本抽取丢失分式分组造成的误读，已撤销；不是原文公式问题。
> 另外本报告中的 `rank_bound_no_high_error` 实际证明了更强的
> `rank Z ≥ (1-ε²)r`，故其显示界也成立。

- 任务板：`task-41`（owner：`atg-rank-attempt`）
- 日期：2026-12-21
- 输入：`higher-cost/atg-team/source-dependencies.md`、`higher-cost/atg-team/definition-layer.md`、`higher-cost/lean/ATGTensor.lean`（只读，未改动任何主 lean 文件）
- 原文核对：用 `pypdf 6.21.4` 重新抽取 `tmp/atg/paper.pdf` 第 6 页（PDF 页 = 印刷页 6），并对照 `tmp/atg/paper.txt` 第 245–285 行。
- **一句话结论**：**没有完成 Theorem 2.1 一般情形（`G ≠ 0`）的形式化**。但完成并实际编译了 7 个可复用的已证引理/特例；其中最强的一条是：**当 `Y` 的展平就是 `I_r`、divisible error `G = 0` 时，Theorem 2.1 的完整显示界已证明**（此时甚至不需要 `Z` 的 dyadic 假设）。下面全部 Lean 代码 **无 `sorry`、无 `axiom`**，在 Lean 4.36.0 + Mathlib v4.36.0 下 `lake env lean` 输出为空。

---

## 1. 原文陈述（p.6，Theorem 2.1: Rank under a norm error and a divisible error）

> Let `Y` be a product of shared indices. Suppose
> `Y = Z + G + E`, `Z ∈ 2^{-b} ℤ` entrywise, `G ∈ 2^q ℤ` entrywise, `‖E‖_F ≤ ε ‖Y‖_F`
> for integers `b ≥ 0`, `q ≥ 1` and `0 ≤ ε < 1`. Fix a cut and let `r` be the rank of the flattening of `Y`.
> Then the rank `R` of the flattening of `Z` satisfies
> `R ≥ ((1 − ε²) r q − log₂(1 + ε/√(1 − ε²))) / (q + b)`.

原文证明的两段结构（p.6，`paper.txt` L256–285）：
1. **选 block / 秩下界**：`Y` 的展平（删去零行列后）是 `J ⊗ I_r`，`‖Y‖_F² = r · (#blocks)`。误差按块分配，存在一个 block 使 `‖E₀‖_F² ≤ ε² r`。该 block 上 `B := Z₀ + G₀ = I_r − E₀`；若 `s = rank B`，则 `E₀` 在 `ker B` 上是恒等，用含 `ker B` 的正交基得 `s ≥ (1 − ε²) r > 0`。
2. **minor 的上下界**：取 `B` 的一个 `s × s` 非零 minor `D`。展开 `D`（按行从 `Z₀` 或 `G₀` 取）：多于 `R` 行来自 `Z₀` 的项为 0，其余项是 `2^{q(s−j)−bj}` 的整数倍，故 `|D| ≥ 2^{q(s−R)−bR}`。另一方面由 Frobenius 范数与"奇异值乘积 ≤ 均方根之幂"得 `|D| ≤ (1 + ε√(r/s))^s`。比较并解出 `R ≥ s(q − log₂(1 + ε√(r/s)))/(q+b)`；再用 `s ≥ (1−ε²)r`。

---

## 2. 已证并编译的 Lean 结果（全部无 sorry / axiom）

代码在 §5。按定理依赖顺序：

| # | Lean 名称 | 陈述（简写） | 对应原文 |
|---|---|---|---|
| 1 | `frobSq` / `frobSq_nonneg` / `frobSq_one` | `frobSq A := ∑ i, ∑ j, (A i j)^2`；`frobSq 1 = r` | Frobenius 范数的平方 |
| 2 | `sub_rank_le_frobSq_one_sub` | 对任意实 `r×r` 矩阵 `B`：`(r − rank B : ℝ) ≤ frobSq (1 − B)` | 第 1 步的秩下界：`B = I − E₀` 时即 `s ≥ (1 − ε²) r`（`frobSq E₀ ≤ ε² r`） |
| 3 | `rank_bound_no_high_error` | **特例（零 divisible error）**：`Y = I_r`、`G = 0`。若 `‖I − Z‖_F ≤ ε√r`（`0 ≤ ε < 1`），则 `(1−ε²)rq − log₂(1+ε/√(1−ε²))` 除以 `q+b` `≤ rank Z`（`q ≥ 1`、`b` 任意） | **Theorem 2.1 在 `Y = I_r`、`G = 0` 时的完整显示界** |
| 4 | `abs_det_le_frob` | 对实 `s×s` 矩阵 `A`（`s > 0`）：`|det A| ≤ (√(frobSq A) / √s)^s` | 第 2 步的 minor 上界（奇异值 / AM-GM） |
| 5 | `exists_submatrix_det_ne_zero` | 若实 `r×r` 矩阵 `B` 的 `rank B = s`，则存在单射 `row col : Fin s → Fin r` 使 `(B.submatrix row col).det ≠ 0` | 第 2 步"取 `B` 的一个 `s × s` 非零 minor" |
| 6 | `det_eq_sum_perm` / `det_add_eq_sum_powerset` | 行指标版 Leibniz 公式；`det (A + Bm) = ∑_{S ⊆ univ} det (行 i∈S 取 A、否则取 Bm 的矩阵)` | 第 2 步"按行多重线性展开" |
| 7 | `sqrt_pow_nat`、`toEuclideanLin_ofLp` | 两个小工具引理（`√(x^n) = (√x)^n`；`Matrix.toEuclideanLin B x` 的 `ofLp` 坐标 = `B *ᵥ x.ofLp`） | — |

### 2.1 关于第 3 条特例的精确说明

`rank_bound_no_high_error {r b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) {Z : Matrix (Fin r) (Fin r) ℝ} (hE : Real.sqrt (frobSq (1 - Z)) ≤ ε * Real.sqrt r) : ((1 - ε ^ 2) * (r : ℝ) * (q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) / ((q : ℝ) + (b : ℝ)) ≤ (Matrix.rank Z : ℝ)`

- 这是 Theorem 2.1 在 **`Y = I_r`（即单块情形：无内部指标，只有一个 `r` 维 crossing 共享指标；展平为 `I_r`）、`G = 0`、`b` 任意、`q ≥ 1`** 时的矩阵层陈述。
- `Z` 在本特例中甚至不需要先验是 dyadic：证明只用到 `‖I − Z‖_F ≤ ε√r`。证明 = `sub_rank_le_frobSq_one_sub`（给出 `rank Z ≥ (1−ε²)r`）+ 初等实数不等式（`L ≥ 0`、`q+b > 0`，故 `((1−ε²)rq − L)/(q+b) ≤ (1−ε²)r`）。
- 它**不是**定理 2.1 的一般情形；`G ≠ 0` 时 rank 的下界仍需 minor 的整除论证（§3）。

### 2.2 已证引理的含义与边界

- `sub_rank_le_frobSq_one_sub`：证明走的是"欧氏空间 + 正交基（`stdOrthonormalBasis`）"路线；令 `E = 1 − B`，`K = ker (Matrix.toEuclideanLin B)`，取 `K` 的标准正交基得列正交矩阵 `X`（`XᵀX = 1`、`EX = X`），用 Cauchy–Schwarz 得 `k² ≤ frobSq E · k`（`k = finrank K = r − rank B`）。无 `sorry`。
- `abs_det_le_frob`：对 `AᵀA` 用谱定理（`IsHermitian.det_eq_prod_eigenvalues`、`trace_eq_sum_eigenvalues`、`PosSemidef.eigenvalues_nonneg`）与 AM–GM（`Real.geom_mean_le_arith_mean`）。它正是原文"product of the singular values of their difference is bounded by the s-th power of the root mean square of those singular values"那一步，但没有用 `singularValues` API。
- `exists_submatrix_det_ne_zero`：由 `rank_eq_finrank_span_cols`、`exists_linearIndependent'` 抽出 `rank B` 个线性无关列，对转置再用一次；最后用 `Matrix.linearIndependent_row_iff` 与 `nonsingular_iff_det_ne_zero`。
- `det_add_eq_sum_powerset`：用行指标版 Leibniz 公式与 `Finset.prod_add` 证明；无 `sorry`。

---

## 3. 未证 / 未完成 / 阻塞

1. **一般 `G ≠ 0` 的 Theorem 2.1 未形式化**（这是本任务的主要未完成项）。还缺两块 Lean 代码：
   - **整除展开引理**（已写出思路与草稿，但草稿未通过编译验证，故不放进 §5 的"已编译代码"）：设 `R ≤ s`、`Z` 的 rank ≤ `R`、`Z` 元素是 `2^{-b}` 的整数倍、`G` 元素是 `2^q` 的整数倍，则 `det (Z + G)` 是整数乘以 `C := (2^b)^{-s} · (2^b · 2^q)^{s−R}`。做法：`det_add_eq_sum_powerset` 展开为按行子集 `S` 的和；`|S| > R` 的项为 0（这些行在 `Z` 的行空间里线性相关）；写成整数矩阵 `P_S`（行 `i∈S` 取 `Z` 的整数代表、否则取 `G` 的整数代表）后，每项形如 `(2^{-b})^s · (2^b 2^q)^{s−|S|} · (det P_S : ℝ)`，对 `|S| ≤ R` 可提出公共 `C`。**该引理的 Lean 版本尚未编译通过，不能宣称已证。**
   - **把以上拼成主定理**：由 `hE` 平方得 `frobSq (1 − Z − G) ≤ ε² r` → 取 `B = Z + G` → `s := rank B ≥ (1−ε²)r`；`R > s` 分支直接由 `rank Z = R ≥ s` 与 `L ≥ 0` 得证；`R ≤ s` 分支用 `exists_submatrix_det_ne_zero` 选 minor，再分别用（a）整除引理得下界 `|det B₀| ≥ C = 2^{q(s−R)−bR}`；（b）`abs_det_le_frob` + Frobenius 三角不等式（`B₀ = I_r.submatrix − E.submatrix`，子矩阵范数 ≤ 原范数，`frobSq (I.submatrix) ≤ s`）得上界 `|det B₀| ≤ (1 + ε√(r/s))^s`；两边取 `log₂` 得 `R ≥ s(q − L(s))/(q+b)`，`L(s) := log₂(1 + ε√(r/s))`。
2. **最后一步实数代数：原文印刷公式与我推得的界在 `(1−ε²)r > 1` 时不一致（待核对，未解决）**。由 `R ≥ s(q − L(s))/(q+b)` 与 `s ≥ s₀ := (1−ε²)r`：
   - 直接代入（`g(s) := s(q − L(s))`，在 `q > L0` 时 `g'(s) = q − L(s) + (1/ln2)·x/(2(1+x)) > 0`，`x = ε√(r/s)`）得到的是 `R ≥ s₀(q − L0)/(q+b)`（`L0 := log₂(1 + ε/√(1−ε²))`）。
   - 原文印刷的分子是 `s₀ q − L0`（不是 `s₀ q − s₀ L0`）。两者仅在 `s₀ ≤ 1`（或 `L0 = 0`）时由上式推出；`s₀ > 1` 时印刷的界更强，我**没有**从原文给出的这两条估计推出它。原文 "uses s ≥ (1−ε²)r both in that factor and outside it" 直读也只给 `s₀(q − L0)/(q+b)`。我未进一步确认是原文笔误/另有更强论证，还是需要别的不等式；这里只作为**未解决的核对点**记录，不宣称定理为假。（做过少量小参数随机搜索，未找到反例；不构成证据。）
3. **没有形式化"从一般 `Y`（共享指标乘积）的展平选 block"那一步**：本报告只在矩阵层工作（`Y = I_r` 或直接把 `Y` 当作 `r×r` 恒等矩阵）；`J ⊗ I_r` 分块、`‖Y‖_F² = r · #blocks`、存在好 block 的 averaging 均未形式化。队内 `ATGTensor.lean` 的 `tensorPower`/`directCopies`/`restrict`/`FrobeniusErrorLE` 定义也**没有**被本文件引用或桥接。
4. **`q, b, ε` 的边界/退化情形**：特例定理已包含 `r = 0`（`rank Z = 0`，右边 `−L/(q+b) ≤ 0`，可由 `linarith`/`div_nonpos_of_nonpos_of_nonneg` 补；当前代码未单独分 `r = 0`，它已被 `hr0`、`hE`、`h1ε` 等一般推理覆盖并通过编译）。一般情形的 `r = 0`、`s = 0` 退化分支尚未写。
5. 没有修改任何主 lean 文件（`ATGTensor.lean`、`BlockClosure.lean`、`lakefile.toml` 等均未动）；本md 之外未在工作区落盘任何文件。编译用的临时文件在 `%TEMP%\atg_rank_attempt\`，不属于交付物。

---

## 4. 建议的下一步（给 lead 排期）

1. 若要一块"可交付的证明型 ATG 小定理"：可直接采纳 §5 的 `rank_bound_no_high_error`（`Y=I_r, G=0` 特例，已编译）+ `sub_rank_le_frobSq_one_sub`。这与 lead 建议的最小特例方向一致，且比 `Y=Z=blockTensor` 的 `R=r=d` 情形更强：它保留了真实的 `ε` 与 `q,b` 显示界，而不只是 `d ≥ dq/(q+b)`。
2. 若继续一般化：先补 §3.1 的整除展开引理（可独立编译），再做主定理拼装。注意先与 lead 核对 §3.2 的公式问题。
3. 若只需要"能跑的最小块特例"且不想用 EuclideanSpace：`Y=Z=blockTensor d a b`、`G=E=0`、`ε=0` 情形 `d ≥ d q/(q+b)` 可用 `BlockClosure.blockTensor_rank` + `div_le_iff₀` 另写十几行（本次未写，因为 `rank_bound_no_high_error` 已覆盖更强结论）。

---

## 5. 完整 Lean 代码（已实际编译：Lean 4.36.0 + Mathlib v4.36.0，`lake env lean` 输出为空）

说明：下面这一整段与编译验证过的临时文件逐字相同（345 行）；`namespace ATG.RankBound`。编译方式：在 `lean/mathlib4` 目录下 `lake env lean <本段抽取出的 .lean 文件>`。

```lean
import Mathlib

open Matrix
open scoped RealInnerProductSpace

namespace ATG.RankBound

/-- Squared Frobenius norm of a real matrix. -/
noncomputable def frobSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j) ^ 2

lemma frobSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobSq A :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (A i j)))

lemma frobSq_one (r : ℕ) : frobSq (1 : Matrix (Fin r) (Fin r) ℝ) = r := by
  simp [frobSq, Matrix.one_apply]

lemma toEuclideanLin_ofLp {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin r)) :
    (Matrix.toEuclideanLin B x).ofLp = B *ᵥ x.ofLp := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Kernel bound: `r - rank B ≤ ‖1 - B‖_F^2` for a real `r × r` matrix `B`. -/
theorem sub_rank_le_frobSq_one_sub {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) :
    ((r - Matrix.rank B : ℕ) : ℝ) ≤ frobSq (1 - B) := by
  classical
  set E : Matrix (Fin r) (Fin r) ℝ := 1 - B with hE
  set T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    Matrix.toEuclideanLin B with hT
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := LinearMap.ker T with hK
  have hkerdim : (Module.finrank ℝ K : ℕ) = r - Matrix.rank B := by
    have h := LinearMap.finrank_range_add_finrank_ker T
    have hTeq : T = Matrix.toLin (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin r) ℝ).toBasis B := by
      rw [hT, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    have hrange : Module.finrank ℝ (LinearMap.range T) = Matrix.rank B := by
      rw [hTeq]
      exact (Matrix.rank_eq_finrank_range_toLin B
        (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin r) ℝ).toBasis).symm
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := by
      simp
    rw [← hK, hrange, hdim] at h
    omega
  let bk : OrthonormalBasis (Fin (Module.finrank ℝ K)) ℝ K := stdOrthonormalBasis ℝ K
  let X : Matrix (Fin r) (Fin (Module.finrank ℝ K)) ℝ := fun i a =>
    ((bk a : K) : EuclideanSpace ℝ (Fin r)).ofLp i
  have hker : ∀ a, B *ᵥ ((bk a : K) : EuclideanSpace ℝ (Fin r)).ofLp = 0 := by
    intro a
    have hmem : ((bk a : K) : EuclideanSpace ℝ (Fin r)) ∈ K := (bk a).2
    have h0 : T ((bk a : K) : EuclideanSpace ℝ (Fin r)) = 0 := LinearMap.mem_ker.mp hmem
    have h1 := congrArg WithLp.ofLp h0
    rw [hT, toEuclideanLin_ofLp] at h1
    simpa using h1
  have hEX : E * X = X := by
    ext i a
    have h1 : E *ᵥ (fun j => X j a) = fun j => X j a := by
      funext j
      have h := congrFun (hker a) j
      simp only [hE, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      rw [h]
      simp
    have h2 := congrFun h1 i
    rw [Matrix.mul_apply]
    exact h2
  have hinner : ∀ a b : Fin (Module.finrank ℝ K),
      ∑ i : Fin r, X i a * X i b = if a = b then (1 : ℝ) else 0 := by
    intro a b
    have h := (orthonormal_iff_ite.mp bk.orthonormal) a b
    rw [← h]
    simp only [Submodule.coe_inner]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, X]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hXX : Xᵀ * X = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.one_apply]
    exact hinner a b
  set P : Matrix (Fin r) (Fin r) ℝ := X * Xᵀ with hP
  have hPsymm : Pᵀ = P := by
    simp only [hP, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPP : P * P = P := by
    calc P * P = X * (Xᵀ * X) * Xᵀ := by
          simp only [hP, Matrix.mul_assoc]
      _ = P := by rw [hXX, Matrix.mul_one]
  have hfrobP : frobSq P = (Module.finrank ℝ K : ℝ) := by
    have hstep : frobSq P = (P * P).trace := by
      unfold frobSq Matrix.trace
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have hij : P j i = P i j := by
        have h := congrFun (congrFun hPsymm i) j
        simpa [Matrix.transpose_apply] using h
      rw [hij]; ring
    rw [hstep, hPP]
    have htr : (X * Xᵀ).trace = (Xᵀ * X).trace := Matrix.trace_mul_comm X Xᵀ
    rw [hP, htr, hXX, Matrix.trace_one, Fintype.card_fin]
  have htrEP : (E * P).trace = (Module.finrank ℝ K : ℝ) := by
    have h1 : Xᵀ * E * X = Xᵀ * X := by rw [Matrix.mul_assoc, hEX]
    have h2 : (Xᵀ * X).trace = (E * P).trace := by
      calc (Xᵀ * X).trace = (Xᵀ * E * X).trace := by rw [h1]
        _ = ((Xᵀ * E) * X).trace := by rw [Matrix.mul_assoc]
        _ = (X * (Xᵀ * E)).trace := Matrix.trace_mul_comm _ _
        _ = ((X * Xᵀ) * E).trace := by rw [← Matrix.mul_assoc]
        _ = (E * (X * Xᵀ)).trace := Matrix.trace_mul_comm _ _
        _ = (E * P).trace := by rw [hP]
    have h3 : (Xᵀ * X).trace = (Module.finrank ℝ K : ℝ) := by
      rw [hXX, Matrix.trace_one, Fintype.card_fin]
    exact h2.symm.trans h3
  have hsum1 : ∑ p : Fin r × Fin r, E p.1 p.2 * P p.2 p.1 = (E * P).trace := by
    rw [Fintype.sum_prod_type, Matrix.trace]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply]
  have hsum2 : ∑ p : Fin r × Fin r, P p.2 p.1 ^ 2 = frobSq P := by
    rw [Fintype.sum_prod_type]
    unfold frobSq
    rw [Finset.sum_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r × Fin r))
    (fun p => E p.1 p.2) (fun p => P p.2 p.1)
  have hcs' : ((Module.finrank ℝ K : ℝ)) ^ 2 ≤ frobSq E * (Module.finrank ℝ K : ℝ) := by
    rw [hsum1, htrEP, hsum2, hfrobP, Fintype.sum_prod_type] at hcs
    exact hcs
  have hk_le : (Module.finrank ℝ K : ℝ) ≤ frobSq E := by
    by_cases hk0 : (Module.finrank ℝ K : ℝ) = 0
    · rw [hk0]; exact frobSq_nonneg E
    · have hkpos : 0 < (Module.finrank ℝ K : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hk0)
      have h := hcs'
      have h' : (Module.finrank ℝ K : ℝ) * (Module.finrank ℝ K : ℝ) ≤ frobSq E * (Module.finrank ℝ K : ℝ) := by
        simpa [pow_two] using h
      exact le_of_mul_le_mul_right h' hkpos
  have : ((r - Matrix.rank B : ℕ) : ℝ) = (Module.finrank ℝ K : ℝ) := by rw [hkerdim]
  rw [this]
  exact hk_le

/-! ## The zero-high-error case `G = 0` of Theorem 2.1 for `Y = I_r` -/

/-- ATG Theorem 2.1 (p.6) in the special case where the flattening of `Y` is the
identity matrix `I_r` and the divisible error vanishes (`G = 0`).
The bound is the displayed bound of Theorem 2.1 with `q` any positive integer and
`b` any natural number (the parameters are irrelevant to the proof in this case). -/
theorem rank_bound_no_high_error {r b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z : Matrix (Fin r) (Fin r) ℝ}
    (hE : Real.sqrt (frobSq (1 - Z)) ≤ ε * Real.sqrt r) :
    ((1 - ε ^ 2) * (r : ℝ) * (q : ℝ) -
        Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) / ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have h1ε : 0 < 1 - ε ^ 2 := by nlinarith
  have hsqrtpos : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.mpr h1ε
  have hs : Real.sqrt (frobSq (1 - Z)) ^ 2 ≤ (ε * Real.sqrt r) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hE 2
  rw [Real.sq_sqrt (frobSq_nonneg _), mul_pow, Real.sq_sqrt hr0] at hs
  have hrk : Matrix.rank Z ≤ r := by simpa using Matrix.rank_le_card_width Z
  have hcast : ((r - Matrix.rank Z : ℕ) : ℝ) = (r : ℝ) - (Matrix.rank Z : ℝ) := by
    rw [Nat.cast_sub hrk]
  have hrank : (1 - ε ^ 2) * (r : ℝ) ≤ (Matrix.rank Z : ℝ) := by
    have h := sub_rank_le_frobSq_one_sub Z
    rw [hcast] at h
    nlinarith
  have hL : 0 ≤ Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2 := by
    apply div_nonneg _ (le_of_lt (Real.log_pos (by norm_num)))
    apply Real.log_nonneg
    have hnon : 0 ≤ ε / Real.sqrt (1 - ε ^ 2) := div_nonneg hε0 (le_of_lt hsqrtpos)
    linarith
  have hden : 0 < (q : ℝ) + (b : ℝ) := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hnum : (1 - ε ^ 2) * (r : ℝ) * (q : ℝ) -
      Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2 ≤
      (1 - ε ^ 2) * (r : ℝ) * ((q : ℝ) + (b : ℝ)) := by
    have hle : (1 - ε ^ 2) * (r : ℝ) * (q : ℝ) ≤
        (1 - ε ^ 2) * (r : ℝ) * ((q : ℝ) + (b : ℝ)) := by
      have : (0 : ℝ) ≤ (1 - ε ^ 2) * (r : ℝ) := mul_nonneg (le_of_lt h1ε) hr0
      nlinarith
    linarith
  calc ((1 - ε ^ 2) * (r : ℝ) * (q : ℝ) -
          Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) / ((q : ℝ) + (b : ℝ))
      ≤ (1 - ε ^ 2) * (r : ℝ) := by
        rw [div_le_iff₀ hden]
        exact hnum
    _ ≤ (Matrix.rank Z : ℝ) := hrank

/-! ## Determinant versus Frobenius norm (Hadamard-type bound via AM-GM) -/

private lemma sqrt_pow_nat {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, Real.sqrt (x ^ n) = Real.sqrt x ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), sqrt_pow_nat hx n, pow_succ]

/-- For a real `s × s` matrix: `|det A| ≤ (‖A‖_F / √s)^s`. This is the upper bound
used in the proof of ATG Theorem 2.1 ("product of singular values bounded by the
s-th power of the root mean square"). -/
theorem abs_det_le_frob {s : ℕ} (hs : 0 < s) (A : Matrix (Fin s) (Fin s) ℝ) :
    |A.det| ≤ (Real.sqrt (frobSq A) / Real.sqrt (s : ℝ)) ^ s := by
  classical
  set G : Matrix (Fin s) (Fin s) ℝ := Aᵀ * A with hGdef
  have hG : G.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self A
    have hEq : Aᴴ * A = G := by
      rw [hGdef]
      ext i j
      simp [Matrix.mul_apply]
    rwa [hEq] at h
  have hHerm : G.IsHermitian := hG.isHermitian
  have hsRpos : 0 < (s : ℝ) := by exact_mod_cast hs
  have hsRne : (s : ℝ) ≠ 0 := ne_of_gt hsRpos
  have hdet : G.det = A.det ^ 2 := by
    rw [hGdef, Matrix.det_mul, Matrix.det_transpose]; ring
  have htrace : G.trace = frobSq A := by
    rw [hGdef, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, frobSq]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have heig : ∀ i, 0 ≤ hHerm.eigenvalues i := fun i => hG.eigenvalues_nonneg i
  have hprod_nonneg : 0 ≤ ∏ i : Fin s, hHerm.eigenvalues i :=
    Finset.prod_nonneg (fun i _ => heig i)
  have hsum_eig : ∑ i : Fin s, hHerm.eigenvalues i = frobSq A := by
    rw [← htrace]; exact hHerm.trace_eq_sum_eigenvalues.symm
  have hdetprod : A.det ^ 2 = ∏ i : Fin s, hHerm.eigenvalues i := by
    rw [← hdet, hHerm.det_eq_prod_eigenvalues]
    exact Finset.prod_congr rfl (fun i _ => by simp)
  have hamgm : (∏ i : Fin s, hHerm.eigenvalues i) ≤ (frobSq A / (s : ℝ)) ^ s := by
    have h := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin s))
      (fun _ => (1 : ℝ)) (fun i => hHerm.eigenvalues i)
      (fun i _ => by norm_num) (by simpa using hsRpos) (fun i _ => heig i)
    simp only [one_mul, Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    have h' : ((∏ i : Fin s, hHerm.eigenvalues i) ^ ((s : ℝ)⁻¹)) ^ (s : ℝ) ≤
        ((∑ i : Fin s, hHerm.eigenvalues i) / (s : ℝ)) ^ (s : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hprod_nonneg _) h (le_of_lt hsRpos)
    have hleft : ((∏ i : Fin s, hHerm.eigenvalues i) ^ ((s : ℝ)⁻¹)) ^ (s : ℝ) =
        ∏ i : Fin s, hHerm.eigenvalues i := by
      rw [← Real.rpow_mul hprod_nonneg, inv_mul_cancel₀ hsRne, Real.rpow_one]
    have hright : ((∑ i : Fin s, hHerm.eigenvalues i) / (s : ℝ)) ^ (s : ℝ) =
        ((∑ i : Fin s, hHerm.eigenvalues i) / (s : ℝ)) ^ s := Real.rpow_natCast _ _
    rw [hleft, hright, hsum_eig] at h'
    exact h'
  have hsq : A.det ^ 2 ≤ (frobSq A / (s : ℝ)) ^ s := by
    rw [hdetprod]; exact hamgm
  have hfrob_nonneg : 0 ≤ frobSq A := frobSq_nonneg A
  have hq_nonneg : 0 ≤ frobSq A / (s : ℝ) := div_nonneg hfrob_nonneg (le_of_lt hsRpos)
  have hsqrt : |A.det| ≤ Real.sqrt ((frobSq A / (s : ℝ)) ^ s) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hsqrt_eq : Real.sqrt ((frobSq A / (s : ℝ)) ^ s) =
      (Real.sqrt (frobSq A) / Real.sqrt (s : ℝ)) ^ s := by
    rw [sqrt_pow_nat hq_nonneg, Real.sqrt_div hfrob_nonneg]
  rwa [hsqrt_eq] at hsqrt

/-! ## Existence of a nonzero `s × s` minor when `rank B = s` -/

private lemma exists_columns_li {m n s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hs : Matrix.rank A = s) :
    ∃ c : Fin s → Fin n, Function.Injective c ∧ LinearIndependent ℝ (A.col ∘ c) := by
  classical
  obtain ⟨κ, a, ha_inj, hspan, hli⟩ := exists_linearIndependent' ℝ A.col
  let _ : Fintype κ := Fintype.ofInjective a ha_inj
  have hcard : Fintype.card κ = A.rank := by
    have h := linearIndependent_iff_card_eq_finrank_span.mp hli
    simp only [Set.finrank] at h
    rw [hspan] at h
    rw [h]
    exact (Matrix.rank_eq_finrank_span_cols A).symm
  let e : κ ≃ Fin s := Fintype.equivFinOfCardEq (hcard.trans hs)
  refine ⟨fun i => a (e.symm i), ?_, ?_⟩
  · intro i j hij
    exact e.symm.injective (ha_inj hij)
  · have h := hli.comp e.symm e.symm.injective
    simpa [Function.comp_def] using h

/-- Every real matrix of rank `s` has an `s × s` submatrix with nonzero determinant. -/
theorem exists_submatrix_det_ne_zero {r s : ℕ} (B : Matrix (Fin r) (Fin r) ℝ)
    (hBrank : Matrix.rank B = s) :
    ∃ (row col : Fin s → Fin r), Function.Injective row ∧ Function.Injective col ∧
      (B.submatrix row col).det ≠ 0 := by
  classical
  obtain ⟨col, hcol_inj, hcol_li⟩ := exists_columns_li B hBrank
  let C : Matrix (Fin r) (Fin s) ℝ := B.submatrix id col
  have hCcol : C.col = B.col ∘ col := by
    funext a i
    rfl
  have hC_li : LinearIndependent ℝ C.col := by rw [hCcol]; exact hcol_li
  have hCrank : Matrix.rank C = s := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have h := linearIndependent_iff_card_eq_finrank_span.mp hC_li
    simp only [Fintype.card_fin] at h
    simp only [Set.finrank] at h
    exact h.symm
  have hCTrank : Matrix.rank Cᵀ = s := by rw [Matrix.rank_transpose, hCrank]
  obtain ⟨row, hrow_inj, hrow_li⟩ := exists_columns_li Cᵀ hCTrank
  refine ⟨row, col, hrow_inj, hcol_inj, ?_⟩
  have hDrow : (B.submatrix row col).row = (Cᵀ).col ∘ row := by
    funext i j
    change B (row i) (col j) = C (row i) j
    rfl
  have hDli : LinearIndependent ℝ (B.submatrix row col).row := by
    rw [hDrow]; exact hrow_li
  exact (Matrix.linearIndependent_row_iff.trans Matrix.nonsingular_iff_det_ne_zero).mp hDli

/-! ## Multilinear expansion of the determinant over row subsets -/

/-- Row-indexed Leibniz formula. -/
lemma det_eq_sum_perm {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1

/-- Expansion of `det (A + B)` by the subset of rows taken from `A`. This is the
multilinearity of the determinant in all rows at once. -/
lemma det_add_eq_sum_powerset {s : ℕ} (A Bm : Matrix (Fin s) (Fin s) ℝ) :
    (A + Bm).det = ∑ S ∈ Finset.univ.powerset,
      Matrix.det ((fun (i : Fin s) (j : Fin s) => if i ∈ S then A i j else Bm i j) : Matrix (Fin s) (Fin s) ℝ) := by
  classical
  have h1 : ∀ σ : Equiv.Perm (Fin s),
      ∏ i, (A + Bm) i (σ i) = ∑ S ∈ Finset.univ.powerset,
        (∏ i ∈ S, A i (σ i)) * (∏ i ∈ Finset.univ \ S, Bm i (σ i)) := by
    intro σ
    simp only [Matrix.add_apply]
    exact Finset.prod_add (fun i => A i (σ i)) (fun i => Bm i (σ i)) Finset.univ
  have h2 : ∀ S ∈ Finset.univ.powerset,
      Matrix.det (fun (i : Fin s) (j : Fin s) => if i ∈ S then A i j else Bm i j) =
        ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((∏ i ∈ S, A i (σ i)) * (∏ i ∈ Finset.univ \ S, Bm i (σ i))) := by
    intro S _
    let M : Matrix (Fin s) (Fin s) ℝ := fun i j => if i ∈ S then A i j else Bm i j
    have hM : M = (fun (i : Fin s) (j : Fin s) => if i ∈ S then A i j else Bm i j) := rfl
    rw [← hM, det_eq_sum_perm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    congr 1
    rw [Finset.prod_ite]
    congr 1
    · refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext i
      simp
    · refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext i
      simp
  trans ∑ σ : Equiv.Perm (Fin s), ∑ S ∈ Finset.univ.powerset, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ((∏ i ∈ S, A i (σ i)) * (∏ i ∈ Finset.univ \ S, Bm i (σ i)))
  · rw [det_eq_sum_perm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [h1 σ, Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    exact (h2 S hS).symm

end ATG.RankBound
```

---

## 6. 编译与公理检查记录（证据）

- 工具链：`higher-cost/lean/lean-toolchain` 指定 `leanprover/lean4:v4.36.0`；本机 `lean\mathlib4` 有构建好的 Mathlib v4.36.0。
- 命令：`cd <workspace>\lean\mathlib4; lake env lean <临时文件>.lean`
- 结果：**输出为空**（无 error、无 warning）。
- 在同一文件末尾追加 `#print axioms` 并重跑，输出：

```text
'ATG.RankBound.sub_rank_le_frobSq_one_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATG.RankBound.rank_bound_no_high_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATG.RankBound.abs_det_le_frob' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATG.RankBound.exists_submatrix_det_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATG.RankBound.det_eq_sum_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATG.RankBound.det_add_eq_sum_powerset' depends on axioms: [propext, Classical.choice, Quot.sound]
'ATG.RankBound.frobSq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

均为 Lean/Mathlib 标准公理，**没有 `sorryAx`**；代码中没有 `sorry`、`axiom`、`admit` 或 `native_decide`。

- 代码来源：本次在临时目录 `%TEMP%\atg_rank_attempt\RankBound.lean` 里迭代编写并编译；中间一度因为 `Replace` 未命中而误判过"编译通过"，最终以**逐块写入后重新 `lake env lean` 并且确认"无输出"** 重建了整份 345 行文件（当前磁盘文件与 §5 一致）。§2 的已证列表只包含最终一次编译产生的定理。
- 数值旁证（非证明）：对 `r=4, ε=1/2, b=q=1` 等小参数做过随机搜索（rank-1 的 `Z = (1/2)abᵀ`、rank-2 的整数 `Z`），未找到违反印刷界的小例子；仅作记录，不能替代证明或反例。

---

## 7. 改动范围与状态

- 只新增/修改了本文件：`higher-cost/atg-team/rank-bound-attempt.md`。
- 没有改 `higher-cost/lean/**`、`higher-cost/*.py`、`tmp/atg/**` 或任务板之外的文件。
- 任务状态：task-41 完成（本次交付为"部分形式化 + 明确未证边界"）。
---

## 8. 追加记录（应 lead 12:3x 消息：复核项目侧新结果）

### 8.1 `higher-cost/lean/BlockClosure.lean`（只读复核，未修改）

- **`blockTensor_rank (d a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Matrix.rank (blockTensor d a b : Matrix (Fin d × Fin a) (Fin d × Fin b) ℤ) = d`**（第 51–106 行）。
  - 适用范围：`blockTensor d a b (i, _) (j, _) = if i = j then 1 else 0`（即 `J_{a×b} ⊗ I_d` 的 0/1 块矩阵），`a > 0`、`b > 0`；`d = 0` 也允许（结论为 rank = 0）。rank 是在 **ℤ** 上（`[CommSemiring ℤ]`）的 `Matrix.rank`。它只覆盖块型 `I_d ⊗ J`，不覆盖一般共享指标乘积的展平。
- **`blockTensor_zero_error_rank_bound (d a b q b_scale : ℕ) (ha : 0 < a) (hb : 0 < b) (hq : 1 ≤ q)`**（第 108–123 行）：
  `((1 - (0 : ℝ)^2) * d * q - Real.log (1 + 0)) / (q + b_scale) ≤ (Matrix.rank (blockTensor d a b) : ℝ)`。
  - 适用范围：**`Y = Z = blockTensor d a b`、`G = E = 0`、`ε = 0`**；`q ≥ 1`，`b_scale` 任意（可为 0）；不加 `FrobeniusErrorLE` 前提（误差恒 0），左边字面上就是 `d*q/(q+b_scale)`，由 `blockTensor_rank` 化为 `d*q/(q+b) ≤ d`。这是"零误差 + 块型 Y"的特例；`ε > 0`、`G ≠ 0`、一般 Y 均不在内。秩的类型是 ℤ 矩阵的 rank 再 cast 到 ℝ。

### 8.2 `higher-cost/lean/ATGTensor.lean` 的 Frobenius 定义（只读复核）

- `frobeniusNormSq (T : Tensor Idx) : ℚ := ∑ x, (T x)^2`；`frobeniusNorm T : ℝ := √(frobeniusNormSq T : ℝ)`；`FrobeniusErrorLE E ε Y : Prop := frobeniusNorm E ≤ ε * frobeniusNorm Y`（`Tensor Idx := ((i : ι) → Idx i) → ℚ`，basis-index 表示）。
- 已有引理：`frobeniusNormSq_nonneg`（ℚ 上）、`frobeniusNorm_nonneg`、`FrobeniusErrorLE_mono_epsilon`、`frobeniusNormSq_zero`、`frobeniusNormSq_eq_zero_iff`、`frobeniusNorm_zero`。
- 与本报告 §5 代码的关系：**没有形式化桥接**。`ATGTensor` 的 `Tensor Idx` 是"位点→基指标族"的 ℚ 值数组，`frobeniusNormSq` 的值在 ℚ；本报告的 `frobSq` 是 `Matrix (Fin r) (Fin r) ℝ`（ℝ 值）。两者在 `ι = Fin 2`、`Idx = fun _ => Fin r` 时数学上同构（矩阵 `A i j ↔ T (fun _ => (i,j))`），但本报告**没有**证明这个同构，也没有把 `FrobeniusErrorLE` 的假设转成 `frobSq` 的假设；§5 的定理都是独立对矩阵陈述的。

### 8.3 关于 1×1 情形 `Y = [1]`（leads 12:3x 建议的可选目标）

**未单独形式化**。纸面论证（应明确视为草稿，不是已证 Lean 定理）：
- 设 `r = 1`、`Y = [1]`，`1 = Z + G + E`，`G ∈ 2^q ℤ`（q ≥ 1，故 `G` 是偶数或 0），`‖E‖_F = |E| ≤ ε < 1`。
- 若 `Z = 0`，则 `1 − G = E`。`G` 为偶数整数：`G = 0 ⇒ |E| = 1`；`|G| ≥ 2 ⇒ |E| ≥ 2 − 1 = 1`；均与 `|E| < 1` 矛盾。故 `Z ≠ 0`。
- `Matrix (Fin 1) (Fin 1) ℝ` 中 `Z ≠ 0` 等价于 `Z 0 0 ≠ 0`，于是 `det Z ≠ 0`，`rank Z = 1`（`Matrix.rank_of_det_ne_zero`，或直接 `rank ≤ 1` 且非零）。
- 目标右边为 `((1−ε²) q − L0)/(q+b)`（`L0 = log₂(1+ε/√(1−ε²)) ≥ 0`），有 `((1−ε²)q − L0)/(q+b) ≤ (1−ε²)q/(q+b) ≤ q/(q+b) ≤ 1 = rank Z`。故 1×1 情形成立，但**这次没有把它写成 Lean 定理**。
- 注：本报告已编译的 `rank_bound_no_high_error` 在 `r = 1` 时即覆盖 `G = 0` 的 1×1 情形；上面的 1×1 论证额外允许 `G ≠ 0`（靠 `Z ≠ 0` 把结论化为 `rank Z = 1`）。

### 8.4 复核结论

- 项目侧两个 BlockClosure 结果可用的范围是：**块型展平 `I_d ⊗ J_{a×b}` 的秩 = d**，以及 **`Y = Z = blockTensor` 的零误差、零 ε 特例**；它们没有覆盖 `ε > 0` 或 `G ≠ 0`。
- 本报告 §5 的已编译结果与之互补：`rank_bound_no_high_error` 覆盖 `Y = I_r`、`G = 0` 但允许任意 `0 ≤ ε < 1` 和任意 `b` 的完整显示界；`sub_rank_le_frobSq_one_sub`、`abs_det_le_frob`、`exists_submatrix_det_ne_zero`、`det_add_eq_sum_powerset` 是走向一般 `G ≠ 0` 的中间引理。
- 未完成项与阻塞仍如 §3（整除展开引理未编译通过；主定理拼装未写；§3.2 的印刷公式核对点未解决）。
