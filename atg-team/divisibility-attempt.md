# ATG Theorem 2.1 整除展开引理形式化报告

- 任务板：`task-42`（owner：`atg-divisibility`）
- 日期：2026-12-21
- 输入：`higher-cost/atg-team/rank-bound-attempt.md` §3.1、`higher-cost/lean/ATGRankBound.lean`
  （`det_add_eq_sum_powerset`、`det_row_scale`、`exists_submatrix_det_ne_zero`、`abs_det_le_frob`）
- **一句话结论**：**完整证明并编译了 ATG Theorem 2.1 (p.6) 证明中缺失的 divisibility expansion lemma**
  （整数系数、`2^{q(s-R)-bR}` 因子、以及非零行列式的绝对下界三个版本），
  全部 Lean 代码 **无 `sorry`、无 `axiom`、无 `admit`、无 `native_decide`**，
  在 Lean 4.36.0 + Mathlib v4.36.0 下 `lake env lean` 输出为空（退出码 0）。
- **没有修改任何主 lean 文件**（`ATGRankBound.lean`、`ATGTensor.lean`、`lakefile.toml` 等均未动）；
  工作区里只写了本报告 `higher-cost/atg-team/divisibility-attempt.md`。编译用的临时文件在
  `%TEMP%\atg_div_attempt\`，不属于交付物。

---

## 1. 已证结论（全部已编译）

全部在 `namespace ATG.Divisibility` 下，代码见 §5（自包含：只需 `import Mathlib`）。

### 1.1 主引理：整除展开

```lean
theorem det_eq_int_mul_pow {s R b q : ℕ} {Z G : Matrix (Fin s) (Fin s) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hR : Matrix.rank Z ≤ R) (hRs : R ≤ s) :
    ∃ K : ℤ, (Z + G).det =
      (K : ℝ) * ((2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R))
```

也就是：若 `Z` 的每个元素属于 `2^{-b}ℤ`、`G` 的每个元素属于 `2^qℤ`、`rank Z ≤ R ≤ s`，
则 `det (Z + G)` 是某个整数 `K` 乘以 `2^{q(s-R)-bR} = 2^{q(s-R)} / 2^{bR}`。
这与 `rank-bound-attempt.md` §3.1 中描述的待证引理一致（那里的 `C := (2^b)^{-s} · (2^b · 2^q)^{s-R}`
等于这里的 `2^{q(s-R)} / 2^{bR}`，见下面 §3 的指数核算）。

### 1.2 整数指数写法（与论文的 `2^{q(s-R)-bR}` 字面一致）

```lean
theorem det_eq_int_mul_zpow {s R b q : ℕ} {Z G : Matrix (Fin s) (Fin s) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hR : Matrix.rank Z ≤ R) (hRs : R ≤ s) :
    ∃ K : ℤ, (Z + G).det =
      (K : ℝ) * (2 : ℝ) ^ ((q : ℤ) * ((s : ℤ) - (R : ℤ)) - (b : ℤ) * (R : ℤ))
```

（`zpow` 的整数指数 `q(s-R) - bR`，允许为负。）

### 1.3 非零行列式的绝对下界（直接供 Theorem 2.1 minor 下界使用）

```lean
theorem pow_le_abs_det {s R b q : ℕ} {Z G : Matrix (Fin s) (Fin s) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hR : Matrix.rank Z ≤ R) (hRs : R ≤ s) (hdet : (Z + G).det ≠ 0) :
    (2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R) ≤ |(Z + G).det|
```

这就是 Theorem 2.1 证明中 "取 `B` 的一个非零 `s×s` minor `D`，比较 `|D|` 的上下界" 所需的
下界 `|D| ≥ 2^{q(s-R)-bR}`（当 `D ≠ 0` 时）。它由 1.1 取 `K ≠ 0 ⇒ |K| ≥ 1` 得到。

### 1.4 支撑引理（也都已编译）

| Lean 名称 | 陈述（简写） |
|---|---|
| `det_row_scale` | `det (of fun i j => v i * A i j) = (∏ i, v i) * det A`（从 `ATGRankBound.lean` 复制，供本文件自包含） |
| `det_eq_sum_perm` | 行指标版 Leibniz 公式（从 `ATGRankBound.lean` 复制） |
| `det_add_eq_sum_powerset` | `det (A + B) = ∑_{S ⊆ univ} det (行 i∈S 取 A、否则取 B)`（从 `ATGRankBound.lean` 复制） |
| `det_ite_row_scale` | `det (of fun i j => if i∈S then A i j else d * C i j) = d ^ (s - S.card) * det (of fun i j => if i∈S then A i j else C i j)` |
| `det_eq_zero_of_rows_eq_of_rank_lt` | 若 `rank A ≤ R < S.card` 且 `M` 在 `S` 中的行与 `A` 的相应行相同，则 `det M = 0` |
| `term_factor_eq`（private） | 指数核算：对 `j ≤ R ≤ s`，`((2^b)⁻¹)^s * (2^{b+q})^{s-j} = (2^{q(s-R)} / 2^{bR}) * (2^{b+q})^{R-j}` |

---

## 2. 证明思路（对应 Lean 代码）

记 `s =` 矩阵阶数，整数矩阵 `Aint, Cint` 由逐项存在性选出，使
`Z = 2^{-b} • Ar`、`G = 2^q • Cr`（`Ar, Cr` 是 `Aint, Cint` 逐项 cast 到 `ℝ`）。

1. **提出标量**：`Z + G = 2^{-b} • (Ar + d • Cr)`，其中 `d = 2^{b+q}`。因此
   `det (Z + G) = (2^{-b})^s * det (Ar + d • Cr)`（`hB`、`hdetB`；用 `Matrix.det_smul`）。
2. **按行多重线性展开**：`det (Ar + d • Cr) = ∑_{S ⊆ Fin s} det M_S`，
   `M_S i j = if i ∈ S then Ar i j else d * Cr i j`（`hexp`，用 `det_add_eq_sum_powerset`）。
3. **`|S| ≤ R` 的项**：令 `N_S i j = if i ∈ S then Ar i j else Cr i j`，
   `Nint S i j = if i ∈ S then Aint i j else Cint i j`（整数矩阵）。
   - `det M_S = d^{s-|S|} * det N_S`（`det_ite_row_scale`，由 `det_row_scale` 取逐行因子
     `v i = if i∈S then 1 else d`，再用 `∏ v i = d^{s-|S|}`）。
   - `det N_S = (det Nint S : ℝ) ∈ ℤ`（`hNcast` + `RingHom.map_det`）。
   - 所以该项等于 `2^{-bs} · 2^{(b+q)(s-|S|)} · det Nint S`
     `= [2^{q(s-R)-bR}] · 2^{(b+q)(R-|S|)} · det Nint S`（`term_factor_eq`）。
     因为 `(b+q)(R-|S|) ≥ 0` 是自然数，括号里的整数因子是 `2^{(b+q)(R-|S|)} * det Nint S`。
4. **`|S| > R` 的项为 0**：若 `|S| > R ≥ rank Z = rank Ar`，则 `S` 对应的 `Ar` 的行
   线性相关。`det_eq_zero_of_rows_eq_of_rank_lt` 把这个关系扩展成 `M_S` 全部行的一个非平凡
   线性关系（在 `S` 外系数取 0），再用
   `Matrix.det_eq_zero_of_not_linearIndependent_rows` 得到 `det M_S = 0`。
   `rank Ar = rank Z` 由 `Matrix.rank_smul_of_mem_nonZeroDivisors` 与 `2^b ≠ 0` 得到。
5. **合并**：取
   `K := ∑_{S ⊆ univ, |S| ≤ R} 2^{(b+q)(R-|S|)} * det Nint S : ℤ`，
   则 `det (Z + G) = (K : ℝ) * (2^{q(s-R)} / 2^{bR})`。`K` 的 cast 与求和交换用
   `push_cast`；逐项指数核对用 `ring`。

---

## 3. 与原文公式 / 先前草稿的一致性核对

- `rank-bound-attempt.md` §3.1 的草稿因子 `C := (2^b)^{-s} · (2^b · 2^q)^{s-R}`：
  `(2^b)^{-s} * (2^{b+q})^{s-R} = 2^{-bs + (b+q)(s-R)} = 2^{q(s-R) - bR}`。与本文定理一致。
- 逐项指数：`-bs + (b+q)(s-j) = q s - (q+b) j = [q(s-R)-bR] + (q+b)(R-j)`。
  这正是 `term_factor_eq` 的等式内容（这里写成 `2^{q(s-R)}/2^{bR} * 2^{(b+q)(R-j)}`）。
- 假设写成 `∀ i j, ∃ k : ℤ, Z i j = k / 2^b`（即 `2^{-b}ℤ`）与
  `∀ i j, ∃ k : ℤ, G i j = k * 2^q`（即 `2^qℤ`）；`q, b : ℕ`（`q ≥ 1` 未用到；`b` 任意）。
- 没有对 `s = 0`、`R = 0` 另加假设：`s = 0` 时 `R = 0`（由 `R ≤ s`），
  `powerset` 只有空集，`K = det (0×0 整数矩阵) = 1`，结论退化为 `det = 1`，代码同样覆盖。
- 关于 `R > s`：本引理按任务陈述假设 `R ≤ s`；若 `R > s` 则命题本身平凡（`R` 可换成 `s`），未单独写。

---

## 4. 已证 / 未证 / 剩余工作（明确区分）

**本次已证（`lake env lean` 通过，无 sorry/axiom）**：

- `det_eq_int_mul_pow`：完整 divisibility expansion lemma。
- `det_eq_int_mul_zpow`：整数指数版本。
- `pow_le_abs_det`：非零行列式绝对值的 `2^{q(s-R)-bR}` 下界。
- `det_ite_row_scale`、`det_eq_zero_of_rows_eq_of_rank_lt`、`term_factor_eq` 等支撑引理。

**本次没有证（不属于 task-42 的范围，或需要主定理拼装）**：

1. **Theorem 2.1 主定理的完整拼装**：本引理只解决 `rank-bound-attempt.md` §3.1 的第 1 个缺口；
   还缺（来自该报告 §3.1）：
   - 由 `exists_submatrix_det_ne_zero` 取 `B = Z+G` 的 `s×s` 非零 minor `D`，再对
     `D = Z₀ + G₀`（同一组行列指标的子矩阵）应用 `pow_le_abs_det` 得 `|D| ≥ 2^{q(s-R)-bR}`；
     需要把子矩阵的 rank 条件 `rank Z₀ ≤ rank Z ≤ R` 与逐项整除假设传过去（这一步未写）。
   - 用 `abs_det_le_frob` 与 Frobenius 三角不等式得 `|D| ≤ (1 + ε√(r/s))^s`，
     以及随后取 `log₂`、解出 `R` 的实数不等式（未写）。
2. **一般 `Y`（共享指标乘积的展平）到矩阵层的归约**（`J ⊗ I_r` 分块、averaging）与
   `ATGTensor.lean` 的桥接——未在本次范围内。
3. 本报告没有修改任何主 lean 文件，也没有把 §5 的代码合并进 `ATGRankBound.lean`；
   若要合并，可直接追加 `namespace ATG.Divisibility ... end` 部分并删除与
   `ATGRankBound.lean` 重复的 `det_row_scale` / `det_eq_sum_perm` / `det_add_eq_sum_powerset`。

---

## 5. 编译与公理检查记录（证据）

- 工具链：`higher-cost/lean/lean-toolchain` 指定 `leanprover/lean4:v4.36.0`；
  Mathlib v4.36.0 已在本机 `lean/mathlib4` 构建。
- 编译命令：

  ```powershell
  cd <workspace>\lean\mathlib4
  lake env lean $env:TEMP\atg_div_attempt\Divisibility.lean
  ```

  结果：**输出为空，退出码 0**（无 error、无 warning）。
- 在文件末尾追加 `#print axioms` 后重跑，输出（节选，全部 3 个主结果相同）：

  ```text
  'ATG.Divisibility.det_eq_int_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ATG.Divisibility.pow_le_abs_det' depends on axioms: [propext, Classical.choice, Quot.sound]
  'ATG.Divisibility.det_eq_int_mul_zpow' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

  均为 Lean/Mathlib 标准公理，**没有 `sorryAx`**。
- 对最终文件做正则扫描 `sorry|admit|^axiom |native_decide`：无匹配。
- 最终文件 312 行，与下面 §6 的代码块逐字相同。

---

## 6. 完整 Lean 代码（已实际编译通过）

```lean
import Mathlib

open Matrix

namespace ATG.Divisibility

/-! ## Generic determinant helpers (copied from `ATGRankBound` so that this file is
self-contained; no main Lean file is modified) -/

lemma det_row_scale {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (Matrix.of fun i j => v i * A i j).det = (∏ i, v i) * A.det := by
  have h := Matrix.det_mul_row v A.transpose
  have hmat :
      (Matrix.of fun i j => v j * A.transpose i j) =
        (Matrix.of fun i j => v i * A i j).transpose := by
    ext i j
    simp [Matrix.transpose_apply, mul_comm]
  rw [hmat, Matrix.det_transpose, Matrix.det_transpose] at h
  exact h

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

/-- Scaling the rows outside `S` by `d` multiplies the determinant by `d ^ (s - |S|)`. -/
lemma det_ite_row_scale {s : ℕ} (A C : Matrix (Fin s) (Fin s) ℝ) (S : Finset (Fin s)) (d : ℝ) :
    (Matrix.of fun i j => if i ∈ S then A i j else d * C i j).det =
      d ^ (s - S.card) * (Matrix.of fun i j => if i ∈ S then A i j else C i j).det := by
  classical
  set N : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i j => if i ∈ S then A i j else C i j with hN
  have hM : (Matrix.of fun i j => if i ∈ S then A i j else d * C i j) =
      Matrix.of fun i j => (if i ∈ S then (1 : ℝ) else d) * N i j := by
    ext i j
    by_cases hi : i ∈ S <;> simp [hN, hi]
  rw [hM, det_row_scale]
  congr 1
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  rw [show ({x | x ∉ S} : Finset (Fin s)) = Finset.univ \ S by
    ext i; simp [Finset.mem_sdiff]]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  simp

/-- If the rows of `M` indexed by `S` are rows of `A`, `rank A ≤ R`, and `R < |S|`,
then `det M = 0`. -/
lemma det_eq_zero_of_rows_eq_of_rank_lt {s R : ℕ} {A M : Matrix (Fin s) (Fin s) ℝ}
    (S : Finset (Fin s)) (hrank : Matrix.rank A ≤ R) (hcard : R < S.card)
    (hrows : ∀ i ∈ S, M.row i = A.row i) : M.det = 0 := by
  classical
  have hnot : ¬ LinearIndependent ℝ (fun i : S => A.row (i : Fin s)) := by
    intro hli
    have h := linearIndependent_iff_card_eq_finrank_span.mp hli
    simp only [Set.finrank] at h
    have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : S => A.row (i : Fin s))))
        ≤ Matrix.rank A := by
      rw [Matrix.rank_eq_finrank_span_row A]
      exact Submodule.finrank_mono (Submodule.span_mono (by
        rintro x ⟨i, rfl⟩
        exact ⟨(i : Fin s), rfl⟩))
    have hcardS : Fintype.card S = S.card := Fintype.card_coe S
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨g, hgsum, ⟨i₀, hi₀⟩⟩ := hnot
  let c : Fin s → ℝ := fun i => if h : i ∈ S then g ⟨i, h⟩ else 0
  have hc : ∃ i, c i ≠ 0 := by
    refine ⟨i₀, ?_⟩
    simpa [c] using hi₀
  have hsum : ∑ i, c i • M.row i = 0 := by
    have h1 : ∑ i, c i • M.row i = ∑ i ∈ S, c i • M.row i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      simp [c, hi]
    rw [h1]
    have h2 : ∑ i ∈ S, c i • M.row i = ∑ i : S, g i • A.row (i : Fin s) := by
      rw [← Finset.sum_attach S (fun i : Fin s => c i • M.row i)]
      rw [show S.attach = Finset.univ from ?_]
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [c, i.2, hrows i i.2]
      · ext i
        simp
    rw [h2]
    exact hgsum
  have hnotM : ¬ LinearIndependent ℝ M.row := by
    rw [Fintype.not_linearIndependent_iff]
    exact ⟨c, hsum, hc⟩
  exact Matrix.det_eq_zero_of_not_linearIndependent_rows hnotM

/-- The exponent bookkeeping behind the divisibility expansion lemma. -/
private lemma term_factor_eq {b q s R j : ℕ} (hj : j ≤ R) (hRs : R ≤ s) :
    ((2 : ℝ) ^ b)⁻¹ ^ s * ((2 : ℝ) ^ (b + q)) ^ (s - j) =
      (2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R) * ((2 : ℝ) ^ (b + q)) ^ (R - j) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hL : ((2 : ℝ) ^ b)⁻¹ ^ s * ((2 : ℝ) ^ (b + q)) ^ (s - j)
      = (2 : ℝ) ^ (-(((b * s : ℕ) : ℤ))) *
          (2 : ℝ) ^ (((b + q) * (s - j) : ℕ) : ℤ) := by
    have h1 : ((2 : ℝ) ^ b)⁻¹ ^ s = (2 : ℝ) ^ (-(((b * s : ℕ) : ℤ))) := by
      rw [inv_pow, ← pow_mul, ← zpow_natCast (2 : ℝ) (b * s), ← _root_.zpow_neg]
    rw [h1, ← pow_mul, ← zpow_natCast (2 : ℝ) ((b + q) * (s - j))]
  have hR : (2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R) * ((2 : ℝ) ^ (b + q)) ^ (R - j)
      = (2 : ℝ) ^ (((q * (s - R) : ℕ) : ℤ)) * (2 : ℝ) ^ (-(((b * R : ℕ) : ℤ))) *
          (2 : ℝ) ^ (((b + q) * (R - j) : ℕ) : ℤ) := by
    have h1 : (2 : ℝ) ^ (b * R) = (2 : ℝ) ^ (((b * R : ℕ) : ℤ)) := by rw [zpow_natCast]
    rw [h1, div_eq_mul_inv, ← _root_.zpow_neg, ← pow_mul,
      ← zpow_natCast (2 : ℝ) (q * (s - R)),
      ← zpow_natCast (2 : ℝ) ((b + q) * (R - j))]
  rw [hL, hR, ← zpow_add₀ h2, ← zpow_add₀ h2, ← zpow_add₀ h2]
  congr 1
  push_cast
  have hsub1 : ((s : ℤ) - (j : ℤ)) = ((s - j : ℕ) : ℤ) := by omega
  have hsub2 : ((s : ℤ) - (R : ℤ)) = ((s - R : ℕ) : ℤ) := by omega
  have hsub3 : ((R : ℤ) - (j : ℤ)) = ((R - j : ℕ) : ℤ) := by omega
  rw [← hsub1, ← hsub2, ← hsub3]
  ring

/-- **Divisibility expansion lemma for ATG Theorem 2.1 (p.6).**

Let `Z, G` be real `s × s` matrices. If every entry of `Z` lies in `2⁻ᵇ ℤ`,
every entry of `G` lies in `2ᵠ ℤ`, and `rank Z ≤ R ≤ s`, then `det (Z + G)` is an
integer multiple of `2^(q(s-R) - bR)`. We write the factor as
`2^(q(s-R)) / 2^(bR)` (a real power with natural exponents). -/
theorem det_eq_int_mul_pow {s R b q : ℕ} {Z G : Matrix (Fin s) (Fin s) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hR : Matrix.rank Z ≤ R) (hRs : R ≤ s) :
    ∃ K : ℤ, (Z + G).det =
      (K : ℝ) * ((2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R)) := by
  classical
  choose Aint hA using hZ
  choose Cint hC using hG
  let Ar : Matrix (Fin s) (Fin s) ℝ := (Matrix.of Aint).map (Int.castRingHom ℝ)
  let Cr : Matrix (Fin s) (Fin s) ℝ := (Matrix.of Cint).map (Int.castRingHom ℝ)
  have hAr : ∀ i j, Ar i j = (Aint i j : ℝ) := fun i j => rfl
  have hCr : ∀ i j, Cr i j = (Cint i j : ℝ) := fun i j => rfl
  have hZeq : Z = ((2 : ℝ) ^ b)⁻¹ • Ar := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, hAr, hA i j, div_eq_inv_mul]
  have hGeq : G = ((2 : ℝ) ^ q) • Cr := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, hCr, hC i j, mul_comm]
  have hrankA : Matrix.rank Ar ≤ R := by
    have hc : ((2 : ℝ) ^ b)⁻¹ ∈ nonZeroDivisors ℝ :=
      mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (by positivity))
    have hEq : Matrix.rank Z = Matrix.rank Ar := by
      rw [hZeq]
      exact Matrix.rank_smul_of_mem_nonZeroDivisors Ar hc
    omega
  let d : ℝ := (2 : ℝ) ^ (b + q)
  let N : Finset (Fin s) → Matrix (Fin s) (Fin s) ℝ := fun S =>
    Matrix.of fun i j => if i ∈ S then Ar i j else Cr i j
  let Nint : Finset (Fin s) → Matrix (Fin s) (Fin s) ℤ := fun S =>
    Matrix.of fun i j => if i ∈ S then Aint i j else Cint i j
  have hNcast : ∀ S, N S = (Nint S).map (Int.castRingHom ℝ) := by
    intro S
    ext i j
    by_cases hi : i ∈ S <;> simp [N, Nint, Ar, Cr, hi]
  let term : Finset (Fin s) → ℝ := fun S =>
    (Matrix.of fun i j => if i ∈ S then Ar i j else d * Cr i j).det
  have hterm_le : ∀ S ∈ Finset.univ.powerset, S.card ≤ R →
      term S = d ^ (s - S.card) * ((Nint S).det : ℝ) := by
    intro S _ _
    have h1 : term S = d ^ (s - S.card) * (N S).det :=
      det_ite_row_scale Ar Cr S d
    have h2 : (N S).det = ((Nint S).det : ℝ) := by
      rw [hNcast S]
      exact (RingHom.map_det (Int.castRingHom ℝ) (Nint S)).symm
    rw [h1, h2]
  have hterm_gt : ∀ S ∈ Finset.univ.powerset, R < S.card → term S = 0 := by
    intro S _ hSR
    refine det_eq_zero_of_rows_eq_of_rank_lt (A := Ar)
      (M := Matrix.of fun i j => if i ∈ S then Ar i j else d * Cr i j) S hrankA hSR ?_
    intro i hi
    funext j
    simp [hi]
  have hB : Z + G = ((2 : ℝ) ^ b)⁻¹ • (Ar + d • Cr) := by
    rw [hZeq, hGeq, smul_add, smul_smul]
    congr 1
    rw [show d = (2 : ℝ) ^ (b + q) from rfl, pow_add]
    field_simp
  have hdetB : (Z + G).det = ((2 : ℝ) ^ b)⁻¹ ^ s * (Ar + d • Cr).det := by
    rw [hB, Matrix.det_smul]
    simp
  have hexp : (Ar + d • Cr).det =
      ∑ S ∈ Finset.univ.powerset, term S := det_add_eq_sum_powerset Ar (d • Cr)
  let T : Finset (Finset (Fin s)) :=
    Finset.univ.powerset.filter (fun S => S.card ≤ R)
  have hsum : (Ar + d • Cr).det =
      ∑ S ∈ T, d ^ (s - S.card) * ((Nint S).det : ℝ) := by
    rw [hexp]
    have hsub : T ⊆ Finset.univ.powerset := Finset.filter_subset _ _
    have hzero : ∀ S ∈ Finset.univ.powerset, S ∉ T → term S = 0 := by
      intro S hS hST
      have hgt : R < S.card := by
        by_contra hle
        exact hST (Finset.mem_filter.mpr ⟨hS, not_lt.mp hle⟩)
      exact hterm_gt S hS hgt
    rw [← Finset.sum_subset hsub hzero]
    exact Finset.sum_congr rfl (fun S hS =>
      hterm_le S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2)
  let K : ℤ := ∑ S ∈ T, (2 : ℤ) ^ ((b + q) * (R - S.card)) * (Nint S).det
  have hKcast : (K : ℝ) =
      ∑ S ∈ T, (2 : ℝ) ^ ((b + q) * (R - S.card)) * ((Nint S).det : ℝ) := by
    dsimp only [K]
    push_cast
    rfl
  refine ⟨K, ?_⟩
  rw [hdetB, hsum, Finset.mul_sum, hKcast, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  obtain ⟨hSpow, hSR⟩ := Finset.mem_filter.mp hS
  have hfac := term_factor_eq (b := b) (q := q) (s := s) (R := R) (j := S.card) hSR hRs
  calc ((2 : ℝ) ^ b)⁻¹ ^ s * (d ^ (s - S.card) * ((Nint S).det : ℝ))
      = ((2 : ℝ) ^ b)⁻¹ ^ s *
          (((2 : ℝ) ^ (b + q)) ^ (s - S.card) * ((Nint S).det : ℝ)) := by rfl
    _ = (((2 : ℝ) ^ b)⁻¹ ^ s * ((2 : ℝ) ^ (b + q)) ^ (s - S.card)) *
          ((Nint S).det : ℝ) := by ring
    _ = ((2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R) * ((2 : ℝ) ^ (b + q)) ^ (R - S.card)) *
          ((Nint S).det : ℝ) := by rw [hfac]
    _ = (2 : ℝ) ^ ((b + q) * (R - S.card)) * ((Nint S).det : ℝ) *
          ((2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R)) := by ring

/-- The divisibility statement in "lower bound" form: under the hypotheses of
`det_eq_int_mul_pow`, a nonzero `det (Z + G)` has absolute value at least
`2^(q(s-R)) / 2^(bR)`. -/
theorem pow_le_abs_det {s R b q : ℕ} {Z G : Matrix (Fin s) (Fin s) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hR : Matrix.rank Z ≤ R) (hRs : R ≤ s) (hdet : (Z + G).det ≠ 0) :
    (2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R) ≤ |(Z + G).det| := by
  obtain ⟨K, hK⟩ := det_eq_int_mul_pow hZ hG hR hRs
  have hKne : K ≠ 0 := by
    intro h0
    apply hdet
    rw [hK, h0]
    simp
  have habsK : (1 : ℝ) ≤ |(K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |K| := by
      rcases lt_or_gt_of_ne hKne with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    exact_mod_cast h1
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R) := by positivity
  rw [hK, abs_mul, abs_of_nonneg hpos]
  calc (2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R)
      = 1 * ((2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R)) := by ring
    _ ≤ |(K : ℝ)| * ((2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R)) := by gcongr

/-- The same statement written with an integer exponent:
`det (Z + G) = K * 2^(q(s-R) - bR)` for some `K : ℤ`. -/
theorem det_eq_int_mul_zpow {s R b q : ℕ} {Z G : Matrix (Fin s) (Fin s) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hR : Matrix.rank Z ≤ R) (hRs : R ≤ s) :
    ∃ K : ℤ, (Z + G).det =
      (K : ℝ) * (2 : ℝ) ^ ((q : ℤ) * ((s : ℤ) - (R : ℤ)) - (b : ℤ) * (R : ℤ)) := by
  obtain ⟨K, hK⟩ := det_eq_int_mul_pow hZ hG hR hRs
  refine ⟨K, ?_⟩
  rw [hK]
  congr 1
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hexp : ((q : ℤ) * ((s : ℤ) - (R : ℤ)) - (b : ℤ) * (R : ℤ)) =
      (((q * (s - R) : ℕ) : ℤ)) + (-(((b * R : ℕ) : ℤ))) := by
    have h1 : ((s : ℤ) - (R : ℤ)) = ((s - R : ℕ) : ℤ) := by omega
    rw [h1]
    push_cast
    ring
  rw [hexp, zpow_add₀ h2, zpow_natCast, _root_.zpow_neg, zpow_natCast, div_eq_mul_inv]

end ATG.Divisibility
```

---

## 7. 改动范围与状态

- 工作区内只新增/修改了本文件：`higher-cost/atg-team/divisibility-attempt.md`。
- 未改 `higher-cost/lean/**`、`higher-cost/*.py`、`tmp/atg/**` 或任务板之外的文件。
- 临时编译文件位于 `%TEMP%\atg_div_attempt\`（`Divisibility.lean`、`Axioms.lean`、`probe.lean`），
  不属于交付物。
- 任务状态：task-42 完成（本次交付为"缺失的整除展开引理完整证明 + 两个推论 + 明确未证的拼装部分"）。
