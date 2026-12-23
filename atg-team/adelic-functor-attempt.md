# Dec 14 预热 II：`λ>0` 标量损失等式与 tensor functional / 共享标签 `D_S(q)` 的抽象接口

- 任务板：`task-49`（owner：`atg-general-y`）
- 日期：2026-12-23
- 输入（只读）：`higher-cost/lean/AdelicPrelude.lean`（主库，提交 `ef2e851`）、`higher-cost/atg-team/adelic-prelude-attempt.md`、`tmp/atg/simultaneous_adelic_main.tex`（OpenAI 2026-12-14《Simultaneous adelic comparison and arithmetic tensor geometry》第 137–149、156–185、279–285、794–804 行）、`higher-cost/SIMULTANEOUS_ADELIC_NOTES.md`。
- **一句话结论**：**task-49 的 (A) 与 (B) 均完成并编译通过**（`namespace ATG.AdelicFunctor`，180 行，只 `import Mathlib` + `import AdelicPrelude`）：
  - **(A)** 在已有 `scalar_adelic_sum_zero` / `scalar_adelic_tsum_zero` / `log_product_formula` 上补出任意刻度 `λ : ℝ` 的标量损失等式：`scalar_loss_eq_zero`（有限素数有限和）、`scalar_loss_log_form`（用 `v_p(q)` 的 log 形式）、`scalar_loss_tsum_zero`（全素数 `tsum`）；对 `λ>0`（事实上对任意 `λ : ℝ`）都有 `-λ log|q|_∞ + ∑_p -λ log|q|_p = 0`。
  - **(B)** 定义软最大函数 `soft w a`（`w ≠ 0` 时 `w log ∑ exp(a_i / w)`，`w = 0` 时为最大值 `sup'`），提取 Dec 14 Definition 1.2 的有限抽象接口 `TensorFunctional Obj W`（`value`, `one`, `product`, `directSum`, `integralStep` 与相应公理/规则），定义共享标签 `sharedLabel q := directSum (fun _ : Fin q => one)`，并证明 **`value_sharedLabel : 0 < q → value (sharedLabel q) = W * Real.log q`**。另给出一个一致性模型 `realModel W : TensorFunctional ℝ W` 说明抽象公理非空洞。
  - 全部 Lean 代码**无 `sorry`、无 `axiom`、无 `admit`、无 `native_decide`**，Lean 4.36.0 + Mathlib v4.36.0 下 `lean AdelicFunctor.lean` 退出码 0、输出为空。工作区内**只新增本报告文件**；未改任何主 lean 文件或 `lakefile.toml`。
  - **没有**形式化完整的 placement 几何、`W(S)` 的积分定义、具体 integral maps、Theorem 1.3 的 `H` / 概率律；不声称完成 Theorem 1.3。

---

## 1. Part A：任意刻度 `λ` 的标量损失等式

论文第 243–244 行写的是 `−λ log|c|_v` 的损失之和由乘积公式给出等式；`λ=1` 的版本已在 `AdelicPrelude.lean` 中证明。新文件补上：

```lean
theorem scalar_loss_eq_zero (lam : ℝ) {q : ℚ} (hq : q ≠ 0) :
    -lam * Real.log |(q : ℝ)| +
      ∑ p ∈ (q.num.natAbs * q.den).primeFactors, -lam * Real.log (padicAbs p q) = 0

theorem scalar_loss_log_form (lam : ℝ) {q : ℚ} (hq : q ≠ 0) :
    -lam * Real.log |(q : ℝ)| +
      ∑ p ∈ (q.num.natAbs * q.den).primeFactors,
        -lam * (-(padicValRat p q : ℝ) * Real.log (p : ℝ)) = 0

theorem scalar_loss_tsum_zero (lam : ℝ) {q : ℚ} (hq : q ≠ 0) :
    -lam * Real.log |(q : ℝ)| +
      ∑' p : Nat.Primes, -lam * Real.log (padicAbs (p : ℕ) q) = 0
```

**证明**：三者都只是把 `AdelicPrelude` 中对应的等式 `-L + Σ f = 0` 乘以 `lam` 再整理符号：
`-lam * L + Σ_p (-lam * f_p) = lam * (-L + Σ_p f_p) = 0`（有限和与 `tsum` 都可用 `Finset.mul_sum` / `tsum_mul_left` 把系数提出）。对 `scalar_loss_log_form` 直接用 `rw [← Finset.mul_sum, ← mul_add, h, mul_zero]`。注意定理对任意 `lam : ℝ` 成立，自然包含 `λ > 0`。

可选的 log 形式（`v_p(q)`）与有限/`tsum` 两种写法都覆盖了，不需要额外的实数分析。

---

## 2. Part B：`soft`、`TensorFunctional` 接口与共享标签 `D_S(q)`

### 2.1 软最大 `soft`

```lean
noncomputable def soft (w : ℝ) {ι : Type*} [Fintype ι] (a : ι → ℝ) : ℝ :=
  if w = 0 then
    (if h : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' h a else 0)
  else w * Real.log (∑ i, Real.exp (a i / w))

lemma soft_eq_formula {w : ℝ} (hw : w ≠ 0) {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    soft w a = w * Real.log (∑ i, Real.exp (a i / w))

lemma soft_zero_eq_sup' {ι : Type*} [Fintype ι]
    (h : (Finset.univ : Finset ι).Nonempty) (a : ι → ℝ) :
    soft 0 a = Finset.univ.sup' h a

lemma soft_const_zero (w : ℝ) {ι : Type*} [Fintype ι] [Nonempty ι] :
    soft w (fun _ : ι => (0 : ℝ)) = w * Real.log (Fintype.card ι : ℝ)
```

对应论文第 166–172 行：`soft_w(a_1,…,a_m) = w log ∑_j e^{a_j/w}`（`w>0`），`soft_0(a)=max_j a_j`。我们的 `soft_const_zero` 对所有 `w : ℝ` 成立：`w≠0` 时由 `∑ exp(0) = |ι|`；`w=0` 时由 `sup'` 的常数取值 `0 = 0 * log |ι|`。

### 2.2 抽象有限 tensor functional 接口

论文 Definition 1.2（第 174–185 行）中 tensor functional 的三条规则：(i) 乘积值可加且标量 `Π(c) = −val(c)`；(ii) 积分映射不增；(iii) 在 `S` 上的直接和取 `soft_{W(S)}`。我们把它们抽成：

```lean
universe u v

structure TensorFunctional (Obj : Type u) (W : ℝ) where
  value : Obj → ℝ
  one : Obj
  value_one : value one = 0
  product : Obj → Obj → Obj
  value_product : ∀ A B : Obj, value (product A B) = value A + value B
  directSum : {ι : Type v} → [Fintype ι] → (ι → Obj) → Obj
  value_directSum : ∀ {ι : Type v} [Fintype ι] [Nonempty ι] (T : ι → Obj),
    value (directSum T) = soft W (fun i => value (T i))
  integralStep : Obj → Obj → Prop
  value_le_of_integralStep : ∀ {A B : Obj}, integralStep A B → value B ≤ value A
```

- `Obj` 是抽象的张量类型（未指定为具体坐标张量）；`W : ℝ` 是放置点集 `S` 的平均宽度值（外部参数，未要求非负或几何定义）。
- `one`, `value_one`, `product`, `value_product` 对应规则 (i) 的单位标量与乘积可加性（一般标量 `−val(c)` 规则本任务不需要，未纳入接口；`value_one = 0` 正是 `c=1` 的标量值）。
- `integralStep A B` 是抽象关系“从 `A` 到 `B` 有一步积分映射”；`value_le_of_integralStep` 表示规则 (ii)。共享标签的证明不需要这条规则。
- `directSum`, `value_directSum` 对应规则 (iii)，且论文只对**非空**有限族定义直接和，所以公理带 `[Nonempty ι]`。

### 2.3 共享标签 `D_S(q)` 及其值

论文第 280–283 行：`D_S(q) = ∑_{j=1}^q ⊗_{x∈S} e_j` 是 `q` 个 `1` 的直接和，故任意 tensor functional 满足 `Π(D_S(q)) = W(S) log q`。形式化为：

```lean
namespace TensorFunctional
variable {Obj : Type u} {W : ℝ} (F : TensorFunctional (Obj := Obj) (W := W))

def sharedLabel (q : ℕ) : Obj :=
  F.directSum (fun _ : Fin q => F.one)

lemma sharedLabel_eq_directSum (q : ℕ) :
    F.sharedLabel q = F.directSum (fun _ : Fin q => F.one) := rfl

theorem value_sharedLabel (q : ℕ) (hq : 0 < q) :
    F.value (F.sharedLabel q) = W * Real.log (q : ℝ)
end TensorFunctional
```

**证明**：`hq>0` 给 `[Nonempty (Fin q)]`（取 `⟨0,hq⟩`）；`F.value_directSum` 给 `F.value (F.sharedLabel q) = soft W (fun _ : Fin q => F.value F.one)`；`F.value_one` 把 family 化成常值 `0`；`soft_const_zero W` 给 `W * Real.log (Fintype.card (Fin q) : ℝ)`，`Fintype.card_fin` 即 `W * Real.log q`。全程只用单位标量值 `0` 和直接和软最大规则，未用规则 (ii)。

### 2.4 一致性模型（非空洞性检查）

```lean
noncomputable def realModel (W : ℝ) : TensorFunctional ℝ W where
  value := id
  one := 0
  value_one := rfl
  product := fun A B => A + B
  value_product := fun _ _ => rfl
  directSum := fun {ι} _ T => if h : Nonempty ι then soft W (fun i => T i) else 0
  value_directSum := by
    intro ι _ h T
    simp only [id_eq]
    rw [dite_eq_left h]
  integralStep := fun A B => B ≤ A
  value_le_of_integralStep := fun h => h
```

在 `Obj := ℝ` 上取 `value = id`、`one = 0`、`product = (+ )`、`directSum T = soft W (fun i => T i)`，则所有公理按定义成立（`integralStep A B := B ≤ A` 满足反向单调）。这说明 `TensorFunctional` 的接口不是空洞假设；当然它只是抽象值层的玩具模型，不是论文中的几何 tensor functional `H` / `P_v`。

---

## 3. 对应论文与精确阻塞

**完成/对应**：

| 论文内容 | 本文件 |
|---|---|
| `−λ log|c|_v` 损失求和等式（`λ>0`；第 243–244 行） | `scalar_loss_eq_zero`、`scalar_loss_log_form`、`scalar_loss_tsum_zero`（对任意 `λ:ℝ`） |
| 软最大 `soft_w` 定义（第 166–172 行） | `soft`、`soft_eq_formula`、`soft_zero_eq_sup'`、`soft_const_zero` |
| Definition 1.2 tensor functional 三条规则（第 174–185 行） | `TensorFunctional` 结构：规则 (i) 的单位/乘积、规则 (ii) 的 `integralStep`、规则 (iii) 的 `value_directSum`；标量 (i) 的一般 `−val(c)` 未纳入接口 |
| 共享标签 `D_S(q)` 是 `q` 个 `1` 的直接和 ⇒ `Π(D_S(q)) = W(S) log q`（第 280–283 行） | `TensorFunctional.sharedLabel`、`value_sharedLabel`；另给 `realModel` 一致性模型 |

**精确阻塞 / 未做**（不声称完整 Theorem 1.3）：

1. **没有形式化放置几何**：论文的 placed tensor 是“legs 指定到 `ℝ²` 上的点、带格式（点集与各 leg 维数）的有限数组”，以及 leg 置换/分组/插入 1 维 leg、坐标基、restriction `(⊗_x f_x)T`、coordinate inclusions 的直接和（Definition 1.1，第 123–149 行）。本接口的 `Obj`、`product`、`directSum`、`integralStep` 都是抽象参数/公理；没有具体张量坐标，也没有验证某具体几何模型满足这些公理（`realModel` 只是值层的玩具一致性检查）。
2. **没有形式化 `W(S)` 的几何定义**：`W(S) = ½∫_0^{2π} h_S(n) dθ`（`h_S(n)=max_{x∈S} n·x`，第 156–165 行）、半凸包周长解释、`W` 单点=0/两点=距离等性质都没证。`TensorFunctional` 里的 `W : ℝ` 是外部给定参数；`value_sharedLabel` 对任意实数 `W` 成立（包括 `W=0`），不需要几何非负性。
3. **没有形式化具体 integral maps**：「integral map at a point」作为线性映射、integral entries、point-local 作用等只由抽象关系 `integralStep` 代表；未证任何具体映射对应到 `integralStep`，也未使用规则 (ii) 推出 Lipschitz/placement 连续性。
4. **没有形式化一般标量规则 `Π(c) = −val(c)`**：接口只固定了单位标量 `one` 的值 `0` 与乘积可加性，这足以证明共享标签；一般标量、`val` 以及标量乘积规则未纳入。也没有证明乘积对 `soft` 或直接和的分配等其它代数性质。
5. **没有形式化 `soft` 的尺度变换恒等式** `W(S/λ)=W(S)/λ`、`λ soft_{w/λ}(a_j)=soft_w(λ a_j)`（第 801–804 行），也没有 `W(S)` 与位置的 Lipschitz 界 / 线界（第 286–297 行）。
6. **没有触及 Theorem 1.3 的 `H`、局部概率律 `P_λ`、期望亏损或数域位点权重**；`SIMULTANEOUS_ADELIC_NOTES.md` 中列出的主定理依赖均未形式化。本文件只是标量损失等式和一个有限抽象接口。
7. **按任务约束没有改主 lean 文件或 `lakefile.toml`**：`AdelicFunctor.lean` 未加入 `higher-cost/lean`。并入时把 §5 原样保存为 `higher-cost/lean/AdelicFunctor.lean`，在 `lakefile.toml` 的 `defaultTargets` 与 `[[lean_lib]]` 加入 `AdelicFunctor` 即可（它只 `import Mathlib` 和主库已有的 `import AdelicPrelude`）。

---

## 4. 编译与公理检查记录（证据）

- 环境：Lean 4.36.0（`C:\Users\李\AppData\Local\lean\4.36.0\bin\lean.exe`），Mathlib v4.36.0（`C:\Users\李\Documents\deepseek-harness\default-workspace\lean\mathlib4`）。
- 临时编译目录：`%TEMP%\atg_adelic_functor`（不属于交付物）。先把当前主库 `higher-cost/lean/AdelicPrelude.lean` 原样存入并编成 `AdelicPrelude.olean`（exit 0），再把 §5 的代码原样存为 `AdelicFunctor.lean`。
- 复现命令（PowerShell，`$tmp` 为临时目录、`$m` 为 Mathlib 根目录）：

```powershell
$paths = @($tmp, "$m\.lake\build\lib\lean")
Get-ChildItem "$m\.lake\packages" -Directory | ForEach-Object {
  $p = Join-Path $_.FullName '.lake\build\lib\lean'
  if (Test-Path $p) { $paths += $p }
}
$env:LEAN_PATH = ($paths -join ';')
Push-Location $tmp
lean -o AdelicPrelude.olean AdelicPrelude.lean   # exit 0（当前主库文件）
lean AdelicFunctor.lean                           # exit 0，stdout/stderr 均为空
lean -o AdelicFunctor.olean AdelicFunctor.lean    # exit 0，stdout/stderr 均为空
Pop-Location
```

- 结果（2026-12-23）：
  - `lean AdelicFunctor.lean`：**exit 0，输出为空（无 error、无 warning）**；文件 **180 行**。
  - `Select-String -Pattern '\b(sorry|axiom|admit|native_decide)\b' AdelicFunctor.lean`：**0 条匹配**。
  - 从本报告 §5 原样抽取代码块存为新的 `AdelicFunctor.lean` 重新编译：**exit 0，输出为空**；随后 `import AdelicFunctor` 的 `Axioms.lean` 检查通过。
  - 公理检查（对 12 个主要声明逐条 `#print axioms`：`scalar_loss_eq_zero`、`scalar_loss_log_form`、`scalar_loss_tsum_zero`、`soft`、`soft_eq_formula`、`soft_zero_eq_sup'`、`soft_const_zero`、`TensorFunctional`、`TensorFunctional.sharedLabel`、`TensorFunctional.sharedLabel_eq_directSum`、`TensorFunctional.value_sharedLabel`、`realModel`）：**全部只依赖** `[propext, Classical.choice, Quot.sound]`，无自定义 axiom，也无 `Lean.ofReduceBool` / `sorryAx`。
- 工作区改动：只新增 `higher-cost/atg-team/adelic-functor-attempt.md`（本文件）；`git status --short` 仅此一项，未改任何主 lean 文件或 `lakefile.toml`。

---

## 5. 完整可编译 Lean 代码（`AdelicFunctor.lean`，180 行，原样取自实际编译的文件）

```lean
import Mathlib
import AdelicPrelude

/-!
# Dec 14 prelude II: scaled scalar losses and an abstract tensor-functional interface

Companion Lean source for task-49 (see `higher-cost/atg-team/adelic-functor-attempt.md`).

Part A: the `λ > 0` scalar loss identity
`-λ log|c|_∞ + ∑_p -λ log|c|_p = 0` (finite-prime sum, `tsum` over all primes, and
the log form with `v_p(c)`), obtained by scaling the product formula of
`AdelicPrelude.lean`.

Part B: an abstract finite interface for the Dec 14 Definition 1.2 (tensor functional),
with the direct-sum / soft-maximum rule, and the proof that the shared label
`D_S(q)` (the direct sum of `q` copies of `1`) has value `W log q`.
We do **not** formalise placements, mean-width geometry `W(S)`, integral maps or
Theorem 1.3's global `H` / probability laws.
-/

open Classical
set_option linter.unusedSectionVars false

namespace ATG.AdelicFunctor

open ATG.AdelicPrelude

/-! ## A. Scalar loss identity with scale `λ` -/

/-- Scaled scalar loss equality (finite-prime sum):
`-λ log|q|_∞ + ∑_{p | num·den} -λ log|q|_p = 0`. -/
theorem scalar_loss_eq_zero (lam : ℝ) {q : ℚ} (hq : q ≠ 0) :
    -lam * Real.log |(q : ℝ)| +
      ∑ p ∈ (q.num.natAbs * q.den).primeFactors, -lam * Real.log (padicAbs p q) = 0 := by
  have h := scalar_adelic_sum_zero hq
  have hterm : (∑ p ∈ (q.num.natAbs * q.den).primeFactors, -lam * Real.log (padicAbs p q)) =
      lam * ∑ p ∈ (q.num.natAbs * q.den).primeFactors, -Real.log (padicAbs p q) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  calc -lam * Real.log |(q : ℝ)| +
        ∑ p ∈ (q.num.natAbs * q.den).primeFactors, -lam * Real.log (padicAbs p q)
      = lam * (-Real.log |(q : ℝ)| +
          ∑ p ∈ (q.num.natAbs * q.den).primeFactors, -Real.log (padicAbs p q)) := by
        rw [hterm, mul_add]
        ring
    _ = 0 := by rw [h, mul_zero]

/-- Scaled scalar loss equality in terms of `v_p(q)`:
`-λ log|q|_∞ + ∑_{p | num·den} -λ (-v_p(q) log p) = 0`. -/
theorem scalar_loss_log_form (lam : ℝ) {q : ℚ} (hq : q ≠ 0) :
    -lam * Real.log |(q : ℝ)| +
      ∑ p ∈ (q.num.natAbs * q.den).primeFactors,
        -lam * (-(padicValRat p q : ℝ) * Real.log (p : ℝ)) = 0 := by
  have h := log_product_formula hq
  rw [← Finset.mul_sum, ← mul_add, h, mul_zero]

/-- Scaled scalar loss equality with the `tsum` over all primes:
`-λ log|q|_∞ + ∑'_p -λ log|q|_p = 0`. -/
theorem scalar_loss_tsum_zero (lam : ℝ) {q : ℚ} (hq : q ≠ 0) :
    -lam * Real.log |(q : ℝ)| +
      ∑' p : Nat.Primes, -lam * Real.log (padicAbs (p : ℕ) q) = 0 := by
  have h := scalar_adelic_tsum_zero hq
  have hterm : (∑' p : Nat.Primes, -lam * Real.log (padicAbs (p : ℕ) q)) =
      lam * ∑' p : Nat.Primes, -Real.log (padicAbs (p : ℕ) q) := by
    have h1 : (∑' p : Nat.Primes, -lam * Real.log (padicAbs (p : ℕ) q)) =
        ∑' p : Nat.Primes, lam * (-Real.log (padicAbs (p : ℕ) q)) :=
      tsum_congr (fun p => by ring)
    rw [h1, tsum_mul_left]
  calc -lam * Real.log |(q : ℝ)| +
        ∑' p : Nat.Primes, -lam * Real.log (padicAbs (p : ℕ) q)
      = lam * (-Real.log |(q : ℝ)| +
          ∑' p : Nat.Primes, -Real.log (padicAbs (p : ℕ) q)) := by
        rw [hterm, mul_add]
        ring
    _ = 0 := by rw [h, mul_zero]

/-! ## B. Soft maximum and an abstract tensor-functional interface -/

/-- Soft maximum at temperature `w`:
for `w ≠ 0`, `soft w a = w * log (∑ i, exp (a i / w))`;
for `w = 0`, it is the maximum `sup' a` (with the junk value `0` for an empty
index type, which is never used in the direct-sum rule). -/
noncomputable def soft (w : ℝ) {ι : Type*} [Fintype ι] (a : ι → ℝ) : ℝ :=
  if w = 0 then
    (if h : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' h a else 0)
  else w * Real.log (∑ i, Real.exp (a i / w))

/-- For nonzero temperature, `soft` is the usual log-sum-exp formula. -/
lemma soft_eq_formula {w : ℝ} (hw : w ≠ 0) {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    soft w a = w * Real.log (∑ i, Real.exp (a i / w)) := by
  simp [soft, hw]

/-- At temperature `0`, `soft` is the maximum. -/
lemma soft_zero_eq_sup' {ι : Type*} [Fintype ι]
    (h : (Finset.univ : Finset ι).Nonempty) (a : ι → ℝ) :
    soft 0 a = Finset.univ.sup' h a := by
  rw [soft]
  simp [h]

/-- Soft maximum of a constant zero family: `soft w (0,...,0) = w log |ι|`. -/
lemma soft_const_zero (w : ℝ) {ι : Type*} [Fintype ι] [Nonempty ι] :
    soft w (fun _ : ι => (0 : ℝ)) = w * Real.log (Fintype.card ι : ℝ) := by
  by_cases hw : w = 0
  · subst hw
    rw [soft_zero_eq_sup' Finset.univ_nonempty]
    rw [Finset.sup'_const]
    simp
  · rw [soft_eq_formula hw]
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

universe u v

/-- Abstract finite version of the Dec 14 Definition 1.2 (tensor functional):
a real value on tensors, with

* a scalar unit `one` of value `0` and additive values under `product` (rule (i),
  reduced to the unit scalar since the general scalar `-val(c)` rule is not
  needed for shared labels);
* an abstract relation `integralStep` modelling "an integral map at a point"
  whose direction cannot increase the value (rule (ii));
* the direct-sum soft-maximum rule at weight `W` (rule (iii)).

`Obj` is the abstract type of tensors; placements and mean-width geometry are
not part of this interface (see the report for the precise boundary). -/
structure TensorFunctional (Obj : Type u) (W : ℝ) where
  value : Obj → ℝ
  one : Obj
  value_one : value one = 0
  product : Obj → Obj → Obj
  value_product : ∀ A B : Obj, value (product A B) = value A + value B
  directSum : {ι : Type v} → [Fintype ι] → (ι → Obj) → Obj
  value_directSum : ∀ {ι : Type v} [Fintype ι] [Nonempty ι] (T : ι → Obj),
    value (directSum T) = soft W (fun i => value (T i))
  integralStep : Obj → Obj → Prop
  value_le_of_integralStep : ∀ {A B : Obj}, integralStep A B → value B ≤ value A

namespace TensorFunctional

variable {Obj : Type u} {W : ℝ} (F : TensorFunctional (Obj := Obj) (W := W))

/-- The shared label `D_S(q)`: the direct sum of `q` copies of the scalar unit
`1` in the abstract tensor universe. -/
def sharedLabel (q : ℕ) : Obj :=
  F.directSum (fun _ : Fin q => F.one)

lemma sharedLabel_eq_directSum (q : ℕ) :
    F.sharedLabel q = F.directSum (fun _ : Fin q => F.one) := rfl

/-- **Shared-label value.**  Every abstract tensor functional satisfying the
direct-sum rule takes the value `W * log q` on the `q`-fold shared label
`D_S(q) = ∑_{j=1}^q ⊗_{x∈S} e_j`. -/
theorem value_sharedLabel (q : ℕ) (hq : 0 < q) :
    F.value (F.sharedLabel q) = W * Real.log (q : ℝ) := by
  unfold sharedLabel
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [F.value_directSum (fun _ : Fin q => F.one)]
  simp only [F.value_one]
  rw [soft_const_zero W]
  simp [Fintype.card_fin]

end TensorFunctional

/-- A concrete consistency model of the interface: tensors are represented by
their real values, addition models the product, and `soft W` models the direct
sum.  This shows the abstract axioms are consistent and non-vacuous. -/
noncomputable def realModel (W : ℝ) : TensorFunctional ℝ W where
  value := id
  one := 0
  value_one := rfl
  product := fun A B => A + B
  value_product := fun _ _ => rfl
  directSum := fun {ι} _ T => if h : Nonempty ι then soft W (fun i => T i) else 0
  value_directSum := by
    intro ι _ h T
    simp only [id_eq]
    rw [dite_eq_left h]
  integralStep := fun A B => B ≤ A
  value_le_of_integralStep := fun h => h

end ATG.AdelicFunctor
```
