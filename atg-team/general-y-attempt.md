# ATG Theorem 2.1：一般共享指标乘积 `Y` 的归约（块型 / 二站点子引理）

- 任务板：`task-44`（owner：`atg-general-y`）
- 日期：2026-12-21
- 输入（只读）：`higher-cost/lean/ATGAssembly.lean`、`higher-cost/lean/ATGRankBound.lean`、`higher-cost/lean/BlockClosure.lean`、`higher-cost/lean/ATGTensor.lean`、`higher-cost/ATG_SOURCE_NOTES.md`、`higher-cost/atg-team/assembly-attempt.md`，以及源文 `tmp/atg/main.tex` 第 432–518 行（p.6，§`sec:rank-estimates`）。
- **一句话结论**：**没有完成完整一般情形（任意割、任意多站点支撑）的 Theorem 2.1 形式化**。本报告完成了三层可编译的归约：
  1. **块型归约**：对任意有限类型 `A,B,C`，若展平后 `Y = J_{A×B} ⊗ I_C`，则由块平均（`exists_small_block`）选出一个误差小的 `I_r` 块，调用已证的 `ATG.Assembly.rank_bound_identity` 得到 Theorem 2.1 的显示界（`rank_bound_of_blockMatrix`）；
  2. **删零行列归约**：把“展平在 admissible 行列之外为 0、之内为 `J⊗I_C`”形式化为 `rank_bound_of_block_embedding`（含 Frobenius 范数不增与 `rank_submatrix_le`），这正是一般割还缺的接口；
  3. **二站点割的完整 Theorem 2.1**：对两侧各一个位点、任意多个内部指标和 crossing 指标的共享指标乘积，显式定义展平 `twoSiteY`，证明它恰是 `J⊗I_C`（`twoSiteY_eq_blockMatrix`），并完整证明 `rank_bound_twoSite` / `rank_bound_twoSite_prod`（`r = ∏_{crossing} d_ν`）。
  所有 Lean 代码**无 `sorry`、无 `axiom`、无 `admit`、无 `native_decide`**，在 Lean 4.36.0 + Mathlib v4.36.0 下编译通过（退出码 0，无 error/warning）。工作区内**只新增了本报告文件**；未改动任何主 lean 文件、`lakefile.toml` 或其它报告。

---

## 1. 源文 p.6 的一般 `Y` 归约结构（对应 `main.tex` 行号）

设 `Y = ⊗_ν D_{I_ν}(d_ν)` 是共享指标乘积，固定割 `S = S1 ⊔ S2`（两侧非空）。记

- `Cross = {ν : I_ν ∩ S1 ≠ ∅ 且 I_ν ∩ S2 ≠ ∅}`（crossing 指标），
- `Int1 = {ν : I_ν ⊆ S1}`，`Int2 = {ν : I_ν ⊆ S2}`，
- `r = ∏_{ν ∈ Cross} d_ν`，`m1 = ∏_{ν ∈ Int1} d_ν`，`m2 = ∏_{ν ∈ Int2} d_ν`。

源文第 439–455 行的块分解：

1. 行按 `S1` 内部指标取值、再按 crossing 指标取值排序；列对 `S2` 同样排序。对 crossing 指标 `ν`，`D_{I_ν}(d_ν)` 的因子要求在 `I_ν` 两侧看到同一个值 `j ∈ [d_ν]`；对 `S1` 内部指标，在 `S1` 上的多个位点必须给同一个值（否则该行全零，删去）；`Int2` 同理删列。
2. 删去全零行、全零列后，固定的内部指派 `(Int1 取值, Int2 取值)` 留下一个 `r × r` 块；行 `(a,i)` 与列 `(b,j)` 的条目非零当且仅当 crossing 坐标 `i = j`，即该块为 `I_r`。
3. 因此（非零行/列上的）展平恰为
   \[
   Y \simeq J_{m_1\times m_2}\otimes I_r ,
   \]
   其秩为 `r`，且 `‖Y‖_F^2 = r · m_1 m_2 = r · #(identity blocks)`。

源文第 475–489 行的 averaging：

4. `Y = Z + G + E`，把 `E` 限制到上述 `m1 m2` 个互不相交的 `r × r` 块上，这些限制的 Frobenius 范数平方和 ≤ `‖E‖_F^2 ≤ ε^2 ‖Y‖_F^2 = ε^2 r · m1 m2`，故存在一块 `E₀` 满足 `‖E₀‖_F^2 ≤ ε^2 r`。
5. 该块上 `B = Z₀ + G₀ = I_r − E₀`，`s = rank B ≥ (1−ε²) r > 0`。

源文第 491–518 行的 minor 论证和最终拼装已在 `higher-cost/lean/ATGAssembly.lean` 的 `rank_bound_identity` 中证明（identity flattening、一般 `G`、一般 `ε∈[0,1)`、`q≥1`、`b:ℕ`）。所以一般 `Y` 情形**只差第 1–4 步的形式化**：从共享指标乘积构造展平、删零行列并识别出 `J⊗I_r`、再做块平均并把块上的界传回全矩阵 `Z` 的秩。

> 关于删零行列的技术说明：全零行列上 `E = −(Z+G)` 不必小，但源文只对非零块上的 `E` 限制求平方和；这些块是全体矩阵条目的互不相交子集，故平方和 ≤ `‖E‖_F^2`。另一条等价路线是先把 `Y,Z,G,E` 限制到非零行列得到子矩阵：`Y'` 的 Frobenius 范数不变（零行列不贡献），`E'` 的范数不增，`rank Z' ≤ rank Z`。本报告的可编译接口 `rank_bound_of_block_embedding` 走的是后一条路线。

---

## 2. 已证并编译的结果（全部在命名空间 `ATG.GeneralY`）

代码见 §6（558 行，自包含，只 `import Mathlib` 与 `import ATGAssembly`）。

| # | Lean 名称 | 陈述（简写） | 作用 |
|---|---|---|---|
| 1 | `jBlock (m1 m2 r : ℕ)` | `Matrix (Fin m1 × Fin r) (Fin m2 × Fin r) ℝ := fun x y => if x.2 = y.2 then 1 else 0` | `J_{m1×m2} ⊗ I_r` 的具体块型 |
| 2 | `rank_jBlock` | `0 < m1 → 0 < m2 → rank (jBlock m1 m2 r) = r` | 块型展平的秩为 `r`（经 `U*V` 分解） |
| 3 | `frobSq_jBlock` | `frobSq (jBlock m1 m2 r) = (r * (m1*m2) : ℕ)` | `‖Y‖_F^2 = r·#blocks` |
| 4 | `blockOf_jBlock` | `blockOf (jBlock m1 m2 r) a b = 1` | 每个 `(a,b)` 块是 `I_r` |
| 5 | `frobSq_eq_sum_blockSq` | `frobSq E = ∑ a, ∑ b, frobSq (blockOf E a b)` | Frobenius 平方按块相加 |
| 6 | `exists_small_block` | `frobSq E ≤ ε² (r·m1·m2) → ∃ a b, frobSq (blockOf E a b) ≤ ε² r`（`0<m1, 0<m2`） | **块平均 / pigeonhole** |
| 7 | `rank_bound_of_jBlock` | 在 `Fin m1 × Fin r` / `Fin m2 × Fin r` 上，`Y = jBlock`、`Z∈2^{-b}ℤ`、`G∈2^qℤ`、`‖Y−(Z+G)‖_F ≤ ε‖Y‖_F` ⇒ Theorem 2.1 的显示界 ≤ `rank Z` | 块型上拼装，调用 `rank_bound_identity` 与 `rank_submatrix_le` |
| 8 | `blockMatrix A B C` | 一般有限类型 `A B C` 上的 `J_{A×B}⊗I_C` | 与 `jBlock` 同构的抽象块型 |
| 9 | `frobSq_reindex` / `reindex_blockMatrix` | reindex 保持 `frobSq`；`reindex (blockMatrix A B C) = jBlock (card A) (card B) (card C)` | 把一般类型搬到 `Fin` |
| 10 | `frobSq_blockMatrix` / `rank_blockMatrix` | `frobSq (blockMatrix A B C) = card C * (card A * card B)`；`[Nonempty A] [Nonempty B] → rank (blockMatrix A B C) = card C` | 一般块型的范数与秩 |
| 11 | `rank_bound_of_blockMatrix` | **Theorem 2.1（块型陈述）**：`A,B,C` 任意有限类型，`Y = blockMatrix A B C`、`Z,G` 同形状且逐项满足 `2^{-b}ℤ`/`2^qℤ`、`‖Y−(Z+G)‖_F ≤ ε‖Y‖_F` ⇒ `(1−ε²) card C · (q − log₂(1+ε/√(1−ε²)))/(q+b) ≤ rank Z` | 归约的终点：块结构 → 已证的 identity 定理 |
| 12 | `Site0`, `Site1`, `twoSiteY` | 二站点局部基 =（该点内部指标指派）×（crossing 指标指派）；`twoSiteY = ∏_{ι0}1 · ∏_{ι1}1 · ∏_{λ:ιc} [x_λ = y_λ]`，**逐字对应** `∏_ν D_{I_ν}(d_ν)` 在乘积基下的值 | 二站点共享指标乘积展平 |
| 13 | `twoSiteY_apply`, `twoSiteY_eq_blockMatrix` | `twoSiteY d0 d1 dc x y = if x.2 = y.2 then 1 else 0`；`twoSiteY = blockMatrix A0 A1 C` | 二站点展平恰为 `J⊗I_C` |
| 14 | `frobSq_twoSiteY`, `rank_twoSiteY`, `card_pi_fin` | `‖twoSiteY‖_F² = |C|·|A0|·|A1|`；`rank twoSiteY = |C|`；`|C| = ∏_{ν:ιc} dc ν` | 显式计数 |
| 15 | `rank_bound_twoSite`, `rank_bound_twoSite_prod` | **二站点割的完整 Theorem 2.1**（见下） | 已完整形式化并编译的二站点情形 |
| 16 | `frobSq_eq_submatrix_of_support` | `Y` 在单射行列映射 `eRow, eCol` 的值域之外为 0 ⇒ `frobSq Y = frobSq (Y.submatrix eRow eCol)` | 删零行列不损失 `‖Y‖_F` |
| 17 | `rank_bound_of_block_embedding` | **删零行列 / 嵌入归约**：`Y` 在 `range eRow × range eCol` 之外为 0，在之内等于 `blockMatrix A B C`，且 `Z,G` 逐项满足整除条件、`‖Y−(Z+G)‖_F ≤ ε‖Y‖_F` ⇒ Theorem 2.1 界 ≤ `rank Z` | **一般割还缺的组合引理只需接入此接口** |

### 2.1 重要陈述原文（节选自 §6）

块型上的 Theorem 2.1（任意有限类型，一般 `G`）：

```lean
theorem rank_bound_of_blockMatrix {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq C] [Nonempty A] [Nonempty B] {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (A × C) (B × C) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (blockMatrix A B C - (Z + G))) ≤
      ε * Real.sqrt (frobSq (blockMatrix A B C))) :
    (1 - ε ^ 2) * (Fintype.card C : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ)
```

二站点割的 Theorem 2.1（每侧一个位点；`ι0`/`ι1` 为单侧内部指标，`ιc` 为 crossing 指标）：

```lean
theorem rank_bound_twoSite_prod {ι0 ι1 ιc : Type*} [Fintype ι0] [Fintype ι1] [Fintype ιc]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ιc]
    (d0 : ι0 → ℕ) (d1 : ι1 → ℕ) (dc : ιc → ℕ)
    (hd0 : ∀ ν, 0 < d0 ν) (hd1 : ∀ ν, 0 < d1 ν)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (Site0 ι0 ιc d0 dc) (Site1 ι1 ιc d1 dc) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (twoSiteY d0 d1 dc - (Z + G))) ≤
      ε * Real.sqrt (frobSq (twoSiteY d0 d1 dc))) :
    (1 - ε ^ 2) * ((∏ ν : ιc, dc ν : ℕ) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ)
```

> `twoSiteY` 的定义就是各 `D_I(d)` 因子在乘积基下的乘积：
> `(∏ _ : ι0, 1) * (∏ _ : ι1, 1) * ∏ l : ιc, (if x.2 l = y.2 l then 1 else 0)`；
> 前两个乘积对应内部指标的 `D_{{0}}(d)=∑_j e_j`（全 1 向量），第三个乘积对应 crossing 指标的 `D_{{0,1}}(d)=∑_j e_j⊗e_j`（对角/相等指示）。`twoSiteY_apply` 证它化简为 `if x.2 = y.2 then 1 else 0`，`twoSiteY_eq_blockMatrix` 证它等于 `blockMatrix`。

删零行列（一般割）接口：

```lean
theorem rank_bound_of_block_embedding {R K A B C : Type*}
    [Fintype R] [Fintype K] [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    [Nonempty A] [Nonempty B]
    (eRow : A × C → R) (eCol : B × C → K)
    (heRow : Function.Injective eRow) (heCol : Function.Injective eCol)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Y Z G : Matrix R K ℝ}
    (hYoutRow : ∀ r c, r ∉ Set.range eRow → Y r c = 0)
    (hYoutCol : ∀ r c, c ∉ Set.range eCol → Y r c = 0)
    (hYin : ∀ x y, Y (eRow x) (eCol y) = if x.2 = y.2 then (1 : ℝ) else 0)
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (Y - (Z + G))) ≤ ε * Real.sqrt (frobSq Y)) :
    (1 - ε ^ 2) * (Fintype.card C : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ)
```

证明要点：令 `Z₀ = Z.submatrix eRow eCol`、`G₀ = G.submatrix eRow eCol`、`E₀ = (Y − (Z+G)).submatrix eRow eCol`。则 `blockMatrix A B C = Y.submatrix eRow eCol`，且 `blockMatrix A B C − (Z₀+G₀) = E₀`。由 `frobSq_submatrix_le` 得 `frobSq E₀ ≤ frobSq (Y−(Z+G)) ≤ ε² frobSq Y`；又由 `frobSq_eq_submatrix_of_support` 得 `frobSq Y = frobSq (Y.submatrix eRow eCol) = frobSq (blockMatrix A B C)`。于是 `rank_bound_of_blockMatrix` 给出 `rank Z₀` 的下界，再用 `Matrix.rank_submatrix_le Z eRow eCol : rank Z₀ ≤ rank Z` 收尾。

---

## 3. 未证部分与阻塞（明确边界）

**未证：任意一般割（两侧可以有多个位点、内部指标可以跨同侧的多个位点）的 Theorem 2.1。** 具体缺口全部集中在共享指标展平的组合引理：

1. **一般割展平的定义与零行列判定未形式化**。需要定义：局部基、行/列赋值、行 `ρ` 在 `S1` 一侧的一致性（`RowOK`）、列一致性（`ColOK`）、割展平条目公式
   `cutFlattening ρ κ = 1 ↔ 对所有 ν，supp ν 上所有位点的 ν-坐标相等`。
   注意：`ATGTensor.lean` 里的 `Tensor`、`tensorPower`、`directCopies`、`restrict` 并未定义 `D_I(d)` 或任何 flattening；`BlockClosure.lean` 的 `blockTensor d a b` 是 `I_d ⊗ J_{a×b}`（`(Fin d × Fin a) × (Fin d × Fin b)`），与展平块的形状 `J ⊗ I_r` 的主/次角色不同，未直接使用。本报告只对二站点情形自建了 `twoSiteY`。
2. **admissible 行/列到“内部指派 × crossing 指派”的重参数化未形式化**。需要两个等价
   `{ρ // RowOK ρ} ≃ ((ν : Int1) → Fin dν) × ((ν : Cross) → Fin dν)` 与列的版本；正向只取每类指标的一个值，逆向要按位点重建局部基（对每个指标选代表位点，`Classical.choice`）。对应地，`m1 = ∏_{Int1} dν`、`m2 = ∏_{Int2} dν`、`r = ∏_{Cross} dν`、`#blocks = m1 m2` 以及 `rank (cutFlattening) = r` 都还没有 Lean 陈述。
3. **“non-OK 行/列为零”与“OK 行列上等于 `J⊗I_C`”未形式化**。这是接入 `rank_bound_of_block_embedding` 所需的最后两条假设。
4. **`ATGTensor` / 关系张量的桥接未做**：本报告只在 `Matrix ... ℝ` 层面陈述，没把 `ATGTensor.lean` 的 ℚ 值张量与 `twoSiteY` 连接。另外 `twoSiteY` 的二站点结果要求内部维数 `∀ν, d0 ν>0`、`∀ν, d1 ν>0`（否则内部指派空间为空，展平行列为空）；crossing 维数未要求正（若某个为 0 则 `r=0`，显示界平凡成立）。
5. **没有声称完整 Theorem 2.1**。已完整覆盖的只是：(i) `Y` 已经是 `J⊗I_C` 块型的所有 `A,B,C`（含任意多 `I_r` 块）；(ii) 二站点割（每侧一个位点）的所有共享指标乘积；(iii) 删零行列嵌入归约接口。

### 3.1 一般割的 Lean 骨架（**未编译、未证**；仅给出类型与定理陈述，证明待补）

下面代码块是陈述级骨架，**不编译、不进入 §6 的已证代码**；其中用 `-- TODO` 标出每个待证步骤，没有使用 `sorry`/`axiom`。

```lean
/-! 未编译骨架：一般割的共享指标乘积展平 → admissible 块型 → Theorem 2.1 -/

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- 共享指标族：每个指标 `ν : ι` 有非空支撑 `supp ν : Finset X` 与维数 `dim ν`。 -/
structure SharedFamily (X ι : Type*) where
  supp : ι → Finset X
  dim : ι → ℕ
  supp_nonempty : ∀ ν, (supp ν).Nonempty
  dim_pos : ∀ ν, 0 < dim ν

variable (F : SharedFamily X ι) (S1 S2 : Finset X)

/-- 位点 `x` 的局部基：每个包含 `x` 的共享指标贡献一个 `Fin (dim ν)` 坐标。 -/
abbrev Loc (x : X) := (ν : {ν : ι // x ∈ F.supp ν}) → Fin (F.dim ν.1)

abbrev RowIdx := (x : {x : X // x ∈ S1}) → Loc F x.1
abbrev ColIdx := (x : {x : X // x ∈ S2}) → Loc F x.1

/-- `ν` 跨越割。 -/
def Crossing (ν : ι) : Prop :=
  (F.supp ν ∩ S1).Nonempty ∧ (F.supp ν ∩ S2).Nonempty

/-- 位点 `x ∈ supp ν` 上的 ν-坐标：按 `x` 属于 `S1` 还是 `S2` 从行或列赋值读出
（`hcover : S1 ∪ S2 = univ` 保证 else 分支 `x ∈ S2`）。 -/
noncomputable def cutValue (hcover : S1 ∪ S2 = Finset.univ)
    (ρ : RowIdx F S1) (κ : ColIdx F S2) (ν : ι) (x : X) (hx : x ∈ F.supp ν) : Fin (F.dim ν) :=
  if h1 : x ∈ S1 then ρ ⟨x, h1⟩ ⟨ν, hx⟩
  else κ ⟨x, by
    have hx' : x ∈ S1 ∪ S2 := by rw [hcover]; exact Finset.mem_univ x
    rcases Finset.mem_union.mp hx' with h | h
    · exact absurd h h1
    · exact h⟩ ⟨ν, hx⟩

/-- 行 `ρ` 在 `S1` 一侧一致：每个与 `S1` 相交的 ν，其在 `supp ν ∩ S1` 上的坐标相同。 -/
def RowOK (ρ : RowIdx F S1) : Prop :=
  ∀ ν : ι, (F.supp ν ∩ S1).Nonempty →
    ∀ x y : {x : X // x ∈ F.supp ν ∩ S1},
      ρ ⟨x.1, (Finset.mem_inter.mp x.2).2⟩ ⟨ν, (Finset.mem_inter.mp x.2).1⟩ =
      ρ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩ ⟨ν, (Finset.mem_inter.mp y.2).1⟩

def ColOK (κ : ColIdx F S2) : Prop :=
  ∀ ν : ι, (F.supp ν ∩ S2).Nonempty →
    ∀ x y : {x : X // x ∈ F.supp ν ∩ S2},
      κ ⟨x.1, (Finset.mem_inter.mp x.2).2⟩ ⟨ν, (Finset.mem_inter.mp x.2).1⟩ =
      κ ⟨y.1, (Finset.mem_inter.mp y.2).2⟩ ⟨ν, (Finset.mem_inter.mp y.2).1⟩

/-- 割展平（共享指标乘积 `Y = ∏_ν D_{supp ν}(dim ν)`）：条目为 1 当且仅当对每个
指标 `ν`，它在 `supp ν` 的所有位点坐标取同一个值。 -/
noncomputable def cutFlattening (hcover : S1 ∪ S2 = Finset.univ) :
    Matrix (RowIdx F S1) (ColIdx F S2) ℝ :=
  fun ρ κ => if (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
      cutValue F S1 S2 hcover ρ κ ν x hx = j) then 1 else 0

/-- (G1a) 非一致行全零：`¬ RowOK ρ → cutFlattening ρ κ = 0`。
证明：取不一致的 `ν` 与 `x,y ∈ supp ν ∩ S1`，若条目为 1 则两者等于同一个 `j`，矛盾。
（TODO：未证；本块不编译。） -/
theorem cutFlattening_eq_zero_of_not_rowOK {S1 S2 : Finset X}
    (hcover : S1 ∪ S2 = Finset.univ) {ρ : RowIdx F S1} (hρ : ¬ RowOK F S1 ρ)
    (κ : ColIdx F S2) :
    cutFlattening F S1 S2 hcover ρ κ = 0 := by
  -- TODO（未证）：从 ¬ RowOK 抽出见证 (ν, x, y, hne)；
  -- 反设条目为 1，则 ∃ j，∀ x hx，cutValue ... = j；对 x、y 应用得矛盾。
  done

/-- (G1b) 非一致列全零。 -/
theorem cutFlattening_eq_zero_of_not_colOK {S1 S2 : Finset X}
    (hcover : S1 ∪ S2 = Finset.univ) (ρ : RowIdx F S1) {κ : ColIdx F S2}
    (hκ : ¬ ColOK F S2 κ) :
    cutFlattening F S1 S2 hcover ρ κ = 0 := by
  -- TODO（未证）：同 G1a。
  done

/-- (G2a) admissible 行 ≃ (Int1 指标指派) × (Crossing 指标指派)。 -/
noncomputable def rowOK_equiv {S1 S2 : Finset X} (hdisj : Disjoint S1 S2)
    (hcover : S1 ∪ S2 = Finset.univ) :
    {ρ : RowIdx F S1 // RowOK F S1 ρ} ≃
      ((ν : {ν : ι // F.supp ν ⊆ S1}) → Fin (F.dim ν.1)) ×
      ((ν : {ν : ι // Crossing F S1 S2 ν}) → Fin (F.dim ν.1)) := by
  -- TODO（未证）：正向取每个指标在 S1 一侧的常值（内部指标和 crossing 指标在 S1 上都非空）；
  -- 逆向：给定 (a, c)，对位点 x ∈ S1 和指标 ν ∋ x 按 ν 属于 Int1 或 Crossing 取值 a/c；
  -- 左右互逆用 funext 与分歧消去（Disjoint S1 S2、hcover）。
  done

noncomputable def colOK_equiv {S1 S2 : Finset X} (hdisj : Disjoint S1 S2)
    (hcover : S1 ∪ S2 = Finset.univ) :
    {κ : ColIdx F S2 // ColOK F S2 κ} ≃
      ((ν : {ν : ι // F.supp ν ⊆ S2}) → Fin (F.dim ν.1)) ×
      ((ν : {ν : ι // Crossing F S1 S2 ν}) → Fin (F.dim ν.1)) := by
  -- TODO（未证）：对称于 G2a。
  done

/-- (G3) admissible 行/列上：`cutFlattening ρ κ = 1 ↔ crossing 指派相等`，
即限制到 admissible 行列后展平恰为 `blockMatrix A0 A1 C`。 -/
theorem cutFlattening_on_OK {S1 S2 : Finset X} (hdisj : Disjoint S1 S2)
    (hcover : S1 ∪ S2 = Finset.univ)
    {ρ : RowIdx F S1} {κ : ColIdx F S2} (hρ : RowOK F S1 ρ) (hκ : ColOK F S2 κ) :
    cutFlattening F S1 S2 hcover ρ κ =
      if (rowOK_equiv F S1 S2 hdisj hcover ⟨ρ, hρ⟩).2 =
         (colOK_equiv F S1 S2 hdisj hcover ⟨κ, hκ⟩).2 then (1 : ℝ) else 0 := by
  -- TODO（未证）：→：条目为 1 ⇒ 每个 crossing ν 的坐标全相等 ⇒ 两个 crossing 指派逐项相等；
  -- ←：crossing 指派相等 + RowOK/ColOK ⇒ 对每个 ν 所有位点坐标相等。
  -- 内部指标只出现在一侧（Int1 只由 RowOK 约束，Int2 只由 ColOK 约束），不产生跨侧条件。
  done

/-- (G4) 一般割的 Theorem 2.1：把 (G1)–(G3) 接入 `rank_bound_of_block_embedding`。 -/
theorem rank_bound_generalCut {S1 S2 : Finset X} (hdisj : Disjoint S1 S2)
    (hcover : S1 ∪ S2 = Finset.univ) (hS1 : S1.Nonempty) (hS2 : S2.Nonempty)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (RowIdx F S1) (ColIdx F S2) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (cutFlattening F S1 S2 hcover - (Z + G))) ≤
      ε * Real.sqrt (frobSq (cutFlattening F S1 S2 hcover))) :
    (1 - ε ^ 2) *
        (Fintype.card ((ν : {ν : ι // Crossing F S1 S2 ν}) → Fin (F.dim ν.1)) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  -- TODO（未证）：
  -- let eRow : A0 × C → RowIdx F S1 := Subtype.val ∘ (rowOK_equiv ...).symm
  -- let eCol : A1 × C → ColIdx F S2 := Subtype.val ∘ (colOK_equiv ...).symm
  -- 由 G2 得二者单射；由 G1a/G1b 得 range 之外为 0；
  -- 由 G3 得 range 上等于 blockMatrix A0 A1 C（其中 A0 = Int1 指派，A1 = Int2 指派，C = Crossing 指派）；
  -- exact rank_bound_of_block_embedding eRow eCol heRow heCol hq hε0 hε1 ...
  done

end GeneralCutSkeleton
```

> 说明：上面骨架每个定理的 `:= by ... done` 是**未编译的伪代码占位**（`done` 是占位符，不是 Lean 关键字；整个骨架块不进入 §6 的已编译代码），真实补全会把这些替换为完整证明；缺口与证明计划见 §3 的 1–3 条以及上面每个 `TODO` 注释。若要做完整形式化，工作量主要在 `rowOK_equiv` / `colOK_equiv` 的构造和 `frobSq` 的块分解计数，估计是新文件 200–400 行；与 Theorem 2.1 的数值/整除论证无关（那部分已由 `rank_bound_of_blockMatrix` 完成）。

---

## 4. 编译与公理检查记录（证据）

- 环境：Lean 4.36.0（`C:\Users\李\AppData\Local\lean\4.36.0\bin\lean.exe`），Mathlib v4.36.0（`C:\Users\李\Documents\deepseek-harness\default-workspace\lean\mathlib4`）。
- 临时编译目录：`%TEMP%\atg_general_y`（不属于交付物）；先将 `higher-cost/lean` 的 `ATGRankBound.lean`、`ATGDivisibility.lean`、`ATGAssembly.lean` 原样拷入并编成 `.olean`，再编译 §6 的 `GeneralY.lean`。
- 复现命令（PowerShell，`$tmp` 为临时目录、`$m` 为 Mathlib 根目录）：

```powershell
$paths = @($tmp, "$m\.lake\build\lib\lean")
Get-ChildItem "$m\.lake\packages" -Directory | ForEach-Object {
  $p = Join-Path $_.FullName '.lake\build\lib\lean'
  if (Test-Path $p) { $paths += $p }
}
$env:LEAN_PATH = ($paths -join ';')
Push-Location $tmp
lean -o ATGRankBound.olean ATGRankBound.lean        # exit 0 (~14 s)
lean -o ATGDivisibility.olean ATGDivisibility.lean  # exit 0 (~14 s)
lean -o ATGAssembly.olean ATGAssembly.lean          # exit 0 (~14 s)
lean GeneralY.lean                                  # exit 0 (~14 s), 无任何输出
Pop-Location
```

- 结果（2026-12-21）：
  - `lean GeneralY.lean`：**exit 0，stdout/stderr 均为空（无 error、无 warning）**；文件 558 行。
  - `Select-String -Pattern '\b(sorry|axiom|admit|native_decide)\b' GeneralY.lean`：**无匹配**。
  - 将 §6 代码原样存为 `GeneralY.lean` 并从零编译即得到上述结果（`ATGRankBound/ATGDivisibility/ATGAssembly` 的 `.olean` 另由原文件现编）。
- 公理检查（`import GeneralY` 后逐条 `#print axioms`）：以下 19 个声明**全部只依赖** `[propext, Classical.choice, Quot.sound]`，无自定义 axiom、无 `Lean.ofReduceBool`：

```text
ATG.GeneralY.jBlock, rank_jBlock, frobSq_jBlock, exists_small_block,
rank_bound_of_jBlock, frobSq_reindex, reindex_blockMatrix, frobSq_blockMatrix,
rank_blockMatrix, rank_bound_of_blockMatrix, twoSiteY_apply,
twoSiteY_eq_blockMatrix, frobSq_twoSiteY, rank_twoSiteY, card_pi_fin,
rank_bound_twoSite, rank_bound_twoSite_prod, frobSq_eq_submatrix_of_support,
rank_bound_of_block_embedding
  → 均 depends on axioms: [propext, Classical.choice, Quot.sound]
```

- 工作区改动：只新增 `higher-cost/atg-team/general-y-attempt.md`（本文件）；主 lean 文件、`lakefile.toml`、`ATGTensor.lean` 等均未改。`GeneralY.lean` 不在工作区，只作为 §6 的代码块交付。

---

## 5. 建议的下一步（给 lead）

1. 若要推进完整一般割：把 §3.1 骨架里 `rowOK_equiv`/`colOK_equiv`/`cutFlattening_on_OK`/`cutFlattening_eq_zero_of_not_rowOK/colOK` 四组引理补成新文件（建议名 `ATGGeneralY.lean`，`import GeneralY`），然后 `rank_bound_generalCut` 只需套用 `rank_bound_of_block_embedding`。
2. 若只取最小可发布成果：§6 的 `rank_bound_twoSite_prod` 已经是**无条件的二站点割 Theorem 2.1**（含一般 `G`、真实误差 `ε`、`q,b` 显示界），并且与 `rank_bound_identity` 互补；可以直接并入 `higher-cost/lean`（需要新建文件并在 `lakefile.toml` 的 `defaultTargets`/`lean_lib` 中加入，此次按任务要求未动）。
3. 注意：源文中 `Y` 是 `D_{I_ν}(d_ν)` 的乘积，`twoSiteY` 是按其**显式张量乘积公式**写出的矩阵（而不是从 `ATGTensor.restrict` 推出来的）；若要与 `ATGTensor.lean`/`atg_tensor.py` 对接，另需一个小桥接引理。这不影响二站点数值下界本身。

---

## 6. 完整可编译 Lean 代码（`GeneralY.lean`，558 行，原样取自实际编译的文件）

```lean
import Mathlib
import ATGAssembly

/-!
# General-`Y` reduction for ATG Theorem 2.1 (p.6)

Scratch file for task-44.  Part 1: the block flattening `J_{m1×m2} ⊗ I_r`,
the averaging/pigeonhole step, and the reduction of the general block
flattening to `ATG.Assembly.rank_bound_identity`.
-/

open Matrix
open scoped RealInnerProductSpace

namespace ATG.GeneralY

open ATG.RankBound
open ATG.Assembly

/-! ## 1. The block flattening `J_{m1×m2} ⊗ I_r` -/

/-- The block flattening matrix `J_{m1×m2} ⊗ I_r`: rows are `(a, i)`, columns are
`(b, j)`, and the entry is `1` iff the crossing coordinates `i` and `j` agree. -/
def jBlock (m1 m2 r : ℕ) : Matrix (Fin m1 × Fin r) (Fin m2 × Fin r) ℝ :=
  fun x y => if x.2 = y.2 then (1 : ℝ) else 0

@[simp] lemma jBlock_apply (m1 m2 r : ℕ) (x : Fin m1 × Fin r) (y : Fin m2 × Fin r) :
    jBlock m1 m2 r x y = if x.2 = y.2 then (1 : ℝ) else 0 := rfl

/-- The `(a,b)` identity block of a matrix with the block-flattening shape. -/
def blockOf {m1 m2 r : ℕ} {α : Type*}
    (A : Matrix (Fin m1 × Fin r) (Fin m2 × Fin r) α) (a : Fin m1) (b : Fin m2) :
    Matrix (Fin r) (Fin r) α :=
  fun i j => A (a, i) (b, j)

@[simp] lemma blockOf_jBlock (m1 m2 r : ℕ) (a : Fin m1) (b : Fin m2) :
    blockOf (jBlock m1 m2 r) a b = 1 := by
  ext i j
  simp [blockOf, jBlock, Matrix.one_apply]

lemma blockOf_sub {m1 m2 r : ℕ} (A B : Matrix (Fin m1 × Fin r) (Fin m2 × Fin r) ℝ)
    (a : Fin m1) (b : Fin m2) :
    blockOf (A - B) a b = blockOf A a b - blockOf B a b := rfl

lemma frobSq_eq_sum_blockSq {m1 m2 r : ℕ}
    (E : Matrix (Fin m1 × Fin r) (Fin m2 × Fin r) ℝ) :
    frobSq E = ∑ a : Fin m1, ∑ b : Fin m2, frobSq (blockOf E a b) := by
  have hR : (∑ a : Fin m1, ∑ b : Fin m2, frobSq (blockOf E a b))
      = ∑ a : Fin m1, ∑ b : Fin m2, ∑ i : Fin r, ∑ j : Fin r, (E (a, i) (b, j)) ^ 2 := rfl
  rw [hR]
  unfold frobSq
  calc (∑ x : Fin m1 × Fin r, ∑ y : Fin m2 × Fin r, (E x y) ^ 2)
      = ∑ a : Fin m1, ∑ i : Fin r, ∑ y : Fin m2 × Fin r, (E (a, i) y) ^ 2 :=
          Fintype.sum_prod_type (fun x : Fin m1 × Fin r => ∑ y : Fin m2 × Fin r, (E x y) ^ 2)
    _ = ∑ a : Fin m1, ∑ i : Fin r, ∑ b : Fin m2, ∑ j : Fin r, (E (a, i) (b, j)) ^ 2 := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => ?_))
          exact Fintype.sum_prod_type (fun y : Fin m2 × Fin r => (E (a, i) y) ^ 2)
    _ = ∑ a : Fin m1, ∑ b : Fin m2, ∑ i : Fin r, ∑ j : Fin r, (E (a, i) (b, j)) ^ 2 := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          exact Finset.sum_comm

lemma frobSq_jBlock (m1 m2 r : ℕ) :
    frobSq (jBlock m1 m2 r) = ((r * (m1 * m2) : ℕ) : ℝ) := by
  rw [frobSq_eq_sum_blockSq]
  simp only [blockOf_jBlock, frobSq_one]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- Rank of the block flattening `J ⊗ I_r` is `r` (for nonempty block index sets). -/
lemma rank_jBlock {m1 m2 r : ℕ} (hm1 : 0 < m1) (hm2 : 0 < m2) :
    Matrix.rank (jBlock m1 m2 r) = r := by
  let U : Matrix (Fin m1 × Fin r) (Fin r) ℝ := fun x k => if x.2 = k then 1 else 0
  let V : Matrix (Fin r) (Fin m2 × Fin r) ℝ := fun k y => if k = y.2 then 1 else 0
  have hUV : U * V = jBlock m1 m2 r := by
    ext x y
    rcases x with ⟨a, i⟩
    rcases y with ⟨b, j⟩
    change (∑ k : Fin r, (if i = k then (1 : ℝ) else 0) * (if k = j then 1 else 0)) =
      (if i = j then (1 : ℝ) else 0)
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro h; simp at h
    · rw [Finset.sum_eq_zero]
      · simp [hij]
      · intro k _
        by_cases hik : i = k
        · subst hik; simp [hij]
        · simp [hik]
  have hU : U.rank = r := by
    apply le_antisymm
    · simpa using Matrix.rank_le_card_width U
    · let r0 : Fin r → Fin m1 × Fin r := fun i => (⟨0, hm1⟩, i)
      have hsub : U.submatrix r0 id = 1 := by
        ext i j
        simp [Matrix.submatrix, U, r0, Matrix.one_apply]
      have hle := Matrix.rank_submatrix_le U r0 id
      rw [hsub, Matrix.rank_one] at hle
      simpa using hle
  have hV : V.rank = r := by
    apply le_antisymm
    · simpa using Matrix.rank_le_card_height V
    · let c0 : Fin r → Fin m2 × Fin r := fun j => (⟨0, hm2⟩, j)
      have hsub : V.submatrix id c0 = 1 := by
        ext i j
        simp [Matrix.submatrix, V, c0, Matrix.one_apply]
      have hle := Matrix.rank_submatrix_le V id c0
      rw [hsub, Matrix.rank_one] at hle
      simpa using hle
  rw [← hUV]
  apply le_antisymm
  · simpa [hU] using Matrix.rank_mul_le_left U V
  · have hge := Matrix.rank_mul_ge U V
    simpa [hU, hV, Fintype.card_fin] using hge

/-! ## 2. Averaging over the identity blocks -/

/-- Averaging/pigeonhole: if the squared Frobenius norm of `E` is at most
`ε² · r · (m1·m2)`, then some `(a,b)` identity block has squared Frobenius norm
at most `ε² · r`. -/
theorem exists_small_block {m1 m2 r : ℕ} (hm1 : 0 < m1) (hm2 : 0 < m2) {ε : ℝ}
    {E : Matrix (Fin m1 × Fin r) (Fin m2 × Fin r) ℝ}
    (hE : frobSq E ≤ ε ^ 2 * ((r * (m1 * m2) : ℕ) : ℝ)) :
    ∃ a : Fin m1, ∃ b : Fin m2, frobSq (blockOf E a b) ≤ ε ^ 2 * (r : ℝ) := by
  by_contra h
  push Not at h
  have hne : (Finset.univ : Finset (Fin m1 × Fin m2)).Nonempty :=
    ⟨(⟨0, hm1⟩, ⟨0, hm2⟩), Finset.mem_univ _⟩
  have hlt : ∑ x : Fin m1 × Fin m2, (ε ^ 2 * (r : ℝ)) <
      ∑ x : Fin m1 × Fin m2, frobSq (blockOf E x.1 x.2) := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro x _
    exact h x.1 x.2
  have hsum : ∑ x : Fin m1 × Fin m2, frobSq (blockOf E x.1 x.2) = frobSq E := by
    rw [Fintype.sum_prod_type]
    exact (frobSq_eq_sum_blockSq E).symm
  rw [hsum] at hlt
  have hcard : ∑ _x : Fin m1 × Fin m2, (ε ^ 2 * (r : ℝ)) =
      ε ^ 2 * ((r * (m1 * m2) : ℕ) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hcard] at hlt
  exact not_lt_of_ge hE hlt

/-! ## 3. Reduction of the block flattening to `rank_bound_identity` -/

/-- **Theorem 2.1 for a `J_{m1×m2} ⊗ I_r` block flattening** (general `m1, m2`,
general `G`).  This is the end of the reduction: once the flattening of `Y`,
after deleting zero rows/columns, is `J ⊗ I_r`, the rank bound follows from
the averaging lemma plus `ATG.Assembly.rank_bound_identity`. -/
theorem rank_bound_of_jBlock {m1 m2 r b q : ℕ} (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (Fin m1 × Fin r) (Fin m2 × Fin r) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (jBlock m1 m2 r - (Z + G))) ≤
      ε * Real.sqrt (frobSq (jBlock m1 m2 r))) :
    (1 - ε ^ 2) * (r : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  have hE2 : frobSq (jBlock m1 m2 r - (Z + G)) ≤ ε ^ 2 * ((r * (m1 * m2) : ℕ) : ℝ) := by
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hE 2
    rw [Real.sq_sqrt (frobSq_nonneg _), mul_pow, Real.sq_sqrt (frobSq_nonneg _),
      frobSq_jBlock] at hpow
    exact hpow
  obtain ⟨a, b0, hsmall⟩ := exists_small_block hm1 hm2 hE2
  let row : Fin r → Fin m1 × Fin r := fun i => (a, i)
  let col : Fin r → Fin m2 × Fin r := fun j => (b0, j)
  let Z₀ : Matrix (Fin r) (Fin r) ℝ := Z.submatrix row col
  let G₀ : Matrix (Fin r) (Fin r) ℝ := G.submatrix row col
  have hZ₀ : ∀ i j, ∃ k : ℤ, Z₀ i j = (k : ℝ) / (2 : ℝ) ^ b := fun i j => hZ (row i) (col j)
  have hG₀ : ∀ i j, ∃ k : ℤ, G₀ i j = (k : ℝ) * (2 : ℝ) ^ q := fun i j => hG (row i) (col j)
  have hmat : (1 : Matrix (Fin r) (Fin r) ℝ) - (Z₀ + G₀) =
      blockOf (jBlock m1 m2 r - (Z + G)) a b0 := by
    ext i j
    simp [Z₀, G₀, row, col, blockOf, jBlock, Matrix.submatrix, Matrix.one_apply]
  have hE₀ : Real.sqrt (frobSq (1 - (Z₀ + G₀))) ≤ ε * Real.sqrt (r : ℝ) := by
    rw [hmat]
    calc Real.sqrt (frobSq (blockOf (jBlock m1 m2 r - (Z + G)) a b0))
        ≤ Real.sqrt (ε ^ 2 * (r : ℝ)) := Real.sqrt_le_sqrt hsmall
      _ = ε * Real.sqrt (r : ℝ) := by
            rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε0]
  have hmain := rank_bound_identity (r := r) (b := b) (q := q) hq hε0 hε1 hZ₀ hG₀ hE₀
  have hsub : Matrix.rank Z₀ ≤ Matrix.rank Z := Matrix.rank_submatrix_le Z row col
  have hsubR : (Matrix.rank Z₀ : ℝ) ≤ (Matrix.rank Z : ℝ) := by exact_mod_cast hsub
  exact hmain.trans hsubR

/-! ## 4. Arbitrary finite block index types and reindexing transport -/

/-- The block flattening `J_{A×B} ⊗ I_C` on arbitrary finite index types. -/
def blockMatrix (A B C : Type*) [Fintype A] [Fintype B] [Fintype C] [DecidableEq C] :
    Matrix (A × C) (B × C) ℝ :=
  fun x y => if x.2 = y.2 then (1 : ℝ) else 0

lemma frobSq_reindex {m m' n n' : Type*} [Fintype m] [Fintype m'] [Fintype n] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℝ) :
    frobSq ((Matrix.reindex e₁ e₂) A) = frobSq A := by
  unfold frobSq
  rw [Matrix.reindex_apply]
  simp only [Matrix.submatrix_apply]
  calc (∑ i : m', ∑ j : n', (A (e₁.symm i) (e₂.symm j)) ^ 2)
      = ∑ i : m, ∑ j : n', (A i (e₂.symm j)) ^ 2 :=
        Equiv.sum_comp e₁.symm (fun i : m => ∑ j : n', (A i (e₂.symm j)) ^ 2)
    _ = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact Equiv.sum_comp e₂.symm (fun j : n => (A i j) ^ 2)

lemma reindex_blockMatrix {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    (eA : A ≃ Fin (Fintype.card A)) (eB : B ≃ Fin (Fintype.card B))
    (eC : C ≃ Fin (Fintype.card C)) :
    Matrix.reindex (eA.prodCongr eC) (eB.prodCongr eC) (blockMatrix A B C) =
      jBlock (Fintype.card A) (Fintype.card B) (Fintype.card C) := by
  ext i j
  have h1 : (eA.prodCongr eC).symm i = (eA.symm i.1, eC.symm i.2) := rfl
  have h2 : (eB.prodCongr eC).symm j = (eB.symm j.1, eC.symm j.2) := rfl
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]
  by_cases h : i.2 = j.2
  · simp [blockMatrix, jBlock, h]
  · simp [blockMatrix, jBlock, h]

lemma frobSq_blockMatrix {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C] :
    frobSq (blockMatrix A B C) =
      ((Fintype.card C * (Fintype.card A * Fintype.card B) : ℕ) : ℝ) := by
  classical
  let mA := Fintype.card A
  let mB := Fintype.card B
  let rC := Fintype.card C
  let eA : A ≃ Fin mA := Fintype.equivFin A
  let eB : B ≃ Fin mB := Fintype.equivFin B
  let eC : C ≃ Fin rC := Fintype.equivFin C
  have h := frobSq_reindex (eA.prodCongr eC) (eB.prodCongr eC) (blockMatrix A B C)
  have hY := reindex_blockMatrix eA eB eC
  rw [hY, frobSq_jBlock] at h
  simpa [mA, mB, rC, eA, eB, eC] using h.symm

lemma rank_blockMatrix {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    [Nonempty A] [Nonempty B] :
    Matrix.rank (blockMatrix A B C) = Fintype.card C := by
  classical
  let mA := Fintype.card A
  let mB := Fintype.card B
  let rC := Fintype.card C
  let eA : A ≃ Fin mA := Fintype.equivFin A
  let eB : B ≃ Fin mB := Fintype.equivFin B
  let eC : C ≃ Fin rC := Fintype.equivFin C
  have h := Matrix.rank_reindex (eA.prodCongr eC) (eB.prodCongr eC) (blockMatrix A B C)
  rw [reindex_blockMatrix eA eB eC] at h
  have hmA : 0 < mA := by simpa [mA] using Fintype.card_pos_iff.mpr ‹Nonempty A›
  have hmB : 0 < mB := by simpa [mB] using Fintype.card_pos_iff.mpr ‹Nonempty B›
  rw [rank_jBlock hmA hmB] at h
  simpa [rC] using h.symm

/-- **Theorem 2.1 for a general `J ⊗ I_C` block flattening** over arbitrary finite
index types `A, B, C`: if `Z, G` have the block-flattening shape and `Y = J ⊗ I_C`,
`‖Y - (Z+G)‖_F ≤ ε ‖Y‖_F`, then `rank Z ≥ (1-ε²)|C| (q - log₂(1+ε/√(1-ε²)))/(q+b)`. -/
theorem rank_bound_of_blockMatrix {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq C] [Nonempty A] [Nonempty B] {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (A × C) (B × C) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (blockMatrix A B C - (Z + G))) ≤
      ε * Real.sqrt (frobSq (blockMatrix A B C))) :
    (1 - ε ^ 2) * (Fintype.card C : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  classical
  let mA := Fintype.card A
  let mB := Fintype.card B
  let rC := Fintype.card C
  let eA : A ≃ Fin mA := Fintype.equivFin A
  let eB : B ≃ Fin mB := Fintype.equivFin B
  let eC : C ≃ Fin rC := Fintype.equivFin C
  let eRow : A × C ≃ Fin mA × Fin rC := eA.prodCongr eC
  let eCol : B × C ≃ Fin mB × Fin rC := eB.prodCongr eC
  let Z' : Matrix (Fin mA × Fin rC) (Fin mB × Fin rC) ℝ := Matrix.reindex eRow eCol Z
  let G' : Matrix (Fin mA × Fin rC) (Fin mB × Fin rC) ℝ := Matrix.reindex eRow eCol G
  have hZ' : ∀ i j, ∃ k : ℤ, Z' i j = (k : ℝ) / (2 : ℝ) ^ b := by
    intro i j
    have h := hZ (eRow.symm i) (eCol.symm j)
    simpa [Z', Matrix.reindex_apply, Matrix.submatrix_apply] using h
  have hG' : ∀ i j, ∃ k : ℤ, G' i j = (k : ℝ) * (2 : ℝ) ^ q := by
    intro i j
    have h := hG (eRow.symm i) (eCol.symm j)
    simpa [G', Matrix.reindex_apply, Matrix.submatrix_apply] using h
  have hsub : (Matrix.reindex eRow eCol) (blockMatrix A B C - (Z + G)) =
      jBlock mA mB rC - (Z' + G') := by
    ext i j
    have hr : (eRow.symm i).2 = eC.symm i.2 := rfl
    have hc : (eCol.symm j).2 = eC.symm j.2 := rfl
    have h2 : (eC.symm i.2 = eC.symm j.2) ↔ (i.2 = j.2) :=
      ⟨fun h => eC.symm.injective h, fun h => by rw [h]⟩
    simp only [Z', G', Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.add_apply, blockMatrix, jBlock, hr, hc, h2]
  have hY : (Matrix.reindex eRow eCol) (blockMatrix A B C) = jBlock mA mB rC :=
    reindex_blockMatrix eA eB eC
  have hE' : Real.sqrt (frobSq (jBlock mA mB rC - (Z' + G'))) ≤
      ε * Real.sqrt (frobSq (jBlock mA mB rC)) := by
    rw [← hsub, ← hY, frobSq_reindex eRow eCol, frobSq_reindex eRow eCol]
    exact hE
  have hmA : 0 < mA := by simpa [mA] using Fintype.card_pos_iff.mpr ‹Nonempty A›
  have hmB : 0 < mB := by simpa [mB] using Fintype.card_pos_iff.mpr ‹Nonempty B›
  have hmain := rank_bound_of_jBlock (m1 := mA) (m2 := mB) (r := rC) hmA hmB hq hε0 hε1
    hZ' hG' hE'
  have hrank : Matrix.rank Z' = Matrix.rank Z := Matrix.rank_reindex eRow eCol Z
  rw [hrank] at hmain
  simpa [rC] using hmain

/-! ## 5. Two-site product of shared indices: the flattening is `J ⊗ I_C` -/

section TwoSite

/-- Local basis at site `0` for a two-site product of shared indices: assignments
of the internal-site-0 indices and of the crossing indices. -/
abbrev Site0 (ι0 ιc : Type*) (d0 : ι0 → ℕ) (dc : ιc → ℕ) : Type _ :=
  ((ν : ι0) → Fin (d0 ν)) × ((ν : ιc) → Fin (dc ν))

/-- Local basis at site `1` for a two-site product of shared indices: assignments
of the internal-site-1 indices and of the crossing indices. -/
abbrev Site1 (ι1 ιc : Type*) (d1 : ι1 → ℕ) (dc : ιc → ℕ) : Type _ :=
  ((ν : ι1) → Fin (d1 ν)) × ((ν : ιc) → Fin (dc ν))

lemma prod_ite_one_eq_ite {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, DecidableEq (α i)]
    (a b : (i : ι) → α i) :
    (∏ i : ι, (if a i = b i then (1 : ℝ) else 0)) = if a = b then 1 else 0 := by
  classical
  by_cases h : a = b
  · subst h; simp
  · rw [show (if a = b then (1 : ℝ) else 0) = 0 by simp [h]]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra h'
      push Not at h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Entrywise formula for the two-site flattening of a product of shared-index
tensors `∏_ν D_{I_ν}(d_ν)` in the product basis:

* each internal-site-0 index `ν : ι0` has support `{0}` and contributes
  `D_{{0}}(d0 ν) = ∑_j e_j`, i.e. the constant-`1` vector at site `0`;
* each internal-site-1 index `μ : ι1` contributes the constant-`1` vector at site `1`;
* each crossing index `λ : ιc` has support `{0,1}` and contributes
  `D_{{0,1}}(dc λ) = ∑_j e_j ⊗ e_j`, i.e. `1` iff the two values agree.

In the product basis the product of these factors is literally the expression
below. -/
noncomputable def twoSiteY {ι0 ι1 ιc : Type*} [Fintype ι0] [Fintype ι1] [Fintype ιc]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ιc]
    (d0 : ι0 → ℕ) (d1 : ι1 → ℕ) (dc : ιc → ℕ) :
    Matrix (Site0 ι0 ιc d0 dc) (Site1 ι1 ιc d1 dc) ℝ :=
  fun x y => (∏ _ : ι0, (1 : ℝ)) * (∏ _ : ι1, (1 : ℝ)) *
    (∏ l : ιc, (if x.2 l = y.2 l then (1 : ℝ) else 0))

/-- The two-site shared-index product flattening has `0/1` entries, equal to `1`
iff all crossing coordinates agree. -/
lemma twoSiteY_apply {ι0 ι1 ιc : Type*} [Fintype ι0] [Fintype ι1] [Fintype ιc]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ιc]
    (d0 : ι0 → ℕ) (d1 : ι1 → ℕ) (dc : ιc → ℕ)
    (x : Site0 ι0 ιc d0 dc) (y : Site1 ι1 ιc d1 dc) :
    twoSiteY d0 d1 dc x y = if x.2 = y.2 then (1 : ℝ) else 0 := by
  classical
  simp only [twoSiteY, Finset.prod_const, Finset.card_univ, one_pow, mul_one, one_mul]
  exact prod_ite_one_eq_ite x.2 y.2

/-- The two-site shared-index flattening is exactly the block matrix `J ⊗ I_C`. -/
lemma twoSiteY_eq_blockMatrix {ι0 ι1 ιc : Type*} [Fintype ι0] [Fintype ι1] [Fintype ιc]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ιc]
    (d0 : ι0 → ℕ) (d1 : ι1 → ℕ) (dc : ιc → ℕ) :
    twoSiteY d0 d1 dc =
      blockMatrix ((ν : ι0) → Fin (d0 ν)) ((ν : ι1) → Fin (d1 ν))
        ((ν : ιc) → Fin (dc ν)) := by
  classical
  ext x y
  simp only [twoSiteY, blockMatrix, Finset.prod_const, Finset.card_univ, one_pow, mul_one, one_mul]
  exact prod_ite_one_eq_ite x.2 y.2

lemma frobSq_twoSiteY {ι0 ι1 ιc : Type*} [Fintype ι0] [Fintype ι1] [Fintype ιc]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ιc]
    (d0 : ι0 → ℕ) (d1 : ι1 → ℕ) (dc : ιc → ℕ) :
    frobSq (twoSiteY d0 d1 dc) =
      ((Fintype.card ((ν : ιc) → Fin (dc ν)) *
        (Fintype.card ((ν : ι0) → Fin (d0 ν)) *
         Fintype.card ((ν : ι1) → Fin (d1 ν))) : ℕ) : ℝ) := by
  classical
  rw [twoSiteY_eq_blockMatrix, frobSq_blockMatrix]

lemma rank_twoSiteY {ι0 ι1 ιc : Type*} [Fintype ι0] [Fintype ι1] [Fintype ιc]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ιc]
    (d0 : ι0 → ℕ) (d1 : ι1 → ℕ) (dc : ιc → ℕ)
    (hd0 : ∀ ν, 0 < d0 ν) (hd1 : ∀ ν, 0 < d1 ν) :
    Matrix.rank (twoSiteY d0 d1 dc) = Fintype.card ((ν : ιc) → Fin (dc ν)) := by
  classical
  have : Nonempty ((ν : ι0) → Fin (d0 ν)) := ⟨fun ν => ⟨0, hd0 ν⟩⟩
  have : Nonempty ((ν : ι1) → Fin (d1 ν)) := ⟨fun ν => ⟨0, hd1 ν⟩⟩
  rw [twoSiteY_eq_blockMatrix]
  exact rank_blockMatrix

lemma card_pi_fin {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) :
    Fintype.card ((ν : ι) → Fin (d ν)) = ∏ ν : ι, d ν := by
  rw [Fintype.card_pi]
  simp

/-- **ATG Theorem 2.1 (p.6) for two-site cuts.**  For a product of shared
indices on two sites (internal indices on either site and crossing indices),
the flattening of `Y` is `J ⊗ I_C` with `|C| = ∏_{crossing} d_ν`, and the rank
of the flattening of `Z` satisfies the Theorem 2.1 bound with `r = |C|`. -/
theorem rank_bound_twoSite {ι0 ι1 ιc : Type*} [Fintype ι0] [Fintype ι1] [Fintype ιc]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ιc]
    (d0 : ι0 → ℕ) (d1 : ι1 → ℕ) (dc : ιc → ℕ)
    (hd0 : ∀ ν, 0 < d0 ν) (hd1 : ∀ ν, 0 < d1 ν)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (Site0 ι0 ιc d0 dc) (Site1 ι1 ιc d1 dc) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (twoSiteY d0 d1 dc - (Z + G))) ≤
      ε * Real.sqrt (frobSq (twoSiteY d0 d1 dc))) :
    (1 - ε ^ 2) * (Fintype.card ((ν : ιc) → Fin (dc ν)) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  classical
  have : Nonempty ((ν : ι0) → Fin (d0 ν)) := ⟨fun ν => ⟨0, hd0 ν⟩⟩
  have : Nonempty ((ν : ι1) → Fin (d1 ν)) := ⟨fun ν => ⟨0, hd1 ν⟩⟩
  have hY := twoSiteY_eq_blockMatrix d0 d1 dc
  rw [hY] at hE
  exact rank_bound_of_blockMatrix hq hε0 hε1 hZ hG hE

/-- Two-site Theorem 2.1 with `r` displayed as the explicit product of the
crossing dimensions. -/
theorem rank_bound_twoSite_prod {ι0 ι1 ιc : Type*} [Fintype ι0] [Fintype ι1] [Fintype ιc]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ιc]
    (d0 : ι0 → ℕ) (d1 : ι1 → ℕ) (dc : ιc → ℕ)
    (hd0 : ∀ ν, 0 < d0 ν) (hd1 : ∀ ν, 0 < d1 ν)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (Site0 ι0 ιc d0 dc) (Site1 ι1 ιc d1 dc) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (twoSiteY d0 d1 dc - (Z + G))) ≤
      ε * Real.sqrt (frobSq (twoSiteY d0 d1 dc))) :
    (1 - ε ^ 2) * ((∏ ν : ιc, dc ν : ℕ) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  have h := rank_bound_twoSite d0 d1 dc hd0 hd1 hq hε0 hε1 hZ hG hE
  rwa [card_pi_fin dc] at h

end TwoSite

/-! ## 6. Deleting zero rows and columns: embedding the block flattening -/

section Embedding

/-- If `Y` is supported on the ranges of injective row/column maps `eRow, eCol`,
its squared Frobenius norm equals that of the submatrix on these ranges. -/
lemma frobSq_eq_submatrix_of_support {R K A B : Type*}
    [Fintype R] [Fintype K] [Fintype A] [Fintype B]
    (eRow : A → R) (eCol : B → K) (heRow : Function.Injective eRow)
    (heCol : Function.Injective eCol) (Y : Matrix R K ℝ)
    (houtRow : ∀ r c, r ∉ Set.range eRow → Y r c = 0)
    (houtCol : ∀ r c, c ∉ Set.range eCol → Y r c = 0) :
    frobSq Y = frobSq (Y.submatrix eRow eCol) := by
  classical
  unfold frobSq
  have hrow : ∑ r : R, ∑ c : K, (Y r c) ^ 2 =
      ∑ r ∈ Finset.univ.image eRow, ∑ c : K, (Y r c) ^ 2 := by
    rw [Finset.sum_subset (Finset.subset_univ (Finset.univ.image eRow))]
    intro r _ hr
    have hrr : r ∉ Set.range eRow := by
      rintro ⟨a, rfl⟩
      exact hr (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    exact Finset.sum_eq_zero (fun c _ => by simp [houtRow r c hrr])
  rw [hrow]
  have hcol : ∀ r : R, ∑ c : K, (Y r c) ^ 2 =
      ∑ c ∈ Finset.univ.image eCol, (Y r c) ^ 2 := by
    intro r
    rw [Finset.sum_subset (Finset.subset_univ (Finset.univ.image eCol))]
    intro c _ hc
    have hcc : c ∉ Set.range eCol := by
      rintro ⟨b, rfl⟩
      exact hc (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
    simp [houtCol r c hcc]
  calc ∑ r ∈ Finset.univ.image eRow, ∑ c : K, (Y r c) ^ 2
      = ∑ r ∈ Finset.univ.image eRow, ∑ c ∈ Finset.univ.image eCol, (Y r c) ^ 2 :=
        Finset.sum_congr rfl (fun r _ => hcol r)
    _ = ∑ x : A, ∑ c ∈ Finset.univ.image eCol, (Y (eRow x) c) ^ 2 := by
        exact Finset.sum_image (s := (Finset.univ : Finset A)) (g := eRow)
          (f := fun r : R => ∑ c ∈ Finset.univ.image eCol, (Y r c) ^ 2)
          (fun x _ y _ h => heRow h)
    _ = ∑ x : A, ∑ y : B, (Y (eRow x) (eCol y)) ^ 2 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        exact Finset.sum_image (s := (Finset.univ : Finset B)) (g := eCol)
          (f := fun c : K => (Y (eRow x) c) ^ 2)
          (fun y _ z _ h => heCol h)

/-- **Deletion of zero rows and columns.**  Suppose `Y` is zero outside the range of
injective row/column maps `eRow : A × C → R`, `eCol : B × C → K`, and on the
range `Y` equals the block flattening `J ⊗ I_C`; suppose moreover that `Y`,
`Z`, `G` satisfy the entrywise dyadic/divisible hypotheses and `‖Y-(Z+G)‖_F ≤
ε‖Y‖_F`.  Then the rank of the full flattening of `Z` satisfies the Theorem
2.1 bound with `r = |C|`.

This is the formal interface for the general-cut reduction: it remains only to
exhibit `eRow, eCol` as the inclusions of the admissible (nonzero) rows and
columns of the product flattening, with `Y` zero outside and `J ⊗ I_C` inside. -/
theorem rank_bound_of_block_embedding {R K A B C : Type*}
    [Fintype R] [Fintype K] [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    [Nonempty A] [Nonempty B]
    (eRow : A × C → R) (eCol : B × C → K)
    (heRow : Function.Injective eRow) (heCol : Function.Injective eCol)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Y Z G : Matrix R K ℝ}
    (hYoutRow : ∀ r c, r ∉ Set.range eRow → Y r c = 0)
    (hYoutCol : ∀ r c, c ∉ Set.range eCol → Y r c = 0)
    (hYin : ∀ x y, Y (eRow x) (eCol y) = if x.2 = y.2 then (1 : ℝ) else 0)
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (Y - (Z + G))) ≤ ε * Real.sqrt (frobSq Y)) :
    (1 - ε ^ 2) * (Fintype.card C : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  classical
  let Z0 : Matrix (A × C) (B × C) ℝ := Z.submatrix eRow eCol
  let G0 : Matrix (A × C) (B × C) ℝ := G.submatrix eRow eCol
  let E0 : Matrix (A × C) (B × C) ℝ := (Y - (Z + G)).submatrix eRow eCol
  have hZ0 : ∀ i j, ∃ k : ℤ, Z0 i j = (k : ℝ) / (2 : ℝ) ^ b := fun i j => hZ _ _
  have hG0 : ∀ i j, ∃ k : ℤ, G0 i j = (k : ℝ) * (2 : ℝ) ^ q := fun i j => hG _ _
  have hblock_eq : blockMatrix A B C = Y.submatrix eRow eCol := by
    ext x y
    simp [blockMatrix, hYin x y]
  have hE0eq : blockMatrix A B C - (Z0 + G0) = E0 := by
    ext x y
    simp [Z0, G0, E0, hblock_eq, Matrix.submatrix_apply]
  have hfrobE : frobSq E0 ≤ frobSq (Y - (Z + G)) := by
    unfold E0
    exact frobSq_submatrix_le (Y - (Z + G)) eRow eCol heRow heCol
  have hYfrob : frobSq Y = frobSq (blockMatrix A B C) := by
    rw [hblock_eq]
    exact frobSq_eq_submatrix_of_support eRow eCol heRow heCol Y hYoutRow hYoutCol
  have hE0' : Real.sqrt (frobSq (blockMatrix A B C - (Z0 + G0))) ≤
      ε * Real.sqrt (frobSq (blockMatrix A B C)) := by
    rw [hE0eq, ← hYfrob]
    exact (Real.sqrt_le_sqrt hfrobE).trans hE
  have hmain := rank_bound_of_blockMatrix (A := A) (B := B) (C := C) hq hε0 hε1 hZ0 hG0 hE0'
  have hsub : Matrix.rank Z0 ≤ Matrix.rank Z := Matrix.rank_submatrix_le Z eRow eCol
  exact hmain.trans (by exact_mod_cast hsub)

end Embedding

end ATG.GeneralY
```
