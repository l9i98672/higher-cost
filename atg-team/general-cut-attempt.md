# ATG Theorem 2.1 任意一般割归约（`ATG.GeneralCut`）

- 任务板：`task-45`（owner：`atg-general-y`）
- 日期：2026-12-23
- 输入（只读）：`higher-cost/atg-team/general-y-attempt.md`（§3.1 骨架）、`higher-cost/lean/ATGGeneralY.lean`（已并入主库的 task-44 成果）、`higher-cost/lean/ATGAssembly.lean`、`tmp/atg/main.tex` 第 432–518 行（p.6）。
- **一句话结论**：**task-45 列出的目标已全部完成并编译通过**：`SharedFamily`、`Loc`、`RowIdx`/`ColIdx`、`RowOK`/`ColOK`、`cutFlattening`、`cutFlattening_eq_zero_of_not_rowOK`、`cutFlattening_eq_zero_of_not_colOK`、`rowOK_equiv`、`colOK_equiv`、`cutFlattening_on_OK`、`rank_bound_generalCut`（另加显式乘积版本 `rank_bound_generalCut_prod`）全部是 Lean 4.36.0 + Mathlib v4.36.0 可编译的定义/定理，**无 `sorry`、无 `axiom`、无 `admit`、无 `native_decide`**。由此，任意一般割（两侧任意多个位点、任意非空支撑的共享指标、任意 crossing/内部指标）的共享指标乘积展平归约到 `ATG.GeneralY.rank_bound_of_block_embedding` 已完整形式化。工作区内**只新增本报告文件**；未改动任何主 lean 文件或 `lakefile.toml`。

---

## 1. 定义与对 §3.1 骨架的调整

全部代码在命名空间 `ATG.GeneralCut`，`import Mathlib` + `import ATGGeneralY`（完整代码见 §5，553 行）。

### 1.1 站点、共享指标与局部基

```lean
structure SharedFamily (X ι : Type*) where
  supp : ι → Finset X
  dim : ι → ℕ
  supp_nonempty : ∀ ν, (supp ν).Nonempty
  dim_pos : ∀ ν, 0 < dim ν
```

- `SharedFamily X ι`：有限位点集 `X` 上的有限共享指标族；每个指标 `ν : ι` 有非空支撑 `supp ν` 和正维数 `dim ν`（对应源文的 `I_ν` 与 `d_ν`）。
- `Loc F x := (ν : {ν : ι // x ∈ F.supp ν}) → Fin (F.dim ν.1)`：位点 `x` 的局部基＝对每个包含 `x` 的共享指标各取一个 `[d_ν]` 坐标（正是 `∏_{x∈S} V_x` 中的 `V_x`）。
- `RowIdx F S1 := (x : {x : X // x ∈ S1}) → Loc F x.1`，`ColIdx F S2 := (x : {x : X // x ∈ S2}) → Loc F x.1`：割 `S1 | S2` 两侧的乘积基。
- `Crossing F S1 S2 ν := (F.supp ν ∩ S1).Nonempty ∧ (F.supp ν ∩ S2).Nonempty`；`Int1Idx F S1 := {ν : ι // F.supp ν ⊆ S1}`，`Int2Idx F S2 := {ν : ι // F.supp ν ⊆ S2}`，`CrossIdx F S1 S2 := {ν : ι // Crossing F S1 S2 ν}`。
- `Int1Assign F S1 := (ν : Int1Idx F S1) → Fin (F.dim ν.1)`，`Int2Assign F S2`、`CrossAssign F S1 S2` 类似：内部指标指派与 crossing 指标指派的空间。

### 1.2 割值与割展平

```lean
noncomputable def cutValue {S1 S2 : Finset X} (hcover : S1 ∪ S2 = Finset.univ)
    (ρ : RowIdx F S1) (κ : ColIdx F S2) (ν : ι) (x : X) (hx : x ∈ F.supp ν) :
    Fin (F.dim ν) :=
  if h1 : x ∈ S1 then ρ ⟨x, h1⟩ ⟨ν, hx⟩
  else κ ⟨x, mem_S2_of_not_mem_S1 hcover h1⟩ ⟨ν, hx⟩

noncomputable def cutFlattening {S1 S2 : Finset X} (hcover : S1 ∪ S2 = Finset.univ) :
    Matrix (RowIdx F S1) (ColIdx F S2) ℝ :=
  fun ρ κ => if (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
      cutValue F hcover ρ κ ν x hx = j) then (1 : ℝ) else 0
```

这与 `Y = ∏_ν D_{supp ν}(dim ν)` 在乘积基下的张量值逐项一致：对共享指标 `ν`，`D_{I_ν}(d_ν) = ∑_{j<d_ν} ⊗_{x∈I_ν} e_j` 在所有 `x ∈ supp ν` 的坐标取同一 `j ∈ Fin (dim ν)` 时为 1，否则为 0；各 `ν` 的乘积为 1 当且仅当每个 `ν` 都满足该条件（`cutFlattening_apply` 即定义展开）。`hdisj` 只在把 `S2` 处坐标读成 `κ` 时用到（`cutValue_of_mem_S2` 需要 `x ∈ S2 → x ∉ S1`）；`cutFlattening` 本身只需要 `hcover : S1 ∪ S2 = Finset.univ`。

> 注：在源文里 `Y` 的展平在非零行/列上是 `J ⊗ I_C`；这里的 `cutFlattening` 是**完整**（未删零行列）的展平矩阵，因此额外包含全零行/列——这正是后文 `cutFlattening_eq_zero_of_not_rowOK/colOK` 与嵌入归约处理的内容。

### 1.3 行列一致性 `RowOK` / `ColOK`

骨架用 `∃ j, ∀ x, ... = j` 定义一致性；为了让逆映射和值比较更直接，我改成"与选定的代表位点处的值相等"（两者等价）：

```lean
noncomputable def rowRep (S1 : Finset X) (ν : ι) (h : (F.supp ν ∩ S1).Nonempty) : X :=
  Classical.choose h

noncomputable def rowValue (S1 : Finset X) (ρ : RowIdx F S1) (ν : ι)
    (h : (F.supp ν ∩ S1).Nonempty) : Fin (F.dim ν) :=
  ρ ⟨rowRep F S1 ν h, (rowRep_mem F S1 ν h).2⟩ ⟨ν, (rowRep_mem F S1 ν h).1⟩

noncomputable def RowOK (S1 : Finset X) (ρ : RowIdx F S1) : Prop :=
  ∀ (ν : ι) (h : (F.supp ν ∩ S1).Nonempty) (x : X) (hx : x ∈ F.supp ν ∩ S1),
    ρ ⟨x, (Finset.mem_inter.mp hx).2⟩ ⟨ν, (Finset.mem_inter.mp hx).1⟩ =
      rowValue F S1 ρ ν h
```

`colRep`/`colValue`/`ColOK` 完全对称（把 `S1` 换成 `S2`）。换句话说：`RowOK ρ` 说每个与 `S1` 相交的指标 `ν` 在 `supp ν ∩ S1` 上的行坐标全相等（等于 `rowValue`），否则整行为零；`ColOK` 对 `S2` 同理。

**对骨架的一处必要修正**：`rowOK_equiv` 与 `colOK_equiv` 都同时需要 `hdisj : Disjoint S1 S2` 和 `hcover : S1 ∪ S2 = Finset.univ`。`hdisj` 在 `right_inv` 中用于排除 crossing 指标满足 `supp ν ⊆ S1`（或 `⊆ S2`）的可能：若 `ν` 跨越割且 `supp ν ⊆ S1`，取 `y ∈ supp ν ∩ S2` 就有 `y ∈ S1 ∩ S2`，与 `Disjoint` 矛盾。`cutFlattening_eq_zero_of_not_colOK` 同样需要 `hdisj`（把 `S2` 处坐标读成 `κ`）。

---

## 2. 已证并编译的结果（`namespace ATG.GeneralCut`）

| # | Lean 名称 | 陈述（简写） | 作用 |
|---|---|---|---|
| 1 | `SharedFamily`, `Loc`, `RowIdx`, `ColIdx`, `Crossing`, `Int1Idx`, `Int2Idx`, `CrossIdx`, `Int1Assign`, `Int2Assign`, `CrossAssign` | 见 §1.1 | 任意一般割的数据与基 |
| 2 | `cutValue`, `cutValue_of_mem_S1`, `cutValue_of_mem_S2`, `cutFlattening`, `cutFlattening_apply` | 见 §1.2 | 割值与完整割展平 |
| 3 | `rowRep`, `rowRep_mem`, `rowValue`, `RowOK`；`colRep`, `colRep_mem`, `colValue`, `ColOK` | 见 §1.3 | 行列一致性与代表值 |
| 4 | `cutFlattening_eq_zero_of_not_rowOK` | `hcover → ¬ RowOK ρ → cutFlattening ρ κ = 0`（对任意 `κ`） | **(G1a)** 不一致行全零 |
| 5 | `cutFlattening_eq_zero_of_not_colOK` | `hdisj → hcover → ¬ ColOK κ → cutFlattening ρ κ = 0`（对任意 `ρ`） | **(G1b)** 不一致列全零 |
| 6 | `rowOK_equiv` | `{ρ : RowIdx F S1 // RowOK F S1 ρ} ≃ Int1Assign F S1 × CrossAssign F S1 S2`（需 `hdisj, hcover`） | **(G2a)** admissible 行 ≃ 内部指派 × crossing 指派 |
| 7 | `colOK_equiv` | `{κ : ColIdx F S2 // ColOK F S2 κ} ≃ Int2Assign F S2 × CrossAssign F S1 S2`（需 `hdisj, hcover`） | **(G2b)** admissible 列 ≃ 内部指派 × crossing 指派 |
| 8 | `cutFlattening_eq_one_iff` | `RowOK ρ → ColOK κ → cutFlattening ρ κ = 1 ↔ (fun ν : CrossIdx => rowValue ... ν.2.1) = (fun ν => colValue ... ν.2.2)` | 辅助等价（1 ↔ crossing 指派相等） |
| 9 | `cutFlattening_on_OK` | `RowOK ρ → ColOK κ → cutFlattening ρ κ = if (rowOK_equiv ⟨ρ,hρ⟩).2 = (colOK_equiv ⟨κ,hκ⟩).2 then 1 else 0` | **(G3)** admissible 行列上是 `J ⊗ I_C` 型条目 |
| 10 | `rank_bound_generalCut` | **任意一般割的 Theorem 2.1**（见 §2.1 原文） | **(G4)** 归约到 `rank_bound_of_block_embedding` |
| 11 | `rank_bound_generalCut_prod` | 同上，把 `r` 写成显式乘积 `∏ ν : CrossIdx F S1 S2, F.dim ν.1` | 对应源文的 `r = ∏_{crossing} d_ν` |

### 2.1 主定理原文

```lean
theorem rank_bound_generalCut (F : SharedFamily X ι) {S1 S2 : Finset X}
    (hdisj : Disjoint S1 S2) (hcover : S1 ∪ S2 = Finset.univ)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (RowIdx F S1) (ColIdx F S2) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (cutFlattening F hcover - (Z + G))) ≤
      ε * Real.sqrt (frobSq (cutFlattening F hcover))) :
    (1 - ε ^ 2) * (Fintype.card (CrossAssign F S1 S2) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ)
```

```lean
theorem rank_bound_generalCut_prod (F : SharedFamily X ι) {S1 S2 : Finset X}
    (hdisj : Disjoint S1 S2) (hcover : S1 ∪ S2 = Finset.univ)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (RowIdx F S1) (ColIdx F S2) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (cutFlattening F hcover - (Z + G))) ≤
      ε * Real.sqrt (frobSq (cutFlattening F hcover))) :
    (1 - ε ^ 2) * ((∏ ν : CrossIdx F S1 S2, F.dim ν.1 : ℕ) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ)
```

这里 `Fintype.card (CrossAssign F S1 S2) = Fintype.card ((ν : CrossIdx F S1 S2) → Fin (F.dim ν.1)) = ∏_{ν crossing} d_ν`（由 `ATG.GeneralY.card_pi_fin`）；即源文中的 `r`。

### 2.2 证明结构（与 §3.1 骨架的对应）

1. **(G1a)/(G1b)**：若 `¬ RowOK ρ`，取某个 `ν` 与 `x, y ∈ supp ν ∩ S1` 使 `ρ` 在两点取值不同；若 `cutFlattening ρ κ = 1`，则存在 `j` 使两处 `cutValue` 都等于 `j`，而两处 `x,y ∈ S1` 时 `cutValue` 就是 `ρ` 的值，矛盾。列同理（`S2` 处 `cutValue` 等于 `κ` 的值需 `hdisj`）。
2. **(G2a)/(G2b)**：正向 `rowOKToRight` 取 `rowValue`（内部指标取 `supp ν ∩ S1` 的常值；crossing 指标取 `supp ν ∩ S1` 的常值）；逆向 `rowOKRaw` 按位点 `x ∈ S1` 和指标 `ν ∋ x` 定义：若 `supp ν ⊆ S1` 用内部指派 `a`，否则用 crossing 指派 `c`（由 `crossing_of_mem_S1_of_not_subset` 证 `ν` 跨越割）。`rowOKRaw_ok` 证它 `RowOK`；`rowOK_equiv` 的 `left_inv`/`right_inv` 分别用 `RowOK` 和 `hdisj` 排除 crossing 的 `⊆ S1` 分支。列同理。
3. **(G3)**：`cutFlattening_eq_one_iff` 证明在 `RowOK ρ, ColOK κ` 下，`cutFlattening ρ κ = 1` 当且仅当对所有 crossing `ν`，`rowValue` 等于 `colValue`。
   - `→`：`cutFlattening = 1` 给出每个 `ν` 的公共值 `j_ν`；在 `S1` 与 `S2` 两边分别用 `rowRep`、`colRep` 读值得 `rowValue = j_ν = colValue`。
   - `←`：对每个 `ν` 按 `supp ν` 与 `S1,S2` 的交集是否非空分四种情况：两侧都非空（crossing）用 `rowValue` 作公共值，位于 `S1` 的点用 `RowOK`，位于 `S2` 的点用 `ColOK` 和 crossing 指派相等；只有一侧非空（内部指标）直接用该侧的 `RowOK`/`ColOK` 常值。
   再由 `cutFlattening` 的条目只能是 0 或 1，得 `cutFlattening_on_OK`（`if` 版本）。
4. **(G4)**：令
   `eRow x := ((rowOK_equiv F hdisj hcover).symm x).1 : RowIdx F S1`（`x : Int1Assign F S1 × CrossAssign F S1 S2`），
   `eCol y := ((colOK_equiv F hdisj hcover).symm y).1 : ColIdx F S2`（`y : Int2Assign F S2 × CrossAssign F S1 S2`）。
   它们都是单射（`Equiv.symm` 单射 + `Subtype.val` 单射）。`Y := cutFlattening F hcover`：
   - `r ∉ Set.range eRow → ¬ RowOK r` ⇒ `Y r c = 0`（用 G1a；若 `RowOK r`，则 `r = eRow (rowOKToRight F r)` 在值域中，矛盾）；
   - `c ∉ Set.range eCol → Y r c = 0`（用 G1b）；
   - 对 `x, y`，`Y (eRow x) (eCol y) = if x.2 = y.2 then 1 else 0`（用 G3 与 `Equiv.apply_symm_apply`）。
   最后调用已编译的 `ATG.GeneralY.rank_bound_of_block_embedding`（`R := RowIdx F S1`、`K := ColIdx F S2`、`A := Int1Assign F S1`、`B := Int2Assign F S2`、`C := CrossAssign F S1 S2`）；`[Nonempty A]`、`[Nonempty B]` 由 `F.dim_pos` 构造 `fun ν => ⟨0, F.dim_pos ν.1⟩` 得到。`rank_bound_generalCut_prod` 再用 `card_pi_fin` 把 `Fintype.card (CrossAssign ...)` 改写为乘积。

---

## 3. 这一步建立什么、没建立什么

**建立了（相对 task-44 的缺口补齐）**：

- 对任意有限位点集 `X`、任意割 `S1 ⊔ S2 = X`（两侧可各有任意多个位点；内部指标的支撑可跨同侧多个位点；共享指标支撑只需非空，维数需为正）、以显式乘积基张量公式定义的共享指标乘积 `Y = ∏_ν D_{supp ν}(dim ν)`，完成了源文 p.6 前 4 步的全部组合与数值归约：删零行列后的 admissible 行/列恰是 `内部指派 × crossing 指派`、非 admissible 行列全零、admissible 部分为 `J ⊗ I_C`、平均选小误差块并调用 identity-flattening 定理，得到 Theorem 2.1 的显示界（`r = |CrossAssign| = ∏_{crossing} d_ν`）。
- `general-y-attempt.md` §3.1 中全部列出的名称（`SharedFamily`, `Loc`, `RowIdx`, `ColIdx`, `RowOK`, `ColOK`, `cutFlattening`, `rowOK_equiv`, `colOK_equiv`, `cutFlattening_on_OK`, `rank_bound_generalCut`）以及 `cutFlattening_eq_zero_of_not_rowOK`/`colOK`、`rank_bound_generalCut_prod` 均已编译通过、无 `sorry`/`axiom`。

**没有做 / 边界**（均不影响上面定理的陈述与证明）：

1. **没有与 `ATGTensor.lean` 的 `Tensor`/`tensorPower`/`restrict` 做桥接**：`cutFlattening` 直接用乘积基与 `D_I(d)` 的坐标公式定义，而不是经由 `ATGTensor` 的任意张量 API 推导 `∏_ν D_{supp ν}(dim ν)` 的展平。这只是一条可选的 API 桥接，不是本归约的缺口。
2. **没有单独陈述 `Matrix.rank (cutFlattening F hcover) = Fintype.card (CrossAssign F S1 S2)`**。由 (G2)/(G3) 与 `rank_blockMatrix` 容易推出该秩等式，但 `rank_bound_generalCut` 的证明并不需要先算 `rank Y`（它直接用 `rank_bound_of_block_embedding`）；为控制任务范围未加这条推论。
3. **`dim_pos` 与 `supp_nonempty` 是显式假设**：`SharedFamily` 要求每个共享指标支撑非空、维数为正（与源文共享指标 `D_I(d)` 的语义一致；否则局部基/行空间可能是空类型，展平退化）。crossing 维数也由 `dim_pos` 为正，因此 `r>0`（但定理即使 `r=0` 也平凡成立）。
4. **按任务约束没有改主 lean 文件 / `lakefile.toml`**：`GeneralCut.lean` 未加入 `higher-cost/lean`。若 lead 要并入，把 §5 原样保存为 `higher-cost/lean/ATGGeneralCut.lean` 并在 `lakefile.toml` 的 `defaultTargets` 与 `[[lean_lib]]` 加入 `ATGGeneralCut` 即可（它只 `import Mathlib` 和 `import ATGGeneralY`，后者已在主库中）。

---

## 4. 编译与公理检查记录（证据）

- 环境：Lean 4.36.0（`C:\Users\李\AppData\Local\lean\4.36.0\bin\lean.exe`），Mathlib v4.36.0（`C:\Users\李\Documents\deepseek-harness\default-workspace\lean\mathlib4`）。
- 临时编译目录：`%TEMP%\atg_general_cut`（不属于交付物）。其中先放入当前主库 `higher-cost/lean/ATGGeneralY.lean`（原样）及由当前 `ATGRankBound.lean`/`ATGDivisibility.lean`/`ATGAssembly.lean` 编出的 `.olean`（与 `higher-cost/lean` 当前提交 `37f7904` 一致），并编译 `ATGGeneralY.olean`（exit 0）。随后将 §5 的代码原样存为 `GeneralCut.lean`。
- 复现命令（PowerShell，`$tmp` 为临时目录、`$m` 为 Mathlib 根目录）：

```powershell
$paths = @($tmp, "$m\.lake\build\lib\lean")
Get-ChildItem "$m\.lake\packages" -Directory | ForEach-Object {
  $p = Join-Path $_.FullName '.lake\build\lib\lean'
  if (Test-Path $p) { $paths += $p }
}
$env:LEAN_PATH = ($paths -join ';')
Push-Location $tmp
lean -o ATGGeneralY.olean ATGGeneralY.lean   # exit 0（主库当前文件，已存在同模块 olean 时可复用）
lean GeneralCut.lean                          # exit 0，stdout/stderr 均为空
lean -o GeneralCut.olean GeneralCut.lean      # exit 0，stdout/stderr 均为空
Pop-Location
```

- 结果（2026-12-23）：
  - `lean GeneralCut.lean`：**exit 0，输出为空（无 error、无 warning）**；文件 **553 行**。
  - `Select-String -Pattern '\b(sorry|axiom|admit|native_decide)\b' GeneralCut.lean`：**0 条匹配**。
  - 从本报告 §5 原样抽取代码块存为新的 `GeneralCut.lean` 重新编译：**exit 0，输出为空**（另用 `import GeneralCut` 的 `Axioms.lean` 检查通过）。
  - 公理检查（`import GeneralCut` 后对全部声明逐条 `#print axioms`，共 36 个声明，包括 `SharedFamily`、`cutFlattening`、`RowOK`、`ColOK`、`rowOK_equiv`、`colOK_equiv`、`cutFlattening_on_OK`、`rank_bound_generalCut`、`rank_bound_generalCut_prod` 等）：**全部只依赖** `[propext, Classical.choice, Quot.sound]`，**没有自定义 axiom，也没有 `Lean.ofReduceBool` / `sorryAx`**。
- 工作区改动：只新增 `higher-cost/atg-team/general-cut-attempt.md`（本文件）；`git status --short` 显示仅此一项，主 lean 文件与 `lakefile.toml` 均未改。

---

## 5. 完整可编译 Lean 代码（`GeneralCut.lean`，553 行，原样取自实际编译的文件）

```lean
import Mathlib
import ATGGeneralY

/-!
# General-cut reduction for ATG Theorem 2.1 (p.6)

Companion Lean source for task-45 (see `higher-cost/atg-team/general-cut-attempt.md`):
an arbitrary cut `S1 | S2` of a product of shared indices on an arbitrary finite
site set `X`.  It extends `ATG.GeneralY` (`rank_bound_of_block_embedding`) to the
full cut decomposition of shared-index products.
-/

open Matrix
open Classical
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ATG.GeneralCut

open ATG.RankBound
open ATG.Assembly
open ATG.GeneralY

/-! ## 1. Shared-index families on an arbitrary finite site set -/

section GeneralCut

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- A family of shared indices on a finite site set `X`: each index `ν : ι` has a
nonempty support `supp ν : Finset X` and a positive dimension `dim ν`. -/
structure SharedFamily (X ι : Type*) where
  supp : ι → Finset X
  dim : ι → ℕ
  supp_nonempty : ∀ ν, (supp ν).Nonempty
  dim_pos : ∀ ν, 0 < dim ν

/-- Local basis at a site `x`: one coordinate in `Fin (dim ν)` for every shared
index `ν` whose support contains `x`. -/
abbrev Loc (F : SharedFamily X ι) (x : X) : Type _ :=
  (ν : {ν : ι // x ∈ F.supp ν}) → Fin (F.dim ν.1)

/-- Basis of the `S1`-side of a cut. -/
abbrev RowIdx (F : SharedFamily X ι) (S1 : Finset X) : Type _ :=
  (x : {x : X // x ∈ S1}) → Loc F x.1

/-- Basis of the `S2`-side of a cut. -/
abbrev ColIdx (F : SharedFamily X ι) (S2 : Finset X) : Type _ :=
  (x : {x : X // x ∈ S2}) → Loc F x.1

/-- A shared index crosses the cut when its support meets both sides. -/
def Crossing (F : SharedFamily X ι) (S1 S2 : Finset X) (ν : ι) : Prop :=
  (F.supp ν ∩ S1).Nonempty ∧ (F.supp ν ∩ S2).Nonempty

abbrev Int1Idx (F : SharedFamily X ι) (S1 : Finset X) : Type _ :=
  {ν : ι // F.supp ν ⊆ S1}

abbrev Int2Idx (F : SharedFamily X ι) (S2 : Finset X) : Type _ :=
  {ν : ι // F.supp ν ⊆ S2}

abbrev CrossIdx (F : SharedFamily X ι) (S1 S2 : Finset X) : Type _ :=
  {ν : ι // Crossing F S1 S2 ν}

/-- Assignments of values to the internal-site-1 indices. -/
abbrev Int1Assign (F : SharedFamily X ι) (S1 : Finset X) : Type _ :=
  (ν : Int1Idx F S1) → Fin (F.dim ν.1)

/-- Assignments of values to the internal-site-2 indices. -/
abbrev Int2Assign (F : SharedFamily X ι) (S2 : Finset X) : Type _ :=
  (ν : Int2Idx F S2) → Fin (F.dim ν.1)

/-- Assignments of values to the crossing indices. -/
abbrev CrossAssign (F : SharedFamily X ι) (S1 S2 : Finset X) : Type _ :=
  (ν : CrossIdx F S1 S2) → Fin (F.dim ν.1)

variable (F : SharedFamily X ι) {S1 S2 : Finset X}

lemma mem_S1_or_mem_S2 (hcover : S1 ∪ S2 = Finset.univ) (x : X) :
    x ∈ S1 ∨ x ∈ S2 := by
  have h : x ∈ S1 ∪ S2 := by rw [hcover]; exact Finset.mem_univ x
  exact Finset.mem_union.mp h

lemma mem_S2_of_not_mem_S1 (hcover : S1 ∪ S2 = Finset.univ) {x : X} (hx : x ∉ S1) :
    x ∈ S2 :=
  (mem_S1_or_mem_S2 hcover x).resolve_left hx

lemma mem_S1_of_not_mem_S2 (hcover : S1 ∪ S2 = Finset.univ) {x : X} (hx : x ∉ S2) :
    x ∈ S1 :=
  (mem_S1_or_mem_S2 hcover x).resolve_right hx

lemma not_mem_S1_of_mem_S2 (hdisj : Disjoint S1 S2) {x : X} (hx : x ∈ S2) : x ∉ S1 :=
  fun h => (Finset.disjoint_left.mp hdisj h) hx

lemma not_mem_S2_of_mem_S1 (hdisj : Disjoint S1 S2) {x : X} (hx : x ∈ S1) : x ∉ S2 :=
  fun h => (Finset.disjoint_right.mp hdisj h) hx

lemma supp_inter_nonempty_of_subset {ν : ι} {S : Finset X} (hν : F.supp ν ⊆ S) :
    (F.supp ν ∩ S).Nonempty := by
  obtain ⟨x, hx⟩ := F.supp_nonempty ν
  exact ⟨x, Finset.mem_inter.mpr ⟨hx, hν hx⟩⟩

lemma crossing_of_mem_S1_of_not_subset (hcover : S1 ∪ S2 = Finset.univ)
    {ν : ι} {x : X} (hx : x ∈ F.supp ν) (hxS : x ∈ S1) (hsub : ¬ F.supp ν ⊆ S1) :
    Crossing F S1 S2 ν := by
  refine ⟨⟨x, Finset.mem_inter.mpr ⟨hx, hxS⟩⟩, ?_⟩
  obtain ⟨y, hy, hyS1⟩ := Finset.not_subset.mp hsub
  exact ⟨y, Finset.mem_inter.mpr ⟨hy, mem_S2_of_not_mem_S1 hcover hyS1⟩⟩

lemma crossing_of_mem_S2_of_not_subset (hcover : S1 ∪ S2 = Finset.univ)
    {ν : ι} {x : X} (hx : x ∈ F.supp ν) (hxS : x ∈ S2) (hsub : ¬ F.supp ν ⊆ S2) :
    Crossing F S1 S2 ν := by
  refine ⟨?_, ⟨x, Finset.mem_inter.mpr ⟨hx, hxS⟩⟩⟩
  obtain ⟨y, hy, hyS2⟩ := Finset.not_subset.mp hsub
  exact ⟨y, Finset.mem_inter.mpr ⟨hy, mem_S1_of_not_mem_S2 hcover hyS2⟩⟩

/-! ## 2. The cut value and the cut flattening -/

/-- Value of the shared index `ν` at site `x ∈ supp ν`: read from the row
assignment if `x ∈ S1`, otherwise from the column assignment. -/
noncomputable def cutValue {S1 S2 : Finset X} (hcover : S1 ∪ S2 = Finset.univ)
    (ρ : RowIdx F S1) (κ : ColIdx F S2) (ν : ι) (x : X) (hx : x ∈ F.supp ν) :
    Fin (F.dim ν) :=
  if h1 : x ∈ S1 then ρ ⟨x, h1⟩ ⟨ν, hx⟩
  else κ ⟨x, mem_S2_of_not_mem_S1 hcover h1⟩ ⟨ν, hx⟩

lemma cutValue_of_mem_S1 {S1 S2 : Finset X} (hcover : S1 ∪ S2 = Finset.univ)
    (ρ : RowIdx F S1) (κ : ColIdx F S2) (ν : ι) (x : X) (hx : x ∈ F.supp ν)
    (hxS : x ∈ S1) :
    cutValue F hcover ρ κ ν x hx = ρ ⟨x, hxS⟩ ⟨ν, hx⟩ := by
  simp only [cutValue, dite_eq_left hxS]

lemma cutValue_of_mem_S2 {S1 S2 : Finset X} (hdisj : Disjoint S1 S2)
    (hcover : S1 ∪ S2 = Finset.univ)
    (ρ : RowIdx F S1) (κ : ColIdx F S2) (ν : ι) (x : X) (hx : x ∈ F.supp ν)
    (hxS : x ∈ S2) :
    cutValue F hcover ρ κ ν x hx = κ ⟨x, hxS⟩ ⟨ν, hx⟩ := by
  have hnot : x ∉ S1 := not_mem_S1_of_mem_S2 hdisj hxS
  simp only [cutValue, dite_eq_right hnot]

/-- Flattening of the product `∏_ν D_{supp ν}(dim ν)` across the cut `S1 | S2`:
the entry at `(ρ, κ)` is `1` iff for every index `ν`, the values of `ν` at all
sites of `supp ν` (read from the appropriate side) coincide. -/
noncomputable def cutFlattening {S1 S2 : Finset X} (hcover : S1 ∪ S2 = Finset.univ) :
    Matrix (RowIdx F S1) (ColIdx F S2) ℝ :=
  fun ρ κ => if (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
      cutValue F hcover ρ κ ν x hx = j) then (1 : ℝ) else 0

@[simp] lemma cutFlattening_apply {S1 S2 : Finset X} (hcover : S1 ∪ S2 = Finset.univ)
    (ρ : RowIdx F S1) (κ : ColIdx F S2) :
    cutFlattening F hcover ρ κ =
      if (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
          cutValue F hcover ρ κ ν x hx = j) then (1 : ℝ) else 0 := rfl

/-! ## 3. Row and column consistency -/

/-- A chosen representative site in `supp ν ∩ S1`. -/
noncomputable def rowRep (S1 : Finset X) (ν : ι) (h : (F.supp ν ∩ S1).Nonempty) : X :=
  Classical.choose h

lemma rowRep_mem (S1 : Finset X) (ν : ι) (h : (F.supp ν ∩ S1).Nonempty) :
    rowRep F S1 ν h ∈ F.supp ν ∧ rowRep F S1 ν h ∈ S1 :=
  Finset.mem_inter.mp (Classical.choose_spec h)

/-- The common value of the row assignment `ρ` on `supp ν ∩ S1`, read at the
chosen representative site. -/
noncomputable def rowValue (S1 : Finset X) (ρ : RowIdx F S1) (ν : ι)
    (h : (F.supp ν ∩ S1).Nonempty) : Fin (F.dim ν) :=
  ρ ⟨rowRep F S1 ν h, (rowRep_mem F S1 ν h).2⟩ ⟨ν, (rowRep_mem F S1 ν h).1⟩

/-- The row assignment `ρ` is consistent on `S1` iff each shared index's
coordinates on `S1` all agree with `rowValue`. -/
noncomputable def RowOK (S1 : Finset X) (ρ : RowIdx F S1) : Prop :=
  ∀ (ν : ι) (h : (F.supp ν ∩ S1).Nonempty) (x : X) (hx : x ∈ F.supp ν ∩ S1),
    ρ ⟨x, (Finset.mem_inter.mp hx).2⟩ ⟨ν, (Finset.mem_inter.mp hx).1⟩ =
      rowValue F S1 ρ ν h

/-- A chosen representative site in `supp ν ∩ S2`. -/
noncomputable def colRep (S2 : Finset X) (ν : ι) (h : (F.supp ν ∩ S2).Nonempty) : X :=
  Classical.choose h

lemma colRep_mem (S2 : Finset X) (ν : ι) (h : (F.supp ν ∩ S2).Nonempty) :
    colRep F S2 ν h ∈ F.supp ν ∧ colRep F S2 ν h ∈ S2 :=
  Finset.mem_inter.mp (Classical.choose_spec h)

/-- The common value of the column assignment `κ` on `supp ν ∩ S2`. -/
noncomputable def colValue (S2 : Finset X) (κ : ColIdx F S2) (ν : ι)
    (h : (F.supp ν ∩ S2).Nonempty) : Fin (F.dim ν) :=
  κ ⟨colRep F S2 ν h, (colRep_mem F S2 ν h).2⟩ ⟨ν, (colRep_mem F S2 ν h).1⟩

/-- The column assignment `κ` is consistent on `S2`. -/
noncomputable def ColOK (S2 : Finset X) (κ : ColIdx F S2) : Prop :=
  ∀ (ν : ι) (h : (F.supp ν ∩ S2).Nonempty) (x : X) (hx : x ∈ F.supp ν ∩ S2),
    κ ⟨x, (Finset.mem_inter.mp hx).2⟩ ⟨ν, (Finset.mem_inter.mp hx).1⟩ =
      colValue F S2 κ ν h

/-- (G1a) A row which is not consistent on `S1` is an all-zero row of the cut
flattening. -/
lemma cutFlattening_eq_zero_of_not_rowOK {S1 S2 : Finset X}
    (hcover : S1 ∪ S2 = Finset.univ) {ρ : RowIdx F S1} (hρ : ¬ RowOK F S1 ρ)
    (κ : ColIdx F S2) :
    cutFlattening F hcover ρ κ = 0 := by
  rw [cutFlattening_apply]
  have hnot : ¬ (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
      cutValue F hcover ρ κ ν x hx = j) := by
    intro H
    apply hρ
    intro ν h x hx
    obtain ⟨j, hj⟩ := H ν
    have hx' := Finset.mem_inter.mp hx
    have h1 := hj x hx'.1
    rw [cutValue_of_mem_S1 F hcover ρ κ ν x hx'.1 hx'.2] at h1
    have hrep := rowRep_mem F S1 ν h
    have h2 := hj (rowRep F S1 ν h) hrep.1
    rw [cutValue_of_mem_S1 F hcover ρ κ ν (rowRep F S1 ν h) hrep.1 hrep.2] at h2
    change ρ ⟨x, hx'.2⟩ ⟨ν, hx'.1⟩ = ρ ⟨rowRep F S1 ν h, hrep.2⟩ ⟨ν, hrep.1⟩
    exact h1.trans h2.symm
  rw [ite_eq_right hnot]

/-- (G1b) A column which is not consistent on `S2` is an all-zero column. -/
lemma cutFlattening_eq_zero_of_not_colOK {S1 S2 : Finset X}
    (hdisj : Disjoint S1 S2) (hcover : S1 ∪ S2 = Finset.univ)
    (ρ : RowIdx F S1) {κ : ColIdx F S2} (hκ : ¬ ColOK F S2 κ) :
    cutFlattening F hcover ρ κ = 0 := by
  rw [cutFlattening_apply]
  have hnot : ¬ (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
      cutValue F hcover ρ κ ν x hx = j) := by
    intro H
    apply hκ
    intro ν h x hx
    obtain ⟨j, hj⟩ := H ν
    have hx' := Finset.mem_inter.mp hx
    have h1 := hj x hx'.1
    rw [cutValue_of_mem_S2 F hdisj hcover ρ κ ν x hx'.1 hx'.2] at h1
    have hrep := colRep_mem F S2 ν h
    have h2 := hj (colRep F S2 ν h) hrep.1
    rw [cutValue_of_mem_S2 F hdisj hcover ρ κ ν (colRep F S2 ν h) hrep.1 hrep.2] at h2
    change κ ⟨x, hx'.2⟩ ⟨ν, hx'.1⟩ = κ ⟨colRep F S2 ν h, hrep.2⟩ ⟨ν, hrep.1⟩
    exact h1.trans h2.symm
  rw [ite_eq_right hnot]

/-! ## 4. Admissible rows and columns: equivalences with assignments -/

/-- Map a consistent row to its assignments of the internal-`S1` indices and the
crossing indices. -/
noncomputable def rowOKToRight {S1 S2 : Finset X} (ρ : RowIdx F S1) :
    Int1Assign F S1 × CrossAssign F S1 S2 :=
  (fun ν => rowValue F S1 ρ ν.1 (supp_inter_nonempty_of_subset F ν.2),
   fun ν => rowValue F S1 ρ ν.1 ν.2.1)

/-- Build a consistent row from assignments of the internal-`S1` indices and the
crossing indices. -/
noncomputable def rowOKRaw {S1 S2 : Finset X} (hcover : S1 ∪ S2 = Finset.univ)
    (a : Int1Assign F S1) (c : CrossAssign F S1 S2) : RowIdx F S1 :=
  fun x ν =>
    if hsub : F.supp ν.1 ⊆ S1 then a ⟨ν.1, hsub⟩
    else c ⟨ν.1, crossing_of_mem_S1_of_not_subset F hcover ν.2 x.2 hsub⟩

lemma rowOKRaw_ok {S1 S2 : Finset X} (hcover : S1 ∪ S2 = Finset.univ)
    (a : Int1Assign F S1) (c : CrossAssign F S1 S2) :
    RowOK F S1 (rowOKRaw F hcover a c) := by
  intro ν h x hx
  by_cases hsub : F.supp ν ⊆ S1
  · simp [rowValue, rowOKRaw, hsub]
  · simp [rowValue, rowOKRaw, hsub]

/-- Map a consistent column to its assignments of the internal-`S2` indices and
the crossing indices. -/
noncomputable def colOKToRight {S1 S2 : Finset X} (κ : ColIdx F S2) :
    Int2Assign F S2 × CrossAssign F S1 S2 :=
  (fun ν => colValue F S2 κ ν.1 (supp_inter_nonempty_of_subset F ν.2),
   fun ν => colValue F S2 κ ν.1 ν.2.2)

/-- Build a consistent column from assignments of the internal-`S2` indices and
the crossing indices. -/
noncomputable def colOKRaw {S1 S2 : Finset X} (hcover : S1 ∪ S2 = Finset.univ)
    (a : Int2Assign F S2) (c : CrossAssign F S1 S2) : ColIdx F S2 :=
  fun x ν =>
    if hsub : F.supp ν.1 ⊆ S2 then a ⟨ν.1, hsub⟩
    else c ⟨ν.1, crossing_of_mem_S2_of_not_subset F hcover ν.2 x.2 hsub⟩

lemma colOKRaw_ok {S1 S2 : Finset X} (hcover : S1 ∪ S2 = Finset.univ)
    (a : Int2Assign F S2) (c : CrossAssign F S1 S2) :
    ColOK F S2 (colOKRaw F hcover a c) := by
  intro ν h x hx
  by_cases hsub : F.supp ν ⊆ S2
  · simp [colValue, colOKRaw, hsub]
  · simp [colValue, colOKRaw, hsub]

/-- (G2a) Consistent rows are exactly pairs of assignments of the internal-`S1`
indices and the crossing indices. -/
noncomputable def rowOK_equiv {S1 S2 : Finset X} (hdisj : Disjoint S1 S2)
    (hcover : S1 ∪ S2 = Finset.univ) :
    {ρ : RowIdx F S1 // RowOK F S1 ρ} ≃ Int1Assign F S1 × CrossAssign F S1 S2 where
  toFun ρ := rowOKToRight F ρ.1
  invFun ac := ⟨rowOKRaw F hcover ac.1 ac.2, rowOKRaw_ok F hcover ac.1 ac.2⟩
  left_inv ρ := by
    apply Subtype.ext
    funext x ν
    have hρ : RowOK F S1 ρ.1 := ρ.2
    by_cases hsub : F.supp ν.1 ⊆ S1
    · have hmem : x.1 ∈ F.supp ν.1 ∩ S1 := Finset.mem_inter.mpr ⟨ν.2, x.2⟩
      have h := hρ ν.1 (supp_inter_nonempty_of_subset F hsub) x.1 hmem
      change rowOKRaw F hcover (rowOKToRight F ρ.1).1 (rowOKToRight F ρ.1).2 x ν = ρ.1 x ν
      simp only [rowOKRaw, dite_eq_left hsub, rowOKToRight]
      exact h.symm
    · have hmem : x.1 ∈ F.supp ν.1 ∩ S1 := Finset.mem_inter.mpr ⟨ν.2, x.2⟩
      have h := hρ ν.1 (crossing_of_mem_S1_of_not_subset F hcover ν.2 x.2 hsub).1 x.1 hmem
      change rowOKRaw F hcover (rowOKToRight F ρ.1).1 (rowOKToRight F ρ.1).2 x ν = ρ.1 x ν
      simp only [rowOKRaw, dite_eq_right hsub, rowOKToRight]
      exact h.symm
  right_inv ac := by
    rcases ac with ⟨a, c⟩
    apply Prod.ext
    · funext ν
      simp [rowOKToRight, rowOKRaw, rowValue, ν.2]
    · funext ν
      have hsub : ¬ F.supp ν.1 ⊆ S1 := by
        intro hs
        obtain ⟨y, hy⟩ := ν.2.2
        have hy' := Finset.mem_inter.mp hy
        exact (Finset.disjoint_left.mp hdisj (hs hy'.1)) hy'.2
      simp [rowOKToRight, rowOKRaw, rowValue, hsub]

/-- (G2b) Consistent columns are exactly pairs of assignments of the internal-`S2`
indices and the crossing indices. -/
noncomputable def colOK_equiv {S1 S2 : Finset X} (hdisj : Disjoint S1 S2)
    (hcover : S1 ∪ S2 = Finset.univ) :
    {κ : ColIdx F S2 // ColOK F S2 κ} ≃ Int2Assign F S2 × CrossAssign F S1 S2 where
  toFun κ := colOKToRight F κ.1
  invFun ac := ⟨colOKRaw F hcover ac.1 ac.2, colOKRaw_ok F hcover ac.1 ac.2⟩
  left_inv κ := by
    apply Subtype.ext
    funext x ν
    have hκ : ColOK F S2 κ.1 := κ.2
    by_cases hsub : F.supp ν.1 ⊆ S2
    · have hmem : x.1 ∈ F.supp ν.1 ∩ S2 := Finset.mem_inter.mpr ⟨ν.2, x.2⟩
      have h := hκ ν.1 (supp_inter_nonempty_of_subset F hsub) x.1 hmem
      change colOKRaw F hcover (colOKToRight F κ.1).1 (colOKToRight F κ.1).2 x ν = κ.1 x ν
      simp only [colOKRaw, dite_eq_left hsub, colOKToRight]
      exact h.symm
    · have hmem : x.1 ∈ F.supp ν.1 ∩ S2 := Finset.mem_inter.mpr ⟨ν.2, x.2⟩
      have h := hκ ν.1 (crossing_of_mem_S2_of_not_subset F hcover ν.2 x.2 hsub).2 x.1 hmem
      change colOKRaw F hcover (colOKToRight F κ.1).1 (colOKToRight F κ.1).2 x ν = κ.1 x ν
      simp only [colOKRaw, dite_eq_right hsub, colOKToRight]
      exact h.symm
  right_inv ac := by
    rcases ac with ⟨a, c⟩
    apply Prod.ext
    · funext ν
      simp [colOKToRight, colOKRaw, colValue, ν.2]
    · funext ν
      have hsub : ¬ F.supp ν.1 ⊆ S2 := by
        intro hs
        obtain ⟨y, hy⟩ := ν.2.1
        have hy' := Finset.mem_inter.mp hy
        exact (Finset.disjoint_left.mp hdisj hy'.2) (hs hy'.1)
      simp [colOKToRight, colOKRaw, colValue, hsub]

/-! ## 5. On admissible rows and columns the flattening is `J ⊗ I_C` -/

lemma cutFlattening_eq_one_iff {S1 S2 : Finset X} (hdisj : Disjoint S1 S2)
    (hcover : S1 ∪ S2 = Finset.univ) {ρ : RowIdx F S1} {κ : ColIdx F S2}
    (hρ : RowOK F S1 ρ) (hκ : ColOK F S2 κ) :
    cutFlattening F hcover ρ κ = 1 ↔
      (fun ν : CrossIdx F S1 S2 => rowValue F S1 ρ ν.1 ν.2.1) =
      (fun ν : CrossIdx F S1 S2 => colValue F S2 κ ν.1 ν.2.2) := by
  constructor
  · intro hEq
    funext ν
    have hP : ∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
        cutValue F hcover ρ κ ν x hx = j := by
      by_contra hnot
      have hzero : cutFlattening F hcover ρ κ = 0 := by
        rw [cutFlattening_apply, ite_eq_right hnot]
      rw [hzero] at hEq
      norm_num at hEq
    obtain ⟨j, hj⟩ := hP ν.1
    have hrow_mem := rowRep_mem F S1 ν.1 ν.2.1
    have hrow : rowValue F S1 ρ ν.1 ν.2.1 = j := by
      have h := hj (rowRep F S1 ν.1 ν.2.1) hrow_mem.1
      rw [cutValue_of_mem_S1 F hcover ρ κ ν.1 (rowRep F S1 ν.1 ν.2.1) hrow_mem.1 hrow_mem.2] at h
      exact h
    have hcol_mem := colRep_mem F S2 ν.1 ν.2.2
    have hcol : colValue F S2 κ ν.1 ν.2.2 = j := by
      have h := hj (colRep F S2 ν.1 ν.2.2) hcol_mem.1
      rw [cutValue_of_mem_S2 F hdisj hcover ρ κ ν.1 (colRep F S2 ν.1 ν.2.2) hcol_mem.1 hcol_mem.2] at h
      exact h
    rw [hrow, hcol]
  · intro hcross
    rw [cutFlattening_apply]
    have hP : ∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
        cutValue F hcover ρ κ ν x hx = j := by
      intro ν
      by_cases h1 : (F.supp ν ∩ S1).Nonempty
      · by_cases h2 : (F.supp ν ∩ S2).Nonempty
        · refine ⟨rowValue F S1 ρ ν h1, ?_⟩
          intro x hx
          by_cases hxS : x ∈ S1
          · rw [cutValue_of_mem_S1 F hcover ρ κ ν x hx hxS]
            exact hρ ν h1 x (Finset.mem_inter.mpr ⟨hx, hxS⟩)
          · have hxS2 : x ∈ S2 := mem_S2_of_not_mem_S1 hcover hxS
            rw [cutValue_of_mem_S2 F hdisj hcover ρ κ ν x hx hxS2]
            rw [hκ ν h2 x (Finset.mem_inter.mpr ⟨hx, hxS2⟩)]
            exact (congrFun hcross ⟨ν, ⟨h1, h2⟩⟩).symm
        · refine ⟨rowValue F S1 ρ ν h1, ?_⟩
          intro x hx
          by_cases hxS : x ∈ S1
          · rw [cutValue_of_mem_S1 F hcover ρ κ ν x hx hxS]
            exact hρ ν h1 x (Finset.mem_inter.mpr ⟨hx, hxS⟩)
          · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, mem_S2_of_not_mem_S1 hcover hxS⟩⟩ h2
      · have hx0 : (F.supp ν ∩ S2).Nonempty := by
          obtain ⟨x, hx⟩ := F.supp_nonempty ν
          rcases mem_S1_or_mem_S2 hcover x with hxS | hxS
          · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, hxS⟩⟩ h1
          · exact ⟨x, Finset.mem_inter.mpr ⟨hx, hxS⟩⟩
        refine ⟨colValue F S2 κ ν hx0, ?_⟩
        intro x hx
        have hxS2 : x ∈ S2 := by
          by_contra hnot
          exact h1 ⟨x, Finset.mem_inter.mpr ⟨hx, mem_S1_of_not_mem_S2 hcover hnot⟩⟩
        rw [cutValue_of_mem_S2 F hdisj hcover ρ κ ν x hx hxS2]
        exact hκ ν hx0 x (Finset.mem_inter.mpr ⟨hx, hxS2⟩)
    rw [ite_eq_left hP]

/-- (G3) On consistent rows and columns, the cut flattening is the block matrix
`J ⊗ I_C`: its entry is `1` iff the crossing assignments of `ρ` and `κ` agree. -/
theorem cutFlattening_on_OK {S1 S2 : Finset X} (hdisj : Disjoint S1 S2)
    (hcover : S1 ∪ S2 = Finset.univ)
    {ρ : RowIdx F S1} {κ : ColIdx F S2} (hρ : RowOK F S1 ρ) (hκ : ColOK F S2 κ) :
    cutFlattening F hcover ρ κ =
      if (rowOK_equiv F hdisj hcover ⟨ρ, hρ⟩).2 =
         (colOK_equiv F hdisj hcover ⟨κ, hκ⟩).2 then (1 : ℝ) else 0 := by
  have hiff := cutFlattening_eq_one_iff F hdisj hcover hρ hκ
  by_cases hc : (rowOK_equiv F hdisj hcover ⟨ρ, hρ⟩).2 =
      (colOK_equiv F hdisj hcover ⟨κ, hκ⟩).2
  · rw [ite_eq_left hc]
    apply hiff.mpr
    simpa [rowOK_equiv, rowOKToRight, colOK_equiv, colOKToRight] using hc
  · rw [ite_eq_right hc]
    by_contra hne
    have hval : cutFlattening F hcover ρ κ = 1 := by
      have h01 : cutFlattening F hcover ρ κ = 0 ∨ cutFlattening F hcover ρ κ = 1 := by
        rw [cutFlattening_apply]
        split_ifs <;> simp
      rcases h01 with h | h
      · exact absurd h hne
      · exact h
    apply hc
    have hc' := hiff.mp hval
    simpa [rowOK_equiv, rowOKToRight, colOK_equiv, colOKToRight] using hc'

/-! ## 6. General-cut Theorem 2.1 -/

/-- **ATG Theorem 2.1 (p.6) for an arbitrary cut.**  Let `F` be a family of
shared indices on a finite site set `X`, and let `S1 ⊔ S2 = X` be a cut.  The
flattening of `Y = ∏_ν D_{supp ν}(dim ν)` across the cut is `cutFlattening`.
If `Z, G` have the same shape and satisfy the entrywise `2^{-b}ℤ` / `2^qℤ`
hypotheses, and `‖Y - (Z+G)‖_F ≤ ε ‖Y‖_F`, then the rank `R` of the flattening
of `Z` satisfies
`R ≥ (1-ε²) r (q - log₂(1+ε/√(1-ε²)))/(q+b)`
with `r = ∏_{ν crossing} d_ν` (the cardinality of `CrossAssign F S1 S2`). -/
theorem rank_bound_generalCut (F : SharedFamily X ι) {S1 S2 : Finset X}
    (hdisj : Disjoint S1 S2) (hcover : S1 ∪ S2 = Finset.univ)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (RowIdx F S1) (ColIdx F S2) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (cutFlattening F hcover - (Z + G))) ≤
      ε * Real.sqrt (frobSq (cutFlattening F hcover))) :
    (1 - ε ^ 2) * (Fintype.card (CrossAssign F S1 S2) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  classical
  let eRow : Int1Assign F S1 × CrossAssign F S1 S2 → RowIdx F S1 :=
    fun x => ((rowOK_equiv F hdisj hcover).symm x).1
  let eCol : Int2Assign F S2 × CrossAssign F S1 S2 → ColIdx F S2 :=
    fun y => ((colOK_equiv F hdisj hcover).symm y).1
  have heRow : Function.Injective eRow := by
    intro x y hxy
    have hsub : (rowOK_equiv F hdisj hcover).symm x = (rowOK_equiv F hdisj hcover).symm y := by
      apply Subtype.ext
      exact hxy
    have h := congrArg (fun z => rowOK_equiv F hdisj hcover z) hsub
    simpa using h
  have heCol : Function.Injective eCol := by
    intro x y hxy
    have hsub : (colOK_equiv F hdisj hcover).symm x = (colOK_equiv F hdisj hcover).symm y := by
      apply Subtype.ext
      exact hxy
    have h := congrArg (fun z => colOK_equiv F hdisj hcover z) hsub
    simpa using h
  have : Nonempty (Int1Assign F S1) := ⟨fun ν => ⟨0, F.dim_pos ν.1⟩⟩
  have : Nonempty (Int2Assign F S2) := ⟨fun ν => ⟨0, F.dim_pos ν.1⟩⟩
  have hYoutRow : ∀ (r : RowIdx F S1) (c : ColIdx F S2), r ∉ Set.range eRow →
      cutFlattening F hcover r c = 0 := by
    intro r c hr
    apply cutFlattening_eq_zero_of_not_rowOK F hcover
    intro hρ
    apply hr
    refine ⟨rowOKToRight F r, ?_⟩
    simp only [eRow]
    have h1 : (rowOK_equiv F hdisj hcover) ⟨r, hρ⟩ = rowOKToRight F r := rfl
    rw [← h1, Equiv.symm_apply_apply]
  have hYoutCol : ∀ (r : RowIdx F S1) (c : ColIdx F S2), c ∉ Set.range eCol →
      cutFlattening F hcover r c = 0 := by
    intro r c hc
    apply cutFlattening_eq_zero_of_not_colOK F hdisj hcover
    intro hκ
    apply hc
    refine ⟨colOKToRight F c, ?_⟩
    simp only [eCol]
    have h1 : (colOK_equiv F hdisj hcover) ⟨c, hκ⟩ = colOKToRight F c := rfl
    rw [← h1, Equiv.symm_apply_apply]
  have hYin : ∀ (x : Int1Assign F S1 × CrossAssign F S1 S2)
      (y : Int2Assign F S2 × CrossAssign F S1 S2),
      cutFlattening F hcover (eRow x) (eCol y) = if x.2 = y.2 then (1 : ℝ) else 0 := by
    intro x y
    have hρ : RowOK F S1 (eRow x) := ((rowOK_equiv F hdisj hcover).symm x).2
    have hκ : ColOK F S2 (eCol y) := ((colOK_equiv F hdisj hcover).symm y).2
    rw [cutFlattening_on_OK F hdisj hcover hρ hκ]
    have hrow : (rowOK_equiv F hdisj hcover ⟨eRow x, hρ⟩) = x := by
      change (rowOK_equiv F hdisj hcover) ((rowOK_equiv F hdisj hcover).symm x) = x
      exact Equiv.apply_symm_apply _ _
    have hcol : (colOK_equiv F hdisj hcover ⟨eCol y, hκ⟩) = y := by
      change (colOK_equiv F hdisj hcover) ((colOK_equiv F hdisj hcover).symm y) = y
      exact Equiv.apply_symm_apply _ _
    rw [hrow, hcol]
  exact rank_bound_of_block_embedding eRow eCol heRow heCol hq hε0 hε1
    hYoutRow hYoutCol hYin hZ hG hE

/-- General-cut Theorem 2.1 with `r` displayed as the explicit product
`∏_{ν crossing} dim ν`. -/
theorem rank_bound_generalCut_prod (F : SharedFamily X ι) {S1 S2 : Finset X}
    (hdisj : Disjoint S1 S2) (hcover : S1 ∪ S2 = Finset.univ)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (RowIdx F S1) (ColIdx F S2) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (cutFlattening F hcover - (Z + G))) ≤
      ε * Real.sqrt (frobSq (cutFlattening F hcover))) :
    (1 - ε ^ 2) * ((∏ ν : CrossIdx F S1 S2, F.dim ν.1 : ℕ) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  classical
  have h := rank_bound_generalCut F hdisj hcover hq hε0 hε1 hZ hG hE
  rwa [card_pi_fin (fun ν : CrossIdx F S1 S2 => F.dim ν.1)] at h

end GeneralCut

end ATG.GeneralCut
```
