# Definition 5.1 有限见证：搜索与反例实验

任务：task-40（`atg-finite-experiment`）。初版：2026-12-21；复核重跑：2026-12-21（lead 修复 checker 后）。

- 工具脚本（新文件）：`higher-cost/atg-team/finite_experiments.py`
- 机器可读结果：`higher-cost/atg-team/finite_experiments_results.json`
- 只 **使用** `higher-cost/atg_compare.py`、`higher-cost/atg_tensor.py`，**没有修改**任何现有模块。
- 运行环境：bundled Python 3.12.14，纯标准库（`fractions.Fraction` 精确计算）。
- 复现命令（在 `higher-cost` 目录下）：

```powershell
& $py atg-team\finite_experiments.py     # $py = bundled python.exe；约 3 秒
& $py -m unittest test_atg_compare test_atg_tensor -q   # Ran 13 tests ... OK
```

脚本把 `finite_experiments_results.json` 重写到同目录；**1234 个断言全部通过（42 个检查组）**，
现有 `test_atg_compare.py` + `test_atg_tensor.py` **13 个测试**也全部通过（新增了不同格式的测试）。

> **复核说明**：lead 已修复上一版报告发现的三项检查器问题（`dyadic_height` 口径、
> `shape(X)==shape(Y)` 限制、float copy-budget 溢出）。本报告正文的数字与结论已按修复后的代码重写；
> 与初版（修复前）相比哪些结果变了，集中列在第 13 节“修订记录”。

> 总边界先说清楚：这些实验检查的是 **固定 (n, ε, c, copies, 高度常数) 下的有限见证**，
> 或固定参数下的小范围穷举。除第 4 节的 `X ≰_M 0`（有独立的逐项证明）外，
> **不能据此判定渐近 `X ⪯_M Y`**。第 11 节列出全部不能下的结论，第 13 节记录本次复核的变化。

---

## 1. 结论速览

| # | 发现 | 证据类型 | 强度 |
|---|---|---|---|
| 1 | 反身性：`X = X`，对任意 dyadic `X`、任意 `n, c, ε>0`，`copies=1, maps=I, G=L=0, h.c.=0` 都是见证 | 解析构造 + 180 次有限检查（5 个 X × n=1..3 × 4 个 ε × 3 个 c） | 对所有 n 成立（构造） |
| 2 | 零源：`0 ⪯_M Y`，`copies=1`，零 maps，`h.c.=0` | 解析构造 + 90 次有限检查 | 对所有 n 成立（构造） |
| 3 | 标量缩放：对 dyadic `a`，`aY ⪯_M Y`，`copies=1`，`left=a^n I`，`h.c.=dyadic_height(a)` | 解析构造 + 144 次通过 + 126 次 `hc-1` 拒绝（8 个 a × 3 个 Y × n=1..3 × c=1,2） | 对所有 n 成立（构造） |
| 4 | 上界：任意 dyadic `d×d` 矩阵 `X` 都有 `X ⪯_M I_d`，`copies=1`，`left=X^{⊗n}`，`right=I`，`h.c.=matrix_height(X)` | 解析构造 + 2×2（30 次）与 3×3（4 次）有限检查 | 对所有 n 成立（构造） |
| 5 | **有限精确反例族**：任意非零 dyadic `X` 都有 `X ≰_M 0` | 逐项证明（第 4 节）+ 160 个 (X,n,c) 点的条目判据核对 | **关于渐近 `⪯_M` 的证明**（不是仅靠有限表） |
| 6 | copy 预算 `copies ≤ 2^{εn}` 的边界表（ε=1/4,1/2,1；n=1..4），以及 `2^n` 份拷贝的“不同维数 direct sum” | 精确有理数 + 12 次接受 / 9 次拒绝；`I_4` vs `I_2` 的 `copies=2^n`：checker 接受 3/3（ε=1），ε<1 预算拒绝 6/6 | 有限边界事实 |
| 7 | high error 单独、low error 单独、以及两者同时非零的显式见证 | 32 次检查 | 固定 (n,c) 的显式见证 |
| 8 | block tensor：块对角 restriction（h.c.=0）、块对角标量缩放（h.c.=2）、**同形状下 low error 造成秩下降**（n=1,c=1,copies=1 把 rank 4 的 `I_4` 从 rank 2 的 `blockdiag(J_2,J_2)` 得到） | 6+4+2 次检查 | 仅 (n,c) 有限点；不可外推 |
| 9 | `n=1,c=1,copies=1,h.c.=0` 下，81×81 对 map 的穷举：可按 mod 2 完全刻画；`I_2` vs `J_2` 的 h.c. 最小值恰为 1 | 6561×5 次枚举 + checker 对照 | 该固定参数下的穷举结论 |
| 10 | 三个位点的 `atg_tensor`：GHZ 张量的 equality、`2·GHZ` 缩放、零源、零目标，以及**不同格式** `GHZ (2,2,2)` vs unit `(1,1,1)` 的 `copies=2` 见证 | 11 次检查 | 固定 n≤2 的有限见证 |
| 11 | **复核 lead 的三项修复**：`dyadic_height` 对齐论文；两个 checker 允许不同格式；float budget 改用 `log2` 不再溢出 | 重跑对照 + 294 点高度网格 + 36 个 float/exact 对照（第 10、13 节） | 修复后全部通过；旧问题不再出现 |

---

## 2. 被检查的有限条件

对两位点 dyadic 矩阵 `X, Y`（**不要求 shape 相同**，见第 10.2 节复核）、给定参数，
`atg_compare.check_witness` 逐条检查：

- `n ≥ 1, c ≥ 1, copies ≥ 1, height_constant ≥ 0, ε > 0`；
- `copies ≤ 2^{εn}`（`ε` 为 `Fraction` 时按 `copies^den ≤ 2^(num·n)` 精确检查）；
- `X^n = tensor_power(X, n)`，`Y^n = tensor_power(Y, n)`（Kronecker 幂）；
- `P = left · direct_sum_copies(Y^n, copies) · right^T`；
- `G` 每个 entry 是 `2^{cn}` 的整数倍；`L` 每个 entry 满足 `|L| ≤ 2^{-cn}`；
- `X^n = P + G + L`；
- `matrix_height(left) ≤ height_constant·n`，`matrix_height(right) ≤ height_constant·n`。

`atg_tensor.check_witness` 做逐位点版本（`maps` 列表、`Tensor`）。
两个 checker 都不再要求 `shape(X)==shape(Y)`（lead 已移除该限制）；它们只要求 `P, G, L`
的形状等于 `X^n` 的形状（`atg_compare` 另外拒绝空 `X` 或空 `Y`）。
`dyadic_height` 现在按论文文字的
`max(log2 den, ceil(log2 |q|))` 计（等价于“分母和绝对值 ≤ 2^h”），详见第 10.1 节。

**它不是渐近量词的判定器**：`∀ ε>0, ∀ c≥1, ∃ N, ∀ n≥N, ∃ 见证` 里的 `N`、`O_{X,Y,c,ε}(n)` 的常数、
以及“对所有充分大的 n”都不是单次 `check_witness` 能覆盖的。

---

## 3. 自动验证的见证族（全部 checker 返回 True）

所有 `copies=1` 的见证对任意 `ε>0` 都满足预算（`1 ≤ 2^{εn}`），所以这些族的 ε 只影响负数对照。

### 3.1 Identity / reflexivity（E1，180/180）

- `X = Y ∈ {I_2, diag(1,0), J_2, [[1,2],[3,4]], [[1,1/2],[1/2,1]]}`。
- `n ∈ {1,2,3}`（最大 8×8），`ε ∈ {1/100, 1/2, 1, 2}`，`c ∈ {1,2,3}`。
- 见证：`copies=1`，`left=right=I_{2^n}`，`G=L=0`，`h.c.=0`。
- 全部 180 次通过。`X^n = X^n` 是恒等式，`G,L` 为 0 当然满足整除/上界。

### 3.2 Zero source（E2，90/90）

- `X = 0_2`，`Y` 同上 5 个，`n=1..3`，`ε∈{1/100,1/2,1}`，`c∈{1,2}`。
- 见证：`copies=1`，`left=right=0_{2^n}`，`G=L=0`，`h.c.=0`。
- `P=0`，`X^n=0`，全部通过。对应解析事实 `0 ⪯_M Y`（`Y` 只需 dyadic）。

### 3.3 Scalar scaling（E3，144/144；`hc-1` 拒绝 126/126）

- `a ∈ {2, 1/2, 3, 3/2, -2, 5/4, 1/4, 1}`，`Y ∈ {I_2, J_2, [[1,2],[3,4]]}`，
  `X = a·Y`，`n=1..3`，`c∈{1,2}`，`ε=1/100`。
- 见证：`copies=1`，`left=a^n I_{2^n}`，`right=I_{2^n}`，`G=L=0`，
  `h.c.=dyadic_height(a)`。
- 恒等式：`restrict(Y^n, a^n I, I) = a^n Y^n = (aY)^{⊗n} = X^n`。

`checker` 高度表（`height_a_pow_n` 是 `a^n` 的 `dyadic_height`，`min_hc_for_witness` 是 `ceil(height/n)`）：

| a | `h(a)` | `h(a^1),h(a^2),h(a^3)` | 使 `left=a^n I` 通过的最小 h.c.（n=1,2,3） |
|---:|---:|---|---|
| 2 | 1 | 1, 2, 3 | 1, 1, 1 |
| 1/2 | 1 | 1, 2, 3 | 1, 1, 1 |
| 3 | 2 | 2, 4, 5 | 2, 2, 2 |
| 3/2 | 1 | 1, 2, 3 | 1, 1, 1 |
| −2 | 1 | 1, 2, 3 | 1, 1, 1 |
| 5/4 | 2 | 2, 4, 6 | 2, 2, 2 |
| 1/4 | 2 | 2, 4, 6 | 2, 2, 2 |
| 1 | 0 | 0, 0, 0 | 0, 0, 0 |

- 对 `h(a) > 0` 的 7 个 `a`，把 `height_constant` 降为 `h(a)-1`，126 次全部被拒绝
  （说明在这条 `left=a^n I` 见证族里，h.c. 不能更小；不是对所有可能 maps 的最小性证明）。
- 一般事实（构造）：`dyadic_height` 对乘法次可加，故 `h(a^n) ≤ n·h(a)`，所以 `aY ⪯_M Y`
  对所有 n 都有同一常数 `h(a)`。`ε, c` 不出现在高度上。

### 3.4 Identity 是上界（E3b，30/30 + 3×3 的 4/4）

- `Y = I_2`（和 `I_3`），`X` 取第 3.1 节的 5 个 dyadic 矩阵（和 3×3 的
  `[[1,2,0],[0,1/2,1],[3,0,1]]`），`n=1..3`（3×3 只测 n=1,2），`c∈{1,2}`，`copies=1`。
- 见证：`left = tensor_power(X, n)`，`right = I_{d^n}`，`G=L=0`，
  `h.c. = matrix_height(X)`。
- 因为 `Y^n = I_{d^n}`，`P = left·I·right^T = X^{⊗n} = X^n`。
- 一般构造：任意 dyadic `d×d` 矩阵 `X` 都满足 `X ⪯_M I_d`（同一格式），
  高度常数 `matrix_height(X)`，与 `c, ε` 无关。
  （反过来 `I_2 ⪯_M J_2` 在 `n=1,c=1,h.c.=0` 下没有见证，见第 8 节穷举；
  这只是固定参数的无见证，不涉及渐近否定。）

### 3.5 左乘 dyadic 对角矩阵（E3d，12/12）

- `D = diag(1,2)`，`Y ∈ {I_2, J_2}`，`X = D·Y`，`n=1..3`，`c=1,2`，`copies=1`。
- 见证：`left = tensor_power(D, n)`，`right = I`，`G=L=0`，`h.c.=1`。
- `(DY)^{⊗n} = D^{⊗n} Y^{⊗n} = X^n`。这是非标量的（对角缩放）见证族。

---

## 4. 零目标：完整判据与 `X ≰_M 0` 反例族（E4，160/160）

设 `Y = 0`。无论 `copies`、maps、`n` 如何，`Y^n = 0`，所以 `P = 0`。固定 `(n, c)` 时，
存在见证当且仅当对 `X^{⊗n}` 的每个 entry `w`：

\[
\operatorname{dist}\bigl(w,\;2^{cn}\mathbb Z\bigr)\le 2^{-cn}.
\]

此时对每个 entry 取最近的 `2^{cn}` 倍数作为 `G`、残差作为 `L` 即可（`copies=1`、零 maps、
`h.c.=0` 自动满足）。脚本对 10 个 `X` × `n=1..4` × `c=1..4` 共 160 个点做了
“最近倍数构造 + checker”与距离判据的比较，**全部一致**。

通过的 `c`（只列 `c∈{1,2,3,4}` 中的值）：

| X | n=1 | n=2 | n=3 | n=4 |
|---|---|---|---|---|
| `I_2` | ∅ | ∅ | ∅ | ∅ |
| `J_2` | ∅ | ∅ | ∅ | ∅ |
| `diag(2,1)` | ∅ | ∅ | ∅ | ∅ |
| `2I_2` | {1} | {1} | {1} | {1} |
| `4I_2` | {1,2} | {1,2} | {1,2} | {1,2} |
| `(1/2)I_2` | {1} | {1} | {1} | {1} |
| `(1/4)J_2` | {1,2} | {1,2} | {1,2} | {1,2} |
| `diag(2,1/2)` | {1} | ∅ | ∅ | ∅ |
| `(3/2)I_2` | {1} | ∅ | ∅ | ∅ |
| `(5/4)I_2` | ∅ | ∅ | ∅ | ∅ |

具体细节：

- `2I_2 vs 0`，`c=1`：`G = X^{⊗n} = 2^n I`（每个 entry 是 `2^n = 2^{cn}` 的倍数），`L=0`。
  `c=2` 失败：非零 entry `2^n` 离 `2^{2n}Z` 至少 `2^n > 2^{-2n}`。
- `(1/4)J_2 vs 0`，`c=1,2`：`G=0`，`L=X^{⊗n}`（所有 entry 为 `(1/4)^n = 2^{-2n}`，
  满足 `≤ 2^{-cn}` 对 `c≤2`）。
- `diag(2,1/2) vs 0`，`n=1,c=1`：`G=diag(2,0)`，`L=diag(0,1/2)`，**G、L 同时非零**。
  `n=2` 时 `X^{⊗2}=diag(4,1,1,1/4)`，中间两个 `1` 到 `4Z` 距离为 `1 > 1/4`，失败。
- `(3/2)I_2 vs 0`：`n=1,c=1` 通过（`w=3/2` 到 `2Z` 距离 `1/2`，`G=2, L=-1/2`），
  `n=2,3,4` 失败。这个例子直接说明：**某个 n 有见证，不能推出更大的 n 有见证**。
- `(5/4)I_2`：在 n≤4、c≤4 全部失败，尽管 `v_2(5/4)=-2` 满足 `c≤|v_2|`；
  所以“只看 2-adic valuation 的绝对值”不是充分判据，必须看真实距离
  （`w=5/4` 到 `2Z` 距离 `3/4 > 1/2`，到 `4Z` 距离 `5/4 > 1/4`）。

### 4.1 证明：任意非零 dyadic `X` 都有 `X ≰_M 0`

这是本任务唯一不依赖“有限枚举”的渐近结论，证明只用有限 `n` 的条目分析：

1. 取 `X` 的某个非零 entry `v`。写成 `v = 2^t u`，其中 `u` 为奇数整数，`t ∈ Z`。
2. `X^{⊗n}` 中坐标为“每个位点都取该 entry 的下标”的 entry 正是 `v^n = 2^{tn} u^n`。
3. 固定整数 `c > |t|`。对任意 `n ≥ 1`，`dist(v^n, 2^{cn}Z) > 2^{-cn}`：
   - 若 `t ≥ 0`：`c>t`，任何 `2^{cn}` 的倍数都是 `2^{tn}` 的偶数倍；`v^n` 是 `2^{tn}` 的奇数倍。
     差的 2-adic 赋值为 `tn`，绝对值至少 `2^{tn} > 2^{-cn}`。
   - 若 `t < 0`：`c>-t`。`v^n = u^n/2^{-tn}`，而任何 `2^{cn}` 的倍数写成 `k·2^{cn}` 时
     `|v^n - k 2^{cn}| = |u^n - k 2^{cn-tn}|/2^{-tn} ≥ 2^{tn} > 2^{-cn}`（分子奇数−偶数）。
4. 由第 4 节开头的零目标判据，在 `(n,c)` 下无论 `copies`、maps 怎么选都没有见证。
5. Definition 5.1 要求对 **每个** 正整数 `c`、所有充分大的 `n` 都有见证；这里固定的 `c=|t|+1`
   对所有 `n` 都没有见证，故 **`X ≰_M 0`**。结合 `X=0 ⪯_M 0`，得到
   `X ⪯_M 0 ⇔ X = 0`（对 dyadic 张量）。

注意：脚本的 160 个有限检查只覆盖 `n=1..4, c=1..4`；上面的证明才是任意 `n`、任意 dyadic `X` 的
一般结论。两者不混淆。

---

## 5. Copy 预算 `copies ≤ 2^{εn}`（E5）

等号见证 `X=Y=I_2`，`copies=k` 时取 `left=right=[I_{2^n} | 0 … 0]`（`2^n × k·2^n`），
`G=L=0`，`h.c.=0`：`P = I_{2^n} = X^n`。于是 **任意 `k ≤ 2^{εn}` 都可通过**；
`k = floor(2^{εn})+1` 则应在预算检查处被拒绝。

| ε | n=1 | n=2 | n=3 | n=4 |
|---|---:|---:|---:|---:|
| 1/4 | 1 | 1 | 1 | 2 |
| 1/2 | 1 | 2 | 2 | 4 |
| 1 | 2 | 4 | 8 | 16 |

（表值 = 最大允许 `copies`；对应 `2^{εn}` 的实数值为 1.189, 1.414, 1.682, 2；1.414, 2, 2.828, 4；
2, 4, 8, 16。接受 12/12，超预算拒绝 9/9（n≤3 做了 `k+1` 拒绝；n=4 只测了接受边界）。）

补充：

- `copies=1` 对所有 `ε>0` 永远合法（`1 ≤ 2^{εn}`），因此第 3 节所有 `copies=1` 见证对 ε 完全不敏感；
  `ε` 只在 `copies≥2` 时起作用。
- `ε` 用 `Fraction` 时是精确整数比较；float 分支（**复核后改为** `math.log2(copies) <= float(ε)*n`）只作快速筛查。
  - `_within_copy_budget(2, 2.0, 600)` 不再抛 `OverflowError`，返回 True，与 `Fraction(2)` 精确分支一致
    （`E5_float_large_exponent` 3/3 通过）。
  - 打印表的 36 个 `(ε,n,copies)` 组合上 float 与 Fraction 一致（`E5_float_exact_agree_table` 36/36）。
  - 在 `q≤20, n≤60, copies∈{2,3,4}, 1≤p≤2q` 的网格里也没有发现 float 与精确分支不一致（0 条）。
  - 不过 float 仍只是浮点估算，**边界实验建议继续用 `Fraction` 作为 `ε`**。

---

## 6. High / low error 实验（E6）

记号：`I=I_2`，`E12=[[0,1],[0,0]]`。

### 6.1 High error 单独（12/12）

`Y=0`，零 maps，`copies=1`，`h.c.=0`，`L=0`，`G=X^{⊗n}`，`ε=1/100`：

| X | c=1（n=1,2,3） | c=2 | c=3 |
|---|---|---|---|
| `2I_2` | 全通过（`G=2^n I`） | 全拒绝 | 未测（必拒） |
| `4I_2` | 全通过 | 全通过（`4^n=2^{2n}`） | 全拒绝 |

一般机制：若 `X` 每个 entry 都被 `2^{c0}` 整除，则 `X^{⊗n}` 每个 entry 都被 `2^{c0 n}` 整除，
可令 `G=X^{⊗n}, L=0`。这只对 `c≤c0` 有效，不能对任意 `c` 成立。

### 6.2 Low error 单独（6/6）

`X=(1/2)I_2`，`Y=0`，零 maps，`copies=1`，`h.c.=0`，`G=0`，`L=X^{⊗n}`：

- `c=1`，`n=1,2,3`：`|L entry| = 2^{-n} = 2^{-cn}`，全部通过；
- `c=2`：`2^{-n} > 2^{-2n}`，全部拒绝。

### 6.3 G、L 同时非零（2/2）

| X | Y | n, ε, c, copies | left, right | P | G | L | h.c. | 结果 |
|---|---|---|---|---|---|---:|---|
| `diag(3,2)` | `I_2` | 1, 1, 1, 1 | `diag(1,1/2)`, `I_2` | `diag(1,1/2)` | `diag(2,2)` | `diag(0,-1/2)` | 1 | True |
| `diag(3,3/2)` | `I_2` | 1, 1, 1, 1 | `I_2`, `I_2` | `I_2` | `diag(2,0)` | `diag(0,1/2)` | 0 | True |

### 6.4 边界与失败样例（12/12）

- `X=I+E12, Y=I, n=1,c=1, copies=1`，`left=right=I`：`X−P=E12`。
  - `G=0, L=E12` → `|L|` 超界，False；
  - `G=E12, L=0` → `G` 不是 `2` 的整数倍，False。
  - 改 `X=I+2E12`：`G=2E12` 通过；`G=E12` 仍被整除检查拒绝。
- low error 阈值 `2^{-cn}`（用 identity maps、`G=0` 的见证）：
  - `X=I+tE12, n=1`：`t=1/2` 通过，`t=3/4` 拒绝（阈值 1/2）；
  - `X=I+tE12, n=2`：`t=1/4` 通过，`t=5/16` 拒绝（阈值 1/4，`L` 的 entry 最大为 `t` 与 `t^2`）。
- **固定 identity-map 的 high-error 见证并非每个 n 都有效**：取 `X=3I, Y=I, left=right=I`，
  令 `G=3^n I - I`，`c=1`，则 `n=1,2,4` 时 `2^n | (3^n−1)`（`2, 8, 80`），通过；
  `n=3` 时 `3^3−1=26` 不被 `8` 整除，checker 拒绝。这只说明**这个固定 G 的选择**在 n=3 失败，
  不能推出 `3I ⪯_M I` 或 `3I ≰_M I`。

---

## 7. Block tensor 实验（E7）

### 7.1 块对角 restriction：`h.c.=0` 的显式族（6/6）

取 `u=[[1,0],[1,0]]`（2×2），`U = blockdiag(u,u)`（4×4，0/1 entry，height 0）：

\[
U=\begin{pmatrix}1&0&0&0\\1&0&0&0\\0&0&1&0\\0&0&1&0\end{pmatrix},\qquad
X=U U^{T}=\operatorname{blockdiag}(J_2,J_2)=\begin{pmatrix}1&1&0&0\\1&1&0&0\\0&0&1&1\\0&0&1&1\end{pmatrix},
\quad Y=I_4 .
\]

`n=1,2,3`（维数 4,16,64），`c=1,2`，`copies=1`，`left=right=U^{⊗n}`，`G=L=0`，`h.c.=0`：
全部通过。因为 `Y^n=I_{4^n}`，

\[
P = U^{⊗n} I_{4^n} (U^{⊗n})^T = (U U^T)^{⊗n} = X^{⊗n} = X^n .
\]

这是一个非平凡的块对角 restriction：`X` 不是标量也不是 identity，但 `h.c.=0`、`copies=1`。

### 7.2 块对角标量缩放（4/4）

`B = blockdiag(diag(2,1), diag(3,1/2)) = diag(2,1,3,1/2)`，`X=B, Y=I_4`，
`n=1,2`，`c=1,2`，`copies=1`，`left=B^{⊗n}`，`right=I_{4^n}`，`G=L=0`，`h.c.=2`：全部通过。
（`matrix_height(B)=2`；`P=B^{⊗n}·I = X^n`。）

### 7.3 同形状下 low error 带来的秩下降（n=1,c=1）（2/2）

`X=I_4`（rank 4），`Y=blockdiag(J_2,J_2)`（rank 2），`n=1`，`ε=1/2`，`c=1`，`copies=1`：

\[
left=\tfrac12 I_4,\quad right=I_4,\quad P=\tfrac12 Y=\operatorname{blockdiag}\left(\tfrac12 J_2,\tfrac12 J_2\right),\quad G=0,
\]
\[
L=X-P=\begin{pmatrix}
1/2&-1/2&0&0\\-1/2&1/2&0&0\\0&0&1/2&-1/2\\0&0&-1/2&1/2
\end{pmatrix},\qquad |L_{ij}|\le \tfrac12,\quad \text{h.c.}=1.
\]

`c=1` 通过；`c=2` 时同一个 `(G,L)` 被拒绝（`|L|=1/2 > 1/4`）。
**这是有限点现象**：论文 Lemma 5.2 说 `⪯_M` 单调于每个二分割 flattening rank；
这里 rank 4 > 2，若把 n=1,c=1 的通过外推到渐近会与论文结论冲突。
它恰好说明：**一个 (n,c) 的见证不能判定渐近比较**。
（没有在此声称 `I_4 ≰_M blockdiag(J_2,J_2)` 的独立证明；只是不能从该有限见证得出 `⪯_M`。）

### 7.4 不同局部维数的 direct sum copies：`copies=2^n`（复核后 checker 接受 3/3）

取 `X=I_4`（4×4 两位点矩阵）、`Y=I_2`（2×2）。`n=1,2,3` 时
`X^n=I_{4^n}`，`Y^n=I_{2^n}`。用 `copies=2^n` 份 `Y^n`：

- `direct_sum_copies(I_{2^n}, 2^n) = I_{2^n·2^n} = I_{4^n}`；
- `left=right=I_{4^n}`，`G=L=0`，`h.c.=0`，`P == X^n`；
- `2^n ≤ 2^{1·n}`（`ε=1` 正好取等）。

**复核后**：`atg_compare.check_witness(X,Y,...)` 在 n=1,2,3、`ε=1` 时全部返回 True（3/3；
`n=1: 2 copies, dim 4 vs 2`；`n=2: 4 copies, dim 16 vs 4`；`n=3: 8 copies, dim 64 vs 8`）。
把 `ε` 换成 1/2 或 3/4 时，`copies=2^n` 超出预算，checker 全部拒绝（6/6）。
这是 Definition 5.1 意义下的合法有限见证（`X` 与 `Y` 局部维数可以不同），不再受 shape 限制；
但和所有有限见证一样，它不能外推为渐近 `⪯_M`。

（初版时两个 checker 都因 `shape(X)==shape(Y)` 返回 False；lead 已移除该限制，详见第 10.2 节与第 13 节。）

---

## 8. 固定参数穷举：`n=1, c=1, copies=1, h.c.=0`（E8）

`height_constant=0` 且 `n=1` 时，`left,right` 的每个 entry 只能是 `-1,0,1`（共 81 个 2×2 map）。
对每个 `Y` 穷举全部 `81² = 6561` 对 `(left,right)`：

- `X` 是 0/1 矩阵（16 个）时，`P=left·Y·right^T` 是整数矩阵；`G` 必须是偶整数倍，
  `|L|≤1/2`。由 `X−P−G` 为整数且绝对值 ≤1/2 得 `L=0`、`G=X−P`，
  所以 **存在见证 ⇔ `X ≡ left·Y·right^T (mod 2)`**。
- 于是可达 residue 集合就是 `{A·(Y mod 2)·B^T : A,B∈M_2(F_2)}`，枚举 16×16=256 个 residue 等价类。

| Y | 枚举的 map 对 | 可达 residue（mod 2） | checker 接受的 0/1 `X` 数 | 理论的 F₂ 计数 |
|---|---:|---:|---:|---|
| `0` | 6561 | 1（仅 `0000`） | 1 | `A·0·B^T=0` → 1 |
| `I_2` | 6561 | 16（全部） | 16 | `A I B^T` → 全部 16 |
| `J_2` | 6561 | 10 | 10 | rank ≤1 的 F₂ 矩阵：`1+9=10` |
| `E11=diag(1,0)` | 6561 | 10 | 10 | 同 rank≤1 → 10 |
| `2I_2` | 6561 | 1 | 1 | `2I_2 ≡ 0 (mod 2)` → 1 |

对可达的 residue 都构造了 `X`（0/1 代表）、`G=X−P`、`L=0` 并调用 checker（共 1+16+10+10+1=38 次全部 True）。

**`I_2` vs `J_2` 的最小高度常数：**

- `h.c.=0`：由上表，`I_2` 的 residue `1001` 不可达（F₂ 上 rank 2 > 1），无见证；
  且这是对全部 6561 对 height-0 maps 的穷举，不是随机搜索。
- `h.c.=1`：显式见证 `n=1,c=1,ε=1,copies=1`：
  `left=[[1,0],[1,0]]`（height 0），`right=[[1/2,0],[1/2,0]]`（height 1），
  `P=1/2·J_2`，`G=0`，`L=I_2−P=[[1/2,-1/2],[-1/2,1/2]]`，`h.c.=1` → checker True。
- 因此对这个固定 `(n,c,ε)` 实例，`h.c.` 的精确最小值是 1（在 checker 的高度口径下）。

---

## 9. 三个位点的 `atg_tensor`（E9，11/11）

`T = GHZ` 张量：shape `(2,2,2)`，`T[(i,j,k)] = 1_{i=j=k}`。`n=1,2`：

| 实验 | maps / G,L / h.c. | 结果 |
|---|---|---|
| `T` vs `T` | `maps=[I_{2^n}]×3`，`G=L=0`，h.c.=0，copies=1，ε=1/100，c=1 | 2/2 True |
| `2T` vs `T` | `maps=[2^n I_{2^n}, I, I]`，`G=L=0`，h.c.=1，copies=1，ε=1/100，c=1,2 | 4/4 True |
| `0` vs `T` | 零 maps，`G=L=0`，h.c.=0，copies=1，ε=1/100，c=1 | 2/2 True |
| `2T` vs `0` | n=1，零 maps，`G=(2T)^{⊗1}`，`L=0`；c=1 / c=2 | c=1 True；c=2 False |
| `T=(2,2,2)` vs unit `(1,1,1)`（**不同格式**） | n=1，copies=2，ε=1，`maps=[I_2]×3`，`G=L=0`，h.c.=0；2 份 unit 的 direct sum 恰为 `T` | True（复核后新增的可接受见证） |

说明 `atg_tensor` 与 `atg_compare` 的同一套有限语义在 3 位点上行为一致（=同一检查，未发现两个模块之间的不一致）。

---

## 10. 复核 lead 对检查器的三项修复

以下三项由 lead 在 `atg_compare.py` / `atg_tensor.py` / tests 中修复（不在本任务写入范围）；
本节记录修复后的重跑验证。与初版（修复前）的差异集中列在第 13 节。

### 10.1 `dyadic_height` 现在与论文的文字定义一致（E10）

论文 p.12 的文字（`tmp/atg/paper.txt:558-561`）：

> A dyadic number has height at most `h` if its denominator in lowest terms and its absolute value are both at most `2^h`.

修复后的 `atg_compare.dyadic_height(q)` 使用
`max(denominator_height, ceil_log2(|num|) - denominator_height)`（等价于 `max(log2 den, ceil(log2|q|))`），
与论文文字一致。验证：

- 例：`dyadic_height(3/2)=1`、`dyadic_height(5/4)=2`、`dyadic_height(9/4)=2`（`E10_height_examples` 3/3）。
- 294 点网格 `num/2^d (|num|≤24, d≤5)` 上 `paper_height(q) == dyadic_height(q)` 全部成立，
  **0 个差异点**（初版有 96 个差异点；`E10_height_agreement_grid` 294/294）。
- 缩放见证 `X=(3/2)Y, Y=I_2, left=(3/2)^n I`：n=1..4 时 `dyadic_height((3/2)^n)=n`，
  h.c.=1 全部通过（4/4），h.c.=0 全部拒绝（4/4）。

| n | (3/2)^n | h_paper | h_checker | min h.c.=ceil(h/n) | checker@min | checker@min-1 |
|---:|---|---:|---:|---:|---|---|
| 1 | 3/2 | 1 | 1 | 1 | True | False |
| 2 | 9/4 | 2 | 2 | 1 | True | False |
| 3 | 27/8 | 3 | 3 | 1 | True | False |
| 4 | 81/16 | 4 | 4 | 1 | True | False |

### 10.2 两个 `check_witness` 现在允许不同格式（`shape(X)` 可与 `shape(Y)` 不同）

- `atg_compare.check_witness` 与 `atg_tensor.check_witness` 都不再有“`shape(X)!=shape(Y)` 直接 False”
  的前置检查；它们仍要求 `P, G, L` 的形状等于 `X^n` 的形状，并校验 maps 的 source dimension。
- `I_4` vs `I_2`（不同局部维数），`n=1,2,3`、`copies=2^n`、`ε=1`、identity maps、`G=L=0`、`h.c.=0`：
  **修复后 3/3 全部接受**；把 `ε` 换成 1/2 或 3/4 时预算不足，6/6 全部拒绝（第 7.4 节）。
- 三位点不同格式：`GHZ (2,2,2)` vs unit tensor `(1,1,1)`，`n=1, copies=2, ε=1, maps=[I_2]×3,
  G=L=0, h.c.=0`，修复后被 `atg_tensor.check_witness` 接受（第 9 节，1/1）。
- `atg_compare.check_witness` 新增了 `if not X or not Y: return False`；空矩阵被拒绝。
- 其他输入校验（E11，12/12）：非 dyadic 的 `X` 或 `Y` 被拒绝；`n=0,c=0,copies=0,ε=0,h.c.=-1` 被拒绝；
  `G` 形状错误被拒绝；`ε=1e-6, copies=1` 被接受；不同格式的合法见证（`I_4` vs `I_2`）被接受；
  空 `X/Y` 被拒绝；`atg_tensor` 的 map source dimension 错误被拒绝。

### 10.3 float copy-budget 改用 `log2`，不再溢出（E5）

- `_within_copy_budget` 的 float 分支现在检查 `math.log2(copies) <= float(epsilon) * n`
  （`Fraction` 分支仍是精确整数比较）。
- `_within_copy_budget(2, 2.0, 600)` 不再抛 `OverflowError`，返回 True；`Fraction(2)` 分支也返回 True
  （`E5_float_large_exponent` 3/3）。
- 对照：打印表的 36 个 `(ε,n,copies)` 组合上 float 与 Fraction 一致（36/36）；
  扫描网格 `q≤20, n≤60, copies∈{2,3,4}` 仍为 0 条不一致（`float_budget_mismatches=[]`）。
- 建议仍以 `Fraction` 做边界实验；float 只是快速筛查。

---

## 11. 这些实验**不能**说明什么

1. **不能判定渐近 `X ⪯_M Y`**（除第 4.1 节对 `Y=0`、`X≠0` 的显式证明外）。
   `check_witness` 返回 True 只表示某个固定 `(n, ε, c, copies, h.c.)` 的这个见证有效。
   反例：`I_4` vs `blockdiag(J_2,J_2)` 在 `n=1,c=1` 有见证（第 7.3 节），但不能推出 `⪯_M`。
2. **不能由“某个 n 有见证”推出“所有充分大的 n 有见证”**：
   `diag(2,1/2) vs 0`（c=1）和 `(3/2)I_2 vs 0`（c=1）都只在 n=1 通过、n≥2 的测试失败；
   `3I vs I` 的固定 identity-map high-error 见证在 n=3 因 `3^3−1=26` 不被 8 整除而失败。
3. **固定 h.c. 下的无解搜索不能否定更大 h.c.**：本报告只有第 8 节的 h.c.=0 是真正的穷举；
   其他“拒绝”仅针对给定 witness（或给定 maps 族），不代表该 `(X,Y,n,c,ε)` 无任何高高度见证。
4. **不能把 `copies=2` 的拒绝外推到其他 copies/maps**：第 5 节只验证了等号见证的 `k` 与 `k+1` 边界；
   第 7.4 节只验证了 `copies=2^n` 这组见证在 `ε=1` 时通过、在 `ε=1/2,3/4` 时因预算被拒绝；
   这不等于证明 `I_4 ⪯_M I_2` 或 `I_4 ≰_M I_2`。
5. **checker 返回 False 仍可能只是“给定的这个 witness 不合格”**：例如 G 不对、L 太大、h.c. 不够小、
   maps 选得不好；不能据此推出“不存在别的见证”。修复后高度与格式口径已对齐论文，这两项不再造成假阴性，
   但固定 h.c./固定 maps 族下的拒绝仍只针对被检查的对象。
6. 本报告未涉及 ATG 的 spectral functions、数域算术、Definition 16.1、Theorem 16.4/16.7；
   有限 checker 也不包含这些对象。

---

## 12. 复现与文件

| 文件 | 说明 |
|---|---|
| `higher-cost/atg-team/finite_experiments.py` | 全部实验（E1–E11），纯标准库，约 3 秒 |
| `higher-cost/atg-team/finite_experiments_results.json` | 每组 `checks/passed/failures` 与所有明细表 |
| `higher-cost/atg-team/finite-exploration.md` | 本报告 |

复现（`$py` 为 bundled `python.exe`）：

```powershell
& $py higher-cost\atg-team\finite_experiments.py
# total checks: 1234, passed: 1234（0 failures；任何断言失败时进程返回非 0）

Set-Location higher-cost
& $py -m unittest test_atg_compare test_atg_tensor -q
# Ran 13 tests in 0.005s — OK
```

本次没有修改 `atg_compare.py`、`atg_tensor.py`、测试或 `higher-cost` 下任何现有模块；
新增文件都在 `higher-cost/atg-team/` 中。

---

## 13. 修订记录（复核前后对比）

复核时 lead 修改了 `higher-cost/atg_compare.py`、`higher-cost/atg_tensor.py` 及对应 tests
（不在本任务写入范围）。本任务同步更新了 `finite_experiments.py` 的断言、重跑全部实验并重写本报告正文。

| 项目 | 初版（修复前） | 复核（修复后） |
|---|---|---|
| `dyadic_height(3/2)` | 2（论文口径为 1） | 1 |
| `dyadic_height(5/4)` | 3 | 2 |
| 294 点网格 `paper_height == dyadic_height` | 96 个差异点（仅 `h_paper ≤ h_checker ≤ 2h_paper`） | **0 个差异点** |
| `(3/2)^n` 缩放见证的最小 h.c. | checker 需 2；用论文最小 1 被拒 4/4 | 1；h.c.=1 接受 4/4，h.c.=0 拒绝 4/4 |
| `I_4` vs `I_2`，`n=1,2,3, copies=2^n, ε=1` | checker 拒绝 3/3（shape 检查） | checker **接受 3/3**；ε=1/2,3/4 时预算拒绝 6/6 |
| `atg_tensor` 不同格式 `GHZ vs unit(1,1,1)` | 无法按该见证通过（shape 检查） | 接受 1/1 |
| `_within_copy_budget(2, 2.0, 600)` | 抛 `OverflowError` | 返回 True（与 Fraction 一致，不溢出） |
| 实验断言数 / 组数 | 1184 / 38，0 失败 | **1234 / 42，0 失败** |
| `test_atg_compare + test_atg_tensor` | 12 tests OK | **13 tests OK**（lead 新增不同格式测试） |

未受修复影响、重跑后数值不变的主要结果：§3 的 identity / zero source / 标量缩放族 / identity 上界 /
对角左乘；§4 零目标判据与 160 点表、`X ≰_M 0`（X≠0）的证明；§5 预算表（12 接受 / 9 拒绝）；
§6 全部 high/low error 检查（32 次）；§7.1–7.3 block 实验；§8 固定参数穷举（38 次 checker 对照 +
高度 1 对照）；§9 除新增不同格式外的 10 次。

断言数变化（1184 → 1234，+50）：E5 +37（`E5_float_large_exponent` 3 次、`E5_float_exact_agree_table` 36 次，
替换初版 2 次 overflow 检查）；E7 +6（`ε=1/2,3/4` 的 6 次预算拒绝；3 次原“checker 拒绝”改为“checker 接受”）；
E9 +1（不同格式 GHZ vs unit）；E10 +5（重组为 309 次：4+4+4+294+3）；E11 +1（12 次）。
