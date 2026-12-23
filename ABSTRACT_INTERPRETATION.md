# 有限区间抽象：Galois 连接原型

`abstract_interpretation.py` 实现集合值代价的第一层抽象解释原型。

## 具体域与抽象域

- 具体域：有限整数集合 `frozenset[int]`；
- 抽象域：`None`（空集/bottom）或闭区间 `(lo, hi)`；
- 具体化：
  \[
  \gamma([l,u])=\{n:l\le n\le u\},\qquad \gamma(\bot)=\emptyset;
  \]
- 抽象化：
  \[
  \alpha(S)=(\min S,\max S),\qquad \alpha(\emptyset)=\bot.
  \]

抽象序取区间包含：

\[
\bot\le I,\qquad [l_1,u_1]\le[l_2,u_2]
\iff l_2\le l_1\land u_1\le u_2.
\]

`test_abstract_interpretation.py` 在有限样例上检查 Galois 关系

\[
S\subseteq\gamma(I)\iff\alpha(S)\le I.
\]

## 抽象算子

对具体算子 \(F\)，定义最佳抽象一步：

\[
F^\sharp(I)=\alpha\bigl(F(\gamma(I))\bigr).
\]

`is_sound_step` 检查单步可靠性

\[
\alpha(F(S))\le F^\sharp(\alpha(S)).
\]

当 \(F\) 单调时，因为 \(S\subseteq\gamma(\alpha(S))\)，有
\(F(S)\subseteq F(\gamma(\alpha(S)))\)，再由 \(\alpha\) 单调即可得到
上述 soundness；原型中的检查是可执行测试，不是自动证明。

## 下一步

1. 在 Lean 中形式化 `GaloisConnection α γ`；
2. 证明 `α (lfp F) ≤ lfp (F♯)`（在适当单调性/有限性假设下）；
3. 扩展到多区间集合或更一般的有限格抽象；
4. 与 `MonotoneClosure` / `ClosureLFP` 的固定点结果连接。

目前这只是抽象解释的有限原型；固定的 soundness 定理尚未形式化。

## Lean 中的第一里程碑

`lean/AbstractInterpretation.lean` 已编译通过：

- `Interval`：`⊥` 或非空闭区间；
- `alpha` / `gamma`：最小/最大区间抽象和具体化；
- `interval_galois_connection`：
  ```lean
  GaloisConnection alpha gamma
  ```
- `abstractStep F I = alpha (F (gamma I))`；
- `abstract_step_sound`：对单调 `F`，
  ```lean
  alpha (F S) ≤ abstractStep F (alpha S)
  ```

下一步是抽象固定点 soundness：`alpha (lfp F) ≤ lfp F#`（需要明确
抽象域是否完备以及 `F#` 的单调性/连续性条件）。

## 已完成的进一步结果

`AbstractInterpretation.lean` 还证明了有限步 soundness：

```
alpha (F^[n] S) ≤ (abstractStep F)^[n] (alpha S)
```

并证明 `abstractStep F` 在 `F` 单调时单调。

`AbstractFixedPoint.lean` 给出一般完备格上的固定点 soundness：

```lean
abstract_fixedpoint_sound :
  α (OrderHom.lfp F) ≤ OrderHom.lfp F#
```

条件为 `GaloisConnection α γ`、`F` 和 `F#` 单调、以及一步条件
`∀ x, α (F x) ≤ F# (α x)`。

注意：当前的有限区间域 `Interval` 还没有构造完备格结构，因此这个一般
定理尚未直接实例化到区间域；有限区间域上的有限步版本已经形式化。

## 扩展区间完备格与实例化

`ExtendedIntervalLattice.lean` 使用扩展整数

```lean
ExtInt := WithBot (WithTop ℤ)
ExtInterval := OrderDual ExtInt × ExtInt
```

其中第一个坐标反序，于是 `ExtInterval` 的乘积序就是区间包含序；
`ExtInterval` 自动继承 Mathlib 的 `CompleteLattice`。

文件证明：

- `extInterval_galois_connection : GaloisConnection extAlpha extGamma`；
- `extAbstractStep_sound`；
- `extAbstract_fixedpoint_sound`：
  ```lean
  extAlpha (lfp F) ≤ lfp (extAbstractStep F)
  ```

这是固定点 soundness 在扩展区间域上的具体实例。原先的有限区间域 `Interval`
仍保留其有限原型；扩展区间域额外允许 `±∞` 端点，从而具有完备格结构。
