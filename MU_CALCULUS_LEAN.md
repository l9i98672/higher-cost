# Lean 中的任意深度 μ-演算语义

`lean/MuCalculusSemantics.lean` 定义了一个任意深度嵌套的语法：

- `const`、`var`；
- `union`、`inter`；
- `diamond` / `box`；
- `lfp(name, body)` / `gfp(name, body)`。

语义在任意状态类型上解释：

- 变量环境为 `ℕ → Set α`；
- `lfp` 取所有前置固定点集合的交（`sInf`）；
- `gfp` 取所有后置固定点集合的并（`sSup`）；
- 公式可以任意深度嵌套。

这个语义定义不需要先证明变量正性，因此是一个总定义的语法解释器。
对于正/单调体，`sInf`/`sSup` 形式对应通常的最小/最大不动点；但
“正性 ⇒ 单调语义”的语法定理、以及 Lean 内有限图求值器还没有形式化。
Python 的 `mu_calculus.py` 承担有限图求值原型。

`MuCalculusFixedPoint.lean` 在把“绑定变量处体公式语义单调”作为显式
假设的前提下证明了：

- `muEval_lfp_fixed` / `muEval_gfp_fixed`：`sInf`/`sSup` 语义确实是固定点；
- `muEval_lfp_le_prefixed` / `muEval_gfp_le_postfixed`：分别是最小/最大
  固定点的极值性质。

`MuCalculusMonotone.lean` 进一步证明：

- `muEval_monotone_env`：由于该语法没有否定构造，所有公式都对环境单调；
- `muEval_lfp_fixed_auto` / `muEval_gfp_fixed_auto`：无需额外单调性假设的
  μ-演算固定点定理。

`MuCalculusFinite.lean` 提供有限状态类型上的 `Finset` 包装：

- `muEvalFinite`；
- `muEvalFinite_spec`：其集合强制转换回到 `muEval`。

这还不是可计算/可执行的最小/最大不动点迭代器。
