# 有限模态 μ-演算原型

`mu_calculus.py` 实现有限图上的模态 μ-演算求值：

- 原子常量和变量；
- 并、交；
- `Diamond`（存在后继）和 `Box`（所有后继）；
- 最小不动点 `Lfp(var, body)`；
- 最大不动点 `Gfp(var, body)`；
- 嵌套固定点。

公式不含否定构造，因此绑定变量在语法上是正的；在有限状态集合上，
最小/最大不动点从空集/全集开始迭代并得到有限结果。

`test_mu_calculus.py` 覆盖：

- 可达性 `lfp X. target ∪ ◇X`；
- 安全性 `gfp Y. safe ∩ □Y`；
- 一个带存在/全称归属条件的嵌套吸引域公式；
- 自由变量/非法常量。

共 4 个测试。它和 `game_semantics.py` 的有限吸引域相容，但当前 Python
原型还不是带任意交替嵌套不动点的完整模型检查器；一般嵌套的 Lean
形式化仍是后续目标。

`lean/MuCalculusSemantics.lean` 已给出 Lean 的任意深度语法和集合格语义；
正性/单调性定理和 Lean 有限图求值器仍待补齐。
