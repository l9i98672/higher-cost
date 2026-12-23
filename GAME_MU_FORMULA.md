# 博弈吸引域的 μ-演算表示

`lean/GameMuFormula.lean` 把无限状态吸引域写成任意深度 μ-演算公式：

```lean
lfp X. T ∪ (Owner_p ∩ ◇X) ∪ (Owner_opp ∩ □X)
```

定义：

- `attrMuBody`：`T ∪ (Owner_p ∩ ◇X) ∪ (Owner_opp ∩ □X)`；
- `attrMuFormula`：对 `X` 取最小不动点；
- `muEval_attrMuBody`：体公式在环境更新后等于 `setAttrStep`；
- `muEval_attrMuFormula`：
  \[
  \operatorname{muEval}(G.succ,\operatorname{attrMuFormula} G p T)
  = \operatorname{infiniteAttr} G p T.
  \]

这把任意深度 μ-演算语义和无限博弈吸引域连接起来，也是 `MuCalculusMonotone`
与 `InfiniteGame` 两个模块之间的桥。
