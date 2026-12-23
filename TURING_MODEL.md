# 小图灵机模型的 Lean 表示

`lean/TuringModel.lean` 形式化了一个有限支撑纸带的图灵机 toy：

- `TuringToken Q Γ`：状态、读写头位置、非空白带格的标签；
- `TuringConfig Q Γ`：状态、整数头位置、`Finset (ℤ × Γ)` 带；
- `TuringMachine Q Γ`：起始状态、停机状态、空白符号、转移表；
- `TuringMachine.step`：一步转移，停机状态吸收；
- `encodeConfig`：把配置编码为有限 token 集合；
- `encodeConfig_injective`：编码单射；
- `encodeStep` / `turingCostOperator`：编码集合上的集合值代价算子；
- `turingCostOperator_iterate_encode`：
  \[
  (\operatorname{turingCostOperator} M)^{[n]}(\operatorname{encode} c)
  =\operatorname{encode}(M.\operatorname{step}^{[n]} c).
  \]

这证明：一台有限支撑纸带的确定性图灵机，可以被编码成集合值代价算子，
每次操作恰好对应一步机器转移。

## 边界

- 只表示有限支撑纸带，不表示无限纸带的所有配置；
- 不声称一般图灵机停机问题可判定；
- 不可判定性仍是 `UNDECIDABILITY.md` 中记录的边界和未来形式化目标；
- 这个模型与 `f2toy` 的 `TuringCost.lean` 同构，但本项目只把它作为
  “集合值算子可以表达计算”的有限例子。
