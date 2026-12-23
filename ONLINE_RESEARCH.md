# 外部资料检索（2026-12-21）

检索范围：ATG 官方后续、独立综述、Lean 形式化项目、中文读本、Python 同类工具，
以及我们自己的公开反馈。下面只记录来源与可用信息，社区项目的数学主张均未经过
本项目审计，不能当作已证明结论引用。

## 1. 官方后续

### Simultaneous adelic comparison and arithmetic tensor geometry

- OpenAI，2026-12-14，162 页。
- 仓库目录：
  https://github.com/openai/math/tree/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026
- 已下载 PDF 到 `tmp/atg/simultaneous_adelic_paper.pdf`。
- 摘要：对代数整数张量同时比较几何值与各素位局部值；Theorem 1.3 给出一个对所有
  张量和所有尺度同时有效的几何泛函和每个素数上的概率律，并推出总期望亏损由
  `λ h∞(T)` 控制。后续章节讨论多项式在不同高度/频率区间的测量成本。
- 对 `higher-cost` 的意义：这是 `ATG_SOURCE_NOTES.md` 中 2026-12-11 版本的
  官方后续，和 Theorem 16.4 / 16.7 的传递理论属于同一方向。当前项目只形式化了
  Dec 11 版本的 Definition 5.1、Theorem 2.1 部分结果；新论文尚未形式化。

### 基于 ATG 的应用论文

- arXiv:2612.25854，Burc Gokden，
  *Tensor Restriction and Next-Token Response in Power Law Graph Attention*，
  124 页，2026-12。
- 代码与 Lean 证明：
  https://github.com/burcgokden/PLDR-LLM-Tensor-Geometry
- 仓库说明：Lean 4 + Mathlib 4.37.0；根项目覆盖手稿库，六个扩展项目另外选了
  169 条 statement（与 221 条映射 theorem 不可相加）；有 `correspondence.json`
  和 `verify_correspondence.py` 做 theorem ↔ Lean 声明映射。
- 可用之处：不是我们的定理证明，但它的 **proof map / correspondence checker** 是
  做 ATG 大型 Lean 工程时值得借用的工程方法。

## 2. 独立综述与中文资料

- arXiv:2612.21913，Pengbin Feng，
  *Arithmetic Tensor Geometry and the Cost of Sharing Information*，
  142 页，stat.AP，2026-12-14。
  https://arxiv.org/abs/2612.21913
  这不是 OpenAI 官方稿，是对 ATG 的独立整理与应用扩展；适合用来找直觉和教学例子，
  但引用其中的证明性主张前必须重核。

- `LitchiCore/arithmetic-tensor-geometry-cn`（12 stars）：
  https://github.com/LitchiCore/arithmetic-tensor-geometry-cn
  四卷中文自学读本、900 页合订本、v3.7.0；从矩阵、共享指标和双误差讲到应用。

- `goldengrape/arithmetic-tensor-geometry-zh`（6 stars）：
  https://github.com/goldengrape/arithmetic-tensor-geometry-zh
  中文入门导引，附 Python、Manim、Wolfram 上机实验。

- `csimw999/arithmetic-tensor-geometry`（3 stars）：
  https://github.com/csimw999/arithmetic-tensor-geometry
  Three-Point Math Circle 的 12 章导读，中英双语。

- `kaiwenyang0513-cell/arithmetic-tensor-geometry`（3 stars）：
  https://github.com/kaiwenyang0513-cell/arithmetic-tensor-geometry
  中文交互笔记，28 幅交互图，单 HTML 离线阅读。

- `OmniCAS/arithmetic-tensor-geometry`：
  https://github.com/OmniCAS/arithmetic-tensor-geometry
  独立研究知识库、数值实验包、交互 lab 和 Lean 4 audit index；站点
  https://atg.lookeng.cn/ 。它的“来源 / 论证 / 实验 / 核验分开记录”结构
  可以借来做我们自己的审计表。

- `eyemaginative/arithmetic-tensor-geometry`、`kemenyt/arithmetic-tensor-geometry-visualizer`：
  分别走 Python 教学库和交互可视化路线，可作为后续视频/文档的可视化参考。

## 3. Lean / 形式化项目（未审计）

- `nemonesciat/Arithmetic-Tensor-Geometry`（0 stars，~99 MB）：
  两本开放教材、32 份研究稿、可搜索 theorem catalogue 和 Lean proofs。
  https://github.com/nemonesciat/Arithmetic-Tensor-Geometry
- `shuiyue-cmyk/arithmetic-tensor-geometry`：四份手稿与 conditional Lean 4 proofs。
- `suquark/understanding-rh`：声称用 ATG 做 RH 的 Lean 4 证明；**未经本项目审计，
  不能当作既有定理引用**。
- `earthking11/aimath`、`siqiliu-tsinghua/Li2Transcendental`、`kimihiro64/hodge-tensor`：
  ATG 周边的 Lean 4 / 数论 / Hodge 方向实验仓库，适合观察项目结构，不宜直接采信结论。

## 4. Python 同类工具与定位

- `galois`：NumPy 驱动的有限域库，性能/API 都强，但需要第三方依赖；
- `pyadic`：p-adic 数运算库，偏 p-adic 数值/符号；
- SageMath / SymPy：通用 CAS / 数学库，覆盖远大于 f2toy。

`f2toy` 的差异仍然是：**无第三方运行依赖、有限数学 toy 集合、每个结论可复算、
带 Lean 核心与边界声明**。不应在性能上假装和 `galois`/Sage 竞争；更适合做
“可读、可跑、可验证的数学玩具箱”。

## 5. 我们的公开反馈（检索时）

- B站视频 BV16pUozeE8x：公开可见；约 3 播放、2 点赞、2 投币、1 收藏，
  **0 评论、0 弹幕**。
- GitHub `l9i98672/f2toy`：0 stars、0 forks、0 open issues；GitHub 搜索 `f2toy`
  只有本项目仓库。
- PyPI/下载量此前记录：发布后短期有峰值，但没有评论/issue 反馈。

结论：现阶段最值得做的不是继续寻找更多“同类视频”或推广话术，而是先把
官方 Dec 14 新论文的关键定理读进来，同时把现有 Lean 结果与新资料对照。

## 6. 建议的下一步

1. **研究侧**：读 Dec 14 官方论文 Theorem 1.3 及第 4/7 节，判断它是否改写
   `higher-cost` 的 Theorem 16.4/16.7 路线；把新结论列入 `DIRECTIONS.md`。
2. **形式化侧**：已借 `PLDR-LLM-Tensor-Geometry` 的 theorem ↔ Lean 映射思路
   建立 `STATEMENT_MAP.md`、`statement_map.json` 和 `verify_statement_map.py`；
   后续可增加 source page / label 的自动对照。
3. **产品侧**：在 f2toy 文档中加一页“相关阅读/同类工具”，把 galois、pyadic、
   中文 ATG 读本和 OmniCAS 作为外部参考；避免把未审计的社区主张写进结论。
4. **传播侧**：B站目前没有评论；先考虑在视频简介/置顶评论里放一个具体问题
   （例如“你们最想看哪个玩具的下一期？”），再决定是否做第二期。
