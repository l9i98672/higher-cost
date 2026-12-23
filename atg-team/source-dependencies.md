# ATG 核心条目：精确陈述、直接依赖与形式化范围

- 任务板：`task-38`（owner：`atg-source-graph`）
- 日期：2026-12-21
- 一手材料：`tmp/atg/paper.pdf`（OpenAI，*Arithmetic tensor geometry*，104 页；封面 2026-12-09，README 标为 2026-12-11 edition）、`tmp/atg/paper.txt`，以及既有笔记 `higher-cost/ATG_SOURCE_NOTES.md`。
- 核对方式：用 `pypdf 6.21.4` 逐页抽取 PDF 并核对页码。下文页码均为 **PDF 页码 = 印刷页码**（PDF 第 1 页就是印刷第 1 页）。括号里的 `paper.txt` 行号只用于定位。
- 证据等级：**文献摘录 + 依赖整理 + 范围建议**。本文件没有做任何 Lean 形式化，也没有证明、或声称证明下文任何定理。凡写“证明中使用”，指原文证明段落里**显式点名调用**的结果；未逐行审计 40 余页的压缩归纳，故依赖表对深层证明只追到论文自己点名的入口。

---

## 0. 全局记号与总览

### 0.1 论文约定（p.2、p.8、p.75–76）

| 记号 | 含义 | 页码 |
|---|---|---|
| $S$ | 欧氏平面中的非空有限点集；张量在每个点有一个有限维向量空间和**指定基** | p.2 |
| tensor restriction | 在每个点分别施加线性映射；同一点的因子先合并 | p.2 |
| 直和 / 直和副本 | 直和在每个点使用不相交的块；张量积也按同一点分组 | p.2（亦见 p.8） |
| $\Delta(I)$ | $I\subseteq S$ 的凸包半周长；两点时是距离，单点时是 0 | p.2 |
| $D_I(d)$ | $\sum_{j=1}^{d}\bigotimes_{x\in I} e_j$，其余点取单位因子；“记录一个共享指标” | p.2 |
| wire | $\lvert I\rvert=2$ 的 $D_I(d)$ | p.2 |
| $Y$、$w(Y)$ | 共享指标乘积 $Y=\bigotimes_\nu D_{I_\nu}(d_\nu)$，$w(Y)=\sum_\nu \Delta(I_\nu)\log d_\nu$；$\log$ 以 2 为底 | p.2 |
| 谱点 $\varphi$ | restriction-单调的 semiring homomorphism 到 $\mathbb R_{\ge0}$，保 0 和 1；非零张量满足 $1\le\varphi(T)\le R_{\mathbb F}(T)$ | p.8（§3.1） |
| 谱泛函 $H$ | 尺度 $a>0$ 时 $H=a\log_2\varphi$；尺度 0 时在非零张量上为 0；规定 $H(0)=-\infty$；$\delta(S)=H(D_S(2))$，$d(x,y)=\delta(\{x,y\})$ | p.8（§3.2） |
| $\mathcal P=\mathcal P_2$ | 全平面上所有这类相容复谱系统 $H$ 的逐点上确界 | p.3 |
| $\mathrm{poly}$ | 在 §16 中：关于 $J\to\infty$ 的多项式量，常数与指数可依赖固定数据；超多项式量支配 $J$ 的每个固定幂；精度参数 $P$ 超多项式且 $\log P\le\mathrm{poly}$ | p.75 |

### 0.2 依赖总图

```text
（p.2 张量/Δ/D_I/w；p.8 谱点 φ、H、尺度；p.10 Thm 4.2 平坦对角线律）
        │
        ├──► Definition 5.1 (p.12)   X ⪯_M Y
        │        │
        │        ├─► Lemma 5.2 (pp.12–13)  半环预序、限制/分组/平凡点、展平秩单调
        │        ├─► “modular spectral point” (p.13) 与 Lemma 5.3 (p.13) 谱比较
        │        ├─► Lemma 5.4 (p.14)  偶基数 ⇒ 二进比较
        │        └─► Lemma 5.5、Lemma 5.6、Prop 5.7、Theorem 5.8 (pp.14–16)
        │                         │
        │                         ▼
        │              Theorem 8.1 (p.27) 与 (8.1) (p.33)
        │                         │
        │                         ▼
        └──► Theorem 1.1 (pp.2–3)  存在 H；二误差界 (1.1)
                         │
                         ├──► Corollary 1.2 (p.3)
                         └──► Definition 16.1 (p.76)  多项式证书（使用 P 与 (1.1)）
                                  │
                                  ├──► Lemma 16.2 (p.77)  模障碍（使用 (1.1)、(16.2)）
                                  │            │
                    Lemma 16.3 (p.78) ─────────┤
                    (16.4) size (p.78) ────────┤
                                               ├──► Theorem 16.4 (p.79)  阿基米德位转移
                                               └──► Theorem 16.7 (pp.82–83)  有限素位转移
                                                             ▲
                                      Lemma 16.6 (p.82)；参数空间 (16.8) (pp.81–82)
```

**文字版要点：**

1. **Theorem 1.1 的证明入口**：Theorem 5.8（p.16；由 Sections 9–15，pp.34–74 证明）、Proposition 3.1（p.8）、Theorem 4.2（p.10）、Theorem 8.1 给出的估计 (8.1)（Theorem 8.1 在 p.27，证明 pp.27–33，(8.1) 在 p.33）。这是全文最重的一条链。
2. **Definition 5.1** 是纯线性代数 + 二进有理数的渐近定义；本身不出现 $\Delta$、$w$、谱泛函或平面几何。
3. **Definition 16.1** 依赖 $P=\mathcal P_2$ 与 (1.1)；第 16 节用它可以定义“单项证书低于目标值 $g$”的 gap。
4. **Theorem 16.4** 证明直接使用 Lemma 16.2、Lemma 16.3、Definition 16.1、(16.1)/(16.2) 与 size (16.4)；Theorem 1.1 通过 Lemma 16.2 的 (1.1) 进入。
5. **Theorem 16.7** 与 16.4 平行，但把“其它阿基米德位的证书”换成“固定素数上方有限位的局部多项式逼近 + 复嵌入上正测度子集内的证书”，因此额外直接使用 Lemma 16.6 与参数空间 (16.8)（pp.81–82）。

### 0.3 一页速查

| 条目 | 页码 | 类型 | 一句话 | 直接上游（正文内） | 直接下游 |
|---|---:|---|---|---|---|
| Definition 5.1 | p.12 | 定义 | $X\preceq_MY$：张量幂渐近地由 $2^{\varepsilon n}$ 个 $Y^{\otimes n}$ 的直和副本经 restriction 逼近，带 $2^{cn}$ 整除误差与小绝对误差，映射高度 $O(n)$ | p.2 张量与 restriction；p.12 dyadic height | Lemma 5.2–5.4、“modular spectral point”、→ Theorem 5.8 → Theorem 8.1 → Theorem 1.1 |
| Definition 16.1 | p.76 | 定义 | 多项式证书：$V=\Phi(z)$，$\Phi$ 整系数，且所有复赋值 $z'$ 都满足 $\mathcal P(\Phi(z'))\le u$，有统一 poly 大小界 | p.3 $P$、(1.1)；pp.75–76 约定；(16.1)、(16.2) | Lemma 16.2；Thm 16.4、16.7（以及 §17 的证书构造） |
| Theorem 1.1 | pp.2–3 | 定理 | 存在相容 ordinary 谱泛函 $H$；$H(D_I(d))=\Delta(I)\log d$；对共享指标乘积 $H(Y)=w(Y)$；分解 $Y=Z+G+L$ 满足二误差估计 (1.1) | p.2 定义；p.8 谱点/尺度；Thm 5.8 (p.16)、Prop 3.1 (p.8)、Thm 4.2 (p.10)、Thm 8.1/(8.1) (p.27/33) | Cor 1.2；Def 16.1；Lemma 16.2 → Thm 16.4、16.7 |
| Theorem 16.4 | p.79 | 定理 | 排除一类 $K$ 上张量序列：所有嵌入有 $w+1$ 证书、special embedding 处逼近 $X$，且其它阿基米德位（总权重 $\rho>0$）能以 $w-g$ 证书逼近，满足 $\rho Q\ge H/g^4$；另有同余变体 | Def 16.1；Lemma 16.2；Lemma 16.3；(16.4)；Theorem 1.1（经 Lemma 16.2） | Theorem 16.5、Corollary 16.9（变体/推论） |
| Theorem 16.7 | pp.82–83 | 定理 | 排除一类 $K$ 上张量序列：special embedding 处逼近 $X$，固定素数上方总权重 $\ge1/\mathrm{poly}$ 的位集 $\Sigma$ 上有局部多项式逼近 $F_v(\theta_v)$，且每个复嵌入的 polydisc 中至少一半测度子集上所有 sheet 都有 $w-g$ 证书逼近 | Def 16.1；Lemma 16.2；Lemma 16.3；Lemma 16.6；参数空间 (16.8) (pp.81–82)；Theorem 1.1（经 Lemma 16.2） | Corollary 16.8、Corollary 16.9 |

---

## 1. 精确陈述与逐条依赖

### 1.1 Theorem 1.1（Planar spectral functionals and the two-error bound，pp.2–3）

**原文位置**：陈述 pp.2–3；证明 p.74（`paper.txt` L92–120，L3651–3658）。

**精确陈述（清理后的引文式重排，公式按 PDF 读取）：**

> 存在定义在欧氏平面非空有限点集 $S$ 上复张量上的、相容的 ordinary spectral functionals $H$，满足
> $$H(D_I(d))=\Delta(I)\log d\qquad(\varnothing\ne I\subseteq S).$$
> 当 $\Delta(S)>0$ 时，$S$ 上的泛函形如 $\Delta(S)\log\varphi_S$。非负函数 $\varphi_S$ 在非零简单张量上等于 1、在零张量上等于 0；它对 tensor restrictions 单调，对 tensor products 乘性，在每个点使用独立块的 direct sums 上可加。添加或删除平凡因子保持 $H$。因此，对正直径的 $I\subseteq S$ 与 $I$ 上的 $V$，
> $$\varphi_S(V\otimes 1_{S\setminus I})=\varphi_I(V)^{\Delta(I)/\Delta(S)}.$$
> 记 $P=P_2$ 为全平面上所有这类复系统的逐点上确界。
>
> 令 $Y$ 是 $S$ 的非空子集上的共享指标乘积。取对数之前由乘性，每个这样的 $H$ 在给定点处都有相同值 $H(Y)=w(Y)$。一个分解 $Y=Z+G+L$，其中逐项 $Z\in 2^{-b}\mathbb Z$、$G\in 2^{q}\mathbb Z$，$b\ge0$、$q\ge1$ 为整数，在 $\alpha+\beta<1$ 时满足
> $$(1-\alpha-\beta)\bigl(P(Y)-P(Z)\bigr)\le(\alpha+\beta)\operatorname{diam}(S)\log D_Y+\Delta(S)\log 3. \tag{1.1}$$
> 这里 $D_Y$ 数的是 $Y$ 的全部项（包括零），
> $$\alpha=\log\!\left(1+\frac{3\|L\|_F}{\|Y\|_F}\right),\qquad \beta=\frac{b}{b+q}.$$
> 特别地 $L=Y-Z-G$ 的项属于 $2^{-b}\mathbb Z$。
>
> （原文紧随的说明）整数 $b$ 界定分母位数，$q$ 数同余位数。$G$ 的范数可以任意大，小的 $L$ 不必满足同余。Theorem 8.1 在任意有限欧氏维数中分别界定两个误差的贡献；特别地它给出取渐近极限之前“整数逼近模 2 且无范数误差”时的下界 $w(Y)$。

**陈述中直接出现的前置定义/对象：**

| 对象 | 位置 | 说明 |
|---|---|---|
| $S$、指定基、tensor restriction、直和/张量积分组 | p.2 | restriction 在每个点分别施加线性映射；同一点因子合并；直和在每点用不相交块 |
| $\Delta(I)$、$D_I(d)$、wire、$Y=\bigotimes_\nu D_{I_\nu}(d_\nu)$、$w(Y)$ | p.2 | 二进制对数；shared index 的几何代价 |
| spectral point $\varphi$ | p.8（§3.1） | restriction-单调的 semiring homomorphism 到 $\mathbb R_{\ge0}$，保 0 和 1；非零张量 $1\le\varphi(T)\le R_{\mathbb F}(T)$ |
| 谱尺度 $H=a\log_2\varphi$、$\delta(S)$、$d(x,y)$ | p.8（§3.2） | $H(0)=-\infty$；$a=0$ 在非零张量上为 0 |
| compatible systems on the whole plane | pp.2–3 | 论文的说明是引用性的：来自 [32, Theorems 1.1 and 5.3] 的“compatible systems”；论文没有在本篇给“相容”一个独立编号定义，定理陈述本身列出了所要求的性质 |
| $P=P_2$ 为上确界 | p.3 | $\mathcal P$ 是定理 1.1 结论的一部分（存在 $H$ 后才谈上确界） |

**原文证明中显式调用的结果：**

1. **Theorem 5.8**（Euclidean flats for modular comparison，p.16；由 Sections 9–15，pp.34–74 证明）：“Theorem 5.8 gives a modular spectral plane.”
2. **Proposition 3.1**（Spectral comparison and scalar extension，p.8）：把有理求值延拓到复张量。
3. **Theorem 4.2**（Flat diagonal law，p.10）：$\delta(V)=\Delta(V)=W(V)$（高斯宽度）；用于“每个这样的系统在 $Y$ 上取值 $w(Y)$”以及归一化。
4. **Theorem 8.1 / 式 (8.1)**（p.27 / p.33）：取 $k=2$、$\mathbb F=\mathbb C$ 得 (1.1)。Theorem 8.1 的假设是“存在 modular spectral $k$-flat”。
5. 外部背景：兼容系统与渐近谱的框架引用 [32]（OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*）Theorems 1.1/5.3，以及 Strassen [40]；这些不是本论文内部编号结果。

**直接下游：**

- **Corollary 1.2**（Lower bound per copy，p.3）：把 (1.1) 除以 $n$，得 $\liminf_n P(Z_n)/n\ge w(Y)$；若 $Z_n$ 是 $2^{o(n)}$ 个 wire 乘积的 restriction 之和，则某个乘积的 weighted wire length 至少 $nw(Y)-o(n)$。
- **Definition 16.1**（p.76）：其格式说明使用 (1.1) 的“格式界损失 $O(1)$”与 $P$。
- **Lemma 16.2**（p.77）：用 (1.1) 对 $Y=X^{\otimes t}$ 得下界 $P(Z_0)\ge tw-O(1)$。
- 经 Lemma 16.2 进入 **Theorem 16.4** 与 **Theorem 16.7**。

**形式化备注**：即使只想**陈述** Theorem 1.1，也必须先有“相容谱系统”的精确谓词以及全平面上确界 $P$；若想**证明**它，代价是 Part I–III：谱点理论、ultralimit/CAT(0) 工具、modular spectral flats（Theorem 5.8，40 余页的压缩与路由归纳）以及 Theorem 8.1。详见 §3、§4。

---

### 1.2 Definition 5.1（Asymptotic comparison over the dyadic rationals，p.12）

**原文位置**：p.12（`paper.txt` L555–571）。紧邻其上的 **dyadic height** 定义也在 p.12。

**原文的 height 定义（先于 Definition 5.1）：**

> 一个 dyadic number 的 **height 至多为 $h$**，如果它在最简形式下的分母与它的绝对值都不超过 $2^h$。这个界也包含整数映射项可能的量值。该定义中的映射有关于被检验的幂次线性的 height 界。

**精确陈述：**

> 对同一组**至少两个点**上、在指定基下具有 dyadic entries 的张量 $X,Y$，记 $X\preceq_MY$，如果对每个 $\varepsilon>0$ 与每个正整数 $c$，所有充分大的 $n$ 都存在 $Y^{\otimes n}$ 的**至多 $2^{\varepsilon n}$ 个 direct copies** 的一个 restriction $P_n$，使得
> $$X^{\otimes n}=P_n+G_n+L_n,\qquad (G_n)_i\in 2^{cn}\mathbb Z,\qquad \lvert(L_n)_i\rvert\le2^{-cn}.$$
> 这些 restriction maps 具有 dyadic entries，其 height 为 $O_{X,Y,c,\varepsilon}(n)$。
>
> 称 $G_n$ 为 **high error**，$L_n$ 为 **low error**（对应两个二进制幂次截断）。

**逐项拆解（形式化时必须逐字落实的量词与量）：**

1. 定义域：$X,Y$ 是同一组 $S$（$|S|\ge2$）上、在指定基下的 dyadic-entry 张量。原文只要求“同一组至少两个点”，**没有**逐字要求 $X,Y$ 在每个点的局部维数相同；按 p.2“每点分别施加线性映射”的 restriction 含义，局部映射可以是矩形矩阵（这一点直接影响下面的检查器差异）。
2. 量词顺序：$\forall\varepsilon>0,\ \forall c\in\mathbb Z_{>0},\ \exists N\ \forall n\ge N,\ \exists$（副本数 $K_n\le2^{\varepsilon n}$、restriction 映射组、$G_n,L_n$）。
3. $P_n$ 是“$Y^{\otimes n}$ 的 direct copies 的直和”经各点 restriction 后的像；$X^{\otimes n}$ 是同一组点上的 $n$ 次张量幂。
4. 误差逐项分解在**同一个**坐标上允许同时有高误差与低误差；$G_n$ 项为 $2^{cn}$ 的整数倍，$L_n$ 项绝对值 $\le2^{-cn}$。
5. 映射高度：所有 pointwise restriction 矩阵的 dyadic entries 的 height $\le C_{X,Y,c,\varepsilon}\,n$（对大 $n$；常数只依赖固定的 $X,Y,c,\varepsilon$）。

**陈述中直接出现的前置定义：**

| 对象 | 位置 | 说明 |
|---|---|---|
| tensor with specified bases；restriction；直和/副本（每点不相交块） | p.2 | 同一点因子合并；张量积也按点分组 |
| $X^{\otimes n}$、$Y^{\otimes n}$、$lX$（$l$ 个副本的直和） | p.8（§3.1） | 论文记号 $lX=D_I(l)\otimes X$（对同格式） |
| dyadic number 与 height | p.12 | 分母（最简）和绝对值都 $\le2^h$；对映射逐项取最大 height |

**证明依赖**：无（这是定义）。

**直接下游（原文显式提到或使用）：**

- **Lemma 5.2**（pp.12–13）：$\preceq_M$ 在有理张量（模互相 restriction）上是半环预序；包含有理 restriction；保持点的分组与添加平凡点；对每个二分展平的秩单调。证明使用展平秩、行列式、$2$-进赋值、有限多个点的张量积与直和幂的逐字块展开。
- **“modular spectral point”**（p.13，未编号）：也是关于 $\preceq_M$ 单调的 $\mathbb Q$ 上 spectral point；modular spectrum 是 ordinary spectrum 的闭子集并包含所有二分展平秩。
- **Lemma 5.3**（Spectral comparison，p.13）：对同一组至少两点上的有理张量，$X\preceq_MY\iff$ 对每个 modular spectral point $\varphi$ 有 $\varphi(X)\le\varphi(Y)$。证明引用 Wigderson–Zuiddam 的渐近谱定理 [44, Definitions 2.4, 3.1, Theorem 3.22]。
- **Lemma 5.4**（Even radices，p.14）：固定偶数基数 $D\ge2$ 的类似比较 $\preceq_D$ 蕴含 $\preceq_M$；故 modular spectral point 同时单调于所有这类比较。
- Lemma 5.5、Lemma 5.6、Proposition 5.7（pp.14–15）→ **Theorem 5.8**（p.16）→ **Theorem 8.1**（p.27）→ **Theorem 1.1**（pp.2–3）。

**与现有 Python 有限检查器的差异（只记录，不改动任何文件）：**

- `atg_compare.py` / `atg_tensor.py` 的 `check_witness` 要求 `X.shape == Y.shape`（并实现 $n$ 固定时的有限条件、`copies` 取正整数）。Definition 5.1 原文只说“同一组至少两个点”，按 p.2 restriction 的一般含义，各点局部映射可取矩形、源/靶维数可不同。因此当前检查器是“同格式”有限子情形；若 Lean 定义按原文做，应允许各点源/靶维数不同，只需同一点集。
- 原文“至多 $2^{\varepsilon n}$ 个 copies”允许 0 个副本；检查器要求 `copies >= 1`。由于零映射（所有局部映射取 0）的 height 为 0，1 个副本经零映射得到的 $P_n=0$ 与 0 个副本等价，所以要求正副本数不改变关系 $\preceq_M$；但 Lean 定义里最好明确副本数取值约定。
- 检查器目前接收 `height_constant` 并对每个给定 $n$ 检查 `height ≤ height_constant * n`；渐近定义还要求“存在只依赖固定数据的常数，使得对所有充分大的 $n$ 都有见证”。这一步不是检查器能判定的。

---

### 1.3 Definition 16.1（Polynomial certificate，p.76）

**原文位置**：p.76（`paper.txt` L3760–3772）；紧邻的区间约定在 pp.75–76，定理前的“uniform value bounds”在 p.76。

**精确陈述：**

> $V$ 的 **bound 为 $u$ 的多项式证书**由以下两样组成：一个 $\mathbb Z$ 上的多项式张量 $\Phi$，以及它的参数的一个赋值 $z$，使得
> $$V=\Phi(z),\qquad \mathcal P(\Phi(z'))\le u\quad\text{对所有复赋值 }z'.$$
> $\Phi$ 的各 entry 的总次数，以及 $1+$ 各 entry 系数 $\ell_1$ 范数的对数，都被 $\mathrm{poly}$ 界住。给定赋值 $z$ 的每个参数满足 $\log^+\lvert z_i\rvert\le2^{\mathrm{poly}}$。这些大小界在同一次应用的所有证书上一致；对参数大小的界只关乎给定的赋值 $z$。

**定义之前的“uniform value bounds”（p.76，直接决定定义 16.1 的上下文）：**

> 在整个转移论证中，令 $X$ 是共享标签的非空乘积，$S$ 是它们支撑的并。假设 $1\le\Delta(S)\le3$，记几何泛函在该乘积上的值为 $w=\mathcal P(X)$。写 $D_Y$ 为张量 $Y$ 的 entries 数（含零）。要求 $\log D_X\le\mathrm{poly}$。

**定义之后紧邻的说明（pp.76–77，影响证书的用法）：**

- 对由 wires 与 tensor restrictions 搭成的网络，可以取各指定点处线性映射的 entries 作为参数；每个赋值处该张量的全平面上确界由 weighted wire length $\sum_e\ell_e\log d_e$ 界住（wire $e$ 长 $\ell_e$、维数 $d_e$）。作为证书还要检查次数、系数范数、指定赋值 entries 的界。
- “(1.1) 的格式界在误差可忽略时仍允许 $O(1)$ 的损失。若一个因子的证书界低于目标几何泛函值 $g$，张量幂的界相加给出 gap $tg$。”

**陈述中直接出现的前置对象：**

| 对象 | 位置 | 说明 |
|---|---|---|
| $\mathcal P=\mathcal P_2$（全平面 complex systems 的上确界） | p.3（Theorem 1.1）与 pp.75–76 | 需要先有谱泛函系统（或把 $\mathcal P$ 作为接口参数抽象化） |
| 整系数多项式张量 $\Phi$、参数赋值、所有复赋值 $z'$ | p.76 | 张量格式固定；$\Phi$ 的 entries 属于 $\mathbb Z[\text{parameters}]$ |
| $\mathrm{poly}$、$\log^+$、$\log D_X\le\mathrm{poly}$、$1\le\Delta(S)\le3$ | pp.75–76 | 第 16 节全程约定 |
| 共享标签乘积的取值与和法则 (16.1)、(16.2) | p.75–76 | (16.1) $\mathcal P(\bigotimes_jD_{R_j}(d_j))=\sum_j\Delta(R_j)\log d_j$；(16.2) 同格式和的上界 |
| (1.1) 的“format bound”与 gap 论证 | p.77（引用 p.3） | 证书与 $w-g$ 的比较方式 |

**证明依赖**：无（定义）。

**直接下游：**

- **Lemma 16.2**（Modular obstruction，p.77）：反设存在某类分解 (16.3)，其中 $Z=\sum_j c_j\bigotimes_{i=1}^tV_{ji}$，每个 $V_{ji}$ 的证书界之和 $\le t(w-g/2)$；证明用 (1.1) 的下界与 (16.2) 的上界矛盾。
- **Theorem 16.4**（p.79）：条件 (i) 与 (iii) 直接说各类张量有界为 $w+1$ / $w-g$ 的证书。
- **Theorem 16.7**（pp.82–83）：条件 (iii) 在复嵌入上使用证书界 $w-g$；证明中“证书界不依赖 $B$”正是引用 Definition 16.1 的一致性。
- §17（pp.85 起）构造电路产生的多项式证书，用于把转移定理应用到具体逼近。

---

### 1.4 Theorem 16.4（Archimedean transfer，p.79）

**原文位置**：陈述 p.79（`paper.txt` L3910–3921）；证明 pp.79–81。前置的 §16.1–16.2 约定在 pp.75–79。

**精确陈述：**

> 设 $X,w,P,K$ 如 Sections 16.1 与 16.2，令 $1/\mathrm{poly}\le g=o(1)$ 且 $P\le H\le2^{\mathrm{poly}}$。不存在满足以下全部条件的、格式为 $X$、大小至多 $H$ 的 $K$ 上张量序列 $T$：
>
> (i) 对每个嵌入 $\sigma:K\hookrightarrow\mathbb C$，张量 $\sigma(T)$ 有界为 $w+1$ 的证书。
>
> (ii) 在一个称为 special embedding 的嵌入 $\iota$ 处，
> $$\|\iota(T)-X\|_F\le2^{-P^{1/5}}.$$
>
> (iii) 在除 $\iota$ 所在位之外、总权重 $\rho>0$ 的阿基米德位，$T$ 可被有界为 $w-g$ 的证书的张量逼近到 $Q$ bits，其中
> $$Q\le2^{\mathrm{poly}},\qquad \rho Q\ge\frac{H}{g^4}. \tag{16.5}$$
>
> 若把 (ii) 换成下述条件，结论同样成立：存在 $H_0$ 满足 $P\le H_0\le H$ 与一个整数张量 $Y$，$\;Y$ 有界为 $w+1$ 的证书，且对 $q=\lfloor P^{1/10}\rfloor$，
> $$Y\equiv X\pmod{2^q},\qquad \|Y\|_F\le2^{H_0},\qquad \|\iota(T)-Y\|_F\le2^{-H_0/g^4}.$$

**读法说明（均取自原文/证明）：**

- “大小至多 $H$”用 (16.4)（p.78）的 $\mathrm{size}(A)$：$\max_{v\mid\infty}h_v(A)+\sum_{v\nmid\infty}d_vh_v(A)$；$h_v(A)=\log\max(1,\max_a|a|_v)$。
- “逼近到 $Q$ bits”：证明 p.80 写 $\sigma(T)=V+E$ 时用 $\|E\|_F\le2^{-Q}$。
- “总权重 $\rho$”：位权 $d_v=[K_v:\mathbb Q_{v_0}]/r$（p.78）；$\rho$ 是所选阿基米德位的权重和。
- 条件 (i) 对所有（包括复共轭）嵌入都有证书界 $w+1$；证明中用到同一整系数证书在共轭参数处也可用。
- 数域可随 $J$ 变化；约定 $\log r,\ \log|\operatorname{disc}K|^{1/r}\le\mathrm{poly}$（p.78）。

**陈述中直接出现的前置对象：**

| 对象 | 位置 | 说明 |
|---|---|---|
| $X$ 为非空共享标签乘积，$S$ 为其支撑之并，$1\le\Delta(S)\le3$，$w=\mathcal P(X)$，$\log D_X\le\mathrm{poly}$ | p.76 | uniform value bounds |
| 数域 $K$、$r=[K:\mathbb Q]$、嵌入 $\sigma$、special embedding $\iota$、位权 $d_v$、$h_v$、$\mathrm{size}$ | p.78（§16.2） | $\log r,\log|\operatorname{disc}K|^{1/r}\le\mathrm{poly}$ |
| 多项式证书（界 $w+1$、$w-g$） | p.76（Definition 16.1） | 条件 (i)、(iii) 与同余变体的 $Y$ 都使用 |
| $P\le H\le2^{\mathrm{poly}}$、$1/\mathrm{poly}\le g=o(1)$ | p.79 | 精度、大小、gap 的标度 |

**原文证明中显式调用的结果：**

1. **Lemma 16.2**（Modular obstruction，p.77；证明 pp.77–78）：最终矛盾由它给出（$X^{\otimes t}=Z+G+L$，$G\in2^q\mathbb Z$，$\|L\|_F=J^{-\omega(1)}$，且 $Z$ 的项数与证书界符合 (16.3)）。
2. **Lemma 16.3**（Covering，p.78）：选择 trace multiplier $\xi\in K$，在各位置 prescribe 球。证明中具体取有限位 $\xi\in2^q\times$ 联合分母理想、selected 位 $|\xi|_v\le2^{g^2tQ/3}$、其它阿基米德位半径 $2^{-4tH}$（special place 球心 $1/e_\iota$，其中 $e_\iota=[K_\iota:\mathbb R]\in\{1,2\}$）。
3. **Theorem 1.1 / 式 (1.1)**：通过 Lemma 16.2 进入（Lemma 16.2 的证明 p.78 显式使用 (1.1)）。
4. **共享标签乘积的取值 (16.1) 与和法则 (16.2)**（pp.75–76）：用于界住 $Z$ 的 $\mathcal P$ 值、最终套用 Lemma 16.2。
5. **大小函数 (16.4) 与多项式求值大小估计**（p.78）：用于 $U$、$\xi U$、截断项的大小界。
6. 证明中的具体工具（不是独立编号引理）：两个截断（$k=\lfloor g^2t\rfloor$；congruence 情形 $U=\sum_{j=0}^{k}[z^j](T+z(Y-T))^{\otimes t}$，式 (16.6) p.80）、单项式截断与 Frobenius 范数估计、域迹 $\operatorname{Tr}_{K/\mathbb Q}$ 与整性、复嵌入上共轭证书。

**直接下游**：Theorem 16.5（Archimedean transfer for one flattening，p.81，把 $\mathcal P$ 换成某一 cut 的对数秩并以 Theorem 2.1 替代平坦定理）；Corollary 16.9（p.85，线版本，与 Theorem 16.7 共用）。

---

### 1.5 Theorem 16.7（Transfer through a finite prime，pp.82–83）

**原文位置**：陈述 pp.82–83（`paper.txt` L4062–4079）；证明 pp.83–85；参数空间与 Lemma 16.6 在 pp.81–82。

**精确陈述：**

> 采用 Sections 16.1、16.2 的约定和上面的固定参数空间。令 $K\supseteq K_0$，$1/\mathrm{poly}\le g=o(1)$，并设 $P\le H\le P\,\mathrm{poly}$、$Q/P$ 超多项式、$\log Q\le\mathrm{poly}$。不存在具有下述性质的、格式为 $X$ 的 $K$ 上张量序列 $T$：
>
> (i) $T$ 的大小至多 $H$，且在某 special embedding $\iota$ 处
> $$\|\iota(T)-X\|_F\le2^{-P^{1/5}}.$$
>
> (ii) 存在由 $K$ 中位于 $K_0$ 的所选 $p$-adic 位上方的位构成的集合 $\Sigma$，其总权重至少 $1/\mathrm{poly}$。对每个 $v\in\Sigma$，通过相容局部嵌入取固定点在 $K_v$ 中的一个实现 $\theta_v$。有 $h_v(T)\le H$ 且
> $$\|T-F_v(\theta_v)\|_v\le2^{-Q},$$
> 其中 $F_v$ 是原始坐标中的 $K$ 上多项式张量，次数至多 $P$，联合系数大小至多 $Q\,\mathrm{poly}$。
>
> (iii) 对任意大的固定 $C$ 与所有充分大的、依赖于 $C$ 的 $J$，以下对每个 $v\in\Sigma$ 和每个嵌入 $\sigma:K\hookrightarrow\mathbb C$ 成立：在对应的 polydisc 中存在一个至少占基础测度一半的可测子集，使得在该子集上方的每一个 sheet 上，$\sigma(F_v)$ 可以被有界为 $w-g$ 的证书的张量逼近到 $QJ^C$ bits。该子集可以依赖于 $C$，而多项式 $F_v$、gap $g$ 与所有证书界不依赖于 $C$。

**读法说明：**

- 关于 $P\le H\le P\,\mathrm{poly}$：PDF 抽出的这一行字面为 “`P≤H≤P poly, Q/P superpolynomial, logQ≤ poly.`”，其中 “poly” 与 $P$ 同字号（没有上标字号）。此处按全文的 $\mathrm{poly}$ 约定读作 $P$ 乘一个关于 $J$ 的多项式量，与条件 (ii) 里的 “joint coefficient size at most Q poly” 同型。若需回到 LaTeX 源确认是否排版掉了上标，请核对源文件。
- “逼近到 $QJ^C$ bits”：误差界 $2^{-QJ^C}$（见证明 p.84–85 的 telescoping 误差估计目标 $J^{-\omega(1)}$）。
- “基础测度”：每个 $K_0$ 的复嵌入固定 $a$-空间中的闭 polydisc 及 normalized Lebesgue measure；“sheet” 是 $F(a,b)$ 在 $a$ 上的 $\deg_bF$ 个不同根（pp.81–82）。
- $\Sigma$ 的总权重用 p.78 的 $d_v$；条件 (ii) 的范数 $\|\cdot\|_v$ 在有限位取 entries 绝对值的最大值（p.75）。

**陈述中直接出现的参数空间/前置对象（pp.81–82）：**

| 对象 | 位置 | 说明 |
|---|---|---|
| 固定素数 $p$；带选定 $p$-adic 嵌入的 $K_0$；$K_0$ 上几何整的仿射簇；固定仿射坐标；generic point $\theta$ 取值于 $\mathbb Q_p$ 的固定有限扩张 | p.81 | generic = 在坐标环上的取值映射是单射 |
| 稠密开集上的 chart (16.8)：$F(a,b)=0,\ d(a)\ne0$ | p.82 | $a$ 为独立坐标元组，$d\ne0$；$F$ 关于 $b$ 首一，其在 $b$ 中的判别式在 $d\ne0$ 上可逆；原坐标成为 $a,b,1/d(a)$ 的固定多项式 |
| 每个 $K_0$ 复嵌入对应的闭 polydisc（$a$-空间，正半径，$d$ 不为零）与 normalized Lebesgue measure；$a$ 上方的 sheets：$F(a,b)$ 的不同根 | p.82 | 零维时底空间是一点、质量 1 |
| 固定点 $\theta$ 与各 $v$ 的相容局部嵌入/实现 $\theta_v$ | pp.81–83 | $\theta$ 取值在固定的有限扩张里；$F_v$、$F$ 与 chart 关系 |
| 多项式张量 $F_v$（随位与 $J$ 变）；local-to-global 逼近与复评估插值 | pp.81–83 | 见 (16.11)–(16.12)（p.83） |
| 证书界 $w-g$、Definition 16.1 | p.76 | 条件 (iii) 的证书 |
| $1\le\Delta(S)\le3$、$w=\mathcal P(X)$、$h_v$、$d_v$、$1/\mathrm{poly}$ 等 | pp.76–78 | 第 16 节统一约定 |

**原文证明中显式调用的结果：**

1. **Lemma 16.2**（p.77）：结尾由它得矛盾；证明中最后指出证书界不依赖 $B$，符合 Lemma 16.2 的假设。
2. **Lemma 16.3**（p.78）：选择倍乘元 $\xi\in K$；证明 p.83 取所有阿基米德位半径 $2^{-4tH}$（special place 目标 $1/e_\iota$）、$\Sigma$ 内 $|\xi|_v\le2^{Q/3}$、$\Sigma$ 外有限位 $\xi\in m\times$ 联合分母理想，其中 $m=2^q$。
3. **Lemma 16.6**（Interpolation on a set of positive measure，p.82）：在条件 (iii) 的至少一半测度子集上取点，对 $a$ 的多项式做 Lagrange 插值恢复系数（p.84）。
4. **式 (16.2) 的和法则**（p.76）：控制 trace 修正项 $\sum_{v\in\Sigma}\operatorname{Tr}_{K/\mathbb Q}(M_v)$ 的 $\mathcal P$ 上界。
5. **Chart (16.8)、参数空间与 sheets**（pp.81–82）：在局部点 $\theta_v$ 展开 $F_v^{\otimes t}$（clear denominators、reduce powers of $b$ modulo $F$ 得 (16.11)），再用所有 sheet 的复求值恢复系数 $\sigma(c_\mu)$。
6. **Definition 16.1**（p.76）：条件 (iii) 的证书界与参数/次数界，用于最终把修正项写成 Lemma 16.2 的 $Z$。
7. 证明内部的具体估计：$t=\lceil J^B\rceil$、$q=\lfloor P^{1/10}\rfloor$、$m=2^q$、$U=T^{\otimes t}$；$\|\xi U-\xi F_v(\theta_v)^{\otimes t}\|_v\le2^{-q}\le|m|_v$（局部不等式，p.83）；系数张量 $c_\mu$ 的联合大小界 (16.12)；$C$ 取得足够大以吸收 telescoping 误差。

**直接下游**：Corollary 16.8（Finite-place transfer for one flattening，p.85，用 Theorem 2.1 替代平坦定理）；Corollary 16.9（p.85，与 Theorem 16.4 共用的线版本）。

---

## 2. 形式化前置对象总表

“难度”是对照当前 `higher-cost/lean` 的现状（有限闭包、单调算子、博弈/不动点、有限域与证书等离散有限层）作的工程判断，不是定理层面的断言。

| # | 前置对象 | 首次出现 | 形式化需要什么 | 难度 |
|---|---|---|---|---|
| F1 | 有限位点集与张量格式 | p.2 | `S : Type` 有限（`Fintype`），至少 2 点；每点维数 `d : S → ℕ`（正整数）；张量是数组 `(∀ s, Fin (d s) → R)` 上的多重线性映射/坐标函数；指定基意味着坐标表示固定 | 低–中 |
| F2 | tensor restriction / 张量积 / 直和副本 / 张量幂 | p.2、p.8 | 各点局部线性映射的 Kronecker 作用；每点不相交块的直和；$X^{\otimes n}$、$K$ 个副本的直和（每点维数乘 $K$）；在坐标基下写成具体有限和 | 中（在 Lean 里有限维线性映射与 `TensorProduct` 组合需要设计，但纯代数） |
| F3 | dyadic number 与 height | p.12 | $\mathbb Z[1/2]\subset\mathbb Q$（或 `ℚ` + `IsDyadic`）；`height q ≤ h` 等价于 $\exists a\in\mathbb Z, e\le h,\ q=a/2^e$ 且 $|q|\le2^h$；对矩阵/映射取 entries 的 max height | 低 |
| F4 | Definition 5.1 的量词与渐近谓词 | p.12 | `∀ ε>0, ∀ c>0, ∀ᶠ n in atTop, ∃ K ≤ 2^{εn}, ∃ 限制映射组, ∃ G L, ...`；高度界中的常数依赖 $X,Y,c,\varepsilon$，即 `∃ C, ∀ᶠ n, heights ≤ C*n`；固定 $n$ 的见证谓词可判定/可计算；注意允许 $X,Y$ 局部维数不同、以及 0 个副本的约定 | 中（定义本身可控；与 `atg_tensor.check_witness` 的字段对齐是主要工作） |
| F5 | $\Delta(I)$：凸包半周长 / 高斯平均宽度 | p.2、p.7、p.10 | 有限平面点集的凸包半周长；或等价的 $\sqrt{2\pi}\,\mathbb E\max_{x\in I}G\cdot x$。Mathlib 有欧氏几何/凸包基础，但“凸包周长/半周长”及与高斯宽度的等式没有现成一层；至少两点/三点情形可直接用距离/三角形周长 | 中–高（一般定义）；低（2/3 点） |
| F6 | $D_I(d)$、共享指标乘积 $Y$、$w(Y)$ | p.2 | 用指定标准基写出对角张量（跨 $I$ 的同一指标 $j$ 求和）；多个（可重叠）指标的张量积；$w$ 的有限求和 | 低–中 |
| F7 | 谱点 $\varphi$、谱泛函 $H$、尺度、$\delta$、$d$ | p.8（§3.1–3.2） | semiring homomorphism 到 $\mathbb R_{\ge0}$（保 0/1、乘性、加性、restriction 单调）；$H=a\log_2\varphi$ 及 $-\infty$ 约定；$\delta(S)=H(D_S(2))$ | 中–高（要定义“semiring homomorphism”于张量的 restriction-preorder 商上） |
| F8 | compatible systems 与上确界 $\mathcal P$ | pp.2–3、p.75 | 全平面（或所有有限点集）上相容系统族；逐点取上确界；“相容”的精确含义只能从 [32, Theorems 1.1 and 5.3] 与本文 §2–4 的构造补全；可用抽象接口（列出定理结论中的性质）作形式化的参数 | 高 |
| F9 | modular comparison、modular spectral point、modular flats | pp.12–16 | 在 F4 上定义单调的谱点；Lemma 5.2/5.3/5.4 的预序/谱比较；$d$-flat 的存在性（Theorem 5.8） | 极高（Theorem 5.8 证明 40+ 页） |
| F10 | 二误差估计 (1.1) 与 (8.1) | p.3、p.33 | 需 Theorem 8.1（modular approximation of shared labels）与“存在 modular spectral $k$-flat”的假设 | 极高 |
| F11 | 数域及位论接口 | pp.78–79 | 数域 $K/\mathbb Q$、嵌入 $\sigma:K\hookrightarrow\mathbb C$、所有位（阿基米德/非阿基米德）、归一化绝对值、位权 $d_v$、$h_v$、$\mathrm{size}$、判别式 $|\operatorname{disc}K|$、整数环与联合分母理想、域迹 $\operatorname{Tr}_{K/\mathbb Q}$、有限位上的绝对值与整性 | 极高（Mathlib 有数域/赋值一些基础，但整套规范化与估计需大量工作） |
| F12 | 多项式张量、参数赋值、证书 | p.76（Def 16.1） | `MvPolynomial`/`Polynomial` 张量数组；所有复赋值的 $\mathcal P$ 界（对无限赋值集的全称量）；次数、系数 $\ell_1$ 的 poly 界；参数界 $\log^+|z_i|\le2^{\mathrm{poly}}$ | 高（定义依赖 F8；若不构造 $\mathcal P$ 可抽象为参数） |
| F13 | Lemma 16.2 的渐近障碍 | p.77 | $J\to\infty$、poly、$\mathrm{poly}$ 与超多项式、$\omega(1)$ 误差、$t=\lceil J^B\rceil$、$q=\lfloor P^{1/10}\rfloor$ 等多层渐近记号；证书界和求和界 | 高 |
| F14 | Lemma 16.3 的覆盖引理 | p.78 | 各位置球、值群、理想与范数、Minkowski 空间、对偶格、**Banaszczyk 转移定理 [3, (2.2), p.632]**、Minkowski 第一定理/AM-GM | 极高（Banaszczyk 定理本身不在通常 Mathlib 覆盖范围内） |
| F15 | 参数空间与有限素位逼近 | pp.81–82 | 固定 $p$；$K_0$ 上几何整仿射簇、generic point、chart (16.8)、$F$ 首一与判别式可逆；$K_0$ 的每个复嵌入对应的闭 polydisc、normalized Lebesgue measure、sheets、可测子集（至少一半测度）、“每个 sheet”；$p$-adic 位上的多项式逼近与 joint coefficient size | 极高（测度、代数几何图表、局部域同时出现） |
| F16 | Lemma 16.6 测度插值 | p.82 | 正测度可测集上的 Lagrange/多变量插值选点，乘子模的对数界 (16.9)；依赖测度论与复分析 | 高 |
| F17 | 误差/范数约定 | p.75、p.78 | 复 Frobenius 范数、有限位 max 范数、$h_v$、bits 与范数互换的 poly 损失约定 | 低–中 |

**跨层观察（与 `higher-cost` 现有形式化层的关系）**：

- 现有 `higher-cost/lean` 的定理层集中在有限集合/关系/闭包/博弈/不动点与有限域，没有 F7–F12（尤其是谱泛函、数域位论、测度插值）。
- `ATG_SOURCE_NOTES.md` 已正确记录：集合值算子/保并关系矩阵与 ATG 的共享指标乘积只是接口候选，不能把任意集合值算子等同于 ATG 张量，也不能把集合值代价等同于 $w$ 或 $\mathcal P$。本笔记的依赖图进一步说明：哪怕 Definition 5.1 本身，也不涉及 $\mathcal P$、$\Delta$ 或集合值算子——它是**张量幂 + dyadic 误差**的渐近比较。

---

## 3. 一个现实的最小范围建议

### 3.1 结论（本轮最小可交付）

**只形式化 Definition 5.1 的定义层 + 少量展开级的小引理，并把 Theorem 1.1、16.4、16.7 明确列为“未形式化边界”。** 不建议在近期把这三条定理的任何一条的整体证明作为可交付承诺。

**最小范围 M1（建议照此切）：**

1. **Lean 定义层（与 `task-39` 的设计对齐）**
   - 有限位点集 $S$（$|S|\ge2$）、逐点有限维空间/指定基下的张量、张量幂、$K$ 个直和副本、逐点 restriction、high/low error、entrywise 条件、dyadic height、restriction maps 的高度线性界。
   - 渐近谓词 `DyadicCompare X Y`：量词顺序与高度常数依赖严格按 Definition 5.1；允许 $X,Y$ 局部维数不同；明确 0/1 个副本的约定。
   - 固定有限参数 `n, ε, c` 的可判定“见证谓词” `Witness X Y n ε c K maps G L C`，与现有 `atg_compare.py` / `atg_tensor.py` 的字段一一对应（并显式记录：当前 Python 检查器额外要求同格式、正副本数）。
2. **可直接展开验证的小命题（仅这些，且都只是定义层展开，不是论文定理）**
   - 自反性：对任意 dyadic 张量 $X$（同点集至少两点），$X\preceq_MX$（取 $K_n=1$、$P_n=X^{\otimes n}$、单位映射、$G_n=L_n=0$）。
   - 零目标：$0\preceq_MY$（论文 p.13 亦称 “A zero target is trivial”；取零映射即可，height 为 0）。
   - 有限见证 soundness：若给定一个通过 `Witness` 有限检查的数据，则它满足 Definition 5.1 在该 $n$ 处的全部有限条件（纯定义展开）。
   - （可选，纯定义计算）两点、三点小布置的 $\Delta$ 与 $w$：两点单位距离时 $w(D_I(d))=\log d$；单位等边三角形共享一个 $d$ 元指标时 $w=\tfrac32\log d$；正方形四点共享 2-bit 指标 $w=4$。这些是展开定义与初等几何计算（与 `atg_toy.py` 的已有自检对应），**不是** Theorem 1.1 的谱泛函结论。
3. **边界文档与依赖登记**
   - 用本文件 §1–§2 的依赖图，在 `higher-cost` 的研究路线/报告中明确：Theorem 1.1、16.4、16.7 与 Lemma 5.2/5.3、Theorem 5.8、Theorem 8.1 均**未形式化**；任何后续工作不得把它们当作已证事实引用。
   - 不把 `atg_compare.py`/`atg_tensor.py` 的有限通过宣传为 $\preceq_M$ 的判定；不把二维凸包 toy 计算宣传为谱泛函定理。

**为什么这是“现实”的**：

- Definition 5.1 的 Lean 化只需有限维线性代数、$\mathbb Z[1/2]$ 与渐近量词，规模与现有 `higher-cost` 相称；
- Theorem 1.1 的证明需要 Part I–III：Theorem 5.8（p.16，Sections 9–15，pp.34–74）与 Theorem 8.1（p.27，Sections 6–8，pp.18–34）；这些建立在谱点、超极限、CAT(0) 测地空间、张量网络压缩与置换路由等一整套新基础设施上；
- Theorem 16.4/16.7 又在此之上加入数域位论、Banaszczyk 转移定理、测度插值、仿射簇 chart 与 local-global 插值；按现有 Lean 库的状态，这属于长期研究项目，而非本轮可交付。

### 3.2 可选的中期台阶（明确不在 M1 承诺内）

1. **Theorem 2.1（p.6，Rank under a norm error and a divisible error）**：如果团队想要一块“真正的证明型 ATG 小定理”且保持自包含，它是最隔离的候选。陈述只涉及：共享指标乘积 $Y$、分解 $Y=Z+G+E$（$Z\in2^{-b}\mathbb Z$、$G\in2^q\mathbb Z$、$\|E\|_F\le\epsilon\|Y\|_F$）、某一 cut 的展平秩 $r$ 与 $R$，结论
   $$R\ge\frac{(1-\epsilon^2)rq-\log_2(1+\epsilon/\sqrt{1-\epsilon^2})}{q+b}.$$
   证明用小块上的 Frobenius 误差、整除决定的下界、奇异值上界与行列式。它不需要谱平坦、数域或测度，Mathlib 的行列式/奇异值/线性代数或可承载一部分，但仍是独立的大工程（且需先有展平与秩的完整形式化）。属于 M2，不是 M1。
2. **Theorem 16.5 / Corollary 16.8 的 rank 路线**：原文明确说把 $\mathcal P$ 换成“固定 cut 的对数秩”、用 Theorem 2.1 即可避开平坦定理。它避开了 Part II–III，但仍需要 §16 的数域位论、Lemma 16.2 的渐近障碍、Lemma 16.3、Lemma 16.6 等；不可当作最小范围。
3. **把 $\mathcal P$ 抽象为接口参数**：若只是想在 Lean 中**陈述**第 16 节的证书与转移定理，可先把 $\mathcal P$ 及 (16.1)/(16.2) 当作结构与假设，而不构造全平面相容谱系统；这能分离“陈述工程”与“证明工程”，但仍只是条件式陈述，不能声称证明。

### 3.3 明确不做（非目标 / 不可声称）

- 不宣称已证明 Theorem 1.1、Theorem 8.1、Theorem 5.8、Theorem 16.4、Theorem 16.7 或任何其推论；
- 不宣称 Lemma 5.2/5.3/5.4 的预序、谱比较或偶基数结论已形式化；
- 不把任意集合值算子、保并关系算子或可达闭包与 ATG 的 $w$、$\mathcal P$、$\preceq_M$ 或数域转移定理等同；
- 不把本文件中的“依赖”或“形式化备注”表述为 Lean 已编译结果。本文件没有生成或修改任何 `.lean` 文件。

---

## 4. 抽取核对与瑕疵记录

1. **页码核对**：用 `pypdf` 逐页查找。命中页：Definition 5.1 → p.12；Definition 16.1 → p.76（另于 pp.4、85、91 被引用）；Theorem 1.1 → 陈述 pp.2–3，证明中出现于 p.74；Theorem 16.4 → p.79；Theorem 16.7 → pp.82–83；Lemma 16.2 → p.77；Lemma 16.3 → p.78；Lemma 16.6 → p.82；Theorem 5.8 → p.16；Theorem 8.1 → p.27；Proposition 3.1 → p.8；Theorem 4.2 → p.10。
2. **上标**：`paper.txt` 的抽取丢失上标层级，例如 $2^{-P^{1/5}}$、$2^{\mathrm{poly}}$、$2^{1/10}$。本文按 PDF 字号/位置上标恢复；引用 `paper.txt` 时请勿直接复制其行内文本。
3. **Theorem 16.7 的 `P poly`**：PDF 第 83 页（印刷 p.82）该行 “`P≤H≤P poly, Q/P superpolynomial, logQ≤ poly.`” 中 “poly” 与 $P$ 同字号，没有上标；条件 (ii) 的 “joint coefficient size at most Q poly” 同样如此。本文按“$P\cdot\mathrm{poly}$ / $Q\cdot\mathrm{poly}$”读取；若 LaTeX 源显示应为 $P^{\mathrm{poly}}$，应以源为准修正这一处转写。
4. **Definition 5.1 的 `O_{X,Y,c,ε}(n)`**：这是关于映射 entries height 的渐近大 $O$，常数允许依赖固定的 $X,Y,c,\varepsilon$；$n$ 是同时出现在张量幂、误差尺度与高度界里的同一个幂次。不要把 $c$ 误当成允许依赖 $n$。
5. **Definition 5.1 与本文其余部分的关系**：Definition 5.1 自身不出现 $\Delta$、$w$、$\mathcal P$ 或平面几何；$\Delta$、$w$ 等在 Theorem 1.1 及之后才进入。这一点与 `ATG_SOURCE_NOTES.md` 的提醒一致，且对形式化切分很重要。
6. **“direct copies” 与 0 副本**：原文措辞是 “at most $2^{\varepsilon n}$ direct copies”；零副本未被排除，但零映射给出等价的 1 副本见证。已在 §1.2 记录与 `atg_tensor.py`（要求 `copies>=1`）的约定差异。
7. **“相容（compatible）”**：Theorem 1.1 的陈述使用该词，但本篇没有给出独立编号的形式定义，而是引用 [32, Theorems 1.1 and 5.3] 并列出 $H$ 的具体性质。形式化时要么回到 [32] 补定义，要么把定理陈述中的性质列表当作接口。
8. **本文未做的事**：未审计 Sections 6–15 每一条内部引理（超出 task-38 聚焦范围）；未修改任何其他文件；未做任何 Lean 编译；未验证 `paper.pdf` 的 LaTeX 源（本地只有 PDF/TXT）。

