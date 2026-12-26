# D1 deck: partial invariants for `L_4` and an exact insufficiency witness

Date: 2026-12-23  
Author: `d1-counterexample` (team task-71)  
Scope: caterpillars with core length 4. `P_H(x)=sum_{S subseteq V(H)}
x^{e(H[S])}`, `M(H)={(d(v),l(v)):v in V(H)}`, with `l(v)` the number of
leaf neighbours.

## 0. Summary

- **`L_4` remains open**, and no D1 or endpoint-tail counterexample was found.
- We extract two rigorous invariants of `P_T` for a four-core caterpillar
  `T=(a,b,c,d)`:
  1. `P_T(-1)` detects whether at least one internal leaf-count `b,c` is zero;
  2. the coefficient of `x^{n-3}` gives
     `2([a=1]+[d=1])+[b=0]+[c=0]`.
- These are combined with the total leaf count `S` and the independent-set
  count `I=P_T(0)`. An explicit pair shows that the resulting four invariants
  are **not** enough to determine `M(T)`:
  \[
  T_1=(1,0,1,5),\qquad T_2=(1,3,0,3).
  \]
  Both have `S=7`, `P(0)=426`, `P(-1)=256`, and the same coefficient at
  `x^{n-3}` (`24`), but their `M`-multisets are different.
- Thus any proof of `L_4` must use genuinely more of `P_T` than the
  `L_3`-style data `(S,P(0),P(-1))` together with the first two top
  coefficients. This is a precise obstruction to the natural extension of
  the `L_3` 2-adic argument.
- No large-scale enumeration was used.

## 1. Notation

For `T=(a,b,c,d)` with core path `v_1-v_2-v_3-v_4`, we have
`a,d>=1`, `b,c>=0`. Put
\[
S=a+b+c+d,\qquad A=2^a,\ B=2^b,\ C=2^c,\ D=2^d. \tag{1}
\]
Then `S` is the number of leaves of `T`, and `n=|V(T)|=S+4`.

A single polynomial `P_T` determines `n` (from `P_T(1)=2^n`) and `S` (from
the coefficient of `x^{n-2}`, which counts subsets obtained by omitting one
leaf). The target `M(T)` consists of

- endpoint pairs `(a+1,a)`, `(d+1,d)`;
- internal pairs `(b+2,b)`, `(c+2,c)`;
- `S` copies of `(1,0)`.

Thus `M(T)` is equivalent to knowing the unordered pair `{a,d}` and the
unordered pair `{b,c}`.

## 2. Three computable invariants of `P_T`

### 2.1 The independent-set value `P_T(0)`

The independent subsets of the core path `P_4` are
\[
\emptyset,\{1\},\{2\},\{3\},\{4\},\{1,3\},\{1,4\},\{2,4\}.
\]
For each selected core subset, unselected core vertices contribute their
`2^{a_i}` and selected vertices contribute `1` at `x=0`. Hence
\[
\begin{aligned}
I:=P_T(0)
&=ABCD+BCD+ACD+ABD+ABC+BD+BC+AC \\
&=2^{S}+2^{b+c+d}+2^{a+c+d}+2^{a+b+d}+2^{a+b+c}
  +2^{b+d}+2^{b+c}+2^{a+c}. \tag{2}
\end{aligned}
\]

### 2.2 The value at `x=-1`

Use the spine-subset expansion at `x=-1`, i.e. `u=1+x=0`. Since `a,d>=1`,
any selected core subset containing `v_1` or `v_4` has a factor `u^a` or
`u^d` and vanishes. The surviving subsets are among `empty, {v_2}, {v_3},
{v_2,v_3}`. They contribute:

- `empty`: `2^{a+b+c+d}=2^S`;
- `{v_2}`: `u^b 2^{a+c+d}`, nonzero only if `b=0`, then `2^S`;
- `{v_3}`: `u^c 2^{a+b+d}`, nonzero only if `c=0`, then `2^S`;
- `{v_2,v_3}`: if `b=c=0`, it has one selected spine edge, contributing
  `x * u^{b+c} 2^{a+d} = -2^S`.

Therefore
\[
P_T(-1)=
\begin{cases}
2^S,& b>0\text{ and }c>0,\\
2^{S+1},& b=0\text{ or }c=0.
\end{cases} \tag{3}
\]
(When `b=c=0`, the contributions `2^S+2^S+2^S-2^S=2^{S+1}` agree with the
second case.) Thus `P_T(-1)` detects whether at least one of `b,c` is zero.
Its value can be read directly from the polynomial `P_T`.

### 2.3 The coefficient of `x^{n-3}`

Put `q=[x^{n-3}]P_T`. For a tree on `n` vertices, `q` counts vertex
subsets `W` whose incident-edge set has size `2` (take complements of the
inducing subsets). Such a `W` is either:

- two distinct leaves: `C(S,2)` choices;
- a vertex of degree `2` together with an arbitrary subset of its leaf
  neighbours: `2^{l(v)}` choices for each degree-2 vertex `v`.

In `T=(a,b,c,d)`, the degree-2 vertices are exactly:

- endpoint `v_1` if `a=1`, with `l(v_1)=1`;
- endpoint `v_4` if `d=1`, with `l(v_4)=1`;
- internal `v_2` if `b=0`, with `l(v_2)=0`;
- internal `v_3` if `c=0`, with `l(v_3)=0`.

Hence
\[
[x^{n-3}]P_T
=\binom{S}{2}+2\bigl([a=1]+[d=1]\bigr)+[b=0]+[c=0]. \tag{4}
\]
In particular `P_T` gives the integer
\[
q_0:=q-\binom{S}{2}=2([a=1]+[d=1])+[b=0]+[c=0]. \tag{5}
\]

## 3. The four invariants are insufficient

Consider
\[
T_1=(1,0,1,5),\qquad T_2=(1,3,0,3).
\]
Both have core length 4 and leaf count
\[
S=1+0+1+5=7=1+3+0+3.
\]
Their `M`-multisets differ:

- `T_1`: endpoints `{1,5}`, internal `{0,1}`;
- `T_2`: endpoints `{1,3}`, internal `{0,3}`.

Nevertheless:

1. **Same `P(0)`.** Using (2), for `T_1` with
   `(A,B,C,D)=(2,1,2,32)` the eight terms sum to
   `128+64+128+64+4+32+2+4=426`. For `T_2` with
   `(A,B,C,D)=(2,8,1,8)` they sum to
   `128+64+16+128+16+64+8+2=426`.
2. **Same `P(-1)`.** Both have exactly one internal zero (`b=0` in `T_1`,
   `c=0` in `T_2`), so (3) gives `P_{T_1}(-1)=P_{T_2}(-1)=2^8=256`.
3. **Same coefficient of `x^{n-3}`.** Both have `S=7` and in both
   `a=1`, `d!=1`, and exactly one internal zero, so (4) gives
   \[
   [x^{n-3}]P_{T_1}=[x^{n-3}]P_{T_2}=\binom72+2+1=21+3=24.
   \]
4. **Same `n`.** `n=S+4=11` in both cases.

Thus the full data
\[
\bigl(n,\ S,\ P_T(0),\ P_T(-1),\ [x^{n-3}]P_T\bigr) \tag{6}
\]
has the same value on `T_1` and `T_2`, while `M(T_1)!=M(T_2)`. In
particular the invariants extracted in Sections 2.1-2.3 plus `P(-1)` do not
suffice to prove `L_4`.

This is **not** a counterexample to `L_4`: the full polynomials `P_{T_1}` and
`P_{T_2}` may (and in fact should) differ at higher/lower coefficients. It
only shows that the natural `L_3`-style data are insufficient.

## 4. Consequences for `L_4` and `L_3`

The proof of `L_3` in [d1-caterpillars5.md](d1-caterpillars5.md) used only
`S`, `P_T(0)`, and the 2-adic valuation of `P_T(0)`. Its success relied on
the exact two-term factorization
\[
P_T(0)=2^b\bigl(2^{a+c}+2^a+2^c+1\bigr)+2^{a+c}.
\]
For core length 4, (2) has eight monomials and no such reduction to a single
`2^b * (..) + Y` form. The explicit pair `T_1,T_2` confirms that the two
additional cheap invariants (zero-detection at `-1` and the degree-2 count
from `x^{n-3}`) still do not repair this.

A proof of `L_4` therefore needs at least one genuinely new ingredient, for
example:

- another evaluation such as `P_T(-2)` or `P_T(2)`;
- a higher coefficient of `P_T` (enough to recover more than degree-2
  statistics);
- or a direct transfer-matrix argument recovering `{a,d}` and `{b,c}` from
  the whole matrix product.

None of these is established in this report.

## 5. Current status

| Statement | Status |
|---|---|
| all spiders | proved |
| `L_2` (`P => M`, core `<=2`) | proved |
| `L_3` (`P => M`, core `<=3`) | proved (task-68) |
| `L_4` (`P => M`, core `<=4`) | open |
| `L_4 =>` D1 for core `<=5` | proved |
| endpoint-tail lemma | open |
| all caterpillars | open |
| D1 counterexample | none known |

No large-scale enumeration was used. The pair `T_1,T_2` is a hand-checkable
explicit witness for the insufficiency of the simple invariants only.
