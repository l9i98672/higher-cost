# D1 deck: `P => M` for caterpillars of core length 3

Date: 2026-12-23  
Author: `d1-counterexample` (team task-68)  
Scope: caterpillars with core path `v_1-v_2-v_3`; finite simple trees.
`P_H(x)=sum_{S subseteq V(H)} x^{e(H[S])}` and
`M(H)={(d(v),l(v)):v in V(H)}`, where `l(v)` counts leaf neighbours.

## 0. Summary

- **New unconditional theorem (Theorem 1):** for every caterpillar with core
  path of length 3, the single polynomial `P_T` determines `M(T)`.
  This proves the statement called `L_3` in the previous reports.
- Together with the easy `r<=2` cases, this gives `L_3` completely:
  `P_T` determines `M(T)` for every caterpillar with at most 3 core
  vertices.
- `L_4` (core length 4) remains open. Therefore the conditional promotion
  from the previous report still needs `L_4` to cover all core-length-5
  caterpillars; the zero-end tail cases where only core length 3 occurs are
  now covered unconditionally.
- No D1 or endpoint-tail counterexample was found. No enumeration was used.

## 1. Setup for core length 3

Let
\[
T=(a,b,c),\qquad a,c\ge 1,\quad b\ge 0,
\]
with `a` and `c` leaves attached to the two endpoints of the core path
`v_1-v_2-v_3`, and `b` leaves attached to the middle vertex `v_2`. Put
\[
S=a+b+c,\qquad D=a+c,\qquad X=2^a+2^c,\qquad Y=2^{a+c}=2^D.
\]
`S` is the number of leaves of `T`.

The polynomial `P_T` determines:

1. `n=|V(T)|` from `P_T(1)=2^n`;
2. the number of leaves `S` from the coefficient of `x^{n-2}`
   (in a tree, a subset inducing `n-2` edges is obtained by omitting one
   leaf, so the coefficient equals the number of leaves);
3. hence the core size `n-S=3` (already assumed here).

We shall use two evaluations of `P_T`: at `x=0` and at `x=-1`.

### The value at `x=0`

An independent set of the core path `P_3` is one of
`empty, {1}, {2}, {3}, {1,3}`. Summing over these possibilities gives
\[
I:=P_T(0)
=2^{a+b+c}+2^{b+c}+2^{a+c}+2^{a+b}+2^b
=2^b(Y+X+1)+Y. \tag{1}
\]
Indeed, the five terms are the choices of which core vertices are selected;
unselected core vertices contribute `2^{a_i}`, and selected ones contribute
`1`.

Since `a,c>=1`, we have `D=a+c>=2`, so `Y=2^D` is divisible by 4 and `X` is
even. Consequently
\[
Y+X+1\quad\text{is odd}. \tag{2}
\]

### The value at `x=-1`

The transfer-matrix formula for caterpillar polynomials from
[d1-caterpillars2.md](d1-caterpillars2.md) gives, at `x=-1` (so `u=1+x=0`):
\[
P_T(-1)=
\begin{cases}
2^S,& b>0,\\
2^{S+1},& b=0.
\end{cases} \tag{3}
\]
This can also be seen directly from the spine-subset expansion. At `x=-1`,
`u=0`. Since `a,c>=1`, every term whose selected core subset contains `v_1`
or `v_3` has a factor `u^a` or `u^c` and vanishes. Only the subsets `empty`
and `{v_2}` remain. The empty subset contributes `2^{a+b+c}=2^S`; the subset
`{v_2}` contributes `u^b 2^{a+c}`, which is `0` for `b>0` and `2^S` for
`b=0`. Hence (3) holds. In particular it already determines whether `b=0`.

## 2. The main theorem

**Theorem 1.** For every caterpillar `T=(a,b,c)` with `a,c>=1` and `b>=0`,
`P_T` determines `M(T)`.

*Proof.* We already know `S=a+b+c` from `P_T`. Set
\[
D=a+c=S-b.
\]
From (1),
\[
I=P_T(0)=2^b(Y+X+1)+Y,\qquad Y=2^D. \tag{4}
\]
Let `t=v_2(I)` be the exponent of 2 dividing the integer `I`.

#### Step 1: what `t` says about `b`

Using (2):

- If `b<D`, then the first term `2^b(Y+X+1)` has exact 2-adic valuation
  `b`, while the second term `Y=2^D` has valuation `D>b`. Hence
  \[
  t=b<D=S-b,\quad\text{so } t<S/2.
  \]
- If `b>D`, then
  \[
  I=2^D\bigl(2^{b-D}(Y+X+1)+1\bigr).
  \]
  The bracket is odd (the first summand is even), so `t=D`, and
  `t=D<S-b=b`, hence `t<S/2` again.
- If `b=D`, then `b=D=S/2` and
  \[
  I=2^b(Y+X+1)+Y=2^b(Y+X+2).
  \]
  Here `Y=2^b` is even (in fact `b=D>=2`), `X` is even, so the bracket is
  even. Thus
  \[
  t\ge b+1=S/2+1.
  \]

Therefore an actual caterpillar satisfies one of:

\[
\begin{array}{ll}
t<S/2: & b=t \quad\text{or}\quad b=S-t,\\[2mm]
t>S/2: & b=S/2 \quad\text{(in particular }S\text{ is even).}
\end{array} \tag{5}
\]
(The case `t=S/2` cannot occur.)

In the second case `t>S/2`, we already know `b=S/2`. In the first case
there are at most two candidate values of `b`: the small candidate `b=t`,
and the large candidate `b=S-t`.

#### Step 2: at most one of the two candidates is feasible

For a candidate `b_*`, put `D_*=S-b_*` and `Y_*=2^{D_*}`. If it comes from
a genuine caterpillar, then
\[
X_*:=\frac{I-Y_*}{2^{b_*}}-Y_*-1 \tag{6}
\]
must satisfy
\[
D_*\ge 2,\qquad X_*=2^{a}+2^{c}\ \text{for some }a,c\ge 1,\ a+c=D_*. \tag{7}
\]
Call such a candidate feasible. The actual caterpillar provides at least one
feasible candidate.

We show that both candidates cannot be feasible. Suppose `t<S/2` and write
\[
D:=S-t>t.
\]
Candidate A is `b_A=t` (so `D_A=D`); candidate B is `b_B=S-t=D` (so
`D_B=t`). Assume both are feasible.

Let `X_B=2^{a'}+2^{c'}` with `a',c'>=1` and `a'+c'=t`. From (4) and (6)
for both candidates,
\[
I=2^t(2^D+X_A+1)+2^D
  =2^D(2^t+X_B+1)+2^t.
\]
Cancelling common terms gives
\[
X_A=2^{D-t}X_B=2^{D-t}(2^{a'}+2^{c'}). \tag{8}
\]
On the other hand, feasibility of A says
\[
X_A=2^a+2^c,\qquad a+c=D. \tag{9}
\]

Now compare binary expansions.

- If `a'!=c'`, then (8) is the sum of two distinct powers of 2, at
  exponents `D-t+a'` and `D-t+c'`. The binary representation is unique, so
  any representation as `2^a+2^c` with positive `a,c` must use the same two
  exponents. Hence
  \[
  a+c=(D-t+a')+(D-t+c')=2D-t>D,
  \]
  contradicting `a+c=D`.
- If `a'=c'`, then `t=2a'` and `X_B=2^{a'+1}`, so (8) is the single power
  `2^{D-t+a'+1}=2^{D-a'+1}`. A representation `2^a+2^c` with `a+c=D` can
  be a single power only when `a=c=D/2`, in which case it equals
  `2^{D/2+1}`. Thus `D-a'=D/2`, i.e. `a'=D/2`; then `t=2a'=D`,
  contradicting `t<D`.

Therefore at most one candidate is feasible. Together with the existence of
the actual tree's candidate, `b` is uniquely determined. (In the first case
we test (7) in both candidates; in the `t>S/2` case `b=S/2` directly.)

#### Step 3: recover `a` and `c`

Once `b` is known, `D=S-b` and `Y=2^D` are known. Formula (4) gives
\[
X=\frac{I-Y}{2^b}-Y-1.
\]
Then `2^a` and `2^c` are the two roots of
\[
Z^2-XZ+Y=0,\qquad Y=2^{a+c}=2^D.
\]
Their unordered pair is determined by `X` and `Y`; taking base-2 logarithms
recovers the unordered pair `{a,c}`. (Equivalently, `2^a+2^c=X` and
`2^{a+c}=Y` determine `{2^a,2^c}`.)

Thus `P_T` determines `b` and the unordered pair `{a,c}`, hence determines
\[
M(T)=\{(a+1,a),(b+2,b),(c+1,c), (1,0)^{a+b+c}\}.
\]
This proves the theorem. ∎

## 3. Corollaries and consequences

**Corollary 1.** For every caterpillar with at most three core vertices,
`P_T` determines `M(T)`.

The cases `r=1,2` were proved in
[d1-caterpillars4.md](d1-caterpillars4.md); `r=3` is Theorem 1.

**Corollary 2.** The conditional promotion theorem from
[d1-caterpillars4.md](d1-caterpillars4.md) can now be applied
unconditionally to endpoint tails whose core has size at most 3. In the
core-length-5 reduction, the cases where an endpoint-tail's first entry is
zero (so its core drops to size 3) no longer require `L_4`. The remaining
core-length-4 tail case still requires `L_4`.

No proof of `L_4` is claimed here.

## 4. Why the `L_3` proof does not immediately give `L_4`

For `r=4`, `T=(a,b,c,d)`, the analogue of (1) is the independent-set count
\[
I=2^{a+b+c+d}+2^{b+c+d}+2^{a+c+d}+2^{a+b+d}+2^{a+b+c}
  +2^{b+d}+2^{b+c}+2^{a+c}. \tag{10}
\]
With `A=2^a, B=2^b, C=2^c, D0=2^d`, this already contains products of all
four variables. The clean two-variable factorization
\[
2^b(Y+X+1)+Y,\qquad Y=2^{a+c},\ X=2^a+2^c
\]
that made the 2-adic analysis of `L_3` work has no direct four-variable
analogue. Also, the target `M(T)` now requires both the unordered endpoint
pair `{a,d}` and the unordered internal pair `{b,c}`; the binary expansion
argument cannot separate four powers from one scalar `I` without using more
coefficients of `P_T`.

Thus `L_3` is a strict partial result; `L_4` (and hence D1 for core 5 to 6)
remains open. The known `P`-collision
\[
(2,2,0,1,1)\quad\text{vs.}\quad(2,0,1,2,1)
\]
has core length 5, so it does not refute `L_4` or `L_3`, but it shows that a
`P => M` statement cannot be extended to all core lengths.

## 5. Status

| Statement | Status |
|---|---|
| `L_2` (`P => M` for core `<=2`) | proved earlier |
| `L_3` (`P => M` for core `<=3`) | **proved here** |
| `L_4` (`P => M` for core `<=4`) | open |
| `L_4 =>` D1 for core `<=5` | proved earlier |
| endpoint-tail lemma | open |
| all caterpillars | open; still beyond `L_3/L_4` |
| D1 counterexample | none known |

No large-scale enumeration was used.
