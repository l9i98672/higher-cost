# D1 deck: a lowest-order invariant for `L_4` and the u-adic expansion of `P_T`

Date: 2026-12-23  
Author: `d1-counterexample` (team task-75)  
Scope: caterpillars; `P_H(x)=sum_{S subseteq V(H)} x^{e(H[S])}`,
`M(H)={(d(v),l(v)):v in V(H)}`.

## 0. Summary

- **`L_4` is still not proved and no counterexample was found.**
- We prove a new general lemma about the expansion of `P_T` around `x=-1`:
  if all core leaf counts are positive, the **lowest positive power of
  `u=1+x`** in `P_T(u-1)` is `min(a_1,...,a_r)`, and its coefficient is
  `2^{S-m}` times the number of occurrences of that minimum.
- Consequently `P_T` determines both the minimum leaf count and its
  multiplicity for every all-positive caterpillar. This is a new invariant
  beyond the `(S,P(0),P(-1),c2)` data used in the previous report.
- As an immediate corollary, the case where all four core entries are equal
  is solved by `P_T` (the minimum and its multiplicity `4` give the common
  value). The remaining all-positive cases and the zero cases remain open.
- The explicit obstruction pair from the previous report
  `T_1=(1,0,1,5)`, `T_2=(1,3,0,3)` also has the same minimum `0` and
  multiplicity `1`, so the new invariant does not resolve the existing
  counterexample to the simpler invariant set.
- No large-scale enumeration was used.

## 1. The u-adic expansion

Put `u=1+x`. For a caterpillar
\[
T=(a_1,\ldots,a_r),\qquad a_i\ge 0,
\]
let `I subseteq {1,...,r}` be the set of selected core vertices. Writing
`e(I)` for the number of core-path edges with both endpoints in `I`, we
obtain the exact identity
\[
P_T(x)\;=\;\sum_{I\subseteq\{1,\ldots,r\}}
x^{e(I)}\,u^{\sum_{i\in I}a_i}\,
2^{\sum_{i\notin I}a_i}. \tag{1}
\]
Indeed, once the core vertices in `I` are selected:

- every leaf at a selected core vertex is either absent or present and joined
  by an edge, contributing `1+x=u`; all `a_i` leaves together contribute
  `u^{a_i}`;
- every leaf at an unselected core vertex is arbitrary, contributing
  `2^{a_i}`;
- each core-path edge with both endpoints selected contributes `x`; hence
  the factor `x^{e(I)}`.

Substituting `x=u-1` gives
\[
P_T(u-1)=\sum_{I}(u-1)^{e(I)}\,
u^{\sum_{i\in I}a_i}\,2^{\sum_{i\notin I}a_i}. \tag{2}
\]
Every summand with index `I` is divisible by `u^{\sum_{i\in I}a_i}`; the
term `I=empty` is the constant `2^{S}`, where `S=\sum_i a_i` is the number
of leaves.

## 2. The lowest positive `u`-term

**Lemma 1.** Assume that every core entry is positive:
`a_1,...,a_r >= 1`. Put
\[
m=\min_i a_i,\qquad t=\#\{i:a_i=m\}.
\]
Then the coefficient of `u^m` in `P_T(u-1)` is
\[
t\,2^{S-m}\ne 0, \tag{3}
\]
and all coefficients of `u^j` with `1<=j<m` vanish. Thus `m` is the order
of vanishing of `P_T(u-1)-P_T(-1)` at `u=0`, and `t` is recovered from the
leading coefficient together with `S`.

*Proof.* Consider a nonempty selected set `I`. Its power of `u` before
expanding `(u-1)^{e(I)}` is `sum_{i\in I}a_i >= |I|m >= m`.

- If `|I|>=2`, then `sum_{i\in I}a_i >= 2m > m`, so this summand has no
  `u^m` term.
- If `|I|=1`, say `I={i}`, then `e(I)=0` and the summand is
  `u^{a_i} 2^{S-a_i}`. It contributes to `u^m` exactly when `a_i=m`, and
  then contributes `2^{S-m}`.

There are `t` such indices. The empty set contributes only the constant
`2^S`. Hence the first possible positive power is `m`, with coefficient
`t2^{S-m}`. ∎

**Corollary 2.** For an all-positive caterpillar, `P_T` determines the
minimum core leaf count `m` and the number `t` of core vertices attaining
it.

In particular, if `t=r` (all core entries are equal), then all entries equal
`m`, so `S=rm` and `M(T)` is completely determined. For `L_4`, this settles
the all-positive case where all four entries are equal.

## 3. What the invariant does not settle

The previous report's witness
\[
T_1=(1,0,1,5),\qquad T_2=(1,3,0,3)
\]
has zero core entries, so Lemma 1 does not apply. Even if one extends the
minimum notion to `0`, both trees have minimum `0` with multiplicity one;
their values
\[
S=7,\quad P(0)=426,\quad P(-1)=256,\quad [x^{8}]P_T=24
\]
agree, while their `M`-multisets differ. Thus the new lowest-order invariant
does not by itself repair the insufficiency of the previous invariant set.

For all-positive `r=4`, after recovering `m,t` one still has to handle:

- `t=1`: three other entries are unknown (only their sum and the full
  expansion remain);
- `t=2`: two other entries remain;
- `t=3`: one other entry is known from `S`, but one must decide whether it
  lies at an endpoint or at an internal position.

The coefficient of `u^{2m}` and higher coefficients depend on adjacencies
between minimum vertices (because `(u-1)^{e(I)}` contributes signs and
binomial coefficients), so one cannot simply read off the remaining entries
one by one. The next coefficient at `u^m` after the leading one may already
involve both singletons and multi-vertex subsets when their sums coincide.
This is the precise point at which the `u`-adic approach stops in this
report.

## 4. Status

| Statement | Status |
|---|---|
| all spiders D1-determined | proved |
| `L_2` (`P=>M`, core `<=2`) | proved |
| `L_3` (`P=>M`, core `<=3`) | proved |
| Lemma 1 (lowest positive `u`-term) | **proved here** |
| all-equal all-positive core case of `L_4` | follows from Lemma 1 |
| `L_4` | open |
| endpoint-tail lemma | open |
| all caterpillars | open |
| D1 counterexample | none known |

No large-scale enumeration was used.
