# D1 deck: minimum-vertex adjacency from the `u^2m` coefficient of `P_T(u-1)`

Date: 2026-12-23  
Author: `d1-counterexample` (team task-79)  
Scope: caterpillars; `P_H(x)=sum_{S subseteq V(H)} x^{e(H[S])}`,
`M(H)={(d(v),l(v)):v in V(H)}`.

## 0. Summary

- **`L_4` is still open; no counterexample was found.**
- Continuing the `u=1+x` expansion from the previous report, we prove a
  **second lowest-coefficient lemma**: if all core leaf counts are positive
  and every non-minimal one is strictly larger than `2m`, then the
  coefficient of `u^{2m}` in `P_T(u-1)` determines the number of adjacent
  pairs among the core vertices whose leaf count equals the minimum `m`.
- For core length 4 this gives a new unconditional subcase of `L_4`:
  when the minimum occurs **three times** and the unique larger value `L`
  satisfies `L>2m`, the sign of the `u^{2m}` coefficient tells whether `L`
  is at an endpoint or at an internal position. Together with the total sum
  this determines `M(T)`.
- The remaining cases of `L_4` (minimum multiplicity 1 or 2, non-minimal
  values at most `2m`, and zero core entries) are still open.
- No large-scale enumeration was used.

## 1. The expansion

For `T=(a_1,...,a_r)` and `u=1+x`, the spine-subset expansion is
\[
P_T(u-1)=\sum_{I\subseteq\{1,\ldots,r\}}
(u-1)^{e(I)}\,
u^{\sum_{i\in I}a_i}\,2^{\sum_{i\notin I}a_i}, \tag{1}
\]
where `e(I)` is the number of core-path edges whose two endpoints lie in `I`.
The empty-set term is the constant `2^S`, `S=\sum_i a_i`.

Assume in this report that every `a_i` is positive. Put
\[
m=\min_i a_i,\qquad t=\#\{i:a_i=m\}.
\]
The previous report proved that the lowest positive power of `u` occurring in
(1) is `u^m`, with coefficient `t\,2^{S-m}`. In particular `P_T` determines
`m` and `t`.

## 2. The `u^{2m}` coefficient

**Lemma 1.** Assume all `a_i>0`, let `m=min a_i`, and suppose every
non-minimal entry is strictly larger than `2m`. Then
\[
[u^{2m}]\,P_T(u-1)
=2^{S-2m}\Bigl(\binom{t}{2}-2E_2\Bigr), \tag{2}
\]
where `E_2` is the number of core-path edges both of whose endpoints have
`a_i=m`.

*Proof.* Consider a nonempty selected subset `I`.

- If `|I|>=3`, then `\sum_{i\in I}a_i >= 3m > 2m`; such a subset cannot
  contribute to the coefficient of `u^{2m}`.
- If `|I|=2`, then `\sum_{i\in I}a_i <= 2m` is possible only when both
  selected vertices have value `m`, giving sum exactly `2m`. For such a pair:
  - if the two vertices are not adjacent on the core path, then `e(I)=0`,
    and the summand is `u^{2m}2^{S-2m}`, contributing `+2^{S-2m}` to the
    coefficient of `u^{2m}`;
  - if they are adjacent, then `e(I)=1`, and the summand is
    `(u-1)u^{2m}2^{S-2m}`, whose `u^{2m}` coefficient is `-2^{S-2m}`.
- If `|I|=1`, its contribution is `u^{a_i}2^{S-a_i}`. It attains `u^{2m}`
  only if `a_i=2m`. By the strict gap assumption no non-minimal entry equals
  `2m`, and a minimal entry equals `m!=2m`; hence no singleton contributes.
- `I=empty` is constant and contributes nothing to `u^{2m}` (`m>0`).

There are `\binom{t}{2}` pairs of minimum vertices. If `E_2` of them are
adjacent, the total contribution is
\[
\Bigl(\binom{t}{2}-E_2\Bigr)2^{S-2m}
-E_2\,2^{S-2m}
=2^{S-2m}\Bigl(\binom{t}{2}-2E_2\Bigr). \quad\blacksquare
\]
For `t<=4` the integer `\binom{t}{2}-2E_2` can vanish only in the
exceptional case `t=4`, `E_2=3` (all four core vertices are minima):
- `t=2`: it is `1-2E_2` in `{-1,1}`;
- `t=3`: it is `3-2E_2` in `{-1,1,3}`;
- `t=4`: it is `6-2E_2` in `{0,2,4,6}`, and `0` occurs exactly when `E_2=3`.

In the exceptional case `t=4` already determines all entries by the
minimum-multiplicity lemma. Otherwise formula (2) gives `E_2`.

## 3. A new solved subcase of `L_4`

Let `T=(a,b,c,d)` be all-positive (`a,d>=1`, `b,c>=1`) and suppose the
minimum `m` occurs three times (`t=3`). Let `L` be the unique larger entry.
Then `m` and `t=3` are known from the first positive `u`-coefficient, and
`L` is known from `S=3m+L`. Assume further `L>2m`.

There are only two possible position types:

- **`L` is at an endpoint.** Then the three minimum vertices are the other
  three consecutive core vertices; among them there are `E_2=2` adjacent
  pairs (`v_2-v_3` and `v_3-v_4`). Lemma 1 gives
  \[
  [u^{2m}]P_T(u-1)=2^{S-2m}(3-2\cdot2)=-2^{S-2m}.
  \]
- **`L` is internal.** Then the three minimum vertices occupy either
  `{v_1,v_3,v_4}` or `{v_1,v_2,v_4}`; in either case there is exactly
  `E_2=1` adjacent pair among them. Hence
  \[
  [u^{2m}]P_T(u-1)=2^{S-2m}(3-2)=+2^{S-2m}.
  \]

Thus the sign of the `u^{2m}` coefficient distinguishes the endpoint case
from the internal case.

- In the endpoint case `M` has endpoint multiset `{L,m}` and internal
  multiset `{m,m}`.
- In the internal case `M` has endpoint multiset `{m,m}` and internal
  multiset `{L,m}`.

Therefore `P_T` determines `M(T)` in this entire subcase of `L_4`.

This adds to the previously solved cases `t=4` (all equal) and the trivial
`r<=3`.

## 4. Why the argument stops here

The strict gap condition `L>2m` (more generally: no non-minimal entry equal
to `2m`) is essential in Lemma 1. If some non-minimal entry equals `2m`,
the singleton with that value also contributes to `u^{2m}`, and the
coefficient of `u^{2m}` mixes it with the pair-of-minima term. To separate
them one would need control of the diagonal `a_i=2m` from other coefficients
or a 2-adic argument.

Even when `E_2` is known, it only records adjacency among minimum vertices,
not the adjacency among the remaining vertices. For `t=1` or `t=2` the
remaining entries and their positions are not recovered by the two lowest
`u`-coefficients. The zero-entry cases (`b=0` or `c=0`) are also not covered
by Lemmas 1-2, because the lowest positive term can then come from subsets
of zero-entry vertices and their adjacent pairs with signs.

The explicit insufficiency pair
\[
T_1=(1,0,1,5),\qquad T_2=(1,3,0,3)
\]
from the previous report has a zero minimum in both cases, so it still shows
that the obvious coarse invariants (`S`, `P(0)`, `P(-1)`, the first top
coefficient) are not sufficient. It is not a counterexample to `L_4`.

## 5. Status

| Statement | Status |
|---|---|
| all spiders D1-determined | proved |
| `L_2`,`L_3` | proved |
| lowest positive `u`-term gives `min` and its multiplicity | proved earlier |
| `u^{2m}` gives `E_2` under strict gap | **proved here** |
| `L_4`: all-positive `t=3`, `L>2m` | **settled here** |
| `L_4`: all other all-positive cases | open |
| `L_4`: zero core entries | open |
| endpoint-tail lemma | open |
| all caterpillars | open |
| D1 counterexample | none known |

No large-scale enumeration was used.
