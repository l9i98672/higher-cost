# D1 deck: a conditional promotion from P to M and caterpillars of core length 5

Date: 2026-12-23  
Author: `d1-counterexample` (team task-65)  
Scope: caterpillars, finite simple trees; `D1(G)` is the multiset of
`P_{G-v}(x) = sum_{S subseteq V(G-v)} x^{e(G-v)[S]}`.

## 0. Summary

- **Unconditional new result:** for every caterpillar with at most two core
  vertices, `P_T` determines `M(T)` (Lemma 2 below).
- **Main reduction of this round:** let `L_m` denote the statement that
  `P_T` determines `M(T)` for every caterpillar with at most `m` core
  vertices. We prove
  \[
  L_4\quad\Longrightarrow\quad
  \text{D1 determines every caterpillar with core length at most }5. \tag{1}
  \]
  In particular, the unresolved core-length-5 case is reduced to the
  strictly smaller core-length-4 `P => M` statement, not to the harder
  full endpoint-tail lemma.
- The one-step promotion explains why the same argument does **not** reach
  core length 6: after removing both endpoints, two middle leaf-count
  entries remain unordered. This is a precise structural cutoff, not a
  computational observation.
- No proof of `L_4` and no D1 or endpoint-tail counterexample was obtained.
  No large-scale enumeration was used.

## 1. Notation and facts

A caterpillar with core path `v_1,...,v_r` is encoded by
\[
(a_1,\ldots,a_r),\qquad a_1,a_r\ge 1,\quad a_i\ge 0\ (2\le i\le r),
\]
with `a_i` leaves attached to `v_i`. We sometimes allow a zero end entry: this
simply makes that vertex a leaf and does not change the tree.

Let `P_H(x)=sum_{S subseteq V(H)} x^{e(H[S])}` for a graph `H`, and let
`F(a_1,...,a_r)` denote the `P`-polynomial of the corresponding caterpillar.
Let `M(T)={(d(v),l(v)):v in V(T)}`, where `l(v)` counts leaf neighbours.

For `r>=2`, a caterpillar has the following pairs in `M`:

- endpoints: `(a_1+1,a_1)` and `(a_r+1,a_r)` (`d-l=1`, `d>=2`);
- internal core vertices: `(a_i+2,a_i)` (`d-l=2`);
- leaves: `(1,0)`.

Hence D1 determines `M(T)` and identifies the two endpoint cards. If
`C_1,C_r` are the endpoint cards, then
\[
C_1(T)=2^{a_1}F(a_2,\ldots,a_r),\qquad
C_r(T)=2^{a_r}F(a_1,\ldots,a_{r-1}). \tag{2}
\]

## 2. The base statement `L_2`

**Lemma 2.** If a caterpillar `T` has at most two core vertices, then `P_T`
determines `M(T)`.

*Proof.* If `T` is a star (`r=1`), then `P_T(1)=2^{|V(T)|}` gives `n`, and
`M(T)` is determined by `n`. Explicitly `T=K_{1,n-1}` has center pair
`(n-1,n-1)` and `n-1` leaves `(1,0)`.

Now let `r=2`, with endpoints carrying `a` and `b` leaves (`a,b>=1`). Then
`T` is a double star, `n=a+b+2`, and its leaf count is `a+b=n-2`. The
constant term of its polynomial was computed in
[d1-caterpillars.md](d1-caterpillars.md):
\[
P_T(0)=2^{a+b}+2^a+2^b.
\]
Since `n` is determined by `P_T(1)=2^n`, so is `S=n-2=a+b`. Set
\[
C=P_T(0)-2^{a+b}=P_T(0)-2^{n-2}=2^a+2^b.
\]
Then `2^a` and `2^b` are the two roots of
\[
X^2-CX+2^{a+b}=X^2-CX+2^{n-2}=0.
\]
Thus the unordered pair `{a,b}`, and hence `M(T)`, is recovered from `P_T`. ∎

The proof uses the full polynomial only through `P_T(1)` and `P_T(0)`.

## 3. A promotion theorem: from `P => M` on core 4 to D1 on core 5

**Definition.** Let `L_m` be the assertion:

> For every caterpillar `H` with at most `m` core vertices,
> `P_H` determines `M(H)`.

We have proved `L_2` (and the `r=1` case); `L_3` and `L_4` are open, and
`L_4` is the statement used below.

**Theorem 3.** If `L_4` holds, then D1 determines every caterpillar with core
length at most 5.

*Proof.* The cases of core length at most 4 are already known. Let `T` have
core length 5:
\[
T=(a,b,c,d,e),\qquad a,e\ge 1,\quad b,c,d\ge 0.
\]
D1 gives `M(T)`, hence the unordered endpoint multiset `{a,e}` and the
internal multiset `{b,c,d}`. It also gives the two endpoint cards. If
`a!=e`, the endpoint cards are individually labelled by their pairs
`(a+1,a)` and `(e+1,e)`; if `a=e`, either orientation gives the same
isomorphism class up to reversal. Choose an orientation.

Let
\[
S_L=(b,c,d,e),\qquad S_R=(a,b,c,d)
\]
be the two endpoint-deleted caterpillars (a zero end entry is allowed). By
(2), D1 gives `P_{S_L}` and `P_{S_R}`. Both `S_L` and `S_R` are caterpillars
with at most four core vertices, so `L_4` gives `M(S_L)` and `M(S_R)`.

We now recover `b`, `d`, and `c`.

**Recovering `b`.** Let `L` be the number of leaves of `T`, known from
`M(T)`. Removing `v_1` removes its `a` leaves. In `S_L`:

- if `b>=1`, then `v_2` remains an endpoint carrying `b` leaves, and
  `S_L` has `L-a` leaves;
- if `b=0`, then `v_2` becomes an extra leaf of `S_L`, so `S_L` has
  `L-a+1` leaves.

`M(S_L)` determines the number of leaves of `S_L`, so we can decide whether
`b=0`. If `b>=1`, then the two endpoint pairs of `S_L` are
`{ (b+1,b), (e+1,e) }`. Since `e` is known, the other endpoint value gives
`b`. If `b=0`, we are done.

**Recovering `d`.** Symmetrically, removing `v_5` removes its `e` leaves; `S_R`
has `L-e` leaves if `d>=1`, and `L-e+1` leaves if `d=0`. From `M(S_R)` we
detect whether `d=0`; if `d>=1`, the endpoint multiset `{a,d}` of `S_R`
(this is `{a,d}` because its right endpoint is `v_4` with value `d`) gives
`d`, since `a` is known.

**Recovering `c`.** The original `M(T)` gives the internal multiset
`{b,c,d}`. Having recovered `b` and `d`, removing one occurrence of each
leaves `c`. Hence the whole sequence `(a,b,c,d,e)` is recovered, so `T` is
determined. ∎

**Corollary 4.** Under `L_4`, D1 determines every caterpillar of core length
at most 5. Combined with the unconditional cases, the only unproved steps
toward all caterpillars are the single `P => M` statements `L_3,L_4` (and
then the separate core-length `>=6` issue).

## 4. Why this promotion stops at core length 6

Suppose one had the analogous statement `L_5` (which would follow from a
full proof of `P => M` on core `<=5`). Apply the same endpoint-tail
reconstruction to
\[
T=(a_1,a_2,a_3,a_4,a_5,a_6).
\]
D1 gives the two endpoint cards, hence by `L_5` the `M`-multisets of
\[
S_L=(a_2,a_3,a_4,a_5,a_6),\qquad
S_R=(a_1,a_2,a_3,a_4,a_5).
\]
From `M(S_L)` one gets its endpoint pair `{a_2,a_6}`; knowing `a_6` recovers
`a_2`. From `M(S_R)` one gets `{a_1,a_5}`; knowing `a_1` recovers `a_5`.
Removing `a_2,a_5` from the original internal multiset
`{a_2,a_3,a_4,a_5}` leaves the **unordered** pair `{a_3,a_4}`. Thus both
\[
(a_1,a_2,a_3,a_4,a_5,a_6)
\quad\text{and}\quad
(a_1,a_2,a_4,a_3,a_5,a_6)
\]
survive the argument when `a_3!=a_4` and are not reverses in general. The
single-card endpoint reduction cannot order these two middle entries. This
is why Theorem 3 stops at core length 5.

An extension to core 6 would need a genuinely two-sided argument using the
internal cards at `v_3` and `v_4` (or the full D1 deck), not merely `L_5`.
In terms of the transfer matrix of [d1-caterpillars2.md](d1-caterpillars2.md),
the missing step is to distinguish the two middle positions from the two
product decompositions at `v_3,v_4`.

## 5. Relation to the earlier endpoint-tail invariant

The endpoint-tail invariant `E(T)=(M(T),{C_1,C_r})` was introduced in
[d1-all-caterpillars.md](d1-all-caterpillars.md). It is stronger than what
Theorem 3 uses at core 5: Theorem 3 only uses the cardinalities
`P_{S_L}(1),P_{S_R}(1)` to detect zero end entries and the M-pairs derived
from the endpoint cards via `L_4`. Thus `L_4` is a strictly weaker
(unproved) hypothesis than injectivity of `E` on caterpillars.

Known counterexamples delimit the hypotheses:

- `P_T` is not injective on caterpillars with core length 5:
  `A=(2,2,0,1,1)` and `B=(2,0,1,2,1)` have equal `P_T`, including equal
  endpoint and internal multisets. This does not refute `L_4` (it has core
  length 5) nor `L_2`; it shows that `P => M` cannot be extended naively to
  all core lengths.
- The same pair has different one-sided tails, so it does not refute the
  endpoint-tail lemma.
- The order-10 tree pair in [d1-counterexample.md](d1-counterexample.md)
  shows `P => M` is false for all trees; the restriction to small core
  caterpillars is essential.

## 6. Status

| Statement | Status |
|---|---|
| all spiders | proved (task-57) |
| path polynomials pairwise coprime | proved (task-57) |
| `L_2` (`P => M` for core `<=2`) | **proved here** |
| `L_3,L_4` | open |
| `L_4 =>` D1 for core `<=5` | **proved here** |
| endpoint-tail lemma | open |
| all caterpillars | open; now also reduced, for core 5, to `L_4` |
| D1 counterexample | none known |

No large-scale enumeration was used in this report.
