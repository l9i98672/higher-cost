# D1 deck: endpoint-tail lemma remains the exact frontier for caterpillars

Date: 2026-12-23  
Author: `d1-counterexample` (team task-62)  
Scope: caterpillars, finite simple trees; `D1(G)` is the multiset of
`P_{G-v}(x) = sum_{S subseteq V(G-v)} x^{e(G-v)[S]}`.

## 0. Result of this round

- **No proof and no counterexample for the endpoint-tail lemma was obtained.**
  Consequently all caterpillars are still not proved D1-determined.
- The reduction is sharpened as follows: adding the full caterpillar
  polynomial `P_T` to `M(T)` is still **not** enough (the order-11 pair
  `A,B` has identical `M` and identical `P_T`). Thus any proof that uses only
  `M` and `P_T` cannot work; the one-sided endpoint polynomials in the
  endpoint-tail invariant are genuinely extra information.
- The two known `P`-equivalent pairs `A,B` do **not** refute the
  endpoint-tail lemma: although their full `P`'s and `M`'s agree, their
  endpoint-deleted tails have different `P`'s. This isolates the exact extra
  data that the endpoint-tail lemma requires.
- The transfer-matrix representation from the previous report is used to
  show precisely why the obstruction is not an artifact of notation, and to
  state two algebraic subproblems that would suffice.

No large-scale enumeration was used. Only previously recorded tiny witnesses
are reused.

## 1. What D1 gives and the endpoint-tail invariant

For `T=(a_1,...,a_r)` (`r>=2`, `a_1,a_r>=1`, `a_i>=0` internally), D1 gives
\[
M(T)=\{(d(v),l(v)):v\in V(T)\},
\]
where `l(v)` is the number of leaf neighbours. The pairs are:

- endpoints: `(a_1+1,a_1)`, `(a_r+1,a_r)`, with `d-l=1`;
- internal core vertices: `(a_i+2,a_i)`, with `d-l=2`;
- leaves: `(1,0)`.

Therefore D1 gives the unordered endpoint multiset `{a_1,a_r}` and the
internal multiset `{a_2,...,a_{r-1}}`, but not the internal order.

Define
\[
E(T)=\bigl(M(T),\{C_1(T),C_r(T)\}\bigr),
\]
where `C_1,C_r` are the cards of the two vertices with `d-l=1`, `d>=2`.
These endpoint cards are identifiable from D1, and
\[
C_1(T)=2^{a_1}F(a_2,\ldots,a_r),\qquad
C_r(T)=2^{a_r}F(a_1,\ldots,a_{r-1}), \tag{1}
\]
where `F` is the caterpillar polynomial (zero at an end is allowed and means
that end vertex has become a leaf).

**Endpoint-tail lemma (open).** `E(T)=E(T')` implies `T` and `T'` are
isomorphic for caterpillars.

**Reduction.** If the endpoint-tail lemma holds, then D1 determines every
caterpillar. Indeed `E(T)` is a function of D1(T): `M(T)` comes from the card
degrees and leading coefficients, and the endpoint cards are the cards whose
`(d,l)` pairs have `d>=2`, `d-l=1`. Thus `D1(T)=D1(T')` would imply
`E(T)=E(T')`, hence `T` isomorphic to `T'`.

## 2. Why `P_T` itself cannot replace the endpoint tails

The pair
\[
A=(2,2,0,1,1),\qquad B=(2,0,1,2,1)
\]
satisfies both
\[
M(A)=M(B)
\]
and
\[
P_A(x)=P_B(x)
=312+408x+415x^2+342x^3+254x^4+162x^5+88x^6+42x^7+18x^8+6x^9+x^{10}.
\]
Thus even the complete ordinary polynomial `P_T` together with `M(T)` does
not determine a caterpillar. This is stronger than merely saying that `P`
is not injective: the collision survives adding the full paired
degree/leaf-neighbour multiset.

At the same time, `A` and `B` are **not** a counterexample to the
endpoint-tail lemma. Deleting the left endpoint gives `P`-polynomials of
the tails `(2,0,1,1)` and `(0,1,2,1)` (as sequences with a zero end allowed),
and these two `P`-polynomials are different. Likewise the right-end tails
`(2,2,0,1)` and `(2,0,1,2)` have different `P`-polynomials. Thus `E(A)` and
`E(B)` differ, exactly as the endpoint-tail lemma predicts.

This makes the remaining task very concrete: prove that the pair of
one-sided endpoint polynomials breaks all order ambiguities (or find a pair
where both break down).

## 3. Transfer-matrix formulation

Put `u=1+x`, `e=(1,1)^T`,
\[
D(a)=\begin{pmatrix}u^a&0\\0&2^a\end{pmatrix},\qquad
K=\begin{pmatrix}x&1\\1&1\end{pmatrix}.
\]
Then
\[
F(a_1,\ldots,a_r)=e^T D(a_1)K D(a_2)K\cdots K D(a_r)e. \tag{2}
\]
In particular
\[
C_1(T)=2^{a_1}F(a_2,\ldots,a_r)=2^{a_1}\,
e^T D(a_2)K\cdots K D(a_r)e,
\]
\[
C_r(T)=2^{a_r}F(a_1,\ldots,a_{r-1})=2^{a_r}\,
e^T D(a_1)K\cdots K D(a_{r-1})e.
\]

For an internal vertex `v_i`:
\[
P_{T-v_i}(x)=2^{a_i}
F(a_1,\ldots,a_{i-1})\,F(a_{i+1},\ldots,a_r). \tag{3}
\]
For a leaf attached at `v_i` with `a_i>0`:
\[
P_{T-\text{leaf}}(x)=F(a_1,\ldots,a_i-1,\ldots,a_r). \tag{4}
\]

Formula (2) shows that equality of the full `P`'s is a scalar matrix-product
identity, not a pointwise equality of the `D(a_i)`'s. The known pair `A,B`
is an explicit instance. Equality of **two** boundary evaluations, as in
the endpoint-tail lemma, is strictly stronger: it requires the scalar
products with the left endpoint removed and with the right endpoint removed
to agree simultaneously.

A possible algebraic proof of the endpoint-tail lemma would be a
"two-boundary rigidity" statement for products of the matrices `D(a)K`;
no such statement is proved here. The scalar products (1) alone lose matrix
information, so the two boundary equations must be used jointly.

## 4. Two alternative sufficient reductions

In case the endpoint-tail lemma is too strong, the following statements are
weaker in the sense that they use more data that is visibly present in the
full D1 deck.

### 4.1 Leaf-deck reduction

Let `L(T)` be the multiset of `P_{T-\ell}` over all leaves `ell` of `T`.
D1 gives `L(T)`. If the pair `(M(T),L(T))` determines a caterpillar, then D1
determines every caterpillar.

This uses all leaf cards, not just the two endpoint cards. The difficulty is
that deleting a leaf changes one `a_i` to `a_i-1`; the resulting multiset of
`P`'s may permute leaves belonging to different positions, and `P` itself
is not injective on caterpillars (`A,B`).

### 4.2 Full-card reduction

D1 gives every card. A sufficient statement is:

> If two caterpillars have the same multiset of pairs
> `((d(v),l(v)), P_{T-v}(x))` over all vertices, then they are isomorphic.

This is essentially a restatement of D1 completeness for caterpillars, but
it avoids the misleading impression that one can reconstruct by using only
one type of card. For an internal card (3) gives a product of two smaller
caterpillar polynomials; for a leaf card (4) gives a one-step decrement; for
an endpoint card (1) gives a single tail polynomial. A proof must coordinate
all three types.

## 5. Exact obstruction list

1. **Single-`P` obstruction.** `P` is not injective on caterpillars, and
   even `(M,P)` is not injective: `A=(2,2,0,1,1)` and
   `B=(2,0,1,2,1)` have equal `P` and equal `M`.
2. **Tail obstruction.** Removing an endpoint gives only `P` of the tail,
   not the isomorphism type or the paired multiset `M` of the tail. The
   example `A,B` shows that `P` alone cannot distinguish two non-isomorphic
   tails. The endpoint-tail lemma must therefore use both tails and/or more
   D1 data.
3. **Repeated-value obstruction.** If the internal multiset contains a value
   `a` several times, the pair `(a+2,a)` does not identify the **position**
   of a vertex. D1 only gives an unordered multiset of cards with that pair;
   formula (3) shows that their prefixes/suffixes differ.
4. **Product obstruction.** In (3), the two sides are products of two
   nonzero-degree caterpillar polynomials. The constant-term subtraction
   that worked for core length 4 (`2^d-2^a`) becomes a difference of two
   products of independent-set counts, with no known positivity or
   factorization argument that forces distinctness.

These are the precise gaps. No D1 collision was constructed, and no
endpoint-tail counterexample was found.

## 6. Status

| Result | Status |
|---|---|
| all spiders D1-determined | proved (previous report) |
| path polynomials `P_{P_m}` pairwise coprime | proved (previous report) |
| all trees of diameter `<= 4` | proved |
| caterpillars with core length `<= 4` | proved |
| endpoint-tail lemma | open; no proof, no counterexample here |
| all caterpillars | open; reduced to endpoint-tail lemma or 4.1/4.2 |
| D1 counterexample | none known |

No large-scale enumeration was used in this report.
