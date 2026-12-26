# D1 deck: caterpillars with a short core, and a reduction for spiders

Date: 2026-12-23  
Author: `d1-counterexample` (team task-54)  
Scope: finite simple graphs; `D1(G)` is the multiset of
`P_{G-v}(x) = sum_{S subseteq V(G-v)} x^{e(G-v)[S]}`.

## 0. Summary

- **New theorem (Theorem A).** D1 determines every caterpillar whose non-leaf
  core is a path on at most 4 vertices. Equivalently, D1 determines every
  caterpillar of diameter at most 5. The new case is core length 4 (diameter
  5), which extends the previous diameter-4 theorem for all trees.
- The proof is elementary and purely algebraic. It uses the paired invariant
  `M(T) = {(d(v), l(v))}` (degree and number of leaf neighbours) and the
  constant term of one uniquely identifiable card. No search was used.
- **Spiders:** D1 completeness for all spiders is reduced to an explicit
  algebraic statement about path polynomials: the product
  `prod_i P_{P_{ell_i}}` should determine the multiset `{ell_i}`. A sufficient
  condition is pairwise coprimality of `P_{P_m}` for `m >= 2`; this lemma is
  not proved here.
- **Remaining obstruction.** For caterpillars with core length `>= 5`, `M(T)`
  leaves several possible orders of the internal leaf counts. Deleting an
  internal core vertex produces a product of two nontrivial caterpillar
  polynomials, and the simple constant-term comparison from the length-4
  proof no longer gives a single linear factor. Endpoint peeling also meets a
  genuine `P`-collision at order 11. No D1 counterexample was found.

## 1. Preliminaries

Let `T` be a tree and `l(v)` the number of leaf neighbours of `v`. We use the
fact proved in [d1-counterexample.md](d1-counterexample.md):

**Lemma 1.** For `n = |V(T)| > 2`, each card `P_{T-v}` determines both `d(v)`
and `l(v)`. Hence D1 determines the paired multiset
\[
M(T)=\{(d(v),l(v)):v\in V(T)\}.
\]

Indeed, `deg P_{T-v} = n-1-d(v)`, and the leading coefficient of `P_{T-v}`
is `2^{l(v)}` (isolated components of `T-v` correspond to leaf neighbours
of `v`).

Recall the notation for caterpillars. For `r >= 2`, a caterpillar with core
path `v_1,...,v_r` is encoded by
\[
(a_1,\ldots,a_r),\qquad a_1,a_r\ge 1,\quad a_i\ge 0\ (2\le i\le r),
\]
where `a_i` leaves are attached to `v_i`. The tree is determined by this
sequence up to reversal. A star is the case `r=1`.

For a caterpillar with `r >= 2`, the pairs in `M(T)` are:

- endpoints `v_1,v_r`: `(a_1+1,a_1)`, `(a_r+1,a_r)`, both with `d-l=1`;
- internal core vertices: `(a_i+2,a_i)`, with `d-l=2`;
- leaves: `(1,0)`.

Thus D1 recovers the unordered pair `{a_1,a_r}` and the multiset
`{a_2,...,a_{r-1}}`.

## 2. Theorem A: caterpillars with at most four core vertices

**Theorem A.** Let `T` be a caterpillar with at most four non-leaf vertices.
Then `D1(T)` determines `T` up to isomorphism.

*Proof.* For `r=1`, `T` is a star. For `r=2`, the two endpoint leaf counts
form an unordered pair determined by `M(T)` (this is the double-star case).
For `r=3`, `M(T)` gives the unordered endpoint pair `{a_1,a_3}` together with
the single internal number `a_2`, so it determines the sequence up to reversal.

It remains to treat `r=4`. Write
\[
T=(a,b,c,d),\qquad a,d\ge 1,\quad b,c\ge 0.
\]
Let `T'` be another caterpillar with the same `M`. Then `T'` has the same
unordered endpoints `{a,d}` and the same unordered internal multiset `{b,c}`.

If `a=d`, then swapping `b,c` gives the reversal of `(a,b,c,a)`, so `T'` is
isomorphic to `T`. Hence assume from now on that **`a != d`**. Orient `T'`
so that its first endpoint has value `a` and its last endpoint has value `d`;
then
\[
T'=(a,b',c',d),\qquad \{b',c'\}=\{b,c\}.
\]
If `b=c`, then `T'=T`. The only remaining case is `b != c` and
\[
T=(a,b,c,d),\qquad T'=(a,c,b,d).
\]

Consider the pair `(b+2,b)`. Since `b != c`, and endpoint pairs have
`d-l=1` while this pair has `d-l=2`, there is exactly one vertex with this
pair in `T` (the second core vertex), and exactly one in `T'` (the third core
vertex). Thus D1 singles out the corresponding two cards, and we may compare
their constant terms.

We need two elementary card polynomials.

1. For the star `K_{1,a}`, put `F_a(x)=P_{K_{1,a}}(x)`. Splitting into
   subsets containing or avoiding the center gives
   \[
   F_a(x)=2^a+(1+x)^a,\qquad F_a(0)=2^a+1.
   \]

2. Let `DS(c,d)` be the double-star obtained from an edge `uv` by attaching
   `c` leaves to `u` and `d` leaves to `v`. Splitting by which of `u,v` are
   chosen gives
   \[
   P_{DS(c,d)}(x)
   =2^{c+d}+2^d(1+x)^c+2^c(1+x)^d+x(1+x)^{c+d},
   \]
   and therefore
   \[
   P_{DS(c,d)}(0)=2^{c+d}+2^d+2^c.
   \]

Deleting the unique `(b+2,b)`-vertex from `T` leaves:

- a star `K_{1,a}` (the endpoint `v_1` with its leaves);
- a double-star `DS(c,d)` (vertices `v_3,v_4` with their leaves);
- `b` isolated former leaves of `v_2`.

Hence its card polynomial `C_T` satisfies
\[
C_T(x)=2^b F_a(x)\,P_{DS(c,d)}(x).
\]
In `T'=(a,c,b,d)`, the unique `(b+2,b)`-vertex is the third core vertex.
Deleting it leaves a double-star `DS(a,c)`, a star `K_{1,d}`, and `b`
isolated leaves. Thus
\[
C_{T'}(x)=2^b P_{DS(a,c)}(x)\,F_d(x).
\]

Put `A=2^a`, `B=2^c`, `D=2^d`. Using the constant terms above,
\[
2^{-b}C_T(0)=(A+1)(BD+D+B),
\]
\[
2^{-b}C_{T'}(0)=(D+1)(AB+A+B).
\]
Subtracting,
\[
2^{-b}\bigl(C_T(0)-C_{T'}(0)\bigr)
=(A+1)(BD+D+B)-(D+1)(AB+A+B)
=D-A=2^d-2^a.
\]
Since `a != d`, this is nonzero. Therefore the two uniquely identified cards
have different constant terms, so `D1(T) != D1(T')`. The only remaining
possibility with the same deck is `T'` isomorphic to `T`. ∎

**Corollary A'.** D1 determines every caterpillar of diameter at most 5.

Indeed, for `r >= 2` the diameter of the caterpillar encoded by
`(a_1,...,a_r)` is `r+1` (the path between a leaf at `v_1` and a leaf at
`v_r` has length `(r-1)+2`), and `r=1` gives stars. Core length `r <= 4`
is therefore exactly diameter `<= 5` within the caterpillar class.

## 3. Spiders and path polynomials

A spider has at most one vertex of degree `>= 3`; call it the hub `h` and let
its degree be `k`. If `k <= 2`, the tree is a path and is already determined
by `n` and `e`. Assume `k >= 3`. Then the hub is the unique vertex of degree
`k`, and the tree is described by the positive integers
\[
(\ell_1,\ldots,\ell_k),\qquad n=1+\sum_{i=1}^k \ell_i,
\]
the lengths of the `k` legs in vertices.

Let `p_m(x)=P_{P_m}(x)` be the polynomial of the path on `m` vertices. Deleting
the hub removes the whole tree, leaving the disjoint union of `k` paths, so
\[
P_{T-h}(x)=\prod_{i=1}^k p_{\ell_i}(x).
\]
Because the hub is the unique degree-`k` vertex, its card is the unique card
of degree `n-1-k` (as a polynomial in `x`). Thus D1 contains the product
`prod_i p_{\ell_i}`.

**Lemma 2 (path-polynomial product uniqueness; not proved here).** If two
finite multisets of positive integers `(\ell_i)` and `(m_j)` with equal
cardinality satisfy
\[
\prod_i p_{\ell_i}(x)=\prod_j p_{m_j}(x),
\]
then the multisets are equal.

**Theorem B (conditional).** If Lemma 2 holds, then D1 determines every
spider.

*Proof.* D1 gives `n`, `k`, and the hub card `prod_i p_{\ell_i}`. Lemma 2
recovers the multiset of leg lengths, which determines the spider. ∎

A sufficient condition for Lemma 2 is that the polynomials `p_2,p_3,...` are
pairwise coprime in `Q[x]`. Each `p_m` with `m >= 2` is monic of degree
`m-1`, and the path-polynomials satisfy
\[
p_0=1,\qquad p_1=2,\qquad
p_m=(1+x)p_{m-1}+(1-x)p_{m-2}\quad(m\ge 2).
\]
The recurrence follows by applying the leaf-deletion identity
\[
P_H=(1+x)P_{H-\ell}+(1-x)P_{H-\{\ell,p\}}
\]
to an end leaf `ell` and its neighbour `p` of a path. For example,
`p_2=x+3`, `p_3=x^2+2x+5`, `p_4=x^3+2x^2+5x+8`. Pairwise coprimality of
these polynomials would give Lemma 2 by unique factorization. This coprimality
is the precise algebraic point not established in this report.

## 4. Where the argument stops

### 4.1 `M(T)` leaves the internal order undetermined

For a general caterpillar, `M(T)` only gives the multiset of internal leaf
counts. For example the two caterpillars
\[
(1,0,2,3)\quad\text{and}\quad(1,2,0,3)
\]
are not reversals and have the same `M(T)`:
\[
(4,3)+(4,2)+(2,1)+(2,0)+6(1,0).
\]
The length-4 proof succeeds because two internal positions admit only the
swap `(a,b,c,d) <-> (a,c,b,d)`, and a single uniquely identified card has
constant term whose difference is the simple quantity `2^d-2^a`. For `r >= 5`
there are more permutations, and deleting a unique internal vertex gives a
product `C_left * C_right * 2^b` of two nontrivial caterpillar polynomials.
The resulting constant-term comparison is a product of two prefix/suffix
terms, not a one-term difference, so the same argument does not directly
generalize.

Already for `r=5`, for instance,
\[
(1,0,1,2,3)\quad\text{and}\quad(1,1,0,2,3)
\]
have the same endpoints and the same internal multiset `{0,1,2}`, but are not
reversals.

### 4.2 `P`-collisions block endpoint peeling by a single card

If a caterpillar has endpoint value `a_1=a` and suffix `S` after removing
`v_1`, then the card of `v_1` is
\[
2^a P_S(x).
\]
Thus a natural induction would read `P_S` from the endpoint card and recurse.
This fails because `P` does not determine a caterpillar. From the previous
report, the two non-isomorphic caterpillars
\[
A=(2,2,0,1,1),\qquad B=(2,0,1,2,1)
\]
satisfy
\[
P_A(x)=P_B(x)
=312+408x+415x^2+342x^3+254x^4+162x^5+88x^6+42x^7+18x^8+6x^9+x^{10}.
\]
Consequently, for `T_A=(c,2,2,0,1,1)` and `T_B=(c,2,0,1,2,1)` the endpoint
cards `2^c P_A` and `2^c P_B` are equal, so the endpoint card cannot tell the
two suffixes apart. These particular `T_A,T_B` are still distinguished by
their other cards (and are not a D1 collision); the example isolates the
exact failure of the endpoint-peeling step.

### 4.3 Status table

| Class | Status |
|---|---|
| all trees of diameter `<= 4` | proved (previous report) |
| caterpillars with core length `<= 4` (diameter `<= 5`) | **proved here** |
| all caterpillars (core length `>= 5`) | open |
| all spiders | reduced to Lemma 2; sufficient: pairwise coprime path polynomials |
| D1 counterexample | none constructed |

No large-scale enumeration was used for this report. The remaining open cases
would require an order-sensitive invariant beyond `M(T)` and beyond the single
card-polynomial `P`; Sections 4.1 and 4.2 record the two exact points where
the present elementary arguments stop.
