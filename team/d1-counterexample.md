# D1 deck: all diameter-4 trees, and a failure of `P`-based leaf induction

Date: 2026-12-23  
Author: `d1-counterexample` (team task-51)  
Scope: finite simple graphs, `D1(G) = {P_{G-v}(x) : v in V(G)}` as a multiset.

## 0. Summary

- **Main result.** `D1(T)` determines every tree `T` of diameter at most 4. The new part is all diameter-4 trees without assuming that the center has maximum degree; this subsumes Propositions 7-9 of `D1_DECK_PROOF_ATTEMPT.md`.
- **No D1 counterexample** was constructed. The theorem below is structural and uses no search.
- **A naive leaf-card induction nevertheless has a real obstruction.** The polynomial `P_H` alone does not determine a forest/tree: there are non-isomorphic trees with equal `P` at `n=10`, and even non-isomorphic caterpillars with equal `P` at `n=11`. These are tiny explicit examples, not results of a large enumeration. They are not D1 collisions: D1 distinguishes both pairs.
- The diameter-4 proof only needs part of D1, namely the multiset of pairs `(degree, number of leaf neighbours)`. That reduced invariant is *not* enough for general caterpillars (tiny example in Section 4).

## 1. What D1 tells us about leaf neighbours

For a tree `T` and a vertex `v`, let `l(v)` be the number of leaf neighbours of `v` in `T`.

**Lemma 1.** For `n = |V(T)| > 2`, the card `P_{T-v}` determines both `d(v)` and `l(v)`.

*Proof.* The largest exponent in `P_{T-v}` is
`e(T-v) = n-1-d(v)`, so `d(v)` is read from the card. We claim that the
leading coefficient of `P_{T-v}` is `2^{l(v)}`.

Indeed, `F = T-v` is a forest, and its largest exponent is `e(F)`. The
leading coefficient of `P_F` counts vertex subsets `S` of `F` that induce
`e(F)` edges. For a tree component `C` of `F`:

- if `|C| >= 2`, the only subset of `C` inducing `|C|-1` edges is `V(C)` itself;
- if `|C| = 1`, both the empty set and the singleton induce `0` edges, giving two choices.

Consequently the leading coefficient is `2^i`, where `i` is the number of
isolated components of `F`. A component of `T-v` corresponding to a neighbour
`u` of `v` is isolated exactly when `u` is a leaf in `T`. Thus `i = l(v)` and
the claim follows. ∎

Hence D1 determines the **paired multiset**
\[
M(T)=\{(d(v),l(v)):v\in V(T)\},
\]
not merely the degree multiset. The proof of the main theorem only uses `M(T)`.

## 2. Main theorem: every diameter-4 tree is D1-recoverable

**Theorem 2.** Let `T` be a finite tree of diameter 4. Then `D1(T)` determines `T` up to isomorphism.

*Proof.* Let `c` be the unique center of `T` and put `k = d(c)`. The
neighbours of `c` are `u_1,...,u_k`. Since `diam(T) = 4` and `ecc(c) = 2`,
every further vertex has distance 2 from `c`, so each `u_i` has only leaves
among its other neighbours. Let `a_i >= 0` be the number of leaves attached to
`u_i`. Thus `T` is determined by `k` and the unordered multiset `{a_1,...,a_k}`.

Set
\[
p=\#\{i:a_i>0\},\qquad z=\#\{i:a_i=0\}=k-p,\qquad A=\sum_{i=1}^k a_i.
\]
Because the diameter is exactly 4, there must be leaves in two different
branches, so **`p >= 2`**. (If `p <= 1`, the diameter is at most 3.)

Now list the pairs `(d(v),l(v))` contributing to `M(T)`:

1. For every `i` with `a_i>0`, the vertex `u_i` has degree `a_i+1` and exactly
   `a_i` leaf neighbours. It contributes `(a_i+1,a_i)`.
2. The center `c` contributes `(k,z)`.
3. Every leaf contributes `(1,0)`. Also a neighbour `u_i` with `a_i=0` is
   itself a leaf and contributes `(1,0)`. Thus the total number of copies of
   `(1,0)` is `A+z = n-1-k`.

Delete all copies of `(1,0)` from `M(T)` and call the remaining multiset `R`.
Then
\[
R=\{(a_i+1,a_i):a_i>0\}\cup\{(k,z)\}.
\]
For every element arising from a branch with `a_i>0`,
\[
(a_i+1)-a_i=1.
\]
For the center,
\[
(k,z)=(p+z,z)\quad\text{has}\quad k-z=p\ge 2.
\]
Therefore **`(k,z)` is uniquely recognizable as the unique element `(d,l)` of
`R` with `d-l >= 2`** (and in fact `d-l=p`).

Once `(k,z)` is found, the remaining `p` elements of `R` are the multiset
`\{(a_i+1,a_i):a_i>0\}`. Their second coordinates give all positive values
`a_i`, and `z=k-p` gives the number of zero values. Hence D1 recovers `k` and
the complete multiset `{a_1,...,a_k}`, and therefore determines the tree `T`. ∎

Combining Theorem 2 with the already-proved diameter `<= 3` cases gives:

**Corollary 3.** D1 determines every tree of diameter at most 4.

This includes all cases where the center is not a maximum-degree vertex. For
example, if `k=3` and `(a_1,a_2,a_3)=(2,1,0)`, then the neighbor pairs include
`(3,2)` (same degree as the center) and the center `(k,z)=(3,1)` is still the
unique pair with `d-l=2`.

## 3. The obstruction to `P`-determines-the-card leaf induction

A tempting leaf-card induction is:

> D1 gives the leaf cards `P_{T-ell}`; if `P_H` determines a forest `H`, then D1 gives the usual vertex-deleted tree cards, and reconstruction follows.

The hypothesis is false already for tiny trees. The following witnesses were
verified by direct subset counting (`2^10` and `2^11` subsets), not exhaustive
search.

### 3.1 Two non-isomorphic trees of order 10 with equal `P`

Use vertices `1,...,10`.

Tree `A`:
```
(1,2), (1,7), (1,10), (2,3), (2,6), (3,4), (4,5), (7,8), (8,9)
```
(Delete its four leaves; the remaining six vertices induce a path, so `A` is a
caterpillar.)

Tree `B`:
```
(1,2), (1,8), (2,3), (2,6), (3,4), (3,5), (6,7), (8,9), (9,10)
```
(Deleting its four leaves leaves a vertex of degree 3 in the induced core, so
`B` is not a caterpillar and `A,B` are non-isomorphic.)

Both have the same degree sequence `(3,3,2,2,2,2,1,1,1,1)` and
\[
P_A(x)=P_B(x)
=160+233x+232x^2+172x^3+116x^4+62x^5+32x^6+12x^7+4x^8+x^9.
\]
However their D1 decks differ, already through the paired leaf-neighbour data:
`M(A)` contains two copies of `(3,1)`, while `M(B)` contains `(3,0)` and
`(3,2)`. Thus this is **not** a D1 collision; it only refutes identification of
a card from its single polynomial `P`.

### 3.2 Even among caterpillars, `P` is not injective (order 11)

Represent a caterpillar by the numbers `(a_1,...,a_r)` of leaves attached to
the consecutive vertices of its core path, with endpoints positive, taken up to
reversal. Consider
\[
A=(2,2,0,1,1),\qquad B=(2,0,1,2,1).
\]
They are non-isomorphic because the sequences are not reversals of one another.
Both have `11` vertices, and a direct subset count gives
\[
P_A(x)=P_B(x)
=312+408x+415x^2+342x^3+254x^4+162x^5+88x^6+42x^7+18x^8+6x^9+x^{10}.
\]
They are still not a D1 collision. In both trees the unique degree-4 vertex has
the card degree `6`; for `A` that card is
\[
(280,292,228,136,64,20,4),
\]
while for `B` it is
\[
(276,296,236,128,60,24,4)
\]
(coefficients in ascending powers of `x`). Thus D1 separates them, but the
single polynomial cannot identify the leaf-deleted tree. This blocks any proof
that simply interprets each polynomial card as a rooted/forest isomorphism
class.

## 4. Why the diameter-4 argument does not immediately cover caterpillars

The proof of Theorem 2 only used `M(T)`. Even for caterpillars, `M(T)` does not
determine the tree. For instance, the two caterpillars
\[
(1,0,2,3),\qquad (1,2,0,3)
\]
both have `10` vertices, are not reversals of one another, and have the same
paired multiset
\[
(4,3)+(4,2)+(2,1)+(2,0)+6(1,0).
\]
In general `M(T)` recovers the *multisets* of endpoint and internal leaf
attachments of a caterpillar, but not their order along the spine. Therefore
any proof for all caterpillars must use strictly more of D1 than `M(T)`; the
order-sensitive information is present in the full card polynomials, but the
`P`-collision in Section 3.2 shows that extracting it requires more than
treating `P` as an isomorphism invariant of a single card.

## 5. Status

- Proved: D1 determines all trees of diameter at most 4 (Theorem 2 and
  Corollary 3). This is a non-computational proof.
- Not achieved: a D1 counterexample, or D1 completeness for all spiders or all
  caterpillars. No large-scale search was run for this report.
- Exact finite witnesses: `P` is not injective on trees at `n=10` and on
  caterpillars at `n=11`; both are separated by D1. `M` is not injective on
  caterpillars already at `n=10`.
- A proof for all caterpillars/spiders would need an order-sensitive invariant
  extracted from the full D1 deck; the small examples above identify exactly
  where the obvious single-polynomial and paired-degree abstractions stop.
