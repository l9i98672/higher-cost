# D1 deck: all caterpillars, an exact reduction and remaining obstruction

Date: 2026-12-23  
Author: `d1-counterexample` (team task-59)  
Scope: finite simple graphs; `D1(G)` is the multiset of
`P_{G-v}(x) = sum_{S subseteq V(G-v)} x^{e(G-v)[S]}`.

## 0. Status

- **All caterpillars are not yet proved D1-determined, and no D1
  counterexample was found.**
- This report isolates an exact sufficient statement, the **endpoint-tail
  lemma**, and proves that it would imply D1 completeness for all
  caterpillars. Thus the remaining gap is a single well-stated reconstruction
  lemma, not an unspecified search problem.
- We also give the transfer-matrix representation of `P_T` for a caterpillar.
  It makes the order-sensitive nature of the full card polynomials explicit
  and explains why the previously proved cases (core length `<= 4`) do not
  extend by the same constant-term trick.
- No large-scale enumeration was used. Only previously established tiny
  examples are cited.

## 1. Caterpillar encoding and what D1 already gives

For `r >= 2`, a caterpillar with core path `v_1,...,v_r` is encoded by
\[
(a_1,\ldots,a_r),\qquad a_1,a_r\ge 1,\quad a_i\ge 0\ (2\le i\le r),
\]
where `a_i` leaves are attached to `v_i`; the tree is determined by the
sequence up to reversal. For some formulas it is convenient to allow a
zero entry at an end as well; this simply makes that end vertex a leaf and
does not change the tree.

Let `l(v)` be the number of leaf neighbours of `v`. D1 gives
\[
M(T)=\{(d(v),l(v)):v\in V(T)\}.
\]
For a caterpillar this means:

- the two endpoints contribute `(a_1+1,a_1)` and `(a_r+1,a_r)`, i.e. pairs
  with `d-l=1` and `d>=2`;
- the internal core vertices contribute `(a_i+2,a_i)`, i.e. pairs with
  `d-l=2`;
- the leaves contribute `(1,0)`.

Thus D1 knows the unordered endpoint multiset `{a_1,a_r}` and the multiset
`{a_2,...,a_{r-1}}` of internal values. It does **not** know the order of
the internal values.

## 2. The endpoint-tail invariant and the exact reduction

Define the **endpoint-tail invariant**
\[
E(T)=\bigl(M(T),\ \{C_1(T),C_r(T)\}\bigr),
\]
where `C_1(T)` and `C_r(T)` are the two endpoint cards (taken as a multiset),
i.e. the cards belonging to the two vertices of `T` whose pair `(d,l)`
satisfies `d-l=1`, `d>=2`. These vertices are identified from D1 itself.

For `T=(a_1,...,a_r)`, deleting the endpoint `v_1` leaves the disjoint union
of `a_1` isolated vertices (the leaf neighbours of `v_1`) and the caterpillar
on `v_2,...,v_r` with its attached leaves. Therefore
\[
C_1(T)=2^{a_1}F(a_2,\ldots,a_r), \tag{1}
\]
where `F(a_2,...,a_r)` denotes the `P`-polynomial of that remaining
caterpillar (with `a_2=0` allowed). Similarly
\[
C_r(T)=2^{a_r}F(a_1,\ldots,a_{r-1}). \tag{2}
\]
These equations are exact; no information about the internal ordering is
lost or added here.

**Endpoint-tail lemma (open).** If two caterpillars `T,T'` satisfy
\[
E(T)=E(T'),
\]
then `T` and `T'` are isomorphic.

**Proposition 1 (reduction).** If the endpoint-tail lemma holds, then D1
determines every caterpillar.

*Proof.* Suppose `D1(T)=D1(T')` for caterpillars `T,T'`. D1 determines
`M(T)=M(T')` by Lemma 1 of [d1-counterexample.md](d1-counterexample.md).
Moreover, the cards corresponding to pairs `(d,l)` with `d-l=1`, `d>=2`
form a submultiset of the D1 deck and are therefore equal for `T,T'`.
Hence `E(T)=E(T')`, and the endpoint-tail lemma gives `T isomorphic to T'`. ∎

Thus the remaining problem is exactly to prove (or refute) injectivity of
`E` on caterpillars.

## 3. Transfer-matrix form of a caterpillar polynomial

The full polynomial of a caterpillar is a product of `2x2` matrices. This
exhibits both its order-sensitivity and the source of accidental
`P`-collisions.

Put `u=1+x` and define, for `a>=0`,
\[
D(a)=\begin{pmatrix}u^a&0\\0&2^a\end{pmatrix},\qquad
K=\begin{pmatrix}x&1\\1&1\end{pmatrix},
\]
and let `e=(1,1)^T`. For the sequence `(a_1,...,a_r)` one has
\[
F(a_1,\ldots,a_r)
=e^T D(a_1)K D(a_2)K\cdots K D(a_r)e. \tag{3}
\]
This follows by the rooted-tree recursion: after changing the state vector
to `(G_v,H_v)` with `H_v=P_v-G_v`, each spine vertex acts by
\[
N(a)=D(a)K,
\]
and the terminal vector is `e`. For `r=2`, (3) is exactly the double-star
formula from [d1-caterpillars.md](d1-caterpillars.md).

Consequences:

- For an endpoint `v_1`, (1) is the first factor removed from the matrix
  product: `F(a_2,...,a_r)` is still a product of the same kind.
- For an internal `v_i`, deleting it splits the matrix product into two
  independent products:
  \[
  P_{T-v_i}(x)=2^{a_i}F(a_1,\ldots,a_{i-1})F(a_{i+1},\ldots,a_r). \tag{4}
  \]
  Here the `2^{a_i}` factor comes from the `a_i` leaves of `v_i` becoming
  isolated vertices.
- A leaf at position `i` has card `F(a_1,...,a_i-1,...,a_r)`.
- The factors in (4) are not roots of a fixed finite-type algebra from which
  their order could simply be read off; `F` is itself the same polynomial
  problem one dimension lower.

## 4. Why the obvious routes stop

### 4.1 A single tail polynomial does not determine the tail

For caterpillars,
\[
A=(2,2,0,1,1),\qquad B=(2,0,1,2,1)
\]
satisfy `P_A=P_B` (see [d1-counterexample.md](d1-counterexample.md)).
They have the same `M` and the same endpoint multiset, yet are
non-isomorphic. Hence the endpoint card `2^cP_A=2^cP_B` of
`(c,2,2,0,1,1)` and `(c,2,0,1,2,1)` cannot distinguish the two suffixes.

This does **not** refute the endpoint-tail lemma: for the pair `A,B`, the
other endpoint-tail polynomials are different. It shows exactly why the
lemma must use both endpoint cards (or the full D1 deck), not one peeled
card.

### 4.2 Internal cards are not automatically labelled when values repeat

The pair `(d,l)=(a_i+2,a_i)` labels the **value** `a_i`, not the position of
`v_i`. If the internal multiset contains the same value `a` several times,
then D1 gives several cards with the same pair `(a+2,a)` and does not say
which occurrence is the first one on the spine. Formula (4) shows that they
generally have different factorizations. To use (4) recursively one would
need either:

- a way to identify the card of the leftmost/rightmost occurrence of each
  internal value, or
- a proof that the resulting ambiguity is always resolved by the remaining
  cards.

This is the second, more technical, gap in an induction based on (4).
Degree or leading-coefficient data only recovers `a_i` and `l(v_i)=a_i`;
it does not distinguish occurrences.

### 4.3 `P` does not generally determine `M`

For trees (outside the caterpillar class), `P` is not enough to recover
`M(T)`: the order-10 pair from [d1-counterexample.md](d1-counterexample.md)
has equal `P` polynomials but different paired degree/leaf-neighbour
multisets. Therefore an endpoint card cannot in general be converted into
`M` of the tail by a universal lemma `P => M`. A proof for caterpillars
must use caterpillar-specific structure.

Whether `P` determines `M` *within* the caterpillar class is a separate open
question; the known order-11 collision `A,B` has the same `M`, so it does not
settle that question either.

### 4.4 Why the core-length-4 constant trick does not iterate

For `T=(a,b,c,d)` with `a != d`, the only ambiguity was
`(a,b,c,d) <-> (a,c,b,d)`, and the unique `(b+2,b)`-card had constant term
after removing `2^b` equal to
\[
(2^a+1)P_{DS(c,d)}(0),\qquad P_{DS(c,d)}(0)=2^{c+d}+2^d+2^c.
\]
The difference between the two candidates was `2^d-2^a`. For `r>=5` a
deleted internal vertex leaves two nontrivial prefix/suffix caterpillars, so
the corresponding constant-term comparison is a product of two independent
set counts, not a difference of the above one-variable form. The matrix
formula (4) explains why: the two sides are genuinely separate factors.

## 5. Refined open questions

In decreasing strength:

1. **Endpoint-tail lemma** (Section 2): `E(T)` determines a caterpillar.
   By Proposition 1 this suffices for all caterpillars.
2. **Tail-M lemma within caterpillars:** for a caterpillar `H`, does
   `P_H` determine `M(H)`? If true, one can at least read `M` of `S_2` from
   the endpoint card, and perhaps obtain an induction using (4).
3. **Card-labelling lemma:** if a value `a` occurs at an internal vertex
   `v_i`, is the card belonging to the leftmost occurrence characterized by
   a divisibility/factorization property such as divisibility by
   `F(a_1,...,a_{i-1})2^a`?
4. Or an explicit pair of non-isomorphic caterpillars with equal D1 deck.

None of 1-4 was proved or disproved here. The previously established
results remain:

| Class | Status |
|---|---|
| all spiders | proved (task-57) |
| pairwise coprimality of path polynomials | proved (task-57) |
| all trees of diameter `<= 4` | proved |
| caterpillars with core length `<= 4` (`diameter <= 5`) | proved |
| all caterpillars | reduced to the endpoint-tail lemma; open |
| D1 counterexample | none known |

No large-scale enumeration was used in this report.
