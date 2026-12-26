# D1 deck: first direct proof attempt

Date: 2026-12-23

This is a mathematics proof draft, not a Lean formalization. It proves a
strictly restricted version of D1 completeness and records where the obvious
induction stops. No claim is made about all trees or all graphs.

## 1. Definition and a first structural fact

For a finite simple graph `G`, let

\[
P_G(x)=\sum_{S\subseteq V(G)} x^{e(G[S])},
\]

where `e(G[S])` is the number of edges induced by `S`. The vertex-deleted
induced-edge-count deck is the multiset

\[
\mathcal D_1(G)=\{P_{G-v}(x):v\in V(G)\}.
\]

The maximum exponent appearing in `P_{G-v}` is `e(G-v)=m-d(v)`, where
`m=e(G)` and `d(v)` is the degree of `v`.

**Proposition 1.** For `n=|V(G)|>2`, `D1(G)` determines `n`, `m`, and the
degree sequence of `G`.

*Proof.* The number of cards is `n`. For each card `P_{G-v}`, let `M_v` be
its largest exponent. Then `M_v=m-d(v)`. Hence

\[
\sum_v M_v=nm-\sum_v d(v)=nm-2m=(n-2)m.
\]

Since `n>2`, this gives `m`, and then each `d(v)=m-M_v`. ∎

For `n=1,2` the deck is trivial; we ignore those cases below.

**Global convention.** The restricted reconstruction statements below
assume `n≥3`. This is essential: for `n=2`, `K2` and the empty graph `2K1`
have the same D1 deck `{2,2}`, so no statement without `n≥3` can be true
at `n=2` (the graph `K2` has one card `P_{K1}=2`; `2K1` also has two such
cards).

## 2. Restricted classes determined by D1

**Proposition 2 (complete multipartite graphs).** `D1(G)` determines `G` if
`G` is complete multipartite.

*Proof.* Let `a_s` be the number of parts of size `s`; there are `s a_s`
vertices of degree `n-s`. Hence the multiplicity `μ_{n-s}` of degree `n-s`
in the degree multiset is `μ_{n-s}=s a_s`, so `a_s=μ_{n-s}/s` is determined.
The complete multipartite graph with those part sizes is unique up to
isomorphism. ∎

**Proposition 3 (trees of diameter at most 3).** `D1(T)` determines a tree
`T` of diameter at most 3.

*Proof.* A tree with diameter at most 2 is a star. A tree with diameter 3 is
a double star: there are two adjacent vertices `u,v` with `a,b≥1` leaves
attached to them. The degree multiset is

\[
\{a+1,\ b+1,\ 1^{a+b}\}.
\]

D1 gives the degree multiset (Proposition 1), so it gives the unordered pair
`{a,b}`, which determines the double star up to isomorphism. ∎

**Proposition 4 (connected graphs with maximum degree at most 2).** `D1(G)`
determines a connected graph `G` with `Δ(G)≤2`.

*Proof.* Such a connected graph is a path or a cycle. D1 gives `n` and `m`
(Proposition 1); a path has `m=n-1`, and a cycle has `m=n`. ∎

**Proposition 5 (degree-sequence-determined graphs / unigraphs).** If a
simple graph `G` is uniquely determined up to isomorphism by its degree
sequence, then `D1(G)` determines `G`.

*Proof.* D1 determines the degree sequence by Proposition 1, so it
determines `G` whenever the degree sequence is a complete invariant. ∎

Examples covered: complete graphs, empty graphs, complete bipartite and
complete multipartite graphs, and all graphs whose degree sequence is
realizable by a unique unlabeled graph. (Threshold graphs are another known
unigraph family; their uniqueness is a standard separate theorem and is not
re-proved here.)

**Proposition 6 (D1 is strictly stronger than the degree sequence).** The
two n=6 trees `T1,T2` from §3 have the same degree sequence, but their D1
decks differ.

*Proof.* Both have degree sequence `(1,1,1,2,2,3)`. For `T1` the unique
degree-3 vertex has card

\[
P_{T_1-v}(x)=20+8x+4x^2,
\]

whereas for `T2` the unique degree-3 vertex has card

\[
P_{T_2-v}(x)=18+12x+2x^2.
\]

For each graph the degree-3 vertex is unique, so these cards are comparable
inside the respective deck and differ. ∎

## 4. A stronger invariant extracted from each card

This section records a proof contributed by the `d1-counterexample` team
(task-51); the independent audit is tracked in `team/d1-audit.md`.

For a tree `T` and a vertex `v`, let `l(v)` be the number of neighbours of
`v` which are leaves of `T`.

**Lemma 2.** For `n=|V(T)|>2`, the card `P_{T-v}` determines both
`d(v)` and `l(v)`: `d(v)=n-1-deg(P_{T-v})`, and the leading coefficient
of `P_{T-v}` is `2^{l(v)}`.

*Proof.* `F=T-v` is a forest with `e(F)=n-1-d(v)` edges, so its highest
exponent is `n-1-d(v)`. A subset `S` of `F` inducing all `e(F)` edges must
contain every component with at least two vertices completely; each
isolated component of `F` contributes two choices (empty or singleton).
The isolated components of `T-v` are exactly the leaf-neighbours of `v`
in `T`. Hence the leading coefficient is `2^{l(v)}`. ∎

Consequently `D1(T)` determines the paired multiset

\[
M(T)=\{(d(v),l(v)):v\in V(T)\}.
\]

**Theorem 3 (all diameter ≤4 trees; supersedes Propositions 7-9).** `D1(T)`
determines every tree `T` of diameter at most 4.

*Proof (diameter 4).* Let `c` be the center, `k=d(c)`, and let
`u_1,...,u_k` be its neighbours. Since `ecc(c)=2` and the diameter is 4,
each `u_i` has `a_i≥0` leaf-neighbours and no other vertices beyond them.
Thus `T` is determined by `k` and the multiset `{a_i}`. Let

\[
p=\#\{i:a_i>0\},\quad z=\#\{i:a_i=0\},\quad p+z=k.
\]

Diameter 4 requires leaves in two different branches, so `p≥2`.

In `M(T)`:

- a neighbor `u_i` with `a_i>0` contributes `(a_i+1,a_i)`, whose
  degree-minus-leaf-neighbour count is `1`;
- the center contributes `(k,z)`, with `k-z=p≥2`;
- every leaf contributes `(1,0)` (this includes neighbors with `a_i=0`),
  and these are the only entries with `(1,0)`.

Delete all copies of `(1,0)` from `M(T)`. The center is then the unique
remaining pair with `d-l≥2`; all other remaining pairs have `d-l=1`.
Hence `k` and `z` are recovered, and the remaining second coordinates
give the positive `a_i`; `z=k-p` gives the number of zero entries.
Therefore the full multiset `{a_i}` and the tree are determined.
The diameter ≤3 cases were already proved above. ∎

This proof does not require the center to have maximum degree, and it
subsumes Propositions 7-9 as special cases. (Note: `(1,0)` occurs
`A+z=n-1-p` times where `A=Σa_i` and `z` is the number of zero branches
(`A=n-1-k`); the
important fact is only that deleting all `(1,0)` leaves center plus
positive branches.)

## 4.1 Team extension: diameter 5 and short caterpillars

The following results are from the D1 team reports and were checked by the
independent audit `team/d1-audit2.md`.

**Theorem 4 (class of diameter-5 trees).** If `T,T'` are trees of diameter
5 and `D1(T)=D1(T')`, then `T≅T'` (and there is a finite reconstruction
algorithm).

*Proof sketch.* A diameter-5 tree has a central edge with two sides carrying
positive branch-leaf multisets `B_1,B_2`. The `(d,l)` labels identify the two
centers and recover the **union** `B=B_1⊎B_2`, not yet its split. Using one
center card `C_1`, subtract the known
`P_0=2^{z_1+z_2}∏_{b∈B}F_b`, change variables `y=1+x`, and use a
coefficient-by-coefficient peeling lemma to recover the signed exponents
`e_k^±` distinguishing whether `k∈B_1` or `k∈B_2`. This recovers the split
and hence the tree. The equal-label case is invariant under swapping the
two sides. The full proof and algorithm are in `team/d1-diameter5.md`.

**Theorem 5 (short caterpillars).** D1 determines every caterpillar whose
core path has length at most 4 (equivalently, the class of caterpillars of
diameter at most 5).

*Proof sketch.* `M(T)` recovers the endpoint and internal leaf-count
multisets. For core length 4 the only remaining ambiguity is
`(a,b,c,d)` versus `(a,c,b,d)` when `a≠d`; comparing the constant terms of
the uniquely identifiable `(b+2,b)` cards gives a difference
`2^d-2^a≠0`, so D1 distinguishes them. See `team/d1-caterpillars.md`.

**Theorem 6 (all spiders, class-relative).** D1 determines every spider up
to isomorphism.

*Proof sketch.* The hub card of a spider with leg lengths `l_i` is
`∏ p_{l_i}`, where `p_m=P_{P_m}`. The path polynomials are pairwise
coprime in `ℚ[x]` for `m≥2` (an algebraic characteristic-root argument is
in `team/d1-caterpillars2.md`), so the product determines the multiset of
`l_i≥2`; the degree/hub degree gives the number of legs, and the remaining
`p_1=2` factors give the number of length-1 legs. ∎

**Diameter 6 (partial; open).** The team reports `team/d1-diameter6.md` and
`team/d1-diameter6b.md` give the structural decomposition around the unique
center, correct card formulas, and explicit counterexamples showing that
`M(T)` alone can even fail to identify the center.

Early hope that `(M(T), P_{T-c})` determines the tree is **false**:
`team/d1-diameter6b.md` gives an explicit n=19 pair with the same `M(T)` and
the same center card but non-isomorphic (the two decks still differ). The
naive "admissible center card from M" criterion for identifying the center
card also has false positives in small classes. Thus those two proposed
reductions are dead.

However, `team/d1-diameter6c.md` extracts a new invariant from the constant
term of each card: `P_{T-v}(0)=i(T-v)`, the number of independent sets of
`T-v` (`i(H)`). In a diameter-6 tree, writing `T_i` for the branch rooted at
`v_i`, `A_i=∏(2^t+1)`, `B_i=2^{s_i}`, `X_i=A_i+B_i`, one has

- `i(T-c)=∏ X_i`;
- `i(T-v_i)=A_i·(∏ X_j)/X_i + ∏ A_j`;
- `i(T)=∏ X_i + ∏ A_i`.

Using this, the report proves the **full class G** (each branch has exactly
one positive depth-2 child, `k≥2`): for `k≥3`, the labels identify the
center, roots and positive child; the root-card constant term recovers the
paired value `2^{t_i}=s/(1-s)` for each root label group, so the pairing
`{(z_i,t_i)}` and the tree are uniquely recovered. `k=2` is the earlier
subclass. This strengthens and proves class G (where the earlier
`(M, center card)` reconstruction failed); full diameter-6 trees are still
open, with no D1 counterexample. The refined invariant
`M_1(T)={(d(v),l(v),P_{T-v}(0))}` separated all sampled diameter-6 trees
through n=14 — only exploratory evidence, not a proof.

`team/d1-diameter6d.md` strengthens class G to `G^0`: allow also "leaf
branches" `∅` in addition to `(0^{z_i},t_i)` with `t_i≥1`. If the number
`r` of long branches is at least 3 (so `r≥2` is exactly the diameter-6
condition), the labels identify the center as the unique `d-l≥3` entry and
recover `{z_i}`, `{t_i}`; the same constant-term decoding recovers the
pairing. The remaining `r=2, e≥1` subcase is still open. `M_1` was checked
on all diameter-6 trees through n=18 (21,667 trees, zero collisions), but
this is finite evidence, not a general proof.

`team/d1-diameter6e.md` proves another class H: every branch has exactly
two positive depth-2 children, `T_i=(0^{z_i},t_{i,1},t_{i,2})`. For `k=2`,
`k≥4`, and `k=3` with all `z_i≥1`, the labels identify the center; from the
root-card constant term `R_i` one gets

\[
2^{z_i}\frac{1-r_i}{r_i}=g(t_1)g(t_2),\qquad
g(t)=\frac{2^t}{2^t+1},\qquad r_i=\frac{R_i-P_A}{P_X}.
\]

The lemma `g(a)g(b)=g(c)g(d) ⇒ {a,b}={c,d}` is proved using 2-adic
valuations and uniqueness of binary expansion, so the pair of child sizes
is recovered. The remaining `k=3` case with some `z_i=0` is still only
checked computationally. For general `p` positive children, the same
method gives `∏_{j=1}^p g(t_{i,j})`; injectivity of this `p`-fold product is
proved only for `p=1,2`. Full diameter-6 trees remain open.

Audit correction (`team/d1-audit7.md`): in class H one must not read `k`
as the number of `d-l=3` labels — for `k=3` the center `(3,0)` also has
`d-l=3`, giving four such labels. The correct rule is: if a `d-l≥4` label
exists, `k` is that value; otherwise if a `d-l=2` label exists then `k=2`;
otherwise `k=3`. After this correction the class H theorem stands.
`team/d1-diameter6f.md` proves a `p=3` subcase of the `g`-product
injectivity (smallest element unique, or all equal), but cross-type cases,
`p≥4`, the `k=3,z_i=0` window and the `G^0` `r=2,e≥1` window remain open.

`team/d1-diameter6g.md` completes `p=3` injectivity (after the audit
correction in `team/d1-audit9.md`): for every positive triple, the product
`∏(1+2^{-t})` uniquely determines the multiset, using the 2-adic total
`S=-v_2(F-1)`, the associated binary-type quantity
`L=2^S(F-1-2^{-S})`, and a case split into `a<b≤c`, `a=b<c`, and all
equal. Applying this to the root-card constant term proves class `H_3`
(every branch has exactly three positive depth-2 children) for `k≠4`;
the `k=4` label-collision case is still open. The audit corrected the
claimed leading-bit formula for type I (`floor(log2 L)` is either
`b+c` or `b+c+1`); the corrected cross-type exclusion still proves P3.
Full diameter 6 remains open.

**Theorem G (arbitrary p; `team/d1-gproduct-general.md`, audited in
`team/d1-audit10.md`).** The map

\[
\{t_i\}\longmapsto \prod_i\left(1+2^{-t_i}\right)
\]

is injective on all finite multisets of positive integers, with no bound
on the size. Indeed, writing `F=N/2^S` with `S=Σt_i` and `N` odd,
`S=-v_2(F-1)` is read from `F`; equality of two products gives
`∏(2^t+1)^{c_t}=1`. By Bang–Zsigmondy, the only finite-support integer
relation among the odd numbers `2^t+1` is
`(2^1+1)^2=(2^3+1)`, i.e. `c_1=-2c_3` and all other exponents zero. But
then `Σ c_t t=c_3`, so equality of the `S` values forces `c_3=0`, hence
all `c_t=0`. The
standard Bang–Zsigmondy theorem is used, not re-proved here.

This removes the arithmetic obstruction for all `p`. Lemma L decodes the
positive depth-2 children of every diameter-6 branch from `(z_i,R_i,P_A,P_X)`.
Consequences:

- class `H_p` (every branch exactly `p` positive children) is proved for
  all `p≥1` when `k≠p+1`;
- the mixed class M, where every branch has `p_i≥1` positive children and
  all `z_i≥1`, is proved with no bound on the `p_i`;
- only the label-collision case `k=p+1` with some `z_i=0`, and remaining
  zero-branch/mixed cases, are left for diameter 6.

**Longer caterpillars (partial; open).** Beyond core length 4 is still
open. `team/d1-all-caterpillars.md` gives an exact sufficient reduction:
if two caterpillars with the same `M(T)` and the same multiset of endpoint
cards are isomorphic (the "endpoint-tail lemma"), then D1 determines all
caterpillars. It also gives a transfer-matrix expression for the ordered
caterpillar polynomial and records why the core-length-4 constant-term
argument does not immediately extend. The endpoint-tail lemma remains
unproved; no D1 counterexample is known.

`team/d1-caterpillars3.md` records a stronger obstruction: even `M(T)`
together with the full tree polynomial `P_T` can fail to determine a
caterpillar (explicit `(2,2,0,1,1)` versus `(2,0,1,2,1)`), although that
pair is separated by its endpoint-tail polynomials. The endpoint-tail lemma
remains the central open point.

`team/d1-caterpillars4.md` proves `L_2`: for caterpillars of core length at
most 2, `P_T` determines `M(T)` (double stars via the quadratic for
`{2^a,2^b}` and `P_T(0)`). It also proves a conditional promotion:
if `L_4` holds (`P_T⇒M(T)` for core length≤4), then D1 determines all
caterpillars of core length≤5. `L_3,L_4` remain open; the argument stops
at core length 6 because two middle values remain unordered.

`team/d1-caterpillars5.md` proves `L_3`: for every caterpillar of core
length 3, `P_T` alone determines `M(T)`. It uses the constant-term identity
for `T=(a,b,c)` and a 2-adic valuation argument reducing `b` to at most two
candidates, then rules out the second candidate by binary uniqueness and
recovers `{a,c}` from a quadratic. `L_4` is still open, so the conditional
promotion to core length≤5 is not yet unconditional.

`team/d1-caterpillars6.md` shows that the natural `L_3`-style invariants
do not extend naively to core length 4: the explicit pair
`(1,0,1,5)` and `(1,3,0,3)` has equal `S`, `P(0)`, `P(-1)` and
`[x^{n-3}]P` but different `M`. The full polynomials still differ, so this
is not an `L_4` counterexample; `L_4` and endpoint-tail remain open.

`team/d1-caterpillars7.md` proves a structural lemma for caterpillars
whose core leaf-counts are all positive: if `m=min a_i` and `t` is the
number of core vertices attaining `m`, then the lowest positive `u`-power
in `P_T(u-1)` has degree `m` and coefficient `t·2^{S-m}`. Thus `P_T`
determines the minimum core value and its multiplicity; in particular the
all-equal case of L4 is solved. General L4 still remains open.

`team/d1-caterpillars8.md` extends this to the next coefficient. If all
core values are positive, the minimum is `m`, and every other value is
strictly greater than `2m`, then

\[
[u^{2m}]P_T(u-1)=2^{S-2m}\left(\binom{t}{2}-2E_2\right),
\]

where `t` is the multiplicity of the minimum and `E_2` is the number of
edges among minimum-valued core vertices. This solves the L4 subcase
`t=3` with the unique larger value `L>2m`: the sign of the coefficient
(`-` if `L` is at an endpoint, `+` if internal) recovers the endpoint/
internal placement. Values equal to `2m`, `t=1,2`, and zero core entries
remain open.

All the statements above are **class-relative**: they say that if two trees
in the named class have the same D1, they are isomorphic. A cross-class
collision is not ruled out unless one also proves that D1 determines the
diameter (or the relevant class).

**Proposition 7 (subsumed by Theorem 3; a diameter-4 class).** Let `T` be a tree of diameter 4 whose
center has maximum degree (`deg(c)=Δ(T)`; ties are allowed). Then `D1(T)`
determines `T`.

*Proof.* Let the center have degree `k`, and write `a_1,...,a_k≥0` for the
numbers of leaves attached to its neighbors. Then

\[
n=1+k+\sum_i a_i,\qquad
D(T)=\{k\}\cup\{a_i+1:i=1,\dots,k\}\cup\{1^{\sum_i a_i}\}.
\]

D1 gives this degree multiset (Proposition 1). Since the center has maximum
degree, the numeric value `k=Δ(T)` is known. Remove one occurrence of `k`
from the multiset and remove exactly `L=n-1-k=A` copies of `1` (the leaves
attached to branches; `a_i=0` gives additional `1`s in the neighbor list
which stay); the remaining `k` values are exactly `a_1+1,...,a_k+1`.
Hence the multiset
`{a_i}` is recovered, and a diameter-4 tree is determined by `k` and the
multiset `{a_i}`. ∎

This covers, for example, the n=6 tree `T2` above (center degree 3, maximum
degree), but not `T1` (center degree 2 while a neighbor has degree 3).
Uniqueness of the maximum-degree vertex is not needed.

**Proposition 8 (unique admissible center degree).** Let `T` be a
diameter-4 tree. Suppose the degree multiset `D(T)` admits only one integer
`k` for which there is a multiset `{a_1,...,a_k}` of nonnegative integers
with

\[
D(T)=\{k\}\cup\{a_i+1\}_{i=1}^k\cup\{1^{\sum_i a_i}\}.
\]

Then `D1(T)` (indeed the degree sequence alone) determines `T`.

*Proof.* D1 gives `D(T)`. For the unique admissible `k`, remove one `k` and
then `n-1-k` copies of `1`; the remaining `k` numbers give the multiset
`{a_i+1}`, hence `{a_i}`. A diameter-4 tree is determined by `k` and
`{a_i}`. ∎

## 5. An explicit center-card matching conjecture

For a candidate `k` and its extracted `{a_i}`, define the predicted center
card

\[
C_k(x)=\prod_{i=1}^k F_{a_i}(x),\qquad F_a(x)=2^a+(1+x)^a.
\]

The true center gives `C_k=P_{T-c}`, so `C_k` is always a card in `D1(T)`.
The remaining question is whether a **wrong** admissible candidate can also
produce a card occurring in `D1(T)`.

**Conjecture (center-card matching).** For every diameter-4 tree, among the
admissible candidates `k` extracted from its degree multiset, exactly one
value of `k` has `C_k` appearing in `D1(T)`: the actual center degree.

A small exploratory check for all non-isomorphic diameter-4 trees through
n=11 (83 trees) found no counterexample. This is not a proof. If true, it
gives a finite reconstruction algorithm for diameter-4 trees from D1.

## 6. A new diameter-4 class: center degree 2 with two long branches

**Proposition 9 (subsumed by Theorem 3).** Let `T` be a diameter-4 tree whose center has degree 2
and whose two neighbors each have at least two leaves. Then `D1(T)`
determines `T`.

*Proof.* Write the two branch leaf counts as `a,b≥2`. The degree multiset
is

\[
\{2,\ a+1,\ b+1,\ 1^{a+b}\}.
\]

The center is the unique degree-2 vertex. Hence, among the cards in
`D1(T)`, there is exactly one card whose maximum exponent is `m-2` (the
card of the center). Remove the center: the two branches become the disjoint
union of two stars `K_{1,a}` and `K_{1,b}`, so this card is

\[
C_2(x)=F_a(x)F_b(x),\qquad F_r(x)=2^r+(1+x)^r.
\]

Its degree is `a+b`, and its constant term is

\[
C_2(0)=(2^a+1)(2^b+1)=2^{a+b}+2^a+2^b+1.
\]

Thus `D1(T)` gives `A=a+b=deg C_2` and

\[
2^a+2^b=C_2(0)-2^A-1.
\]

Since also `2^a 2^b=2^A`, the unordered pair `{a,b}` is determined as the
two roots `2^a,2^b` of `X^2-(2^a+2^b)X+2^A`. Taking base-two logarithms
gives the unordered pair `{a,b}`. A diameter-4 tree with center degree 2
is determined by that pair, so `T` is determined. ∎

This class is genuinely new relative to Proposition 7: both neighbors have
degree at least 3, so the center degree 2 is not a maximum-degree vertex
when `a,b≥2`.

## 3. Why the obvious strong version stalls

The degree sequence alone does **not** determine trees of diameter 4. For
`n=6`, the two non-isomorphic trees with edge sets

```
T1: (0,4)(1,0)(1,2)(1,3)(4,5)
T2: (0,3)(0,5)(1,0)(1,2)(3,4)
```

both have degree sequence `(1,1,1,2,2,3)` and diameter 4. Thus any proof for
diameter 4 must extract more from the polynomial cards than the degree
sequence.

For a diameter-4 tree, let `c` be its center, of degree `k`, and let
`a_1,...,a_k≥0` be the numbers of leaves attached to its neighbors. Then
`T-c` is a disjoint union of stars `K_{1,a_i}`, so

\[
P_{T-c}(x)=\prod_{i=1}^{k}\bigl(2^{a_i}+(1+x)^{a_i}\bigr).
\]

This factorization cannot be read off by simply knowing the degree of one
card: the center need not be the unique vertex of its degree, and the
factors `2^a+(1+x)^a` are not generally irreducible (for example
`2^3+(1+x)^3=(x+3)(x^2+3)`). The center card may still be identifiable from
the full deck, but proving that is already a nontrivial reconstruction step.

## 4. Status

- Propositions 1-4 are proved here (non-formalized).
- D1 completeness for all trees and all simple graphs remains open in this
  project; no proof was obtained.
- The finite checks (all simple graphs through n=9, all trees through n=17)
  are evidence, not a substitute for a proof.
