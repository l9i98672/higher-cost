# Originality search round 1 (2026-12-23)

This note records the first literature + finite-search pass on the candidate
problems in [ORIGINALITY.md](ORIGINALITY.md). It is a negative/qualifying
result: none of the candidates is yet a new theorem claim.

## 1. C1 (power-set lifting of abstract interpretations): prior art found

The generic question "does abstract interpretation lift to the powerset?" is
not new. Direct prior work:

- G. Filé, F. Ranzato, *Improving Abstract Interpretations by Systematic
  Lifting to the Powerset* (GULP-PRODE 1994):
  https://www.math.unipd.it/~ranzato/papers/ilps94.pdf
- G. Filé, F. Ranzato, *The Powerset Operator on Abstract Interpretations*,
  Theoretical Computer Science 222(1-2), 1999, pp. 77-111:
  https://acnpsearch.unibo.it/singlejournalindex/63660395

Their work already studies the powerset lifting of abstract interpretations,
strictness/precision, and applications. A novelty claim would need a sharper
cost-specific question; "prove soundness of the powerset lift" is not enough.

## 2. C2 (orbit equivalence): broad prior literature

Orbit equivalence for set-valued or bag-valued orbits is also a studied
notion; for example:

- K. Ruohonen, *Equivalence of set- and bag-valued orbits*, J. Automata,
  Languages and Combinatorics (2009):
  https://dl.acm.org/doi/abs/10.5555/1890898.1890902

The generic orbit-equivalence question is therefore not a clean novelty
claim either. A cost-specific statement (for example, agreement of typed
cost towers, not just base orbits) would have to be separated from this
literature.

## 3. C3 finite search (`search_c3.py`)

We enumerated monotone operators `F : P(U) -> P(U)` for `|U| = 1,2,3`,
comparing:

- `singleton_values`: `F({x})` for every `x`;
- `singleton_orbits`: the full orbit of every singleton `{x}`;
- the full operator (equivalently, `L(F)` on singleton families).

For each class, the table reports total maps / distinct singleton signatures
/ ambiguous signatures / maps in ambiguous classes:

| `n` | class | total | singleton-value sigs | ambiguous sigs | ambiguous maps |
|---:|---|---:|---:|---:|---:|
| 1 | monotone | 3 | 2 | 1 | 2 |
| 2 | monotone | 36 | 16 | 12 | 32 |
| 3 | monotone | 8000 | 512 | 485 | 7973 |
| 3 | monotone + inflationary | 216 | 64 | 56 | 208 |
| 3 | monotone + contractive | 216 | 8 | 7 | 215 |
| 3 | monotone + union-preserving + `F(∅)=∅` | 512 | 512 | 0 | 0 |

Example for `n=2` (sets indexed by bitmasks `0,1,2,3`):

- `F = (0, 0, 0, 0)` (all zero);
- `G = (0, 0, 0, 2)` (only `{0,1}` maps to `{1}`);
- both are monotone, agree on both singleton values, and differ on `{0,1}`.

Example for `n=3`, monotone + inflationary:

- `F = identity` (`(0,1,2,3,4,5,6,7)`);
- `G` agrees with `F` on all singletons and on all sets except
  `{0,1}`, which maps to the top set `{0,1,2}`:
  `G = (0,1,2,7,4,5,6,7)`;
- both agree on every singleton, but differ on `{0,1}` / on the full lift.

Interpretation:

- `singleton_values` and even complete singleton orbits do **not** determine
  a general monotone operator (nor an inflationary one for `n ≥ 3`);
- the class of union-preserving operators with `F(∅)=∅` is determined by
  singleton values (the relation-image/union-preserving distinction already
  captured by `UnionPreserving.lean`);
- so C3 as stated is a trivial set-theoretic observation, not a strong
  research target.

The search is reproducible with:

```powershell
python search_c3.py
```

## 4. A better-looking earlier vein: price-family collisions

The earlier `f2toy` price-family research is a more concrete, falsifiable
finite-combinatorics direction than C1/C3:

- `f2toy-model/PRICE_FAMILY_STRUCTURE.md`;
- `f2toy-model/PRICE_FAMILY_EXHAUSTIVE.md`;
- `f2toy-model/PRICE_FAMILY_MIN_EDGES.md`.

It contains explicit n=8, 11-edge non-isomorphic graph pairs whose
induced/connected edge-count multisets collide, together with
counterexamples for weighted/multigraph/hypergraph variants and explicit
open questions:

1. Is the vertex-deletion induced-price deck complete for simple graphs?
2. Is the graded version complete on trees?
3. What is the global minimum edge count for collisions on n≥9?
4. How do arbitrary positive weights / arbitrary arity hyperedges classify?

The invariant is related to induced-subgraph/edge-count statistics; a
literature check against induced-subgraph counts and reconstruction/deck
literature is still needed before claiming novelty. But unlike C1/C3, it
already has:

- concrete finite counterexamples;
- precise open questions with bounded scopes;
- reproducible code and data;
- a natural connection to graph reconstruction / deck invariants.

## 5. Recommendation

Do not publish C1/C3 as original claims. Keep the early work as a research
program and as Lean/Python infrastructure.

The next originality sprint should be **C5: price-family collision / deck
invariants**, starting with:

1. a literature check on "induced edge-count distribution" and graph
   reconstruction/deck invariants;
2. a small finite experiment on the deck-completeness question with
   explicit search bounds;
3. one-page write-up: definitions, counterexamples, known facts, and one
   sharply stated open conjecture.

## 6. C5 first follow-up (including a deck random search)

### Literature orientation

The unit-price invariant is the distribution of induced edge counts
`e(G[S])`, and the deck D1 forgets even more than the classical
vertex-deleted subgraph deck. Related literature includes:

- counting small induced subgraphs and the complexity of subgraph counts
  (e.g. [Counting Small Induced Subgraphs: Hardness via Fourier Analysis](https://arxiv.org/html/2407.07051v3));
- edge-statistics on large graphs
  ([Alon et al.](https://ar5iv.labs.arxiv.org/html/1805.06848));
- the classical reconstruction conjecture and reconstructible invariants
  ([overview](https://graphsearch.epfl.ch/en/concept/255594)).

I did not find an exact prior use of the f2toy D1/D2 deck invariant in the
searches above, but this is not a sufficient novelty claim: induced
subgraph-count distributions and vertex-deck variants are heavily studied.
The f2toy contribution at present is a concrete finite counterexample pair
and specific open questions, not a general theorem.

### Random deck search

`search_deck_random.py` samples `G(n,p)` for `n = 8,9,10,11`,
`p ∈ {0.2, 0.4, 0.6}`, 2000 graphs per case (24,000 graphs total), computes the
exact D1 histogram-deck, and only checks isomorphism when two decks collide.

Result: **0 D1 collisions in this random sample**.

This is only negative finite evidence; it is far from proving D1 complete
even for simple graphs. The documented exhaustive checks (all n=8 simple
graphs; all n≤15 trees; small disconnected unions) remain stronger evidence
than this random search. A serious next step would be a targeted search for
a D1/D2 collision on n=9..12 or a structural theorem explaining why D1
might or might not determine the graph in a restricted class.

### A small structural observation: D1 sees the degree sequence

For a graph `G` with `n > 2` vertices and `m` edges, the maximum value in
the induced-edge histogram of `G-v` is `e(G-v) = m - deg(v)` (take the whole
remaining vertex set). Therefore the maxima of the `n` cards recover the
multiset `{m - deg(v)}`. Summing them gives

    ∑_v (m - deg(v)) = n m - 2m = (n - 2) m,

so `m` and hence the multiset of degrees are determined by D1. Any D1
collision must therefore be between graphs with the same number of edges and
the same degree sequence. This explains why random searches so easily find
distinct decks, and restricts where a counterexample can live. It is an
elementary observation, not a novelty claim by itself.

### Targeted tests (all negative)

- Non-isomorphic strongly regular pair `(16,6,2,2)`: Shrikhande graph versus
  the 4×4 rook graph (`L(K_{4,4})`). Both have the same degree sequence
  (all degrees 6) and are non-isomorphic, but D1, D2, and even the plain
  induced-edge multiset differ.
- Disjoint unions `A^{⊔k}` and `B^{⊔k}` for the n=8, 11-edge witness pair
  `A,B`, for `k=1,2,3` (n=8,16,24): D1 still differs.
- Random regular graphs: n=10,12,14 with degree 3 or 4, 300 samples per
  case: 0 D1 collisions in the sampled non-isomorphic classes.

So targeted families with high symmetry do not immediately produce a D1
collision. The next meaningful attempt is likely an exhaustive n=9 search
restricted to graphs sharing an edge count and degree sequence, or a
theorem about D1 on trees / bounded-degree graphs.

## 7. Exhaustive n=9 D1 search (result: 0 collisions)

We downloaded the complete 9-vertex unlabeled simple graph collection
`graph9.g6` from Brendan McKay's data directory:

https://users.cecs.anu.edu.au/~bdm/data/graph9.g6

The file has **274,668** graphs (A000088(9)). We converted each graph6 line
to a 9-entry adjacency bitmask, computed the exact D1 deck (9 histograms of
induced edge counts), and used a C# exhaustive loop with a 128-bit hash
bucket plus exact-histogram verification on any hash match.

Result:

> **0 D1 collisions among all 274,668 simple graphs on 9 vertices.**

This extends the earlier exhaustive n=8 check (12,346 graphs, 0 collisions)
to n=9. It is still finite evidence only: no proof that D1 is complete, and
n=10 has 12,005,168 unlabeled graphs, making a naive full enumeration much
more expensive. The natural next targets are:

1. n=10 restricted to graphs sharing a degree sequence (D1 already forces
   the same degree sequence and edge count);
2. an exhaustive search on a structurally interesting subclass (regular,
   bounded treewidth, etc.);
3. a theorem about D1 on trees or bounded-degree graphs.

## 8. Exhaustive n=16 tree D1 search (result: 0 collisions)

The previous notes checked all trees through n=15. We extended the tree check
to **n=16**:

- `networkx.generators.nonisomorphic_trees(16)` produced **19,320** trees;
- each tree was encoded as a 16-entry adjacency bitmask;
- the D1 deck was computed with the same bitmask recurrence and exact
  histogram verification on hash matches.

Result:

> **0 D1 collisions among all 19,320 free trees on 16 vertices.**

This extends the tree evidence to n≤16 (n=9,10,11,12,13,14,15,16; the
earlier notes covered n≤15). It is still finite evidence, not a theorem.
The n=17 tree collection has 48,629 trees and doubles the subset universe,
so it is the next natural but more expensive finite target.

## 9. Exhaustive n=17 tree D1 search (result: 0 collisions)

We also ran the same exact bitmask/histogram search over all **48,629**
non-isomorphic trees on 17 vertices (`nonisomorphic_trees(17)`). The result
was again:

> **0 D1 collisions among all 48,629 free trees on 17 vertices.**

This is still finite evidence, not a proof. It does show that the first
counterexample to tree D1 completeness, if one exists, is at n≥18 (assuming
the n≤17 checks are correct).

## 10. First direct proof draft (restricted classes)

A non-formalized proof attempt is in
[D1_DECK_PROOF_ATTEMPT.md](D1_DECK_PROOF_ATTEMPT.md). It proves:

- D1 determines n, m, and the degree sequence (n>2);
- D1 determines complete multipartite graphs;
- D1 determines all trees of diameter at most 3;
- D1 determines connected graphs of maximum degree at most 2.

The diameter-4 case stalls: degree sequence is already insufficient, and the
center-card factorization is not immediately unique. The general D1
completeness question remains open.

**Team update (later 2026-12-23).** The team closed the diameter-4 gap:
the paired card invariant `M(T)={(d(v),l(v))}` (where `l(v)` is the number
of leaf neighbours) yields a non-computational proof that D1 determines
every tree of diameter at most 4; the center-card matching conjecture was
also proved separately. See `team/README.md` and the three reports in
`team/`. The audit found and corrected small errors in the draft
(complete-multipartite multiplicity, logarithms of roots, and the misplaced
`n-1-k` count); `n≥3` is now an explicit convention.

Subsequent team rounds (task-53/54, audited in `team/d1-audit2.md`) also
proved class-relative D1 reconstruction for all diameter-5 trees and for all
caterpillars of core-path length ≤4. A cross-class collision has not been
ruled out, and general trees/graphs remain open.

A further round proved all spiders are D1-determined (class-relative), via
the theorem that the path polynomials `p_m=P_{P_m}` (`m≥2`) are pairwise
coprime over `ℚ[x]`; this is audited in `team/d1-audit3.md`. For diameter 6,
the team gave correct structural/card formulas and explicit ambiguities of
`M(T)`, but full completeness remains open (two precise reductions C1/C2).

Latest team round (tasks 59-60, audited in `team/d1-audit4.md`): the
proposed diameter-6 condition (C2) was **disproved** by an explicit n=19
pair with equal M and equal center card but non-isomorphic graphs (their
full decks still differ); an endpoint-tail lemma was isolated as the
sufficient remaining reduction for all caterpillars. Neither all diameter-6
trees nor all caterpillars are proved; no D1 counterexample is known.

Next round (tasks 62-63): class G for diameter 6 is now proved using
independent-set constants `P_{T-v}(0)`; full diameter 6 remains open. For
caterpillars, even `(M(T),P_T)` can fail to determine a caterpillar
(explicit pair), so the endpoint-tail obstruction is stronger; all
caterpillars remain open.

Further round: class `G^0` (allow leaf branches) proved for `r≥3`, leaving
only `r=2,e≥1` in that family; M1 finite evidence at n≤18. For
caterpillars, `L_2` proved and `L_4 ⇒ core≤5` conditional; endpoint-tail
and general caterpillars remain open. Audit `team/d1-audit5.md`.

Latest round: class H (exactly two positive depth-2 children per branch)
proved except one `k=3` label-collision subcase; two-factor `g`-product
injectivity proved by 2-adic valuation. For caterpillars `L_3` is now
proved; `L_4`, endpoint-tail and general caterpillars remain open. Audit
`team/d1-audit6.md` (with small boundary/wording notes).

Following round: audit `team/d1-audit7.md` corrects the `k` count for
class H (`#(d-l=3)` fails at `k=3`); after correction H holds. The p=3
`g`-product injectivity is proved only for the minimal-element-unique/all-equal
subcase; L4 still open, with explicit evidence that L3-style invariants do
not suffice. No full new class theorem this round.

Round 73-76: p=3 `g`-product injectivity was completed after an audit
correction to the type-I leading-bit argument; class `H_3` is now proved
for `k≠4`. For caterpillars a new `u=P_T(u-1)` minimum-value/multiplicity
lemma solves the all-equal L4 subcase; general L4 remains open. Audits
`team/d1-audit8.md` and `team/d1-audit9.md` record the corrections.

Round 77-80: arbitrary-p `g`-product injectivity is proved (Bang–Zsigmondy;
only multiplicative relation `(2^1+1)^2=2^3+1`), giving H_p for all p with
`k≠p+1` and the mixed class M (`p_i≥1,z_i≥1`). Caterpillar L4 gets a
second-lowest coefficient lemma and solves the `t=3`, unique larger value
`>2m` subcase. Audit `team/d1-audit10.md` passes the main proofs.
