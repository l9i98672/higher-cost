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
