# Originality audit (working document, 2026-12-23)

This note separates **our formalization/engineering** from **new mathematical
content**. Its purpose is to prevent mistaking "we proved a theorem in Lean"
for "we discovered a new theorem".

## 1. What is not new

The ATG part (`ATGTensor`, `ATGRankBound`, `ATGDivisibility`,
`ATGAssembly`, `ATGGeneralY`, `ATGGeneralCut`, `ATGTensorBridge`,
`ATGTensorAlgebra`, `AdelicPrelude`, `AdelicFunctor`) formalizes definitions
and statements from OpenAI's public ATG papers. The proofs are ours, but the
theorem statements and mathematical strategy are not new. These files are
useful as a checkable research artifact; they should not be advertised as
new mathematical discoveries.

The early closure/μ-calculus files also contain many standard results:

- finite orbit eventual periodicity (pigeonhole);
- Knaster–Tarski/Kleene fixed-point facts;
- closure-operator axioms and relation reachability;
- Galois-connection soundness of abstract interpretation;
- finite/infinite game attractors and strategy certificates;
- standard μ-calculus fixed-point semantics;
- union-preserving set maps as relation images.

These are valuable building blocks and good Lean exercises, but they are not
by themselves a new research contribution.

## 2. What may be ours

The potentially original layer is the **problem framing and the typed
semantics of "cost of cost"**:

- treating a genuinely set-valued cost rule `C : Set α -> Set α` as an object
  that can itself be lifted to the next type level;
- the finite dependent power-set tower `PowerTower` and `liftAt`;
- the orbit-family semantics for non-monotone operators, where no single
  final cost exists;
- the boundary between finite-orbit facts and genuinely undecidable
  infinitary semantics;
- the finite ATG witness/probe layer as an executable sanity check rather
  than a proof of the main claims.

The `f2toy` package is an original engineering/teaching artifact: finite
executable models of GF(2^d), truncated 2-adic rings, Hodge/period toys,
self-reference costs, convex-hull label costs. Its mathematics is mostly
standard; its originality is in the executable, zero-dependency presentation.

## 3. Candidate original problems

These are candidates for literature checking and a problem-first research
sprint, not claims of novelty yet.

### C1. Abstract interpretation of the power-set lift

Given a Galois connection between concrete and abstract set domains, when
does a base sound abstract operator lift to a sound abstract operator for
the power-set-lifted family semantics `L(F)(A) = {F(S) : S ∈ A}`?
Can one prove a one-step and a fixed-point soundness theorem for the lifted
operator, and is the lift complete under distributivity assumptions?

Why promising: it combines the early abstract-interpretation files with the
cost-of-cost tower, and has a precise Lean statement. It needs a literature
check against standard abstract-interpretation lifting results.

### C2. Orbit-family semantics as a universal semantics

For a non-monotone operator `F`, `orbitFamily(F, S)` is a canonical object,
but not a single final set. Characterize operators with the same orbit-family
semantics; determine when a non-monotone operator admits a single-set
summary; classify finite examples by observable equivalence.

Why promising: the orbit-family shift is conceptually original in the
"cost of cost" framing. Risk: it may reduce to standard automata/orbit
equivalence theory.

### C3. Strictness of the finite cost tower

Find finite operators that agree at the first level (or on singleton lifts)
but differ at the second lifted level; and conversely, classify when
level-2 behavior is forced by level-1 data. An exhaustive small-universe
search could produce a concrete separating example, followed by a Lean
theorem.

Why promising: executable, falsifiable, and close to existing
`PowerTower`/`PowerSetLift` files. It gives a concrete statement quickly.

### C4. Undecidability for higher-order cost semantics

Formalize a reduction from a halting-type problem to equivalence/non-
stabilization of a higher-order cost semantics, with the finite/infinite
distinction explicit. The existing `TuringModel.lean` is a starting point,
not yet a complete undecidability theorem.

Why promising: a real theorem if completed, and the boundary is already
documented. Risk: substantial computability-theory formalization.

### C5. Price-family collision / deck invariants (new candidate from f2toy)

The f2toy price-family research (`f2toy-model/PRICE_FAMILY_STRUCTURE.md`,
`PRICE_FAMILY_MIN_EDGES.md`) already has concrete non-isomorphic graph pairs
with identical induced/connected price multisets and explicit open questions
about vertex-deleted decks and minimising edge counts. See
[ORIGINALITY_SEARCH.md](ORIGINALITY_SEARCH.md) for a first assessment.

Why promising: finite, falsifiable, already has data and precise open
questions. Risk: induced edge-count distributions and graph decks may have
substantial prior literature; a literature check is required before any
novelty claim.

## 4. Recommended first step

Do **not** start by adding more ATG formalization. First run a short
literature check on C1 and C3, then choose one and write a one-page problem
statement with:

1. exact definitions;
2. the new claim;
3. why known theorems do not already imply it;
4. the smallest counterexample or proof attempt;
5. a Lean file name and a falsifiable finite test.

Until that exists, call the early work a **research program**, not a new
theorem.

## 5. Search update (2026-12-23)

Round 1 literature/finite search is recorded in
[ORIGINALITY_SEARCH.md](ORIGINALITY_SEARCH.md):

- C1 has direct prior work (Filé–Ranzato on powerset lifting of abstract
  interpretations);
- C2 overlaps broad orbit-equivalence literature;
- C3 finite search shows singleton observations do not determine monotone
  operators (already at n=2), so it is not a strong novelty target;
- C5 (f2toy price-family collisions / deck) looks like the most concrete
  currently available vein. A first literature orientation and a random D1
  deck search (24,000 graphs for n=8..11, 0 collisions) are recorded in
  [ORIGINALITY_SEARCH.md](ORIGINALITY_SEARCH.md) §6; this is negative finite
  evidence, not a proof of completeness. An exhaustive D1 check of all
  **274,668** 9-vertex simple graphs also found **0 collisions** (§7).
  All **19,320** trees on 16 vertices and all **48,629** trees on 17 vertices
  also have 0 D1 collisions (§8, §9).
