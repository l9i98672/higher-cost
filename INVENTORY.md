# higher-cost — historical inventory

> This file preserves the original long project README and file inventory.
> For the public-facing overview, start with [README.md](README.md).

Research project for **higher-order and infinite semantics of set-valued cost operators**.

This is a separate follow-up to `f2toy` 0.63.0.  f2toy closed with:

- finite `CostOperator` orbits eventually periodic (Lean `SetCost.lean`);
- finite-support Turing-machine configurations encoded as finite sets (Lean `TuringCost.lean`);
- the canonical deterministic step-cost semantics `Cost_T(S) = T[S]` (`COST_SEMANTICS.md`).

## Open research point

f2toy did **not** give a general semantics for a set-valued rule `C(S)`, for
infinite iteration, or for iterated "cost of cost" when the next level is not
reduced to a deterministic image.  This project studies that gap.

## Initial questions

1. **Typed tower:** if `U0 = U` and `U(n+1) = P(U(n))`, what is the canonical
   power-set lift `lift(C)(A) = {C(a) : a ∈ A}`?  Which identities and
   invariants hold across levels?
2. **Finite iteration:** when does a set-valued operator reach a fixed point
   versus enter a cycle?  What changes under monotonicity?
3. **Infinite / transfinite iteration:** for monotone or continuous operators
   on a complete lattice, when does Kleene iteration reach a least fixed point?
   What can be said without monotonicity?
4. **Undecidability:** where is the boundary between finite observations
   (`max_steps`, finite universes) and the halting problem for arbitrary
   Turing-computable rules?
5. **Semantics:** how do deterministic image cost, nondeterministic relation
   cost, and power-set-lifted cost relate?  Uniqueness is relative to a chosen
   structure; this project will state the structure explicitly.

## Status

- `RESEARCH.md`: scope, definitions, and a research plan.
- `OMEGA_ITERATION.md`: finite fixed-point / inflationary closure notes and
  the limits of ω/transfinite iteration.
- `UNDECIDABILITY.md`: finite-readable vs infinite-undecidable boundary.
- `NONMONOTONE.md`: cycles without fixed points and the orbit-family semantics.
- `RELATION_COST.md`: relation-generated set-valued operators and union
  preservation.
- `REACHABILITY.md`: finite reachability closure as a least fixed point.
- `SEMANTICS.md`: consolidated map of all semantics and their hypotheses.
- `CLOSURE.md`: relation closure identified with `OrderHom.lfp`.
- `UNION_PRESERVING.md`: finite union-preserving operators are exactly
  relation images.
- `TOWER.md`: executable power-set-lift tower (`CostTower`).
- `REPORT.md`: consolidated research report with definitions, theorems,
  boundaries, and open problems.
- `DIRECTIONS.md`: recorded next research directions.
- `ABSTRACT_INTERPRETATION.md`: interval-abstraction / Galois-connection
  prototype notes.
- `GAME_SEMANTICS.md`: finite reachability/safety game attractor prototype.
- `INFINITE_GAME.md`: arbitrary-state attractor and ordinal approximation.
- `NESTED_FIXED_POINT.md`: two-level alternating fixed-point semantics.
- `MU_CALCULUS.md`: finite modal μ-calculus with nested least/greatest fixed
  points.
- `MU_CALCULUS_LEAN.md`: arbitrary-depth Lean μ-calculus syntax/semantics.
- `TRANSFINITE_TOWER.md`: finite tower vs ordinal-indexed type tower
  boundary.
- `GAME_MU_FORMULA.md`: game attractor represented as a μ-calculus formula.
- `ATG_INTERFACE.md`: exploratory interface between standard ATG and
  set-valued/relation operators.
- `ATG_SOURCE_NOTES.md`: extracted primary-source ATG definitions with page
  references and a candidate crosswalk.
- `atg-team/`: team outputs for ATG source dependencies, Lean Definition 5.1
  definition design, and finite witness experiments.
- `prototype.py`: finite power-set lift, orbit, ω-union, fixed-point and
  inflationary-closure prototype.
- `finite_decision.py`: explicit `2^|U|`-bounded finite orbit decision.
- `game_semantics.py`: finite two-player reachability/safety attractors.
- `mu_calculus.py`: finite modal μ-calculus evaluator.
- `atg_toy.py`: dependency-free planar convex-hull cost, Boolean relation
  powers and finite reachability toy.
- `atg_probe.py`: finite 2-site 0/1 matrix probe for shared-index block
  diagonal products and the local-basis rank obstruction.
- `atg_bridge.py`: block-equivalence relation closure whose Boolean matrix
  is an ATG shared-index product `I_d ⊗ J_a` (including rectangular
  `I_d ⊗ J_{a×b}` and explicit Kronecker factors).
- `atg_compare.py`: finite witness checker for ATG Definition 5.1's
  two-error tensor-power comparison.
- `atg_tensor.py`: arbitrary-rank dense tensor witness checker for the same
  Definition 5.1 finite conditions.
- `atg_rank_probe.py`: finite numerical sanity probe for ATG Theorem 2.1's
  two-error rank bound.
- `lean/OmegaClosure.lean`: Lean formalization of finite inflationary closure
  and the least-post-fixed property for monotone operators.
- `lean/PowerSetLift.lean`: Lean identities for the power-set lift and its
  iteration.
- `lean/KleeneIteration.lean`: complete-lattice ω-continuous Kleene fixed
  point formula.
- `lean/TransfiniteIteration.lean`: ordinal-indexed successor/limit iteration
  for monotone operators on complete lattices.
- `lean/NonMonotone.lean`: a finite complement operator with period two and
  no fixed point.
- `lean/OrbitFamily.lean`: the orbit family as the least closed set containing
  the start, for arbitrary finite-set operators.
- `lean/Hierarchy.lean`: the bridge between orbit families and singleton
  power-set-lift iterates.
- `lean/RelationCost.lean`: monotone union-preserving relation-image operators.
- `lean/Reachability.lean`: finite relation reachability as the least fixed
  point of `X ↦ S ∪ step R X`.
- `lean/OmegaReach.lean`: ω-union of relation iterates as the least
  relation-closed reachability set, without finiteness; also proves the
  closure-operator laws (monotone, extensive, idempotent).
- `lean/ClosureLFP.lean`: `OrderHom.lfp` of `X ↦ S ∪ image_R(X)` equals
  `omegaReach R S`.
- `lean/ReachabilityKleene.lean`: ω-iteration of `reachHom` from `∅` equals
  `omegaReach`, and some ordinal approximation stage reaches it.
- `lean/FiniteOrbit.lean`: finite-state eventual periodicity of all
  `Finset` self-map orbits.
- `lean/ClosureOperator.lean`: bundled closure-operator structure and
  `omegaReachClosure` for relation reachability.
- `lean/MonotoneClosure.lean`: closure operator generated by an arbitrary
  monotone set map via `X ↦ S ∪ F(X)`.
- `lean/MonotoneClosureOrdinal.lean`: some ordinal approximation stage reaches
  the monotone closure.
- `lean/UnionPreserving.lean`: union-preserving finite-set operators are
  exactly relation-image operators.
- `lean/PowerTower.lean`: dependent finite-power-set tower and lifted
  singleton orbit theorem.
- `lean/TuringModel.lean`: finite-tape Turing-machine encoding as a
  set-valued cost operator.
- `lean/AbstractInterpretation.lean`: interval Galois connection and one-step
  soundness of abstract images; also finite-iteration soundness.
- `lean/AbstractFixedPoint.lean`: complete-lattice fixed-point soundness from
  a Galois connection.
- `lean/GreatestFixedPoint.lean`: safety invariants and the transfinite
  approximation of `OrderHom.gfp`.
- `lean/ExtendedIntervalLattice.lean`: complete lattice of extended integer
  intervals, its Galois connection, and an instantiated abstract fixed-point
  soundness theorem.
- `lean/GameSemantics.lean`: finite reachability-game attractor as a least
  fixed point, with safety complement.
- `lean/StrategyCertificate.lean`: ranked strategy certificate and soundness
  of the extracted memoryless strategy.
- `lean/AttractorStrategy.lean`: extracts the rank certificate from the least
  attractor and proves the resulting strategy reaches the target.
- `lean/InfiniteGame.lean`: arbitrary-state attractor as a complete-lattice
  least fixed point and ordinal-stage limit.
- `lean/NestedFixedPoint.lean`: two-level `lfp-gfp` / `gfp-lfp` semantics.
- `lean/MuCalculusSemantics.lean`: arbitrary-depth μ-calculus syntax and
  complete-lattice semantics.
- `lean/MuCalculusFixedPoint.lean`: fixed-point and extremal theorems for
  monotone μ-calculus bodies.
- `lean/MuCalculusMonotone.lean`: positivity-by-syntax monotonicity theorem
  and automatic fixed-point corollaries.
- `lean/MuCalculusFinite.lean`: finite-state `Finset`-valued wrapper for the
  set semantics.
- `lean/InfiniteStrategyCertificate.lean`: ranked memoryless-strategy
  certificate soundness for infinite games (natural ranks).
- `lean/OrdinalStrategyCertificate.lean`: ordinal-ranked strategy certificate
  soundness for infinite games.
- `lean/InfiniteAttractorStrategy.lean`: extracts an ordinal rank certificate
  from the transfinite attractor and proves strategy reachability.
- `lean/GameMuFormula.lean`: arbitrary-depth μ-calculus formula whose
  evaluation is the infinite-game attractor.
- `lean/OrdinalTower.lean`: raw ordinal-indexed type tower with successor
  `Finset` and limit `Sigma`.
- `lean/OrdinalTowerBridge.lean`: finite `PowerTower`-to-ordinal-tower map.
- `lean/BlockClosure.lean`: block-equivalence closure operator and
  relation-image/union-preserving formal counterpart of the finite ATG
  bridge, including the explicit rectangular block `0/1` tensor and its
  Kronecker factorization, rectangular relation-image operator, and the
  `distance * log2 d` block cost formula; the block closure is identified
  with `omegaReach` of the block relation, and the joint/singleton index
  cost sum, arbitrary-union preservation, and tensor-product cost
  additivity are proved; the block tensor rank is also proved to be `d`
  and its zero-error rank bound is verified.
- `lean/ATGTensor.lean`: Lean definition layer for ATG Definition 5.1
  (`ModularLE`, `IsWitness`, dyadic height, tensor power, copies, errors).
- `lean/ATGRankBound.lean`: partial Theorem 2.1 rank-bound proof for
  `Y=I_r, G=0`, plus determinant/submatrix helper lemmas.
- `lean/ATGDivisibility.lean`: determinant divisibility expansion lemma
  for Theorem 2.1.
- `lean/ATGAssembly.lean`: full identity-flattening case of Theorem 2.1
  (Y=I_r, general G).
- `lean/ATGGeneralY.lean`: block flattening `J⊗I_r`, two-site shared-index
  product case, and the zero-row/column embedding interface.
- `lean/OrdinalTowerBridge.lean` also defines `powerTowerMap` and equates it
  with `liftAt`.
- `lean/OrdinalTowerBridge.lean` also proves that `powerTowerMap` preserves
  `iteratedSingleton` orbits.
- `powerTowerMap_comp`: the finite tower lift respects composition of base
  maps.
- `powerTowerMap_id`: the finite tower lift sends the identity base map to
  the identity.
- `lean/OrdinalTower.lean` also supplies successor singleton and limit
  tag-inclusion maps, both with injectivity proofs.
- `lean/OrdinalTower.lean` also defines `ordinalTowerMap`, a base-map lift
  through all ordinal levels.
- `test_prototype.py`: basic executable checks.
- `test_finite_decision.py`: checks the finite decision procedure.
- `test_atg_toy.py`: checks the planar ATG cost and Boolean relation toy.
- `test_atg_probe.py`: checks block-diagonal patterns and the rank obstacle.
- `test_atg_bridge.py`: checks the block-equivalence ATG bridge.
- `test_atg_compare.py`: checks the finite Definition 5.1 witness checker.
- `test_atg_tensor.py`: checks arbitrary-rank tensor operations/witnesses.
- `test_atg_rank_probe.py`: checks the Theorem 2.1 rank-bound probe.
- `test_statement_map.py`: checks the human-maintained statement map against
  actual Lean declaration names (`statement_map.json` + `verify_statement_map.py`).
- No claim yet of a complete infinite or transfinite semantics.

The project is intentionally independent of the published f2toy package.

## Related projects

- **f2toy** (public toy library): https://github.com/l9i98672/f2toy
- **B站视频**: https://www.bilibili.com/video/BV16pUozeE8x
- **本地项目总览**: `../PROJECT_HUB.md`
- **外部资料检索**: `ONLINE_RESEARCH.md`
- **Dec 14 官方后续笔记**: `SIMULTANEOUS_ADELIC_NOTES.md`
- **Lean statement 对照表**: `STATEMENT_MAP.md`
- **Theorem 2.1 拼装脚本**: `ASSEMBLY.md`
