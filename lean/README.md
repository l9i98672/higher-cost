# Lean formalization

`OmegaClosure.lean` formalizes finite inflationary closure:

- `inflate F X = X ∪ F X`;
- `finite_inflate_eventually_fixed`: every inflationary orbit on a finite
  type is eventually fixed;
- `finite_inflate_least_postfixed`: when `F` is monotone, the stable set is the
  least post-fixed set containing the start, and `F X ⊆ X`.
- `finite_monotone_least_fixed_point`: a monotone operator on a finite set
  lattice has a least fixed point, reached by the inflationary iteration from
  `∅`.

The file compiles locally with Lean 4.36.0 and Mathlib v4.36.0:

```powershell
lake env lean <path>\higher-cost\lean\OmegaClosure.lean
```

(run from a checkout of mathlib4 v4.36.0, or use `lake build` in this
directory after fetching the Mathlib cache).

The theorem is finite-only; no transfinite/ordinal iteration or halting
undecidability is formalized here.

`PowerSetLift.lean` formalizes the lift `A ↦ {F(S) : S ∈ A}`:

- `liftOperator_iterate_apply`: `(lift F)^[n] A = A.image (F^[n])`;
- `liftOperator_comp`: the lift preserves composition;
- `liftOperator_iterate_singleton`: a singleton family stays a singleton
  family under iteration.
- `liftOperator_monotone` and `liftOperator_singleton_fixed`: the lift is
  monotone in the family inclusion order, and lifts singleton fixed points.

It also compiles locally with Lean 4.36.0 + Mathlib v4.36.0.

`KleeneIteration.lean` records the ω-continuous complete-lattice case:

- `kleene_lfp_eq_iSup_iterate`: `OrderHom.lfp F = ⨆ n, F^[n] ⊥`;
- this is a named wrapper around Mathlib's `fixedPoints.lfp_eq_sSup_iterate`;
- no non-monotone or genuinely transfinite iteration is claimed here.

`TransfiniteIteration.lean` records Mathlib's ordinal-indexed approximation
for a monotone operator on a complete lattice:

- `transfinite_lfpApprox_zero`: stage `0` is the initial value;
- `transfinite_lfpApprox_add_one`: successor stage is `F` of the previous stage;
- `transfinite_lfpApprox_limit`: at a successor-limit ordinal the stage is the
  supremum of all earlier stages;
- `transfinite_lfpApprox_exists_eq_lfp`: some ordinal stage reaches `F.lfp`.

This is a semantic statement in Mathlib's non-constructive ordinal theory;
it is not a finite algorithm or a halting decision procedure.

`NonMonotone.lean` formalizes the complement operator on `Finset Bool`:

- `complementSet_iterate_two`: every orbit has period dividing two;
- `complementSet_no_fixed_point`: no fixed point exists.

It is a finite counterexample to the hope that every set-valued operator has
a unique limiting cost.

`OrbitFamily.lean` defines `orbitFamily F S = {F^[n] S : n ∈ ℕ}` and proves:

- `orbitFamily_closed`: the family is closed under `F`;
- `orbitFamily_least`: it is contained in every `F`-closed set containing `S`;
- `orbitFamily_finite`: it is finite for a finite underlying type.

This gives a canonical, non-monotone-proof orbit semantics without claiming a
unique limiting set.

`Hierarchy.lean` bridges the two layers:

- `orbitFamily_eq_iUnion_lift_singletons`: the orbit family is exactly the
  union of all singleton power-set-lift iterates
  `(liftOperator F)^[n] {S} = {T}`.

This is the finite relationship between the orbit-family semantics and the
power-set-lift tower.

`RelationCost.lean` defines the relation-image operator
`image_R(S) = {y | ∃ x ∈ S, (x, y) ∈ R}` and proves monotonicity,
empty-set preservation, and preservation of unions and arbitrary unions.

`Reachability.lean` specialises to finite sets and builds
`relationStep R S = {y | ∃ x ∈ S, R x y}`:

- `relationStep_monotone`;
- `finite_relation_least_fixed_point`: a least fixed point of
  `X ↦ S ∪ relationStep R X`;
- `reachOperator_fixed_closed`: that fixed point contains `S` and is closed
  under relation successors.

`OmegaReach.lean` removes the finiteness restriction for relation operators:

- `omegaReach R S = ⨆ n, (relationImage R)^[n] S`;
- `omegaReach_fixed`: `S ∪ image R (omegaReach) = omegaReach`;
- `omegaReach_least`: it is contained in every `R`-closed set containing `S`.

Thus relation reachability is exactly the ω-union of finite iterates and the
least fixed point.

`ClosureLFP.lean` identifies the same object with Mathlib's bundled least fixed
point: `(reachHom R S).lfp = omegaReach R S`.

`ReachabilityKleene.lean` connects the same closure to both iteration views:

- `omegaReach_eq_iUnion_reachHom_iterate`:
  `omegaReach R S = ⋃ n, (reachHom R S)^[n] ∅`;
- `omegaReach_at_some_ordinal`: some ordinal stage of
  `OrdinalApprox.lfpApprox (reachHom R S) ⊥` equals `omegaReach R S`.

`FiniteOrbit.lean` records the finite-state boundary:

- `finite_cost_operator_eventually_periodic`: every orbit of a self-map of
  `Finset α` on a finite type is eventually periodic.

`ClosureOperator.lean` bundles monotonicity, extensivity and idempotence into
a `ClosureOperator` structure and constructs `omegaReachClosure R` from a
relation.

`MonotoneClosure.lean` generalises the construction to any monotone
`F : Set α →o Set α`: the least fixed point of `X ↦ S ∪ F(X)` is the least
fixed-point closure above `S`, and its closure laws are bundled as
`monotoneClosureOperator F`.

`MonotoneClosureOrdinal.lean` records that some ordinal stage of
`OrdinalApprox.lfpApprox (closeStep F S) ⊥` reaches `monotoneClosure F S`.

`UnionPreserving.lean` proves that on a finite type, an operator sending
`∅` to `∅` and preserving binary unions is exactly the relation-image
operator generated by `x ↦ C {x}`.

`PowerTower.lean` defines a dependent type tower
`PowerTower (Finset α) n` and proves
`liftAt_iteratedSingleton`: lifting `F` through the tower maps the
level-`n` singleton orbit of `S` to that of `F S`.

`TuringModel.lean` formalizes a finite-support tape Turing machine and proves
that its encoded step is a `CostOperator` whose iterates equal encoded machine
steps.  It is a finite expression model, not a proof of halting undecidability.

`AbstractInterpretation.lean` formalizes the interval abstraction:

- `interval_galois_connection : GaloisConnection alpha gamma`;
- `abstract_step_sound`: for monotone `F`,
  `alpha (F S) ≤ abstractStep F (alpha S)`.

The fixed-point soundness theorem `alpha (lfp F) ≤ lfp F#` is a next step,
not claimed here.

`AbstractFixedPoint.lean` proves the general complete-lattice fixed-point
soundness theorem:

```lean
abstract_fixedpoint_sound :
  α (OrderHom.lfp F) ≤ OrderHom.lfp F#
```

under a Galois connection `α ⊣ γ`, monotonicity of `F` and `F#`, and the
one-step condition `α (F x) ≤ F# (α x)`.

`GreatestFixedPoint.lean` gives the dual safety/transfinite results:

- `safety_invariant_le_gfp`: `X ≤ F X → X ≤ F.gfp`;
- successor/limit rules for `OrdinalApprox.gfpApprox`;
- some ordinal stage reaches `F.gfp`.

`ExtendedIntervalLattice.lean` builds the complete lattice
`ExtInterval = (WithBot (WithTop ℤ))ᵒᵈ × (WithBot (WithTop ℤ))`,
proves `extInterval_galois_connection`, and instantiates fixed-point
soundness as `extAbstract_fixedpoint_sound`.

`GameSemantics.lean` formalises finite reachability games:

- `attrStep` and `attrStep_monotone`;
- `attrStep_least_fixed_point_exists` and `leastAttr`;
- `target_subset_leastAttr`;
- `leastSafety` as the complement of the opponent attractor.

`StrategyCertificate.lean` defines a ranked region certificate, extracts a
memoryless strategy, and proves `ranked_strategy_winning`: every play
following the strategy from the region eventually reaches the target.
Extracting a certificate from `leastAttr` is still a separate construction.

`AttractorStrategy.lean` completes that construction:

- `attrIter`: iteration of `attrStep` from `∅`;
- `attrRank`: first-hit iteration index;
- `attractorCertificate`: ranked certificate from `leastAttr`;
- `attractor_strategy_winning`: the extracted strategy reaches the target.

`InfiniteGame.lean` lifts the attractor to arbitrary state types using
`Set`-valued `OrderHom.lfp`, and proves an ordinal stage reaches it.

`NestedFixedPoint.lean` formalizes the two-level semantic patterns
`lfp-gfp` and `gfp-lfp` for monotone `F : Set α × Set α → Set α`.

`MuCalculusSemantics.lean` defines arbitrary-depth modal μ-calculus syntax
and its complete-lattice semantics using `sInf` of pre-fixed sets and `sSup`
of post-fixed sets.  A Lean finite-graph evaluator remains open.

`MuCalculusFixedPoint.lean` proves, under an explicit monotonicity
hypothesis for the bound variable, that the `sInf`/`sSup` semantics are
actual least/greatest fixed points and extremal:

- `muEval_lfp_fixed` / `muEval_gfp_fixed`;
- `muEval_lfp_le_prefixed` / `muEval_gfp_le_postfixed`.

`MuCalculusMonotone.lean` proves `muEval_monotone_env` for every formula
(the syntax contains no negation), then removes the explicit monotonicity
hypothesis via `muEval_lfp_fixed_auto` and `muEval_gfp_fixed_auto`.

`MuCalculusFinite.lean` provides `muEvalFinite`, a `Finset`-valued wrapper
for finite state types, with `muEvalFinite_spec` identifying its coercion
with `muEval`.  It is a semantic wrapper, not yet an executable fixed-point
iteration algorithm.

`InfiniteStrategyCertificate.lean` defines set-valued ranked strategy
certificates with natural-number ranks and proves
`infinite_ranked_strategy_winning` for arbitrary state types.

`OrdinalStrategyCertificate.lean` generalises the certificate rank to
`Ordinal.{u}` and proves `ordinal_ranked_strategy_winning` using
well-foundedness of the ordinals.

`GameMuFormula.lean` represents the game attractor by the μ-calculus formula
`lfp X. T ∪ (Owner_p ∩ ◇X) ∪ (Owner_opp ∩ □X)` and proves
`muEval_attrMuFormula` identifies it with `infiniteAttr`.

`InfiniteAttractorStrategy.lean` constructs the first-hit ordinal rank from
`OrdinalApprox.lfpApprox`, builds `infiniteAttractorCertificate`, and proves
`infiniteAttractor_strategy_winning` for arbitrary state types.

`OrdinalTower.lean` defines a raw tower `OrdinalTower β o : Type (u+1)`;
successors use `Finset`, limits use a `Sigma` union of earlier levels, and
the base is `ULift β`.

`OrdinalTowerBridge.lean` defines `powerTowerToOrdinal`, mapping the finite
`PowerTower β n` level into `OrdinalTower β n` (base lifted by `ULift` and
successor level mapped elementwise through `Finset`).

It also defines `powerTowerMap F` (finite-level image lifting) and proves
`powerTowerMap_eq_liftAt`; a direct `ordinalTowerMap`-compatibility theorem
is still open because of dependent `cast` rewriting.
It also proves `powerTowerMap_iteratedSingleton`: the lifted map sends the
singleton orbit of `S` to the singleton orbit of `F S`.
`powerTowerMap_comp` shows that the lift respects composition.
`powerTowerMap_id` shows that the lift preserves the identity map.

`BlockClosure.lean` formalizes the closure-operator side of the block
equivalence bridge on `Fin d × Fin a`: the relation image of
`blockRelation`, extensivity, monotonicity, idempotence, union preservation,
and packaging as `blockClosure : ClosureOperator`.  It also defines the
rectangular block tensor `blockTensor d a b` and proves its nonzero entries
match `blockRelationRect`.
It also proves `blockTensor_eq_product`: the tensor is the Kronecker product
`jointIdentity d ⊗ onesMatrix a b`.
`blockTensor_rank` proves that this block tensor has matrix rank `d` (for
positive local dimensions), giving the block-model value of the flattened
rank used in ATG Theorem 2.1.
`blockTensor_zero_error_rank_bound` proves the `Y=Z`, `G=E=0`, `ε=0`
special case of the Theorem 2.1 rank bound.

`ATGRankBound.lean` proves `rank_bound_no_high_error`, the Theorem 2.1
displayed bound for `Y = I_r` and `G = 0` (with `0 ≤ ε < 1`, `q ≥ 1`),
and supplies `sub_rank_le_frobSq_one_sub`, `abs_det_le_frob`,
`exists_submatrix_det_ne_zero`, and the determinant expansion helpers.
The general `G ≠ 0` theorem is not proved.
`det_row_scale` records the row-scaling rule for determinants, used in the
divisibility expansion.

`ATGDivisibility.lean` proves the missing Theorem 2.1 divisibility
expansion lemma: if `Z` is entrywise in `2^{-b} ℤ`, `G` is entrywise in
`2^q ℤ`, `rank Z ≤ R ≤ s`, then `det (Z + G) = K * 2^{q(s-R)-bR}` for
some integer `K` (and the nonzero determinant lower bound).  The remaining
work is assembling the full Theorem 2.1 rank inequality.
It also proves `frobSq_eq_zero_iff`: a real matrix has zero squared
Frobenius norm exactly when it is the zero matrix.
For the Theorem 2.1 minor upper bound, `frobSq_submatrix_le` bounds a
submatrix's squared Frobenius norm by the full matrix, and
`frobSq_one_submatrix_le` bounds the squared norm of an identity
submatrix by the minor order `s`.
`norm_eq_sqrt_frobSq` bridges the local `frobSq` definition to Mathlib's
Frobenius norm; `sqrt_frobSq_add_le` / `sqrt_frobSq_sub_le` are triangle
inequalities. `abs_det_one_sub_le` packages these into the minor upper bound
for `I_r - E`.
`rank_lower_of_pow_le` converts the exponential minor bound into the
logarithmic rank lower bound, and `minor_bound_of_det_le` (in
`ATGDivisibility.lean`) joins the divisibility lower bound with an arbitrary
upper bound on the same determinant.

`ATGAssembly.lean` proves the **identity-flattening** case of Theorem 2.1
with general divisible error `G`:
`rank_bound_identity`.  It assembles the minor selection, divisibility
lower bound, Frobenius upper bound, and the `log₂` rank conversion.  The
general shared-index product `Y` reduction is still open.

`ATGGeneralY.lean` proves the block-type reduction `rank_bound_of_blockMatrix`,
the complete two-site shared-index product case `rank_bound_twoSite_prod`,
and the zero-row/column embedding interface `rank_bound_of_block_embedding`.
For arbitrary cuts, the combinatorial flattening-to-block identification
remains open (see `atg-team/general-y-attempt.md`).

`ATGGeneralCut.lean` completes the matrix-level arbitrary finite-cut reduction
(`SharedFamily`, `cutFlattening`, admissible row/column equivalences, and
`rank_bound_generalCut`). The remaining bridge is to the abstract
`ATGTensor.Tensor` / paper-level `Y` API.

`ATGTensorBridge.lean` supplies that value-level bridge (`sharedY`,
`cutFlatten_sharedY`, `frobSq_cutFlatten`, `rank_bound_generalCut_tensor`).
The remaining algebraic step is to express `sharedY` via
`tensorPower`/`directCopies`/`restrict` and define `D_I(d)` inside
`ATGTensor.lean`.

`ATGTensorAlgebra.lean` defines `sharedD` (`D_I(d)`) and `tensorProduct`,
and proves `sharedY_eq_tensorProduct`; `tensorPower`/`directCopies` are
connected as special cases. The Theorem 2.1 value layer for shared-index
products is complete.

`AdelicPrelude.lean` is the scalar prelude to the Dec 14 official follow-up:
it defines `padicAbs`, proves the rational product formula and
`scalar_adelic_sum_zero`. The full Dec 14 Theorem 1.3 (geometric functional,
local probability laws, adelic comparison) remains open.

`AdelicFunctor.lean` adds arbitrary-scale scalar loss identities, the
`soft` maximum formula, an abstract `TensorFunctional` interface, and the
shared-label value `W * log q`. Placement geometry and the full Theorem 1.3
remain open.
`blockTensor_row_eq_iff` identifies when two rows of the block tensor are
equal (exactly when their joint block indices agree).
For rectangular domains, `blockImageRect` is the corresponding relation
image; it is monotone and preserves empty sets and binary unions.
`blockCost d distance` records the two-site ATG weighted wire length
`distance * log2 d`, with zero-distance, dilation, and d=1 degeneracy lemmas.
`blockClose_eq_omegaReach` identifies the block closure with the general
relation-reachability closure of the block relation.
`twoSiteBlockIndexCost_eq` expands the two-site ATG cost as the joint index
contribution plus zero-cost singleton contributions.
`blockCost_tensorProduct` proves additivity of the block cost under
multiplication of positive joint dimensions.
`blockClose_iUnion` and `blockImageRect_iUnion` prove arbitrary-union
preservation.
`binaryLog_two` / `blockCost_two` record the one-bit specialization.
`blockCost_mono_distance` records monotonicity in the site distance.
`binaryLog_nonneg` supplies the nonnegative-log hypothesis for `d ≥ 1`, and
`blockCost_mono_distance_of_one_le` is the resulting corollary.

`ATGTensor.lean` implements the Definition 5.1 definition layer for finite
tensors on an arbitrary finite site type: `IsDyadic`, `DyadicHeightLE`,
`tensorPower`, `directCopies`, `restrict`, `HighError`, `LowError`,
`IsWitness`, and the asymptotic `ModularLE`.  It proves `modularLE_refl`
and `modularLE_zero`; the 104-page ATG theorem itself is not proved.
It also defines `frobeniusNormSq`, `frobeniusNorm`, and `FrobeniusErrorLE`
for stating two-error rank bounds, with basic nonnegativity/zero lemmas.
`frobeniusNormSq_eq_zero_iff` proves that the squared norm vanishes exactly
on the zero tensor.
`FrobeniusErrorLE_mono_epsilon` shows that the norm-error hypothesis is
monotone in `ε`.
`isWitness_mono_height` and `isWitness_mono_epsilon` record monotonicity of
finite witnesses in the height constant and in `ε`.

`OrdinalTower.lean` also defines `ordinalTowerSucc` (singleton map into the
successor level, with `ordinalTowerSucc_injective`) and
`ordinalTowerLimitIncl` (tagged inclusion into a limit level, with
`ordinalTowerLimitIncl_injective`).

`ordinalTowerMap` lifts a map `f : β → β` through every ordinal level;
successors use `Finset.image`, limits use the `Sigma` tag.
`ordinalTowerMap_zero` and `ordinalTowerMap_add_one` expose the base and
successor computations.
`ordinalTowerMap_cast` records naturality with respect to type casts along
ordinal equalities.
