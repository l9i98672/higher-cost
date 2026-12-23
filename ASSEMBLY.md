# Theorem 2.1 main assembly: remaining script

**Status update (2026-12-21):** the identity-flattening case is now proved
in `lean/ATGAssembly.lean` (`rank_bound_identity`, general `G`).
What remains is the general shared-index product `Y` reduction. The text
below is retained as the assembly record and the proof plan for that step.

**Status update (2026-12-23):** the matrix-level arbitrary finite-cut
reduction is now proved in `lean/ATGGeneralCut.lean`
(`rank_bound_generalCut`, `rank_bound_generalCut_prod`). The remaining
ATGTensor-facing gap is the bridge from `ATGTensor.Tensor` to the explicit
`SharedFamily`/`cutFlattening` matrix layer.

**Status update (2026-12-23, later):** the Tensor value-level bridge is now
proved in `lean/ATGTensorBridge.lean` (`sharedY`, `cutFlatten_sharedY`,
`frobSq_cutFlatten`, `rank_bound_generalCut_tensor`). The remaining algebraic
step is expressing `sharedY` via `tensorPower`/`directCopies`/`restrict` and
defining `D_I(d)` inside `ATGTensor.lean`.

**Status update (2026-12-23, final):** `lean/ATGTensorAlgebra.lean` defines
`sharedD` (`D_I(d)`) and `tensorProduct`, proves
`sharedY_eq_tensorProduct`, and connects `tensorPower`/`directCopies` as
special cases. The Theorem 2.1 value layer for arbitrary finite cuts of
shared-index products is now complete. What remains is the later paper
material (Dec 14 Theorem 1.3, Definition 16.1, and beyond), not the finite-cut
Theorem 2.1 value layer.

## Target (identity flattening)

For `Y = I_r`, write `B = Z + G`, `E = 1 - B`, `s = rank B`, and
`R = rank Z`. Assume:

- entries of `Z` are multiples of `2^{-b}`;
- entries of `G` are multiples of `2^q`;
- `sqrt (frobSq E) <= eps * sqrt r` (equivalently the Frobenius error bound);
- `0 <= eps < 1`, `q >= 1`.

## Available pieces

1. `sub_rank_le_frobSq_one_sub` gives `s >= s0 := (1 - eps^2) r`.
2. `exists_submatrix_det_ne_zero` gives injective `row, col : Fin s -> Fin r`
   with `det (B.submatrix row col) != 0`.
3. `Matrix.rank_submatrix_le` gives `rank (Z.submatrix row col) <= R`.
4. `ATGDivisibility.pow_le_abs_det` gives
   `2^(q(s-R)) / 2^(bR) <= |det (B.submatrix row col)|` (when `R <= s`).
5. `ATGRankBound.abs_det_one_sub_le` gives
   `|det (B.submatrix row col)| <= (1 + eps * sqrt r / sqrt s)^s`.
6. `ATGRankBound.rank_lower_of_det_bounds` turns those two bounds into
   `R >= s * (q - log2(1 + eps * sqrt r / sqrt s)) / (q + b)`.

## Completed in `ATGAssembly.lean`

- Steps 2-6 are assembled into `rank_lower_of_minor` and
  `rank_bound_identity`.
- `R > s` and the `s = 0` / `r = 0` branches are covered.
- The monotonicity pitfall is handled by splitting on `q - L0 <= 0`
  (the `s * (q - L(s))` expression is not globally monotone).

## Still missing

- Reduce general shared-index products `Y` to `I_r` via the flattening/block
  decomposition; this is still outside the current matrix layer.

## Partial general-Y progress (`lean/ATGGeneralY.lean`)

The block-type case, the full two-site shared-index product case, and a
zero-row/column embedding interface are now proved.  What remains for an
arbitrary cut is the combinatorial flattening identification: show that the
product flattening is zero outside the admissible rows/columns and equals
`J ⊗ I_C` on them.  See `atg-team/general-y-attempt.md` §3 for the exact
statement-level skeleton.

## Boundary

This is a proof-assembly plan only. No general Theorem 2.1 theorem is claimed
until the missing Lean steps are checked.
