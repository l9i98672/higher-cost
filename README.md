# higher-cost

**Lean 4 formalization slices and research notes around arithmetic tensor geometry (ATG).**

This is an independent research repository. It is **not** an OpenAI official
implementation, and it does **not** claim proofs of abc, the extended Riemann
hypothesis, or Schanuel's conjecture.

The goal is narrower and checkable: turn selected ATG definitions and
finite/matrix-level arguments into Lean statements, record exactly which
pieces are proved, and keep the source-to-Lean map machine-checkable.

## Read this first

- [STATEMENT_MAP.md](STATEMENT_MAP.md) — what is mapped to which paper
  statement, with proved/partial/open status.
- [ASSEMBLY.md](ASSEMBLY.md) — how the Theorem 2.1 pieces fit together and
  what is still missing.
- [ATG_RANK_PROBE.md](ATG_RANK_PROBE.md) — notes and finite probes for
  Theorem 2.1.
- [REPORT.md](REPORT.md) — the longer research report, including the
  set-valued/closure side of the repository.
- [ORIGINALITY.md](ORIGINALITY.md) — honest audit of what is formalization
  versus potentially original research, and candidate original problems.
- [ORIGINALITY_SEARCH.md](ORIGINALITY_SEARCH.md) — first literature and
  finite-search pass on those candidates.
- [D1_DECK_SUMMARY.md](D1_DECK_SUMMARY.md) — clean summary of the
  vertex-deleted induced-edge-count polynomial deck (D1) results and open
  problems; detailed proofs are in [D1_DECK_PROOF_ATTEMPT.md](D1_DECK_PROOF_ATTEMPT.md).
- [team/README.md](team/README.md) — D1 team reports and audit trail.
- [INVENTORY.md](INVENTORY.md) — full file inventory and historical context.

## What is proved here (2026-12-26 snapshot)

The repository has 49 Lean files (Lean 4.36.0 + Mathlib v4.36.0) and
56 Python tests. The ATG-facing highlights are:

| Result | Lean file | Status |
|---|---|---|
| ATG Definition 5.1: dyadic tensor comparison / finite witness layer | `lean/ATGTensor.lean` | Definition layer and basic lemmas proved |
| Theorem 2.1, `Y = I_r`, `G = 0` | `lean/ATGRankBound.lean` | Proved (stronger `R ≥ (1-ε²)r`) |
| Theorem 2.1, determinant/Frobenius tools and divisibility expansion | `lean/ATGRankBound.lean`, `lean/ATGDivisibility.lean` | Proved |
| Theorem 2.1, `Y = I_r`, arbitrary divisible error `G` | `lean/ATGAssembly.lean` | Proved: `rank_bound_identity` |
| Theorem 2.1, block type `J ⊗ I_r` | `lean/ATGGeneralY.lean` | Proved: `rank_bound_of_blockMatrix` |
| Theorem 2.1, complete two-site shared-index product | `lean/ATGGeneralY.lean` | Proved: `rank_bound_twoSite_prod` |
| Zero-row/column embedding for block-type flattenings | `lean/ATGGeneralY.lean` | Proved: `rank_bound_of_block_embedding` |
| Theorem 2.1, arbitrary finite cut of a shared-index product | `lean/ATGGeneralCut.lean` | Proved matrix-level: `rank_bound_generalCut`, `rank_bound_generalCut_prod` |
| Theorem 2.1, `ATGTensor.Tensor` value-layer bridge | `lean/ATGTensorBridge.lean` | Proved: `rank_bound_generalCut_tensor`, `frobSq_cutFlatten`, `cutFlatten_sharedY` |
| `D_I(d)` and tensor product of shared-index factors | `lean/ATGTensorAlgebra.lean` | Proved: `sharedD`, `tensorProduct`, `sharedY_eq_tensorProduct` |
| Scalar adelic prelude for the Dec 14 follow-up | `lean/AdelicPrelude.lean` | Proved: rational product formula, `scalar_adelic_sum_zero` |
| Scaled scalar losses and abstract tensor-functional interface | `lean/AdelicFunctor.lean` | Proved: `scalar_loss_tsum_zero`, `soft`, `TensorFunctional`, `value_sharedLabel` |
| Block-tensor closure / rank / cost model | `lean/BlockClosure.lean` | Proved for the block model |

Python-level D1 deck research (not Lean-formalized yet): D1 determines all
trees of diameter at most 5, all spiders, caterpillars of core length at most
4, and several restricted diameter-6 classes; see
[D1_DECK_SUMMARY.md](D1_DECK_SUMMARY.md). The general-tree and general-graph
questions remain open.

The key identity-flattening statement is:

```lean
theorem rank_bound_identity
    (hq : 1 ≤ q) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (Fin r) (Fin r) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (1 - (Z + G))) ≤ ε * Real.sqrt r) :
    (1 - ε ^ 2) * r *
      ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
        ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ)
```

## What is not proved (important)

- The **Theorem 2.1 value layer** is proved for arbitrary finite cuts of
  shared-index products; `D_I(d)` and the factor product are in
  `ATGTensorAlgebra.lean`. `tensorPower`/`directCopies` are special cases of
  this more general `tensorProduct` language; no claim is made about
  `LowError` beyond its existing definition.
- **OpenAI 2026-12-14 follow-up** Theorem 1.3 is not formalized; only the
  scalar rational product-formula prelude is in `AdelicPrelude.lean`.
  `AdelicFunctor.lean` adds arbitrary-scale scalar losses and an abstract
  tensor-functional interface, but not placements, mean width, or local laws.
- **Definition 16.1 polynomial certificates** and the later spectral/number-
  field transfer theory are not formalized.
- No claim of a complete infinite or transfinite semantics for arbitrary
  set-valued costs; the finite/closure layer is separate.

See [STATEMENT_MAP.md](STATEMENT_MAP.md) for the current open rows.

## Verify locally

Python-side checks (no third-party runtime dependencies):

```powershell
python verify_statement_map.py
python -m unittest discover -s . -q
```

The statement-map checker verifies Lean file names, declaration names,
LaTeX source labels, and metadata. It does **not** check mathematical
equivalence of statements and is not a Lean proof checker.

Lean-side build (Lean 4.36.0 + Mathlib v4.36.0):

```powershell
cd lean
lake build
```

The Lean files were checked in a Lean 4.36.0 + Mathlib v4.36.0 environment;
the two central ATG files are `ATGAssembly.lean` and `ATGGeneralY.lean`.

## Repository map

- `lean/ATGTensor.lean` — Definition 5.1 definitions and finite witness layer.
- `lean/ATGRankBound.lean`, `lean/ATGDivisibility.lean` — Theorem 2.1 tools.
- `lean/ATGAssembly.lean` — identity-flattening Theorem 2.1.
- `lean/ATGGeneralY.lean` — block-type, two-site, and embedding reductions.
- `lean/ATGGeneralCut.lean` — arbitrary finite-cut reduction and the
  `SharedFamily`/`cutFlattening` interface.
- `lean/ATGTensorBridge.lean` — shared-index product tensor, cut flattening,
  Frobenius norm bridge, and Tensor-value Theorem 2.1.
- `lean/ATGTensorAlgebra.lean` — `D_I(d)` (`sharedD`), `tensorProduct`,
  `sharedY_eq_tensorProduct`, and algebraic laws for tensor operations.
- `lean/AdelicPrelude.lean` — rational p-adic absolute values and the scalar
  product formula (a prelude for the Dec 14 Theorem 1.3).
- `lean/AdelicFunctor.lean` — arbitrary-scale scalar loss identities and an
  abstract `TensorFunctional` interface with `value_sharedLabel`.
- `lean/BlockClosure.lean` — block-tensor closure/cost model.
- `statement_map` machinery: `statement_map.json`, `verify_statement_map.py`,
  `test_statement_map.py`.
- `ONLINE_RESEARCH.md` and `SIMULTANEOUS_ADELIC_NOTES.md` — literature notes.
- `D1_DECK_SUMMARY.md`, `D1_DECK_PROOF_ATTEMPT.md`, and `team/` — D1 deck
  statements, chronological proof/audit notes, and team reports.
- `atg-team/` — task reports and attempts; these are process records, not
  all of them are part of the formal theorem surface.

## Boundaries

This is a research artifact: small enough to audit, explicit about what
fails to be proved, and written for readers who want to check the Lean
statements rather than read a press release.
