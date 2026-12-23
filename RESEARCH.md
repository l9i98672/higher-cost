# Research notes: higher-order and infinite cost semantics

## 0. Starting point

In f2toy, a `CostOperator` is a finite set map

`C : Finset α → Finset α`,

and its iteration is deterministic once `C` is fixed.  The previous project
closed the deterministic case:

- finite-type orbits are eventually periodic;
- a deterministic step `T : α → α` gives the canonical image cost
  `Cost_T(S) = T[S]`;
- a finite-support Turing configuration can be encoded as a finite set, with
  the encoded step implementing `Cost_T`.

What remains open is the case where `C` itself is genuinely set-valued and
may be lifted to the next order.

## 1. Typed power-set tower

Start with a collection of states `U`.

```
U_0 = U
U_{n+1} = P(U_n)        (or the finite-power-set version P_fin(U_n))
```

For an operator `C_n : U_n → U_n`, its **power-set lift** is

```
lift(C_n) : P(U_n) → P(U_n)
lift(C_n)(A) = { C_n(a) | a ∈ A }.
```

Then `Cost_{n+1} = lift(C_n)` acts on the next level.  Iterating this
construction produces a tower of operators `C_0, C_1 = lift(C_0), ...`.

Questions:

- Which equations hold between `lift`, composition, fixed points and
  iteration?  (For example, does `lift(C)^n({S}) = {C^n(S)}`?)
- Does a fixed point of `C` lift to a fixed point of `lift(C)`?  (A fixed
  point `{S}` may map to `{C(S)} = {S}`, so a singleton fixed point lifts.
  Other fixed points need not.)
- Is the tower canonical as a *graded* structure, even though different
  underlying cost rules give different towers?

## 2. Finite iteration and monotonicity

If `U` is finite, `P(U)` is finite.  Every self-map `F : P(U) → P(U)`
has an eventually periodic orbit, as proved in f2toy's `SetCost.lean`.

Monotonicity gives a stronger statement on a finite lattice:

```
if S ⊆ T then C(S) ⊆ C(T),
```

then `S ⊆ C(S)` implies the orbit is an increasing chain and stabilizes at a
fixed point in at most `|P(U)|` steps; more generally the least fixed point
above `S` is reached.  Without monotonicity, an increasing set chain need not
remain increasing and the orbit may cycle.

## 3. Infinite and transfinite iteration

For a complete lattice `L` and a monotone `C : L → L`:

- define `C^0(S) = S`, `C^(α+1)(S) = C(C^α(S))`;
- at a limit ordinal `λ`, if `C` is continuous (preserves directed suprema),
  set `C^λ(S) = sup_{α<λ} C^α(S)`;
- Knaster–Tarski guarantees fixed points; Kleene iteration reaches the least
  fixed point above `S` when `C` is continuous.

Without monotonicity there is no canonical "limit of the orbit"; a topology or
additional limit rule must be supplied.  Without continuity, transfinite
iteration may require ordinals beyond `ω`.

Research questions:

- which finite-set operators are naturally continuous / monotone?
- what is the ordinal height of the iteration for finite-set power towers?
- how should Cost_of^α be defined so that `Cost^(ω+1) = C(Cost^ω)`?
- can we formalise `Ordinal`-indexed iteration without importing a large
  set-theoretic hierarchy into the executable prototype?

## 4. Halting and undecidability boundaries

General Turing-computable rules make the following undecidable:

- whether an orbit ever reaches a fixed point / halting state;
- whether two different rules have the same orbit on all inputs;
- whether a cost sequence eventually stabilises.

Finite-state and bounded-step questions remain decidable by exhaustive
enumeration.  A main goal is to separate:

1. finite combinatorial facts (eventual periodicity, finite-lattice
   monotone convergence);
2. computable finite observation (`max_steps`, cycle detection);
3. genuinely undecidable infinitary questions.

## 5. Semantics and uniqueness

The deterministic image semantics from f2toy is unique once `(U, T)` is fixed:

```
Cost_T(S) = T[S],   Cost_T^n(S) = {T^n(s) : s ∈ S}.
```

For a general set-valued rule `C(S)`, a semantics must specify:

- the universe/type at every level;
- whether "cost" means one-step image, reachable closure, run-length set,
  or a power-set lift;
- the comparison relation between two cost sets (inclusion, domination,
  cardinality, ...).

Uniqueness will therefore be stated relative to a structure, not as an
absolute property of the word "cost".

## 6. Near-term plan

1. Build finite power-set lifting and orbit examples in `prototype.py`.
2. Prove finite monotone fixed-point convergence in Lean (reusing f2toy's
   `SetCost.lean`).
3. Specify an `ω`-iteration for monotone operators and test the hypotheses.
4. Document where transfinite iteration needs new assumptions.
5. Keep undecidability statements as boundaries, not as claims of a
   completed decision procedure.
