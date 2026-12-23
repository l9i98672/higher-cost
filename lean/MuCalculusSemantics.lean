import Mathlib

/-!
# Arbitrary-depth modal μ-calculus syntax and finite-set lattice semantics

This file gives a first arbitrary-depth Lean semantics for the modal
μ-calculus.  A formula is evaluated on an arbitrary state type using the
complete lattice of subsets.  `Lfp` is the infimum of pre-fixed sets and
`Gfp` is the supremum of post-fixed sets; this definition is total for every
syntax and therefore allows arbitrary nesting without needing a well-founded
term parser.

For positive/monotone bodies these coincide with the usual least/greatest
fixed points; the fixed-point independence proof is in
`MuCalculusMonotone.lean`.  A concrete finite-graph evaluator remains open.
-/

namespace HigherCost

universe u

/-- A modal μ-calculus formula over an arbitrary state type. -/
inductive MuFormula (α : Type u) where
  | const (S : Set α)
  | var (name : ℕ)
  | union (left right : MuFormula α)
  | inter (left right : MuFormula α)
  | diamond (body : MuFormula α)
  | box (body : MuFormula α)
  | lfp (name : ℕ) (body : MuFormula α)
  | gfp (name : ℕ) (body : MuFormula α)

variable {α : Type u}

/-- Evaluate a formula relative to a successor relation and an environment. -/
noncomputable def muEval (succ : α → Set α) :
    MuFormula α → (ℕ → Set α) → Set α
  | .const S, _ => S
  | .var name, env => env name
  | .union left right, env => muEval succ left env ∪ muEval succ right env
  | .inter left right, env => muEval succ left env ∩ muEval succ right env
  | .diamond body, env =>
      {v | ∃ w ∈ succ v, w ∈ muEval succ body env}
  | .box body, env =>
      {v | ∀ w ∈ succ v, w ∈ muEval succ body env}
  | .lfp name body, env =>
      sInf {X : Set α | muEval succ body (Function.update env name X) ⊆ X}
  | .gfp name body, env =>
      sSup {X : Set α | X ⊆ muEval succ body (Function.update env name X)}

end HigherCost
