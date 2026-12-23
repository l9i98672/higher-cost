import Mathlib
import MuCalculusSemantics

/-!
# Finite-state wrapper for μ-calculus evaluation

For a finite state type, this packages the set-valued semantics into a
`Finset`-valued interface.  It is not yet a computable fixed-point evaluator:
the underlying `sInf`/`sSup` fixed points are still semantic, not an
executable iteration.
-/

namespace HigherCost

universe u

variable {α : Type u} [Fintype α]

noncomputable def muEvalFinite (succ : α → Set α) (f : MuFormula α)
    (env : ℕ → Finset α) : Finset α := by
  classical
  exact (muEval succ f (fun n => (env n : Set α))).toFinset

theorem muEvalFinite_spec (succ : α → Set α) (f : MuFormula α)
    (env : ℕ → Finset α) :
    (muEvalFinite succ f env : Set α) =
      muEval succ f (fun n => (env n : Set α)) := by
  classical
  simp [muEvalFinite]

end HigherCost
