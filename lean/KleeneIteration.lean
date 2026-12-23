import Mathlib

/-!
# Kleene's fixed point theorem for ω-continuous operators

This is a small named wrapper around Mathlib's
`fixedPoints.lfp_eq_sSup_iterate`: on a complete lattice, the least
fixed point of an ω-continuous monotone operator is the supremum of the
ω-iterates from bottom.

The theorem is not formalized here for non-monotone operators or for
transfinite iteration beyond the ω-level; those require extra limit
data or a different semantics.
-/

namespace HigherCost

open OmegaCompletePartialOrder

theorem kleene_lfp_eq_iSup_iterate {α : Type*} [CompleteLattice α]
    (F : α →o α) (h : ωScottContinuous (F : α → α)) :
    OrderHom.lfp F = ⨆ n : ℕ, ((F : α → α)^[n]) ⊥ :=
  fixedPoints.lfp_eq_sSup_iterate F h

end HigherCost
