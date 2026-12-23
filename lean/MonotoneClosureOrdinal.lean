import Mathlib
import MonotoneClosure
import TransfiniteIteration

/-!
# Ordinal approximation of the monotone closure

For any monotone `F : Set α →o Set α`, the least fixed point of
`X ↦ S ∪ F(X)` is reached by some ordinal stage of Mathlib's
`OrdinalApprox.lfpApprox`.
-/

namespace HigherCost

open OrdinalApprox

variable {α : Type*}

theorem monotoneClosure_at_some_ordinal (F : Set α →o Set α) (S : Set α) :
    ∃ a : Ordinal, lfpApprox (closeStep F S) ⊥ a = monotoneClosure F S := by
  change ∃ a : Ordinal, lfpApprox (closeStep F S) ⊥ a = (closeStep F S).lfp
  exact transfinite_lfpApprox_exists_eq_lfp (closeStep F S)

end HigherCost
