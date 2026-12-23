import Mathlib
import OmegaReach

/-!
# Closure operators from relation reachability

A closure operator on sets is monotone, extensive, and idempotent.  Relation
reachability provides a concrete family of examples.
-/

namespace HigherCost

variable {α : Type*}

/-- A bundled closure operator on sets. -/
structure ClosureOperator (α : Type*) where
  toFun : Set α → Set α
  monotone' : Monotone toFun
  extensive' : ∀ S : Set α, S ⊆ toFun S
  idempotent' : ∀ S : Set α, toFun (toFun S) = toFun S

/-- Relation reachability as a bundled closure operator. -/
def omegaReachClosure (R : Set (α × α)) : ClosureOperator α where
  toFun := omegaReach R
  monotone' := omegaReach_monotone R
  extensive' := subset_omegaReach R
  idempotent' := omegaReach_idempotent R

@[simp] theorem omegaReachClosure_apply (R : Set (α × α)) (S : Set α) :
    (omegaReachClosure R).toFun S = omegaReach R S :=
  rfl

end HigherCost
