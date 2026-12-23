import Mathlib

/-!
# A finite non-monotone cycle

The complement operator on `Finset Bool` is non-monotone and has no fixed
point: its orbit from any set has period two.  This is a concrete warning
that without monotonicity there need not be a least fixed point or a
canonical limiting cost.
-/

namespace HigherCost

/-- Complement inside `{false, true}`. -/
def complementSet (S : Finset Bool) : Finset Bool :=
  ({false, true} : Finset Bool) \ S

theorem complementSet_iterate_two (S : Finset Bool) :
    (complementSet^[2]) S = S := by
  ext x
  simp [complementSet]

theorem complementSet_no_fixed_point (S : Finset Bool) :
    complementSet S ≠ S := by
  decide +revert

theorem complementSet_not_monotone : ¬ Monotone complementSet := by
  intro h
  have hsub : ({true} : Finset Bool) ⊆ ({false, true} : Finset Bool) := by decide
  have hle := h hsub
  simp [complementSet] at hle

theorem complementSet_not_union_preserving :
    ∃ S T : Finset Bool,
      complementSet (S ∪ T) ≠ complementSet S ∪ complementSet T := by
  refine ⟨∅, {true}, ?_⟩
  decide

end HigherCost
