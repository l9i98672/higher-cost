import Mathlib
import OmegaReach

/-!
# Reachability closure as an `OrderHom.lfp`

For a relation `R` and start set `S`, the monotone operator
`X ↦ S ∪ relationImage R X` has a least fixed point in the complete lattice
of sets.  This file identifies it with the ω-union `omegaReach R S`.
-/

namespace HigherCost

variable {α : Type*}

/-- The reachability operator as a bundled monotone map on sets. -/
def reachHom (R : Set (α × α)) (S : Set α) : Set α →o Set α where
  toFun X := S ∪ relationImage R X
  monotone' := by
    intro X Y hXY z hz
    change z ∈ S ∨ z ∈ relationImage R X at hz
    change z ∈ S ∨ z ∈ relationImage R Y
    rcases hz with hzS | hzR
    · exact Or.inl hzS
    · exact Or.inr (relationImage_monotone R hXY hzR)

theorem reachHom_lfp_eq_omegaReach (R : Set (α × α)) (S : Set α) :
    (reachHom R S).lfp = omegaReach R S := by
  apply Set.Subset.antisymm
  · apply (reachHom R S).lfp_le_fixed
    exact omegaReach_fixed R S
  · have hfix : S ∪ relationImage R ((reachHom R S).lfp) =
        (reachHom R S).lfp := by
      change (reachHom R S) ((reachHom R S).lfp) = (reachHom R S).lfp
      exact (reachHom R S).map_lfp
    apply omegaReach_least R S
    · intro z hz
      rw [← hfix]
      exact Or.inl hz
    · have hrel : relationImage R ((reachHom R S).lfp) ⊆
          S ∪ relationImage R ((reachHom R S).lfp) := Set.subset_union_right
      rw [hfix] at hrel
      exact hrel

end HigherCost
