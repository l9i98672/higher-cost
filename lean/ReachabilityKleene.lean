import Mathlib
import ClosureLFP
import TransfiniteIteration

/-!
# Reachability as Kleene iteration and as an ordinal-stage limit

This assembles the relation-closure equivalences:

* `omegaReach R S` is the ω-union of the `reachHom` iterates from `∅`;
* it is the least fixed point `(reachHom R S).lfp`;
* some ordinal stage of `OrdinalApprox.lfpApprox` reaches it.
-/

namespace HigherCost

open OrdinalApprox

variable {α : Type*}

/-- The least relation-closed reachability set is the ω-union of the
reachability operator's iterates from `∅`. -/
theorem omegaReach_eq_iUnion_reachHom_iterate (R : Set (α × α)) (S : Set α) :
    omegaReach R S = ⋃ n : ℕ, (reachHom R S)^[n] ∅ := by
  apply Set.Subset.antisymm
  · have hsub : ∀ n : ℕ,
        (relationImage R)^[n] S ⊆ (reachHom R S)^[n + 1] ∅ := by
      intro n
      induction n with
      | zero =>
          change S ⊆ S ∪ relationImage R ∅
          exact Set.subset_union_left
      | succ n ih =>
          have hstep : relationImage R ((relationImage R)^[n] S) ⊆
              relationImage R ((reachHom R S)^[n + 1] ∅) :=
            relationImage_monotone R ih
          have hsubset : relationImage R ((reachHom R S)^[n + 1] ∅) ⊆
              reachHom R S ((reachHom R S)^[n + 1] ∅) :=
            Set.subset_union_right
          simpa [Function.iterate_succ_apply'] using hstep.trans hsubset
    intro x hx
    change x ∈ (⋃ n : ℕ, (relationImage R)^[n] S) at hx
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨n, hn⟩
    rw [Set.mem_iUnion]
    exact ⟨n + 1, hsub n hn⟩
  · have hsub : ∀ n : ℕ,
        (reachHom R S)^[n] ∅ ⊆ omegaReach R S := by
      intro n
      induction n with
      | zero =>
          intro x hx
          simp at hx
      | succ n ih =>
          rw [Function.iterate_succ_apply']
          change S ∪ relationImage R ((reachHom R S)^[n] ∅) ⊆ omegaReach R S
          exact Set.union_subset (subset_omegaReach R S)
            ((relationImage_monotone R ih).trans (relationImage_omegaReach_subset R S))
    intro x hx
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨n, hn⟩
    exact hsub n hn

/-- Some ordinal stage of the transfinite approximation reaches the
relation-reachability closure. -/
theorem omegaReach_at_some_ordinal (R : Set (α × α)) (S : Set α) :
    ∃ a : Ordinal, lfpApprox (reachHom R S) ⊥ a = omegaReach R S := by
  rw [← reachHom_lfp_eq_omegaReach]
  exact transfinite_lfpApprox_exists_eq_lfp (reachHom R S)

end HigherCost
