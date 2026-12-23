import PowerSetLift
import OrbitFamily

/-!
# Orbit families through the power-set lift

This bridges the two finite semantics:

* `orbitFamily F S` is the family of all iterates of `F` from `S`;
* `liftOperator F` acts on families by mapping `F` over their members.

Because a singleton family remains a singleton under iteration, the orbit
family is the same as the union of all singleton family iterates.
-/

namespace HigherCost

theorem orbitFamily_eq_iUnion_lift_singletons {α : Type*} [DecidableEq α]
    (F : Finset α → Finset α) (S : Finset α) :
    orbitFamily F S =
      {T | ∃ n : ℕ, (liftOperator F)^[n] {S} = {T}} := by
  ext T
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, by rw [liftOperator_iterate_singleton]⟩
  · rintro ⟨n, h⟩
    refine ⟨n, ?_⟩
    have h' : (liftOperator F)^[n] {S} = {F^[n] S} :=
      liftOperator_iterate_singleton F S n
    rw [h'] at h
    exact (Finset.singleton_injective h).symm

end HigherCost
