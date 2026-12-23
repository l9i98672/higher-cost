import Mathlib

/-!
# Orbit family of an arbitrary finite-set operator

Even when an operator is non-monotone, its orbit family is a canonical
set of finite sets: the least set containing the start and closed under the
operator.  This file records that universal property.
-/

namespace HigherCost

variable {α : Type*}

/-- All finite iterates of `F` starting at `S`, as a set of finite sets. -/
def orbitFamily (F : Finset α → Finset α) (S : Finset α) : Set (Finset α) :=
  {T | ∃ n : ℕ, T = F^[n] S}

theorem mem_orbitFamily {F : Finset α → Finset α} {S T : Finset α} :
    T ∈ orbitFamily F S ↔ ∃ n : ℕ, T = F^[n] S :=
  Iff.rfl

/-- The orbit family is closed under one application of `F`. -/
theorem orbitFamily_closed (F : Finset α → Finset α) (S : Finset α) :
    ∀ T ∈ orbitFamily F S, F T ∈ orbitFamily F S := by
  intro T hT
  rcases hT with ⟨n, rfl⟩
  refine ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply']

/-- The orbit family is the least `F`-closed set containing the start. -/
theorem orbitFamily_least (F : Finset α → Finset α) (S : Finset α)
    (A : Set (Finset α)) (hS : S ∈ A)
    (hclosed : ∀ T ∈ A, F T ∈ A) :
    orbitFamily F S ⊆ A := by
  intro T hT
  rcases hT with ⟨n, rfl⟩
  induction n with
  | zero => simpa using hS
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hclosed _ ih

/-- The orbit family is finite whenever the underlying finite-set type is finite. -/
theorem orbitFamily_finite [Fintype α] (F : Finset α → Finset α) (S : Finset α) :
    (orbitFamily F S).Finite :=
  Set.toFinite _

end HigherCost
