import Mathlib
import RelationCost

/-!
# Reachability as an ω-union for relation-generated operators

For a relation-generated operator `relationImage R`, the union of all finite
iterates from `S` is the least fixed point containing `S` and closed under
`R`.  No finiteness assumption is needed here; the relation operator preserves
arbitrary unions, so the ω-union is already closed.
-/

namespace HigherCost

variable {α : Type*}

/-- The ω-union of all finite relation iterates from `S`. -/
def omegaReach (R : Set (α × α)) (S : Set α) : Set α :=
  ⋃ n : ℕ, (relationImage R)^[n] S

theorem subset_omegaReach (R : Set (α × α)) (S : Set α) :
    S ⊆ omegaReach R S := by
  intro x hx
  change x ∈ (⋃ n : ℕ, (relationImage R)^[n] S)
  rw [Set.mem_iUnion]
  exact ⟨0, by simpa using hx⟩

theorem iterate_subset_omegaReach (R : Set (α × α)) (S : Set α) (n : ℕ) :
    (relationImage R)^[n] S ⊆ omegaReach R S := by
  intro x hx
  change x ∈ (⋃ n : ℕ, (relationImage R)^[n] S)
  rw [Set.mem_iUnion]
  exact ⟨n, hx⟩

theorem relationImage_omegaReach_subset (R : Set (α × α)) (S : Set α) :
    relationImage R (omegaReach R S) ⊆ omegaReach R S := by
  intro y hy
  rw [relationImage] at hy
  rcases hy with ⟨x, hx, hxy⟩
  change x ∈ (⋃ n : ℕ, (relationImage R)^[n] S) at hx
  rw [Set.mem_iUnion] at hx
  rcases hx with ⟨n, hn⟩
  change y ∈ (⋃ n : ℕ, (relationImage R)^[n] S)
  rw [Set.mem_iUnion]
  refine ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply']
  exact ⟨x, hn, hxy⟩

theorem omegaReach_fixed (R : Set (α × α)) (S : Set α) :
    S ∪ relationImage R (omegaReach R S) = omegaReach R S := by
  apply Set.Subset.antisymm
  · exact Set.union_subset (subset_omegaReach R S) (relationImage_omegaReach_subset R S)
  · intro x hx
    change x ∈ (⋃ n : ℕ, (relationImage R)^[n] S) at hx
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨n, hn⟩
    cases n with
    | zero =>
        exact Or.inl (by simpa using hn)
    | succ n =>
        rw [Function.iterate_succ_apply'] at hn
        exact Or.inr (relationImage_monotone R (iterate_subset_omegaReach R S n) hn)

theorem omegaReach_least (R : Set (α × α)) (S X : Set α)
    (hS : S ⊆ X) (hclosed : relationImage R X ⊆ X) :
    omegaReach R S ⊆ X := by
  have hiter : ∀ n : ℕ, (relationImage R)^[n] S ⊆ X := by
    intro n
    induction n with
    | zero => simpa using hS
    | succ n ih =>
        intro z hz
        rw [Function.iterate_succ_apply'] at hz
        exact hclosed (relationImage_monotone R ih hz)
  intro y hy
  change y ∈ (⋃ n : ℕ, (relationImage R)^[n] S) at hy
  rw [Set.mem_iUnion] at hy
  rcases hy with ⟨n, hn⟩
  exact hiter n hn

theorem omegaReach_monotone (R : Set (α × α)) :
    Monotone (omegaReach R) := by
  intro S T hST
  apply omegaReach_least R S (omegaReach R T)
  · exact hST.trans (subset_omegaReach R T)
  · exact relationImage_omegaReach_subset R T

theorem omegaReach_idempotent (R : Set (α × α)) (S : Set α) :
    omegaReach R (omegaReach R S) = omegaReach R S := by
  apply Set.Subset.antisymm
  · apply omegaReach_least R (omegaReach R S) (omegaReach R S)
    · exact subset_rfl
    · exact relationImage_omegaReach_subset R S
  · exact subset_omegaReach R (omegaReach R S)

theorem omegaReach_closure (R : Set (α × α)) :
    Monotone (omegaReach R) ∧
      (∀ S : Set α, S ⊆ omegaReach R S) ∧
      (∀ S : Set α, omegaReach R (omegaReach R S) = omegaReach R S) :=
  ⟨omegaReach_monotone R, subset_omegaReach R, omegaReach_idempotent R⟩

end HigherCost
