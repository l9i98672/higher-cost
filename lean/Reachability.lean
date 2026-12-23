import Mathlib
import OmegaClosure

/-!
# Finite relation reachability closure

For a finite relation `R`, the relation-image step is monotone.  The
least fixed point of `X ↦ S ∪ step R X` is the finite reachability closure
of `S`; this file records that construction and its closure property.
-/

namespace HigherCost

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Set-valued image of a finite relation on finite sets. -/
noncomputable def relationStep (R : α → α → Prop) (S : Finset α) : Finset α := by
  classical
  exact S.biUnion (fun x => Finset.univ.filter (fun y => R x y))

theorem relationStep_monotone (R : α → α → Prop) :
    Monotone (relationStep R) := by
  classical
  intro S T hST y hy
  rw [relationStep, Finset.mem_biUnion] at hy ⊢
  rcases hy with ⟨x, hxS, hxy⟩
  exact ⟨x, hST hxS, hxy⟩

/-- Add the starting set to the relation step. -/
noncomputable def reachOperator (R : α → α → Prop) (S : Finset α)
    (X : Finset α) : Finset α :=
  S ∪ relationStep R X

theorem reachOperator_monotone (R : α → α → Prop) (S : Finset α) :
    Monotone (reachOperator R S) := by
  intro X Y hXY z hz
  rw [reachOperator, Finset.mem_union] at hz ⊢
  rcases hz with hzS | hzR
  · exact Or.inl hzS
  · exact Or.inr (relationStep_monotone R hXY hzR)

/-- A finite relation has a least reachability-closed set containing `S`. -/
theorem finite_relation_least_fixed_point (R : α → α → Prop)
    (S : Finset α) :
    ∃ X : Finset α,
      X = S ∪ relationStep R X ∧
      ∀ Y : Finset α, Y = S ∪ relationStep R Y → X ⊆ Y := by
  obtain ⟨X, hX, hleast⟩ :=
    finite_monotone_least_fixed_point (reachOperator R S) (reachOperator_monotone R S)
  refine ⟨X, by simpa [reachOperator] using hX.symm, ?_⟩
  intro Y hY
  exact hleast Y (by simpa [reachOperator] using hY.symm)

/-- A fixed point of the reachability operator is closed under `R`. -/
theorem reachOperator_fixed_closed (R : α → α → Prop)
    {S X : Finset α} (hX : X = S ∪ relationStep R X) :
    S ⊆ X ∧ ∀ x ∈ X, ∀ y : α, R x y → y ∈ X := by
  constructor
  · rw [hX]
    exact Finset.subset_union_left
  · intro x hx y hxy
    have hstep : y ∈ relationStep R X := by
      rw [relationStep, Finset.mem_biUnion]
      exact ⟨x, hx, by simp [hxy]⟩
    rw [hX]
    exact Finset.mem_union_right _ hstep

end HigherCost
