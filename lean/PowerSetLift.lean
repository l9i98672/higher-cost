import Mathlib

/-!
# Power-set lift of a finite-set operator

For `F : Finset α → Finset α`, the power-set lift acts on families of
finite sets by `A ↦ {F(S) : S ∈ A}`.  This file records its iteration
formula, compatibility with composition, and singleton orbit.
-/

namespace HigherCost

variable {α : Type*} [DecidableEq α]

/-- Lift `F` to an operator on families of finite sets. -/
def liftOperator (F : Finset α → Finset α) :
    Finset (Finset α) → Finset (Finset α) :=
  fun A => A.image F

theorem liftOperator_apply (F : Finset α → Finset α) (A : Finset (Finset α)) :
    liftOperator F A = A.image F := rfl

theorem liftOperator_monotone (F : Finset α → Finset α) :
    Monotone (liftOperator F) := by
  intro A B hAB T hT
  rw [liftOperator, Finset.mem_image] at hT ⊢
  rcases hT with ⟨S, hS, rfl⟩
  exact ⟨S, hAB hS, rfl⟩

theorem liftOperator_singleton_fixed (F : Finset α → Finset α) (S : Finset α)
    (hS : F S = S) :
    liftOperator F {S} = {S} := by
  simp [liftOperator, hS]

/-- Iteration of the lift applies `F^[n]` to every member. -/
theorem liftOperator_iterate_apply (F : Finset α → Finset α)
    (A : Finset (Finset α)) (n : ℕ) :
    (liftOperator F)^[n] A = A.image (F^[n]) := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      rw [liftOperator, ih, Finset.image_image]
      have hcomp : F ∘ F^[n] = F^[n + 1] := by
        funext x
        rw [Function.comp_apply, Function.iterate_succ_apply']
      rw [hcomp]

/-- The lift preserves operator composition. -/
theorem liftOperator_comp (F G : Finset α → Finset α) :
    liftOperator (F ∘ G) = liftOperator F ∘ liftOperator G := by
  funext A
  simp [liftOperator, Finset.image_image]

/-- A singleton family iterates to a singleton family. -/
theorem liftOperator_iterate_singleton (F : Finset α → Finset α)
    (S : Finset α) (n : ℕ) :
    (liftOperator F)^[n] {S} = {F^[n] S} := by
  rw [liftOperator_iterate_apply]
  simp

end HigherCost
