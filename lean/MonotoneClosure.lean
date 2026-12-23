import Mathlib
import ClosureOperator

/-!
# Closure operators from arbitrary monotone set maps

For a monotone `F : Set α →o Set α`, the least fixed point of
`X ↦ S ∪ F(X)` is the least `F`-closed set containing `S`.  This generalises
relation reachability and yields a bundled closure operator.
-/

namespace HigherCost

variable {α : Type*}

/-- The operator `X ↦ S ∪ F(X)` as a bundled monotone map. -/
def closeStep (F : Set α →o Set α) (S : Set α) : Set α →o Set α where
  toFun X := S ∪ F X
  monotone' := by
    intro X Y hXY z hz
    change z ∈ S ∨ z ∈ F X at hz
    change z ∈ S ∨ z ∈ F Y
    rcases hz with hzS | hzF
    · exact Or.inl hzS
    · exact Or.inr (F.monotone hXY hzF)

/-- The least fixed point of `X ↦ S ∪ F(X)`, i.e. the least `F`-closed set
containing `S`. -/
def monotoneClosure (F : Set α →o Set α) (S : Set α) : Set α :=
  (closeStep F S).lfp

theorem monotoneClosure_extensive (F : Set α →o Set α) (S : Set α) :
    S ⊆ monotoneClosure F S := by
  have hfix : closeStep F S (monotoneClosure F S) = monotoneClosure F S :=
    (closeStep F S).map_lfp
  change S ∪ F (monotoneClosure F S) = monotoneClosure F S at hfix
  rw [← hfix]
  exact Set.subset_union_left

theorem monotoneClosure_closed (F : Set α →o Set α) (S : Set α) :
    F (monotoneClosure F S) ⊆ monotoneClosure F S := by
  have hfix : closeStep F S (monotoneClosure F S) = monotoneClosure F S :=
    (closeStep F S).map_lfp
  change S ∪ F (monotoneClosure F S) = monotoneClosure F S at hfix
  have hsub : F (monotoneClosure F S) ⊆
      S ∪ F (monotoneClosure F S) := Set.subset_union_right
  rw [hfix] at hsub
  exact hsub

theorem monotoneClosure_monotone (F : Set α →o Set α) :
    Monotone (monotoneClosure F) := by
  intro S T hST
  apply (closeStep F S).lfp_le
  exact Set.union_subset (hST.trans (monotoneClosure_extensive F T))
    (monotoneClosure_closed F T)

theorem monotoneClosure_idempotent (F : Set α →o Set α) (S : Set α) :
    monotoneClosure F (monotoneClosure F S) = monotoneClosure F S := by
  apply Set.Subset.antisymm
  · apply (closeStep F (monotoneClosure F S)).lfp_le
    exact Set.union_subset subset_rfl (monotoneClosure_closed F S)
  · exact monotoneClosure_extensive F (monotoneClosure F S)

/-- The bundled closure operator associated with a monotone set map. -/
def monotoneClosureOperator (F : Set α →o Set α) : ClosureOperator α where
  toFun := monotoneClosure F
  monotone' := monotoneClosure_monotone F
  extensive' := monotoneClosure_extensive F
  idempotent' := monotoneClosure_idempotent F

@[simp] theorem monotoneClosureOperator_apply (F : Set α →o Set α) (S : Set α) :
    (monotoneClosureOperator F).toFun S = monotoneClosure F S :=
  rfl

end HigherCost
