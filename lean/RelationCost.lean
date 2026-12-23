import Mathlib

/-!
# Relation-generated set-valued cost operators

An arbitrary set-valued operator `C` need not be monotone.  A natural
monotone subclass comes from a relation `R : Set (α × α)`:
`image R S = {y | ∃ x ∈ S, (x, y) ∈ R}`.  Such an operator preserves unions
and has a canonical reachability-closure semantics.
-/

namespace HigherCost

variable {α : Type*}

/-- Image of a set under a binary relation. -/
def relationImage (R : Set (α × α)) (S : Set α) : Set α :=
  {y | ∃ x, x ∈ S ∧ (x, y) ∈ R}

theorem relationImage_monotone (R : Set (α × α)) :
    Monotone (relationImage R) := by
  intro S T hST y hy
  rcases hy with ⟨x, hx, hxy⟩
  exact ⟨x, hST hx, hxy⟩

theorem relationImage_empty (R : Set (α × α)) :
    relationImage R ∅ = ∅ := by
  ext y
  simp [relationImage]

theorem relationImage_union (R : Set (α × α)) (S T : Set α) :
    relationImage R (S ∪ T) = relationImage R S ∪ relationImage R T := by
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    rcases hx with hx | hx
    · exact Or.inl ⟨x, hx, hxy⟩
    · exact Or.inr ⟨x, hx, hxy⟩
  · rintro (⟨x, hx, hxy⟩ | ⟨x, hx, hxy⟩)
    · exact ⟨x, Or.inl hx, hxy⟩
    · exact ⟨x, Or.inr hx, hxy⟩

theorem relationImage_iUnion {ι : Sort*} (R : Set (α × α)) (S : ι → Set α) :
    relationImage R (⋃ i, S i) = ⋃ i, relationImage R (S i) := by
  ext y
  simp only [relationImage, Set.mem_iUnion]
  constructor
  · rintro ⟨x, hx, hxy⟩
    rcases hx with ⟨i, hi⟩
    exact ⟨i, x, hi, hxy⟩
  · rintro ⟨i, x, hi, hxy⟩
    exact ⟨x, ⟨i, hi⟩, hxy⟩

end HigherCost
