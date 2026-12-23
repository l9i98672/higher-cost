import Mathlib
import OmegaClosure

/-!
# Finite reachability games: attractor fixed points

This file formalises the least-fixed-point attractor from the Python
`game_semantics` prototype.  A vertex owned by the player is accepted when
some successor is accepted; an opponent vertex is accepted when every
successor is accepted.  The resulting operator is monotone, so the finite
monotone fixed-point theorem provides its least fixed point.
-/

namespace HigherCost

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A finite two-player arena with a deterministic owner per vertex. -/
structure Game (V : Type u) where
  owner : V → Bool
  succ : V → Finset V

/-- One attractor step for player `p` and target `T`. -/
noncomputable def attrStep (G : Game V) (p : Bool) (T X : Finset V) : Finset V := by
  classical
  exact T ∪ Finset.univ.filter (fun v =>
    if G.owner v = p then
      ∃ w ∈ G.succ v, w ∈ X
    else
      ∀ w ∈ G.succ v, w ∈ X)

theorem attrStep_monotone (G : Game V) (p : Bool) (T : Finset V) :
    Monotone (attrStep G p T) := by
  intro X Y hXY v hv
  classical
  rw [attrStep, Finset.mem_union] at hv ⊢
  rcases hv with hT | hf
  · exact Or.inl hT
  · right
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨hf.1, ?_⟩
    by_cases hown : G.owner v = p
    · simp only [hown, ite_true] at hf ⊢
      rcases hf.2 with ⟨w, hw, hwX⟩
      exact ⟨w, hw, hXY hwX⟩
    · simp only [hown, ite_false] at hf ⊢
      intro w hw
      exact hXY (hf.2 w hw)

/-- The monotone attractor operator always has a least fixed point. -/
theorem attrStep_least_fixed_point_exists (G : Game V) (p : Bool) (T : Finset V) :
    ∃ A : Finset V,
      attrStep G p T A = A ∧
      ∀ Y : Finset V, attrStep G p T Y = Y → A ⊆ Y :=
  finite_monotone_least_fixed_point (attrStep G p T) (attrStep_monotone G p T)

/-- The least fixed point (the reachability attractor). -/
noncomputable def leastAttr (G : Game V) (p : Bool) (T : Finset V) : Finset V :=
  Classical.choose (attrStep_least_fixed_point_exists G p T)

theorem leastAttr_fixed (G : Game V) (p : Bool) (T : Finset V) :
    attrStep G p T (leastAttr G p T) = leastAttr G p T :=
  (Classical.choose_spec (attrStep_least_fixed_point_exists G p T)).1

theorem leastAttr_least (G : Game V) (p : Bool) (T Y : Finset V)
    (hY : attrStep G p T Y = Y) :
    leastAttr G p T ⊆ Y :=
  (Classical.choose_spec (attrStep_least_fixed_point_exists G p T)).2 Y hY

theorem target_subset_leastAttr (G : Game V) (p : Bool) (T : Finset V) :
    T ⊆ leastAttr G p T := by
  rw [← leastAttr_fixed G p T]
  exact Finset.subset_union_left

/-- The safety region is the complement of the opponent's attractor to `bad`. -/
noncomputable def leastSafety (G : Game V) (p : Bool) (bad : Finset V) : Finset V :=
  Finset.univ \ leastAttr G (Bool.not p) bad

end HigherCost
