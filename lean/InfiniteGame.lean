import Mathlib

/-!
# Infinite reachability games

This lifts the finite attractor to arbitrary state types.  The attractor is
the least fixed point of the set-valued predecessor operator on the complete
lattice of subsets, and some ordinal stage of Mathlib's transfinite
approximation reaches it.

Finite game strategy extraction was developed separately; this file records
the infinite-state semantic fixed-point and transfinite results.
-/

namespace HigherCost

universe u

variable {V : Type u}

/-- An arbitrary (possibly infinite-state) two-player arena. -/
structure SetGame (V : Type u) where
  owner : V → Bool
  succ : V → Set V

/-- One set-valued reachability-attractor step. -/
noncomputable def setAttrStep (G : SetGame V) (p : Bool) (T X : Set V) : Set V := by
  classical
  exact T ∪ {v | if G.owner v = p then
    ∃ w ∈ G.succ v, w ∈ X
  else
    ∀ w ∈ G.succ v, w ∈ X}

theorem setAttrStep_monotone (G : SetGame V) (p : Bool) (T : Set V) :
    Monotone (setAttrStep G p T) := by
  intro X Y hXY v hv
  classical
  unfold setAttrStep at hv ⊢
  rw [Set.mem_union] at hv ⊢
  rcases hv with hT | hf
  · exact Or.inl hT
  · right
    simp only [Set.mem_ofPred_eq] at hf ⊢
    by_cases hown : G.owner v = p
    · simp only [hown, ite_true] at hf ⊢
      rcases hf with ⟨w, hw, hwX⟩
      exact ⟨w, hw, hXY hwX⟩
    · simp only [hown, ite_false] at hf ⊢
      intro w hw
      exact hXY (hf w hw)

/-- The monotone predecessor operator as a bundled order homomorphism. -/
noncomputable def setAttrHom (G : SetGame V) (p : Bool) (T : Set V) : Set V →o Set V :=
  ⟨setAttrStep G p T, setAttrStep_monotone G p T⟩

/-- The (possibly infinite) reachability attractor. -/
noncomputable def infiniteAttr (G : SetGame V) (p : Bool) (T : Set V) : Set V :=
  (setAttrHom G p T).lfp

theorem infiniteAttr_fixed (G : SetGame V) (p : Bool) (T : Set V) :
    setAttrStep G p T (infiniteAttr G p T) = infiniteAttr G p T :=
  (setAttrHom G p T).map_lfp

theorem infiniteAttr_least (G : SetGame V) (p : Bool) (T Y : Set V)
    (hY : setAttrStep G p T Y = Y) :
    infiniteAttr G p T ⊆ Y :=
  (setAttrHom G p T).lfp_le_fixed hY

theorem target_subset_infiniteAttr (G : SetGame V) (p : Bool) (T : Set V) :
    T ⊆ infiniteAttr G p T := by
  rw [← infiniteAttr_fixed G p T]
  unfold setAttrStep
  exact Set.subset_union_left

/-- Some ordinal stage of the transfinite approximation reaches the
infinite reachability attractor. -/
theorem infiniteAttr_at_some_ordinal (G : SetGame V) (p : Bool) (T : Set V) :
    ∃ a : Ordinal, OrdinalApprox.lfpApprox (setAttrHom G p T) ⊥ a = infiniteAttr G p T := by
  have h := OrdinalApprox.lfp_mem_range_lfpApprox (setAttrHom G p T)
  simpa [Set.mem_range, infiniteAttr] using h

/-- The opponent's safety region: complement of the opponent's attractor. -/
noncomputable def infiniteSafety (G : SetGame V) (p : Bool) (bad : Set V) : Set V :=
  {v | v ∉ infiniteAttr G (Bool.not p) bad}

end HigherCost
