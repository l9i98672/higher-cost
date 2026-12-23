import Mathlib

/-!
# Two-level nested least/greatest fixed points

For a monotone map `F : Set α × Set α → Set α`, the inner greatest fixed
point is monotone in the outer parameter.  Applying the outer least fixed
point gives a finite semantic instance of the alternating pattern
`lfp X. gfp Y. F(X,Y)`.  The dual pattern `gfp X. lfp Y. F(X,Y)` is also
recorded.

This is a two-level semantic construction, not a full syntax/evaluator for
the modal μ-calculus.
-/

namespace HigherCost

variable {α : Type*} (F : Set α × Set α → Set α) (hF : Monotone F)

private def innerGfpHom (X : Set α) : Set α →o Set α where
  toFun Y := F (X, Y)
  monotone' := by
    intro Y Y' hYY'
    exact hF (Prod.mk_le_mk.mpr ⟨le_rfl, hYY'⟩)

noncomputable def innerGfp (X : Set α) : Set α :=
  (innerGfpHom F hF X).gfp

theorem innerGfp_monotone : Monotone (innerGfp F hF) := by
  intro X X' hXX'
  apply (innerGfpHom F hF X').le_gfp
  calc
    innerGfp F hF X = F (X, innerGfp F hF X) :=
      (innerGfpHom F hF X).map_gfp.symm
    _ ≤ F (X', innerGfp F hF X) :=
      hF (Prod.mk_le_mk.mpr ⟨hXX', le_rfl⟩)

private noncomputable def nestedLfpHom : Set α →o Set α :=
  ⟨innerGfp F hF, innerGfp_monotone F hF⟩

noncomputable def nestedLfp : Set α :=
  (nestedLfpHom F hF).lfp

theorem nestedLfp_fixed :
    innerGfp F hF (nestedLfp F hF) = nestedLfp F hF :=
  (nestedLfpHom F hF).map_lfp

private def innerLfpHom (X : Set α) : Set α →o Set α where
  toFun Y := F (X, Y)
  monotone' := by
    intro Y Y' hYY'
    exact hF (Prod.mk_le_mk.mpr ⟨le_rfl, hYY'⟩)

noncomputable def innerLfp (X : Set α) : Set α :=
  (innerLfpHom F hF X).lfp

theorem innerLfp_monotone : Monotone (innerLfp F hF) := by
  intro X X' hXX'
  apply (innerLfpHom F hF X).lfp_le
  calc
    F (X, innerLfp F hF X') ≤ F (X', innerLfp F hF X') :=
      hF (Prod.mk_le_mk.mpr ⟨hXX', le_rfl⟩)
    _ = innerLfp F hF X' := (innerLfpHom F hF X').map_lfp

private noncomputable def nestedGfpHom : Set α →o Set α :=
  ⟨innerLfp F hF, innerLfp_monotone F hF⟩

noncomputable def nestedGfp : Set α :=
  (nestedGfpHom F hF).gfp

theorem nestedGfp_fixed :
    innerLfp F hF (nestedGfp F hF) = nestedGfp F hF :=
  (nestedGfpHom F hF).map_gfp

end HigherCost
