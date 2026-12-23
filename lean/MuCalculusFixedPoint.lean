import Mathlib
import MuCalculusSemantics

/-!
# Fixed-point theorems for the μ-calculus semantics

For a monotone body `body` in the bound variable, the `sInf`-of-pre-fixed
sets and `sSup`-of-post-fixed sets definitions of `muEval` are actual
least/greatest fixed points.  Positivity of the body is the remaining
syntactic obligation; it is kept as an explicit monotonicity hypothesis here.
-/

namespace HigherCost

universe u

variable {α : Type u}

theorem muEval_lfp_le_prefixed (succ : α → Set α) (body : MuFormula α) (name : ℕ)
    (env : ℕ → Set α) {Y : Set α}
    (hY : muEval succ body (Function.update env name Y) ⊆ Y) :
    muEval succ (.lfp name body) env ⊆ Y := by
  classical
  have hX : muEval succ (.lfp name body) env =
      sInf {X : Set α | muEval succ body (Function.update env name X) ⊆ X} := by
    simp [muEval]
  rw [hX]
  exact sInf_le hY

theorem muEval_gfp_le_postfixed (succ : α → Set α) (body : MuFormula α) (name : ℕ)
    (env : ℕ → Set α) {Y : Set α}
    (hY : Y ⊆ muEval succ body (Function.update env name Y)) :
    Y ⊆ muEval succ (.gfp name body) env := by
  classical
  have hX : muEval succ (.gfp name body) env =
      sSup {X : Set α | X ⊆ muEval succ body (Function.update env name X)} := by
    simp [muEval]
  rw [hX]
  exact le_sSup hY

theorem muEval_lfp_fixed (succ : α → Set α) (body : MuFormula α) (name : ℕ)
    (env : ℕ → Set α)
    (hmono : Monotone (fun X : Set α => muEval succ body (Function.update env name X))) :
    muEval succ (.lfp name body) env =
      muEval succ body (Function.update env name (muEval succ (.lfp name body) env)) := by
  classical
  let F : Set α → Set α := fun X => muEval succ body (Function.update env name X)
  let P : Set (Set α) := {X : Set α | F X ⊆ X}
  have hX : muEval succ (.lfp name body) env = sInf P := by
    simp [muEval, F, P]
  have hFX : F (sInf P) ⊆ sInf P := by
    apply le_sInf
    intro Y hY
    have hXY : sInf P ⊆ Y := sInf_le hY
    exact (hmono hXY).trans hY
  have hXF : sInf P ⊆ F (sInf P) := by
    apply sInf_le
    exact (hmono hFX)
  rw [hX]
  change sInf P = F (sInf P)
  exact le_antisymm hXF hFX

theorem muEval_gfp_fixed (succ : α → Set α) (body : MuFormula α) (name : ℕ)
    (env : ℕ → Set α)
    (hmono : Monotone (fun X : Set α => muEval succ body (Function.update env name X))) :
    muEval succ (.gfp name body) env =
      muEval succ body (Function.update env name (muEval succ (.gfp name body) env)) := by
  classical
  let F : Set α → Set α := fun X => muEval succ body (Function.update env name X)
  let Q : Set (Set α) := {X : Set α | X ⊆ F X}
  have hX : muEval succ (.gfp name body) env = sSup Q := by
    simp [muEval, F, Q]
  have hXF : sSup Q ⊆ F (sSup Q) := by
    apply sSup_le
    intro Y hY
    exact hY.trans (hmono (le_sSup hY))
  have hFX : F (sSup Q) ⊆ sSup Q := by
    apply le_sSup
    exact hmono hXF
  rw [hX]
  change sSup Q = F (sSup Q)
  exact le_antisymm hXF hFX

end HigherCost
