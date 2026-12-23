import Mathlib
import MuCalculusSemantics
import MuCalculusFixedPoint

/-!
# Monotonicity of the μ-calculus semantics

This syntax has no negation constructor, so every formula is positive.  We
prove monotonicity in the environment directly by structural induction.
Using the fixed-point extremal theorems, the `lfp` and `gfp` cases need only
monotonicity of the body in its environment and in the bound variable.
-/

namespace HigherCost

universe u

variable {α : Type u}

private lemma update_env_mono {env env' : ℕ → Set α}
    (h : ∀ n : ℕ, env n ⊆ env' n) (name : ℕ) (X : Set α) :
    Function.update env name X ≤ Function.update env' name X := by
  intro n
  by_cases hn : n = name
  · subst hn
    simp [Function.update]
  · simp [Function.update, hn, h n]

private lemma update_value_mono (env : ℕ → Set α) (name : ℕ) {X Y : Set α}
    (hXY : X ⊆ Y) :
    Function.update env name X ≤ Function.update env name Y := by
  intro n
  by_cases hn : n = name
  · subst hn
    simp [Function.update, hXY]
  · simp [Function.update, hn]

theorem muEval_monotone_env (succ : α → Set α) (f : MuFormula α) :
    Monotone (fun env : ℕ → Set α => muEval succ f env) := by
  classical
  induction f with
  | const S =>
      intro env env' h
      exact subset_rfl
  | var name =>
      intro env env' h
      exact h name
  | union left right ihLeft ihRight =>
      intro env env' h x hx
      rcases hx with hx | hx
      · exact Or.inl (ihLeft h hx)
      · exact Or.inr (ihRight h hx)
  | inter left right ihLeft ihRight =>
      intro env env' h x hx
      exact ⟨ihLeft h hx.1, ihRight h hx.2⟩
  | diamond body ih =>
      intro env env' h v hv
      rcases hv with ⟨w, hw, hmw⟩
      exact ⟨w, hw, ih h hmw⟩
  | box body ih =>
      intro env env' h v hv w hw
      exact ih h (hv w hw)
  | lfp name body ih =>
      intro env env' h
      have hbody : Monotone (fun e : ℕ → Set α => muEval succ body e) := ih
      have hbound : Monotone (fun X : Set α =>
          muEval succ body (Function.update env name X)) := by
        intro X Y hXY
        exact hbody (update_value_mono env name hXY)
      have hbound' : Monotone (fun X : Set α =>
          muEval succ body (Function.update env' name X)) := by
        intro X Y hXY
        exact hbody (update_value_mono env' name hXY)
      have hpre : muEval succ body
          (Function.update env name (muEval succ (.lfp name body) env')) ⊆
          muEval succ (.lfp name body) env' := by
        have hfixed' : muEval succ (.lfp name body) env' =
            muEval succ body (Function.update env' name
              (muEval succ (.lfp name body) env')) :=
          muEval_lfp_fixed succ body name env' hbound'
        calc
          muEval succ body (Function.update env name
              (muEval succ (.lfp name body) env'))
              ⊆ muEval succ body (Function.update env' name
                  (muEval succ (.lfp name body) env')) :=
                hbody (update_env_mono h name _)
          _ = muEval succ (.lfp name body) env' := hfixed'.symm
      exact muEval_lfp_le_prefixed succ body name env hpre
  | gfp name body ih =>
      intro env env' h
      have hbody : Monotone (fun e : ℕ → Set α => muEval succ body e) := ih
      have hbound : Monotone (fun X : Set α =>
          muEval succ body (Function.update env name X)) := by
        intro X Y hXY
        exact hbody (update_value_mono env name hXY)
      have hpost : muEval succ (.gfp name body) env ⊆
          muEval succ body (Function.update env' name
            (muEval succ (.gfp name body) env)) := by
        have hfixed : muEval succ (.gfp name body) env =
            muEval succ body (Function.update env name
              (muEval succ (.gfp name body) env)) :=
          muEval_gfp_fixed succ body name env hbound
        calc
          muEval succ (.gfp name body) env
              = muEval succ body (Function.update env name
                  (muEval succ (.gfp name body) env)) := hfixed
          _ ⊆ muEval succ body (Function.update env' name
                  (muEval succ (.gfp name body) env)) :=
                hbody (update_env_mono h name _)
      exact muEval_gfp_le_postfixed succ body name env' hpost

theorem muEval_lfp_fixed_auto (succ : α → Set α) (body : MuFormula α) (name : ℕ)
    (env : ℕ → Set α) :
    muEval succ (.lfp name body) env =
      muEval succ body (Function.update env name (muEval succ (.lfp name body) env)) := by
  apply muEval_lfp_fixed succ body name env
  intro X Y hXY
  exact muEval_monotone_env succ body (update_value_mono env name hXY)

theorem muEval_gfp_fixed_auto (succ : α → Set α) (body : MuFormula α) (name : ℕ)
    (env : ℕ → Set α) :
    muEval succ (.gfp name body) env =
      muEval succ body (Function.update env name (muEval succ (.gfp name body) env)) := by
  apply muEval_gfp_fixed succ body name env
  intro X Y hXY
  exact muEval_monotone_env succ body (update_value_mono env name hXY)

end HigherCost
