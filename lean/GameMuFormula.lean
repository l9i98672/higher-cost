import Mathlib
import InfiniteGame
import MuCalculusSemantics
import MuCalculusFixedPoint
import MuCalculusMonotone

/-!
# Game attractors as μ-calculus formulas

This connects the infinite-game attractor of `InfiniteGame` with the
arbitrary-depth syntax of `MuCalculusSemantics`.  In a two-player arena the
attractor is the μ-calculus formula

```
lfp X. T ∪ (Owner_p ∩ ◇X) ∪ (Owner_opp ∩ □X).
```

The proof compares the two fixed-point characterisations.
-/

namespace HigherCost

universe u

variable {V : Type u}

noncomputable def attrMuBody (G : SetGame V) (p : Bool) (T : Set V) : MuFormula V :=
  MuFormula.union (MuFormula.const T)
    (MuFormula.union
      (MuFormula.inter
        (MuFormula.const {v | G.owner v = p})
        (MuFormula.diamond (MuFormula.var 0)))
      (MuFormula.inter
        (MuFormula.const {v | G.owner v ≠ p})
        (MuFormula.box (MuFormula.var 0))))

noncomputable def attrMuFormula (G : SetGame V) (p : Bool) (T : Set V) : MuFormula V :=
  MuFormula.lfp 0 (attrMuBody G p T)

private lemma muEval_attrMuBody (G : SetGame V) (p : Bool) (T : Set V)
    (X : Set V) (env : ℕ → Set V) :
    muEval G.succ (attrMuBody G p T) (Function.update env 0 X) =
      setAttrStep G p T X := by
  classical
  ext v
  by_cases hown : G.owner v = p
  · simp [attrMuBody, muEval, setAttrStep, hown]
  · simp [attrMuBody, muEval, setAttrStep, hown]

theorem muEval_attrMuFormula (G : SetGame V) (p : Bool) (T : Set V)
    (env : ℕ → Set V) :
    muEval G.succ (attrMuFormula G p T) env = infiniteAttr G p T := by
  classical
  let body := attrMuBody G p T
  let L := muEval G.succ (attrMuFormula G p T) env
  have hfix : setAttrStep G p T L = L := by
    have h := muEval_lfp_fixed_auto G.succ body 0 env
    have h' : L = muEval G.succ body (Function.update env 0 L) := by
      simpa [L, attrMuFormula, body] using h
    have h'' : L = setAttrStep G p T L := by
      calc
        L = muEval G.succ body (Function.update env 0 L) := h'
        _ = setAttrStep G p T L := muEval_attrMuBody G p T L env
    exact h''.symm
  have hsub1 : infiniteAttr G p T ⊆ L := by
    apply infiniteAttr_least G p T L
    exact hfix
  have hsub2 : L ⊆ infiniteAttr G p T := by
    apply muEval_lfp_le_prefixed G.succ body 0 env
    simp [body, muEval_attrMuBody, infiniteAttr_fixed]
  exact le_antisymm hsub2 hsub1

end HigherCost
