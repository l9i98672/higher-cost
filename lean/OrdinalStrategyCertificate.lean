import Mathlib
import InfiniteGame

/-!
# Ordinal-ranked strategy certificates for infinite reachability games

The natural-number certificate in `InfiniteStrategyCertificate` is
generalised to an ordinal rank (`Ordinal.{u}`).  Ordinals are well-founded, so a play that
strictly decreases an ordinal rank cannot continue forever without reaching
the target.
-/

namespace HigherCost

universe u

variable {V : Type u}

private lemma no_infinite_ordinal_descent (f : ℕ → Ordinal.{u})
    (h : ∀ n : ℕ, f (n + 1) < f n) : False := by
  have hAcc : ∀ a : Ordinal.{u},
      (∃ g : ℕ → Ordinal.{u}, g 0 = a ∧ ∀ n : ℕ, g (n + 1) < g n) → False := by
    intro a
    apply WellFoundedLT.induction (motive := fun a : Ordinal.{u} =>
      (∃ g : ℕ → Ordinal.{u}, g 0 = a ∧ ∀ n : ℕ, g (n + 1) < g n) → False) a
    intro x ih hx
    rcases hx with ⟨g, h0, hg⟩
    refine ih (g 1) ?_ ⟨fun n => g (n + 1), rfl, fun n => hg (n + 1)⟩
    rw [← h0]
    exact hg 0
  exact hAcc (f 0) ⟨f, rfl, h⟩

/-- An ordinal-ranked certificate for player `p` to reach `T`. -/
structure OrdinalRankedStrategy (G : SetGame V) (p : Bool) (T : Set V) where
  region : Set V
  rank : V → Ordinal.{u}
  target_subset : T ⊆ region
  player_step : ∀ v ∈ region, v ∉ T → G.owner v = p →
    ∃ w ∈ G.succ v, w ∈ region ∧ rank w < rank v
  opponent_step : ∀ v ∈ region, v ∉ T → G.owner v ≠ p →
    ∀ w ∈ G.succ v, w ∈ region ∧ rank w < rank v

noncomputable def OrdinalRankedStrategy.strategy {G : SetGame V} {p : Bool} {T : Set V}
    (C : OrdinalRankedStrategy G p T) : V → Option V := by
  classical
  exact fun v =>
    if h : v ∈ C.region ∧ v ∉ T ∧ G.owner v = p then
      some (Classical.choose (C.player_step v h.1 h.2.1 h.2.2))
    else
      none

def OrdinalRankedStrategy.Move {G : SetGame V} {p : Bool} {T : Set V}
    (C : OrdinalRankedStrategy G p T) (u v : V) : Prop :=
  if G.owner u = p then C.strategy u = some v else v ∈ G.succ u

private lemma ordinal_strategy_condition {G : SetGame V} {p : Bool} {T : Set V}
    (C : OrdinalRankedStrategy G p T) {v w : V} (h : C.strategy v = some w) :
    v ∈ C.region ∧ v ∉ T ∧ G.owner v = p := by
  classical
  by_cases hc : v ∈ C.region ∧ v ∉ T ∧ G.owner v = p
  · exact hc
  · have hnone : C.strategy v = none := by
      simp [OrdinalRankedStrategy.strategy, hc]
    rw [hnone] at h
    simp at h

private theorem ordinal_strategy_chosen_eq {G : SetGame V} {p : Bool} {T : Set V}
    (C : OrdinalRankedStrategy G p T) {v w : V} (h : C.strategy v = some w) :
    Classical.choose
      (C.player_step v (ordinal_strategy_condition C h).1
        (ordinal_strategy_condition C h).2.1 (ordinal_strategy_condition C h).2.2) = w := by
  classical
  have hcond := ordinal_strategy_condition C h
  have hsome : some
      (Classical.choose
        (C.player_step v hcond.1 hcond.2.1 hcond.2.2)) = some w := by
    simpa [OrdinalRankedStrategy.strategy, hcond] using h
  exact Option.some.inj hsome

theorem ordinal_ranked_strategy_winning (C : OrdinalRankedStrategy G p T) (x : ℕ → V)
    (h0 : x 0 ∈ C.region)
    (hmove : ∀ n : ℕ, C.Move (G := G) (p := p) (x n) (x (n + 1))) :
    ∃ n : ℕ, x n ∈ T := by
  classical
  by_contra hno
  push Not at hno
  have hregion : ∀ n : ℕ, x n ∈ C.region := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
        by_cases hown : G.owner (x n) = p
        · have hm : C.strategy (x n) = some (x (n + 1)) := by
            simpa [OrdinalRankedStrategy.Move, hown] using hmove n
          have hcond := ordinal_strategy_condition C hm
          have hstep := C.player_step (x n) hcond.1 hcond.2.1 hcond.2.2
          have hspec := Classical.choose_spec hstep
          rw [ordinal_strategy_chosen_eq C hm] at hspec
          exact hspec.2.1
        · have hm : x (n + 1) ∈ G.succ (x n) := by
            simpa [OrdinalRankedStrategy.Move, hown] using hmove n
          exact (C.opponent_step (x n) ih (hno n) hown (x (n + 1)) hm).1
  have hlt : ∀ n : ℕ, C.rank (x (n + 1)) < C.rank (x n) := by
    intro n
    by_cases hown : G.owner (x n) = p
    · have hm : C.strategy (x n) = some (x (n + 1)) := by
        simpa [OrdinalRankedStrategy.Move, hown] using hmove n
      have hcond := ordinal_strategy_condition C hm
      have hstep := C.player_step (x n) hcond.1 hcond.2.1 hcond.2.2
      have hspec := Classical.choose_spec hstep
      rw [ordinal_strategy_chosen_eq C hm] at hspec
      exact hspec.2.2
    · have hm : x (n + 1) ∈ G.succ (x n) := by
        simpa [OrdinalRankedStrategy.Move, hown] using hmove n
      exact (C.opponent_step (x n) (hregion n) (hno n) hown (x (n + 1)) hm).2
  exact no_infinite_ordinal_descent (fun n => C.rank (x n)) hlt

end HigherCost
