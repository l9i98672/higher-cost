import Mathlib
import InfiniteGame

/-!
# Ranked strategy certificates for infinite reachability games

This is a set-valued analogue of `StrategyCertificate`: a natural-number
rank strictly decreases on every region step, so an infinite play following
the extracted strategy cannot avoid the target.  The theorem is not
complete for all infinite attractors, where transfinite ranks may occur.
-/

namespace HigherCost

universe u

variable {V : Type u}

structure SetRankedStrategy (G : SetGame V) (p : Bool) (T : Set V) where
  region : Set V
  rank : V → ℕ
  target_subset : T ⊆ region
  player_step : ∀ v ∈ region, v ∉ T → G.owner v = p →
    ∃ w ∈ G.succ v, w ∈ region ∧ rank w < rank v
  opponent_step : ∀ v ∈ region, v ∉ T → G.owner v ≠ p →
    ∀ w ∈ G.succ v, w ∈ region ∧ rank w < rank v

noncomputable def SetRankedStrategy.strategy {G : SetGame V} {p : Bool} {T : Set V}
    (C : SetRankedStrategy G p T) : V → Option V := by
  classical
  exact fun v =>
    if h : v ∈ C.region ∧ v ∉ T ∧ G.owner v = p then
      some (Classical.choose (C.player_step v h.1 h.2.1 h.2.2))
    else
      none

def SetRankedStrategy.Move {G : SetGame V} {p : Bool} {T : Set V}
    (C : SetRankedStrategy G p T) (u v : V) : Prop :=
  if G.owner u = p then C.strategy u = some v else v ∈ G.succ u

private lemma set_strategy_condition {G : SetGame V} {p : Bool} {T : Set V}
    (C : SetRankedStrategy G p T) {v w : V} (h : C.strategy v = some w) :
    v ∈ C.region ∧ v ∉ T ∧ G.owner v = p := by
  classical
  by_cases hc : v ∈ C.region ∧ v ∉ T ∧ G.owner v = p
  · exact hc
  · have hnone : C.strategy v = none := by simp [SetRankedStrategy.strategy, hc]
    rw [hnone] at h
    simp at h

theorem set_strategy_chosen_eq {G : SetGame V} {p : Bool} {T : Set V}
    (C : SetRankedStrategy G p T) {v w : V} (h : C.strategy v = some w) :
    Classical.choose
      (C.player_step v (set_strategy_condition C h).1 (set_strategy_condition C h).2.1
        (set_strategy_condition C h).2.2) = w := by
  classical
  have hcond := set_strategy_condition C h
  have hsome : some
      (Classical.choose
        (C.player_step v hcond.1 hcond.2.1 hcond.2.2)) = some w := by
    simpa [SetRankedStrategy.strategy, hcond] using h
  exact Option.some.inj hsome

theorem infinite_ranked_strategy_winning (C : SetRankedStrategy G p T) (x : ℕ → V)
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
            simpa [SetRankedStrategy.Move, hown] using hmove n
          have hcond := set_strategy_condition C hm
          have hstep := C.player_step (x n) hcond.1 hcond.2.1 hcond.2.2
          have hspec := Classical.choose_spec hstep
          rw [set_strategy_chosen_eq C hm] at hspec
          exact hspec.2.1
        · have hm : x (n + 1) ∈ G.succ (x n) := by
            simpa [SetRankedStrategy.Move, hown] using hmove n
          exact (C.opponent_step (x n) ih (hno n) hown (x (n + 1)) hm).1
  have hrank : ∀ n : ℕ, C.rank (x n) + n ≤ C.rank (x 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hlt : C.rank (x (n + 1)) < C.rank (x n) := by
          by_cases hown : G.owner (x n) = p
          · have hm : C.strategy (x n) = some (x (n + 1)) := by
              simpa [SetRankedStrategy.Move, hown] using hmove n
            have hcond := set_strategy_condition C hm
            have hstep := C.player_step (x n) hcond.1 hcond.2.1 hcond.2.2
            have hspec := Classical.choose_spec hstep
            rw [set_strategy_chosen_eq C hm] at hspec
            exact hspec.2.2
          · have hm : x (n + 1) ∈ G.succ (x n) := by
              simpa [SetRankedStrategy.Move, hown] using hmove n
            exact (C.opponent_step (x n) (hregion n) (hno n) hown (x (n + 1)) hm).2
        have hstep : C.rank (x (n + 1)) + (n + 1) ≤ C.rank (x n) + n := by omega
        exact hstep.trans ih
  have hcontra := hrank (C.rank (x 0) + 1)
  omega

end HigherCost
