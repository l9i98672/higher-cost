import Mathlib
import GameSemantics

/-!
# Ranked strategy certificates for finite reachability games

A ranked strategy certificate supplies an invariant region and a strictly
decreasing natural-number rank.  From it we extract a memoryless strategy;
any play following that strategy cannot avoid the target forever, since its
rank would be an infinite strictly decreasing sequence of naturals.

The file proves certificate soundness.  Extracting a certificate from the
least attractor is a separate combinatorial construction and is not claimed
here.
-/

namespace HigherCost

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A ranked certificate for player `p` to reach `T`. -/
structure RankedStrategy (G : Game V) (p : Bool) (T : Finset V) where
  region : Finset V
  rank : V → ℕ
  target_subset : T ⊆ region
  player_step : ∀ v ∈ region, v ∉ T → G.owner v = p →
    ∃ w ∈ G.succ v, w ∈ region ∧ rank w < rank v
  opponent_step : ∀ v ∈ region, v ∉ T → G.owner v ≠ p →
    ∀ w ∈ G.succ v, w ∈ region ∧ rank w < rank v

noncomputable def RankedStrategy.strategy {G : Game V} {p : Bool} {T : Finset V}
    (C : RankedStrategy G p T) : V → Option V := by
  classical
  exact fun v =>
    if h : v ∈ C.region ∧ v ∉ T ∧ G.owner v = p then
      some (Classical.choose (C.player_step v h.1 h.2.1 h.2.2))
    else
      none

def RankedStrategy.Move {G : Game V} {p : Bool} {T : Finset V}
    (C : RankedStrategy G p T) (u v : V) : Prop :=
  if G.owner u = p then C.strategy u = some v else v ∈ G.succ u

omit [Fintype V] in
private lemma strategy_condition {G : Game V} {p : Bool} {T : Finset V}
    (C : RankedStrategy G p T) {v w : V} (h : C.strategy v = some w) :
    v ∈ C.region ∧ v ∉ T ∧ G.owner v = p := by
  classical
  by_cases hc : v ∈ C.region ∧ v ∉ T ∧ G.owner v = p
  · exact hc
  · have hnone : C.strategy v = none := by
      simp [RankedStrategy.strategy, hc]
    rw [hnone] at h
    simp at h

omit [Fintype V] in
theorem strategy_chosen_eq {G : Game V} {p : Bool} {T : Finset V}
    (C : RankedStrategy G p T) {v w : V}
    (h : C.strategy v = some w) :
    Classical.choose
      (C.player_step v (strategy_condition C h).1 (strategy_condition C h).2.1
        (strategy_condition C h).2.2) = w := by
  classical
  have hcond := strategy_condition C h
  have hsome : some
      (Classical.choose
        (C.player_step v hcond.1 hcond.2.1 hcond.2.2)) = some w := by
    simpa [RankedStrategy.strategy, hcond] using h
  exact Option.some.inj hsome

omit [Fintype V] in
theorem ranked_strategy_winning (C : RankedStrategy G p T) (x : ℕ → V)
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
            simpa [RankedStrategy.Move, hown] using hmove n
          have hcond := strategy_condition C hm
          have hstep := C.player_step (x n) hcond.1 hcond.2.1 hcond.2.2
          have hchosen := strategy_chosen_eq C hm
          have hspec := Classical.choose_spec hstep
          rw [hchosen] at hspec
          exact hspec.2.1
        · have hm : x (n + 1) ∈ G.succ (x n) := by
            simpa [RankedStrategy.Move, hown] using hmove n
          exact (C.opponent_step (x n) ih (hno n) hown (x (n + 1)) hm).1
  have hrank : ∀ n : ℕ, C.rank (x n) + n ≤ C.rank (x 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hlt : C.rank (x (n + 1)) < C.rank (x n) := by
          by_cases hown : G.owner (x n) = p
          · have hm : C.strategy (x n) = some (x (n + 1)) := by
              simpa [RankedStrategy.Move, hown] using hmove n
            have hcond := strategy_condition C hm
            have hstep := C.player_step (x n) hcond.1 hcond.2.1 hcond.2.2
            have hchosen := strategy_chosen_eq C hm
            have hspec := Classical.choose_spec hstep
            rw [hchosen] at hspec
            exact hspec.2.2
          · have hm : x (n + 1) ∈ G.succ (x n) := by
              simpa [RankedStrategy.Move, hown] using hmove n
            exact (C.opponent_step (x n) (hregion n) (hno n) hown (x (n + 1)) hm).2
        have hstep : C.rank (x (n + 1)) + (n + 1) ≤ C.rank (x n) + n := by omega
        exact hstep.trans ih
  have hcontra := hrank (C.rank (x 0) + 1)
  omega

end HigherCost
