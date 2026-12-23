import Mathlib
import GameSemantics
import StrategyCertificate

/-!
# Extracting a ranked strategy certificate from the finite attractor

The least attractor is reached by an increasing finite iteration from `∅`.
The first-hit iteration index is the rank used by `StrategyCertificate`.
-/

namespace HigherCost

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

noncomputable def attrIter (G : Game V) (p : Bool) (T : Finset V) (n : ℕ) : Finset V :=
  (attrStep G p T)^[n] ∅

private lemma attrIter_succ_subset (G : Game V) (p : Bool) (T : Finset V) (n : ℕ) :
    attrIter G p T n ⊆ attrIter G p T (n + 1) := by
  induction n with
  | zero =>
      intro x hx
      simp [attrIter] at hx
  | succ n ih =>
      simp only [attrIter, Function.iterate_succ_apply']
      exact attrStep_monotone G p T
        (by simpa [attrIter, Function.iterate_succ_apply'] using ih)

private lemma attrIter_mono (G : Game V) (p : Bool) (T : Finset V) {m n : ℕ}
    (hmn : m ≤ n) : attrIter G p T m ⊆ attrIter G p T n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => rfl
  | succ k ih =>
      have hstep := attrIter_succ_subset G p T (m + k)
      exact ih.trans (by simpa [Nat.add_assoc] using hstep)

private lemma attrIter_subset_leastAttr (G : Game V) (p : Bool) (T : Finset V) (n : ℕ) :
    attrIter G p T n ⊆ leastAttr G p T := by
  induction n with
  | zero =>
      intro x hx
      simp [attrIter] at hx
  | succ n ih =>
      simp only [attrIter, Function.iterate_succ_apply']
      rw [← leastAttr_fixed G p T]
      exact attrStep_monotone G p T ih

private lemma exists_attrIter_fixed (G : Game V) (p : Bool) (T : Finset V) :
    ∃ n : ℕ, attrIter G p T n = attrIter G p T (n + 1) := by
  obtain ⟨i, j, hij, hEq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => attrIter G p T n)
  have hrepeat : ∀ {i j : ℕ}, i < j →
      attrIter G p T i = attrIter G p T j →
      attrIter G p T i = attrIter G p T (i + 1) := by
    intro i j hlt h
    have h1 : attrIter G p T i ⊆ attrIter G p T (i + 1) :=
      attrIter_succ_subset G p T i
    have h2 : attrIter G p T (i + 1) ⊆ attrIter G p T j :=
      attrIter_mono G p T (Nat.succ_le_of_lt hlt)
    rw [← h] at h2
    exact Finset.Subset.antisymm h1 h2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i, hrepeat hlt hEq⟩
  · exact ⟨j, hrepeat hgt hEq.symm⟩

private lemma attrIter_fixed_eq_leastAttr (G : Game V) (p : Bool) (T : Finset V)
    {n : ℕ} (hfix : attrIter G p T n = attrIter G p T (n + 1)) :
    attrIter G p T n = leastAttr G p T := by
  apply Finset.Subset.antisymm
  · exact attrIter_subset_leastAttr G p T n
  · apply leastAttr_least G p T (attrIter G p T n)
    simpa [attrIter, Function.iterate_succ_apply'] using hfix.symm

private lemma exists_iter_of_mem (G : Game V) (p : Bool) (T : Finset V)
    {v : V} (hv : v ∈ leastAttr G p T) :
    ∃ n : ℕ, v ∈ attrIter G p T n := by
  obtain ⟨n, hn⟩ := exists_attrIter_fixed G p T
  exact ⟨n, by rw [attrIter_fixed_eq_leastAttr G p T hn]; exact hv⟩

noncomputable def attrRank (G : Game V) (p : Bool) (T : Finset V) (v : V) : ℕ :=
  by
    classical
    exact if hv : v ∈ leastAttr G p T then
      @Nat.find (fun n => v ∈ attrIter G p T n) (Classical.decPred _)
        (exists_iter_of_mem G p T hv)
    else
      0

private lemma attrRank_of_mem (G : Game V) (p : Bool) (T : Finset V)
    {v : V} (hv : v ∈ leastAttr G p T) :
    attrRank G p T v =
      @Nat.find (fun n => v ∈ attrIter G p T n) (Classical.decPred _)
        (exists_iter_of_mem G p T hv) := by
  simp [attrRank, hv]

private lemma attrRank_mem (G : Game V) (p : Bool) (T : Finset V)
    {v : V} (hv : v ∈ leastAttr G p T) :
    v ∈ attrIter G p T (attrRank G p T v) := by
  classical
  rw [attrRank_of_mem G p T hv]
  exact @Nat.find_spec (fun n => v ∈ attrIter G p T n) (Classical.decPred _)
    (exists_iter_of_mem G p T hv)

private lemma attrRank_le (G : Game V) (p : Bool) (T : Finset V)
    {v : V} {n : ℕ} (hv : v ∈ attrIter G p T n) :
    attrRank G p T v ≤ n := by
  classical
  have hvA : v ∈ leastAttr G p T := attrIter_subset_leastAttr G p T n hv
  rw [attrRank_of_mem G p T hvA]
  exact @Nat.find_le n (fun k => v ∈ attrIter G p T k) (Classical.decPred _)
    (exists_iter_of_mem G p T hvA) hv

private lemma attrRank_pos_of_not_target (G : Game V) (p : Bool) (T : Finset V)
    {v : V} (hv : v ∈ leastAttr G p T) (_hnot : v ∉ T) :
    0 < attrRank G p T v := by
  have hmem := attrRank_mem G p T hv
  by_contra hzero
  have h0 : attrRank G p T v = 0 := Nat.eq_zero_of_not_pos hzero
  rw [h0] at hmem
  simp [attrIter] at hmem

private lemma mem_attrStep_filter (G : Game V) (p : Bool) (T X : Finset V)
    {v : V} (hv : v ∈ attrStep G p T X) (hnot : v ∉ T) :
    v ∈ Finset.univ.filter (fun z =>
      if G.owner z = p then
        ∃ w ∈ G.succ z, w ∈ X
      else
        ∀ w ∈ G.succ z, w ∈ X) := by
  classical
  rw [attrStep, Finset.mem_union] at hv
  rcases hv with hT | hF
  · exact False.elim (hnot hT)
  · exact hF

private lemma attrRank_step_lt (G : Game V) (p : Bool) (T : Finset V)
    {v : V} (hv : v ∈ leastAttr G p T) (hnot : v ∉ T) :
    (G.owner v = p →
      ∃ w ∈ G.succ v, w ∈ leastAttr G p T ∧ attrRank G p T w < attrRank G p T v) ∧
    (G.owner v ≠ p →
      ∀ w ∈ G.succ v, w ∈ leastAttr G p T ∧ attrRank G p T w < attrRank G p T v) := by
  have hmem := attrRank_mem G p T hv
  have hpos := attrRank_pos_of_not_target G p T hv hnot
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hviter : v ∈ attrIter G p T (k + 1) := by simpa [hk] using hmem
  have hEq : attrIter G p T (k + 1) = attrStep G p T (attrIter G p T k) := by
    simp [attrIter, Function.iterate_succ_apply']
  have hvF : v ∈ attrStep G p T (attrIter G p T k) := by rwa [hEq] at hviter
  have hf := mem_attrStep_filter G p T (attrIter G p T k) hvF hnot
  have hfilter := (Finset.mem_filter.mp hf).2
  have hklt : k < attrRank G p T v := by omega
  constructor
  · intro hown
    simp only [hown, ite_true] at hfilter
    rcases hfilter with ⟨w, hwsucc, hwiter⟩
    exact ⟨w, hwsucc, attrIter_subset_leastAttr G p T k hwiter,
      lt_of_le_of_lt (attrRank_le G p T hwiter) hklt⟩
  · intro hnotown
    simp only [hnotown, ite_false] at hfilter
    intro w hw
    have hwiter := hfilter w hw
    exact ⟨attrIter_subset_leastAttr G p T k hwiter,
      lt_of_le_of_lt (attrRank_le G p T hwiter) hklt⟩

noncomputable def attractorCertificate (G : Game V) (p : Bool) (T : Finset V) :
    RankedStrategy G p T where
  region := leastAttr G p T
  rank := attrRank G p T
  target_subset := target_subset_leastAttr G p T
  player_step := by
    intro v hv hnot hown
    exact (attrRank_step_lt G p T hv hnot).1 hown
  opponent_step := by
    intro v hv hnot hnotown
    exact (attrRank_step_lt G p T hv hnot).2 hnotown

theorem attractor_strategy_winning (G : Game V) (p : Bool) (T : Finset V)
    (x : ℕ → V)
    (h0 : x 0 ∈ leastAttr G p T)
    (hmove : ∀ n : ℕ,
      (attractorCertificate G p T).Move (G := G) (p := p) (x n) (x (n + 1))) :
    ∃ n : ℕ, x n ∈ T :=
  ranked_strategy_winning (attractorCertificate G p T) x h0 hmove

end HigherCost
