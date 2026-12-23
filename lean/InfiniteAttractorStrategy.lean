import Mathlib
import InfiniteGame
import OrdinalStrategyCertificate

/-!
# Extracting an ordinal-ranked strategy from the infinite attractor

The first ordinal stage of `OrdinalApprox.lfpApprox` at which a vertex enters
the least fixed point is used as its ordinal rank.  At a player vertex a
successor appears at a strictly earlier stage; at an opponent vertex every
successor does.  This constructs the certificate consumed by
`ordinal_ranked_strategy_winning`.
-/

namespace HigherCost

universe u

variable {V : Type u}

noncomputable def gameApprox (G : SetGame V) (p : Bool) (T : Set V)
    (a : Ordinal.{u}) : Set V :=
  OrdinalApprox.lfpApprox (setAttrHom G p T) ⊥ a

private theorem gameApprox_subset_infiniteAttr (G : SetGame V) (p : Bool) (T : Set V) :
    ∀ a : Ordinal.{u}, gameApprox G p T a ⊆ infiniteAttr G p T := by
  intro a
  induction a using Ordinal.limitRecOn with
  | zero =>
      intro v hv
      simp [gameApprox, OrdinalApprox.lfpApprox_zero] at hv
  | add_one a ih =>
      intro v hv
      have hstep : gameApprox G p T (a + 1) =
          setAttrStep G p T (gameApprox G p T a) := by
        simp [gameApprox, OrdinalApprox.lfpApprox_add_one, setAttrHom]
      rw [hstep] at hv
      change v ∈ setAttrStep G p T (gameApprox G p T a) at hv
      have hmono : setAttrStep G p T (gameApprox G p T a) ⊆
          setAttrStep G p T (infiniteAttr G p T) :=
        setAttrStep_monotone G p T ih
      exact (hmono hv) |> fun h => by
        simpa [infiniteAttr_fixed G p T] using h
  | limit a ha ih =>
      intro v hv
      have hstep : gameApprox G p T a =
          ⨆ b : Set.Iio a, gameApprox G p T b := by
        simp [gameApprox, OrdinalApprox.lfpApprox_of_isSuccLimit, ha]
      rw [hstep] at hv
      rw [Set.iSup_eq_iUnion, Set.mem_iUnion] at hv
      rcases hv with ⟨b, hb⟩
      exact ih b.1 b.2 hb

private lemma gameApprox_mono (G : SetGame V) (p : Bool) (T : Set V) :
    Monotone (gameApprox G p T) := by
  intro a b hab
  exact OrdinalApprox.lfpApprox_mono_right (f := setAttrHom G p T) (x := ⊥) hab

noncomputable def attrOrdinalRank (G : SetGame V) (p : Bool) (T : Set V) (v : V) :
    Ordinal.{u} := by
  classical
  exact if hv : v ∈ infiniteAttr G p T then
    sInf {a : Ordinal.{u} | v ∈ gameApprox G p T a}
  else
    0

private lemma attrOrdinalRank_mem (G : SetGame V) (p : Bool) (T : Set V)
    {v : V} (hv : v ∈ infiniteAttr G p T) :
    v ∈ gameApprox G p T (attrOrdinalRank G p T v) := by
  classical
  rw [attrOrdinalRank, dif_pos hv]
  have hne : ({a : Ordinal.{u} | v ∈ gameApprox G p T a}).Nonempty := by
    obtain ⟨a, ha⟩ := infiniteAttr_at_some_ordinal G p T
    exact ⟨a, by
      change v ∈ gameApprox G p T a
      have h' : gameApprox G p T a = infiniteAttr G p T := by
        simpa [gameApprox] using ha
      rw [h']
      exact hv⟩
  exact csInf_mem hne

private lemma attrOrdinalRank_le (G : SetGame V) (p : Bool) (T : Set V)
    {v : V} {a : Ordinal.{u}} (hv : v ∈ gameApprox G p T a) :
    attrOrdinalRank G p T v ≤ a := by
  classical
  have hvA : v ∈ infiniteAttr G p T := gameApprox_subset_infiniteAttr G p T a hv
  rw [attrOrdinalRank, dif_pos hvA]
  exact csInf_le (OrderBot.bddBelow _) hv

private lemma attrOrdinalRank_succ (G : SetGame V) (p : Bool) (T : Set V)
    {v : V} (hv : v ∈ infiniteAttr G p T) (_hnot : v ∉ T) :
    ∃ k : Ordinal.{u}, attrOrdinalRank G p T v = k + 1 := by
  classical
  let r := attrOrdinalRank G p T v
  rcases Ordinal.zero_or_succ_or_isSuccLimit r with hzero | hsucc | hlim
  · have hmem := attrOrdinalRank_mem G p T hv
    change v ∈ gameApprox G p T r at hmem
    rw [hzero] at hmem
    simp [gameApprox, OrdinalApprox.lfpApprox_zero] at hmem
  · rcases hsucc with ⟨k, hk⟩
    exact ⟨k, by simpa [r] using hk.symm⟩
  · have hmem := attrOrdinalRank_mem G p T hv
    have hstep : gameApprox G p T r =
        ⨆ b : Set.Iio r, gameApprox G p T b := by
      simp [gameApprox, OrdinalApprox.lfpApprox_of_isSuccLimit, hlim]
    rw [hstep] at hmem
    rw [Set.iSup_eq_iUnion, Set.mem_iUnion] at hmem
    rcases hmem with ⟨b, hb⟩
    have hle : r ≤ b.1 := attrOrdinalRank_le G p T hb
    have hb_lt : (b : Ordinal.{u}) < r := b.2
    exact False.elim (lt_irrefl r (lt_of_le_of_lt hle hb_lt))

private lemma attrOrdinalRank_step (G : SetGame V) (p : Bool) (T : Set V)
    {v : V} (hv : v ∈ infiniteAttr G p T) (hnot : v ∉ T) :
    (G.owner v = p →
      ∃ w ∈ G.succ v, w ∈ infiniteAttr G p T ∧
        attrOrdinalRank G p T w < attrOrdinalRank G p T v) ∧
    (G.owner v ≠ p →
      ∀ w ∈ G.succ v, w ∈ infiniteAttr G p T ∧
        attrOrdinalRank G p T w < attrOrdinalRank G p T v) := by
  classical
  have hmem := attrOrdinalRank_mem G p T hv
  obtain ⟨k, hk⟩ := attrOrdinalRank_succ G p T hv hnot
  have hvk : v ∈ gameApprox G p T (k + 1) := by simpa [hk] using hmem
  have hstep : gameApprox G p T (k + 1) =
      setAttrStep G p T (gameApprox G p T k) := by
    simp [gameApprox, OrdinalApprox.lfpApprox_add_one, setAttrHom]
  rw [hstep] at hvk
  have hvF := hvk
  unfold setAttrStep at hvF
  rw [Set.mem_union] at hvF
  rcases hvF with hT | hF
  · exact False.elim (hnot hT)
  · simp only [Set.mem_ofPred_eq] at hF
    have hklt : k < attrOrdinalRank G p T v := by
      rw [hk]
      exact lt_add_one k
    constructor
    · intro hown
      simp only [hown, ite_true] at hF
      rcases hF with ⟨w, hwsucc, hwapprox⟩
      exact ⟨w, hwsucc, gameApprox_subset_infiniteAttr G p T k hwapprox,
        lt_of_le_of_lt (attrOrdinalRank_le G p T hwapprox) hklt⟩
    · intro hnotown
      simp only [hnotown, ite_false] at hF
      intro w hw
      have hwapprox := hF w hw
      exact ⟨gameApprox_subset_infiniteAttr G p T k hwapprox,
        lt_of_le_of_lt (attrOrdinalRank_le G p T hwapprox) hklt⟩

noncomputable def infiniteAttractorCertificate (G : SetGame V) (p : Bool) (T : Set V) :
    OrdinalRankedStrategy G p T where
  region := infiniteAttr G p T
  rank := attrOrdinalRank G p T
  target_subset := target_subset_infiniteAttr G p T
  player_step := by
    intro v hv hnot hown
    exact (attrOrdinalRank_step G p T hv hnot).1 hown
  opponent_step := by
    intro v hv hnot hnotown
    exact (attrOrdinalRank_step G p T hv hnot).2 hnotown

theorem infiniteAttractor_strategy_winning (G : SetGame V) (p : Bool) (T : Set V)
    (x : ℕ → V)
    (h0 : x 0 ∈ infiniteAttr G p T)
    (hmove : ∀ n : ℕ,
      (infiniteAttractorCertificate G p T).Move (G := G) (p := p) (x n) (x (n + 1))) :
    ∃ n : ℕ, x n ∈ T :=
  ordinal_ranked_strategy_winning (infiniteAttractorCertificate G p T) x h0 hmove

end HigherCost
