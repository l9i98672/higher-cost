import Mathlib

/-!
# Interval abstraction and a Galois connection

The concrete domain is `Finset ℤ` ordered by inclusion.  Abstract values are
`Interval`s: bottom, or a closed integer interval `[lo, hi]`.  `alpha` takes a
finite set to its min/max interval, and `gamma` concretises an interval to
all integers between its bounds.  The file proves the Galois connection
`alpha ⊣ gamma`.
-/

namespace HigherCost

/-- Abstract intervals: bottom or a nonempty closed integer interval. -/
inductive Interval where
  | bot : Interval
  | of (lo hi : ℤ) (h : lo ≤ hi) : Interval

/-- Interval inclusion order, with bottom least. -/
def Interval.le : Interval → Interval → Prop
  | .bot, _ => True
  | _, .bot => False
  | .of l1 u1 _, .of l2 u2 _ => l2 ≤ l1 ∧ u1 ≤ u2

instance : LE Interval := ⟨Interval.le⟩

theorem interval_le_refl : ∀ I : Interval, I ≤ I := by
  intro I
  cases I with
  | bot => trivial
  | of lo hi h => exact ⟨le_rfl, le_rfl⟩

theorem interval_le_trans : ∀ {a b c : Interval}, a ≤ b → b ≤ c → a ≤ c := by
  intro a b c hab hbc
  cases a with
  | bot => trivial
  | of al au ah =>
      cases b with
      | bot => exact False.elim hab
      | of bl bu bh =>
          cases c with
          | bot => exact False.elim hbc
          | of cl cu ch =>
              exact ⟨hbc.1.trans hab.1, hab.2.trans hbc.2⟩

instance : Preorder Interval where
  le := (· ≤ ·)
  le_refl := interval_le_refl
  le_trans := fun a b c hab hbc => interval_le_trans hab hbc
  lt := fun a b => a ≤ b ∧ ¬ b ≤ a
  lt_iff_le_not_ge := by intro a b; rfl

/-- Concretise an abstract interval to a finite set of integers. -/
def gamma : Interval → Finset ℤ
  | .bot => ∅
  | .of lo hi _ => Finset.Icc lo hi

/-- Abstract a finite integer set by its min/max interval. -/
noncomputable def alpha (S : Finset ℤ) : Interval :=
  if h : S.Nonempty then
    Interval.of (S.min' h) (S.max' h) (Finset.min'_le_max' S h)
  else
    Interval.bot

private lemma alpha_of_nonempty (S : Finset ℤ) (hS : S.Nonempty) :
    alpha S = Interval.of (S.min' hS) (S.max' hS) (Finset.min'_le_max' S hS) := by
  simp [alpha, hS]

private lemma alpha_empty : alpha (∅ : Finset ℤ) = Interval.bot := by
  simp [alpha]

theorem interval_galois_connection : GaloisConnection alpha gamma := by
  intro S I
  constructor
  · intro hSI
    by_cases hS : S.Nonempty
    · cases I with
      | bot =>
          have hnon : alpha S ≠ Interval.bot := by simp [alpha, hS]
          have hEq : alpha S = Interval.bot := by
            cases hA : alpha S with
            | bot => rfl
            | of l u h =>
                rw [hA] at hSI
                change False at hSI
                exact False.elim hSI
          exact False.elim (hnon hEq)
      | of lo hi hih =>
          have hle : alpha S ≤ Interval.of lo hi hih := hSI
          rw [alpha_of_nonempty S hS] at hle
          change lo ≤ S.min' hS ∧ S.max' hS ≤ hi at hle
          intro x hx
          rw [gamma, Finset.mem_Icc]
          exact ⟨hle.1.trans (Finset.min'_le S x hx),
            (Finset.le_max' S x hx).trans hle.2⟩
    · have hempty : S = ∅ := by
        ext x
        constructor
        · intro hx
          exact False.elim (hS ⟨x, hx⟩)
        · intro hx
          simp at hx
      subst hempty
      intro x hx
      simp at hx
  · intro hsub
    by_cases hS : S.Nonempty
    · cases I with
      | bot =>
          exfalso
          obtain ⟨x, hxS⟩ := hS
          have hx : x ∈ gamma Interval.bot := hsub hxS
          simp [gamma] at hx
      | of lo hi hih =>
          have hmin : S.min' hS ∈ Finset.Icc lo hi := hsub (Finset.min'_mem S hS)
          have hmax : S.max' hS ∈ Finset.Icc lo hi := hsub (Finset.max'_mem S hS)
          rw [Finset.mem_Icc] at hmin hmax
          rw [alpha_of_nonempty S hS]
          change lo ≤ S.min' hS ∧ S.max' hS ≤ hi
          exact ⟨hmin.1, hmax.2⟩
    · have hempty : S = ∅ := by
        ext x
        constructor
        · intro hx
          exact False.elim (hS ⟨x, hx⟩)
        · intro hx
          simp at hx
      subst hempty
      cases I with
      | bot => trivial
      | of lo hi hih =>
          rw [alpha_empty]
          trivial

theorem subset_gamma_alpha (S : Finset ℤ) : S ⊆ gamma (alpha S) := by
  by_cases hS : S.Nonempty
  · rw [alpha_of_nonempty S hS]
    intro x hx
    rw [gamma, Finset.mem_Icc]
    exact ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
  · have hempty : S = ∅ := by
      ext x
      constructor
      · intro hx
        exact False.elim (hS ⟨x, hx⟩)
      · intro hx
        simp at hx
    subst hempty
    simp [gamma, alpha_empty]

/-- The best abstract image of a concrete operator. -/
noncomputable def abstractStep (F : Finset ℤ → Finset ℤ) (I : Interval) : Interval :=
  alpha (F (gamma I))

/-- One-step soundness: if `F` is monotone, the abstract image over-approximates
the concrete image. -/
theorem abstract_step_sound (F : Finset ℤ → Finset ℤ) (hF : Monotone F)
    (S : Finset ℤ) :
    alpha (F S) ≤ abstractStep F (alpha S) := by
  rw [interval_galois_connection.le_iff_le]
  unfold abstractStep
  exact (hF (subset_gamma_alpha S)).trans (subset_gamma_alpha (F (gamma (alpha S))))

theorem abstractStep_monotone (F : Finset ℤ → Finset ℤ) (hF : Monotone F) :
    Monotone (abstractStep F) := by
  intro I J hIJ
  unfold abstractStep
  exact interval_galois_connection.monotone_l
    (hF (interval_galois_connection.monotone_u hIJ))

theorem abstract_iterate_sound (F : Finset ℤ → Finset ℤ) (hF : Monotone F)
    (S : Finset ℤ) (n : ℕ) :
    alpha (F^[n] S) ≤ (abstractStep F)^[n] (alpha S) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (abstract_step_sound F hF (F^[n] S)).trans
        (abstractStep_monotone F hF ih)

end HigherCost
