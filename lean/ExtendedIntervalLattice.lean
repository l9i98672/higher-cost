import Mathlib
import AbstractFixedPoint

/-!
# Complete lattice of extended integer intervals

We use `E = WithBot (WithTop ℤ)` (integers with `±∞`) and represent an
interval by its lower and upper bound.  Reversing the lower-bound order makes
interval inclusion the product order, so `ExtInterval = Eᵒᵈ × E` inherits a
`CompleteLattice` from Mathlib.  The Galois connection from sets over `E` to
this interval domain then allows the abstract fixed-point soundness theorem
to be instantiated.
-/

namespace HigherCost

abbrev ExtInt := WithBot (WithTop ℤ)
abbrev ExtInterval := OrderDual ExtInt × ExtInt

def lowerBound (I : ExtInterval) : ExtInt :=
  OrderDual.ofDual I.1

def upperBound (I : ExtInterval) : ExtInt := I.2

noncomputable def extGamma (I : ExtInterval) : Set ExtInt :=
  {x : ExtInt | lowerBound I ≤ x ∧ x ≤ upperBound I}

noncomputable def extAlpha (S : Set ExtInt) : ExtInterval :=
  by
    classical
    exact if hS : S.Nonempty then
      (OrderDual.toDual (sInf S), sSup S)
    else
      (OrderDual.toDual ⊤, ⊥)

private lemma extAlpha_of_nonempty (S : Set ExtInt) (hS : S.Nonempty) :
    extAlpha S = (OrderDual.toDual (sInf S), sSup S) := by
  simp [extAlpha, hS]

private lemma extAlpha_of_empty (S : Set ExtInt) (hS : ¬ S.Nonempty) :
    extAlpha S = (OrderDual.toDual ⊤, ⊥) := by
  simp [extAlpha, hS]

private lemma ext_bounds_le {I J : ExtInterval} (h : I ≤ J) :
    lowerBound J ≤ lowerBound I ∧ upperBound I ≤ upperBound J := by
  exact h

theorem extInterval_galois_connection : GaloisConnection extAlpha extGamma := by
  intro S I
  constructor
  · intro hSI
    by_cases hS : S.Nonempty
    · have hSI' := hSI
      rw [extAlpha_of_nonempty S hS] at hSI'
      have hb := ext_bounds_le hSI'
      have hb1 : lowerBound I ≤ sInf S := by
        simpa [lowerBound, OrderDual.ofDual_toDual] using hb.1
      have hb2 : sSup S ≤ upperBound I := by
        simpa only [upperBound] using hb.2
      intro x hx
      constructor
      · exact hb1.trans (sInf_le hx)
      · exact (le_sSup hx).trans hb2
    · intro x hx
      exact False.elim (hS ⟨x, hx⟩)
  · intro hsub
    by_cases hS : S.Nonempty
    · have hb1 : lowerBound I ≤ sInf S :=
        le_sInf (fun x hx => (hsub hx).1)
      have hb2 : sSup S ≤ upperBound I :=
        sSup_le (fun x hx => (hsub hx).2)
      rw [extAlpha_of_nonempty S hS]
      exact ⟨hb1, hb2⟩
    · rw [extAlpha_of_empty S hS]
      exact bot_le

/-- Best abstract image of a set operator on the extended interval domain. -/
noncomputable def extAbstractStep (F : Set ExtInt → Set ExtInt) (I : ExtInterval) : ExtInterval :=
  extAlpha (F (extGamma I))

theorem extAbstractStep_monotone (F : Set ExtInt → Set ExtInt) (hF : Monotone F) :
    Monotone (extAbstractStep F) := by
  intro I J hIJ
  exact extInterval_galois_connection.monotone_l
    (hF (extInterval_galois_connection.monotone_u hIJ))

theorem extAbstractStep_sound (F : Set ExtInt → Set ExtInt) (hF : Monotone F)
    (S : Set ExtInt) :
    extAlpha (F S) ≤ extAbstractStep F (extAlpha S) := by
  rw [extInterval_galois_connection.le_iff_le]
  exact (hF ((extInterval_galois_connection.le_iff_le).mp le_rfl)).trans
    ((extInterval_galois_connection.le_iff_le).mp le_rfl)

theorem extAbstract_fixedpoint_sound (F : Set ExtInt → Set ExtInt) (hF : Monotone F) :
    extAlpha (OrderHom.lfp ⟨F, hF⟩) ≤
      OrderHom.lfp ⟨extAbstractStep F, extAbstractStep_monotone F hF⟩ := by
  apply abstract_fixedpoint_sound extAlpha extGamma extInterval_galois_connection
    F (extAbstractStep F) hF (extAbstractStep_monotone F hF)
  intro x
  exact extAbstractStep_sound F hF x

end HigherCost
