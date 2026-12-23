import Mathlib

/-!
# Fixed-point soundness for abstract interpretation

If `α ⊣ γ` is a Galois connection between complete lattices and `F#` is a
monotone abstract operator with `α (F x) ≤ F# (α x)`, then the least fixed
point of `F#` over-approximates `α` of the least fixed point of `F`.
-/

namespace HigherCost

variable {C A : Type*} [CompleteLattice C] [CompleteLattice A]

theorem abstract_fixedpoint_sound
    (α : C → A) (γ : A → C) (gc : GaloisConnection α γ)
    (F : C → C) (Fsharp : A → A)
    (hF : Monotone F) (hFsharp : Monotone Fsharp)
    (hstep : ∀ x : C, α (F x) ≤ Fsharp (α x)) :
    α (OrderHom.lfp ⟨F, hF⟩) ≤ OrderHom.lfp ⟨Fsharp, hFsharp⟩ := by
  let Fhom : C →o C := ⟨F, hF⟩
  let Fsharphom : A →o A := ⟨Fsharp, hFsharp⟩
  let a : C := Fhom.lfp
  let b : A := Fsharphom.lfp
  change α a ≤ b
  have hb : Fsharp (α (γ b)) ≤ b := by
    have hαb : α (γ b) ≤ b := by
      exact (gc.le_iff_le).mpr le_rfl
    have hmono : Fsharp (α (γ b)) ≤ Fsharp b := hFsharp hαb
    have hfix : Fsharp b = b := Fsharphom.map_lfp
    simpa [b, hfix] using hmono
  have hcomp : F (γ b) ≤ γ b := by
    have hstepb : α (F (γ b)) ≤ Fsharp (α (γ b)) := hstep (γ b)
    have hγ : γ (α (F (γ b))) ≤ γ (Fsharp (α (γ b))) :=
      gc.monotone_u hstepb
    have hγb : γ (Fsharp (α (γ b))) ≤ γ b := gc.monotone_u hb
    have hext : F (γ b) ≤ γ (α (F (γ b))) :=
      (gc.le_iff_le).mp le_rfl
    exact hext.trans (hγ.trans hγb)
  have ha : a ≤ γ b := by
    apply Fhom.lfp_le
    exact hcomp
  exact (gc.le_iff_le).mpr ha

end HigherCost
