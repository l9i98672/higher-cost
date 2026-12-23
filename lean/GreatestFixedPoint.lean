import Mathlib

/-!
# Greatest fixed points and safety semantics

This is the dual of the least-fixed-point/transfinite development.  If
`X ≤ F X`, then `X ≤ F.gfp`: invariants are contained in the greatest fixed
point.  The ordinal approximation `OrdinalApprox.gfpApprox` dualises the
lfp approximation and reaches `F.gfp` at some ordinal stage.
-/

namespace HigherCost

open OrdinalApprox

variable {α : Type*} [CompleteLattice α]

theorem safety_invariant_le_gfp (F : α →o α) {X : α} (hX : X ≤ F X) :
    X ≤ F.gfp :=
  F.le_gfp hX

theorem transfinite_gfpApprox_zero (F : α →o α) (x : α) :
    gfpApprox F x 0 = x :=
  gfpApprox_zero F

theorem transfinite_gfpApprox_add_one (F : α →o α) {x : α} (hx : F x ≤ x)
    (a : Ordinal) :
    gfpApprox F x (a + 1) = F (gfpApprox F x a) :=
  gfpApprox_add_one F hx a

theorem transfinite_gfpApprox_limit (F : α →o α) (x : α) {a : Ordinal}
    (ha : Order.IsSuccLimit a) :
    gfpApprox F x a = ⨅ b : Set.Iio a, gfpApprox F x b :=
  gfpApprox_of_isSuccLimit F ha

theorem transfinite_gfpApprox_exists_eq_gfp (F : α →o α) :
    ∃ a : Ordinal, gfpApprox F ⊤ a = F.gfp := by
  simpa [Set.mem_range] using gfp_mem_range_gfpApprox F

end HigherCost
