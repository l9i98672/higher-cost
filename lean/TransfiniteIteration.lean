import Mathlib

/-!
# Transfinite iteration of monotone operators

Mathlib's `OrdinalApprox.lfpApprox` gives an ordinal-indexed approximation
of the least fixed point of a monotone operator on a complete lattice.  This
file records the transfinite successor/limit steps and the convergence
theorem in the `HigherCost` namespace.

The construction is non-constructive in the sense of using Mathlib's
ordinals; it is a semantic statement, not a finite algorithm.
-/

namespace HigherCost

open OrdinalApprox

theorem transfinite_lfpApprox_zero {α : Type*} [CompleteLattice α]
    (f : α →o α) (x : α) :
    lfpApprox f x 0 = x :=
  lfpApprox_zero f

theorem transfinite_lfpApprox_add_one {α : Type*} [CompleteLattice α]
    (f : α →o α) {x : α} (hx : x ≤ f x) (a : Ordinal) :
    lfpApprox f x (a + 1) = f (lfpApprox f x a) :=
  lfpApprox_add_one f hx a

theorem transfinite_lfpApprox_limit {α : Type*} [CompleteLattice α]
    (f : α →o α) (x : α) {a : Ordinal} (ha : Order.IsSuccLimit a) :
    lfpApprox f x a = ⨆ b : Set.Iio a, lfpApprox f x b :=
  lfpApprox_of_isSuccLimit f ha

/-- Some ordinal stage of the approximation reaches the least fixed point. -/
theorem transfinite_lfpApprox_exists_eq_lfp {α : Type*} [CompleteLattice α]
    (f : α →o α) :
    ∃ a : Ordinal, lfpApprox f ⊥ a = f.lfp := by
  simpa [Set.mem_range] using lfp_mem_range_lfpApprox f

/-- The least fixed point occurs somewhere in the transfinite approximation. -/
theorem transfinite_lfp_mem_range {α : Type*} [CompleteLattice α]
    (f : α →o α) :
    f.lfp ∈ Set.range (lfpApprox f ⊥) :=
  lfp_mem_range_lfpApprox f

end HigherCost
