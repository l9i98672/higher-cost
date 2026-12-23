import Mathlib
import AdelicPrelude

/-!
# Dec 14 prelude II: scaled scalar losses and an abstract tensor-functional interface

Part A: the `λ > 0` scalar loss identity
`-λ log|c|_∞ + ∑_p -λ log|c|_p = 0` (finite-prime sum, `tsum` over all primes, and
the log form with `v_p(c)`), obtained by scaling the product formula of
`AdelicPrelude.lean`.

Part B: an abstract finite interface for the Dec 14 Definition 1.2 (tensor functional),
with the direct-sum / soft-maximum rule, and the proof that the shared label
`D_S(q)` (the direct sum of `q` copies of `1`) has value `W log q`.
We do **not** formalise placements, mean-width geometry `W(S)`, integral maps or
Theorem 1.3's global `H` / probability laws.
-/

open Classical
set_option linter.unusedSectionVars false

namespace ATG.AdelicFunctor

open ATG.AdelicPrelude

/-! ## A. Scalar loss identity with scale `λ` -/

/-- Scaled scalar loss equality (finite-prime sum):
`-λ log|q|_∞ + ∑_{p | num·den} -λ log|q|_p = 0`. -/
theorem scalar_loss_eq_zero (lam : ℝ) {q : ℚ} (hq : q ≠ 0) :
    -lam * Real.log |(q : ℝ)| +
      ∑ p ∈ (q.num.natAbs * q.den).primeFactors, -lam * Real.log (padicAbs p q) = 0 := by
  have h := scalar_adelic_sum_zero hq
  have hterm : (∑ p ∈ (q.num.natAbs * q.den).primeFactors, -lam * Real.log (padicAbs p q)) =
      lam * ∑ p ∈ (q.num.natAbs * q.den).primeFactors, -Real.log (padicAbs p q) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun p _ => by ring)
  calc -lam * Real.log |(q : ℝ)| +
        ∑ p ∈ (q.num.natAbs * q.den).primeFactors, -lam * Real.log (padicAbs p q)
      = lam * (-Real.log |(q : ℝ)| +
          ∑ p ∈ (q.num.natAbs * q.den).primeFactors, -Real.log (padicAbs p q)) := by
        rw [hterm, mul_add]
        ring
    _ = 0 := by rw [h, mul_zero]

/-- Scaled scalar loss equality in terms of `v_p(q)`:
`-λ log|q|_∞ + ∑_{p | num·den} -λ (-v_p(q) log p) = 0`. -/
theorem scalar_loss_log_form (lam : ℝ) {q : ℚ} (hq : q ≠ 0) :
    -lam * Real.log |(q : ℝ)| +
      ∑ p ∈ (q.num.natAbs * q.den).primeFactors,
        -lam * (-(padicValRat p q : ℝ) * Real.log (p : ℝ)) = 0 := by
  have h := log_product_formula hq
  rw [← Finset.mul_sum, ← mul_add, h, mul_zero]

/-- Scaled scalar loss equality with the `tsum` over all primes:
`-λ log|q|_∞ + ∑'_p -λ log|q|_p = 0`. -/
theorem scalar_loss_tsum_zero (lam : ℝ) {q : ℚ} (hq : q ≠ 0) :
    -lam * Real.log |(q : ℝ)| +
      ∑' p : Nat.Primes, -lam * Real.log (padicAbs (p : ℕ) q) = 0 := by
  have h := scalar_adelic_tsum_zero hq
  have hterm : (∑' p : Nat.Primes, -lam * Real.log (padicAbs (p : ℕ) q)) =
      lam * ∑' p : Nat.Primes, -Real.log (padicAbs (p : ℕ) q) := by
    have h1 : (∑' p : Nat.Primes, -lam * Real.log (padicAbs (p : ℕ) q)) =
        ∑' p : Nat.Primes, lam * (-Real.log (padicAbs (p : ℕ) q)) :=
      tsum_congr (fun p => by ring)
    rw [h1, tsum_mul_left]
  calc -lam * Real.log |(q : ℝ)| +
        ∑' p : Nat.Primes, -lam * Real.log (padicAbs (p : ℕ) q)
      = lam * (-Real.log |(q : ℝ)| +
          ∑' p : Nat.Primes, -Real.log (padicAbs (p : ℕ) q)) := by
        rw [hterm, mul_add]
        ring
    _ = 0 := by rw [h, mul_zero]

/-! ## B. Soft maximum and an abstract tensor-functional interface -/

/-- Soft maximum at temperature `w`:
for `w ≠ 0`, `soft w a = w * log (∑ i, exp (a i / w))`;
for `w = 0`, it is the maximum `sup' a` (with the junk value `0` for an empty
index type, which is never used in the direct-sum rule). -/
noncomputable def soft (w : ℝ) {ι : Type*} [Fintype ι] (a : ι → ℝ) : ℝ :=
  if w = 0 then
    (if h : (Finset.univ : Finset ι).Nonempty then Finset.univ.sup' h a else 0)
  else w * Real.log (∑ i, Real.exp (a i / w))

/-- For nonzero temperature, `soft` is the usual log-sum-exp formula. -/
lemma soft_eq_formula {w : ℝ} (hw : w ≠ 0) {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    soft w a = w * Real.log (∑ i, Real.exp (a i / w)) := by
  simp [soft, hw]

/-- At temperature `0`, `soft` is the maximum. -/
lemma soft_zero_eq_sup' {ι : Type*} [Fintype ι]
    (h : (Finset.univ : Finset ι).Nonempty) (a : ι → ℝ) :
    soft 0 a = Finset.univ.sup' h a := by
  rw [soft]
  simp [h]

/-- Soft maximum of a constant zero family: `soft w (0,...,0) = w log |ι|`. -/
lemma soft_const_zero (w : ℝ) {ι : Type*} [Fintype ι] [Nonempty ι] :
    soft w (fun _ : ι => (0 : ℝ)) = w * Real.log (Fintype.card ι : ℝ) := by
  by_cases hw : w = 0
  · subst hw
    rw [soft_zero_eq_sup' Finset.univ_nonempty]
    rw [Finset.sup'_const]
    simp
  · rw [soft_eq_formula hw]
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

universe u v

/-- Abstract finite version of the Dec 14 Definition 1.2 (tensor functional):
a real value on tensors, with

* a scalar unit `one` of value `0` and additive values under `product` (rule (i),
  reduced to the unit scalar since the general scalar `-val(c)` rule is not
  needed for shared labels);
* an abstract relation `integralStep` modelling "an integral map at a point"
  whose direction cannot increase the value (rule (ii));
* the direct-sum soft-maximum rule at weight `W` (rule (iii)).

`Obj` is the abstract type of tensors; placements and mean-width geometry are
not part of this interface (see the report for the precise boundary). -/
structure TensorFunctional (Obj : Type u) (W : ℝ) where
  value : Obj → ℝ
  one : Obj
  value_one : value one = 0
  product : Obj → Obj → Obj
  value_product : ∀ A B : Obj, value (product A B) = value A + value B
  directSum : {ι : Type v} → [Fintype ι] → (ι → Obj) → Obj
  value_directSum : ∀ {ι : Type v} [Fintype ι] [Nonempty ι] (T : ι → Obj),
    value (directSum T) = soft W (fun i => value (T i))
  integralStep : Obj → Obj → Prop
  value_le_of_integralStep : ∀ {A B : Obj}, integralStep A B → value B ≤ value A

namespace TensorFunctional

variable {Obj : Type u} {W : ℝ} (F : TensorFunctional (Obj := Obj) (W := W))

/-- The shared label `D_S(q)`: the direct sum of `q` copies of the scalar unit
`1` in the abstract tensor universe. -/
def sharedLabel (q : ℕ) : Obj :=
  F.directSum (fun _ : Fin q => F.one)

lemma sharedLabel_eq_directSum (q : ℕ) :
    F.sharedLabel q = F.directSum (fun _ : Fin q => F.one) := rfl

/-- **Shared-label value.**  Every abstract tensor functional satisfying the
direct-sum rule takes the value `W * log q` on the `q`-fold shared label
`D_S(q) = ∑_{j=1}^q ⊗_{x∈S} e_j`. -/
theorem value_sharedLabel (q : ℕ) (hq : 0 < q) :
    F.value (F.sharedLabel q) = W * Real.log (q : ℝ) := by
  unfold sharedLabel
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [F.value_directSum (fun _ : Fin q => F.one)]
  simp only [F.value_one]
  rw [soft_const_zero W]
  simp [Fintype.card_fin]

end TensorFunctional

/-- A concrete consistency model of the interface: tensors are represented by
their real values, addition models the product, and `soft W` models the direct
sum.  This shows the abstract axioms are consistent and non-vacuous. -/
noncomputable def realModel (W : ℝ) : TensorFunctional ℝ W where
  value := id
  one := 0
  value_one := rfl
  product := fun A B => A + B
  value_product := fun _ _ => rfl
  directSum := fun {ι} _ T => if h : Nonempty ι then soft W (fun i => T i) else 0
  value_directSum := by
    intro ι _ h T
    simp only [id_eq]
    rw [dite_eq_left h]
  integralStep := fun A B => B ≤ A
  value_le_of_integralStep := fun h => h

end ATG.AdelicFunctor
