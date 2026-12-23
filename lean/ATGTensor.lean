import Mathlib

/-!
# ATG Definition 5.1: a finite, compilable definition layer

Design candidate for `higher-cost/lean/ATGTensor.lean` (to be wired into the
lakefile later).  It contains the definition layer plus small sanity lemmas;
no statement of the 104-page ATG theorem is attempted.
-/

set_option linter.unusedSectionVars false

namespace HigherCost.ATG

universe u v

/-! ## 1. Dyadic rationals and their height -/

/-- A rational is dyadic if it can be written as an integer over a power of two. -/
def IsDyadic (q : ℚ) : Prop :=
  ∃ (a : ℤ) (e : ℕ), q = (a : ℚ) / (2 : ℚ) ^ e

/-- `q` is dyadic of height at most `h` in the sense of the paper (p.12):
`q = a / 2^e` with `e ≤ h` and `a : ℤ`, and `|q| ≤ 2^h`.
For dyadic `q` this means that both the reduced denominator and `|q|` are at
most `2^h`.  This is the paper's normalisation; `atg_compare.dyadic_height`
was corrected to the same absolute-value convention. -/
def DyadicHeightLE (q : ℚ) (h : ℕ) : Prop :=
  ∃ e ≤ h, ∃ a : ℤ, q = (a : ℚ) / (2 : ℚ) ^ e ∧ |q| ≤ (2 : ℚ) ^ h

private lemma nat_le_two_pow : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := nat_le_two_pow n
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]
      omega

lemma dyadicHeightLE_mono {q : ℚ} {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂)
    (H : DyadicHeightLE q h₁) : DyadicHeightLE q h₂ := by
  obtain ⟨e, he, a, ha, hb⟩ := H
  exact ⟨e, le_trans he hh, a, ha,
    le_trans hb (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hh)⟩

lemma dyadicHeightLE_zero (h : ℕ) : DyadicHeightLE 0 h :=
  ⟨0, Nat.zero_le h, 0, by simp, by simp⟩

lemma dyadicHeightLE_one (h : ℕ) : DyadicHeightLE 1 h := by
  refine ⟨0, Nat.zero_le h, 1, by norm_num, ?_⟩
  simpa using one_le_pow₀ (a := (2 : ℚ)) (by norm_num : (1 : ℚ) ≤ 2)

lemma isDyadic_iff_exists_dyadicHeightLE {q : ℚ} :
    IsDyadic q ↔ ∃ h : ℕ, DyadicHeightLE q h := by
  constructor
  · rintro ⟨a, e, rfl⟩
    refine ⟨max e a.natAbs, e, le_max_left _ _, a, rfl, ?_⟩
    have h2e : (1 : ℚ) ≤ (2 : ℚ) ^ e := one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2)
    have hdiv : |(a : ℚ) / (2 : ℚ) ^ e| ≤ |(a : ℚ)| := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ e)]
      exact div_le_self (abs_nonneg _) h2e
    have ha : |(a : ℚ)| = (a.natAbs : ℚ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have han : (a.natAbs : ℚ) ≤ (2 : ℚ) ^ a.natAbs := by
      exact_mod_cast nat_le_two_pow a.natAbs
    calc |(a : ℚ) / (2 : ℚ) ^ e| ≤ |(a : ℚ)| := hdiv
      _ = (a.natAbs : ℚ) := ha
      _ ≤ (2 : ℚ) ^ a.natAbs := han
      _ ≤ (2 : ℚ) ^ max e a.natAbs :=
          pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (le_max_right _ _)
  · rintro ⟨h, e, _, a, ha, _⟩
    exact ⟨a, e, ha⟩

/-- The dyadic height of a rational: the least valid height bound.
For non-dyadic rationals this takes the junk value `0`. -/
noncomputable def dyadicHeight (q : ℚ) : ℕ :=
  sInf {h : ℕ | DyadicHeightLE q h}

/-- For dyadic rationals, `dyadicHeight` is the least valid height bound. -/
theorem dyadicHeight_le_iff {q : ℚ} (hq : IsDyadic q) {h : ℕ} :
    dyadicHeight q ≤ h ↔ DyadicHeightLE q h := by
  constructor
  · intro H
    have hne : ({h : ℕ | DyadicHeightLE q h}).Nonempty := by
      obtain ⟨h', hh'⟩ := isDyadic_iff_exists_dyadicHeightLE.mp hq
      exact ⟨h', hh'⟩
    exact dyadicHeightLE_mono H (Nat.sInf_mem hne)
  · intro H
    exact Nat.sInf_le H

/-! ## 2. Tensors indexed by finite basis sets -/

/-- A tensor on a finite site type `ι`, with finite basis index type `Idx i`
at site `i`; entries are rational numbers. -/
abbrev Tensor {ι : Type u} (Idx : ι → Type v) : Type (max u v) :=
  ((i : ι) → Idx i) → ℚ

/-- A tensor is dyadic when all its entries are dyadic rationals. -/
def IsDyadicTensor {ι : Type u} {Idx : ι → Type v} (T : Tensor Idx) : Prop :=
  ∀ x, IsDyadic (T x)

/-- Entrywise dyadic height bound for a tensor. -/
def TensorHeightLE {ι : Type u} {Idx : ι → Type v} (T : Tensor Idx) (h : ℕ) : Prop :=
  ∀ x, DyadicHeightLE (T x) h

/-- Entrywise dyadic height bound for a matrix. -/
def MatrixHeightLE {α β : Type*} (A : Matrix α β ℚ) (h : ℕ) : Prop :=
  ∀ a b, DyadicHeightLE (A a b) h

/-- High error at precision `c` and exponent `n`: every entry lies in `2^(c*n) ℤ`. -/
def HighError {ι : Type u} {Idx : ι → Type v} (c n : ℕ) (G : Tensor Idx) : Prop :=
  ∀ x, ∃ m : ℤ, G x = (m : ℚ) * (2 : ℚ) ^ (c * n)

/-- Low error at precision `c` and exponent `n`: every entry has absolute value
at most `2^(-c*n)`. -/
def LowError {ι : Type u} {Idx : ι → Type v} (c n : ℕ) (L : Tensor Idx) : Prop :=
  ∀ x, |L x| ≤ ((2 : ℚ) ^ (c * n))⁻¹

section TensorOps

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {Idx : ι → Type v} [∀ i, Fintype (Idx i)] [∀ i, DecidableEq (Idx i)]

/-- Tensor (Kronecker) power: at site `i` the basis is the set of `n`-tuples
of old basis labels, and the entry is the product of the `n` entries of `X`. -/
noncomputable def tensorPower (X : Tensor Idx) (n : ℕ) :
    Tensor (fun i => Fin n → Idx i) :=
  fun x => ∏ j : Fin n, X (fun i => x i j)

/-- `k` diagonal direct copies of `T`: the copy index is shared by all sites. -/
noncomputable def directCopies (k : ℕ) (T : Tensor Idx) :
    Tensor (fun i => Fin k × Idx i) :=
  fun x => if ∃ c : Fin k, ∀ i, (x i).1 = c then T (fun i => (x i).2) else 0

/-- Site-wise restriction: apply the linear map `A i` at site `i`.
`A i` has shape (target basis) × (source basis); the result is indexed by the
target bases. -/
noncomputable def restrict {Idx' : ι → Type v} [∀ i, Fintype (Idx' i)]
    [∀ i, DecidableEq (Idx' i)]
    (A : ∀ i, Matrix (Idx' i) (Idx i) ℚ) (T : Tensor Idx) : Tensor Idx' :=
  fun t => ∑ s : (∀ i, Idx i), (∏ i, A i (t i) (s i)) * T s

/-- Squared Frobenius norm of a finite tensor. -/
noncomputable def frobeniusNormSq (T : Tensor Idx) : ℚ :=
  ∑ x : (∀ i, Idx i), (T x) ^ 2

/-- Frobenius norm of a finite tensor. -/
noncomputable def frobeniusNorm (T : Tensor Idx) : ℝ :=
  Real.sqrt (frobeniusNormSq T : ℝ)

/-- Entrywise high/low-error norm hypothesis used in ATG Theorem 2.1. -/
def FrobeniusErrorLE (E : Tensor Idx) (ε : ℝ) (Y : Tensor Idx) : Prop :=
  frobeniusNorm E ≤ ε * frobeniusNorm Y

lemma frobeniusNormSq_nonneg (T : Tensor Idx) : 0 ≤ frobeniusNormSq T := by
  unfold frobeniusNormSq
  exact Finset.sum_nonneg (fun x _ => sq_nonneg (T x))

lemma frobeniusNorm_nonneg (T : Tensor Idx) : 0 ≤ frobeniusNorm T :=
  Real.sqrt_nonneg _

lemma FrobeniusErrorLE_mono_epsilon {E Y : Tensor Idx} {ε ε' : ℝ}
    (hε : ε ≤ ε') (h : FrobeniusErrorLE E ε Y) :
    FrobeniusErrorLE E ε' Y := by
  unfold FrobeniusErrorLE at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_right hε (frobeniusNorm_nonneg Y))

lemma frobeniusNormSq_zero : frobeniusNormSq (0 : Tensor Idx) = 0 := by
  simp [frobeniusNormSq]

lemma frobeniusNormSq_eq_zero_iff (T : Tensor Idx) :
    frobeniusNormSq T = 0 ↔ T = 0 := by
  constructor
  · intro h
    funext x
    have hall :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun y _ => sq_nonneg (T y))).mp h
    have hx : (T x) ^ 2 = 0 := hall x (Finset.mem_univ x)
    exact (sq_eq_zero_iff).mp hx
  · intro h
    rw [h]
    simp [frobeniusNormSq]

lemma frobeniusNorm_zero : frobeniusNorm (0 : Tensor Idx) = 0 := by
  simp [frobeniusNorm, frobeniusNormSq]

end TensorOps

section Witness

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {IdxX IdxY : ι → Type v}
  [∀ i, Fintype (IdxX i)] [∀ i, DecidableEq (IdxX i)]
  [∀ i, Fintype (IdxY i)] [∀ i, DecidableEq (IdxY i)]

/-- Finite witness predicate for Definition 5.1 at exponent `n`, precision `c`,
copy-budget exponent `ε` and height constant `C`.
The tensors `X` and `Y` live on the same sites but may have different local
basis sizes; `A i` maps the `k` direct copies of `Y^n` at site `i` to the
`X^n` basis at site `i`. -/
def IsWitness (X : Tensor IdxX) (Y : Tensor IdxY) (ε : ℝ) (n c C : ℕ) : Prop :=
  ∃ (k : ℕ) (A : ∀ i, Matrix (Fin n → IdxX i) (Fin k × (Fin n → IdxY i)) ℚ)
    (G L : Tensor (fun i => Fin n → IdxX i)),
    1 ≤ k ∧ (k : ℝ) ≤ (2 : ℝ) ^ (ε * n) ∧
    (∀ i, MatrixHeightLE (A i) (C * n)) ∧
    HighError c n G ∧ LowError c n L ∧
    tensorPower X n = restrict A (directCopies k (tensorPower Y n)) + G + L

/-- ATG Definition 5.1 ("modular comparison"): `X` is modularly dominated by `Y`.
Both tensors live on the same finite site set, which has at least two sites,
and both are dyadic.  For every `ε > 0` and every positive integer `c` there are
`N C : ℕ` such that for every `n ≥ N` a finite witness exists; `C` is the
constant in the linear height bound for the restriction maps. -/
def ModularLE (X : Tensor IdxX) (Y : Tensor IdxY) : Prop :=
  2 ≤ Fintype.card ι ∧ IsDyadicTensor X ∧ IsDyadicTensor Y ∧
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 0 < c →
    ∃ N C : ℕ, ∀ n : ℕ, N ≤ n → IsWitness X Y ε n c C

lemma isWitness_mono_height {X : Tensor IdxX} {Y : Tensor IdxY}
    {ε : ℝ} {n c C C' : ℕ} (h : IsWitness X Y ε n c C) (hC : C ≤ C') :
    IsWitness X Y ε n c C' := by
  rcases h with ⟨k, A, G, L, hk, hbudget, hheight, hG, hL, hEq⟩
  refine ⟨k, A, G, L, hk, hbudget, ?_, hG, hL, hEq⟩
  intro i
  exact fun t s =>
    dyadicHeightLE_mono (Nat.mul_le_mul_right n hC) (hheight i t s)

lemma isWitness_mono_epsilon {X : Tensor IdxX} {Y : Tensor IdxY}
    {ε ε' : ℝ} {n c C : ℕ} (hε : ε ≤ ε')
    (h : IsWitness X Y ε n c C) :
    IsWitness X Y ε' n c C := by
  rcases h with ⟨k, A, G, L, hk, hbudget, hheight, hG, hL, hEq⟩
  refine ⟨k, A, G, L, hk, ?_, hheight, hG, hL, hEq⟩
  have hexp : ε * (n : ℝ) ≤ ε' * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg n)
  exact hbudget.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp)

end Witness

/-! ## 3. Small sanity lemmas -/

section Sanity

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {Idx : ι → Type v} [∀ i, Fintype (Idx i)] [∀ i, DecidableEq (Idx i)]

lemma tensorPower_zero (X : Tensor Idx) :
    tensorPower X 0 = fun _ => 1 := by
  funext x
  simp [tensorPower]

lemma tensorPower_one (X : Tensor Idx) :
    tensorPower X 1 = fun x => X (fun i => x i 0) := by
  funext x
  simp [tensorPower]

lemma directCopies_one (T : Tensor Idx) :
    directCopies 1 T = fun x => T (fun i => (x i).2) := by
  funext x
  have h : ∃ c : Fin 1, ∀ i, (x i).1 = c := ⟨0, fun i => Subsingleton.elim _ _⟩
  simp [directCopies, h]

lemma directCopies_apply_of_eq (T : Tensor Idx) {k : ℕ}
    {x : (i : ι) → Fin k × Idx i} {c : Fin k} (hc : ∀ i, (x i).1 = c) :
    directCopies k T x = T (fun i => (x i).2) := by
  have h : ∃ c : Fin k, ∀ i, (x i).1 = c := ⟨c, hc⟩
  simp [directCopies, h]

lemma directCopies_apply_of_not (T : Tensor Idx) {k : ℕ}
    {x : (i : ι) → Fin k × Idx i} (hc : ¬ ∃ c : Fin k, ∀ i, (x i).1 = c) :
    directCopies k T x = 0 := by
  simp [directCopies, hc]

lemma restrict_zero {Idx' : ι → Type v} [∀ i, Fintype (Idx' i)]
    [∀ i, DecidableEq (Idx' i)]
    (A : ∀ i, Matrix (Idx' i) (Idx i) ℚ) :
    restrict A (0 : Tensor Idx) = 0 := by
  funext t
  simp [restrict]

lemma restrict_add {Idx' : ι → Type v} [∀ i, Fintype (Idx' i)]
    [∀ i, DecidableEq (Idx' i)]
    (A : ∀ i, Matrix (Idx' i) (Idx i) ℚ) (T U : Tensor Idx) :
    restrict A (T + U) = restrict A T + restrict A U := by
  funext t
  simp [restrict, mul_add, Finset.sum_add_distrib]

/-- Applying the diagonal-copy projection to one direct copy recovers the tensor. -/
lemma restrict_diag_one (T : Tensor Idx) :
    restrict (fun i => (fun (t : Idx i) (s : Fin 1 × Idx i) =>
      if s.1 = 0 ∧ s.2 = t then (1 : ℚ) else 0)) (directCopies 1 T) = T := by
  funext t
  rw [directCopies_one]
  simp only [restrict]
  rw [Finset.sum_eq_single (fun i => ((0 : Fin 1), t i))]
  · have hprod : (∏ i : ι,
        (if ((0 : Fin 1), t i).1 = 0 ∧ ((0 : Fin 1), t i).2 = t i then (1 : ℚ) else 0)) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      simp
    rw [hprod, one_mul]
  · intro s _ hne
    have hex : ∃ i, (s i).2 ≠ t i := by
      by_contra h
      push Not at h
      apply hne
      funext i
      exact Prod.ext (Subsingleton.elim _ _) (h i)
    obtain ⟨i, hi⟩ := hex
    have hprod : (∏ j : ι,
        (if (s j).1 = 0 ∧ (s j).2 = t j then (1 : ℚ) else 0)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
    rw [hprod, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Sanity check: modular comparison is reflexive on dyadic tensors
over a site set of cardinality at least two. -/
theorem modularLE_refl (X : Tensor Idx) (hcard : 2 ≤ Fintype.card ι)
    (hX : IsDyadicTensor X) : ModularLE X X := by
  refine ⟨hcard, hX, hX, ?_⟩
  intro ε hε c hc
  refine ⟨1, 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := hn
  let A : ∀ i, Matrix (Fin n → Idx i) (Fin 1 × (Fin n → Idx i)) ℚ :=
    fun i t s => if s.1 = 0 ∧ s.2 = t then (1 : ℚ) else 0
  refine ⟨1, A, 0, 0, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · have hnonneg : 0 ≤ ε * (n : ℝ) :=
      mul_nonneg (le_of_lt hε) (Nat.cast_nonneg n)
    have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hnonneg
    simpa using this
  · intro i t s
    show DyadicHeightLE (if s.1 = 0 ∧ s.2 = t then (1 : ℚ) else 0) (1 * n)
    by_cases h : s.1 = 0 ∧ s.2 = t
    · simp only [h]
      refine ⟨0, Nat.zero_le (1 * n), 1, by norm_num, ?_⟩
      simpa using one_le_pow₀ (a := (2 : ℚ)) (by norm_num : (1 : ℚ) ≤ 2) (n := 1 * n)
    · simp only [h]
      exact dyadicHeightLE_zero _
  · intro x
    exact ⟨0, by simp⟩
  · intro x
    simp
  · rw [restrict_diag_one]
    simp

/-- Sanity check: the zero tensor is modularly dominated by every dyadic tensor.
One direct copy with the zero restriction maps gives `P = 0`. -/
theorem modularLE_zero (Y : Tensor Idx) (hcard : 2 ≤ Fintype.card ι)
    (hY : IsDyadicTensor Y) : ModularLE (0 : Tensor Idx) Y := by
  refine ⟨hcard, fun x => ⟨0, 0, by simp⟩, hY, ?_⟩
  intro ε hε c hc
  refine ⟨1, 0, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := hn
  let A : ∀ i, Matrix (Fin n → Idx i) (Fin 1 × (Fin n → Idx i)) ℚ :=
    fun _ _ _ => 0
  refine ⟨1, A, 0, 0, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · have hnonneg : 0 ≤ ε * (n : ℝ) :=
      mul_nonneg (le_of_lt hε) (Nat.cast_nonneg n)
    have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hnonneg
    simpa using this
  · intro i t s
    show DyadicHeightLE (0 : ℚ) (0 * n)
    exact dyadicHeightLE_zero _
  · intro x
    exact ⟨0, by simp⟩
  · intro x
    simp
  · have hzero : tensorPower (0 : Tensor Idx) n = 0 := by
      funext x
      simp only [tensorPower, Pi.zero_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn1⟩ : Fin n)) (by simp)
    rw [hzero]
    have hι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀⟩ := hι
    funext t
    simp only [restrict, Pi.zero_apply, Pi.add_apply]
    rw [Finset.sum_eq_zero]
    · simp
    · intro s _
      have hprod : (∏ i : ι, A i (t i) (s i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [A])
      rw [hprod, zero_mul]

end Sanity

end HigherCost.ATG
