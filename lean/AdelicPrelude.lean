import Mathlib

/-!
# Scalar adelic prelude: `p`-adic absolute values and the product formula for `ℚ`

Using Mathlib's `padicValRat`, this defines the local absolute values
`padicAbs p q = p ^ (-padicValRat p q)` (normalised so that `|p|_p = p⁻¹`) and proves:

* multiplicativity / division / inverse formulas for `padicAbs`;
* the finite-prime product formula for nonzero rationals:
  `|q|_∞ * ∏_{p | num * den} |q|_p = 1`, equivalently
  `∏_{p | num * den} |q|_p = |q|_∞⁻¹`;
* its logarithmic form `log |q|_∞ + ∑_p -v_p(q) log p = 0`;
* the scalar equality `-log |c|_∞ + ∑_p -log |c|_p = 0` appearing in the Dec 14 paper.

It does **not** touch Theorem 1.3's global `H` or the local probability laws.
-/

open Classical
set_option linter.unusedSectionVars false

namespace ATG.AdelicPrelude

/-! ## 1. Definitions and basic properties -/

/-- The `p`-adic absolute value of a rational `q`, normalised by `|p|_p = p⁻¹`:
`|q|_p = p ^ (-padicValRat p q)`.  (For `q = 0` this takes the junk value `1`;
all theorems below assume `q ≠ 0`.) -/
noncomputable def padicAbs (p : ℕ) (q : ℚ) : ℝ :=
  (p : ℝ) ^ (-(padicValRat p q))

/-- The archimedean absolute value of a rational. -/
noncomputable def archAbs (q : ℚ) : ℝ := |(q : ℝ)|

lemma padicAbs_pos {p : ℕ} (hp : 0 < p) (q : ℚ) : 0 < padicAbs p q := by
  unfold padicAbs
  exact zpow_pos (by exact_mod_cast hp) _

lemma padicAbs_ne_zero {p : ℕ} (hp : 0 < p) (q : ℚ) : padicAbs p q ≠ 0 :=
  ne_of_gt (padicAbs_pos hp q)

@[simp] lemma padicAbs_zero (p : ℕ) : padicAbs p 0 = 1 := by
  simp [padicAbs]

@[simp] lemma padicAbs_one (p : ℕ) : padicAbs p 1 = 1 := by
  simp [padicAbs]

lemma padicAbs_neg (p : ℕ) (q : ℚ) : padicAbs p (-q) = padicAbs p q := by
  simp [padicAbs]

lemma padicAbs_mul {p : ℕ} (hp : Nat.Prime p) {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) :
    padicAbs p (q * r) = padicAbs p q * padicAbs p r := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  unfold padicAbs
  rw [padicValRat.mul hq hr, neg_add, zpow_add₀ (by exact_mod_cast hp.ne_zero)]

lemma padicAbs_inv {p : ℕ} (hp : Nat.Prime p) (q : ℚ) :
    padicAbs p q⁻¹ = (padicAbs p q)⁻¹ := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  unfold padicAbs
  rw [padicValRat.inv q, neg_neg, zpow_neg, inv_inv]

lemma padicAbs_div {p : ℕ} (hp : Nat.Prime p) {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) :
    padicAbs p (q / r) = padicAbs p q / padicAbs p r := by
  rw [div_eq_mul_inv, div_eq_mul_inv, padicAbs_mul hp hq (inv_ne_zero hr), padicAbs_inv hp r]

/-! ## 2. Valuations of integers and naturals -/

/-- For an integer `n`, `padicValRat p (n : ℚ)` is the multiplicity of `p` in
`|n|`. -/
lemma padicValRat_of_int_eq_multiplicity {p : ℕ} (n : ℤ) :
    padicValRat p (n : ℚ) = (multiplicity p n.natAbs : ℤ) := by
  rw [padicValRat.of_int, padicValInt.of_ne_one_ne_zero, Int.multiplicity_natAbs]

/-- For a natural `d`, `padicValRat p (d : ℚ)` is the multiplicity of `p` in `d`. -/
lemma padicValRat_of_nat_eq_multiplicity (p d : ℕ) :
    padicValRat p (d : ℚ) = (multiplicity p d : ℤ) := by
  rw [padicValRat.of_nat]

/-- Normalisation: `|p|_p = p⁻¹` for a prime `p`. -/
lemma padicAbs_self {p : ℕ} (hp : Nat.Prime p) : padicAbs p (p : ℚ) = (p : ℝ)⁻¹ := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  unfold padicAbs
  rw [padicValRat_of_nat_eq_multiplicity p p, Nat.Prime.multiplicity_self]
  simp

/-- An integer not divisible by `p` has `|n|_p = 1`. -/
lemma padicAbs_int_eq_one_of_not_dvd {p : ℕ} {n : ℤ}
    (hnd : ¬ p ∣ n.natAbs) : padicAbs p (n : ℚ) = 1 := by
  have hval : padicValRat p (n : ℚ) = 0 := by
    rw [padicValRat_of_int_eq_multiplicity n]
    have h0 : multiplicity p n.natAbs = 0 := multiplicity_eq_zero_of_not_dvd hnd
    rw [h0]
    simp
  unfold padicAbs
  rw [hval]
  simp

/-- A natural not divisible by `p` has `|d|_p = 1`. -/
lemma padicAbs_nat_eq_one_of_not_dvd {p d : ℕ} (hnd : ¬ p ∣ d) :
    padicAbs p (d : ℚ) = 1 := by
  have hval : padicValRat p (d : ℚ) = 0 := by
    rw [padicValRat_of_nat_eq_multiplicity p d]
    have h0 : multiplicity p d = 0 := multiplicity_eq_zero_of_not_dvd hnd
    rw [h0]
    simp
  unfold padicAbs
  rw [hval]
  simp

/-! ## 3. Product formula for nonzero integers -/

/-- For a nonzero integer `n`, the product of `|n|_p` over the prime divisors of
`|n|` equals `|n|⁻¹`. -/
theorem prod_padicAbs_int {n : ℤ} (hn : n ≠ 0) :
    (∏ p ∈ n.natAbs.primeFactors, padicAbs p (n : ℚ)) = ((n.natAbs : ℝ))⁻¹ := by
  have hnabs : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hprod : (n.natAbs : ℝ) =
      ∏ p ∈ n.natAbs.primeFactors, (p : ℝ) ^ (n.natAbs.factorization p) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hnabs)
  have hterm : ∀ p ∈ n.natAbs.primeFactors,
      padicAbs p (n : ℚ) = ((p : ℝ) ^ n.natAbs.factorization p)⁻¹ := by
    intro p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    unfold padicAbs
    rw [padicValRat_of_int_eq_multiplicity n, ← Nat.factorization_def n.natAbs hpp,
      zpow_neg, zpow_natCast]
  rw [Finset.prod_congr rfl hterm, Finset.prod_inv_distrib, ← hprod]

/-! ## 4. Product formula for nonzero rationals -/

/-- The finite-prime product formula for nonzero rationals:
`|q|_∞ * ∏_{p | q.num * q.den} |q|_p = 1`. -/
theorem prod_padicAbs_rat {q : ℚ} (hq : q ≠ 0) :
    |(q : ℝ)| * ∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p q = 1 := by
  have hn : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hnabs : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hd : q.den ≠ 0 := (Rat.den_pos q).ne'
  have hP : (q.num.natAbs * q.den).primeFactors =
      q.num.natAbs.primeFactors ∪ q.den.primeFactors :=
    Nat.primeFactors_mul hnabs hd
  have hcop : q.num.natAbs.Coprime q.den := Rat.reduced q
  have hqabs : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, abs_div]
    have hdenpos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast Rat.den_pos q
    rw [abs_of_pos hdenpos]
    congr 1
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hterm : ∀ p ∈ (q.num.natAbs * q.den).primeFactors,
      padicAbs p q = padicAbs p (q.num : ℚ) / padicAbs p (q.den : ℚ) := by
    intro p hp
    have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hqnum : ((q.num : ℚ)) ≠ 0 := by exact_mod_cast hn
    have hqden : ((q.den : ℚ)) ≠ 0 := by exact_mod_cast hd
    calc padicAbs p q = padicAbs p ((q.num : ℚ) / (q.den : ℚ)) := by
          rw [Rat.num_div_den q]
      _ = padicAbs p (q.num : ℚ) / padicAbs p (q.den : ℚ) :=
          padicAbs_div (p := p) (q := ((q.num : ℚ))) (r := ((q.den : ℚ))) hpp hqnum hqden
  have hPprod : ∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p q =
      (∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p (q.num : ℚ)) /
        (∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p (q.den : ℚ)) := by
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
  have hsubN : q.num.natAbs.primeFactors ⊆ (q.num.natAbs * q.den).primeFactors := by
    rw [hP]
    exact Finset.subset_union_left
  have hdropN : ∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p (q.num : ℚ) =
      ∏ p ∈ q.num.natAbs.primeFactors, padicAbs p (q.num : ℚ) := by
    symm
    refine Finset.prod_subset hsubN (fun p hpP hpn => ?_)
    have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hpP).1
    have hpd : p ∈ q.den.primeFactors := by
      have hmem := hpP
      rw [hP] at hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact absurd h hpn
      · exact h
    have hpdiv_d : p ∣ q.den := (Nat.mem_primeFactors.mp hpd).2.1
    have hnotdiv : ¬ p ∣ q.num.natAbs := by
      intro hpdiv_n
      have hgcd : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hpdiv_n hpdiv_d
      rw [hcop.gcd_eq_one] at hgcd
      exact hpp.not_dvd_one hgcd
    exact padicAbs_int_eq_one_of_not_dvd hnotdiv
  have hsubD : q.den.primeFactors ⊆ (q.num.natAbs * q.den).primeFactors := by
    rw [hP]
    exact Finset.subset_union_right
  have hdropD : ∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p (q.den : ℚ) =
      ∏ p ∈ q.den.primeFactors, padicAbs p (q.den : ℚ) := by
    symm
    refine Finset.prod_subset hsubD (fun p hpP hpd => ?_)
    have hpp : Nat.Prime p := (Nat.mem_primeFactors.mp hpP).1
    have hpn : p ∈ q.num.natAbs.primeFactors := by
      have hmem := hpP
      rw [hP] at hmem
      rcases Finset.mem_union.mp hmem with h | h
      · exact h
      · exact absurd h hpd
    have hpdiv_n : p ∣ q.num.natAbs := (Nat.mem_primeFactors.mp hpn).2.1
    have hnotdiv : ¬ p ∣ q.den := by
      intro hpdiv_d
      have hgcd : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hpdiv_n hpdiv_d
      rw [hcop.gcd_eq_one] at hgcd
      exact hpp.not_dvd_one hgcd
    exact padicAbs_nat_eq_one_of_not_dvd hnotdiv
  have hN : ∏ p ∈ q.num.natAbs.primeFactors, padicAbs p (q.num : ℚ) =
      ((q.num.natAbs : ℝ))⁻¹ := prod_padicAbs_int hn
  have hD : ∏ p ∈ q.den.primeFactors, padicAbs p (q.den : ℚ) = ((q.den : ℝ))⁻¹ := by
    have h := prod_padicAbs_int (n := (q.den : ℤ)) (by exact_mod_cast hd)
    simpa using h
  have hval : ∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p q =
      ((q.num.natAbs : ℝ))⁻¹ / ((q.den : ℝ))⁻¹ := by
    rw [hPprod, hdropN, hdropD, hN, hD]
  have hdens : ((q.den : ℝ)) ≠ 0 := by exact_mod_cast hd
  have hnums : (q.num.natAbs : ℝ) ≠ 0 := by exact_mod_cast hnabs
  rw [hval, hqabs]
  field_simp

/-- Equivalent form: `∏_{p | num * den} |q|_p = |q|_∞⁻¹`. -/
theorem prod_padicAbs_rat_eq_inv {q : ℚ} (hq : q ≠ 0) :
    ∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p q = (|(q : ℝ)|)⁻¹ := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have h := prod_padicAbs_rat hq
  field_simp [abs_ne_zero.mpr hq0] at h ⊢
  rw [← h]

/-! ## 5. Logarithmic form and the scalar adelic equality -/

/-- Logarithmic product formula: `log |q|_∞ + ∑_{p | num * den} -v_p(q) log p = 0`. -/
theorem log_product_formula {q : ℚ} (hq : q ≠ 0) :
    Real.log |(q : ℝ)| + ∑ p ∈ (q.num.natAbs * q.den).primeFactors,
      -(padicValRat p q : ℝ) * Real.log (p : ℝ) = 0 := by
  have h := congrArg Real.log (prod_padicAbs_rat hq)
  rw [Real.log_one] at h
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hprod_ne : (∏ p ∈ (q.num.natAbs * q.den).primeFactors, padicAbs p q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp =>
      padicAbs_ne_zero (Nat.Prime.pos (Nat.mem_primeFactors.mp hp).1) q)
  rw [Real.log_mul (abs_ne_zero.mpr hq0) hprod_ne,
    Real.log_prod (fun p hp =>
      padicAbs_ne_zero (Nat.Prime.pos (Nat.mem_primeFactors.mp hp).1) q)] at h
  have hsum : ∑ p ∈ (q.num.natAbs * q.den).primeFactors, Real.log (padicAbs p q) =
      ∑ p ∈ (q.num.natAbs * q.den).primeFactors,
        -(padicValRat p q : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_congr rfl (fun p hp => ?_)
    unfold padicAbs
    rw [Real.log_zpow]
    push_cast
    ring
  rwa [hsum] at h

/-- The scalar equality of the Dec 14 paper: for a nonzero rational `c`,
`-log |c|_∞ + ∑_{p | num * den} -log |c|_p = 0` (the sum over all places, with
only finitely many nonzero terms; the archimedean place is separated out). -/
theorem scalar_adelic_sum_zero {q : ℚ} (hq : q ≠ 0) :
    -Real.log |(q : ℝ)| + ∑ p ∈ (q.num.natAbs * q.den).primeFactors,
      -Real.log (padicAbs p q) = 0 := by
  have h := log_product_formula hq
  have hsum : ∑ p ∈ (q.num.natAbs * q.den).primeFactors, -Real.log (padicAbs p q) =
      -∑ p ∈ (q.num.natAbs * q.den).primeFactors,
        -(padicValRat p q : ℝ) * Real.log (p : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    congr 1
    unfold padicAbs
    rw [Real.log_zpow]
    push_cast
    ring
  rw [hsum, ← neg_add, h, neg_zero]

/-- The same scalar equality written with `archAbs`. -/
theorem scalar_adelic_sum_zero_archAbs {q : ℚ} (hq : q ≠ 0) :
    -Real.log (archAbs q) + ∑ p ∈ (q.num.natAbs * q.den).primeFactors,
      -Real.log (padicAbs p q) = 0 :=
  scalar_adelic_sum_zero hq

/-- The scalar equality with the finite-prime sum written as a `tsum` over all
primes (the summand is finitely supported). -/
theorem scalar_adelic_tsum_zero {q : ℚ} (hq : q ≠ 0) :
    -Real.log |(q : ℝ)| + ∑' p : Nat.Primes, -Real.log (padicAbs (p : ℕ) q) = 0 := by
  classical
  let P := (q.num.natAbs * q.den).primeFactors
  let g : P → Nat.Primes := fun p => ⟨p.1, (Nat.mem_primeFactors.mp p.2).1⟩
  have hginj : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    exact congrArg (fun z : Nat.Primes => z.1) h
  let s : Finset Nat.Primes := P.attach.image g
  have hterm_zero : ∀ p : Nat.Primes, p ∉ s → -Real.log (padicAbs (p : ℕ) q) = 0 := by
    intro p hp
    have hn : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
    have hnabs : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
    have hd : q.den ≠ 0 := (Rat.den_pos q).ne'
    have hPne : q.num.natAbs * q.den ≠ 0 := Nat.mul_ne_zero hnabs hd
    have hnot : p.1 ∉ P := by
      intro hpP
      apply hp
      refine Finset.mem_image.mpr ⟨⟨p.1, hpP⟩, Finset.mem_attach _ _, ?_⟩
      exact Subtype.ext rfl
    have hnotdvd : ¬ p.1 ∣ q.num.natAbs * q.den := by
      intro hdvd
      exact hnot (Nat.mem_primeFactors.mpr ⟨p.2, hdvd, hPne⟩)
    have hqnum : ((q.num : ℚ)) ≠ 0 := by exact_mod_cast hn
    have hqden : ((q.den : ℚ)) ≠ 0 := by exact_mod_cast hd
    have hA : padicAbs p.1 (q.num : ℚ) = 1 :=
      padicAbs_int_eq_one_of_not_dvd (fun h => hnotdvd (dvd_mul_of_dvd_left h _))
    have hB : padicAbs p.1 (q.den : ℚ) = 1 :=
      padicAbs_nat_eq_one_of_not_dvd (fun h => hnotdvd (dvd_mul_of_dvd_right h _))
    have hval : padicAbs p.1 q = 1 := by
      calc padicAbs p.1 q = padicAbs p.1 ((q.num : ℚ) / (q.den : ℚ)) := by
            rw [Rat.num_div_den q]
        _ = padicAbs p.1 (q.num : ℚ) / padicAbs p.1 (q.den : ℚ) :=
            padicAbs_div (p := p.1) (q := ((q.num : ℚ))) (r := ((q.den : ℚ))) p.2 hqnum hqden
        _ = 1 := by rw [hA, hB]; simp
    rw [hval]
    simp
  have ht : ∑' p : Nat.Primes, -Real.log (padicAbs (p : ℕ) q) =
      ∑ p ∈ s, -Real.log (padicAbs (p : ℕ) q) :=
    tsum_eq_sum hterm_zero
  have hs : ∑ p ∈ s, -Real.log (padicAbs (p : ℕ) q) =
      ∑ p ∈ P, -Real.log (padicAbs p q) := by
    dsimp only [s]
    rw [Finset.sum_image (f := fun p : Nat.Primes => -Real.log (padicAbs (p : ℕ) q))]
    · exact Finset.sum_attach P (fun p : ℕ => -Real.log (padicAbs p q))
    · intro a _ b _ h
      exact hginj h
  rw [ht, hs]
  exact scalar_adelic_sum_zero hq

end ATG.AdelicPrelude
