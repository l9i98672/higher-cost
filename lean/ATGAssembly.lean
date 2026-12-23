import Mathlib
import ATGRankBound
import ATGDivisibility

open Matrix
open scoped RealInnerProductSpace

namespace ATG.Assembly

open ATG.RankBound

/-- If `B = 1 - E` with `‖E‖_F ≤ ε √r`, then `rank B ≥ (1 - ε^2) r`. -/
lemma rank_lower_of_frob_error {r : ℕ} {ε : ℝ}
    {B : Matrix (Fin r) (Fin r) ℝ}
    (hE : Real.sqrt (frobSq (1 - B)) ≤ ε * Real.sqrt (r : ℝ)) :
    (1 - ε ^ 2) * (r : ℝ) ≤ (Matrix.rank B : ℝ) := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hs : Real.sqrt (frobSq (1 - B)) ^ 2 ≤ (ε * Real.sqrt (r : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hE 2
  rw [Real.sq_sqrt (frobSq_nonneg _), mul_pow, Real.sq_sqrt hr0] at hs
  have hfr : Matrix.rank B ≤ r := by simpa using Matrix.rank_le_card_width B
  have h := sub_rank_le_frobSq_one_sub B
  have hcast : ((r - Matrix.rank B : ℕ) : ℝ) = (r : ℝ) - (Matrix.rank B : ℝ) := by
    rw [Nat.cast_sub hfr]
  rw [hcast] at h
  nlinarith

/-- Determinant-bound assembly: when `R = rank Z ≤ s = rank (Z + G)` and `s > 0`,
the minor comparison gives
`R ≥ s (q - log₂(1 + ε √r / √s)) / (q + b)`. -/
lemma rank_lower_of_minor {r b q : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    {Z G : Matrix (Fin r) (Fin r) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (1 - (Z + G))) ≤ ε * Real.sqrt (r : ℝ))
    (hs : 0 < Matrix.rank (Z + G))
    (hRs : Matrix.rank Z ≤ Matrix.rank (Z + G)) :
    (Matrix.rank (Z + G) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε * Real.sqrt (r : ℝ) / Real.sqrt (Matrix.rank (Z + G) : ℝ)) /
          Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  classical
  set B : Matrix (Fin r) (Fin r) ℝ := Z + G with hB
  set s : ℕ := Matrix.rank B with hsdef
  have hsB : 0 < s := by rwa [hsdef]
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hden : 0 < (q : ℝ) + (b : ℝ) := by linarith
  -- pick a nonzero `s × s` minor of `B`
  obtain ⟨row, col, hrow, hcol, hdet⟩ :=
    exists_submatrix_det_ne_zero B (show Matrix.rank B = s from hsdef.symm)
  let Zs : Matrix (Fin s) (Fin s) ℝ := Z.submatrix row col
  let Gs : Matrix (Fin s) (Fin s) ℝ := G.submatrix row col
  have hBsub : B.submatrix row col = Zs + Gs := by
    rw [hB]
    rfl
  have hdet' : (Zs + Gs).det ≠ 0 := by
    rw [← hBsub]
    exact hdet
  have hZsub : ∀ i j, ∃ k : ℤ, Zs i j = (k : ℝ) / (2 : ℝ) ^ b :=
    fun i j => hZ (row i) (col j)
  have hGsub : ∀ i j, ∃ k : ℤ, Gs i j = (k : ℝ) * (2 : ℝ) ^ q :=
    fun i j => hG (row i) (col j)
  have hRsub : Matrix.rank Zs ≤ Matrix.rank Z := Matrix.rank_submatrix_le Z row col
  have hRs' : Matrix.rank Z ≤ s := by
    simpa [hsdef, hB] using hRs
  -- lower bound from divisibility
  have hLower :
      (2 : ℝ) ^ (q * (s - Matrix.rank Z)) / (2 : ℝ) ^ (b * Matrix.rank Z) ≤
        |(Zs + Gs).det| :=
    ATG.Divisibility.pow_le_abs_det hZsub hGsub hRsub hRs' hdet'
  -- upper bound from Frobenius norm of the minor
  have hE' : Real.sqrt (frobSq (1 - B)) ≤ ε * Real.sqrt (r : ℝ) := by
    rwa [hB]
  have hUpper0 := abs_det_one_sub_le (r := r) (s := s) hsB row col hrow hcol
    (E := 1 - B) (eps := ε) hE'
  have h1B : (1 : Matrix (Fin r) (Fin r) ℝ) - (1 - B) = B := by abel
  have hUpper :
      |(Zs + Gs).det| ≤ (1 + ε * Real.sqrt (r : ℝ) / Real.sqrt (s : ℝ)) ^ s := by
    simpa [hBsub, h1B] using hUpper0
  have hmain := rank_lower_of_det_bounds (s := s) (R := Matrix.rank Z) (b := b) (q := q)
    (C := 1 + ε * Real.sqrt (r : ℝ) / Real.sqrt (s : ℝ)) (D := (Zs + Gs).det)
    hsB hRs' hden hLower hUpper
  simpa [hsdef, hB] using hmain

/-- **ATG Theorem 2.1 (p.6) for identity flattening `Y = I_r`, general `G`.**

Let `Z` have `2^{-b} ℤ` entries, `G` have `2^q ℤ` entries, and
`‖1 - (Z + G)‖_F ≤ ε √r`, with `q ≥ 1`, `0 ≤ ε < 1`, `b, q : ℕ`.
Then, for `R = rank Z`,
`(1 - ε^2) r (q - log₂(1 + ε/√(1 - ε^2))) / (q + b) ≤ R`. -/
theorem rank_bound_identity {r b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (Fin r) (Fin r) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (1 - (Z + G))) ≤ ε * Real.sqrt (r : ℝ)) :
    (1 - ε ^ 2) * (r : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  classical
  have h1ε : 0 < 1 - ε ^ 2 := by nlinarith
  have hden : 0 < (q : ℝ) + (b : ℝ) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith
  set s0 : ℝ := (1 - ε ^ 2) * (r : ℝ) with hs0def
  set L0 : ℝ := Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2 with hL0def
  have hs0_nonneg : 0 ≤ s0 := by
    rw [hs0def]; exact mul_nonneg (le_of_lt h1ε) (Nat.cast_nonneg r)
  have hL0_nonneg : 0 ≤ L0 := by
    rw [hL0def]
    apply div_nonneg _ (le_of_lt (Real.log_pos (by norm_num)))
    apply Real.log_nonneg
    have hsqrtpos : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.mpr h1ε
    have hnon : 0 ≤ ε / Real.sqrt (1 - ε ^ 2) := div_nonneg hε0 (le_of_lt hsqrtpos)
    linarith
  -- If `q ≤ L0`, the right-hand side is non-positive.
  by_cases hqL : (q : ℝ) - L0 ≤ 0
  · have hnum_nonpos : s0 * ((q : ℝ) - L0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hs0_nonneg hqL
    have hleft_nonpos : s0 * ((q : ℝ) - L0) / ((q : ℝ) + (b : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum_nonpos (le_of_lt hden)
    exact hleft_nonpos.trans (Nat.cast_nonneg (Matrix.rank Z))
  have hqLpos : 0 < (q : ℝ) - L0 := not_le.mp hqL
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · -- `r = 0`: `s0 = 0`.
    subst hr0
    have hs0zero : s0 = 0 := by rw [hs0def]; simp
    rw [hs0zero]
    simp
  · -- `r > 0`, so `s0 > 0`.
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
    have hs0_pos : 0 < s0 := by
      rw [hs0def]; exact mul_pos h1ε hrR
    have hs0_le_s : s0 ≤ (Matrix.rank (Z + G) : ℝ) := by
      have h := rank_lower_of_frob_error (r := r) (ε := ε) (B := Z + G) hE
      simpa [hs0def] using h
    have hs_pos_nat : 0 < Matrix.rank (Z + G) := by
      have : (0 : ℝ) < (Matrix.rank (Z + G) : ℝ) := lt_of_lt_of_le hs0_pos hs0_le_s
      exact_mod_cast this
    have hs_pos_R : (0 : ℝ) < (Matrix.rank (Z + G) : ℝ) := by exact_mod_cast hs_pos_nat
    by_cases hRs : Matrix.rank Z ≤ Matrix.rank (Z + G)
    · -- main minor branch: `R ≤ s`.
      have hmain := rank_lower_of_minor (r := r) (b := b) (q := q) hq hZ hG hE hs_pos_nat hRs
      have hsqrt_s_pos : 0 < Real.sqrt (Matrix.rank (Z + G) : ℝ) := Real.sqrt_pos.mpr hs_pos_R
      have hsqrt_r_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hrR
      have hsqrt1ε_pos : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.mpr h1ε
      have hsqrt_ge : Real.sqrt (1 - ε ^ 2) * Real.sqrt (r : ℝ) ≤
          Real.sqrt (Matrix.rank (Z + G) : ℝ) := by
        have h := Real.sqrt_le_sqrt hs0_le_s
        have hs0eq : Real.sqrt s0 = Real.sqrt (1 - ε ^ 2) * Real.sqrt (r : ℝ) := by
          rw [hs0def]; exact Real.sqrt_mul (le_of_lt h1ε) (r : ℝ)
        rwa [hs0eq] at h
      have hx_le : ε * Real.sqrt (r : ℝ) / Real.sqrt (Matrix.rank (Z + G) : ℝ) ≤
          ε / Real.sqrt (1 - ε ^ 2) := by
        rw [div_le_div_iff₀ hsqrt_s_pos hsqrt1ε_pos]
        calc ε * Real.sqrt (r : ℝ) * Real.sqrt (1 - ε ^ 2)
            = ε * (Real.sqrt (1 - ε ^ 2) * Real.sqrt (r : ℝ)) := by ring
          _ ≤ ε * Real.sqrt (Matrix.rank (Z + G) : ℝ) :=
              mul_le_mul_of_nonneg_left hsqrt_ge hε0
      have hlog_le :
          Real.log (1 + ε * Real.sqrt (r : ℝ) / Real.sqrt (Matrix.rank (Z + G) : ℝ)) ≤
            Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) := by
        apply Real.log_le_log
        · have hx0 : 0 ≤ ε * Real.sqrt (r : ℝ) / Real.sqrt (Matrix.rank (Z + G) : ℝ) :=
            div_nonneg (mul_nonneg hε0 (le_of_lt hsqrt_r_pos)) (le_of_lt hsqrt_s_pos)
          linarith
        · linarith
      have hLs_le : Real.log (1 + ε * Real.sqrt (r : ℝ) / Real.sqrt (Matrix.rank (Z + G) : ℝ)) /
            Real.log 2 ≤ L0 := by
        rw [hL0def]
        exact div_le_div_of_nonneg_right hlog_le (le_of_lt (Real.log_pos (by norm_num)))
      have hsR_nonneg : (0 : ℝ) ≤ (Matrix.rank (Z + G) : ℝ) := le_of_lt hs_pos_R
      have hstep1 :
          (Matrix.rank (Z + G) : ℝ) * ((q : ℝ) - L0) ≤
            (Matrix.rank (Z + G) : ℝ) *
              ((q : ℝ) - Real.log (1 + ε * Real.sqrt (r : ℝ) /
                Real.sqrt (Matrix.rank (Z + G) : ℝ)) / Real.log 2) := by
        apply mul_le_mul_of_nonneg_left _ hsR_nonneg
        linarith
      have hstep2 :
          s0 * ((q : ℝ) - L0) ≤ (Matrix.rank (Z + G) : ℝ) * ((q : ℝ) - L0) :=
        mul_le_mul_of_nonneg_right hs0_le_s (le_of_lt hqLpos)
      have hdiv : s0 * ((q : ℝ) - L0) / ((q : ℝ) + (b : ℝ)) ≤
          (Matrix.rank (Z + G) : ℝ) *
              ((q : ℝ) - Real.log (1 + ε * Real.sqrt (r : ℝ) /
                Real.sqrt (Matrix.rank (Z + G) : ℝ)) / Real.log 2) /
            ((q : ℝ) + (b : ℝ)) :=
        div_le_div_of_nonneg_right (hstep2.trans hstep1) (le_of_lt hden)
      exact hdiv.trans hmain
    · -- `R > s`: then `R ≥ s ≥ s0`, and the bound is at most `s0`.
      have hR_gt : Matrix.rank (Z + G) < Matrix.rank Z := Nat.lt_of_not_le hRs
      have hR_ge_s0 : s0 ≤ (Matrix.rank Z : ℝ) := by
        have hcast : (Matrix.rank (Z + G) : ℝ) ≤ (Matrix.rank Z : ℝ) := by
          exact_mod_cast le_of_lt hR_gt
        exact hs0_le_s.trans hcast
      have hfrac : s0 * ((q : ℝ) - L0) / ((q : ℝ) + (b : ℝ)) ≤ s0 := by
        rw [div_le_iff₀ hden]
        have hqLb : (q : ℝ) - L0 ≤ (q : ℝ) + (b : ℝ) := by
          have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
          linarith
        exact mul_le_mul_of_nonneg_left hqLb hs0_nonneg
      exact hfrac.trans hR_ge_s0

end ATG.Assembly
