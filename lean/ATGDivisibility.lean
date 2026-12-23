import Mathlib

open Matrix

namespace ATG.Divisibility

/-! ## Generic determinant helpers (copied from `ATGRankBound` so that this file is
self-contained; no main Lean file is modified) -/

lemma det_row_scale {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    (Matrix.of fun i j => v i * A i j).det = (∏ i, v i) * A.det := by
  have h := Matrix.det_mul_row v A.transpose
  have hmat :
      (Matrix.of fun i j => v j * A.transpose i j) =
        (Matrix.of fun i j => v i * A i j).transpose := by
    ext i j
    simp [Matrix.transpose_apply, mul_comm]
  rw [hmat, Matrix.det_transpose, Matrix.det_transpose] at h
  exact h

/-- Row-indexed Leibniz formula. -/
lemma det_eq_sum_perm {s : ℕ} (M : Matrix (Fin s) (Fin s) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1

/-- Expansion of `det (A + B)` by the subset of rows taken from `A`. This is the
multilinearity of the determinant in all rows at once. -/
lemma det_add_eq_sum_powerset {s : ℕ} (A Bm : Matrix (Fin s) (Fin s) ℝ) :
    (A + Bm).det = ∑ S ∈ Finset.univ.powerset,
      Matrix.det ((fun (i : Fin s) (j : Fin s) => if i ∈ S then A i j else Bm i j) : Matrix (Fin s) (Fin s) ℝ) := by
  classical
  have h1 : ∀ σ : Equiv.Perm (Fin s),
      ∏ i, (A + Bm) i (σ i) = ∑ S ∈ Finset.univ.powerset,
        (∏ i ∈ S, A i (σ i)) * (∏ i ∈ Finset.univ \ S, Bm i (σ i)) := by
    intro σ
    simp only [Matrix.add_apply]
    exact Finset.prod_add (fun i => A i (σ i)) (fun i => Bm i (σ i)) Finset.univ
  have h2 : ∀ S ∈ Finset.univ.powerset,
      Matrix.det (fun (i : Fin s) (j : Fin s) => if i ∈ S then A i j else Bm i j) =
        ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ((∏ i ∈ S, A i (σ i)) * (∏ i ∈ Finset.univ \ S, Bm i (σ i))) := by
    intro S _
    let M : Matrix (Fin s) (Fin s) ℝ := fun i j => if i ∈ S then A i j else Bm i j
    have hM : M = (fun (i : Fin s) (j : Fin s) => if i ∈ S then A i j else Bm i j) := rfl
    rw [← hM, det_eq_sum_perm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    congr 1
    rw [Finset.prod_ite]
    congr 1
    · refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext i
      simp
    · refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext i
      simp
  trans ∑ σ : Equiv.Perm (Fin s), ∑ S ∈ Finset.univ.powerset, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ((∏ i ∈ S, A i (σ i)) * (∏ i ∈ Finset.univ \ S, Bm i (σ i)))
  · rw [det_eq_sum_perm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [h1 σ, Finset.mul_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    exact (h2 S hS).symm

/-- Scaling the rows outside `S` by `d` multiplies the determinant by `d ^ (s - |S|)`. -/
lemma det_ite_row_scale {s : ℕ} (A C : Matrix (Fin s) (Fin s) ℝ) (S : Finset (Fin s)) (d : ℝ) :
    (Matrix.of fun i j => if i ∈ S then A i j else d * C i j).det =
      d ^ (s - S.card) * (Matrix.of fun i j => if i ∈ S then A i j else C i j).det := by
  classical
  set N : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i j => if i ∈ S then A i j else C i j with hN
  have hM : (Matrix.of fun i j => if i ∈ S then A i j else d * C i j) =
      Matrix.of fun i j => (if i ∈ S then (1 : ℝ) else d) * N i j := by
    ext i j
    by_cases hi : i ∈ S <;> simp [hN, hi]
  rw [hM, det_row_scale]
  congr 1
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  rw [show ({x | x ∉ S} : Finset (Fin s)) = Finset.univ \ S by
    ext i; simp [Finset.mem_sdiff]]
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  simp

/-- If the rows of `M` indexed by `S` are rows of `A`, `rank A ≤ R`, and `R < |S|`,
then `det M = 0`. -/
lemma det_eq_zero_of_rows_eq_of_rank_lt {s R : ℕ} {A M : Matrix (Fin s) (Fin s) ℝ}
    (S : Finset (Fin s)) (hrank : Matrix.rank A ≤ R) (hcard : R < S.card)
    (hrows : ∀ i ∈ S, M.row i = A.row i) : M.det = 0 := by
  classical
  have hnot : ¬ LinearIndependent ℝ (fun i : S => A.row (i : Fin s)) := by
    intro hli
    have h := linearIndependent_iff_card_eq_finrank_span.mp hli
    simp only [Set.finrank] at h
    have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : S => A.row (i : Fin s))))
        ≤ Matrix.rank A := by
      rw [Matrix.rank_eq_finrank_span_row A]
      exact Submodule.finrank_mono (Submodule.span_mono (by
        rintro x ⟨i, rfl⟩
        exact ⟨(i : Fin s), rfl⟩))
    have hcardS : Fintype.card S = S.card := Fintype.card_coe S
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨g, hgsum, ⟨i₀, hi₀⟩⟩ := hnot
  let c : Fin s → ℝ := fun i => if h : i ∈ S then g ⟨i, h⟩ else 0
  have hc : ∃ i, c i ≠ 0 := by
    refine ⟨i₀, ?_⟩
    simpa [c] using hi₀
  have hsum : ∑ i, c i • M.row i = 0 := by
    have h1 : ∑ i, c i • M.row i = ∑ i ∈ S, c i • M.row i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro i _ hi
      simp [c, hi]
    rw [h1]
    have h2 : ∑ i ∈ S, c i • M.row i = ∑ i : S, g i • A.row (i : Fin s) := by
      rw [← Finset.sum_attach S (fun i : Fin s => c i • M.row i)]
      rw [show S.attach = Finset.univ from ?_]
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [c, i.2, hrows i i.2]
      · ext i
        simp
    rw [h2]
    exact hgsum
  have hnotM : ¬ LinearIndependent ℝ M.row := by
    rw [Fintype.not_linearIndependent_iff]
    exact ⟨c, hsum, hc⟩
  exact Matrix.det_eq_zero_of_not_linearIndependent_rows hnotM

/-- The exponent bookkeeping behind the divisibility expansion lemma. -/
private lemma term_factor_eq {b q s R j : ℕ} (hj : j ≤ R) (hRs : R ≤ s) :
    ((2 : ℝ) ^ b)⁻¹ ^ s * ((2 : ℝ) ^ (b + q)) ^ (s - j) =
      (2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R) * ((2 : ℝ) ^ (b + q)) ^ (R - j) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hL : ((2 : ℝ) ^ b)⁻¹ ^ s * ((2 : ℝ) ^ (b + q)) ^ (s - j)
      = (2 : ℝ) ^ (-(((b * s : ℕ) : ℤ))) *
          (2 : ℝ) ^ (((b + q) * (s - j) : ℕ) : ℤ) := by
    have h1 : ((2 : ℝ) ^ b)⁻¹ ^ s = (2 : ℝ) ^ (-(((b * s : ℕ) : ℤ))) := by
      rw [inv_pow, ← pow_mul, ← zpow_natCast (2 : ℝ) (b * s), ← _root_.zpow_neg]
    rw [h1, ← pow_mul, ← zpow_natCast (2 : ℝ) ((b + q) * (s - j))]
  have hR : (2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R) * ((2 : ℝ) ^ (b + q)) ^ (R - j)
      = (2 : ℝ) ^ (((q * (s - R) : ℕ) : ℤ)) * (2 : ℝ) ^ (-(((b * R : ℕ) : ℤ))) *
          (2 : ℝ) ^ (((b + q) * (R - j) : ℕ) : ℤ) := by
    have h1 : (2 : ℝ) ^ (b * R) = (2 : ℝ) ^ (((b * R : ℕ) : ℤ)) := by rw [zpow_natCast]
    rw [h1, div_eq_mul_inv, ← _root_.zpow_neg, ← pow_mul,
      ← zpow_natCast (2 : ℝ) (q * (s - R)),
      ← zpow_natCast (2 : ℝ) ((b + q) * (R - j))]
  rw [hL, hR, ← zpow_add₀ h2, ← zpow_add₀ h2, ← zpow_add₀ h2]
  congr 1
  push_cast
  have hsub1 : ((s : ℤ) - (j : ℤ)) = ((s - j : ℕ) : ℤ) := by omega
  have hsub2 : ((s : ℤ) - (R : ℤ)) = ((s - R : ℕ) : ℤ) := by omega
  have hsub3 : ((R : ℤ) - (j : ℤ)) = ((R - j : ℕ) : ℤ) := by omega
  rw [← hsub1, ← hsub2, ← hsub3]
  ring

/-- **Divisibility expansion lemma for ATG Theorem 2.1 (p.6).**

Let `Z, G` be real `s × s` matrices. If every entry of `Z` lies in `2⁻ᵇ ℤ`,
every entry of `G` lies in `2ᵠ ℤ`, and `rank Z ≤ R ≤ s`, then `det (Z + G)` is an
integer multiple of `2^(q(s-R) - bR)`. We write the factor as
`2^(q(s-R)) / 2^(bR)` (a real power with natural exponents). -/
theorem det_eq_int_mul_pow {s R b q : ℕ} {Z G : Matrix (Fin s) (Fin s) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hR : Matrix.rank Z ≤ R) (hRs : R ≤ s) :
    ∃ K : ℤ, (Z + G).det =
      (K : ℝ) * ((2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R)) := by
  classical
  choose Aint hA using hZ
  choose Cint hC using hG
  let Ar : Matrix (Fin s) (Fin s) ℝ := (Matrix.of Aint).map (Int.castRingHom ℝ)
  let Cr : Matrix (Fin s) (Fin s) ℝ := (Matrix.of Cint).map (Int.castRingHom ℝ)
  have hAr : ∀ i j, Ar i j = (Aint i j : ℝ) := fun i j => rfl
  have hCr : ∀ i j, Cr i j = (Cint i j : ℝ) := fun i j => rfl
  have hZeq : Z = ((2 : ℝ) ^ b)⁻¹ • Ar := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, hAr, hA i j, div_eq_inv_mul]
  have hGeq : G = ((2 : ℝ) ^ q) • Cr := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, hCr, hC i j, mul_comm]
  have hrankA : Matrix.rank Ar ≤ R := by
    have hc : ((2 : ℝ) ^ b)⁻¹ ∈ nonZeroDivisors ℝ :=
      mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (by positivity))
    have hEq : Matrix.rank Z = Matrix.rank Ar := by
      rw [hZeq]
      exact Matrix.rank_smul_of_mem_nonZeroDivisors Ar hc
    omega
  let d : ℝ := (2 : ℝ) ^ (b + q)
  let N : Finset (Fin s) → Matrix (Fin s) (Fin s) ℝ := fun S =>
    Matrix.of fun i j => if i ∈ S then Ar i j else Cr i j
  let Nint : Finset (Fin s) → Matrix (Fin s) (Fin s) ℤ := fun S =>
    Matrix.of fun i j => if i ∈ S then Aint i j else Cint i j
  have hNcast : ∀ S, N S = (Nint S).map (Int.castRingHom ℝ) := by
    intro S
    ext i j
    by_cases hi : i ∈ S <;> simp [N, Nint, Ar, Cr, hi]
  let term : Finset (Fin s) → ℝ := fun S =>
    (Matrix.of fun i j => if i ∈ S then Ar i j else d * Cr i j).det
  have hterm_le : ∀ S ∈ Finset.univ.powerset, S.card ≤ R →
      term S = d ^ (s - S.card) * ((Nint S).det : ℝ) := by
    intro S _ _
    have h1 : term S = d ^ (s - S.card) * (N S).det :=
      det_ite_row_scale Ar Cr S d
    have h2 : (N S).det = ((Nint S).det : ℝ) := by
      rw [hNcast S]
      exact (RingHom.map_det (Int.castRingHom ℝ) (Nint S)).symm
    rw [h1, h2]
  have hterm_gt : ∀ S ∈ Finset.univ.powerset, R < S.card → term S = 0 := by
    intro S _ hSR
    refine det_eq_zero_of_rows_eq_of_rank_lt (A := Ar)
      (M := Matrix.of fun i j => if i ∈ S then Ar i j else d * Cr i j) S hrankA hSR ?_
    intro i hi
    funext j
    simp [hi]
  have hB : Z + G = ((2 : ℝ) ^ b)⁻¹ • (Ar + d • Cr) := by
    rw [hZeq, hGeq, smul_add, smul_smul]
    congr 1
    rw [show d = (2 : ℝ) ^ (b + q) from rfl, pow_add]
    field_simp
  have hdetB : (Z + G).det = ((2 : ℝ) ^ b)⁻¹ ^ s * (Ar + d • Cr).det := by
    rw [hB, Matrix.det_smul]
    simp
  have hexp : (Ar + d • Cr).det =
      ∑ S ∈ Finset.univ.powerset, term S := det_add_eq_sum_powerset Ar (d • Cr)
  let T : Finset (Finset (Fin s)) :=
    Finset.univ.powerset.filter (fun S => S.card ≤ R)
  have hsum : (Ar + d • Cr).det =
      ∑ S ∈ T, d ^ (s - S.card) * ((Nint S).det : ℝ) := by
    rw [hexp]
    have hsub : T ⊆ Finset.univ.powerset := Finset.filter_subset _ _
    have hzero : ∀ S ∈ Finset.univ.powerset, S ∉ T → term S = 0 := by
      intro S hS hST
      have hgt : R < S.card := by
        by_contra hle
        exact hST (Finset.mem_filter.mpr ⟨hS, not_lt.mp hle⟩)
      exact hterm_gt S hS hgt
    rw [← Finset.sum_subset hsub hzero]
    exact Finset.sum_congr rfl (fun S hS =>
      hterm_le S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2)
  let K : ℤ := ∑ S ∈ T, (2 : ℤ) ^ ((b + q) * (R - S.card)) * (Nint S).det
  have hKcast : (K : ℝ) =
      ∑ S ∈ T, (2 : ℝ) ^ ((b + q) * (R - S.card)) * ((Nint S).det : ℝ) := by
    dsimp only [K]
    push_cast
    rfl
  refine ⟨K, ?_⟩
  rw [hdetB, hsum, Finset.mul_sum, hKcast, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  obtain ⟨hSpow, hSR⟩ := Finset.mem_filter.mp hS
  have hfac := term_factor_eq (b := b) (q := q) (s := s) (R := R) (j := S.card) hSR hRs
  calc ((2 : ℝ) ^ b)⁻¹ ^ s * (d ^ (s - S.card) * ((Nint S).det : ℝ))
      = ((2 : ℝ) ^ b)⁻¹ ^ s *
          (((2 : ℝ) ^ (b + q)) ^ (s - S.card) * ((Nint S).det : ℝ)) := by rfl
    _ = (((2 : ℝ) ^ b)⁻¹ ^ s * ((2 : ℝ) ^ (b + q)) ^ (s - S.card)) *
          ((Nint S).det : ℝ) := by ring
    _ = ((2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R) * ((2 : ℝ) ^ (b + q)) ^ (R - S.card)) *
          ((Nint S).det : ℝ) := by rw [hfac]
    _ = (2 : ℝ) ^ ((b + q) * (R - S.card)) * ((Nint S).det : ℝ) *
          ((2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R)) := by ring

/-- The divisibility statement in "lower bound" form: under the hypotheses of
`det_eq_int_mul_pow`, a nonzero `det (Z + G)` has absolute value at least
`2^(q(s-R)) / 2^(bR)`. -/
theorem pow_le_abs_det {s R b q : ℕ} {Z G : Matrix (Fin s) (Fin s) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hR : Matrix.rank Z ≤ R) (hRs : R ≤ s) (hdet : (Z + G).det ≠ 0) :
    (2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R) ≤ |(Z + G).det| := by
  obtain ⟨K, hK⟩ := det_eq_int_mul_pow hZ hG hR hRs
  have hKne : K ≠ 0 := by
    intro h0
    apply hdet
    rw [hK, h0]
    simp
  have habsK : (1 : ℝ) ≤ |(K : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |K| := by
      rcases lt_or_gt_of_ne hKne with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    exact_mod_cast h1
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R) := by positivity
  rw [hK, abs_mul, abs_of_nonneg hpos]
  calc (2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R)
      = 1 * ((2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R)) := by ring
    _ ≤ |(K : ℝ)| * ((2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R)) := by gcongr

/-- Interface for the Theorem 2.1 assembly: combine the divisibility lower
bound with any upper bound `U` on the same nonzero determinant. -/
theorem minor_bound_of_det_le {s R b q : ℕ} {Z G : Matrix (Fin s) (Fin s) ℝ}
    {U : ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hR : Matrix.rank Z ≤ R) (hRs : R ≤ s) (hdet : (Z + G).det ≠ 0)
    (hU : |(Z + G).det| ≤ U) :
    (2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R) ≤ U :=
  (pow_le_abs_det hZ hG hR hRs hdet).trans hU

/-- The same statement written with an integer exponent:
`det (Z + G) = K * 2^(q(s-R) - bR)` for some `K : ℤ`. -/
theorem det_eq_int_mul_zpow {s R b q : ℕ} {Z G : Matrix (Fin s) (Fin s) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hR : Matrix.rank Z ≤ R) (hRs : R ≤ s) :
    ∃ K : ℤ, (Z + G).det =
      (K : ℝ) * (2 : ℝ) ^ ((q : ℤ) * ((s : ℤ) - (R : ℤ)) - (b : ℤ) * (R : ℤ)) := by
  obtain ⟨K, hK⟩ := det_eq_int_mul_pow hZ hG hR hRs
  refine ⟨K, ?_⟩
  rw [hK]
  congr 1
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hexp : ((q : ℤ) * ((s : ℤ) - (R : ℤ)) - (b : ℤ) * (R : ℤ)) =
      (((q * (s - R) : ℕ) : ℤ)) + (-(((b * R : ℕ) : ℤ))) := by
    have h1 : ((s : ℤ) - (R : ℤ)) = ((s - R : ℕ) : ℤ) := by omega
    rw [h1]
    push_cast
    ring
  rw [hexp, zpow_add₀ h2, zpow_natCast, _root_.zpow_neg, zpow_natCast, div_eq_mul_inv]

end ATG.Divisibility
