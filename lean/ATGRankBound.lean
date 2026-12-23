import Mathlib

open Matrix
open scoped RealInnerProductSpace
open scoped Matrix.Norms.Frobenius

namespace ATG.RankBound

/-- Squared Frobenius norm of a real matrix. -/
noncomputable def frobSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j) ^ 2

lemma frobSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobSq A :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (A i j)))

lemma frobSq_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : frobSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hrows : ∀ i, ∑ j, (A i j) ^ 2 = 0 := by
      have hall :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (A i j)))).mp h
      intro i
      exact hall i (Finset.mem_univ i)
    funext i j
    have hcols :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => sq_nonneg (A i j))).mp (hrows i)
    exact (sq_eq_zero_iff).mp (hcols j (Finset.mem_univ j))
  · intro h
    rw [h]
    simp [frobSq]

lemma frobSq_one (r : ℕ) : frobSq (1 : Matrix (Fin r) (Fin r) ℝ) = r := by
  simp [frobSq, Matrix.one_apply]

lemma norm_eq_sqrt_frobSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ = Real.sqrt (frobSq A) := by
  rw [Matrix.frobenius_norm_def, frobSq, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

lemma sqrt_frobSq_add_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    Real.sqrt (frobSq (A + B)) ≤ Real.sqrt (frobSq A) + Real.sqrt (frobSq B) := by
  rw [← norm_eq_sqrt_frobSq, ← norm_eq_sqrt_frobSq, ← norm_eq_sqrt_frobSq]
  exact norm_add_le A B

lemma sqrt_frobSq_sub_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    Real.sqrt (frobSq (A - B)) ≤ Real.sqrt (frobSq A) + Real.sqrt (frobSq B) := by
  rw [← norm_eq_sqrt_frobSq, ← norm_eq_sqrt_frobSq, ← norm_eq_sqrt_frobSq]
  exact norm_sub_le A B

lemma frobSq_submatrix_le {m n r s : Type*} [Fintype m] [Fintype n]
    [Fintype r] [Fintype s] (A : Matrix m n ℝ) (row : r → m) (col : s → n)
    (hrow : Function.Injective row) (hcol : Function.Injective col) :
    frobSq (A.submatrix row col) ≤ frobSq A := by
  classical
  unfold frobSq
  calc
    (∑ i : r, ∑ j : s, (A.submatrix row col i j) ^ 2)
        = ∑ i : r, Finset.sum (Finset.univ.image col) (fun y => (A (row i) y) ^ 2) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hsum :
              Finset.sum (Finset.univ.image col) (fun y => (A (row i) y) ^ 2) =
                ∑ j : s, (A (row i) (col j)) ^ 2 := by
            simpa using (Finset.sum_image (s := (Finset.univ : Finset s)) (g := col)
              (f := fun y => (A (row i) y) ^ 2)
              (fun x _ y _ h => hcol h))
          simpa [Matrix.submatrix] using hsum.symm
    _ ≤ ∑ i : r, ∑ y : n, (A (row i) y) ^ 2 := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun y _ _ => sq_nonneg (A (row i) y))
    _ = Finset.sum (Finset.univ.image row) (fun x => ∑ y : n, (A x y) ^ 2) := by
          have hsum :
              Finset.sum (Finset.univ.image row) (fun x => ∑ y : n, (A x y) ^ 2) =
                ∑ i : r, ∑ y : n, (A (row i) y) ^ 2 := by
            simpa using (Finset.sum_image (s := (Finset.univ : Finset r)) (g := row)
              (f := fun x => ∑ y : n, (A x y) ^ 2)
              (fun x _ y _ h => hrow h))
          exact hsum.symm
    _ ≤ ∑ x : m, ∑ y : n, (A x y) ^ 2 := by
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun x _ _ => Finset.sum_nonneg (fun y _ => sq_nonneg (A x y)))

lemma frobSq_one_submatrix_le {r s : ℕ} (row col : Fin s → Fin r)
    (hcol : Function.Injective col) :
    frobSq ((1 : Matrix (Fin r) (Fin r) ℝ).submatrix row col) ≤ (s : ℝ) := by
  classical
  unfold frobSq
  calc
    (∑ i : Fin s, ∑ j : Fin s,
        ((1 : Matrix (Fin r) (Fin r) ℝ).submatrix row col i j) ^ 2)
        ≤ ∑ i : Fin s, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          by_cases h : ∃ j : Fin s, row i = col j
          · rcases h with ⟨j0, hj0⟩
            rw [Finset.sum_eq_single j0]
            · simp [Matrix.submatrix, Matrix.one_apply, hj0]
            · intro j _ hj
              have hne : row i ≠ col j := by
                intro h'
                have hc : col j0 = col j := hj0.symm.trans h'
                exact hj (hcol hc).symm
              simp [Matrix.submatrix, Matrix.one_apply, hne]
            · intro hj
              simp at hj
          · rw [Finset.sum_eq_zero]
            · norm_num
            · intro j _
              have hne : row i ≠ col j := fun h' => h ⟨j, h'⟩
              simp [Matrix.submatrix, Matrix.one_apply, hne]
    _ = (s : ℝ) := by simp

lemma toEuclideanLin_ofLp {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ)
    (x : EuclideanSpace ℝ (Fin r)) :
    (Matrix.toEuclideanLin B x).ofLp = B *ᵥ x.ofLp := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Kernel bound: `r - rank B ≤ ‖1 - B‖_F^2` for a real `r × r` matrix `B`. -/
theorem sub_rank_le_frobSq_one_sub {r : ℕ} (B : Matrix (Fin r) (Fin r) ℝ) :
    ((r - Matrix.rank B : ℕ) : ℝ) ≤ frobSq (1 - B) := by
  classical
  set E : Matrix (Fin r) (Fin r) ℝ := 1 - B with hE
  set T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    Matrix.toEuclideanLin B with hT
  set K : Submodule ℝ (EuclideanSpace ℝ (Fin r)) := LinearMap.ker T with hK
  have hkerdim : (Module.finrank ℝ K : ℕ) = r - Matrix.rank B := by
    have h := LinearMap.finrank_range_add_finrank_ker T
    have hTeq : T = Matrix.toLin (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin r) ℝ).toBasis B := by
      rw [hT, Matrix.toEuclideanLin_eq_toLin_orthonormal]
    have hrange : Module.finrank ℝ (LinearMap.range T) = Matrix.rank B := by
      rw [hTeq]
      exact (Matrix.rank_eq_finrank_range_toLin B
        (EuclideanSpace.basisFun (Fin r) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin r) ℝ).toBasis).symm
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := by
      simp
    rw [← hK, hrange, hdim] at h
    omega
  let bk : OrthonormalBasis (Fin (Module.finrank ℝ K)) ℝ K := stdOrthonormalBasis ℝ K
  let X : Matrix (Fin r) (Fin (Module.finrank ℝ K)) ℝ := fun i a =>
    ((bk a : K) : EuclideanSpace ℝ (Fin r)).ofLp i
  have hker : ∀ a, B *ᵥ ((bk a : K) : EuclideanSpace ℝ (Fin r)).ofLp = 0 := by
    intro a
    have hmem : ((bk a : K) : EuclideanSpace ℝ (Fin r)) ∈ K := (bk a).2
    have h0 : T ((bk a : K) : EuclideanSpace ℝ (Fin r)) = 0 := LinearMap.mem_ker.mp hmem
    have h1 := congrArg WithLp.ofLp h0
    rw [hT, toEuclideanLin_ofLp] at h1
    simpa using h1
  have hEX : E * X = X := by
    ext i a
    have h1 : E *ᵥ (fun j => X j a) = fun j => X j a := by
      funext j
      have h := congrFun (hker a) j
      simp only [hE, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      rw [h]
      simp
    have h2 := congrFun h1 i
    rw [Matrix.mul_apply]
    exact h2
  have hinner : ∀ a b : Fin (Module.finrank ℝ K),
      ∑ i : Fin r, X i a * X i b = if a = b then (1 : ℝ) else 0 := by
    intro a b
    have h := (orthonormal_iff_ite.mp bk.orthonormal) a b
    rw [← h]
    simp only [Submodule.coe_inner]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, X]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hXX : Xᵀ * X = 1 := by
    ext a b
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.one_apply]
    exact hinner a b
  set P : Matrix (Fin r) (Fin r) ℝ := X * Xᵀ with hP
  have hPsymm : Pᵀ = P := by
    simp only [hP, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPP : P * P = P := by
    calc P * P = X * (Xᵀ * X) * Xᵀ := by
          simp only [hP, Matrix.mul_assoc]
      _ = P := by rw [hXX, Matrix.mul_one]
  have hfrobP : frobSq P = (Module.finrank ℝ K : ℝ) := by
    have hstep : frobSq P = (P * P).trace := by
      unfold frobSq Matrix.trace
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have hij : P j i = P i j := by
        have h := congrFun (congrFun hPsymm i) j
        simpa [Matrix.transpose_apply] using h
      rw [hij]; ring
    rw [hstep, hPP]
    have htr : (X * Xᵀ).trace = (Xᵀ * X).trace := Matrix.trace_mul_comm X Xᵀ
    rw [hP, htr, hXX, Matrix.trace_one, Fintype.card_fin]
  have htrEP : (E * P).trace = (Module.finrank ℝ K : ℝ) := by
    have h1 : Xᵀ * E * X = Xᵀ * X := by rw [Matrix.mul_assoc, hEX]
    have h2 : (Xᵀ * X).trace = (E * P).trace := by
      calc (Xᵀ * X).trace = (Xᵀ * E * X).trace := by rw [h1]
        _ = ((Xᵀ * E) * X).trace := by rw [Matrix.mul_assoc]
        _ = (X * (Xᵀ * E)).trace := Matrix.trace_mul_comm _ _
        _ = ((X * Xᵀ) * E).trace := by rw [← Matrix.mul_assoc]
        _ = (E * (X * Xᵀ)).trace := Matrix.trace_mul_comm _ _
        _ = (E * P).trace := by rw [hP]
    have h3 : (Xᵀ * X).trace = (Module.finrank ℝ K : ℝ) := by
      rw [hXX, Matrix.trace_one, Fintype.card_fin]
    exact h2.symm.trans h3
  have hsum1 : ∑ p : Fin r × Fin r, E p.1 p.2 * P p.2 p.1 = (E * P).trace := by
    rw [Fintype.sum_prod_type, Matrix.trace]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_apply]
  have hsum2 : ∑ p : Fin r × Fin r, P p.2 p.1 ^ 2 = frobSq P := by
    rw [Fintype.sum_prod_type]
    unfold frobSq
    rw [Finset.sum_comm]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r × Fin r))
    (fun p => E p.1 p.2) (fun p => P p.2 p.1)
  have hcs' : ((Module.finrank ℝ K : ℝ)) ^ 2 ≤ frobSq E * (Module.finrank ℝ K : ℝ) := by
    rw [hsum1, htrEP, hsum2, hfrobP, Fintype.sum_prod_type] at hcs
    exact hcs
  have hk_le : (Module.finrank ℝ K : ℝ) ≤ frobSq E := by
    by_cases hk0 : (Module.finrank ℝ K : ℝ) = 0
    · rw [hk0]; exact frobSq_nonneg E
    · have hkpos : 0 < (Module.finrank ℝ K : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hk0)
      have h := hcs'
      have h' : (Module.finrank ℝ K : ℝ) * (Module.finrank ℝ K : ℝ) ≤ frobSq E * (Module.finrank ℝ K : ℝ) := by
        simpa [pow_two] using h
      exact le_of_mul_le_mul_right h' hkpos
  have : ((r - Matrix.rank B : ℕ) : ℝ) = (Module.finrank ℝ K : ℝ) := by rw [hkerdim]
  rw [this]
  exact hk_le

/-! ## The zero-high-error case `G = 0` of Theorem 2.1 for `Y = I_r` -/

/-- ATG Theorem 2.1 (p.6) in the special case where the flattening of `Y` is the
identity matrix `I_r` and the divisible error vanishes (`G = 0`).
The proof in fact gives `rank Z ≥ (1-ε^2) r`; the displayed statement below is a
stronger variant of the paper's bound (which has the same numerator with
`(1-ε^2) r` multiplying the whole difference `q - log(...)`). -/
theorem rank_bound_no_high_error {r b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z : Matrix (Fin r) (Fin r) ℝ}
    (hE : Real.sqrt (frobSq (1 - Z)) ≤ ε * Real.sqrt r) :
    ((1 - ε ^ 2) * (r : ℝ) * (q : ℝ) -
        Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) / ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have h1ε : 0 < 1 - ε ^ 2 := by nlinarith
  have hsqrtpos : 0 < Real.sqrt (1 - ε ^ 2) := Real.sqrt_pos.mpr h1ε
  have hs : Real.sqrt (frobSq (1 - Z)) ^ 2 ≤ (ε * Real.sqrt r) ^ 2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hE 2
  rw [Real.sq_sqrt (frobSq_nonneg _), mul_pow, Real.sq_sqrt hr0] at hs
  have hrk : Matrix.rank Z ≤ r := by simpa using Matrix.rank_le_card_width Z
  have hcast : ((r - Matrix.rank Z : ℕ) : ℝ) = (r : ℝ) - (Matrix.rank Z : ℝ) := by
    rw [Nat.cast_sub hrk]
  have hrank : (1 - ε ^ 2) * (r : ℝ) ≤ (Matrix.rank Z : ℝ) := by
    have h := sub_rank_le_frobSq_one_sub Z
    rw [hcast] at h
    nlinarith
  have hL : 0 ≤ Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2 := by
    apply div_nonneg _ (le_of_lt (Real.log_pos (by norm_num)))
    apply Real.log_nonneg
    have hnon : 0 ≤ ε / Real.sqrt (1 - ε ^ 2) := div_nonneg hε0 (le_of_lt hsqrtpos)
    linarith
  have hden : 0 < (q : ℝ) + (b : ℝ) := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    linarith
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hnum : (1 - ε ^ 2) * (r : ℝ) * (q : ℝ) -
      Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2 ≤
      (1 - ε ^ 2) * (r : ℝ) * ((q : ℝ) + (b : ℝ)) := by
    have hle : (1 - ε ^ 2) * (r : ℝ) * (q : ℝ) ≤
        (1 - ε ^ 2) * (r : ℝ) * ((q : ℝ) + (b : ℝ)) := by
      have : (0 : ℝ) ≤ (1 - ε ^ 2) * (r : ℝ) := mul_nonneg (le_of_lt h1ε) hr0
      nlinarith
    linarith
  calc ((1 - ε ^ 2) * (r : ℝ) * (q : ℝ) -
          Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) / ((q : ℝ) + (b : ℝ))
      ≤ (1 - ε ^ 2) * (r : ℝ) := by
        rw [div_le_iff₀ hden]
        exact hnum
    _ ≤ (Matrix.rank Z : ℝ) := hrank

/-! ## Determinant versus Frobenius norm (Hadamard-type bound via AM-GM) -/

private lemma sqrt_pow_nat {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, Real.sqrt (x ^ n) = Real.sqrt x ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), sqrt_pow_nat hx n, pow_succ]

/-- For a real `s × s` matrix: `|det A| ≤ (‖A‖_F / √s)^s`. This is the upper bound
used in the proof of ATG Theorem 2.1 ("product of singular values bounded by the
s-th power of the root mean square"). -/
theorem abs_det_le_frob {s : ℕ} (hs : 0 < s) (A : Matrix (Fin s) (Fin s) ℝ) :
    |A.det| ≤ (Real.sqrt (frobSq A) / Real.sqrt (s : ℝ)) ^ s := by
  classical
  set G : Matrix (Fin s) (Fin s) ℝ := Aᵀ * A with hGdef
  have hG : G.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self A
    have hEq : Aᴴ * A = G := by
      rw [hGdef]
      ext i j
      simp [Matrix.mul_apply]
    rwa [hEq] at h
  have hHerm : G.IsHermitian := hG.isHermitian
  have hsRpos : 0 < (s : ℝ) := by exact_mod_cast hs
  have hsRne : (s : ℝ) ≠ 0 := ne_of_gt hsRpos
  have hdet : G.det = A.det ^ 2 := by
    rw [hGdef, Matrix.det_mul, Matrix.det_transpose]; ring
  have htrace : G.trace = frobSq A := by
    rw [hGdef, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, frobSq]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have heig : ∀ i, 0 ≤ hHerm.eigenvalues i := fun i => hG.eigenvalues_nonneg i
  have hprod_nonneg : 0 ≤ ∏ i : Fin s, hHerm.eigenvalues i :=
    Finset.prod_nonneg (fun i _ => heig i)
  have hsum_eig : ∑ i : Fin s, hHerm.eigenvalues i = frobSq A := by
    rw [← htrace]; exact hHerm.trace_eq_sum_eigenvalues.symm
  have hdetprod : A.det ^ 2 = ∏ i : Fin s, hHerm.eigenvalues i := by
    rw [← hdet, hHerm.det_eq_prod_eigenvalues]
    exact Finset.prod_congr rfl (fun i _ => by simp)
  have hamgm : (∏ i : Fin s, hHerm.eigenvalues i) ≤ (frobSq A / (s : ℝ)) ^ s := by
    have h := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin s))
      (fun _ => (1 : ℝ)) (fun i => hHerm.eigenvalues i)
      (fun i _ => by norm_num) (by simpa using hsRpos) (fun i _ => heig i)
    simp only [one_mul, Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    have h' : ((∏ i : Fin s, hHerm.eigenvalues i) ^ ((s : ℝ)⁻¹)) ^ (s : ℝ) ≤
        ((∑ i : Fin s, hHerm.eigenvalues i) / (s : ℝ)) ^ (s : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hprod_nonneg _) h (le_of_lt hsRpos)
    have hleft : ((∏ i : Fin s, hHerm.eigenvalues i) ^ ((s : ℝ)⁻¹)) ^ (s : ℝ) =
        ∏ i : Fin s, hHerm.eigenvalues i := by
      rw [← Real.rpow_mul hprod_nonneg, inv_mul_cancel₀ hsRne, Real.rpow_one]
    have hright : ((∑ i : Fin s, hHerm.eigenvalues i) / (s : ℝ)) ^ (s : ℝ) =
        ((∑ i : Fin s, hHerm.eigenvalues i) / (s : ℝ)) ^ s := Real.rpow_natCast _ _
    rw [hleft, hright, hsum_eig] at h'
    exact h'
  have hsq : A.det ^ 2 ≤ (frobSq A / (s : ℝ)) ^ s := by
    rw [hdetprod]; exact hamgm
  have hfrob_nonneg : 0 ≤ frobSq A := frobSq_nonneg A
  have hq_nonneg : 0 ≤ frobSq A / (s : ℝ) := div_nonneg hfrob_nonneg (le_of_lt hsRpos)
  have hsqrt : |A.det| ≤ Real.sqrt ((frobSq A / (s : ℝ)) ^ s) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  have hsqrt_eq : Real.sqrt ((frobSq A / (s : ℝ)) ^ s) =
      (Real.sqrt (frobSq A) / Real.sqrt (s : ℝ)) ^ s := by
    rw [sqrt_pow_nat hq_nonneg, Real.sqrt_div hfrob_nonneg]
  rwa [hsqrt_eq] at hsqrt

/-- Minor upper bound for `I_r - E`: if the full Frobenius error is at most
`eps * sqrt r`, an `s x s` minor of `I - E` has determinant bounded by
`(1 + eps * sqrt r / sqrt s)^s`. -/
theorem abs_det_one_sub_le {r s : ℕ} (hs : 0 < s)
    (row col : Fin s → Fin r)
    (hrow : Function.Injective row) (hcol : Function.Injective col)
    {E : Matrix (Fin r) (Fin r) ℝ} {eps : ℝ}
    (hE : Real.sqrt (frobSq E) ≤ eps * Real.sqrt (r : ℝ)) :
    |((1 - E).submatrix row col).det| ≤
      (1 + eps * Real.sqrt (r : ℝ) / Real.sqrt (s : ℝ)) ^ s := by
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hspos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs0
  have hIdSub :
      Real.sqrt (frobSq ((1 : Matrix (Fin r) (Fin r) ℝ).submatrix row col)) ≤
        Real.sqrt (s : ℝ) :=
    Real.sqrt_le_sqrt (frobSq_one_submatrix_le row col hcol)
  have hESub :
      Real.sqrt (frobSq (E.submatrix row col)) ≤ Real.sqrt (frobSq E) :=
    Real.sqrt_le_sqrt (frobSq_submatrix_le E row col hrow hcol)
  have hsub :
      (1 - E).submatrix row col =
        (1 : Matrix (Fin r) (Fin r) ℝ).submatrix row col - E.submatrix row col := by
    ext i j
    simp [Matrix.submatrix]
  have hsum :
      Real.sqrt (frobSq ((1 - E).submatrix row col)) ≤
        Real.sqrt (s : ℝ) + eps * Real.sqrt (r : ℝ) := by
    rw [hsub]
    calc
      Real.sqrt (frobSq ((1 : Matrix (Fin r) (Fin r) ℝ).submatrix row col -
          E.submatrix row col))
          ≤ Real.sqrt (frobSq ((1 : Matrix (Fin r) (Fin r) ℝ).submatrix row col)) +
              Real.sqrt (frobSq (E.submatrix row col)) :=
            sqrt_frobSq_sub_le _ _
      _ ≤ Real.sqrt (s : ℝ) + Real.sqrt (frobSq E) := by
            linarith
      _ ≤ Real.sqrt (s : ℝ) + eps * Real.sqrt (r : ℝ) := by
            linarith
  have hdet := abs_det_le_frob hs ((1 - E).submatrix row col)
  let q : ℝ := Real.sqrt (frobSq ((1 - E).submatrix row col)) / Real.sqrt (s : ℝ)
  have hq0 : 0 ≤ q := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hspos)
  have hqle : q ≤ 1 + eps * Real.sqrt (r : ℝ) / Real.sqrt (s : ℝ) := by
    have hmul :
        (1 + eps * Real.sqrt (r : ℝ) / Real.sqrt (s : ℝ)) * Real.sqrt (s : ℝ) =
          Real.sqrt (s : ℝ) + eps * Real.sqrt (r : ℝ) := by
      field_simp [ne_of_gt hspos]
    rw [show q = Real.sqrt (frobSq ((1 - E).submatrix row col)) / Real.sqrt (s : ℝ) from rfl]
    rw [div_le_iff₀ hspos, hmul]
    exact hsum
  have hpow := pow_le_pow_left₀ hq0 hqle s
  simpa [q] using hdet.trans hpow

/-- Convert a lower bound on a dyadic/divided determinant into the corresponding
rank lower bound after taking base-two logarithms. -/
lemma rank_lower_of_pow_le {s R b q : ℕ} {C : ℝ}
    (hs : 0 < s) (hRs : R ≤ s)
    (hden : 0 < (q : ℝ) + (b : ℝ))
    (hle : (2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R) ≤ C ^ s) :
    (s : ℝ) * ((q : ℝ) - Real.log C / Real.log 2) / ((q : ℝ) + (b : ℝ)) ≤
      (R : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_pow, Real.log_pow] at hlog
  have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt hlog2
  rw [div_le_iff₀ hden]
  have hlog' :
      (q : ℝ) * ((s : ℝ) - (R : ℝ)) * Real.log 2 -
          (b : ℝ) * (R : ℝ) * Real.log 2 ≤ (s : ℝ) * Real.log C := by
    simpa [Nat.cast_mul, Nat.cast_sub hRs] using hlog
  have hlog'' : (s : ℝ) * ((q : ℝ) * Real.log 2 - Real.log C) ≤
      (R : ℝ) * (((q : ℝ) + (b : ℝ)) * Real.log 2) := by
    nlinarith
  have hdiv : (s : ℝ) * ((q : ℝ) * Real.log 2 - Real.log C) / Real.log 2 ≤
      (R : ℝ) * ((q : ℝ) + (b : ℝ)) := by
    rw [div_le_iff₀ hlog2]
    nlinarith
  have hleft : (s : ℝ) * ((q : ℝ) - Real.log C / Real.log 2) / ((q : ℝ) + (b : ℝ)) *
      ((q : ℝ) + (b : ℝ)) =
      (s : ℝ) * ((q : ℝ) - Real.log C / Real.log 2) := by
    field_simp [ne_of_gt hden]
  have hgoal : (s : ℝ) * ((q : ℝ) - Real.log C / Real.log 2) =
      (s : ℝ) * ((q : ℝ) * Real.log 2 - Real.log C) / Real.log 2 := by
    field_simp [hlog2ne]
  rw [hgoal]
  exact hdiv

/-- Combine a divisor lower bound and an upper bound for the same determinant
with the logarithmic rank conversion. -/
lemma rank_lower_of_det_bounds {s R b q : ℕ} {C D : ℝ}
    (hs : 0 < s) (hRs : R ≤ s) (hden : 0 < (q : ℝ) + (b : ℝ))
    (hLower : (2 : ℝ) ^ (q * (s - R)) / (2 : ℝ) ^ (b * R) ≤ |D|)
    (hUpper : |D| ≤ C ^ s) :
    (s : ℝ) * ((q : ℝ) - Real.log C / Real.log 2) / ((q : ℝ) + (b : ℝ)) ≤
      (R : ℝ) :=
  rank_lower_of_pow_le hs hRs hden (hLower.trans hUpper)

/-! ## Existence of a nonzero `s × s` minor when `rank B = s` -/

private lemma exists_columns_li {m n s : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hs : Matrix.rank A = s) :
    ∃ c : Fin s → Fin n, Function.Injective c ∧ LinearIndependent ℝ (A.col ∘ c) := by
  classical
  obtain ⟨κ, a, ha_inj, hspan, hli⟩ := exists_linearIndependent' ℝ A.col
  let _ : Fintype κ := Fintype.ofInjective a ha_inj
  have hcard : Fintype.card κ = A.rank := by
    have h := linearIndependent_iff_card_eq_finrank_span.mp hli
    simp only [Set.finrank] at h
    rw [hspan] at h
    rw [h]
    exact (Matrix.rank_eq_finrank_span_cols A).symm
  let e : κ ≃ Fin s := Fintype.equivFinOfCardEq (hcard.trans hs)
  refine ⟨fun i => a (e.symm i), ?_, ?_⟩
  · intro i j hij
    exact e.symm.injective (ha_inj hij)
  · have h := hli.comp e.symm e.symm.injective
    simpa [Function.comp_def] using h

/-- Every real matrix of rank `s` has an `s × s` submatrix with nonzero determinant. -/
theorem exists_submatrix_det_ne_zero {r s : ℕ} (B : Matrix (Fin r) (Fin r) ℝ)
    (hBrank : Matrix.rank B = s) :
    ∃ (row col : Fin s → Fin r), Function.Injective row ∧ Function.Injective col ∧
      (B.submatrix row col).det ≠ 0 := by
  classical
  obtain ⟨col, hcol_inj, hcol_li⟩ := exists_columns_li B hBrank
  let C : Matrix (Fin r) (Fin s) ℝ := B.submatrix id col
  have hCcol : C.col = B.col ∘ col := by
    funext a i
    rfl
  have hC_li : LinearIndependent ℝ C.col := by rw [hCcol]; exact hcol_li
  have hCrank : Matrix.rank C = s := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have h := linearIndependent_iff_card_eq_finrank_span.mp hC_li
    simp only [Fintype.card_fin] at h
    simp only [Set.finrank] at h
    exact h.symm
  have hCTrank : Matrix.rank Cᵀ = s := by rw [Matrix.rank_transpose, hCrank]
  obtain ⟨row, hrow_inj, hrow_li⟩ := exists_columns_li Cᵀ hCTrank
  refine ⟨row, col, hrow_inj, hcol_inj, ?_⟩
  have hDrow : (B.submatrix row col).row = (Cᵀ).col ∘ row := by
    funext i j
    change B (row i) (col j) = C (row i) j
    rfl
  have hDli : LinearIndependent ℝ (B.submatrix row col).row := by
    rw [hDrow]; exact hrow_li
  exact (Matrix.linearIndependent_row_iff.trans Matrix.nonsingular_iff_det_ne_zero).mp hDli

/-! ## Multilinear expansion of the determinant over row subsets -/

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

end ATG.RankBound
