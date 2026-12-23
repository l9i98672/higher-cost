import Mathlib
import ATGAssembly

/-!
# General-`Y` reduction for ATG Theorem 2.1 (p.6)

This library contains:

* the block flattening `J_{m1×m2} ⊗ I_r`, its rank and Frobenius norm;
* the averaging/pigeonhole step producing a small identity block;
* the reduction of the block-type flattening to
  `ATG.Assembly.rank_bound_identity`;
* the complete two-site shared-index product case (`rank_bound_twoSite`);
* an embedding interface for deleting zero rows and columns.

The reduction for arbitrary cuts with more than two sites is still open; see
`atg-team/general-y-attempt.md`.
-/

open Matrix
open scoped RealInnerProductSpace

namespace ATG.GeneralY

open ATG.RankBound
open ATG.Assembly

/-! ## 1. The block flattening `J_{m1×m2} ⊗ I_r` -/

/-- The block flattening matrix `J_{m1×m2} ⊗ I_r`: rows are `(a, i)`, columns are
`(b, j)`, and the entry is `1` iff the crossing coordinates `i` and `j` agree. -/
def jBlock (m1 m2 r : ℕ) : Matrix (Fin m1 × Fin r) (Fin m2 × Fin r) ℝ :=
  fun x y => if x.2 = y.2 then (1 : ℝ) else 0

@[simp] lemma jBlock_apply (m1 m2 r : ℕ) (x : Fin m1 × Fin r) (y : Fin m2 × Fin r) :
    jBlock m1 m2 r x y = if x.2 = y.2 then (1 : ℝ) else 0 := rfl

/-- The `(a,b)` identity block of a matrix with the block-flattening shape. -/
def blockOf {m1 m2 r : ℕ} {α : Type*}
    (A : Matrix (Fin m1 × Fin r) (Fin m2 × Fin r) α) (a : Fin m1) (b : Fin m2) :
    Matrix (Fin r) (Fin r) α :=
  fun i j => A (a, i) (b, j)

@[simp] lemma blockOf_jBlock (m1 m2 r : ℕ) (a : Fin m1) (b : Fin m2) :
    blockOf (jBlock m1 m2 r) a b = 1 := by
  ext i j
  simp [blockOf, jBlock, Matrix.one_apply]

lemma blockOf_sub {m1 m2 r : ℕ} (A B : Matrix (Fin m1 × Fin r) (Fin m2 × Fin r) ℝ)
    (a : Fin m1) (b : Fin m2) :
    blockOf (A - B) a b = blockOf A a b - blockOf B a b := rfl

lemma frobSq_eq_sum_blockSq {m1 m2 r : ℕ}
    (E : Matrix (Fin m1 × Fin r) (Fin m2 × Fin r) ℝ) :
    frobSq E = ∑ a : Fin m1, ∑ b : Fin m2, frobSq (blockOf E a b) := by
  have hR : (∑ a : Fin m1, ∑ b : Fin m2, frobSq (blockOf E a b))
      = ∑ a : Fin m1, ∑ b : Fin m2, ∑ i : Fin r, ∑ j : Fin r, (E (a, i) (b, j)) ^ 2 := rfl
  rw [hR]
  unfold frobSq
  calc (∑ x : Fin m1 × Fin r, ∑ y : Fin m2 × Fin r, (E x y) ^ 2)
      = ∑ a : Fin m1, ∑ i : Fin r, ∑ y : Fin m2 × Fin r, (E (a, i) y) ^ 2 :=
          Fintype.sum_prod_type (fun x : Fin m1 × Fin r => ∑ y : Fin m2 × Fin r, (E x y) ^ 2)
    _ = ∑ a : Fin m1, ∑ i : Fin r, ∑ b : Fin m2, ∑ j : Fin r, (E (a, i) (b, j)) ^ 2 := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun i _ => ?_))
          exact Fintype.sum_prod_type (fun y : Fin m2 × Fin r => (E (a, i) y) ^ 2)
    _ = ∑ a : Fin m1, ∑ b : Fin m2, ∑ i : Fin r, ∑ j : Fin r, (E (a, i) (b, j)) ^ 2 := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          exact Finset.sum_comm

lemma frobSq_jBlock (m1 m2 r : ℕ) :
    frobSq (jBlock m1 m2 r) = ((r * (m1 * m2) : ℕ) : ℝ) := by
  rw [frobSq_eq_sum_blockSq]
  simp only [blockOf_jBlock, frobSq_one]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- Rank of the block flattening `J ⊗ I_r` is `r` (for nonempty block index sets). -/
lemma rank_jBlock {m1 m2 r : ℕ} (hm1 : 0 < m1) (hm2 : 0 < m2) :
    Matrix.rank (jBlock m1 m2 r) = r := by
  let U : Matrix (Fin m1 × Fin r) (Fin r) ℝ := fun x k => if x.2 = k then 1 else 0
  let V : Matrix (Fin r) (Fin m2 × Fin r) ℝ := fun k y => if k = y.2 then 1 else 0
  have hUV : U * V = jBlock m1 m2 r := by
    ext x y
    rcases x with ⟨a, i⟩
    rcases y with ⟨b, j⟩
    change (∑ k : Fin r, (if i = k then (1 : ℝ) else 0) * (if k = j then 1 else 0)) =
      (if i = j then (1 : ℝ) else 0)
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro h; simp at h
    · rw [Finset.sum_eq_zero]
      · simp [hij]
      · intro k _
        by_cases hik : i = k
        · subst hik; simp [hij]
        · simp [hik]
  have hU : U.rank = r := by
    apply le_antisymm
    · simpa using Matrix.rank_le_card_width U
    · let r0 : Fin r → Fin m1 × Fin r := fun i => (⟨0, hm1⟩, i)
      have hsub : U.submatrix r0 id = 1 := by
        ext i j
        simp [Matrix.submatrix, U, r0, Matrix.one_apply]
      have hle := Matrix.rank_submatrix_le U r0 id
      rw [hsub, Matrix.rank_one] at hle
      simpa using hle
  have hV : V.rank = r := by
    apply le_antisymm
    · simpa using Matrix.rank_le_card_height V
    · let c0 : Fin r → Fin m2 × Fin r := fun j => (⟨0, hm2⟩, j)
      have hsub : V.submatrix id c0 = 1 := by
        ext i j
        simp [Matrix.submatrix, V, c0, Matrix.one_apply]
      have hle := Matrix.rank_submatrix_le V id c0
      rw [hsub, Matrix.rank_one] at hle
      simpa using hle
  rw [← hUV]
  apply le_antisymm
  · simpa [hU] using Matrix.rank_mul_le_left U V
  · have hge := Matrix.rank_mul_ge U V
    simpa [hU, hV, Fintype.card_fin] using hge

/-! ## 2. Averaging over the identity blocks -/

/-- Averaging/pigeonhole: if the squared Frobenius norm of `E` is at most
`ε² · r · (m1·m2)`, then some `(a,b)` identity block has squared Frobenius norm
at most `ε² · r`. -/
theorem exists_small_block {m1 m2 r : ℕ} (hm1 : 0 < m1) (hm2 : 0 < m2) {ε : ℝ}
    {E : Matrix (Fin m1 × Fin r) (Fin m2 × Fin r) ℝ}
    (hE : frobSq E ≤ ε ^ 2 * ((r * (m1 * m2) : ℕ) : ℝ)) :
    ∃ a : Fin m1, ∃ b : Fin m2, frobSq (blockOf E a b) ≤ ε ^ 2 * (r : ℝ) := by
  by_contra h
  push Not at h
  have hne : (Finset.univ : Finset (Fin m1 × Fin m2)).Nonempty :=
    ⟨(⟨0, hm1⟩, ⟨0, hm2⟩), Finset.mem_univ _⟩
  have hlt : ∑ x : Fin m1 × Fin m2, (ε ^ 2 * (r : ℝ)) <
      ∑ x : Fin m1 × Fin m2, frobSq (blockOf E x.1 x.2) := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro x _
    exact h x.1 x.2
  have hsum : ∑ x : Fin m1 × Fin m2, frobSq (blockOf E x.1 x.2) = frobSq E := by
    rw [Fintype.sum_prod_type]
    exact (frobSq_eq_sum_blockSq E).symm
  rw [hsum] at hlt
  have hcard : ∑ _x : Fin m1 × Fin m2, (ε ^ 2 * (r : ℝ)) =
      ε ^ 2 * ((r * (m1 * m2) : ℕ) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hcard] at hlt
  exact not_lt_of_ge hE hlt

/-! ## 3. Reduction of the block flattening to `rank_bound_identity` -/

/-- **Theorem 2.1 for a `J_{m1×m2} ⊗ I_r` block flattening** (general `m1, m2`,
general `G`).  This is the end of the reduction: once the flattening of `Y`,
after deleting zero rows/columns, is `J ⊗ I_r`, the rank bound follows from
the averaging lemma plus `ATG.Assembly.rank_bound_identity`. -/
theorem rank_bound_of_jBlock {m1 m2 r b q : ℕ} (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (Fin m1 × Fin r) (Fin m2 × Fin r) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (jBlock m1 m2 r - (Z + G))) ≤
      ε * Real.sqrt (frobSq (jBlock m1 m2 r))) :
    (1 - ε ^ 2) * (r : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  have hE2 : frobSq (jBlock m1 m2 r - (Z + G)) ≤ ε ^ 2 * ((r * (m1 * m2) : ℕ) : ℝ) := by
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hE 2
    rw [Real.sq_sqrt (frobSq_nonneg _), mul_pow, Real.sq_sqrt (frobSq_nonneg _),
      frobSq_jBlock] at hpow
    exact hpow
  obtain ⟨a, b0, hsmall⟩ := exists_small_block hm1 hm2 hE2
  let row : Fin r → Fin m1 × Fin r := fun i => (a, i)
  let col : Fin r → Fin m2 × Fin r := fun j => (b0, j)
  let Z₀ : Matrix (Fin r) (Fin r) ℝ := Z.submatrix row col
  let G₀ : Matrix (Fin r) (Fin r) ℝ := G.submatrix row col
  have hZ₀ : ∀ i j, ∃ k : ℤ, Z₀ i j = (k : ℝ) / (2 : ℝ) ^ b := fun i j => hZ (row i) (col j)
  have hG₀ : ∀ i j, ∃ k : ℤ, G₀ i j = (k : ℝ) * (2 : ℝ) ^ q := fun i j => hG (row i) (col j)
  have hmat : (1 : Matrix (Fin r) (Fin r) ℝ) - (Z₀ + G₀) =
      blockOf (jBlock m1 m2 r - (Z + G)) a b0 := by
    ext i j
    simp [Z₀, G₀, row, col, blockOf, jBlock, Matrix.submatrix, Matrix.one_apply]
  have hE₀ : Real.sqrt (frobSq (1 - (Z₀ + G₀))) ≤ ε * Real.sqrt (r : ℝ) := by
    rw [hmat]
    calc Real.sqrt (frobSq (blockOf (jBlock m1 m2 r - (Z + G)) a b0))
        ≤ Real.sqrt (ε ^ 2 * (r : ℝ)) := Real.sqrt_le_sqrt hsmall
      _ = ε * Real.sqrt (r : ℝ) := by
            rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε0]
  have hmain := rank_bound_identity (r := r) (b := b) (q := q) hq hε0 hε1 hZ₀ hG₀ hE₀
  have hsub : Matrix.rank Z₀ ≤ Matrix.rank Z := Matrix.rank_submatrix_le Z row col
  have hsubR : (Matrix.rank Z₀ : ℝ) ≤ (Matrix.rank Z : ℝ) := by exact_mod_cast hsub
  exact hmain.trans hsubR

/-! ## 4. Arbitrary finite block index types and reindexing transport -/

/-- The block flattening `J_{A×B} ⊗ I_C` on arbitrary finite index types. -/
def blockMatrix (A B C : Type*) [Fintype A] [Fintype B] [Fintype C] [DecidableEq C] :
    Matrix (A × C) (B × C) ℝ :=
  fun x y => if x.2 = y.2 then (1 : ℝ) else 0

lemma frobSq_reindex {m m' n n' : Type*} [Fintype m] [Fintype m'] [Fintype n] [Fintype n']
    (e₁ : m ≃ m') (e₂ : n ≃ n') (A : Matrix m n ℝ) :
    frobSq ((Matrix.reindex e₁ e₂) A) = frobSq A := by
  unfold frobSq
  rw [Matrix.reindex_apply]
  simp only [Matrix.submatrix_apply]
  calc (∑ i : m', ∑ j : n', (A (e₁.symm i) (e₂.symm j)) ^ 2)
      = ∑ i : m, ∑ j : n', (A i (e₂.symm j)) ^ 2 :=
        Equiv.sum_comp e₁.symm (fun i : m => ∑ j : n', (A i (e₂.symm j)) ^ 2)
    _ = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact Equiv.sum_comp e₂.symm (fun j : n => (A i j) ^ 2)

lemma reindex_blockMatrix {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    (eA : A ≃ Fin (Fintype.card A)) (eB : B ≃ Fin (Fintype.card B))
    (eC : C ≃ Fin (Fintype.card C)) :
    Matrix.reindex (eA.prodCongr eC) (eB.prodCongr eC) (blockMatrix A B C) =
      jBlock (Fintype.card A) (Fintype.card B) (Fintype.card C) := by
  ext i j
  have h1 : (eA.prodCongr eC).symm i = (eA.symm i.1, eC.symm i.2) := rfl
  have h2 : (eB.prodCongr eC).symm j = (eB.symm j.1, eC.symm j.2) := rfl
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2]
  by_cases h : i.2 = j.2
  · simp [blockMatrix, jBlock, h]
  · simp [blockMatrix, jBlock, h]

lemma frobSq_blockMatrix {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C] :
    frobSq (blockMatrix A B C) =
      ((Fintype.card C * (Fintype.card A * Fintype.card B) : ℕ) : ℝ) := by
  classical
  let mA := Fintype.card A
  let mB := Fintype.card B
  let rC := Fintype.card C
  let eA : A ≃ Fin mA := Fintype.equivFin A
  let eB : B ≃ Fin mB := Fintype.equivFin B
  let eC : C ≃ Fin rC := Fintype.equivFin C
  have h := frobSq_reindex (eA.prodCongr eC) (eB.prodCongr eC) (blockMatrix A B C)
  have hY := reindex_blockMatrix eA eB eC
  rw [hY, frobSq_jBlock] at h
  simpa [mA, mB, rC, eA, eB, eC] using h.symm

lemma rank_blockMatrix {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    [Nonempty A] [Nonempty B] :
    Matrix.rank (blockMatrix A B C) = Fintype.card C := by
  classical
  let mA := Fintype.card A
  let mB := Fintype.card B
  let rC := Fintype.card C
  let eA : A ≃ Fin mA := Fintype.equivFin A
  let eB : B ≃ Fin mB := Fintype.equivFin B
  let eC : C ≃ Fin rC := Fintype.equivFin C
  have h := Matrix.rank_reindex (eA.prodCongr eC) (eB.prodCongr eC) (blockMatrix A B C)
  rw [reindex_blockMatrix eA eB eC] at h
  have hmA : 0 < mA := by simpa [mA] using Fintype.card_pos_iff.mpr ‹Nonempty A›
  have hmB : 0 < mB := by simpa [mB] using Fintype.card_pos_iff.mpr ‹Nonempty B›
  rw [rank_jBlock hmA hmB] at h
  simpa [rC] using h.symm

/-- **Theorem 2.1 for a general `J ⊗ I_C` block flattening** over arbitrary finite
index types `A, B, C`: if `Z, G` have the block-flattening shape and `Y = J ⊗ I_C`,
`‖Y - (Z+G)‖_F ≤ ε ‖Y‖_F`, then `rank Z ≥ (1-ε²)|C| (q - log₂(1+ε/√(1-ε²)))/(q+b)`. -/
theorem rank_bound_of_blockMatrix {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq C] [Nonempty A] [Nonempty B] {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (A × C) (B × C) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (blockMatrix A B C - (Z + G))) ≤
      ε * Real.sqrt (frobSq (blockMatrix A B C))) :
    (1 - ε ^ 2) * (Fintype.card C : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  classical
  let mA := Fintype.card A
  let mB := Fintype.card B
  let rC := Fintype.card C
  let eA : A ≃ Fin mA := Fintype.equivFin A
  let eB : B ≃ Fin mB := Fintype.equivFin B
  let eC : C ≃ Fin rC := Fintype.equivFin C
  let eRow : A × C ≃ Fin mA × Fin rC := eA.prodCongr eC
  let eCol : B × C ≃ Fin mB × Fin rC := eB.prodCongr eC
  let Z' : Matrix (Fin mA × Fin rC) (Fin mB × Fin rC) ℝ := Matrix.reindex eRow eCol Z
  let G' : Matrix (Fin mA × Fin rC) (Fin mB × Fin rC) ℝ := Matrix.reindex eRow eCol G
  have hZ' : ∀ i j, ∃ k : ℤ, Z' i j = (k : ℝ) / (2 : ℝ) ^ b := by
    intro i j
    have h := hZ (eRow.symm i) (eCol.symm j)
    simpa [Z', Matrix.reindex_apply, Matrix.submatrix_apply] using h
  have hG' : ∀ i j, ∃ k : ℤ, G' i j = (k : ℝ) * (2 : ℝ) ^ q := by
    intro i j
    have h := hG (eRow.symm i) (eCol.symm j)
    simpa [G', Matrix.reindex_apply, Matrix.submatrix_apply] using h
  have hsub : (Matrix.reindex eRow eCol) (blockMatrix A B C - (Z + G)) =
      jBlock mA mB rC - (Z' + G') := by
    ext i j
    have hr : (eRow.symm i).2 = eC.symm i.2 := rfl
    have hc : (eCol.symm j).2 = eC.symm j.2 := rfl
    have h2 : (eC.symm i.2 = eC.symm j.2) ↔ (i.2 = j.2) :=
      ⟨fun h => eC.symm.injective h, fun h => by rw [h]⟩
    simp only [Z', G', Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply,
      Matrix.add_apply, blockMatrix, jBlock, hr, hc, h2]
  have hY : (Matrix.reindex eRow eCol) (blockMatrix A B C) = jBlock mA mB rC :=
    reindex_blockMatrix eA eB eC
  have hE' : Real.sqrt (frobSq (jBlock mA mB rC - (Z' + G'))) ≤
      ε * Real.sqrt (frobSq (jBlock mA mB rC)) := by
    rw [← hsub, ← hY, frobSq_reindex eRow eCol, frobSq_reindex eRow eCol]
    exact hE
  have hmA : 0 < mA := by simpa [mA] using Fintype.card_pos_iff.mpr ‹Nonempty A›
  have hmB : 0 < mB := by simpa [mB] using Fintype.card_pos_iff.mpr ‹Nonempty B›
  have hmain := rank_bound_of_jBlock (m1 := mA) (m2 := mB) (r := rC) hmA hmB hq hε0 hε1
    hZ' hG' hE'
  have hrank : Matrix.rank Z' = Matrix.rank Z := Matrix.rank_reindex eRow eCol Z
  rw [hrank] at hmain
  simpa [rC] using hmain

/-! ## 5. Two-site product of shared indices: the flattening is `J ⊗ I_C` -/

section TwoSite

/-- Local basis at site `0` for a two-site product of shared indices: assignments
of the internal-site-0 indices and of the crossing indices. -/
abbrev Site0 (ι0 ιc : Type*) (d0 : ι0 → ℕ) (dc : ιc → ℕ) : Type _ :=
  ((ν : ι0) → Fin (d0 ν)) × ((ν : ιc) → Fin (dc ν))

/-- Local basis at site `1` for a two-site product of shared indices: assignments
of the internal-site-1 indices and of the crossing indices. -/
abbrev Site1 (ι1 ιc : Type*) (d1 : ι1 → ℕ) (dc : ιc → ℕ) : Type _ :=
  ((ν : ι1) → Fin (d1 ν)) × ((ν : ιc) → Fin (dc ν))

lemma prod_ite_one_eq_ite {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, DecidableEq (α i)]
    (a b : (i : ι) → α i) :
    (∏ i : ι, (if a i = b i then (1 : ℝ) else 0)) = if a = b then 1 else 0 := by
  classical
  by_cases h : a = b
  · subst h; simp
  · rw [show (if a = b then (1 : ℝ) else 0) = 0 by simp [h]]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
      by_contra h'
      push Not at h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Entrywise formula for the two-site flattening of a product of shared-index
tensors `∏_ν D_{I_ν}(d_ν)` in the product basis:

* each internal-site-0 index `ν : ι0` has support `{0}` and contributes
  `D_{{0}}(d0 ν) = ∑_j e_j`, i.e. the constant-`1` vector at site `0`;
* each internal-site-1 index `μ : ι1` contributes the constant-`1` vector at site `1`;
* each crossing index `λ : ιc` has support `{0,1}` and contributes
  `D_{{0,1}}(dc λ) = ∑_j e_j ⊗ e_j`, i.e. `1` iff the two values agree.

In the product basis the product of these factors is literally the expression
below. -/
noncomputable def twoSiteY {ι0 ι1 ιc : Type*} [Fintype ι0] [Fintype ι1] [Fintype ιc]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ιc]
    (d0 : ι0 → ℕ) (d1 : ι1 → ℕ) (dc : ιc → ℕ) :
    Matrix (Site0 ι0 ιc d0 dc) (Site1 ι1 ιc d1 dc) ℝ :=
  fun x y => (∏ _ : ι0, (1 : ℝ)) * (∏ _ : ι1, (1 : ℝ)) *
    (∏ l : ιc, (if x.2 l = y.2 l then (1 : ℝ) else 0))

/-- The two-site shared-index product flattening has `0/1` entries, equal to `1`
iff all crossing coordinates agree. -/
lemma twoSiteY_apply {ι0 ι1 ιc : Type*} [Fintype ι0] [Fintype ι1] [Fintype ιc]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ιc]
    (d0 : ι0 → ℕ) (d1 : ι1 → ℕ) (dc : ιc → ℕ)
    (x : Site0 ι0 ιc d0 dc) (y : Site1 ι1 ιc d1 dc) :
    twoSiteY d0 d1 dc x y = if x.2 = y.2 then (1 : ℝ) else 0 := by
  classical
  simp only [twoSiteY, Finset.prod_const, Finset.card_univ, one_pow, mul_one, one_mul]
  exact prod_ite_one_eq_ite x.2 y.2

/-- The two-site shared-index flattening is exactly the block matrix `J ⊗ I_C`. -/
lemma twoSiteY_eq_blockMatrix {ι0 ι1 ιc : Type*} [Fintype ι0] [Fintype ι1] [Fintype ιc]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ιc]
    (d0 : ι0 → ℕ) (d1 : ι1 → ℕ) (dc : ιc → ℕ) :
    twoSiteY d0 d1 dc =
      blockMatrix ((ν : ι0) → Fin (d0 ν)) ((ν : ι1) → Fin (d1 ν))
        ((ν : ιc) → Fin (dc ν)) := by
  classical
  ext x y
  simp only [twoSiteY, blockMatrix, Finset.prod_const, Finset.card_univ, one_pow, mul_one, one_mul]
  exact prod_ite_one_eq_ite x.2 y.2

lemma frobSq_twoSiteY {ι0 ι1 ιc : Type*} [Fintype ι0] [Fintype ι1] [Fintype ιc]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ιc]
    (d0 : ι0 → ℕ) (d1 : ι1 → ℕ) (dc : ιc → ℕ) :
    frobSq (twoSiteY d0 d1 dc) =
      ((Fintype.card ((ν : ιc) → Fin (dc ν)) *
        (Fintype.card ((ν : ι0) → Fin (d0 ν)) *
         Fintype.card ((ν : ι1) → Fin (d1 ν))) : ℕ) : ℝ) := by
  classical
  rw [twoSiteY_eq_blockMatrix, frobSq_blockMatrix]

lemma rank_twoSiteY {ι0 ι1 ιc : Type*} [Fintype ι0] [Fintype ι1] [Fintype ιc]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ιc]
    (d0 : ι0 → ℕ) (d1 : ι1 → ℕ) (dc : ιc → ℕ)
    (hd0 : ∀ ν, 0 < d0 ν) (hd1 : ∀ ν, 0 < d1 ν) :
    Matrix.rank (twoSiteY d0 d1 dc) = Fintype.card ((ν : ιc) → Fin (dc ν)) := by
  classical
  have : Nonempty ((ν : ι0) → Fin (d0 ν)) := ⟨fun ν => ⟨0, hd0 ν⟩⟩
  have : Nonempty ((ν : ι1) → Fin (d1 ν)) := ⟨fun ν => ⟨0, hd1 ν⟩⟩
  rw [twoSiteY_eq_blockMatrix]
  exact rank_blockMatrix

lemma card_pi_fin {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) :
    Fintype.card ((ν : ι) → Fin (d ν)) = ∏ ν : ι, d ν := by
  rw [Fintype.card_pi]
  simp

/-- **ATG Theorem 2.1 (p.6) for two-site cuts.**  For a product of shared
indices on two sites (internal indices on either site and crossing indices),
the flattening of `Y` is `J ⊗ I_C` with `|C| = ∏_{crossing} d_ν`, and the rank
of the flattening of `Z` satisfies the Theorem 2.1 bound with `r = |C|`. -/
theorem rank_bound_twoSite {ι0 ι1 ιc : Type*} [Fintype ι0] [Fintype ι1] [Fintype ιc]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ιc]
    (d0 : ι0 → ℕ) (d1 : ι1 → ℕ) (dc : ιc → ℕ)
    (hd0 : ∀ ν, 0 < d0 ν) (hd1 : ∀ ν, 0 < d1 ν)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (Site0 ι0 ιc d0 dc) (Site1 ι1 ιc d1 dc) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (twoSiteY d0 d1 dc - (Z + G))) ≤
      ε * Real.sqrt (frobSq (twoSiteY d0 d1 dc))) :
    (1 - ε ^ 2) * (Fintype.card ((ν : ιc) → Fin (dc ν)) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  classical
  have : Nonempty ((ν : ι0) → Fin (d0 ν)) := ⟨fun ν => ⟨0, hd0 ν⟩⟩
  have : Nonempty ((ν : ι1) → Fin (d1 ν)) := ⟨fun ν => ⟨0, hd1 ν⟩⟩
  have hY := twoSiteY_eq_blockMatrix d0 d1 dc
  rw [hY] at hE
  exact rank_bound_of_blockMatrix hq hε0 hε1 hZ hG hE

/-- Two-site Theorem 2.1 with `r` displayed as the explicit product of the
crossing dimensions. -/
theorem rank_bound_twoSite_prod {ι0 ι1 ιc : Type*} [Fintype ι0] [Fintype ι1] [Fintype ιc]
    [DecidableEq ι0] [DecidableEq ι1] [DecidableEq ιc]
    (d0 : ι0 → ℕ) (d1 : ι1 → ℕ) (dc : ιc → ℕ)
    (hd0 : ∀ ν, 0 < d0 ν) (hd1 : ∀ ν, 0 < d1 ν)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (Site0 ι0 ιc d0 dc) (Site1 ι1 ιc d1 dc) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (twoSiteY d0 d1 dc - (Z + G))) ≤
      ε * Real.sqrt (frobSq (twoSiteY d0 d1 dc))) :
    (1 - ε ^ 2) * ((∏ ν : ιc, dc ν : ℕ) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  have h := rank_bound_twoSite d0 d1 dc hd0 hd1 hq hε0 hε1 hZ hG hE
  rwa [card_pi_fin dc] at h

end TwoSite

/-! ## 6. Deleting zero rows and columns: embedding the block flattening -/

section Embedding

/-- If `Y` is supported on the ranges of injective row/column maps `eRow, eCol`,
its squared Frobenius norm equals that of the submatrix on these ranges. -/
lemma frobSq_eq_submatrix_of_support {R K A B : Type*}
    [Fintype R] [Fintype K] [Fintype A] [Fintype B]
    (eRow : A → R) (eCol : B → K) (heRow : Function.Injective eRow)
    (heCol : Function.Injective eCol) (Y : Matrix R K ℝ)
    (houtRow : ∀ r c, r ∉ Set.range eRow → Y r c = 0)
    (houtCol : ∀ r c, c ∉ Set.range eCol → Y r c = 0) :
    frobSq Y = frobSq (Y.submatrix eRow eCol) := by
  classical
  unfold frobSq
  have hrow : ∑ r : R, ∑ c : K, (Y r c) ^ 2 =
      ∑ r ∈ Finset.univ.image eRow, ∑ c : K, (Y r c) ^ 2 := by
    rw [Finset.sum_subset (Finset.subset_univ (Finset.univ.image eRow))]
    intro r _ hr
    have hrr : r ∉ Set.range eRow := by
      rintro ⟨a, rfl⟩
      exact hr (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    exact Finset.sum_eq_zero (fun c _ => by simp [houtRow r c hrr])
  rw [hrow]
  have hcol : ∀ r : R, ∑ c : K, (Y r c) ^ 2 =
      ∑ c ∈ Finset.univ.image eCol, (Y r c) ^ 2 := by
    intro r
    rw [Finset.sum_subset (Finset.subset_univ (Finset.univ.image eCol))]
    intro c _ hc
    have hcc : c ∉ Set.range eCol := by
      rintro ⟨b, rfl⟩
      exact hc (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
    simp [houtCol r c hcc]
  calc ∑ r ∈ Finset.univ.image eRow, ∑ c : K, (Y r c) ^ 2
      = ∑ r ∈ Finset.univ.image eRow, ∑ c ∈ Finset.univ.image eCol, (Y r c) ^ 2 :=
        Finset.sum_congr rfl (fun r _ => hcol r)
    _ = ∑ x : A, ∑ c ∈ Finset.univ.image eCol, (Y (eRow x) c) ^ 2 := by
        exact Finset.sum_image (s := (Finset.univ : Finset A)) (g := eRow)
          (f := fun r : R => ∑ c ∈ Finset.univ.image eCol, (Y r c) ^ 2)
          (fun x _ y _ h => heRow h)
    _ = ∑ x : A, ∑ y : B, (Y (eRow x) (eCol y)) ^ 2 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        exact Finset.sum_image (s := (Finset.univ : Finset B)) (g := eCol)
          (f := fun c : K => (Y (eRow x) c) ^ 2)
          (fun y _ z _ h => heCol h)

/-- **Deletion of zero rows and columns.**  Suppose `Y` is zero outside the range of
injective row/column maps `eRow : A × C → R`, `eCol : B × C → K`, and on the
range `Y` equals the block flattening `J ⊗ I_C`; suppose moreover that `Y`,
`Z`, `G` satisfy the entrywise dyadic/divisible hypotheses and `‖Y-(Z+G)‖_F ≤
ε‖Y‖_F`.  Then the rank of the full flattening of `Z` satisfies the Theorem
2.1 bound with `r = |C|`.

This is the formal interface for the general-cut reduction: it remains only to
exhibit `eRow, eCol` as the inclusions of the admissible (nonzero) rows and
columns of the product flattening, with `Y` zero outside and `J ⊗ I_C` inside. -/
theorem rank_bound_of_block_embedding {R K A B C : Type*}
    [Fintype R] [Fintype K] [Fintype A] [Fintype B] [Fintype C] [DecidableEq C]
    [Nonempty A] [Nonempty B]
    (eRow : A × C → R) (eCol : B × C → K)
    (heRow : Function.Injective eRow) (heCol : Function.Injective eCol)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Y Z G : Matrix R K ℝ}
    (hYoutRow : ∀ r c, r ∉ Set.range eRow → Y r c = 0)
    (hYoutCol : ∀ r c, c ∉ Set.range eCol → Y r c = 0)
    (hYin : ∀ x y, Y (eRow x) (eCol y) = if x.2 = y.2 then (1 : ℝ) else 0)
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (Y - (Z + G))) ≤ ε * Real.sqrt (frobSq Y)) :
    (1 - ε ^ 2) * (Fintype.card C : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  classical
  let Z0 : Matrix (A × C) (B × C) ℝ := Z.submatrix eRow eCol
  let G0 : Matrix (A × C) (B × C) ℝ := G.submatrix eRow eCol
  let E0 : Matrix (A × C) (B × C) ℝ := (Y - (Z + G)).submatrix eRow eCol
  have hZ0 : ∀ i j, ∃ k : ℤ, Z0 i j = (k : ℝ) / (2 : ℝ) ^ b := fun i j => hZ _ _
  have hG0 : ∀ i j, ∃ k : ℤ, G0 i j = (k : ℝ) * (2 : ℝ) ^ q := fun i j => hG _ _
  have hblock_eq : blockMatrix A B C = Y.submatrix eRow eCol := by
    ext x y
    simp [blockMatrix, hYin x y]
  have hE0eq : blockMatrix A B C - (Z0 + G0) = E0 := by
    ext x y
    simp [Z0, G0, E0, hblock_eq, Matrix.submatrix_apply]
  have hfrobE : frobSq E0 ≤ frobSq (Y - (Z + G)) := by
    unfold E0
    exact frobSq_submatrix_le (Y - (Z + G)) eRow eCol heRow heCol
  have hYfrob : frobSq Y = frobSq (blockMatrix A B C) := by
    rw [hblock_eq]
    exact frobSq_eq_submatrix_of_support eRow eCol heRow heCol Y hYoutRow hYoutCol
  have hE0' : Real.sqrt (frobSq (blockMatrix A B C - (Z0 + G0))) ≤
      ε * Real.sqrt (frobSq (blockMatrix A B C)) := by
    rw [hE0eq, ← hYfrob]
    exact (Real.sqrt_le_sqrt hfrobE).trans hE
  have hmain := rank_bound_of_blockMatrix (A := A) (B := B) (C := C) hq hε0 hε1 hZ0 hG0 hE0'
  have hsub : Matrix.rank Z0 ≤ Matrix.rank Z := Matrix.rank_submatrix_le Z eRow eCol
  exact hmain.trans (by exact_mod_cast hsub)

end Embedding

end ATG.GeneralY
