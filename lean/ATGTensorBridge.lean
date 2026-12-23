import Mathlib
import ATGTensor
import ATGGeneralCut

/-!
# Bridge between `ATGTensor.Tensor` and the matrix-level general-cut theorem

For a shared-index family `F : SharedFamily X ι` we define the product tensor
`sharedY F : Tensor (fun x => Loc F x)` in the product basis, flatten a tensor
across an arbitrary cut `S1 | S2`, prove that flattening commutes with the
tensor definition (`cutFlatten_sharedY`), relate Frobenius norms
(`frobSq_cutFlatten`, `norm_cutFlatten`), and package the matrix-level
`rank_bound_generalCut` as a tensor-level Theorem 2.1 statement.
-/

open Matrix
open Classical
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ATG.TensorBridge

open ATG.GeneralCut
open ATG.GeneralY
open ATG.RankBound

section Bridge

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
variable (F : SharedFamily X ι) {S1 S2 : Finset X}

/-! ## 1. The shared-index product tensor -/

/-- Indicator of one shared index `ν`: it contributes `1` iff all coordinates
of `ν` over its support `supp ν` agree. (This is `D_{supp ν}(dim ν)` evaluated
in the product basis.) -/
noncomputable def sharedIndexFactor (ν : ι) (α : (x : X) → Loc F x) : ℚ :=
  if (∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν), α x ⟨ν, hx⟩ = j) then 1 else 0

/-- The shared-index product tensor `Y = ∏_ν D_{supp ν}(dim ν)` on the finite
site set `X`, in the product basis: its `0/1` entry is `1` iff, for every
index `ν`, all coordinates of `ν` over `supp ν` agree. -/
noncomputable def sharedY : HigherCost.ATG.Tensor (fun x : X => Loc F x) :=
  fun α => if (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
      α x ⟨ν, hx⟩ = j) then (1 : ℚ) else 0

lemma sharedY_apply (α : (x : X) → Loc F x) :
    sharedY F α = if (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
      α x ⟨ν, hx⟩ = j) then (1 : ℚ) else 0 := rfl

/-- `sharedY F` is the product of the individual shared-index indicators. -/
lemma sharedY_eq_prod (α : (x : X) → Loc F x) :
    sharedY F α = ∏ ν : ι, sharedIndexFactor F ν α := by
  classical
  unfold sharedY sharedIndexFactor
  by_cases h : (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν), α x ⟨ν, hx⟩ = j)
  · have hval : ∀ ν : ι, (if (∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
        α x ⟨ν, hx⟩ = j) then (1 : ℚ) else 0) = 1 := by
      intro ν
      rw [ite_eq_left (h ν)]
    rw [ite_eq_left h]
    rw [Finset.prod_congr rfl (fun ν _ => hval ν)]
    simp
  · have hnot : ∃ ν : ι, ¬ (∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
        α x ⟨ν, hx⟩ = j) := by
      by_contra h'
      push Not at h'
      exact h h'
    obtain ⟨ν, hν⟩ := hnot
    rw [ite_eq_right h]
    exact (Finset.prod_eq_zero (Finset.mem_univ ν) (ite_eq_right hν)).symm

lemma sharedY_eq_zero_or_one (α : (x : X) → Loc F x) :
    sharedY F α = 0 ∨ sharedY F α = 1 := by
  unfold sharedY
  split_ifs <;> simp

/-! ## 2. Flattening a tensor across a cut -/

/-- Combine a row assignment on `S1` and a column assignment on `S2` into a full
assignment on `X` (using `S1 ∪ S2 = univ` to read `S2`-coordinates). -/
noncomputable def combine (hcover : S1 ∪ S2 = Finset.univ)
    (ρ : RowIdx F S1) (κ : ColIdx F S2) : (x : X) → Loc F x :=
  fun x => if hx : x ∈ S1 then ρ ⟨x, hx⟩
    else κ ⟨x, mem_S2_of_not_mem_S1 hcover hx⟩

/-- Flatten a rational tensor on `(x : X) → Loc F x` across the cut `S1 | S2`:
the `(ρ, κ)`-entry is the tensor value at the combined assignment. -/
noncomputable def cutFlatten (hcover : S1 ∪ S2 = Finset.univ)
    (T : HigherCost.ATG.Tensor (fun x : X => Loc F x)) :
    Matrix (RowIdx F S1) (ColIdx F S2) ℝ :=
  fun ρ κ => ((T (combine F hcover ρ κ) : ℚ) : ℝ)

/-- The full assignment space is equivalent to pairs `(row assignment, column
assignment)` when `S1` and `S2` are disjoint and cover `X`. -/
noncomputable def fullEquiv (hdisj : Disjoint S1 S2) (hcover : S1 ∪ S2 = Finset.univ) :
    ((x : X) → Loc F x) ≃ RowIdx F S1 × ColIdx F S2 where
  toFun α := (fun x => α x.1, fun x => α x.1)
  invFun p := combine F hcover p.1 p.2
  left_inv α := by
    funext x
    by_cases hx : x ∈ S1 <;> simp [combine, hx]
  right_inv p := by
    rcases p with ⟨ρ, κ⟩
    apply Prod.ext
    · funext x
      simp [combine, x.2]
    · funext x
      have hxnot : x.1 ∉ S1 := not_mem_S1_of_mem_S2 hdisj x.2
      simp [combine, hxnot]

/-- Flattening the shared-index product tensor gives the matrix-level
`cutFlattening`. -/
theorem cutFlatten_sharedY (hcover : S1 ∪ S2 = Finset.univ) :
    cutFlatten F hcover (sharedY F) = cutFlattening F hcover := by
  ext ρ κ
  have hiff : (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
        combine F hcover ρ κ x ⟨ν, hx⟩ = j) ↔
      (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
        cutValue F hcover ρ κ ν x hx = j) := by
    constructor
    · intro H ν
      obtain ⟨j, hj⟩ := H ν
      refine ⟨j, fun x hx => ?_⟩
      have h := hj x hx
      rw [← h]
      by_cases hxS : x ∈ S1 <;> simp [cutValue, combine, hxS]
    · intro H ν
      obtain ⟨j, hj⟩ := H ν
      refine ⟨j, fun x hx => ?_⟩
      have h := hj x hx
      rw [← h]
      by_cases hxS : x ∈ S1 <;> simp [cutValue, combine, hxS]
  simp only [cutFlatten, sharedY]
  rw [cutFlattening_apply]
  simp only [hiff]
  by_cases hP : (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
      cutValue F hcover ρ κ ν x hx = j)
  · simp [hP]
  · simp [hP]

/-! ## 3. Frobenius norm and linearity of `cutFlatten` -/

lemma cutFlatten_add (hcover : S1 ∪ S2 = Finset.univ)
    (T U : HigherCost.ATG.Tensor (fun x : X => Loc F x)) :
    cutFlatten F hcover (T + U) = cutFlatten F hcover T + cutFlatten F hcover U := by
  ext ρ κ
  simp [cutFlatten]

lemma cutFlatten_sub (hcover : S1 ∪ S2 = Finset.univ)
    (T U : HigherCost.ATG.Tensor (fun x : X => Loc F x)) :
    cutFlatten F hcover (T - U) = cutFlatten F hcover T - cutFlatten F hcover U := by
  ext ρ κ
  simp [cutFlatten]

/-- Squared Frobenius norms agree: the matrix Frobenius square of the flattening
of `T` equals the tensor Frobenius square of `T` (cast from `ℚ` to `ℝ`). -/
theorem frobSq_cutFlatten (hdisj : Disjoint S1 S2) (hcover : S1 ∪ S2 = Finset.univ)
    (T : HigherCost.ATG.Tensor (fun x : X => Loc F x)) :
    frobSq (cutFlatten F hcover T) = ((HigherCost.ATG.frobeniusNormSq T : ℚ) : ℝ) := by
  classical
  have h1 : frobSq (cutFlatten F hcover T) =
      ∑ p : RowIdx F S1 × ColIdx F S2,
        ((T ((fullEquiv F hdisj hcover).symm p) : ℚ) : ℝ) ^ 2 := by
    unfold frobSq
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun ρ _ => Finset.sum_congr rfl (fun κ _ => ?_))
    simp [cutFlatten, fullEquiv]
  have h2 : (∑ p : RowIdx F S1 × ColIdx F S2,
        ((T ((fullEquiv F hdisj hcover).symm p) : ℚ) : ℝ) ^ 2) =
      ∑ α : (x : X) → Loc F x, ((T α : ℚ) : ℝ) ^ 2 :=
    Fintype.sum_equiv (fullEquiv F hdisj hcover).symm
      (fun p => ((T ((fullEquiv F hdisj hcover).symm p) : ℚ) : ℝ) ^ 2)
      (fun α => ((T α : ℚ) : ℝ) ^ 2) (fun _ => rfl)
  have h3 : (∑ α : (x : X) → Loc F x, ((T α : ℚ) : ℝ) ^ 2) =
      ((∑ α : (x : X) → Loc F x, (T α) ^ 2 : ℚ) : ℝ) := by
    push_cast
    rfl
  rw [h1, h2, h3]
  rfl

/-- Frobenius norms agree between a tensor and its cut flattening. -/
theorem norm_cutFlatten (hdisj : Disjoint S1 S2) (hcover : S1 ∪ S2 = Finset.univ)
    (T : HigherCost.ATG.Tensor (fun x : X => Loc F x)) :
    Real.sqrt (frobSq (cutFlatten F hcover T)) = HigherCost.ATG.frobeniusNorm T := by
  rw [frobSq_cutFlatten F hdisj hcover T]
  rfl

/-! ## 4. Tensor-level Theorem 2.1 for arbitrary cuts -/

/-- **ATG Theorem 2.1 (p.6) at the `ATGTensor.Tensor` level for arbitrary
cuts.**  Let `F` be a shared-index family on a finite site set `X`, and let
`S1 ⊔ S2 = X` be a cut.  Suppose the rational tensors `Y, Z, G, E` on the
product basis satisfy `Y = sharedY F`, `Y = Z + G + E`,
`‖E‖_F ≤ ε‖Y‖_F` (`FrobeniusErrorLE E ε Y`), `Z ∈ 2^{-b}ℤ`, `G ∈ 2^qℤ`
entrywise.  Then the rank of the cut flattening of `Z` satisfies the Theorem
2.1 bound with `r = ∏_{ν crossing} d_ν`. -/
theorem rank_bound_generalCut_tensor (hdisj : Disjoint S1 S2) (hcover : S1 ∪ S2 = Finset.univ)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Y Z G E : HigherCost.ATG.Tensor (fun x : X => Loc F x)}
    (hY : Y = sharedY F)
    (hEq : Y = Z + G + E)
    (hErr : HigherCost.ATG.FrobeniusErrorLE E ε Y)
    (hZ : ∀ α, ∃ k : ℤ, Z α = (k : ℚ) / (2 : ℚ) ^ b)
    (hG : ∀ α, ∃ k : ℤ, G α = (k : ℚ) * (2 : ℚ) ^ q) :
    (1 - ε ^ 2) * ((∏ ν : CrossIdx F S1 S2, F.dim ν.1 : ℕ) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank (cutFlatten F hcover Z) : ℝ) := by
  classical
  let Zmat : Matrix (RowIdx F S1) (ColIdx F S2) ℝ := cutFlatten F hcover Z
  let Gmat : Matrix (RowIdx F S1) (ColIdx F S2) ℝ := cutFlatten F hcover G
  have hZmat : ∀ i j, ∃ k : ℤ, Zmat i j = (k : ℝ) / (2 : ℝ) ^ b := by
    intro i j
    obtain ⟨k, hk⟩ := hZ (combine F hcover i j)
    refine ⟨k, ?_⟩
    simp only [Zmat, cutFlatten, hk]
    push_cast
    rfl
  have hGmat : ∀ i j, ∃ k : ℤ, Gmat i j = (k : ℝ) * (2 : ℝ) ^ q := by
    intro i j
    obtain ⟨k, hk⟩ := hG (combine F hcover i j)
    refine ⟨k, ?_⟩
    simp only [Gmat, cutFlatten, hk]
    push_cast
    rfl
  have hEeq : cutFlattening F hcover - (Zmat + Gmat) = cutFlatten F hcover E := by
    have hYmat : cutFlatten F hcover Y = cutFlattening F hcover := by
      rw [hY]
      exact cutFlatten_sharedY F hcover
    rw [← hYmat, hEq, cutFlatten_add, cutFlatten_add]
    simp only [Zmat, Gmat]
    abel
  have hErr' : Real.sqrt (frobSq (cutFlattening F hcover - (Zmat + Gmat))) ≤
      ε * Real.sqrt (frobSq (cutFlattening F hcover)) := by
    rw [hEeq, norm_cutFlatten F hdisj hcover E]
    have hYsymm : cutFlattening F hcover = cutFlatten F hcover Y := by
      rw [hY]
      exact (cutFlatten_sharedY F hcover).symm
    rw [hYsymm]
    rw [norm_cutFlatten F hdisj hcover Y]
    exact hErr
  have hmain := rank_bound_generalCut_prod F hdisj hcover hq hε0 hε1 hZmat hGmat hErr'
  simpa [Zmat] using hmain

/-- Tensor-level Theorem 2.1 in the `Y = Z + G + (Y - (Z+G))` form: the error
hypothesis is stated directly as `FrobeniusErrorLE (sharedY F - (Z + G)) ε (sharedY F)`. -/
theorem rank_bound_generalCut_tensor_error (hdisj : Disjoint S1 S2)
    (hcover : S1 ∪ S2 = Finset.univ)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : HigherCost.ATG.Tensor (fun x : X => Loc F x)}
    (hErr : HigherCost.ATG.FrobeniusErrorLE (sharedY F - (Z + G)) ε (sharedY F))
    (hZ : ∀ α, ∃ k : ℤ, Z α = (k : ℚ) / (2 : ℚ) ^ b)
    (hG : ∀ α, ∃ k : ℤ, G α = (k : ℚ) * (2 : ℚ) ^ q) :
    (1 - ε ^ 2) * ((∏ ν : CrossIdx F S1 S2, F.dim ν.1 : ℕ) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank (cutFlatten F hcover Z) : ℝ) := by
  classical
  apply rank_bound_generalCut_tensor F hdisj hcover hq hε0 hε1
    (Y := sharedY F) (E := sharedY F - (Z + G)) rfl ?_ hErr hZ hG
  funext α
  change sharedY F α = Z α + G α + (sharedY F α - (Z α + G α))
  ring

/-! ## 5. Small compatibility lemmas with the `ATGTensor` definitions -/

/-- `sharedY F` is a dyadic tensor (its entries are `0` or `1`). -/
lemma isDyadicTensor_sharedY : HigherCost.ATG.IsDyadicTensor (sharedY F) := by
  intro α
  rcases sharedY_eq_zero_or_one F α with h | h
  · rw [h]
    exact ⟨0, 0, by norm_num⟩
  · rw [h]
    exact ⟨1, 0, by norm_num⟩

/-- The fixed-scale condition `G ∈ 2^q ℤ` is `ATGTensor.HighError 1 q`. -/
lemma highError_one_iff (q : ℕ) (G : HigherCost.ATG.Tensor (fun x : X => Loc F x)) :
    HigherCost.ATG.HighError 1 q G ↔
      ∀ α, ∃ k : ℤ, G α = (k : ℚ) * (2 : ℚ) ^ q := by
  constructor
  · intro h α
    obtain ⟨k, hk⟩ := h α
    exact ⟨k, by simpa using hk⟩
  · intro h α
    obtain ⟨k, hk⟩ := h α
    exact ⟨k, by simpa using hk⟩

end Bridge

end ATG.TensorBridge
