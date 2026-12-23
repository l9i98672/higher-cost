import Mathlib
import ATGTensor
import ATGTensorBridge

/-!
# Tensor algebra for shared-index products (`ATGTensor` API)

Defines the shared-index factor `D_I(d)` (`sharedD`), the finite tensor product
`tensorProduct`, the diagonal direct sum `directSum`, and proves that the
shared-index product tensor `sharedY F` is the tensor product of the factors
`sharedD (supp ν) (dim ν)`.  Also records basic relations with the existing
`ATGTensor` operations `tensorPower`, `directCopies` and `restrict`.
-/

open Classical
set_option linter.unusedSectionVars false

namespace ATG.TensorAlgebra

open HigherCost.ATG
open ATG.TensorBridge
open ATG.GeneralCut

/-! ## 1. The shared-index factor `D_I(d)` -/

section SingleIndex

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Local basis at a site `x` contributed by one shared index with support `I`
and dimension `d`: `Fin d` if `x ∈ I`, and a singleton type (the empty product)
otherwise. -/
abbrev IndexBasis (I : Finset X) (d : ℕ) (x : X) : Type :=
  (x ∈ I) → Fin d

/-- The shared-index factor `D_I(d)` on the finite site set `X`, in its product
basis: entry `1` iff the coordinates at all sites of `I` take the same value
`j : Fin d`, and `0` otherwise.  Sites outside `I` carry the singleton basis and
do not affect the value. -/
noncomputable def sharedD (I : Finset X) (d : ℕ) :
    Tensor (fun x : X => IndexBasis I d x) :=
  fun β => if (∃ j : Fin d, ∀ x (hx : x ∈ I), β x hx = j) then (1 : ℚ) else 0

lemma sharedD_apply (I : Finset X) (d : ℕ) (β : (x : X) → IndexBasis I d x) :
    sharedD I d β =
      if (∃ j : Fin d, ∀ x (hx : x ∈ I), β x hx = j) then (1 : ℚ) else 0 := rfl

lemma sharedD_eq_zero_or_one (I : Finset X) (d : ℕ) (β : (x : X) → IndexBasis I d x) :
    sharedD I d β = 0 ∨ sharedD I d β = 1 := by
  unfold sharedD
  split_ifs <;> simp

lemma isDyadicTensor_sharedD (I : Finset X) (d : ℕ) :
    IsDyadicTensor (sharedD (X := X) I d) := by
  intro β
  rcases sharedD_eq_zero_or_one I d β with h | h
  · rw [h]
    exact ⟨0, 0, by norm_num⟩
  · rw [h]
    exact ⟨1, 0, by norm_num⟩

end SingleIndex

/-! ## 2. Tensor product of a finite family of tensors -/

section TensorProduct

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Tensor product of a finite family of tensors on the same site set `X`,
with local bases `B ν x`, on the product local bases `fun x => (ν : κ) → B ν x`:
entry `∏ ν, T ν (fun x => α x ν)`. -/
noncomputable def tensorProduct {κ : Type*} [Fintype κ] {B : κ → X → Type*}
    (T : ∀ ν, Tensor (B ν)) :
    Tensor (fun x => (ν : κ) → B ν x) :=
  fun α => ∏ ν, T ν (fun x => α x ν)

@[simp] lemma tensorProduct_apply {κ : Type*} [Fintype κ] {B : κ → X → Type*}
    (T : ∀ ν, Tensor (B ν)) (α : (x : X) → (ν : κ) → B ν x) :
    tensorProduct T α = ∏ ν, T ν (fun x => α x ν) := rfl

/-- Tensor product of `0/1`-valued tensors is the `0/1` indicator of the
conjunction of the component predicates. -/
lemma tensorProduct_ite {κ : Type*} [Fintype κ] {B : κ → X → Type*}
    {P : ∀ ν, ((x : X) → B ν x) → Prop}
    (α : (x : X) → (ν : κ) → B ν x) :
    tensorProduct (fun ν => fun β => if P ν β then (1 : ℚ) else 0) α =
      if (∀ ν, P ν (fun x => α x ν)) then (1 : ℚ) else 0 := by
  unfold tensorProduct
  by_cases h : ∀ ν, P ν (fun x => α x ν)
  · have h1 : (∏ ν, (if P ν (fun x => α x ν) then (1 : ℚ) else 0)) = 1 := by
      refine Finset.prod_eq_one (fun ν _ => ?_)
      rw [ite_eq_left (h ν)]
    rw [h1, ite_eq_left h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨ν0, hν0⟩ := h
    have h0 : (if P ν0 (fun x => α x ν0) then (1 : ℚ) else 0) = 0 := by
      rw [ite_eq_right hν0]
    have hprod : (∏ ν : κ, (if P ν (fun x => α x ν) then (1 : ℚ) else 0)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ν0) h0
    exact hprod

lemma tensorProduct_eq_zero_or_one {κ : Type*} [Fintype κ] {B : κ → X → Type*}
    {T : ∀ ν, Tensor (B ν)} (hT : ∀ ν β, T ν β = 0 ∨ T ν β = 1)
    (α : (x : X) → (ν : κ) → B ν x) :
    tensorProduct T α = 0 ∨ tensorProduct T α = 1 := by
  unfold tensorProduct
  by_cases h0 : ∃ ν, T ν (fun x => α x ν) = 0
  · obtain ⟨ν0, hν0⟩ := h0
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ ν0) hν0)
  · push Not at h0
    refine Or.inr (Finset.prod_eq_one (fun ν _ => ?_))
    rcases hT ν (fun x => α x ν) with h | h
    · exact absurd h (h0 ν)
    · exact h

/-- The squared Frobenius norm of a tensor product is the product of the
squared Frobenius norms of its factors. -/
theorem frobeniusNormSq_tensorProduct {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : κ → X → Type*} [∀ ν x, Fintype (B ν x)] [∀ ν x, DecidableEq (B ν x)]
    (T : ∀ ν, Tensor (B ν)) :
    frobeniusNormSq (tensorProduct T) = ∏ ν, frobeniusNormSq (T ν) := by
  classical
  unfold frobeniusNormSq
  refine Eq.trans ?_ (Fintype.prod_sum
    (fun (ν : κ) (β : (x : X) → B ν x) => (T ν β) ^ 2)).symm
  refine Fintype.sum_equiv (Equiv.piComm (fun (x : X) (ν : κ) => B ν x)) _ _ (fun α => ?_)
  simp only [tensorProduct]
  rw [Finset.prod_pow]
  rfl

/-- The Frobenius norm of a tensor product is the product of the Frobenius
norms of its factors. -/
theorem frobeniusNorm_tensorProduct {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : κ → X → Type*} [∀ ν x, Fintype (B ν x)] [∀ ν x, DecidableEq (B ν x)]
    (T : ∀ ν, Tensor (B ν)) :
    frobeniusNorm (tensorProduct T) = ∏ ν, frobeniusNorm (T ν) := by
  classical
  unfold frobeniusNorm
  rw [frobeniusNormSq_tensorProduct T]
  push_cast
  rw [Real.sqrt_prod _ (fun ν _ => by exact_mod_cast frobeniusNormSq_nonneg (T ν))]

/-- `tensorPower T n` is the `n`-fold tensor product of `T` with itself. -/
theorem tensorPower_eq_tensorProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Idx : ι → Type*} [∀ i, Fintype (Idx i)] [∀ i, DecidableEq (Idx i)]
    (T : Tensor Idx) (n : ℕ) :
    tensorPower T n = tensorProduct (fun _ : Fin n => T) := rfl

end TensorProduct

/-! ## 3. `sharedY F` as the tensor product of the factors `D_{supp ν}(dim ν)` -/

section SharedYProduct

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- Reindex the full product basis `(x : X) → Loc F x` by moving the index
`ν : ι` outermost: at each site `x`, a coordinate of `ν` exists only when
`x ∈ F.supp ν`. -/
def reshuffle (F : SharedFamily X ι) :
    ((x : X) → Loc F x) ≃
      ((x : X) → (ν : ι) → IndexBasis (F.supp ν) (F.dim ν) x) where
  toFun α x ν hx := α x ⟨ν, hx⟩
  invFun β x := fun ν => β x ν.1 ν.2
  left_inv α := by
    funext x ν
    rfl
  right_inv β := by
    funext x ν hx
    rfl

/-- The shared-index product tensor `∏_ν sharedD (supp ν) (dim ν)` in the local
bases `Loc F x` of the family `F`. -/
noncomputable def sharedYProduct (F : SharedFamily X ι) :
    Tensor (fun x : X => Loc F x) :=
  fun α => tensorProduct (fun ν : ι => sharedD (F.supp ν) (F.dim ν)) (reshuffle F α)

/-- **`sharedY F` is the tensor product of the shared-index factors.** -/
theorem sharedY_eq_tensorProduct (F : SharedFamily X ι) :
    sharedY F = sharedYProduct F := by
  funext α
  rw [sharedY_eq_prod F α]
  unfold sharedYProduct tensorProduct
  refine Finset.prod_congr rfl (fun ν _ => ?_)
  rfl

lemma sharedY_eq_tensorProduct_apply (F : SharedFamily X ι) (α : (x : X) → Loc F x) :
    sharedY F α =
      tensorProduct (fun ν : ι => sharedD (F.supp ν) (F.dim ν)) (reshuffle F α) :=
  congrFun (sharedY_eq_tensorProduct F) α

/-- The factors `sharedD (supp ν) (dim ν)` are directly the single-index
indicator factors of `sharedY`. -/
lemma sharedD_factor_eq_sharedIndexFactor (F : SharedFamily X ι) (ν : ι)
    (α : (x : X) → Loc F x) :
    sharedD (F.supp ν) (F.dim ν) (fun x hx => α x ⟨ν, hx⟩) =
      sharedIndexFactor F ν α := rfl

end SharedYProduct

/-! ## 4. Diagonal direct sum and `directCopies` -/

section DirectSum

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Diagonal direct sum of a finite family of tensors with the same local bases
`B`: the entry is `T c` on the diagonal copy `c` (when all sites carry the same
copy index) and `0` off the diagonal. -/
noncomputable def directSum {κ : Type*} [Fintype κ] {B : X → Type*}
    (T : κ → Tensor B) : Tensor (fun i => κ × B i) :=
  fun x => if h : ∃ c : κ, ∀ i, (x i).1 = c then
    T (Classical.choose h) (fun i => (x i).2) else 0

/-- `directCopies k T` is the diagonal direct sum of `k` copies of `T`. -/
theorem directCopies_eq_directSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Idx : ι → Type*} [∀ i, Fintype (Idx i)] [∀ i, DecidableEq (Idx i)]
    (k : ℕ) (T : Tensor Idx) :
    directCopies k T = directSum (fun _ : Fin k => T) := by
  funext x
  by_cases h : ∃ c : Fin k, ∀ i, (x i).1 = c
  · simp [directCopies, directSum, h]
  · simp [directCopies, directSum, h]

end DirectSum

/-! ## 5. Basic properties of `restrict` -/

section Restrict

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Restriction by identity local matrices is the identity. -/
theorem restrict_id {Idx : ι → Type*} [∀ i, Fintype (Idx i)] [∀ i, DecidableEq (Idx i)]
    (T : Tensor Idx) :
    restrict (fun i => (1 : Matrix (Idx i) (Idx i) ℚ)) T = T := by
  funext t
  unfold restrict
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hne
    have hex : ∃ i, t i ≠ s i := by
      by_contra h
      push Not at h
      apply hne
      funext i
      exact (h i).symm
    obtain ⟨i, hi⟩ := hex
    have hzero : (∏ j, (1 : Matrix (Idx j) (Idx j) ℚ) (t j) (s j)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi]
    rw [hzero, zero_mul]
  · intro ht
    exact absurd (Finset.mem_univ t) ht

universe w

/-- Composition of site-wise restrictions corresponds to multiplication of the
local matrices: `restrict B (restrict A T) = restrict (B * A) T`. -/
theorem restrict_mul {Idx₀ Idx₁ Idx₂ : ι → Type w}
    [∀ i, Fintype (Idx₀ i)] [∀ i, DecidableEq (Idx₀ i)]
    [∀ i, Fintype (Idx₁ i)] [∀ i, DecidableEq (Idx₁ i)]
    [∀ i, Fintype (Idx₂ i)] [∀ i, DecidableEq (Idx₂ i)]
    (A : ∀ i, Matrix (Idx₁ i) (Idx₀ i) ℚ)
    (Bm : ∀ i, Matrix (Idx₂ i) (Idx₁ i) ℚ)
    (T : Tensor Idx₀) :
    restrict Bm (restrict A T) = restrict (fun i => Bm i * A i) T := by
  funext u
  unfold restrict
  calc (∑ s : (∀ i, Idx₁ i), (∏ i, Bm i (u i) (s i)) *
        (∑ t : (∀ i, Idx₀ i), (∏ i, A i (s i) (t i)) * T t))
      = ∑ s : (∀ i, Idx₁ i), ∑ t : (∀ i, Idx₀ i),
          (∏ i, Bm i (u i) (s i)) * ((∏ i, A i (s i) (t i)) * T t) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.mul_sum]
    _ = ∑ t : (∀ i, Idx₀ i), ∑ s : (∀ i, Idx₁ i),
          (∏ i, Bm i (u i) (s i)) * ((∏ i, A i (s i) (t i)) * T t) :=
        Finset.sum_comm
    _ = ∑ t : (∀ i, Idx₀ i),
          (∑ s : (∀ i, Idx₁ i), ∏ i, Bm i (u i) (s i) * A i (s i) (t i)) * T t := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.prod_mul_distrib]
        ring
    _ = ∑ t : (∀ i, Idx₀ i),
          (∏ i, ∑ k : Idx₁ i, Bm i (u i) k * A i k (t i)) * T t := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        congr 1
        exact (Fintype.prod_sum (fun i (k : Idx₁ i) => Bm i (u i) k * A i k (t i))).symm
    _ = ∑ t : (∀ i, Idx₀ i), (∏ i, (Bm i * A i) (u i) (t i)) * T t := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rfl

/-- Site-wise Kronecker power of a family of local matrices. -/
def kronPower {Idx Idx' : ι → Type w}
    (A : ∀ i, Matrix (Idx' i) (Idx i) ℚ) (n : ℕ) :
    ∀ i, Matrix (Fin n → Idx' i) (Fin n → Idx i) ℚ :=
  fun i t s => ∏ j : Fin n, A i (t j) (s j)

/-- `tensorPower` and `restrict` commute, with the local matrices replaced by
their site-wise Kronecker powers. -/
theorem tensorPower_restrict {Idx Idx' : ι → Type w}
    [∀ i, Fintype (Idx i)] [∀ i, DecidableEq (Idx i)]
    [∀ i, Fintype (Idx' i)] [∀ i, DecidableEq (Idx' i)]
    (A : ∀ i, Matrix (Idx' i) (Idx i) ℚ) (T : Tensor Idx) (n : ℕ) :
    tensorPower (restrict A T) n =
      restrict (fun i => kronPower A n i) (tensorPower T n) := by
  funext t
  unfold tensorPower restrict kronPower
  rw [Fintype.prod_sum (fun (j : Fin n) (s : (i : ι) → Idx i) =>
    (∏ i, A i (t i j) (s i)) * T s)]
  refine Fintype.sum_equiv (Equiv.piComm (fun (j : Fin n) (i : ι) => Idx i)) _ _ (fun S => ?_)
  simp only [Equiv.piComm_apply]
  rw [Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_comm

end Restrict

end ATG.TensorAlgebra
