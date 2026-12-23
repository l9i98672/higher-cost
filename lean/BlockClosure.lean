import Mathlib
import ClosureOperator

/-!
# Block-equivalence closure

`Fin d × Fin a` models a finite set split into `d` blocks of size `a`.
The relation `(i,r) ~ (j,s)` iff `i = j` is the block-equivalence relation.
Its relation image is a union-preserving closure operator: the Boolean
relation matrix is the block-diagonal pattern `I_d ⊗ J_a` used in the
finite ATG bridge.
-/

namespace HigherCost

universe u

def blockRelation (d a : ℕ) : Set ((Fin d × Fin a) × (Fin d × Fin a)) :=
  {p | p.1.1 = p.2.1}

def blockRelationRect (d a b : ℕ) :
    Set ((Fin d × Fin a) × (Fin d × Fin b)) :=
  {p | p.1.1 = p.2.1}

/-- The two-site `0/1` tensor `I_d ⊗ J_{a×b}`: entries are 1 exactly when
the joint block coordinates agree. -/
def blockTensor (d a b : ℕ) : (Fin d × Fin a) → (Fin d × Fin b) → ℤ
  | (i, _), (j, _) => if i = j then 1 else 0

def jointIdentity (d : ℕ) : Matrix (Fin d) (Fin d) ℤ :=
  fun i j => if i = j then 1 else 0

def onesMatrix (a b : ℕ) : Matrix (Fin a) (Fin b) ℤ :=
  fun _ _ => 1

/-- Kronecker product of two matrices with product index sets. -/
def productMatrix {m m' n n' : Type*} [Fintype m] [Fintype m']
    [Fintype n] [Fintype n']
    (A : Matrix m m' ℤ) (B : Matrix n n' ℤ) :
    Matrix (m × n) (m' × n') ℤ :=
  fun x y => A x.1 y.1 * B x.2 y.2

theorem blockTensor_eq_product (d a b : ℕ) :
    blockTensor d a b =
      productMatrix (jointIdentity d) (onesMatrix a b) := by
  funext x y
  rcases x with ⟨i, r⟩
  rcases y with ⟨j, s⟩
  by_cases h : i = j <;> simp [blockTensor, productMatrix, jointIdentity, onesMatrix, h]

theorem blockTensor_rank (d a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Matrix.rank (blockTensor d a b : Matrix (Fin d × Fin a) (Fin d × Fin b) ℤ) = d := by
  let U : Matrix (Fin d × Fin a) (Fin d) ℤ :=
    fun (i, _) j => if i = j then 1 else 0
  let V : Matrix (Fin d) (Fin d × Fin b) ℤ :=
    fun i (j, _) => if i = j then 1 else 0
  have hUV : U * V = blockTensor d a b := by
    ext i j
    rcases i with ⟨i, r⟩
    rcases j with ⟨j, s⟩
    change (∑ k : Fin d, U (i, r) k * V k (j, s)) =
      blockTensor d a b (i, r) (j, s)
    simp only [U, V, blockTensor]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        have hik : i ≠ k := fun h => hki h.symm
        simp [hik]
      · intro hi
        simp at hi
    · rw [Finset.sum_eq_zero]
      · simp [hij]
      · intro k _
        by_cases hik : i = k
        · subst hik
          simp [hij]
        · simp [hik]
  have hU : U.rank = d := by
    apply le_antisymm
    · simpa using Matrix.rank_le_card_width U
    · let r : Fin d → Fin d × Fin a := fun i => (i, ⟨0, ha⟩)
      let c : Fin d → Fin d := id
      have hsub : U.submatrix r c = 1 := by
        ext i j
        simp [Matrix.submatrix, U, r, c, Matrix.one_apply]
      have hle := Matrix.rank_submatrix_le U r c
      rw [hsub, Matrix.rank_one] at hle
      simpa using hle
  have hV : V.rank = d := by
    apply le_antisymm
    · simpa using Matrix.rank_le_card_height V
    · let r : Fin d → Fin d := id
      let c : Fin d → Fin d × Fin b := fun j => (j, ⟨0, hb⟩)
      have hsub : V.submatrix r c = 1 := by
        ext i j
        simp [Matrix.submatrix, V, r, c, Matrix.one_apply]
      have hle := Matrix.rank_submatrix_le V r c
      rw [hsub, Matrix.rank_one] at hle
      simpa using hle
  rw [← hUV]
  apply le_antisymm
  · simpa [hU] using Matrix.rank_mul_le_left U V
  · have hge := Matrix.rank_mul_ge U V
    simpa [hU, hV, Fintype.card_fin] using hge

/-- Zero-error special case of ATG Theorem 2.1 for the block tensor:
take `Y = Z = blockTensor d a b`, `G = E = 0`, and `ε = 0`.
The bounded rank is `d`, and the right side reduces to `d*q/(q+b) ≤ d`. -/
theorem blockTensor_zero_error_rank_bound (d a b q b_scale : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hq : 1 ≤ q) :
    ((1 - (0 : ℝ) ^ 2) * (d : ℝ) * (q : ℝ) - Real.log (1 + 0)) /
        ((q : ℝ) + (b_scale : ℝ)) ≤
      (Matrix.rank (blockTensor d a b : Matrix (Fin d × Fin a) (Fin d × Fin b) ℤ) : ℝ) := by
  rw [blockTensor_rank d a b ha hb]
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hbnon : (0 : ℝ) ≤ (b_scale : ℝ) := by positivity
  have hdnon : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hden : (0 : ℝ) < (q : ℝ) + (b_scale : ℝ) := by positivity
  rw [div_le_iff₀ hden]
  norm_num
  nlinarith

theorem blockTensor_eq_one_iff (d a b : ℕ)
    (x : Fin d × Fin a) (y : Fin d × Fin b) :
    blockTensor d a b x y = 1 ↔ x.1 = y.1 := by
  rcases x with ⟨i, r⟩
  rcases y with ⟨j, s⟩
  simp [blockTensor]

theorem blockTensor_row_eq_iff (d a b : ℕ) (hb : 0 < b)
    (i j : Fin d) (r s : Fin a) :
    blockTensor d a b (i, r) = blockTensor d a b (j, s) ↔ i = j := by
  constructor
  · intro h
    by_contra hij
    have hval := congrFun h (i, ⟨0, hb⟩)
    simp [blockTensor] at hval
    exact hij hval.symm
  · rintro rfl
    funext x
    simp [blockTensor]

theorem mem_blockRelationRect_iff_tensor (d a b : ℕ)
    (x : Fin d × Fin a) (y : Fin d × Fin b) :
    (x, y) ∈ blockRelationRect d a b ↔ blockTensor d a b x y = 1 := by
  rcases x with ⟨i, r⟩
  rcases y with ⟨j, s⟩
  simp [blockRelationRect, blockTensor]

def blockClose (d a : ℕ) (S : Set (Fin d × Fin a)) : Set (Fin d × Fin a) :=
  {x | ∃ y ∈ S, x.1 = y.1}

def blockImageRect (d a b : ℕ) (S : Set (Fin d × Fin a)) :
    Set (Fin d × Fin b) :=
  {y | ∃ x ∈ S, x.1 = y.1}

theorem blockClose_eq_relationImage (d a : ℕ) (S : Set (Fin d × Fin a)) :
    blockClose d a S = relationImage (blockRelation d a) S := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨y, hy, hxy.symm⟩
  · rintro ⟨y, hy, hyx⟩
    exact ⟨y, hy, hyx.symm⟩

theorem blockClose_monotone (d a : ℕ) : Monotone (blockClose d a) := by
  intro S T hST x hx
  rcases hx with ⟨y, hy, hxy⟩
  exact ⟨y, hST hy, hxy⟩

theorem blockClose_extensive (d a : ℕ) (S : Set (Fin d × Fin a)) :
    S ⊆ blockClose d a S := by
  intro x hx
  exact ⟨x, hx, rfl⟩

theorem blockClose_idempotent (d a : ℕ) (S : Set (Fin d × Fin a)) :
    blockClose d a (blockClose d a S) = blockClose d a S := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, hzy⟩, hxy⟩
    exact ⟨z, hz, hxy.trans hzy⟩
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem blockClose_union (d a : ℕ) (S T : Set (Fin d × Fin a)) :
    blockClose d a (S ∪ T) = blockClose d a S ∪ blockClose d a T := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    rcases hy with hyS | hyT
    · exact Or.inl ⟨y, hyS, hxy⟩
    · exact Or.inr ⟨y, hyT, hxy⟩
  · intro hx
    rcases hx with hS | hT
    · rcases hS with ⟨y, hy, hxy⟩
      exact ⟨y, Or.inl hy, hxy⟩
    · rcases hT with ⟨y, hy, hxy⟩
      exact ⟨y, Or.inr hy, hxy⟩

theorem blockClose_iUnion (d a : ℕ) {ι : Sort*}
    (S : ι → Set (Fin d × Fin a)) :
    blockClose d a (⋃ i, S i) = ⋃ i, blockClose d a (S i) := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    rw [Set.mem_iUnion] at hy
    rcases hy with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, y, hi, hxy⟩
  · intro hx
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨i, hi⟩
    rcases hi with ⟨y, hy, hxy⟩
    exact ⟨y, Set.mem_iUnion.mpr ⟨i, hy⟩, hxy⟩

theorem blockClose_empty (d a : ℕ) :
    blockClose d a (∅ : Set (Fin d × Fin a)) = ∅ := by
  ext x
  simp [blockClose]

theorem blockClose_eq_omegaReach (d a : ℕ) (S : Set (Fin d × Fin a)) :
    blockClose d a S = omegaReach (blockRelation d a) S := by
  apply Set.Subset.antisymm
  · rw [blockClose_eq_relationImage]
    intro y hy
    have hmono := relationImage_monotone (blockRelation d a)
      (subset_omegaReach (blockRelation d a) S) hy
    exact relationImage_omegaReach_subset (blockRelation d a) S hmono
  · apply omegaReach_least (blockRelation d a) S (blockClose d a S)
    · exact blockClose_extensive d a S
    · intro y hy
      rw [← blockClose_eq_relationImage d a (blockClose d a S)] at hy
      rwa [blockClose_idempotent] at hy

theorem blockImageRect_monotone (d a b : ℕ) :
    Monotone (blockImageRect d a b) := by
  intro S T hST y hy
  rcases hy with ⟨x, hx, hxy⟩
  exact ⟨x, hST hx, hxy⟩

theorem blockImageRect_union (d a b : ℕ)
    (S T : Set (Fin d × Fin a)) :
    blockImageRect d a b (S ∪ T) =
      blockImageRect d a b S ∪ blockImageRect d a b T := by
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    rcases hx with hxS | hxT
    · exact Or.inl ⟨x, hxS, hxy⟩
    · exact Or.inr ⟨x, hxT, hxy⟩
  · intro hy
    rcases hy with hS | hT
    · rcases hS with ⟨x, hx, hxy⟩
      exact ⟨x, Or.inl hx, hxy⟩
    · rcases hT with ⟨x, hx, hxy⟩
      exact ⟨x, Or.inr hx, hxy⟩

theorem blockImageRect_iUnion (d a b : ℕ) {ι : Sort*}
    (S : ι → Set (Fin d × Fin a)) :
    blockImageRect d a b (⋃ i, S i) =
      ⋃ i, blockImageRect d a b (S i) := by
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, x, hi, hxy⟩
  · intro hy
    rw [Set.mem_iUnion] at hy
    rcases hy with ⟨i, hi⟩
    rcases hi with ⟨x, hx, hxy⟩
    exact ⟨x, Set.mem_iUnion.mpr ⟨i, hx⟩, hxy⟩

theorem blockImageRect_empty (d a b : ℕ) :
    blockImageRect d a b (∅ : Set (Fin d × Fin a)) = ∅ := by
  ext y
  simp [blockImageRect]

def blockClosure (d a : ℕ) : ClosureOperator (Fin d × Fin a) where
  toFun := blockClose d a
  monotone' := blockClose_monotone d a
  extensive' := blockClose_extensive d a
  idempotent' := blockClose_idempotent d a

/-- Binary logarithm used for the shared-index dimension. -/
noncomputable def binaryLog (d : ℕ) : ℝ :=
  Real.log (d : ℝ) / Real.log 2

/-- ATG weighted wire length for the two-site block tensor:
`distance * log2 d` (singleton indices have zero cost). -/
noncomputable def blockCost (d : ℕ) (distance : ℝ) : ℝ :=
  distance * binaryLog d

theorem blockCost_eq (d : ℕ) (distance : ℝ) :
    blockCost d distance = distance * (Real.log (d : ℝ) / Real.log 2) := rfl

theorem blockCost_zero_distance (d : ℕ) : blockCost d 0 = 0 := by
  simp [blockCost]

theorem blockCost_dilate (d : ℕ) (t distance : ℝ) :
    blockCost d (t * distance) = t * blockCost d distance := by
  unfold blockCost
  ring

theorem blockCost_one (distance : ℝ) : blockCost 1 distance = 0 := by
  simp [blockCost, binaryLog]

theorem binaryLog_two : binaryLog 2 = 1 := by
  unfold binaryLog
  have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hcast]
  have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [h2]

theorem blockCost_two (distance : ℝ) : blockCost 2 distance = distance := by
  unfold blockCost
  rw [binaryLog_two]
  ring

theorem blockCost_mono_distance {d : ℕ} (hlog : 0 ≤ binaryLog d)
    {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) : blockCost d L₁ ≤ blockCost d L₂ := by
  unfold blockCost
  exact mul_le_mul_of_nonneg_right hL hlog

theorem binaryLog_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ binaryLog d := by
  unfold binaryLog
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnum : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hdR
  have hden : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_nonneg hnum (le_of_lt hden)

theorem blockCost_mono_distance_of_one_le {d : ℕ} (hd : 1 ≤ d)
    {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) : blockCost d L₁ ≤ blockCost d L₂ :=
  blockCost_mono_distance (binaryLog_nonneg hd) hL

/-- Half the convex-hull perimeter for the two-site block index:
the joint support has value `distance`, singleton supports have value 0. -/
noncomputable def twoSiteDelta (I : Finset (Fin 2)) (distance : ℝ) : ℝ :=
  if I = Finset.univ then distance else 0

noncomputable def twoSiteIndexCost (I : Finset (Fin 2)) (d : ℕ)
    (distance : ℝ) : ℝ :=
  twoSiteDelta I distance * binaryLog d

theorem twoSiteBlockIndexCost_eq (d a b : ℕ) (distance : ℝ) :
    twoSiteIndexCost Finset.univ d distance +
      twoSiteIndexCost ({0} : Finset (Fin 2)) a distance +
      twoSiteIndexCost ({1} : Finset (Fin 2)) b distance =
        blockCost d distance := by
  simp [twoSiteIndexCost, twoSiteDelta, blockCost]

theorem binaryLog_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    binaryLog (m * n) = binaryLog m + binaryLog n := by
  unfold binaryLog
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Nat.cast_mul, Real.log_mul hmR hnR]
  field_simp [h2]

theorem blockCost_tensorProduct {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (distance : ℝ) :
    blockCost (m * n) distance =
      blockCost m distance + blockCost n distance := by
  unfold blockCost
  rw [binaryLog_mul hm hn]
  ring

end HigherCost
