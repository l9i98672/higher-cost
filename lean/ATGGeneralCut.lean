import Mathlib
import ATGGeneralY

/-!
# General-cut reduction for ATG Theorem 2.1 (p.6)

An arbitrary cut `S1 | S2` of a product of shared indices on an arbitrary finite
site set `X`. It extends `ATG.GeneralY` (`rank_bound_of_block_embedding`) to the
full cut decomposition of shared-index products.
-/

open Matrix
open Classical
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ATG.GeneralCut

open ATG.RankBound
open ATG.Assembly
open ATG.GeneralY

/-! ## 1. Shared-index families on an arbitrary finite site set -/

section GeneralCut

variable {X ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]

/-- A family of shared indices on a finite site set `X`: each index `ν : ι` has a
nonempty support `supp ν : Finset X` and a positive dimension `dim ν`. -/
structure SharedFamily (X ι : Type*) where
  supp : ι → Finset X
  dim : ι → ℕ
  supp_nonempty : ∀ ν, (supp ν).Nonempty
  dim_pos : ∀ ν, 0 < dim ν

/-- Local basis at a site `x`: one coordinate in `Fin (dim ν)` for every shared
index `ν` whose support contains `x`. -/
abbrev Loc (F : SharedFamily X ι) (x : X) : Type _ :=
  (ν : {ν : ι // x ∈ F.supp ν}) → Fin (F.dim ν.1)

/-- Basis of the `S1`-side of a cut. -/
abbrev RowIdx (F : SharedFamily X ι) (S1 : Finset X) : Type _ :=
  (x : {x : X // x ∈ S1}) → Loc F x.1

/-- Basis of the `S2`-side of a cut. -/
abbrev ColIdx (F : SharedFamily X ι) (S2 : Finset X) : Type _ :=
  (x : {x : X // x ∈ S2}) → Loc F x.1

/-- A shared index crosses the cut when its support meets both sides. -/
def Crossing (F : SharedFamily X ι) (S1 S2 : Finset X) (ν : ι) : Prop :=
  (F.supp ν ∩ S1).Nonempty ∧ (F.supp ν ∩ S2).Nonempty

abbrev Int1Idx (F : SharedFamily X ι) (S1 : Finset X) : Type _ :=
  {ν : ι // F.supp ν ⊆ S1}

abbrev Int2Idx (F : SharedFamily X ι) (S2 : Finset X) : Type _ :=
  {ν : ι // F.supp ν ⊆ S2}

abbrev CrossIdx (F : SharedFamily X ι) (S1 S2 : Finset X) : Type _ :=
  {ν : ι // Crossing F S1 S2 ν}

/-- Assignments of values to the internal-site-1 indices. -/
abbrev Int1Assign (F : SharedFamily X ι) (S1 : Finset X) : Type _ :=
  (ν : Int1Idx F S1) → Fin (F.dim ν.1)

/-- Assignments of values to the internal-site-2 indices. -/
abbrev Int2Assign (F : SharedFamily X ι) (S2 : Finset X) : Type _ :=
  (ν : Int2Idx F S2) → Fin (F.dim ν.1)

/-- Assignments of values to the crossing indices. -/
abbrev CrossAssign (F : SharedFamily X ι) (S1 S2 : Finset X) : Type _ :=
  (ν : CrossIdx F S1 S2) → Fin (F.dim ν.1)

variable (F : SharedFamily X ι) {S1 S2 : Finset X}

lemma mem_S1_or_mem_S2 (hcover : S1 ∪ S2 = Finset.univ) (x : X) :
    x ∈ S1 ∨ x ∈ S2 := by
  have h : x ∈ S1 ∪ S2 := by rw [hcover]; exact Finset.mem_univ x
  exact Finset.mem_union.mp h

lemma mem_S2_of_not_mem_S1 (hcover : S1 ∪ S2 = Finset.univ) {x : X} (hx : x ∉ S1) :
    x ∈ S2 :=
  (mem_S1_or_mem_S2 hcover x).resolve_left hx

lemma mem_S1_of_not_mem_S2 (hcover : S1 ∪ S2 = Finset.univ) {x : X} (hx : x ∉ S2) :
    x ∈ S1 :=
  (mem_S1_or_mem_S2 hcover x).resolve_right hx

lemma not_mem_S1_of_mem_S2 (hdisj : Disjoint S1 S2) {x : X} (hx : x ∈ S2) : x ∉ S1 :=
  fun h => (Finset.disjoint_left.mp hdisj h) hx

lemma not_mem_S2_of_mem_S1 (hdisj : Disjoint S1 S2) {x : X} (hx : x ∈ S1) : x ∉ S2 :=
  fun h => (Finset.disjoint_right.mp hdisj h) hx

lemma supp_inter_nonempty_of_subset {ν : ι} {S : Finset X} (hν : F.supp ν ⊆ S) :
    (F.supp ν ∩ S).Nonempty := by
  obtain ⟨x, hx⟩ := F.supp_nonempty ν
  exact ⟨x, Finset.mem_inter.mpr ⟨hx, hν hx⟩⟩

lemma crossing_of_mem_S1_of_not_subset (hcover : S1 ∪ S2 = Finset.univ)
    {ν : ι} {x : X} (hx : x ∈ F.supp ν) (hxS : x ∈ S1) (hsub : ¬ F.supp ν ⊆ S1) :
    Crossing F S1 S2 ν := by
  refine ⟨⟨x, Finset.mem_inter.mpr ⟨hx, hxS⟩⟩, ?_⟩
  obtain ⟨y, hy, hyS1⟩ := Finset.not_subset.mp hsub
  exact ⟨y, Finset.mem_inter.mpr ⟨hy, mem_S2_of_not_mem_S1 hcover hyS1⟩⟩

lemma crossing_of_mem_S2_of_not_subset (hcover : S1 ∪ S2 = Finset.univ)
    {ν : ι} {x : X} (hx : x ∈ F.supp ν) (hxS : x ∈ S2) (hsub : ¬ F.supp ν ⊆ S2) :
    Crossing F S1 S2 ν := by
  refine ⟨?_, ⟨x, Finset.mem_inter.mpr ⟨hx, hxS⟩⟩⟩
  obtain ⟨y, hy, hyS2⟩ := Finset.not_subset.mp hsub
  exact ⟨y, Finset.mem_inter.mpr ⟨hy, mem_S1_of_not_mem_S2 hcover hyS2⟩⟩

/-! ## 2. The cut value and the cut flattening -/

/-- Value of the shared index `ν` at site `x ∈ supp ν`: read from the row
assignment if `x ∈ S1`, otherwise from the column assignment. -/
noncomputable def cutValue {S1 S2 : Finset X} (hcover : S1 ∪ S2 = Finset.univ)
    (ρ : RowIdx F S1) (κ : ColIdx F S2) (ν : ι) (x : X) (hx : x ∈ F.supp ν) :
    Fin (F.dim ν) :=
  if h1 : x ∈ S1 then ρ ⟨x, h1⟩ ⟨ν, hx⟩
  else κ ⟨x, mem_S2_of_not_mem_S1 hcover h1⟩ ⟨ν, hx⟩

lemma cutValue_of_mem_S1 {S1 S2 : Finset X} (hcover : S1 ∪ S2 = Finset.univ)
    (ρ : RowIdx F S1) (κ : ColIdx F S2) (ν : ι) (x : X) (hx : x ∈ F.supp ν)
    (hxS : x ∈ S1) :
    cutValue F hcover ρ κ ν x hx = ρ ⟨x, hxS⟩ ⟨ν, hx⟩ := by
  simp only [cutValue, dite_eq_left hxS]

lemma cutValue_of_mem_S2 {S1 S2 : Finset X} (hdisj : Disjoint S1 S2)
    (hcover : S1 ∪ S2 = Finset.univ)
    (ρ : RowIdx F S1) (κ : ColIdx F S2) (ν : ι) (x : X) (hx : x ∈ F.supp ν)
    (hxS : x ∈ S2) :
    cutValue F hcover ρ κ ν x hx = κ ⟨x, hxS⟩ ⟨ν, hx⟩ := by
  have hnot : x ∉ S1 := not_mem_S1_of_mem_S2 hdisj hxS
  simp only [cutValue, dite_eq_right hnot]

/-- Flattening of the product `∏_ν D_{supp ν}(dim ν)` across the cut `S1 | S2`:
the entry at `(ρ, κ)` is `1` iff for every index `ν`, the values of `ν` at all
sites of `supp ν` (read from the appropriate side) coincide. -/
noncomputable def cutFlattening {S1 S2 : Finset X} (hcover : S1 ∪ S2 = Finset.univ) :
    Matrix (RowIdx F S1) (ColIdx F S2) ℝ :=
  fun ρ κ => if (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
      cutValue F hcover ρ κ ν x hx = j) then (1 : ℝ) else 0

@[simp] lemma cutFlattening_apply {S1 S2 : Finset X} (hcover : S1 ∪ S2 = Finset.univ)
    (ρ : RowIdx F S1) (κ : ColIdx F S2) :
    cutFlattening F hcover ρ κ =
      if (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
          cutValue F hcover ρ κ ν x hx = j) then (1 : ℝ) else 0 := rfl

/-! ## 3. Row and column consistency -/

/-- A chosen representative site in `supp ν ∩ S1`. -/
noncomputable def rowRep (S1 : Finset X) (ν : ι) (h : (F.supp ν ∩ S1).Nonempty) : X :=
  Classical.choose h

lemma rowRep_mem (S1 : Finset X) (ν : ι) (h : (F.supp ν ∩ S1).Nonempty) :
    rowRep F S1 ν h ∈ F.supp ν ∧ rowRep F S1 ν h ∈ S1 :=
  Finset.mem_inter.mp (Classical.choose_spec h)

/-- The common value of the row assignment `ρ` on `supp ν ∩ S1`, read at the
chosen representative site. -/
noncomputable def rowValue (S1 : Finset X) (ρ : RowIdx F S1) (ν : ι)
    (h : (F.supp ν ∩ S1).Nonempty) : Fin (F.dim ν) :=
  ρ ⟨rowRep F S1 ν h, (rowRep_mem F S1 ν h).2⟩ ⟨ν, (rowRep_mem F S1 ν h).1⟩

/-- The row assignment `ρ` is consistent on `S1` iff each shared index's
coordinates on `S1` all agree with `rowValue`. -/
noncomputable def RowOK (S1 : Finset X) (ρ : RowIdx F S1) : Prop :=
  ∀ (ν : ι) (h : (F.supp ν ∩ S1).Nonempty) (x : X) (hx : x ∈ F.supp ν ∩ S1),
    ρ ⟨x, (Finset.mem_inter.mp hx).2⟩ ⟨ν, (Finset.mem_inter.mp hx).1⟩ =
      rowValue F S1 ρ ν h

/-- A chosen representative site in `supp ν ∩ S2`. -/
noncomputable def colRep (S2 : Finset X) (ν : ι) (h : (F.supp ν ∩ S2).Nonempty) : X :=
  Classical.choose h

lemma colRep_mem (S2 : Finset X) (ν : ι) (h : (F.supp ν ∩ S2).Nonempty) :
    colRep F S2 ν h ∈ F.supp ν ∧ colRep F S2 ν h ∈ S2 :=
  Finset.mem_inter.mp (Classical.choose_spec h)

/-- The common value of the column assignment `κ` on `supp ν ∩ S2`. -/
noncomputable def colValue (S2 : Finset X) (κ : ColIdx F S2) (ν : ι)
    (h : (F.supp ν ∩ S2).Nonempty) : Fin (F.dim ν) :=
  κ ⟨colRep F S2 ν h, (colRep_mem F S2 ν h).2⟩ ⟨ν, (colRep_mem F S2 ν h).1⟩

/-- The column assignment `κ` is consistent on `S2`. -/
noncomputable def ColOK (S2 : Finset X) (κ : ColIdx F S2) : Prop :=
  ∀ (ν : ι) (h : (F.supp ν ∩ S2).Nonempty) (x : X) (hx : x ∈ F.supp ν ∩ S2),
    κ ⟨x, (Finset.mem_inter.mp hx).2⟩ ⟨ν, (Finset.mem_inter.mp hx).1⟩ =
      colValue F S2 κ ν h

/-- (G1a) A row which is not consistent on `S1` is an all-zero row of the cut
flattening. -/
lemma cutFlattening_eq_zero_of_not_rowOK {S1 S2 : Finset X}
    (hcover : S1 ∪ S2 = Finset.univ) {ρ : RowIdx F S1} (hρ : ¬ RowOK F S1 ρ)
    (κ : ColIdx F S2) :
    cutFlattening F hcover ρ κ = 0 := by
  rw [cutFlattening_apply]
  have hnot : ¬ (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
      cutValue F hcover ρ κ ν x hx = j) := by
    intro H
    apply hρ
    intro ν h x hx
    obtain ⟨j, hj⟩ := H ν
    have hx' := Finset.mem_inter.mp hx
    have h1 := hj x hx'.1
    rw [cutValue_of_mem_S1 F hcover ρ κ ν x hx'.1 hx'.2] at h1
    have hrep := rowRep_mem F S1 ν h
    have h2 := hj (rowRep F S1 ν h) hrep.1
    rw [cutValue_of_mem_S1 F hcover ρ κ ν (rowRep F S1 ν h) hrep.1 hrep.2] at h2
    change ρ ⟨x, hx'.2⟩ ⟨ν, hx'.1⟩ = ρ ⟨rowRep F S1 ν h, hrep.2⟩ ⟨ν, hrep.1⟩
    exact h1.trans h2.symm
  rw [ite_eq_right hnot]

/-- (G1b) A column which is not consistent on `S2` is an all-zero column. -/
lemma cutFlattening_eq_zero_of_not_colOK {S1 S2 : Finset X}
    (hdisj : Disjoint S1 S2) (hcover : S1 ∪ S2 = Finset.univ)
    (ρ : RowIdx F S1) {κ : ColIdx F S2} (hκ : ¬ ColOK F S2 κ) :
    cutFlattening F hcover ρ κ = 0 := by
  rw [cutFlattening_apply]
  have hnot : ¬ (∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
      cutValue F hcover ρ κ ν x hx = j) := by
    intro H
    apply hκ
    intro ν h x hx
    obtain ⟨j, hj⟩ := H ν
    have hx' := Finset.mem_inter.mp hx
    have h1 := hj x hx'.1
    rw [cutValue_of_mem_S2 F hdisj hcover ρ κ ν x hx'.1 hx'.2] at h1
    have hrep := colRep_mem F S2 ν h
    have h2 := hj (colRep F S2 ν h) hrep.1
    rw [cutValue_of_mem_S2 F hdisj hcover ρ κ ν (colRep F S2 ν h) hrep.1 hrep.2] at h2
    change κ ⟨x, hx'.2⟩ ⟨ν, hx'.1⟩ = κ ⟨colRep F S2 ν h, hrep.2⟩ ⟨ν, hrep.1⟩
    exact h1.trans h2.symm
  rw [ite_eq_right hnot]

/-! ## 4. Admissible rows and columns: equivalences with assignments -/

/-- Map a consistent row to its assignments of the internal-`S1` indices and the
crossing indices. -/
noncomputable def rowOKToRight {S1 S2 : Finset X} (ρ : RowIdx F S1) :
    Int1Assign F S1 × CrossAssign F S1 S2 :=
  (fun ν => rowValue F S1 ρ ν.1 (supp_inter_nonempty_of_subset F ν.2),
   fun ν => rowValue F S1 ρ ν.1 ν.2.1)

/-- Build a consistent row from assignments of the internal-`S1` indices and the
crossing indices. -/
noncomputable def rowOKRaw {S1 S2 : Finset X} (hcover : S1 ∪ S2 = Finset.univ)
    (a : Int1Assign F S1) (c : CrossAssign F S1 S2) : RowIdx F S1 :=
  fun x ν =>
    if hsub : F.supp ν.1 ⊆ S1 then a ⟨ν.1, hsub⟩
    else c ⟨ν.1, crossing_of_mem_S1_of_not_subset F hcover ν.2 x.2 hsub⟩

lemma rowOKRaw_ok {S1 S2 : Finset X} (hcover : S1 ∪ S2 = Finset.univ)
    (a : Int1Assign F S1) (c : CrossAssign F S1 S2) :
    RowOK F S1 (rowOKRaw F hcover a c) := by
  intro ν h x hx
  by_cases hsub : F.supp ν ⊆ S1
  · simp [rowValue, rowOKRaw, hsub]
  · simp [rowValue, rowOKRaw, hsub]

/-- Map a consistent column to its assignments of the internal-`S2` indices and
the crossing indices. -/
noncomputable def colOKToRight {S1 S2 : Finset X} (κ : ColIdx F S2) :
    Int2Assign F S2 × CrossAssign F S1 S2 :=
  (fun ν => colValue F S2 κ ν.1 (supp_inter_nonempty_of_subset F ν.2),
   fun ν => colValue F S2 κ ν.1 ν.2.2)

/-- Build a consistent column from assignments of the internal-`S2` indices and
the crossing indices. -/
noncomputable def colOKRaw {S1 S2 : Finset X} (hcover : S1 ∪ S2 = Finset.univ)
    (a : Int2Assign F S2) (c : CrossAssign F S1 S2) : ColIdx F S2 :=
  fun x ν =>
    if hsub : F.supp ν.1 ⊆ S2 then a ⟨ν.1, hsub⟩
    else c ⟨ν.1, crossing_of_mem_S2_of_not_subset F hcover ν.2 x.2 hsub⟩

lemma colOKRaw_ok {S1 S2 : Finset X} (hcover : S1 ∪ S2 = Finset.univ)
    (a : Int2Assign F S2) (c : CrossAssign F S1 S2) :
    ColOK F S2 (colOKRaw F hcover a c) := by
  intro ν h x hx
  by_cases hsub : F.supp ν ⊆ S2
  · simp [colValue, colOKRaw, hsub]
  · simp [colValue, colOKRaw, hsub]

/-- (G2a) Consistent rows are exactly pairs of assignments of the internal-`S1`
indices and the crossing indices. -/
noncomputable def rowOK_equiv {S1 S2 : Finset X} (hdisj : Disjoint S1 S2)
    (hcover : S1 ∪ S2 = Finset.univ) :
    {ρ : RowIdx F S1 // RowOK F S1 ρ} ≃ Int1Assign F S1 × CrossAssign F S1 S2 where
  toFun ρ := rowOKToRight F ρ.1
  invFun ac := ⟨rowOKRaw F hcover ac.1 ac.2, rowOKRaw_ok F hcover ac.1 ac.2⟩
  left_inv ρ := by
    apply Subtype.ext
    funext x ν
    have hρ : RowOK F S1 ρ.1 := ρ.2
    by_cases hsub : F.supp ν.1 ⊆ S1
    · have hmem : x.1 ∈ F.supp ν.1 ∩ S1 := Finset.mem_inter.mpr ⟨ν.2, x.2⟩
      have h := hρ ν.1 (supp_inter_nonempty_of_subset F hsub) x.1 hmem
      change rowOKRaw F hcover (rowOKToRight F ρ.1).1 (rowOKToRight F ρ.1).2 x ν = ρ.1 x ν
      simp only [rowOKRaw, dite_eq_left hsub, rowOKToRight]
      exact h.symm
    · have hmem : x.1 ∈ F.supp ν.1 ∩ S1 := Finset.mem_inter.mpr ⟨ν.2, x.2⟩
      have h := hρ ν.1 (crossing_of_mem_S1_of_not_subset F hcover ν.2 x.2 hsub).1 x.1 hmem
      change rowOKRaw F hcover (rowOKToRight F ρ.1).1 (rowOKToRight F ρ.1).2 x ν = ρ.1 x ν
      simp only [rowOKRaw, dite_eq_right hsub, rowOKToRight]
      exact h.symm
  right_inv ac := by
    rcases ac with ⟨a, c⟩
    apply Prod.ext
    · funext ν
      simp [rowOKToRight, rowOKRaw, rowValue, ν.2]
    · funext ν
      have hsub : ¬ F.supp ν.1 ⊆ S1 := by
        intro hs
        obtain ⟨y, hy⟩ := ν.2.2
        have hy' := Finset.mem_inter.mp hy
        exact (Finset.disjoint_left.mp hdisj (hs hy'.1)) hy'.2
      simp [rowOKToRight, rowOKRaw, rowValue, hsub]

/-- (G2b) Consistent columns are exactly pairs of assignments of the internal-`S2`
indices and the crossing indices. -/
noncomputable def colOK_equiv {S1 S2 : Finset X} (hdisj : Disjoint S1 S2)
    (hcover : S1 ∪ S2 = Finset.univ) :
    {κ : ColIdx F S2 // ColOK F S2 κ} ≃ Int2Assign F S2 × CrossAssign F S1 S2 where
  toFun κ := colOKToRight F κ.1
  invFun ac := ⟨colOKRaw F hcover ac.1 ac.2, colOKRaw_ok F hcover ac.1 ac.2⟩
  left_inv κ := by
    apply Subtype.ext
    funext x ν
    have hκ : ColOK F S2 κ.1 := κ.2
    by_cases hsub : F.supp ν.1 ⊆ S2
    · have hmem : x.1 ∈ F.supp ν.1 ∩ S2 := Finset.mem_inter.mpr ⟨ν.2, x.2⟩
      have h := hκ ν.1 (supp_inter_nonempty_of_subset F hsub) x.1 hmem
      change colOKRaw F hcover (colOKToRight F κ.1).1 (colOKToRight F κ.1).2 x ν = κ.1 x ν
      simp only [colOKRaw, dite_eq_left hsub, colOKToRight]
      exact h.symm
    · have hmem : x.1 ∈ F.supp ν.1 ∩ S2 := Finset.mem_inter.mpr ⟨ν.2, x.2⟩
      have h := hκ ν.1 (crossing_of_mem_S2_of_not_subset F hcover ν.2 x.2 hsub).2 x.1 hmem
      change colOKRaw F hcover (colOKToRight F κ.1).1 (colOKToRight F κ.1).2 x ν = κ.1 x ν
      simp only [colOKRaw, dite_eq_right hsub, colOKToRight]
      exact h.symm
  right_inv ac := by
    rcases ac with ⟨a, c⟩
    apply Prod.ext
    · funext ν
      simp [colOKToRight, colOKRaw, colValue, ν.2]
    · funext ν
      have hsub : ¬ F.supp ν.1 ⊆ S2 := by
        intro hs
        obtain ⟨y, hy⟩ := ν.2.1
        have hy' := Finset.mem_inter.mp hy
        exact (Finset.disjoint_left.mp hdisj hy'.2) (hs hy'.1)
      simp [colOKToRight, colOKRaw, colValue, hsub]

/-! ## 5. On admissible rows and columns the flattening is `J ⊗ I_C` -/

lemma cutFlattening_eq_one_iff {S1 S2 : Finset X} (hdisj : Disjoint S1 S2)
    (hcover : S1 ∪ S2 = Finset.univ) {ρ : RowIdx F S1} {κ : ColIdx F S2}
    (hρ : RowOK F S1 ρ) (hκ : ColOK F S2 κ) :
    cutFlattening F hcover ρ κ = 1 ↔
      (fun ν : CrossIdx F S1 S2 => rowValue F S1 ρ ν.1 ν.2.1) =
      (fun ν : CrossIdx F S1 S2 => colValue F S2 κ ν.1 ν.2.2) := by
  constructor
  · intro hEq
    funext ν
    have hP : ∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
        cutValue F hcover ρ κ ν x hx = j := by
      by_contra hnot
      have hzero : cutFlattening F hcover ρ κ = 0 := by
        rw [cutFlattening_apply, ite_eq_right hnot]
      rw [hzero] at hEq
      norm_num at hEq
    obtain ⟨j, hj⟩ := hP ν.1
    have hrow_mem := rowRep_mem F S1 ν.1 ν.2.1
    have hrow : rowValue F S1 ρ ν.1 ν.2.1 = j := by
      have h := hj (rowRep F S1 ν.1 ν.2.1) hrow_mem.1
      rw [cutValue_of_mem_S1 F hcover ρ κ ν.1 (rowRep F S1 ν.1 ν.2.1) hrow_mem.1 hrow_mem.2] at h
      exact h
    have hcol_mem := colRep_mem F S2 ν.1 ν.2.2
    have hcol : colValue F S2 κ ν.1 ν.2.2 = j := by
      have h := hj (colRep F S2 ν.1 ν.2.2) hcol_mem.1
      rw [cutValue_of_mem_S2 F hdisj hcover ρ κ ν.1 (colRep F S2 ν.1 ν.2.2) hcol_mem.1 hcol_mem.2] at h
      exact h
    rw [hrow, hcol]
  · intro hcross
    rw [cutFlattening_apply]
    have hP : ∀ ν : ι, ∃ j : Fin (F.dim ν), ∀ x (hx : x ∈ F.supp ν),
        cutValue F hcover ρ κ ν x hx = j := by
      intro ν
      by_cases h1 : (F.supp ν ∩ S1).Nonempty
      · by_cases h2 : (F.supp ν ∩ S2).Nonempty
        · refine ⟨rowValue F S1 ρ ν h1, ?_⟩
          intro x hx
          by_cases hxS : x ∈ S1
          · rw [cutValue_of_mem_S1 F hcover ρ κ ν x hx hxS]
            exact hρ ν h1 x (Finset.mem_inter.mpr ⟨hx, hxS⟩)
          · have hxS2 : x ∈ S2 := mem_S2_of_not_mem_S1 hcover hxS
            rw [cutValue_of_mem_S2 F hdisj hcover ρ κ ν x hx hxS2]
            rw [hκ ν h2 x (Finset.mem_inter.mpr ⟨hx, hxS2⟩)]
            exact (congrFun hcross ⟨ν, ⟨h1, h2⟩⟩).symm
        · refine ⟨rowValue F S1 ρ ν h1, ?_⟩
          intro x hx
          by_cases hxS : x ∈ S1
          · rw [cutValue_of_mem_S1 F hcover ρ κ ν x hx hxS]
            exact hρ ν h1 x (Finset.mem_inter.mpr ⟨hx, hxS⟩)
          · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, mem_S2_of_not_mem_S1 hcover hxS⟩⟩ h2
      · have hx0 : (F.supp ν ∩ S2).Nonempty := by
          obtain ⟨x, hx⟩ := F.supp_nonempty ν
          rcases mem_S1_or_mem_S2 hcover x with hxS | hxS
          · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, hxS⟩⟩ h1
          · exact ⟨x, Finset.mem_inter.mpr ⟨hx, hxS⟩⟩
        refine ⟨colValue F S2 κ ν hx0, ?_⟩
        intro x hx
        have hxS2 : x ∈ S2 := by
          by_contra hnot
          exact h1 ⟨x, Finset.mem_inter.mpr ⟨hx, mem_S1_of_not_mem_S2 hcover hnot⟩⟩
        rw [cutValue_of_mem_S2 F hdisj hcover ρ κ ν x hx hxS2]
        exact hκ ν hx0 x (Finset.mem_inter.mpr ⟨hx, hxS2⟩)
    rw [ite_eq_left hP]

/-- (G3) On consistent rows and columns, the cut flattening is the block matrix
`J ⊗ I_C`: its entry is `1` iff the crossing assignments of `ρ` and `κ` agree. -/
theorem cutFlattening_on_OK {S1 S2 : Finset X} (hdisj : Disjoint S1 S2)
    (hcover : S1 ∪ S2 = Finset.univ)
    {ρ : RowIdx F S1} {κ : ColIdx F S2} (hρ : RowOK F S1 ρ) (hκ : ColOK F S2 κ) :
    cutFlattening F hcover ρ κ =
      if (rowOK_equiv F hdisj hcover ⟨ρ, hρ⟩).2 =
         (colOK_equiv F hdisj hcover ⟨κ, hκ⟩).2 then (1 : ℝ) else 0 := by
  have hiff := cutFlattening_eq_one_iff F hdisj hcover hρ hκ
  by_cases hc : (rowOK_equiv F hdisj hcover ⟨ρ, hρ⟩).2 =
      (colOK_equiv F hdisj hcover ⟨κ, hκ⟩).2
  · rw [ite_eq_left hc]
    apply hiff.mpr
    simpa [rowOK_equiv, rowOKToRight, colOK_equiv, colOKToRight] using hc
  · rw [ite_eq_right hc]
    by_contra hne
    have hval : cutFlattening F hcover ρ κ = 1 := by
      have h01 : cutFlattening F hcover ρ κ = 0 ∨ cutFlattening F hcover ρ κ = 1 := by
        rw [cutFlattening_apply]
        split_ifs <;> simp
      rcases h01 with h | h
      · exact absurd h hne
      · exact h
    apply hc
    have hc' := hiff.mp hval
    simpa [rowOK_equiv, rowOKToRight, colOK_equiv, colOKToRight] using hc'

/-! ## 6. General-cut Theorem 2.1 -/

/-- **ATG Theorem 2.1 (p.6) for an arbitrary cut.**  Let `F` be a family of
shared indices on a finite site set `X`, and let `S1 ⊔ S2 = X` be a cut.  The
flattening of `Y = ∏_ν D_{supp ν}(dim ν)` across the cut is `cutFlattening`.
If `Z, G` have the same shape and satisfy the entrywise `2^{-b}ℤ` / `2^qℤ`
hypotheses, and `‖Y - (Z+G)‖_F ≤ ε ‖Y‖_F`, then the rank `R` of the flattening
of `Z` satisfies
`R ≥ (1-ε²) r (q - log₂(1+ε/√(1-ε²)))/(q+b)`
with `r = ∏_{ν crossing} d_ν` (the cardinality of `CrossAssign F S1 S2`). -/
theorem rank_bound_generalCut (F : SharedFamily X ι) {S1 S2 : Finset X}
    (hdisj : Disjoint S1 S2) (hcover : S1 ∪ S2 = Finset.univ)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (RowIdx F S1) (ColIdx F S2) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (cutFlattening F hcover - (Z + G))) ≤
      ε * Real.sqrt (frobSq (cutFlattening F hcover))) :
    (1 - ε ^ 2) * (Fintype.card (CrossAssign F S1 S2) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  classical
  let eRow : Int1Assign F S1 × CrossAssign F S1 S2 → RowIdx F S1 :=
    fun x => ((rowOK_equiv F hdisj hcover).symm x).1
  let eCol : Int2Assign F S2 × CrossAssign F S1 S2 → ColIdx F S2 :=
    fun y => ((colOK_equiv F hdisj hcover).symm y).1
  have heRow : Function.Injective eRow := by
    intro x y hxy
    have hsub : (rowOK_equiv F hdisj hcover).symm x = (rowOK_equiv F hdisj hcover).symm y := by
      apply Subtype.ext
      exact hxy
    have h := congrArg (fun z => rowOK_equiv F hdisj hcover z) hsub
    simpa using h
  have heCol : Function.Injective eCol := by
    intro x y hxy
    have hsub : (colOK_equiv F hdisj hcover).symm x = (colOK_equiv F hdisj hcover).symm y := by
      apply Subtype.ext
      exact hxy
    have h := congrArg (fun z => colOK_equiv F hdisj hcover z) hsub
    simpa using h
  have : Nonempty (Int1Assign F S1) := ⟨fun ν => ⟨0, F.dim_pos ν.1⟩⟩
  have : Nonempty (Int2Assign F S2) := ⟨fun ν => ⟨0, F.dim_pos ν.1⟩⟩
  have hYoutRow : ∀ (r : RowIdx F S1) (c : ColIdx F S2), r ∉ Set.range eRow →
      cutFlattening F hcover r c = 0 := by
    intro r c hr
    apply cutFlattening_eq_zero_of_not_rowOK F hcover
    intro hρ
    apply hr
    refine ⟨rowOKToRight F r, ?_⟩
    simp only [eRow]
    have h1 : (rowOK_equiv F hdisj hcover) ⟨r, hρ⟩ = rowOKToRight F r := rfl
    rw [← h1, Equiv.symm_apply_apply]
  have hYoutCol : ∀ (r : RowIdx F S1) (c : ColIdx F S2), c ∉ Set.range eCol →
      cutFlattening F hcover r c = 0 := by
    intro r c hc
    apply cutFlattening_eq_zero_of_not_colOK F hdisj hcover
    intro hκ
    apply hc
    refine ⟨colOKToRight F c, ?_⟩
    simp only [eCol]
    have h1 : (colOK_equiv F hdisj hcover) ⟨c, hκ⟩ = colOKToRight F c := rfl
    rw [← h1, Equiv.symm_apply_apply]
  have hYin : ∀ (x : Int1Assign F S1 × CrossAssign F S1 S2)
      (y : Int2Assign F S2 × CrossAssign F S1 S2),
      cutFlattening F hcover (eRow x) (eCol y) = if x.2 = y.2 then (1 : ℝ) else 0 := by
    intro x y
    have hρ : RowOK F S1 (eRow x) := ((rowOK_equiv F hdisj hcover).symm x).2
    have hκ : ColOK F S2 (eCol y) := ((colOK_equiv F hdisj hcover).symm y).2
    rw [cutFlattening_on_OK F hdisj hcover hρ hκ]
    have hrow : (rowOK_equiv F hdisj hcover ⟨eRow x, hρ⟩) = x := by
      change (rowOK_equiv F hdisj hcover) ((rowOK_equiv F hdisj hcover).symm x) = x
      exact Equiv.apply_symm_apply _ _
    have hcol : (colOK_equiv F hdisj hcover ⟨eCol y, hκ⟩) = y := by
      change (colOK_equiv F hdisj hcover) ((colOK_equiv F hdisj hcover).symm y) = y
      exact Equiv.apply_symm_apply _ _
    rw [hrow, hcol]
  exact rank_bound_of_block_embedding eRow eCol heRow heCol hq hε0 hε1
    hYoutRow hYoutCol hYin hZ hG hE

/-- General-cut Theorem 2.1 with `r` displayed as the explicit product
`∏_{ν crossing} dim ν`. -/
theorem rank_bound_generalCut_prod (F : SharedFamily X ι) {S1 S2 : Finset X}
    (hdisj : Disjoint S1 S2) (hcover : S1 ∪ S2 = Finset.univ)
    {b q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Z G : Matrix (RowIdx F S1) (ColIdx F S2) ℝ}
    (hZ : ∀ i j, ∃ k : ℤ, Z i j = (k : ℝ) / (2 : ℝ) ^ b)
    (hG : ∀ i j, ∃ k : ℤ, G i j = (k : ℝ) * (2 : ℝ) ^ q)
    (hE : Real.sqrt (frobSq (cutFlattening F hcover - (Z + G))) ≤
      ε * Real.sqrt (frobSq (cutFlattening F hcover))) :
    (1 - ε ^ 2) * ((∏ ν : CrossIdx F S1 S2, F.dim ν.1 : ℕ) : ℝ) *
        ((q : ℝ) - Real.log (1 + ε / Real.sqrt (1 - ε ^ 2)) / Real.log 2) /
          ((q : ℝ) + (b : ℝ)) ≤
      (Matrix.rank Z : ℝ) := by
  classical
  have h := rank_bound_generalCut F hdisj hcover hq hε0 hε1 hZ hG hE
  rwa [card_pi_fin (fun ν : CrossIdx F S1 S2 => F.dim ν.1)] at h

end GeneralCut

end ATG.GeneralCut
