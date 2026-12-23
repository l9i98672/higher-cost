import Mathlib

/-!
# Finite inflationary closure of a set operator

This is the first Lean formalization in the `higher-cost` project.  For a
finite type `α`, an operator `F : Finset α → Finset α` and the inflation
`inflate F X = X ∪ F X`, the orbit from any set is eventually constant.
If `F` is monotone, the stable set is contained in every post-fixed set
containing the start, i.e. it is the least post-fixed set.

These are finite facts.  No claim is made about transfinite iteration on an
infinite complete lattice or about halting of arbitrary Turing-computable
rules.
-/

namespace HigherCost

/-- The inflationary lift `X ↦ X ∪ F X` of a set operator. -/
def inflate {α : Type*} [DecidableEq α] (F : Finset α → Finset α) (S : Finset α) :
    Finset α :=
  S ∪ F S

private lemma iterate_subset_of_inflationary {α : Type*} [DecidableEq α]
    {f : Finset α → Finset α}
    (hf : ∀ X, X ⊆ f X) (S : Finset α) {m n : ℕ} (hmn : m ≤ n) :
    f^[m] S ⊆ f^[n] S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 : f^[m] S ⊆ f^[m + k] S := ih
      have h2 : f^[m + k] S ⊆ f (f^[m + k] S) := hf _
      have h3 : f (f^[m + k] S) = f^[m + (k + 1)] S := by
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
      rw [← h3]
      exact h1.trans h2

/-- The inflationary orbit of any finite-set operator is eventually fixed. -/
theorem finite_inflate_eventually_fixed {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset α → Finset α) (S : Finset α) :
    ∃ n : ℕ, (inflate F)^[n + 1] S = (inflate F)^[n] S := by
  obtain ⟨i, j, hij, hEq⟩ :=
    Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ => ((inflate F)^[n]) S)
  have hf : ∀ X : Finset α, X ⊆ inflate F X := by
    intro X
    rw [inflate]
    exact Finset.subset_union_left
  have hrepeat : ∀ {i j : ℕ}, i < j →
      (inflate F)^[i] S = (inflate F)^[j] S →
      (inflate F)^[i + 1] S = (inflate F)^[i] S := by
    intro i j hlt h
    have hstep : (inflate F)^[i] S ⊆ (inflate F)^[i + 1] S :=
      iterate_subset_of_inflationary hf S (Nat.le_succ i)
    have hlater : (inflate F)^[i + 1] S ⊆ (inflate F)^[j] S :=
      iterate_subset_of_inflationary hf S (Nat.succ_le_of_lt hlt)
    apply Finset.Subset.antisymm
    · rw [h]; exact hlater
    · exact hstep
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i, hrepeat hlt hEq⟩
  · exact ⟨j, hrepeat hgt hEq.symm⟩

/-- For monotone `F`, the stable inflationary set is the least post-fixed set
containing the start. -/
theorem finite_inflate_least_postfixed {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset α → Finset α) (hF : Monotone F) (S Y : Finset α)
    (hSY : S ⊆ Y) (hFY : F Y ⊆ Y) :
    ∃ n : ℕ,
      (inflate F)^[n] S ⊆ Y ∧
      (inflate F)^[n + 1] S = (inflate F)^[n] S ∧
      F ((inflate F)^[n] S) ⊆ (inflate F)^[n] S := by
  obtain ⟨n, hn⟩ := finite_inflate_eventually_fixed F S
  have hle : ∀ m : ℕ, (inflate F)^[m] S ⊆ Y := by
    intro m
    induction m with
    | zero => simpa using hSY
    | succ m ih =>
        rw [Function.iterate_succ_apply', inflate]
        exact Finset.union_subset ih ((hF ih).trans hFY)
  refine ⟨n, hle n, hn, ?_⟩
  have hX : inflate F ((inflate F)^[n] S) = (inflate F)^[n] S := by
    calc
      inflate F ((inflate F)^[n] S) = (inflate F)^[n + 1] S :=
        (Function.iterate_succ_apply' (inflate F) n S).symm
      _ = (inflate F)^[n] S := hn
  have hUX : (inflate F)^[n] S ∪ F ((inflate F)^[n] S) = (inflate F)^[n] S := hX
  have hsub : F ((inflate F)^[n] S) ⊆
      (inflate F)^[n] S ∪ F ((inflate F)^[n] S) := Finset.subset_union_right
  rwa [hUX] at hsub

/-- A monotone operator on a finite set lattice has a least fixed point,
and the inflationary iteration from `∅` reaches it. -/
theorem finite_monotone_least_fixed_point {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset α → Finset α) (hF : Monotone F) :
    ∃ X : Finset α, F X = X ∧ ∀ Y : Finset α, F Y = Y → X ⊆ Y := by
  obtain ⟨n, hn⟩ := finite_inflate_eventually_fixed F (∅ : Finset α)
  let X : Finset α := (inflate F)^[n] ∅
  have hX : inflate F X = X := by
    dsimp [X]
    calc
      inflate F ((inflate F)^[n] ∅) = (inflate F)^[n + 1] ∅ :=
        (Function.iterate_succ_apply' (inflate F) n ∅).symm
      _ = (inflate F)^[n] ∅ := hn
  have hpost : F X ⊆ X := by
    have hUX : X ∪ F X = X := hX
    have hsub : F X ⊆ X ∪ F X := Finset.subset_union_right
    rwa [hUX] at hsub
  have hleast : ∀ Y : Finset α, F Y ⊆ Y → X ⊆ Y := by
    intro Y hFY
    have hle : ∀ m : ℕ, (inflate F)^[m] ∅ ⊆ Y := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Function.iterate_succ_apply', inflate]
          exact Finset.union_subset ih ((hF ih).trans hFY)
    exact hle n
  have hFX : X ⊆ F X := hleast (F X) (hF hpost)
  refine ⟨X, Finset.Subset.antisymm hpost hFX, ?_⟩
  intro Y hFY
  exact hleast Y (by rw [hFY])

end HigherCost
