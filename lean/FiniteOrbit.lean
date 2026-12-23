import Mathlib

/-!
# Every finite-set operator has an eventually periodic orbit

This is the finite-state boundary of the higher-cost project: on a finite
underlying type, every self-map of the finite-set lattice is eventually
periodic.  There is no infinite non-repeating orbit in this setting.
-/

namespace HigherCost

private lemma iterate_eq_of_lt_period {α : Type*} (f : α → α) {s : α} {i j : ℕ}
    (hij : i < j) (h : f^[i] s = f^[j] s) :
    ∀ n : ℕ, i ≤ n → f^[n + (j - i)] s = f^[n] s := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hk : f^[i + k] s = f^[j + k] s := by
    calc
      f^[i + k] s = f^[k] (f^[i] s) := by
        rw [Nat.add_comm i k, Function.iterate_add_apply]
      _ = f^[k] (f^[j] s) := by rw [h]
      _ = f^[j + k] s := by
        rw [Nat.add_comm j k, Function.iterate_add_apply]
  have hidx : i + k + (j - i) = j + k := by omega
  rw [hidx]
  exact hk.symm

theorem finite_cost_operator_eventually_periodic {α : Type*} [Fintype α] [DecidableEq α]
    (op : Finset α → Finset α) (S : Finset α) :
    ∃ μ p : ℕ, 0 < p ∧ ∀ n : ℕ, μ ≤ n → op^[n + p] S = op^[n] S := by
  obtain ⟨i, j, hij, hEq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (op^[n]) S)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨i, j - i, by omega, ?_⟩
    exact iterate_eq_of_lt_period op hlt hEq
  · refine ⟨j, i - j, by omega, ?_⟩
    exact iterate_eq_of_lt_period op hgt hEq.symm

end HigherCost
