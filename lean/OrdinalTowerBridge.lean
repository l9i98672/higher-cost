import Mathlib
import PowerTower
import OrdinalTower

/-!
# Finite power tower inside the ordinal tower

`powerTowerToOrdinal` maps each finite `PowerTower β n` into the nth
successor level of the raw `OrdinalTower`.  The base is lifted by `ULift`;
the successor step maps a `Finset` elementwise.
-/

namespace HigherCost

universe u

noncomputable def powerTowerToOrdinal (β : Type u) :
    (n : ℕ) → PowerTower β n → OrdinalTower β (n : Ordinal.{u})
  | 0, x => by
      have h0 : ((0 : ℕ) : Ordinal.{u}) = 0 := by simp
      rw [h0, ordinalTower_zero]
      exact ULift.up x
  | n + 1, s => by
      classical
      have hcast : ((n + 1 : ℕ) : Ordinal.{u}) = (n : Ordinal.{u}) + 1 := by
        simp
      rw [hcast, ordinalTower_add_one]
      exact s.image (powerTowerToOrdinal β n)

noncomputable def powerTowerMap {α : Type u} [DecidableEq α]
    (F : Finset α → Finset α) :
    (n : ℕ) → PowerTower (Finset α) n → PowerTower (Finset α) n
  | 0, x => F x
  | n + 1, s => s.image (powerTowerMap F n)

theorem powerTowerMap_eq_liftAt {α : Type u} [DecidableEq α]
    (F : Finset α → Finset α) :
    ∀ n : ℕ, powerTowerMap F n = liftAt F n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero => rfl
      | succ m =>
          change (fun s : PowerTower (Finset α) (m + 2) =>
            s.image (powerTowerMap F (m + 1))) = liftAt F (m + 2)
          rw [ih]
          rfl

theorem powerTowerMap_iteratedSingleton {α : Type u} [DecidableEq α]
    (F : Finset α → Finset α) (S : Finset α) :
    ∀ n : ℕ,
      powerTowerMap F n (iteratedSingleton S n) = iteratedSingleton (F S) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero =>
          simp [powerTowerMap, iteratedSingleton]
      | succ m =>
          change (iteratedSingleton S (m + 2)).image (powerTowerMap F (m + 1)) =
            iteratedSingleton (F S) (m + 2)
          simp [iteratedSingleton, ih]

theorem powerTowerMap_comp {α : Type u} [DecidableEq α]
    (F G : Finset α → Finset α) :
    ∀ n : ℕ,
      powerTowerMap (F ∘ G) n = (powerTowerMap F n) ∘ (powerTowerMap G n) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      funext s
      simp [powerTowerMap, Function.comp_apply, Finset.image_image, ih]

theorem powerTowerMap_id {α : Type u} [DecidableEq α] :
    ∀ n : ℕ,
      powerTowerMap (id : Finset α → Finset α) n = id := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      funext s
      simp [powerTowerMap, ih]

end HigherCost
