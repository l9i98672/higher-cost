import Mathlib
import PowerSetLift

/-!
# A dependent power-set tower

Starting with finite sets, `PowerTower` builds successive finite-power-set
levels.  `liftAt` lifts a base operator through the tower, and
`iteratedSingleton` records the singleton family at every level.
-/

namespace HigherCost

universe u

/-- `PowerTower β 0 = β`, `PowerTower β (n+1) = Finset (PowerTower β n)`. -/
abbrev PowerTower (β : Type u) : ℕ → Type u
  | 0 => β
  | n + 1 => Finset (PowerTower β n)

variable {α : Type u} [DecidableEq α]

instance powerTowerDecidableEq (n : ℕ) : DecidableEq (PowerTower (Finset α) n) := by
  induction n with
  | zero => exact inferInstance
  | succ n ih => exact inferInstance

/-- Lift a finite-set operator through `n` power-set levels. -/
def liftAt (F : Finset α → Finset α) :
    (n : ℕ) → PowerTower (Finset α) n → PowerTower (Finset α) n
  | 0 => F
  | 1 => liftOperator F
  | n + 2 => liftOperator (liftAt F (n + 1))

@[simp] theorem liftAt_zero (F : Finset α → Finset α) :
    liftAt F 0 = F := rfl

theorem liftAt_one (F : Finset α → Finset α) :
    liftAt F 1 = liftOperator F := rfl

theorem liftAt_add_two (F : Finset α → Finset α) (n : ℕ) :
    liftAt F (n + 2) = liftOperator (liftAt F (n + 1)) := rfl

/-- The singleton family at level `n`. -/
def iteratedSingleton (S : Finset α) :
    (n : ℕ) → PowerTower (Finset α) n
  | 0 => S
  | 1 => ({S} : Finset (Finset α))
  | n + 2 => ({iteratedSingleton S (n + 1)} : Finset (PowerTower (Finset α) (n + 1)))

theorem liftAt_iteratedSingleton (F : Finset α → Finset α) (S : Finset α)
    (n : ℕ) :
    liftAt F n (iteratedSingleton S n) = iteratedSingleton (F S) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero =>
          simp [liftAt_one, iteratedSingleton, liftOperator]
      | succ m =>
          simp [liftAt_add_two, iteratedSingleton, liftOperator_apply, ih]

end HigherCost
