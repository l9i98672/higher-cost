import Mathlib

/-!
# A raw ordinal-indexed type tower

This is a first construction of a type family indexed by an ordinal:

- at `0` it is a lifted copy of the base type;
- at a successor it applies `Finset`;
- at a limit ordinal it takes a tagged union (`Sigma`) of all earlier levels.

It is a type-level tower, not yet a lifted cost operator or a tower of
canonical inclusions: limit levels are `Sigma` encodings, and the finite
`PowerTower` remains the executable finite tower.
-/

namespace HigherCost

universe u

private theorem cast_injective' {A B : Sort (u + 1)} (h : A = B) :
    Function.Injective (cast h) := by
  subst h
  intro x y hxy
  exact hxy

noncomputable def OrdinalTower (β : Type u) (o : Ordinal.{u}) : Type (u + 1) :=
  Ordinal.limitRecOn (motive := fun _ : Ordinal.{u} => Type (u + 1)) o
    (ULift.{u + 1, u} β)
    (fun _a previous => Finset previous)
    (fun a _ha rec => Sigma (fun b : Set.Iio a => rec b.1 b.2))

@[simp]
theorem ordinalTower_zero (β : Type u) :
    OrdinalTower β 0 = ULift.{u + 1, u} β := by
  simp [OrdinalTower]

@[simp]
theorem ordinalTower_add_one (β : Type u) (a : Ordinal.{u}) :
    OrdinalTower β (a + 1) = Finset (OrdinalTower β a) := by
  simp [OrdinalTower]

theorem ordinalTower_limit (β : Type u) (a : Ordinal.{u})
    (ha : Order.IsSuccLimit a) :
    OrdinalTower β a = Sigma (fun b : Set.Iio a => OrdinalTower β b.1) := by
  simp [OrdinalTower, ha]

/-- Canonical singleton map into the next finite-power-set level. -/
noncomputable def ordinalTowerSucc (β : Type u) (a : Ordinal.{u})
    (x : OrdinalTower β a) : OrdinalTower β (a + 1) := by
  rw [ordinalTower_add_one]
  exact ({x} : Finset (OrdinalTower β a))

theorem ordinalTowerSucc_injective (β : Type u) (a : Ordinal.{u}) :
    Function.Injective (ordinalTowerSucc β a) := by
  intro x y h
  have h' : ({x} : Finset (OrdinalTower β a)) = {y} := by
    simpa [ordinalTowerSucc] using h
  exact Finset.singleton_inj.mp h'

/-- Tagged inclusion of an earlier level into a limit level. -/
noncomputable def ordinalTowerLimitIncl (β : Type u) {a : Ordinal.{u}}
    (ha : Order.IsSuccLimit a) (b : Set.Iio a) :
    OrdinalTower β b.1 → OrdinalTower β a :=
  fun x => cast (ordinalTower_limit β a ha).symm (Sigma.mk b x)

theorem ordinalTowerLimitIncl_injective (β : Type u) {a : Ordinal.{u}}
    (ha : Order.IsSuccLimit a) (b : Set.Iio a) :
    Function.Injective (ordinalTowerLimitIncl β ha b) := by
  intro x y h
  have hcast : cast (ordinalTower_limit β a ha).symm
      (Sigma.mk b x) = cast (ordinalTower_limit β a ha).symm (Sigma.mk b y) := h
  have h2 := cast_injective' (ordinalTower_limit β a ha).symm hcast
  exact eq_of_heq (Sigma.mk.inj h2).2

/-- Lift a base map through every level of the ordinal tower. -/
noncomputable def ordinalTowerMap (β : Type u) (f : β → β) (o : Ordinal.{u}) :
    OrdinalTower β o → OrdinalTower β o :=
  Ordinal.limitRecOn
    (motive := fun o : Ordinal.{u} => OrdinalTower β o → OrdinalTower β o) o
    (fun x => by
      let x' : ULift.{u + 1, u} β := cast (ordinalTower_zero β) x
      exact cast (ordinalTower_zero β).symm (ULift.up (f x'.down)))
    (fun a mapA s => by
      classical
      let s' : Finset (OrdinalTower β a) := cast (ordinalTower_add_one β a) s
      exact cast (ordinalTower_add_one β a).symm (s'.image mapA))
    (fun a ha rec x => by
      let x' : Sigma (fun b : Set.Iio a => OrdinalTower β b.1) :=
        cast (ordinalTower_limit β a ha) x
      exact cast (ordinalTower_limit β a ha).symm
        (Sigma.mk x'.1 (rec x'.1.1 x'.1.2 x'.2)))

noncomputable def ordinalTowerMapSucc (β : Type u) (f : β → β) (a : Ordinal.{u}) :
    OrdinalTower β (a + 1) → OrdinalTower β (a + 1) := by
  classical
  exact fun x => cast (ordinalTower_add_one β a).symm
    ((cast (ordinalTower_add_one β a) x).image (ordinalTowerMap β f a))

theorem ordinalTowerMap_add_one (β : Type u) (f : β → β) (a : Ordinal.{u}) :
    ordinalTowerMap β f (a + 1) = ordinalTowerMapSucc β f a := by
  funext x
  simp [ordinalTowerMap, ordinalTowerMapSucc]

theorem ordinalTowerMap_cast (β : Type u) (f : β → β) {a b : Ordinal.{u}}
    (h : a = b) (x : OrdinalTower β a) :
    ordinalTowerMap β f b
        (cast (congrArg (fun o : Ordinal.{u} => OrdinalTower β o) h) x) =
      cast (congrArg (fun o : Ordinal.{u} => OrdinalTower β o) h)
        (ordinalTowerMap β f a x) := by
  subst h
  rfl

noncomputable def ordinalTowerMapZero (β : Type u) (f : β → β) :
    OrdinalTower β 0 → OrdinalTower β 0 :=
  fun x => cast (ordinalTower_zero β).symm
    (ULift.up (f (cast (ordinalTower_zero β) x).down))

theorem ordinalTowerMap_zero (β : Type u) (f : β → β) :
    ordinalTowerMap β f 0 = ordinalTowerMapZero β f := by
  funext x
  simp [ordinalTowerMap, ordinalTowerMapZero]

end HigherCost
