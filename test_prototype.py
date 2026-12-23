"""Executable checks for the higher-cost finite prototype."""

import unittest

from prototype import (
    CostTower,
    cycle_states,
    iterate_to_fixed_point,
    omega_closure,
    omega_union,
    orbit,
    orbit_set,
    power_set_lift,
    tower,
)


class TestHigherCostPrototype(unittest.TestCase):
    def test_power_set_lift(self):
        op = lambda state: state | {len(state)}
        lifted = power_set_lift(op)
        family = frozenset({frozenset({1}), frozenset({1, 2})})
        self.assertEqual(
            lifted(family),
            frozenset({frozenset({1, 1}), frozenset({1, 2, 2})}),
        )

    def test_tower_levels(self):
        op = lambda state: frozenset({len(state)})
        levels = tower(op, 1)
        self.assertEqual(levels[0](frozenset({1, 2})), frozenset({2}))
        self.assertEqual(levels[1](frozenset({frozenset({1, 2})})), frozenset({frozenset({2})}))
        with self.assertRaises(ValueError):
            tower(op, -1)

    def test_orbit_cycle(self):
        op = lambda state: {(next(iter(state)) + 1) % 3}
        result = orbit(op, {0}, max_steps=10)
        self.assertFalse(result.limit_reached)
        self.assertEqual(result.cycle_start, 0)
        self.assertEqual(result.cycle_length, 3)

    def test_omega_union_monotone(self):
        op = lambda state: state | {0}
        union, _, stabilized = omega_union(op, {1, 2}, max_steps=10)
        self.assertTrue(stabilized)
        self.assertEqual(union, frozenset({0, 1, 2}))

    def test_iterate_to_fixed_point(self):
        op = lambda state: state | {0}
        result = iterate_to_fixed_point(op, {1, 2}, max_steps=10)
        self.assertTrue(result.stabilized)
        self.assertEqual(result.value, frozenset({0, 1, 2}))
        self.assertEqual(result.steps, 1)

    def test_iterate_detects_nonconverging_cycle(self):
        op = lambda state: frozenset({1 - next(iter(state))})
        result = iterate_to_fixed_point(op, {0}, max_steps=3)
        self.assertFalse(result.stabilized)
        self.assertEqual(len(result.states), 4)

    def test_omega_closure(self):
        op = lambda state: {(x + 1) % 3 for x in state}
        result = omega_closure(op, {0}, max_steps=10)
        self.assertTrue(result.stabilized)
        self.assertEqual(result.value, frozenset({0, 1, 2}))
        self.assertEqual(result.steps, 2)

    def test_nonmonotone_complement_cycles(self):
        universe = frozenset({False, True})
        op = lambda state: universe - state
        result = orbit(op, {True}, max_steps=10)
        self.assertEqual(result.cycle_start, 0)
        self.assertEqual(result.cycle_length, 2)
        self.assertEqual(
            orbit_set(op, {True}, max_steps=10),
            frozenset({frozenset({False}), frozenset({True})}),
        )
        self.assertEqual(
            cycle_states(op, {True}, max_steps=10),
            (frozenset({True}), frozenset({False})),
        )

    def test_cost_tower_levels(self):
        base = lambda state: frozenset({len(state)})
        tower = CostTower(base)
        start = frozenset({0, 1})
        self.assertEqual(tower.apply(0, start), frozenset({2}))
        self.assertEqual(
            tower.apply(1, frozenset({start})),
            frozenset({frozenset({2})}),
        )
        self.assertEqual(
            tower.apply(2, frozenset({frozenset({start})})),
            frozenset({frozenset({frozenset({2})})}),
        )
        self.assertEqual(
            tower.iterate(1, frozenset({start}), 2),
            frozenset({frozenset({1})}),
        )
        with self.assertRaises(ValueError):
            tower.iterate(0, start, -1)


if __name__ == "__main__":
    unittest.main()
