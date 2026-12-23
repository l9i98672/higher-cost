"""Tests for the finite orbit decision procedure."""

import unittest

from finite_decision import decide_finite_orbit


class TestFiniteDecision(unittest.TestCase):
    def test_complement_cycle(self):
        universe = frozenset({False, True})
        op = lambda state: universe - state
        result = decide_finite_orbit(op, {True}, universe=universe)
        self.assertEqual(result.universe_size, 2)
        self.assertEqual(result.bound, 4)
        self.assertEqual(result.orbit.cycle_start, 0)
        self.assertEqual(result.orbit.cycle_length, 2)
        self.assertFalse(result.orbit.limit_reached)

    def test_closure_fixed_point(self):
        universe = frozenset({0, 1, 2})
        op = lambda state: state | {0}
        result = decide_finite_orbit(op, {1, 2}, universe=universe)
        self.assertEqual(result.orbit.cycle_start, 1)
        self.assertEqual(result.orbit.cycle_length, 1)
        self.assertEqual(result.orbit.states[-1], frozenset({0, 1, 2}))

    def test_validation(self):
        universe = frozenset({0, 1})
        with self.assertRaises(ValueError):
            decide_finite_orbit(lambda state: state, {2}, universe=universe)
        with self.assertRaises(ValueError):
            decide_finite_orbit(lambda state: {2}, {0}, universe=universe)


if __name__ == "__main__":
    unittest.main()
