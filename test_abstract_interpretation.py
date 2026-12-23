"""Tests for the interval abstraction prototype."""

import unittest

from abstract_interpretation import (
    alpha,
    abstract_operator,
    gamma,
    in_galois_relation,
    interval_le,
    is_sound_step,
)


class TestIntervalAbstraction(unittest.TestCase):
    def test_alpha_gamma(self):
        self.assertIsNone(alpha([]))
        self.assertEqual(alpha([0, 2]), (0, 2))
        self.assertEqual(gamma(None), frozenset())
        self.assertEqual(gamma((0, 2)), frozenset({0, 1, 2}))
        with self.assertRaises(ValueError):
            gamma((2, 0))

    def test_galois_relation(self):
        states = [frozenset(), frozenset({0}), frozenset({1, 2}), frozenset({0, 2})]
        intervals = [None, (0, 0), (0, 1), (1, 1), (2, 3)]
        for state in states:
            for interval in intervals:
                self.assertEqual(
                    in_galois_relation(state, interval),
                    interval_le(alpha(state), interval),
                )

    def test_abstract_operator(self):
        operator = lambda state: {x + 1 for x in state}
        self.assertEqual(abstract_operator(operator, (0, 2)), (1, 3))
        self.assertEqual(abstract_operator(operator, None), None)
        self.assertTrue(is_sound_step(operator, {0, 2}))
        closure = lambda state: state | {0}
        self.assertTrue(is_sound_step(closure, {1, 2}))
        self.assertEqual(abstract_operator(closure, (1, 2)), (0, 2))


if __name__ == "__main__":
    unittest.main()
