"""Tests for the small ATG/relation toy."""

import math
import unittest

from atg_toy import (
    boolean_compose,
    boolean_power,
    delta,
    finite_reachability,
    relation_image,
    weighted_wire_length,
)


class TestATGToy(unittest.TestCase):
    def test_triangle_and_square_delta(self):
        triangle = [(0.0, 0.0), (1.0, 0.0), (0.5, math.sqrt(3) / 2)]
        self.assertAlmostEqual(delta(triangle), 1.5)
        square = [(0.0, 0.0), (1.0, 0.0), (1.0, 1.0), (0.0, 1.0)]
        self.assertAlmostEqual(delta(square), 2.0)
        self.assertAlmostEqual(delta([(0.0, 0.0), (3.0, 4.0)]), 5.0)
        self.assertEqual(delta([(-1.0, 2.0)]), 0.0)

    def test_weighted_wire_length(self):
        triangle = [(0.0, 0.0), (1.0, 0.0), (0.5, math.sqrt(3) / 2)]
        self.assertAlmostEqual(
            weighted_wire_length(triangle, {"shared": ((0, 1, 2), 2)}), 1.5
        )
        self.assertAlmostEqual(
            weighted_wire_length(triangle, {"wire": ((0, 1), 2)}), 1.0
        )
        with self.assertRaises(ValueError):
            weighted_wire_length(triangle, {"bad": ((0, 9), 2)})
        with self.assertRaises(ValueError):
            weighted_wire_length(triangle, {"bad": ((0, 1), 0)})

    def test_boolean_relation_power_and_reachability(self):
        relation = frozenset({(0, 1), (1, 2), (2, 2)})
        self.assertEqual(boolean_power(relation, 2), frozenset({(0, 2), (1, 2), (2, 2)}))
        self.assertEqual(
            boolean_compose(frozenset({(0, 1)}), frozenset({(1, 2)})),
            frozenset({(0, 2)}),
        )
        self.assertEqual(
            finite_reachability(relation),
            frozenset({(0, 1), (0, 2), (1, 2), (2, 2)}),
        )
        self.assertEqual(relation_image(relation, {0}), frozenset({1}))
        self.assertEqual(relation_image(relation, {0, 1}), frozenset({1, 2}))

    def test_validation(self):
        relation = frozenset({(0, 1)})
        with self.assertRaises(ValueError):
            boolean_power(relation, -1)


if __name__ == "__main__":
    unittest.main()
