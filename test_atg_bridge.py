"""Tests for the block-equivalence ATG bridge."""

import math
import unittest

from atg_bridge import (
    block_atg_cost,
    block_atg_cost_rect,
    block_cost_from_blocks,
    block_index_structure,
    block_index_structure_rect,
    block_operator,
    block_relation,
    block_relation_matrix,
    block_relation_rect,
    is_block_closure_operator,
    kron,
    shared_index_tensor,
)
from atg_probe import fixed_basis_block_ones, local_basis_representability


class TestATGBridge(unittest.TestCase):
    def test_block_relation_is_shared_index_pattern(self):
        for n, a in [(2, 1), (4, 2), (6, 3), (6, 1), (6, 6)]:
            relation = block_relation(n, a)
            matrix = [[int((i, j) in relation) for j in range(n)] for i in range(n)]
            self.assertIn(a, fixed_basis_block_ones(matrix))
            self.assertTrue(local_basis_representability(matrix)["rank_divides_n"])

    def test_cost_formula(self):
        n, a = 6, 2
        self.assertAlmostEqual(block_atg_cost(n, a, 2.5), 2.5 * math.log2(3))
        self.assertAlmostEqual(block_cost_from_blocks(n, a, 2.5), 2.5 * math.log2(3))
        structure = block_index_structure(n, a)
        self.assertEqual(structure["joint"], ((0, 1), 3))
        self.assertEqual(structure["left"], ((0,), 2))
        self.assertEqual(structure["right"], ((1,), 2))

    def test_operator_is_block_closure(self):
        apply = block_operator(6, 2)
        self.assertEqual(apply({0}), frozenset({0, 1}))
        self.assertEqual(apply({0, 3}), frozenset({0, 1, 2, 3}))
        self.assertEqual(apply({}), frozenset())
        self.assertTrue(is_block_closure_operator(6, 2, [{0}, {0, 3}, {5}, set()]))

    def test_identity_and_universal_relations(self):
        # a=1: identity relation; a=n: universal relation.
        self.assertAlmostEqual(block_atg_cost(4, 1, 1.0), math.log2(4))
        self.assertAlmostEqual(block_atg_cost(4, 4, 1.0), 0.0)
        self.assertEqual(block_operator(4, 1)({0, 2}), frozenset({0, 2}))
        self.assertEqual(block_operator(4, 4)({0, 2}), frozenset({0, 1, 2, 3}))

    def test_validation(self):
        with self.assertRaises(ValueError):
            block_relation(5, 2)
        with self.assertRaises(ValueError):
            block_relation(4, 0)

    def test_rectangular_block_relation(self):
        relation = block_relation_rect(6, 9, 2, 3)
        self.assertEqual(relation, block_relation_rect(6, 9, 2, 3))
        # One row block meets exactly its three column vertices.
        from atg_toy import relation_image
        self.assertEqual(relation_image(relation, {0}), frozenset({0, 1, 2}))
        self.assertEqual(
            relation_image(relation, {0, 3}),
            frozenset({0, 1, 2, 3, 4, 5}),
        )
        self.assertAlmostEqual(
            block_atg_cost_rect(6, 9, 2, 3, 2.0), 2.0 * math.log2(3)
        )
        self.assertEqual(
            block_index_structure_rect(6, 9, 2, 3)["right"], ((1,), 3)
        )
        with self.assertRaises(ValueError):
            block_relation_rect(6, 8, 2, 4)

    def test_kronecker_construction_equals_block_matrix(self):
        self.assertEqual(kron([[1, 0], [0, 1]], [[1, 1]]),
                         [[1, 1, 0, 0], [0, 0, 1, 1]])
        for d, left, right in [(1, 2, 2), (2, 2, 3), (3, 1, 2)]:
            self.assertEqual(
                shared_index_tensor(d, left, right),
                block_relation_matrix(d * left, d * right, left, right),
            )


if __name__ == "__main__":
    unittest.main()
