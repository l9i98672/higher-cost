"""Tests for the finite 2-site shared-index representation probe."""

import unittest

from atg_probe import (
    fixed_basis_block_ones,
    local_basis_representability,
    probe,
    rank,
)


class TestATGProbe(unittest.TestCase):
    def test_rank(self):
        self.assertEqual(rank([[1, 0], [0, 1]]), 2)
        self.assertEqual(rank([[1, 1], [1, 1]]), 1)
        self.assertEqual(rank([[1, 1, 0], [0, 1, 1], [0, 0, 0]]), 2)

    def test_fixed_basis_patterns(self):
        self.assertEqual(fixed_basis_block_ones([[1, 0], [0, 1]]), [1])
        self.assertEqual(fixed_basis_block_ones([[1, 1], [1, 1]]), [2])
        self.assertEqual(
            fixed_basis_block_ones([[1, 1, 0, 0], [1, 1, 0, 0],
                                    [0, 0, 1, 1], [0, 0, 1, 1]]),
            [2],
        )
        self.assertEqual(fixed_basis_block_ones([[1, 0], [1, 0]]), [])

    def test_local_basis_rank_obstruction(self):
        # n=3, rank=2: rank does not divide n.
        bad = [[1, 1, 0], [0, 1, 1], [0, 0, 0]]
        self.assertEqual(local_basis_representability(bad),
                         {"n": 3, "rank": 2, "rank_divides_n": False})
        good = [[1, 0, 0], [0, 0, 0], [0, 0, 0]]
        self.assertTrue(local_basis_representability(good)["rank_divides_n"])

    def test_small_probe_counts(self):
        result = probe(2)
        self.assertEqual(result["total"], 16)
        # I_2 and J_2 are the two fixed-basis products.
        self.assertEqual(result["fixed_basis"], 2)
        self.assertEqual(result["local_basis"], result["total"] - 1)  # zero excluded


if __name__ == "__main__":
    unittest.main()
