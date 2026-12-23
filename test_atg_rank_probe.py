"""Sanity tests for the ATG Theorem 2.1 rank-bound probe."""

import unittest

from atg_rank_probe import rank, run_probe, theorem_bound


class TestATGRankProbe(unittest.TestCase):
    def test_rank(self):
        self.assertEqual(rank([[1, 0], [0, 1]]), 2)
        self.assertEqual(rank([[1, 1], [1, 1]]), 1)
        self.assertEqual(rank([[1, 1, 0], [0, 1, 1], [0, 0, 0]]), 2)

    def test_bound_positive_for_small_error(self):
        self.assertGreater(theorem_bound(1, 1, 1, 0.25), 0)

    def test_probe_checks_examples(self):
        result = run_probe(seeds_per_case=2, use_high_error=True)
        self.assertGreater(result["checked"], 0)
        self.assertEqual(result["checked"], result["passed"])
        self.assertEqual(result["cases"], 108)


if __name__ == "__main__":
    unittest.main()
