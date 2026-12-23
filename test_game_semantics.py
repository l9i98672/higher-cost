"""Tests for finite reachability/safety game semantics."""

import unittest

from game_semantics import (
    attractor,
    attractor_ranks,
    safety_region,
    winning_strategy,
)


class TestGameSemantics(unittest.TestCase):
    def test_attractor(self):
        graph = {0: (1,), 1: (1,), 2: (2,)}
        owners = {0: 0, 1: 1, 2: 0}
        region, steps = attractor(graph, owners, {2}, player=0)
        self.assertEqual(region, frozenset({2}))
        self.assertEqual(steps, 0)
        graph2 = {0: (2,), 1: (1,), 2: (2,)}
        region2, _ = attractor(graph2, owners, {2}, player=0)
        self.assertEqual(region2, frozenset({0, 2}))

    def test_attractor_exists_and_all_conditions(self):
        graph = {0: (1, 2), 1: (1,), 2: (2,)}
        owners = {0: 1, 1: 0, 2: 0}
        region, _ = attractor(graph, owners, {2}, player=0)
        # owner 1 at 0 requires all successors in the region; 1 is not.
        self.assertEqual(region, frozenset({2}))
        graph2 = {0: (1, 2), 1: (2,), 2: (2,)}
        region2, _ = attractor(graph2, owners, {2}, player=0)
        self.assertEqual(region2, frozenset({0, 1, 2}))
        region3, _ = attractor(graph, {0: 0, 1: 1, 2: 0}, {2}, player=0)
        self.assertEqual(region3, frozenset({0, 2}))

    def test_safety_is_complement_of_opponent_attractor(self):
        graph = {0: (1,), 1: (1,), 2: (2,)}
        owners = {0: 0, 1: 1, 2: 0}
        safe, _ = safety_region(graph, owners, {2}, player=0)
        self.assertEqual(safe, frozenset({0, 1}))
        safe2, _ = safety_region(graph, owners, {2}, player=1)
        self.assertEqual(safe2, frozenset({0, 1}))

    def test_validation(self):
        graph = {0: (0,)}
        with self.assertRaises(ValueError):
            attractor(graph, {0: 0}, {1}, player=0)
        with self.assertRaises(ValueError):
            attractor(graph, {0: 0}, {0}, max_steps=-1)

    def test_rank_decreasing_strategy(self):
        graph = {0: (1,), 1: (2,), 2: (2,)}
        owners = {0: 0, 1: 1, 2: 0}
        region, ranks = attractor_ranks(graph, owners, {2}, player=0)
        self.assertEqual(region, frozenset({0, 1, 2}))
        self.assertEqual(ranks, {2: 0, 1: 1, 0: 2})
        strategy = winning_strategy(graph, owners, {2}, player=0)
        self.assertEqual(strategy, {0: 1, 2: 2})
        self.assertLess(ranks[strategy[0]], ranks[0])


if __name__ == "__main__":
    unittest.main()
