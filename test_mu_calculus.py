"""Tests for the finite modal mu-calculus prototype."""

import unittest

from mu_calculus import Box, Const, Diamond, Gfp, Inter, Lfp, Union, Var, evaluate


class TestMuCalculus(unittest.TestCase):
    def test_lfp_reachability(self):
        graph = {0: (1,), 1: (1,), 2: (2,)}
        target = Const(frozenset({2}))
        formula = Lfp("X", Union(target, Diamond(Var("X"))))
        self.assertEqual(evaluate(formula, graph, graph), frozenset({2}))
        graph2 = {0: (2,), 1: (1,), 2: (2,)}
        self.assertEqual(evaluate(formula, graph2, graph2), frozenset({0, 2}))

    def test_gfp_safety(self):
        graph = {0: (1,), 1: (1,), 2: (2,)}
        formula = Gfp("Y", Inter(Const(frozenset({0, 1})), Box(Var("Y"))))
        self.assertEqual(evaluate(formula, graph, graph), frozenset({0, 1}))

    def test_nested_game_attractor(self):
        graph = {0: (1,), 1: (2,), 2: (2,)}
        target = Const(frozenset({2}))
        at_zero = Const(frozenset({0}))
        at_one = Const(frozenset({1}))
        body = Union(
            target,
            Union(
                Inter(at_zero, Diamond(Var("X"))),
                Inter(at_one, Box(Var("X"))),
            ),
        )
        formula = Lfp("X", body)
        self.assertEqual(evaluate(formula, graph, graph), frozenset({0, 1, 2}))

    def test_validation(self):
        graph = {0: (0,)}
        with self.assertRaises(ValueError):
            evaluate(Var("free"), graph, graph)
        with self.assertRaises(ValueError):
            evaluate(Const(frozenset({1})), graph, graph)


if __name__ == "__main__":
    unittest.main()
