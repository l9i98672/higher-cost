"""Tests for the finite Definition 5.1 witness checker."""

import unittest
from fractions import Fraction
from pathlib import Path
import sys

from atg_compare import (
    check_witness,
    direct_sum_copies,
    dyadic_height,
    kron,
    matrix_height,
    matmul,
    restrict,
    tensor_power,
)


class TestATGCompare(unittest.TestCase):
    def test_dyadic_height(self):
        self.assertEqual(dyadic_height(Fraction(1, 2)), 1)
        self.assertEqual(dyadic_height(Fraction(3, 2)), 1)
        self.assertEqual(dyadic_height(Fraction(1, 4)), 2)
        self.assertEqual(dyadic_height(Fraction(5)), 3)
        self.assertIsNone(dyadic_height(Fraction(1, 3)))
        self.assertEqual(matrix_height([[Fraction(1, 2), Fraction(0)]]), 1)

    def test_tensor_power_and_kron(self):
        identity = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        self.assertEqual(tensor_power(identity, 2),
                         [[Fraction(int(i == j)) for j in range(4)] for i in range(4)])
        self.assertEqual(kron([[Fraction(1), Fraction(0)]],
                              [[Fraction(1), Fraction(1)]]),
                         [[Fraction(1), Fraction(1), Fraction(0), Fraction(0)]])
        self.assertEqual(tensor_power([[Fraction(2)]], 2), [[Fraction(4)]])

    def test_direct_sum_and_restriction(self):
        two = [[Fraction(2)]]
        self.assertEqual(direct_sum_copies(two, 2),
                         [[Fraction(2), Fraction(0)],
                          [Fraction(0), Fraction(2)]])
        X = [[Fraction(1), Fraction(2)], [Fraction(3), Fraction(4)]]
        identity = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        self.assertEqual(restrict(X, identity, identity), X)
        self.assertEqual(matmul(X, [[Fraction(1), Fraction(0)],
                                    [Fraction(0), Fraction(1)]]), X)

    def test_trivial_equality_witness(self):
        I = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        zero = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
        self.assertTrue(check_witness(
            I, I, n=1, epsilon=1.0, c=1, copies=1,
            left=I, right=I, G=zero, L=zero, height_constant=1,
        ))
        bad_G = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)]]
        self.assertFalse(check_witness(
            I, I, n=1, epsilon=1.0, c=1, copies=1,
            left=I, right=I, G=bad_G, L=zero, height_constant=1,
        ))

    def test_error_bound_and_copy_bound(self):
        I = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        zero = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
        too_large_L = [[Fraction(1, 2), Fraction(0)], [Fraction(0), Fraction(0)]]
        self.assertFalse(check_witness(
            I, I, n=1, epsilon=1.0, c=1, copies=1,
            left=I, right=I, G=zero, L=too_large_L, height_constant=1,
        ))
        # epsilon*n=0.1, so 2^{0.1}<2 copies are not allowed.
        self.assertFalse(check_witness(
            I, I, n=1, epsilon=0.1, c=1, copies=2,
            left=tensor_power(I, 2), right=tensor_power(I, 2),
            G=[[Fraction(0)]], L=[[Fraction(0)]], height_constant=1,
        ))
        # Exact rational budget: 2^(1/2) < 2, so two copies are forbidden.
        self.assertTrue(check_witness(
            I, I, n=1, epsilon=Fraction(1, 2), c=1, copies=1,
            left=I, right=I, G=zero, L=zero, height_constant=1,
        ))
        self.assertFalse(check_witness(
            I, I, n=1, epsilon=Fraction(1, 2), c=1, copies=2,
            left=I, right=I, G=zero, L=zero, height_constant=1,
        ))

    def test_zero_tensor_witness(self):
        I = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        zero = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
        self.assertTrue(check_witness(
            zero, I, n=1, epsilon=1, c=1, copies=1,
            left=zero, right=I, G=zero, L=zero, height_constant=1,
        ))

    def test_non_dyadic_tensors_rejected(self):
        bad = [[Fraction(1, 3), Fraction(0)], [Fraction(0), Fraction(1)]]
        I = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        zero = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
        self.assertFalse(check_witness(
            bad, I, n=1, epsilon=1, c=1, copies=1,
            left=I, right=I, G=zero, L=zero, height_constant=1,
        ))
        self.assertFalse(check_witness(
            I, bad, n=1, epsilon=1, c=1, copies=1,
            left=I, right=I, G=zero, L=zero, height_constant=1,
        ))

    def test_n2_equality_witness_and_bad_height_constant(self):
        I = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        I4 = tensor_power(I, 2)
        zero4 = [[Fraction(0) for _ in range(4)] for _ in range(4)]
        self.assertTrue(check_witness(
            I, I, n=2, epsilon=1, c=1, copies=1,
            left=I4, right=I4, G=zero4, L=zero4, height_constant=1,
        ))
        self.assertFalse(check_witness(
            I, I, n=1, epsilon=1, c=1, copies=1,
            left=I, right=I, G=zero4[:2], L=zero4[:2], height_constant=-1,
        ))

    def test_different_tensor_formats_allowed(self):
        I2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        I4 = tensor_power(I2, 2)
        zero4 = [[Fraction(0) for _ in range(4)] for _ in range(4)]
        self.assertTrue(check_witness(
            I4, I2, n=1, epsilon=1, c=1, copies=2,
            left=I4, right=I4, G=zero4, L=zero4, height_constant=0,
        ))


if __name__ == "__main__":
    unittest.main()
