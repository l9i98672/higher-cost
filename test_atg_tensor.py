"""Tests for the arbitrary-rank Definition 5.1 witness checker."""

import unittest
from fractions import Fraction

from atg_tensor import (
    Tensor,
    check_witness,
    direct_sum_copies,
    restrict,
    tensor_power,
)


def identity_matrix(n: int):
    return [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]


class TestATGTensor(unittest.TestCase):
    def test_three_site_diagonal_power(self):
        T = Tensor.from_function(
            (2, 2, 2),
            lambda idx: Fraction(int(idx[0] == idx[1] == idx[2])),
        )
        T2 = tensor_power(T, 2)
        self.assertEqual(T2.shape, (4, 4, 4))
        self.assertEqual(T2[(1, 1, 1)], Fraction(1))
        self.assertEqual(T2[(1, 2, 1)], Fraction(0))
        self.assertEqual(T2[(3, 3, 3)], Fraction(1))

    def test_three_site_direct_sum_and_restriction(self):
        T = Tensor.from_function(
            (2, 2, 2),
            lambda idx: Fraction(int(idx[0] == idx[1] == idx[2])),
        )
        sum_two = direct_sum_copies(T, 2)
        self.assertEqual(sum_two.shape, (4, 4, 4))
        self.assertEqual(sum_two[(0, 0, 0)], Fraction(1))
        self.assertEqual(sum_two[(1, 1, 1)], Fraction(1))
        self.assertEqual(sum_two[(0, 1, 0)], Fraction(0))
        self.assertEqual(sum_two[(0, 2, 0)], Fraction(0))
        maps = [identity_matrix(2) for _ in range(3)]
        self.assertEqual(restrict(T, maps), T)

    def test_three_site_equality_witness(self):
        T = Tensor.from_function(
            (2, 2, 2),
            lambda idx: Fraction(int(idx[0] == idx[1] == idx[2])),
        )
        zero = Tensor((2, 2, 2), tuple(Fraction(0) for _ in range(8)))
        maps = [identity_matrix(2) for _ in range(3)]
        self.assertTrue(check_witness(
            T, T, n=1, epsilon=1, c=1, copies=1,
            maps=maps, G=zero, L=zero, height_constant=1,
        ))
        maps_two = [identity_matrix(4) for _ in range(3)]
        T2 = tensor_power(T, 2)
        zero2 = Tensor((4, 4, 4), tuple(Fraction(0) for _ in range(64)))
        self.assertTrue(check_witness(
            T, T, n=2, epsilon=1, c=1, copies=1,
            maps=maps_two, G=zero2, L=zero2, height_constant=1,
        ))

    def test_invalid_inputs(self):
        T = Tensor.from_function(
            (2, 2, 2),
            lambda idx: Fraction(int(idx[0] == idx[1] == idx[2])),
        )
        zero = Tensor((2, 2, 2), tuple(Fraction(0) for _ in range(8)))
        bad_maps = [identity_matrix(2), identity_matrix(2)]
        self.assertFalse(check_witness(
            T, T, n=1, epsilon=1, c=1, copies=1,
            maps=bad_maps, G=zero, L=zero, height_constant=1,
        ))
        with self.assertRaises(ValueError):
            restrict(T, bad_maps)


if __name__ == "__main__":
    unittest.main()
