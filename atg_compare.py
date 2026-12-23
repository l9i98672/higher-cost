"""Finite witness checker for ATG Definition 5.1's two-error comparison.

This is a *witness* checker, not a decision procedure for the asymptotic
quantifiers in Definition 5.1.  Tensors are two-site matrices over `Fraction`;
the witness records the number of copies, restriction maps, high/low errors
and a linear height bound for the restriction maps.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction


Matrix = list[list[Fraction]]


def shape(matrix: Sequence[Sequence[Fraction]]) -> tuple[int, int]:
    rows = len(matrix)
    cols = len(matrix[0]) if rows else 0
    if any(len(row) != cols for row in matrix):
        raise ValueError("ragged matrix")
    return rows, cols


def transpose(matrix: Matrix) -> Matrix:
    r, c = shape(matrix)
    return [[matrix[i][j] for i in range(r)] for j in range(c)]


def matmul(left: Matrix, right: Matrix) -> Matrix:
    r1, c1 = shape(left)
    r2, c2 = shape(right)
    if c1 != r2:
        raise ValueError("incompatible matrix dimensions")
    return [
        [sum((left[i][k] * right[k][j] for k in range(c1)), Fraction(0))
         for j in range(c2)]
        for i in range(r1)
    ]


def matrix_add(left: Matrix, right: Matrix) -> Matrix:
    if shape(left) != shape(right):
        raise ValueError("matrix shapes differ")
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(left, right)]


def matrix_sub(left: Matrix, right: Matrix) -> Matrix:
    if shape(left) != shape(right):
        raise ValueError("matrix shapes differ")
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(left, right)]


def matrix_scale(matrix: Matrix, scalar: Fraction) -> Matrix:
    return [[scalar * x for x in row] for row in matrix]


def kron(left: Matrix, right: Matrix) -> Matrix:
    rl, cl = shape(left)
    rr, cr = shape(right)
    return [
        [left[i // rr][j // cr] * right[i % rr][j % cr]
         for j in range(cl * cr)]
        for i in range(rl * rr)
    ]


def tensor_power(matrix: Matrix, exponent: int) -> Matrix:
    if exponent < 0:
        raise ValueError("exponent must be nonnegative")
    if exponent == 0:
        return [[Fraction(1)]]
    result = [[Fraction(x) for x in row] for row in matrix]
    for _ in range(exponent - 1):
        result = kron(result, matrix)
    return result


def direct_sum_copies(matrix: Matrix, copies: int) -> Matrix:
    if copies < 1:
        raise ValueError("copies must be positive")
    r, c = shape(matrix)
    result = [[Fraction(0) for _ in range(copies * c)] for _ in range(copies * r)]
    for k in range(copies):
        for i in range(r):
            for j in range(c):
                result[k * r + i][k * c + j] = matrix[i][j]
    return result


def restrict(matrix: Matrix, left: Matrix, right: Matrix) -> Matrix:
    """Restriction ``A ↦ left * matrix * rightᵀ`` at the two sites."""
    return matmul(matmul(left, matrix), transpose(right))


def _is_power_of_two(n: int) -> bool:
    return n > 0 and n & (n - 1) == 0


def dyadic_height(q: Fraction | int) -> int | None:
    """Height h with denominator and absolute value at most 2^h."""
    q = Fraction(q)
    if not _is_power_of_two(q.denominator):
        return None
    denominator_height = q.denominator.bit_length() - 1
    numerator = abs(q.numerator)
    numerator_height = (numerator - 1).bit_length() if numerator > 1 else 0
    # |q| <= 2^h  <=>  numerator <= 2^(h + denominator_height).
    return max(denominator_height, numerator_height - denominator_height)


def matrix_height(matrix: Matrix) -> int | None:
    heights = [dyadic_height(x) for row in matrix for x in row]
    if any(h is None for h in heights):
        return None
    return max(heights, default=0)


def _within_copy_budget(copies: int, epsilon: float | Fraction | int, n: int) -> bool:
    """Check ``copies <= 2^(epsilon*n)``, exactly for rational epsilon."""
    if isinstance(epsilon, Fraction):
        if epsilon <= 0:
            return False
        return copies ** epsilon.denominator <= 2 ** (epsilon.numerator * n)
    if isinstance(epsilon, int):
        return epsilon > 0 and copies <= 2 ** (epsilon * n)
    return epsilon > 0 and math.log2(copies) <= float(epsilon) * n


def check_witness(
    X: Matrix,
    Y: Matrix,
    *,
    n: int,
    epsilon: float | Fraction | int,
    c: int,
    copies: int,
    left: Matrix,
    right: Matrix,
    G: Matrix,
    L: Matrix,
    height_constant: int,
) -> bool:
    """Check one finite witness for Definition 5.1 at exponent ``n``."""
    if (
        n < 1
        or c < 1
        or copies < 1
        or height_constant < 0
        or epsilon <= 0
    ):
        return False
    try:
        if not X or not Y:
            return False
        if matrix_height(X) is None or matrix_height(Y) is None:
            return False
        if not _within_copy_budget(copies, epsilon, n):
            return False
        Xn = tensor_power(X, n)
        Yn = tensor_power(Y, n)
        if shape(G) != shape(Xn) or shape(L) != shape(Xn):
            return False
        P = restrict(direct_sum_copies(Yn, copies), left, right)
        if shape(P) != shape(Xn):
            return False
        if matrix_height(left) is None or matrix_height(right) is None:
            return False
        if matrix_height(left) > height_constant * n:
            return False
        if matrix_height(right) > height_constant * n:
            return False
        if matrix_add(matrix_add(P, G), L) != Xn:
            return False
        modulus = 2 ** (c * n)
        bound = Fraction(1, modulus)
        for row in G:
            for value in row:
                if value.denominator != 1 or value.numerator % modulus != 0:
                    return False
        for row in L:
            for value in row:
                if abs(value) > bound:
                    return False
        return True
    except ValueError:
        return False


__all__ = [
    "check_witness",
    "direct_sum_copies",
    "dyadic_height",
    "kron",
    "matrix_height",
    "matrix_add",
    "matrix_sub",
    "matmul",
    "restrict",
    "shape",
    "tensor_power",
    "transpose",
]
