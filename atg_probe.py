"""Finite probe: can a 2-site 0/1 tensor be a product of shared indices?

For two sites and fixed standard bases, a product of shared indices is a
block-diagonal matrix ``I_d ⊗ J_a``: ``a`` is the product of dimensions of
indices supported at one site, and ``d = n / a``.  Allowing independent
invertible basis changes at the two sites leaves only a rank obstruction:
the rank must be a positive divisor of ``n``.

This is a finite linear-algebra probe, not a new ATG theorem.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction


Matrix = Sequence[Sequence[int]]


def rank(matrix: Matrix) -> int:
    """Rank over the rationals."""
    if not matrix:
        return 0
    a = [[Fraction(x) for x in row] for row in matrix]
    rows, cols = len(a), len(a[0])
    r = 0
    for c in range(cols):
        pivot = next((i for i in range(r, rows) if a[i][c] != 0), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        pv = a[r][c]
        a[r] = [x / pv for x in a[r]]
        for i in range(rows):
            if i != r and a[i][c] != 0:
                factor = a[i][c]
                a[i] = [x - factor * y for x, y in zip(a[i], a[r])]
        r += 1
        if r == rows:
            break
    return r


def divisors(n: int) -> list[int]:
    return [a for a in range(1, n + 1) if n % a == 0]


def fixed_basis_block_ones(matrix: Matrix) -> list[int]:
    """Return block sizes ``a`` for which ``matrix`` is ``I_{n/a} ⊗ J_a``."""
    n = len(matrix)
    if n == 0 or any(len(row) != n for row in matrix):
        raise ValueError("matrix must be nonempty and square")
    found: list[int] = []
    for a in divisors(n):
        d = n // a
        expected = [[int(i // a == j // a) for j in range(n)] for i in range(n)]
        if [list(row) for row in matrix] == expected:
            found.append(a)
    return found


def local_basis_representability(matrix: Matrix) -> dict[str, int | bool]:
    """Check the rank obstruction under independent basis changes at both sites."""
    n = len(matrix)
    r = rank(matrix)
    return {"n": n, "rank": r, "rank_divides_n": r > 0 and n % r == 0}


def enumerate_matrices(n: int):
    """Yield all n×n 0/1 matrices (only intended for small n)."""
    for mask in range(1 << (n * n)):
        yield [
            [(mask >> (i * n + j)) & 1 for j in range(n)]
            for i in range(n)
        ]


def probe(n: int) -> dict[str, int]:
    """Count fixed-basis and local-basis representability for small n."""
    total = fixed = local = 0
    for matrix in enumerate_matrices(n):
        total += 1
        if fixed_basis_block_ones(matrix):
            fixed += 1
        if local_basis_representability(matrix)["rank_divides_n"]:
            local += 1
    return {"n": n, "total": total, "fixed_basis": fixed, "local_basis": local}


if __name__ == "__main__":
    import sys

    for size in map(int, sys.argv[1:] or ["3"]):
        print(probe(size))
