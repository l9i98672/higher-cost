"""Finite numerical sanity probe for ATG Theorem 2.1.

Theorem 2.1 bounds the rank of a dyadic approximation Z when

    Y = Z + G + E,

with Z in 2^{-b} Z, G in 2^q Z, and ||E||_F <= eps ||Y||_F.

This module checks the displayed rank inequality on small exact rational
examples.  It is not a proof of the theorem.
"""

from __future__ import annotations

import math
import random
from fractions import Fraction

from atg_bridge import block_relation_matrix


def rank(matrix: list[list[Fraction]]) -> int:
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


def frobenius_norm(matrix: list[list[Fraction]]) -> float:
    return math.sqrt(sum(float(x * x) for row in matrix for x in row))


def theorem_bound(r: int, b: int, q: int, eps: Fraction) -> float:
    e = float(eps)
    numerator = (1 - e * e) * r * q - math.log2(1 + e / math.sqrt(1 - e * e))
    return numerator / (q + b)


def perturb_block_matrix(
    d: int, a: int, bdim: int, *, denominator_bits: int, q: int,
    eps: Fraction, seed: int, radius: int = 2, use_high_error: bool = False,
) -> list[list[Fraction]] | None:
    """Return a random dyadic Z for Y = block matrix; None if error is too large."""
    rng = random.Random(seed)
    Y = [[Fraction(x) for x in row] for row in block_relation_matrix(d * a, d * bdim, a, bdim)]
    Z: list[list[Fraction]] = []
    for row in Y:
        out: list[Fraction] = []
        for y in row:
            delta = Fraction(rng.randint(-radius, radius), 1 << denominator_bits)
            out.append(y + delta)
        Z.append(out)
    if use_high_error:
        step = 1 << q
        G = [[Fraction(rng.choice([-1, 0, 1]) * step) for _ in row] for row in Y]
    else:
        G = [[Fraction(0) for _ in row] for row in Y]
    # Recompute Z so that the perturbation remains the low error E.
    Z = [[y - g + (z - y) for y, z, g in zip(ry, rz, rg)]
         for ry, rz, rg in zip(Y, Z, G)]
    E = [[y - z - g for y, z, g in zip(ry, rz, rg)]
         for ry, rz, rg in zip(Y, Z, G)]
    if frobenius_norm(E) > float(eps) * frobenius_norm(Y):
        return None
    return Z


def run_probe(seeds_per_case: int = 20, use_high_error: bool = False) -> dict[str, int]:
    cases = 0
    checked = 0
    passed = 0
    skipped = 0
    for d, a, bdim in [(1, 1, 1), (2, 1, 1), (2, 2, 2), (3, 1, 2)]:
        Y = [[Fraction(x) for x in row] for row in block_relation_matrix(d * a, d * bdim, a, bdim)]
        r = rank(Y)
        for denominator_bits in [1, 2, 3]:
            for q in [1, 2, 3]:
                for eps in [Fraction(1, 4), Fraction(1, 2), Fraction(3, 4)]:
                    cases += 1
                    bound = theorem_bound(r, denominator_bits, q, eps)
                    for seed in range(seeds_per_case):
                        Z = perturb_block_matrix(
                            d, a, bdim,
                            denominator_bits=denominator_bits, q=q, eps=eps, seed=seed,
                            use_high_error=use_high_error,
                        )
                        if Z is None:
                            skipped += 1
                            continue
                        checked += 1
                        if rank(Z) >= bound:
                            passed += 1
                        else:
                            raise AssertionError(
                                f"rank bound failed: d={d},a={a},b={bdim},"
                                f"b={denominator_bits},q={q},eps={eps},seed={seed},"
                                f"rank={rank(Z)},bound={bound}"
                            )
    return {"cases": cases, "checked": checked, "passed": passed, "skipped": skipped}


if __name__ == "__main__":
    print("G=0:", run_probe())
    print("random high error:", run_probe(use_high_error=True))
