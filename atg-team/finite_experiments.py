#!/usr/bin/env python3
"""Finite witness search / counterexample experiments for ATG Definition 5.1.

This script only *uses* ``higher-cost/atg_compare.py`` and
``higher-cost/atg_tensor.py``; it does not modify them.

Run with the bundled Python (standard library only):

    python higher-cost/atg-team/finite_experiments.py

It rewrites ``finite_experiments_results.json`` next to this file and exits
non-zero if any recorded expectation fails.
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
sys.path.insert(0, str(PROJECT))

import atg_compare as C  # noqa: E402
import atg_tensor as T  # noqa: E402

F = Fraction


# --------------------------------------------------------------------------
# tiny exact linear-algebra helpers
# --------------------------------------------------------------------------
def mat(rows) -> list[list[Fraction]]:
    return [[F(x) for x in row] for row in rows]


def eye(d: int) -> list[list[Fraction]]:
    return [[F(int(i == j)) for j in range(d)] for i in range(d)]


def zeros(r: int, c: int) -> list[list[Fraction]]:
    return [[F(0) for _ in range(c)] for _ in range(r)]


def scale(m, a) -> list[list[Fraction]]:
    return C.matrix_scale(m, F(a))


def block_diag(*blocks) -> list[list[Fraction]]:
    n = sum(len(b) for b in blocks)
    out = zeros(n, n)
    off = 0
    for b in blocks:
        for i, row in enumerate(b):
            for j, v in enumerate(row):
                out[off + i][off + j] = F(v)
        off += len(b)
    return out


def hpad(m, extra_cols: int) -> list[list[Fraction]]:
    """Append zero columns to a matrix."""
    return [list(row) + [F(0)] * extra_cols for row in m]


def vstack(*blocks) -> list[list[Fraction]]:
    out = []
    for b in blocks:
        out.extend([list(row) for row in b])
    return out


def fraction_str(x) -> str:
    return str(x)


def dist_to_multiple(value: Fraction, modulus: int) -> Fraction:
    """Distance from a rational value to the nearest integer multiple of modulus."""
    q = Fraction(value, modulus)
    floor = q.numerator // q.denominator
    return min(q - floor, floor + 1 - q) * modulus


def nearest_multiple_decomposition(value: Fraction, modulus: int):
    """Return (G_entry, L_entry) with G_entry in modulus*Z and |L| minimal."""
    q = Fraction(value, modulus)
    floor = q.numerator // q.denominator
    k = floor if abs(q - floor) <= abs(floor + 1 - q) else floor + 1
    g = F(k * modulus)
    return g, F(value) - g


def decompose_zero_target(Xn, n: int, c: int):
    """Entrywise best G (multiple of 2^(cn)) and residual L for Y = 0."""
    modulus = 2 ** (c * n)
    G = []
    L = []
    for row in Xn:
        gr = []
        lr = []
        for v in row:
            g, l = nearest_multiple_decomposition(v, modulus)
            gr.append(g)
            lr.append(l)
        G.append(gr)
        L.append(lr)
    return G, L


def paper_height(q: Fraction) -> int:
    """Literal paper Definition 5.1 height: den <= 2^h and |q| <= 2^h."""
    q = Fraction(q)
    den_h = q.denominator.bit_length() - 1
    a = abs(q)
    h = 0
    while a > 2 ** h:
        h += 1
    return max(den_h, h)


class Recorder:
    def __init__(self) -> None:
        self.groups: dict[str, dict] = {}
        self.tables: dict[str, list] = {}

    def check(self, group: str, case: str, actual, expected=True) -> None:
        g = self.groups.setdefault(group, {"checks": 0, "passed": 0, "failures": []})
        g["checks"] += 1
        if bool(actual) == bool(expected):
            g["passed"] += 1
        else:
            if len(g["failures"]) < 12:
                g["failures"].append(
                    {"case": case, "actual": bool(actual), "expected": bool(expected)}
                )

    def row(self, table: str, row: dict) -> None:
        self.tables.setdefault(table, []).append(row)


# --------------------------------------------------------------------------
# shared tensor definitions (two sites, 2x2 matrices unless stated otherwise)
# --------------------------------------------------------------------------
I2 = eye(2)
ZERO2 = zeros(2, 2)
E11 = mat([[1, 0], [0, 0]])
J2 = mat([[1, 1], [1, 1]])
INT = mat([[1, 2], [3, 4]])
HALF = mat([[1, F(1, 2)], [F(1, 2), 1]])
DYADICS = {
    "I2": I2,
    "E11": E11,
    "J2": J2,
    "int234": INT,
    "half": HALF,
}


# --------------------------------------------------------------------------
# E1: reflexivity / equality witnesses
# --------------------------------------------------------------------------
def exp_reflexivity(R: Recorder) -> None:
    for name, X in DYADICS.items():
        for n in (1, 2, 3):
            d = 2 ** n
            Id = eye(d)
            Z = zeros(d, d)
            for eps in (F(1, 100), F(1, 2), F(1), F(2)):
                for c in (1, 2, 3):
                    ok = C.check_witness(
                        X, X, n=n, epsilon=eps, c=c, copies=1,
                        left=Id, right=Id, G=Z, L=Z, height_constant=0,
                    )
                    R.check(
                        "E1_reflexivity",
                        f"X={name}, n={n}, eps={eps}, c={c}",
                        ok,
                        True,
                    )


# --------------------------------------------------------------------------
# E2: zero source
# --------------------------------------------------------------------------
def exp_zero_source(R: Recorder) -> None:
    for name, Y in DYADICS.items():
        for n in (1, 2, 3):
            d = 2 ** n
            M0 = zeros(d, d)
            Z = zeros(d, d)
            for eps in (F(1, 100), F(1, 2), F(1)):
                for c in (1, 2):
                    ok = C.check_witness(
                        ZERO2, Y, n=n, epsilon=eps, c=c, copies=1,
                        left=M0, right=M0, G=Z, L=Z, height_constant=0,
                    )
                    R.check(
                        "E2_zero_source",
                        f"Y={name}, n={n}, eps={eps}, c={c}",
                        ok,
                        True,
                    )


# --------------------------------------------------------------------------
# E3a: scalar scaling X = a Y, witness left = a^n I, right = I
# --------------------------------------------------------------------------
def exp_scalar_scaling(R: Recorder) -> None:
    Ys = {"I2": I2, "J2": J2, "int234": INT}
    avals = [F(2), F(1, 2), F(3), F(3, 2), F(-2), F(5, 4), F(1, 4), F(1)]
    for a in avals:
        h = C.dyadic_height(a)
        assert h is not None
        heights = [C.dyadic_height(a ** n) for n in (1, 2, 3)]
        min_hc = [-(-hh // n) for hh, n in zip(heights, (1, 2, 3))]
        R.row(
            "scaling_height",
            {
                "a": str(a),
                "checker_height": h,
                "height_a_pow_n": heights,
                "min_hc_for_witness": min_hc,
            },
        )
        for yname, Y in Ys.items():
            X = scale(Y, a)
            for n in (1, 2, 3):
                d = 2 ** n
                Id = eye(d)
                Z = zeros(d, d)
                left = scale(Id, a ** n)
                for c in (1, 2):
                    ok = C.check_witness(
                        X, Y, n=n, epsilon=F(1, 100), c=c, copies=1,
                        left=left, right=Id, G=Z, L=Z, height_constant=h,
                    )
                    R.check("E3_scalar_scaling", f"a={a},Y={yname},n={n},c={c}", ok, True)
                    if h > 0:
                        bad = C.check_witness(
                            X, Y, n=n, epsilon=F(1, 100), c=c, copies=1,
                            left=left, right=Id, G=Z, L=Z, height_constant=h - 1,
                        )
                        R.check(
                            "E3_scalar_scaling_hc_minus_one",
                            f"a={a},Y={yname},n={n},c={c}",
                            bad,
                            False,
                        )


# --------------------------------------------------------------------------
# E3b: every dyadic X is below I_d (identity top witness: left = X^{\otimes n})
# --------------------------------------------------------------------------
def exp_identity_top(R: Recorder) -> None:
    for name, X in DYADICS.items():
        h = C.matrix_height(X)
        assert h is not None
        for n in (1, 2, 3):
            d = 2 ** n
            Xn = C.tensor_power(X, n)
            Id = eye(d)
            Z = zeros(d, d)
            for c in (1, 2):
                ok = C.check_witness(
                    X, I2, n=n, epsilon=F(1, 100), c=c, copies=1,
                    left=Xn, right=Id, G=Z, L=Z, height_constant=h,
                )
                R.check("E3b_identity_top", f"X={name},n={n},c={c}", ok, True)
    # one 3x3 example: every dyadic 3x3 X is below I_3 by left = X^{\otimes n}
    X3 = mat([[1, 2, 0], [0, F(1, 2), 1], [3, 0, 1]])
    h3 = C.matrix_height(X3)
    assert h3 == 2
    for n in (1, 2):
        d = 3 ** n
        Xn = C.tensor_power(X3, n)
        Id = eye(d)
        Z = zeros(d, d)
        for c in (1, 2):
            ok = C.check_witness(
                X3, eye(3), n=n, epsilon=F(1, 100), c=c, copies=1,
                left=Xn, right=Id, G=Z, L=Z, height_constant=h3,
            )
            R.check("E3b_identity_top_3x3", f"n={n},c={c}", ok, True)


# --------------------------------------------------------------------------
# E3d: left multiplication by a diagonal matrix D: X = D Y
# --------------------------------------------------------------------------
def exp_diagonal_left(R: Recorder) -> None:
    D = mat([[1, 0], [0, 2]])
    hD = C.matrix_height(D)
    assert hD is not None
    for yname, Y in {"I2": I2, "J2": J2}.items():
        X = C.matmul(D, Y)
        for n in (1, 2, 3):
            d = 2 ** n
            left = C.tensor_power(D, n)
            right = eye(d)
            Z = zeros(d, d)
            for c in (1, 2):
                ok = C.check_witness(
                    X, Y, n=n, epsilon=F(1, 100), c=c, copies=1,
                    left=left, right=right, G=Z, L=Z, height_constant=hD,
                )
                R.check("E3d_diagonal_left", f"Y={yname},n={n},c={c}", ok, True)


# --------------------------------------------------------------------------
# E4: zero target: exhaustive entrywise criterion and finite refutations
# --------------------------------------------------------------------------
def exp_zero_target(R: Recorder) -> None:
    Xs = {
        "I2": I2,
        "J2": J2,
        "diag(2,1)": mat([[2, 0], [0, 1]]),
        "2I2": scale(I2, 2),
        "4I2": scale(I2, 4),
        "(1/2)I2": scale(I2, F(1, 2)),
        "(1/4)J2": scale(J2, F(1, 4)),
        "diag(2,1/2)": mat([[2, 0], [0, F(1, 2)]]),
        "(3/2)I2": scale(I2, F(3, 2)),
        "(5/4)I2": scale(I2, F(5, 4)),
    }
    for name, X in Xs.items():
        for n in (1, 2, 3, 4):
            d = 2 ** n
            M0 = zeros(d, d)
            Xn = C.tensor_power(X, n)
            for c in (1, 2, 3, 4):
                G, L = decompose_zero_target(Xn, n, c)
                bound = F(1, 2 ** (c * n))
                feasible = all(abs(v) <= bound for row in L for v in row)
                ok = C.check_witness(
                    X, ZERO2, n=n, epsilon=F(1, 10), c=c, copies=1,
                    left=M0, right=M0, G=G, L=L, height_constant=0,
                )
                R.check(
                    "E4_zero_target_criterion",
                    f"X={name},n={n},c={c}",
                    ok,
                    feasible,
                )
                R.row(
                    "zero_target",
                    {
                        "X": name,
                        "n": n,
                        "c": c,
                        "feasible": feasible,
                        "checker": bool(ok),
                        "max_abs_L": str(max(abs(v) for row in L for v in row)),
                        "bound": str(bound),
                    },
                )


# --------------------------------------------------------------------------
# E5: copies budget table and float-vs-Fraction boundary
# --------------------------------------------------------------------------
def max_copies(eps: Fraction, n: int) -> int:
    p, q = eps.numerator, eps.denominator
    limit = 2 ** (p * n)
    m = 1
    while (m + 1) ** q <= limit:
        m += 1
    return m


def exp_copy_budget(R: Recorder) -> None:
    for eps in (F(1, 4), F(1, 2), F(1)):
        for n in (1, 2, 3, 4):
            d = 2 ** n
            k = max_copies(eps, n)
            Id = eye(d)
            Z = zeros(d, d)
            left = hpad(Id, (k - 1) * d)
            right = hpad(Id, (k - 1) * d)
            ok = C.check_witness(
                I2, I2, n=n, epsilon=eps, c=1, copies=k,
                left=left, right=right, G=Z, L=Z, height_constant=0,
            )
            R.check("E5_copy_budget_accept", f"eps={eps},n={n},k={k}", ok, True)
            if n < 4:
                k1 = k + 1
                left1 = hpad(Id, (k1 - 1) * d)
                right1 = hpad(Id, (k1 - 1) * d)
                bad = C.check_witness(
                    I2, I2, n=n, epsilon=eps, c=1, copies=k1,
                    left=left1, right=right1, G=Z, L=Z, height_constant=0,
                )
                R.check("E5_copy_budget_reject", f"eps={eps},n={n},k={k1}", bad, False)
            else:
                bad = None
            R.row(
                "copy_budget",
                {
                    "epsilon": str(eps),
                    "n": n,
                    "two_to_eps_n_float": round(2 ** (float(eps) * n), 6),
                    "max_copies": k,
                    "accept_at_max": bool(ok),
                    "reject_at_max_plus_1": None if bad is None else not bool(bad),
                },
            )

    # float vs exact Fraction boundary mismatches
    mismatches = []
    for q in range(2, 21):
        for p in range(1, 2 * q + 1):
            eps = F(p, q)
            if eps.denominator != q:
                continue
            for n in range(1, 61):
                for m in (2, 3, 4):
                    exact = C._within_copy_budget(m, eps, n)
                    approx = C._within_copy_budget(m, float(eps), n)
                    if exact != approx:
                        mismatches.append(
                            {
                                "epsilon": str(eps),
                                "n": n,
                                "copies": m,
                                "exact": bool(exact),
                                "float": bool(approx),
                            }
                        )
    mismatches = mismatches[:20]
    R.tables["float_budget_mismatches"] = mismatches
    # float branch (log2 form after the lead's fix) must not overflow for large
    # float(epsilon)*n; it should agree with the exact Fraction branch here.
    try:
        float_large = C._within_copy_budget(2, 2.0, 600)
        float_overflow = False
    except OverflowError:
        float_large = None
        float_overflow = True
    exact_large = C._within_copy_budget(2, F(2), 600)
    R.check("E5_float_large_exponent", "no OverflowError for float eps=2.0,n=600", float_overflow, False)
    R.check("E5_float_large_exponent", "float eps=2.0,n=600 accepts", float_large, True)
    R.check("E5_float_large_exponent", "Fraction(2),n=600 exact accepts", exact_large, True)
    R.row(
        "float_large_exponent",
        {"call": "_within_copy_budget(2, 2.0, 600)", "overflow": bool(float_overflow),
         "float_accepts": float_large,
         "call_exact": "_within_copy_budget(2, Fraction(2), 600)", "exact_accepts": bool(exact_large)},
    )
    # the float branch should agree with the exact branch on the printed table grid
    for eps in (F(1, 4), F(1, 2), F(1)):
        for n in (1, 2, 3, 4):
            k = max_copies(eps, n)
            for m in (1, k, k + 1):
                exact_val = C._within_copy_budget(m, eps, n)
                float_val = C._within_copy_budget(m, float(eps), n)
                R.check(
                    "E5_float_exact_agree_table",
                    f"eps={eps},n={n},copies={m}",
                    float_val,
                    exact_val,
                )


# --------------------------------------------------------------------------
# E6: high / low error boundary experiments
# --------------------------------------------------------------------------
def run_case(R, group, label, X, Y, n, eps, c, copies, left, right, G, L, hc, expected):
    ok = C.check_witness(
        X, Y, n=n, epsilon=eps, c=c, copies=copies,
        left=left, right=right, G=G, L=L, height_constant=hc,
    )
    R.check(group, label, ok, expected)
    R.row(
        "error_cases",
        {"group": group, "case": label, "expected": bool(expected), "checker": bool(ok)},
    )
    return ok


def exp_error_cases(R: Recorder) -> None:
    # (a) high error only: X = 2I or 4I vs Y = 0, zero maps
    for n in (1, 2, 3):
        d = 2 ** n
        M0 = zeros(d, d)
        Z = zeros(d, d)
        for mult, c_true, c_false in ((2, 1, 2), (4, 2, 3)):
            X = scale(I2, mult)
            Xn = C.tensor_power(X, n)
            run_case(
                R, "E6_high_only", f"X={mult}I,Y=0,n={n},c={c_true}",
                X, ZERO2, n, F(1, 100), c_true, 1, M0, M0, Xn, Z, 0, True,
            )
            run_case(
                R, "E6_high_only", f"X={mult}I,Y=0,n={n},c={c_false}",
                X, ZERO2, n, F(1, 100), c_false, 1, M0, M0, Xn, Z, 0, False,
            )

    # (b) low error only: X = (1/2) I vs Y = 0
    for n in (1, 2, 3):
        d = 2 ** n
        M0 = zeros(d, d)
        X = scale(I2, F(1, 2))
        Xn = C.tensor_power(X, n)
        Z = zeros(d, d)
        run_case(
            R, "E6_low_only", f"X=(1/2)I,Y=0,n={n},c=1",
            X, ZERO2, n, F(1, 100), 1, 1, M0, M0, Z, Xn, 0, True,
        )
        run_case(
            R, "E6_low_only", f"X=(1/2)I,Y=0,n={n},c=2",
            X, ZERO2, n, F(1, 100), 2, 1, M0, M0, Z, Xn, 0, False,
        )

    # (c) both errors nonzero at the same coordinate/globally
    X = mat([[3, 0], [0, 2]])
    Y = I2
    run_case(
        R, "E6_both", "X=diag(3,2),Y=I,n=1,c=1,left=diag(1,1/2)",
        X, Y, 1, F(1), 1, 1,
        mat([[1, 0], [0, F(1, 2)]]), I2,
        mat([[2, 0], [0, 2]]), mat([[0, 0], [0, F(-1, 2)]]), 1, True,
    )
    X = mat([[3, 0], [0, F(3, 2)]])
    run_case(
        R, "E6_both", "X=diag(3,3/2),Y=I,n=1,c=1,left=right=I",
        X, Y, 1, F(1), 1, 1, I2, I2,
        mat([[2, 0], [0, 0]]), mat([[0, 0], [0, F(1, 2)]]), 0, True,
    )

    # (d) odd residual cannot be absorbed at c=1
    X = mat([[1, 1], [0, 1]])  # I + E12
    run_case(
        R, "E6_odd_residual", "X=I+E12,Y=I,n=1,c=1: G=0,L=E12 too large",
        X, Y, 1, F(1), 1, 1, I2, I2, ZERO2, mat([[0, 1], [0, 0]]), 0, False,
    )
    run_case(
        R, "E6_odd_residual", "X=I+E12,Y=I,n=1,c=1: G=E12 not multiple of 2",
        X, Y, 1, F(1), 1, 1, I2, I2, mat([[0, 1], [0, 0]]), ZERO2, 0, False,
    )
    X = mat([[1, 2], [0, 1]])
    run_case(
        R, "E6_odd_residual", "X=I+2E12,Y=I,n=1,c=1: G=2E12 passes",
        X, Y, 1, F(1), 1, 1, I2, I2, mat([[0, 2], [0, 0]]), ZERO2, 0, True,
    )
    run_case(
        R, "E6_odd_residual", "X=I+2E12,Y=I,n=1,c=1: G=E12 fails divisibility",
        X, Y, 1, F(1), 1, 1, I2, I2, mat([[0, 1], [0, 0]]), ZERO2, 0, False,
    )

    # (e) low error threshold 2^{-cn}
    for n, t_ok, t_bad in ((1, F(1, 2), F(3, 4)), (2, F(1, 4), F(5, 16))):
        d = 2 ** n
        Id = eye(d)
        Z = zeros(d, d)
        for t, expected, tag in ((t_ok, True, "ok"), (t_bad, False, "too_large")):
            X = mat([[1, t], [0, 1]])  # I + t E12
            Xn = C.tensor_power(X, n)
            L = C.matrix_sub(Xn, Id)  # P = I from left=right=Id, G=0
            run_case(
                R, "E6_low_threshold", f"n={n},t={t} ({tag})",
                X, I2, n, F(1), 1, 1, Id, Id, Z, L, 0, expected,
            )

    # (f) a fixed identity-map high-error witness for X=3I vs Y=I is not
    #     divisible at every n: 3^n - 1 vs 2^n
    X = scale(I2, 3)
    for n in (1, 2, 3, 4):
        d = 2 ** n
        Id = eye(d)
        Z = zeros(d, d)
        Xn = C.tensor_power(X, n)
        G = C.matrix_sub(Xn, Id)
        divisible = all(
            v.denominator == 1 and v.numerator % (2 ** n) == 0
            for row in G for v in row
        )
        run_case(
            R, "E6_fixed_identity_map_3I", f"X=3I,Y=I,n={n},G=3^n I-I",
            X, I2, n, F(1), 1, 1, Id, Id, G, Z, 0, divisible,
        )
        R.row(
            "three_power_minus_one",
            {
                "n": n,
                "3^n-1": 3 ** n - 1,
                "v2": ((3 ** n - 1) & -(3 ** n - 1)).bit_length() - 1,
                "2^n_divides": bool(divisible),
                "checker": bool(
                    C.check_witness(
                        X, I2, n=n, epsilon=F(1), c=1, copies=1,
                        left=Id, right=Id, G=G, L=Z, height_constant=0,
                    )
                ),
            },
        )


# --------------------------------------------------------------------------
# E7: block tensor experiments
# --------------------------------------------------------------------------
def exp_block_tensor(R: Recorder) -> None:
    # (a) block-diagonal restriction: X = U U^T, Y = I4, U 0/1 block-diagonal
    u = mat([[1, 0], [1, 0]])
    U = block_diag(u, u)
    Y4 = eye(4)
    X4 = C.matmul(U, C.transpose(U))
    R.row("block_X4", {"matrix": [[str(v) for v in row] for row in X4], "U": [[str(v) for v in row] for row in U]})
    for n in (1, 2, 3):
        d = 4 ** n
        left = C.tensor_power(U, n)
        right = C.tensor_power(U, n)
        Z = zeros(d, d)
        for c in (1, 2):
            ok = C.check_witness(
                X4, Y4, n=n, epsilon=F(1, 100), c=c, copies=1,
                left=left, right=right, G=Z, L=Z, height_constant=0,
            )
            R.check("E7_block_diagonal_restriction", f"n={n},c={c}", ok, True)
            R.row(
                "block_diagonal_restriction",
                {"n": n, "c": c, "dim": d, "checker": bool(ok)},
            )

    # (b) block-diagonal scalar scaling B: X = B, Y = I4, left = B^{\otimes n}
    B = block_diag(mat([[2, 0], [0, 1]]), mat([[3, 0], [0, F(1, 2)]]))
    hB = C.matrix_height(B)
    assert hB == 2
    for n in (1, 2):
        d = 4 ** n
        left = C.tensor_power(B, n)
        right = eye(d)
        Z = zeros(d, d)
        for c in (1, 2):
            ok = C.check_witness(
                B, Y4, n=n, epsilon=F(1, 100), c=c, copies=1,
                left=left, right=right, G=Z, L=Z, height_constant=hB,
            )
            R.check("E7_block_scaling", f"B=diag(2,1,3,1/2),n={n},c={c}", ok, True)
            R.row("block_scaling", {"n": n, "c": c, "hc": hB, "checker": bool(ok)})

    # (c) same-shape low-error rank drop: X = I4, Y = blockdiag(J2,J2)
    X = eye(4)
    Yblk = X4
    P = scale(Yblk, F(1, 2))  # left = (1/2) I4, right = I4
    L = C.matrix_sub(X, P)
    G = zeros(4, 4)
    R.row(
        "block_low_error_P",
        {"P": [[str(v) for v in row] for row in P], "L": [[str(v) for v in row] for row in L]},
    )
    for c, expected in ((1, True), (2, False)):
        ok = C.check_witness(
            X, Yblk, n=1, epsilon=F(1, 2), c=c, copies=1,
            left=scale(eye(4), F(1, 2)), right=eye(4), G=G, L=L, height_constant=1,
        )
        R.check("E7_block_low_error_bypass", f"I4 vs J2+J2,n=1,eps=1/2,c={c},copies=1", ok, expected)
        R.row(
            "block_low_error_bypass",
            {"n": 1, "epsilon": "1/2", "c": c, "copies": 1, "checker": bool(ok), "expected": expected},
        )

    # (d) direct-sum copies across *different* local dimensions.
    #     The algebra and all numeric hypotheses hold, but check_witness refuses
    #     because it insists on shape(X) == shape(Y).
    X = eye(4)
    Y = eye(2)
    for n in (1, 2, 3):
        d = 4 ** n
        copies = 2 ** n
        Xn = C.tensor_power(X, n)
        Yn = C.tensor_power(Y, n)
        D = C.direct_sum_copies(Yn, copies)
        P = C.restrict(D, eye(d), eye(d))
        algebra_ok = (
            P == Xn
            and C._within_copy_budget(copies, F(1), n)
            and C.matrix_height(eye(d)) == 0
        )
        checker = C.check_witness(
            X, Y, n=n, epsilon=F(1), c=1, copies=copies,
            left=eye(d), right=eye(d), G=zeros(d, d), L=zeros(d, d),
            height_constant=0,
        )
        R.check("E7_direct_sum_diff_shape_algebra", f"I4 vs I2,n={n},copies=2^n", algebra_ok, True)
        R.check("E7_direct_sum_diff_shape_checker_accepts", f"I4 vs I2,n={n},eps=1", checker, True)
        for eps in (F(1, 2), F(3, 4)):
            budget_rejected = not C.check_witness(
                X, Y, n=n, epsilon=eps, c=1, copies=copies,
                left=eye(d), right=eye(d), G=zeros(d, d), L=zeros(d, d),
                height_constant=0,
            )
            R.check(
                "E7_direct_sum_diff_shape_budget_reject",
                f"I4 vs I2,n={n},eps={eps},copies=2^n",
                budget_rejected,
                True,
            )
        R.row(
            "direct_sum_diff_shape",
            {
                "n": n, "copies": copies, "dim_Xn": d, "dim_Yn": 2 ** n,
                "P_equals_Xn": bool(P == Xn),
                "budget_eps1": bool(C._within_copy_budget(copies, F(1), n)),
                "check_witness": bool(checker),
                "shape_X": [4, 4], "shape_Y": [2, 2],
            },
        )


# --------------------------------------------------------------------------
# E8: exhaustive n=1, c=1, copies=1 search over height-0 maps (entries -1,0,1)
# --------------------------------------------------------------------------
def exp_exhaustive_height0(R: Recorder) -> None:
    maps = [
        mat([[a, b], [c, d]]) for a, b, c, d in product((-1, 0, 1), repeat=4)
    ]
    Xs = [
        (bits, mat([[bits[0], bits[1]], [bits[2], bits[3]]]))
        for bits in product((0, 1), repeat=4)
    ]
    Ys = {
        "0": zeros(2, 2),
        "I2": I2,
        "J2": J2,
        "E11": E11,
        "2I2": scale(I2, 2),
    }
    for yname, Y in Ys.items():
        reachable: dict[tuple[int, ...], tuple] = {}
        for Lm in maps:
            for Rm in maps:
                P = C.restrict(Y, Lm, Rm)
                res = tuple(int(P[i][j]) % 2 for i in range(2) for j in range(2))
                if res not in reachable:
                    reachable[res] = (Lm, Rm, P)
        accepted = 0
        for bits, X in Xs:
            if bits not in reachable:
                continue
            Lm, Rm, P = reachable[bits]
            G = C.matrix_sub(X, P)
            Z = zeros(2, 2)
            ok = C.check_witness(
                X, Y, n=1, epsilon=F(1), c=1, copies=1,
                left=Lm, right=Rm, G=G, L=Z, height_constant=0,
            )
            R.check(f"E8_mod2_accept_{yname}", f"bits={bits}", ok, True)
            accepted += int(bool(ok))
        R.row(
            "exhaustive_height0",
            {
                "Y": yname,
                "map_pairs_enumerated": len(maps) ** 2,
                "reachable_residues_mod2": len(reachable),
                "checker_accepted_0_1_X": accepted,
                "residues": ["".join(map(str, b)) for b in sorted(reachable)],
            },
        )

    # I2 vs J2: height 0 fails (I2 has rank 2 over F2, not reachable),
    # height 1 succeeds using a low error.
    X, Y = I2, J2
    Lm = mat([[1, 0], [1, 0]])
    Rm = mat([[F(1, 2), 0], [F(1, 2), 0]])
    P = C.restrict(Y, Lm, Rm)
    L = C.matrix_sub(X, P)
    ok = C.check_witness(
        X, Y, n=1, epsilon=F(1), c=1, copies=1,
        left=Lm, right=Rm, G=ZERO2, L=L, height_constant=1,
    )
    R.check("E8_height1_I2_vs_J2", "n=1,c=1,copies=1,hc=1", ok, True)
    bad = C.check_witness(
        X, Y, n=1, epsilon=F(1), c=1, copies=1,
        left=Lm, right=Rm, G=ZERO2, L=L, height_constant=0,
    )
    R.check("E8_height1_I2_vs_J2_rejected_at_hc0", "n=1,c=1,copies=1,hc=0", bad, False)
    R.row("height1_contrast", {"P": [[str(v) for v in row] for row in P], "L": [[str(v) for v in row] for row in L]})


# --------------------------------------------------------------------------
# E9: atg_tensor (three sites) sanity experiments
# --------------------------------------------------------------------------
def exp_tensor_three_site(R: Recorder) -> None:
    GHZ = T.Tensor.from_function(
        (2, 2, 2), lambda idx: F(int(idx[0] == idx[1] == idx[2]))
    )

    def tzero(shape):
        n_entries = 1
        for s in shape:
            n_entries *= s
        return T.Tensor(shape, tuple(F(0) for _ in range(n_entries)))

    def tid(d):
        return [[F(int(i == j)) for j in range(d)] for i in range(d)]

    for n in (1, 2):
        d = 2 ** n
        maps = [tid(d)] * 3
        Z = tzero((d, d, d))
        ok = T.check_witness(
            GHZ, GHZ, n=n, epsilon=F(1, 100), c=1, copies=1,
            maps=maps, G=Z, L=Z, height_constant=0,
        )
        R.check("E9_tensor_equality", f"GHZ,n={n}", ok, True)

        X2 = T.Tensor(GHZ.shape, tuple(2 * v for v in GHZ.data))
        maps2 = [scale(tid(d), 2 ** n), tid(d), tid(d)]
        for c in (1, 2):
            ok = T.check_witness(
                X2, GHZ, n=n, epsilon=F(1, 100), c=c, copies=1,
                maps=maps2, G=Z, L=Z, height_constant=1,
            )
            R.check("E9_tensor_scaling", f"2*GHZ vs GHZ,n={n},c={c}", ok, True)

        Zmaps = [zeros(d, d)] * 3
        Z0 = tzero((2, 2, 2))
        ok = T.check_witness(
            Z0, GHZ, n=n, epsilon=F(1, 100), c=1, copies=1,
            maps=Zmaps, G=Z, L=Z, height_constant=0,
        )
        R.check("E9_tensor_zero_source", f"0 vs GHZ,n={n}", ok, True)
        R.row("tensor_three_site", {"case": f"equality+scaling+zero_source n={n}", "ok": bool(ok)})

    # zero target for 2*GHZ: c=1 passes (G=X^n, zero maps), c=2 fails
    n = 1
    d = 2
    X2 = T.Tensor(GHZ.shape, tuple(2 * v for v in GHZ.data))
    Xn = T.tensor_power(X2, n)
    Zmaps = [zeros(d, d)] * 3
    for c, expected in ((1, True), (2, False)):
        ok = T.check_witness(
            X2, tzero((2, 2, 2)), n=n, epsilon=F(1, 100), c=c, copies=1,
            maps=Zmaps, G=Xn, L=tzero((2, 2, 2)), height_constant=0,
        )
        R.check("E9_tensor_zero_target", f"2*GHZ vs 0,n=1,c={c}", ok, expected)
        R.row("tensor_three_site", {"case": f"2*GHZ vs 0 n=1 c={c}", "ok": bool(ok), "expected": expected})

    # different tensor formats are now allowed: GHZ (2,2,2) from 2 copies of
    # the unit tensor (1,1,1) at n=1, eps=1, identity maps, zero errors.
    unit = T.Tensor((1, 1, 1), (F(1),))
    maps_i2 = [tid(2)] * 3
    Z222 = tzero((2, 2, 2))
    ok = T.check_witness(
        GHZ, unit, n=1, epsilon=F(1), c=1, copies=2,
        maps=maps_i2, G=Z222, L=Z222, height_constant=0,
    )
    R.check(
        "E9_tensor_diff_format",
        "GHZ(2,2,2) vs unit(1,1,1), n=1, copies=2, eps=1",
        ok,
        True,
    )
    R.row(
        "tensor_three_site",
        {"case": "GHZ vs unit tensor (different formats) n=1 copies=2", "ok": bool(ok)},
    )


# --------------------------------------------------------------------------
# E10: height convention after the fix: paper wording == dyadic_height
# --------------------------------------------------------------------------
def exp_height_convention(R: Recorder) -> None:
    a = F(3, 2)
    Y = I2
    X = scale(Y, a)
    for n in (1, 2, 3, 4):
        d = 2 ** n
        Id = eye(d)
        Z = zeros(d, d)
        left = scale(Id, a ** n)
        value = a ** n
        hp = paper_height(value)
        hc = C.dyadic_height(value)
        assert hc is not None
        R.check("E10_height_match_scaling", f"(3/2)^{n}", hc, hp)
        min_hc = -(-hc // n)
        ok_min = C.check_witness(
            X, Y, n=n, epsilon=F(1, 100), c=1, copies=1,
            left=left, right=Id, G=Z, L=Z, height_constant=min_hc,
        )
        below = C.check_witness(
            X, Y, n=n, epsilon=F(1, 100), c=1, copies=1,
            left=left, right=Id, G=Z, L=Z, height_constant=min_hc - 1,
        )
        R.check(
            "E10_height_checker_accepts_at_min",
            f"a=3/2,n={n},min_hc={min_hc}",
            ok_min,
            True,
        )
        R.check(
            "E10_height_checker_rejects_below_min",
            f"a=3/2,n={n},hc={min_hc - 1}",
            below,
            False,
        )
        R.row(
            "height_convention",
            {
                "a": str(a),
                "n": n,
                "(3/2)^n": str(value),
                "paper_height": hp,
                "checker_dyadic_height": hc,
                "min_hc_ceil": min_hc,
                "checker_accepts_at_min": bool(ok_min),
                "checker_rejects_below_min": not bool(below),
            },
        )
    # agreement on a small dyadic grid: the fixed checker height equals the
    # literal paper height everywhere (not merely up to a factor 2).
    differing = 0
    for den_pow in range(0, 6):
        den = 2 ** den_pow
        for num in range(-24, 25):
            q = F(num, den)
            hp = paper_height(q)
            hc = C.dyadic_height(q)
            assert hc is not None
            R.check("E10_height_agreement_grid", f"q={q}: paper={hp},checker={hc}", hc, hp)
            if hp != hc:
                differing += 1
    R.row(
        "height_agreement",
        {"grid": "num/2^d, |num|<=24, d<=5", "num_points": 294, "points_differing": differing},
    )
    R.check("E10_height_examples", "dyadic_height(3/2)==1", C.dyadic_height(F(3, 2)), 1)
    R.check("E10_height_examples", "dyadic_height(5/4)==2", C.dyadic_height(F(5, 4)), 2)
    R.check("E10_height_examples", "dyadic_height(9/4)==2", C.dyadic_height(F(9, 4)), 2)


# --------------------------------------------------------------------------
# E11: input validation / trivial rejection sanity
# --------------------------------------------------------------------------
def exp_validation(R: Recorder) -> None:
    d = 2
    Id = eye(d)
    Z = zeros(d, d)
    bad = mat([[F(1, 3), 0], [0, 1]])
    R.check(
        "E11_validation",
        "non-dyadic X rejected",
        C.check_witness(bad, I2, n=1, epsilon=F(1), c=1, copies=1,
                        left=Id, right=Id, G=Z, L=Z, height_constant=1),
        False,
    )
    R.check(
        "E11_validation",
        "non-dyadic Y rejected",
        C.check_witness(I2, bad, n=1, epsilon=F(1), c=1, copies=1,
                        left=Id, right=Id, G=Z, L=Z, height_constant=1),
        False,
    )
    for field, kwargs, expected in (
        ("n=0", dict(n=0), False),
        ("c=0", dict(c=0), False),
        ("copies=0", dict(copies=0), False),
        ("epsilon=0", dict(epsilon=F(0)), False),
        ("height_constant=-1", dict(height_constant=-1), False),
    ):
        base = dict(n=1, epsilon=F(1), c=1, copies=1, left=Id, right=Id, G=Z, L=Z, height_constant=1)
        base.update(kwargs)
        R.check(
            "E11_validation",
            field,
            C.check_witness(I2, I2, **base),
            expected,
        )
    R.check(
        "E11_validation",
        "wrong G shape",
        C.check_witness(I2, I2, n=1, epsilon=F(1), c=1, copies=1,
                        left=Id, right=Id, G=zeros(2, 3), L=Z, height_constant=1),
        False,
    )
    R.check(
        "E11_validation",
        "tiny epsilon still allows copies=1",
        C.check_witness(I2, I2, n=1, epsilon=F(1, 10 ** 6), c=1, copies=1,
                        left=Id, right=Id, G=Z, L=Z, height_constant=0),
        True,
    )
    R.check(
        "E11_validation",
        "different formats allowed: I4 vs I2, n=1, copies=2, eps=1",
        C.check_witness(eye(4), eye(2), n=1, epsilon=F(1), c=1, copies=2,
                        left=eye(4), right=eye(4), G=zeros(4, 4), L=zeros(4, 4),
                        height_constant=0),
        True,
    )
    R.check(
        "E11_validation",
        "empty X/Y rejected",
        C.check_witness([], [], n=1, epsilon=F(1), c=1, copies=1,
                        left=[], right=[], G=[], L=[], height_constant=0),
        False,
    )
    A3 = T.Tensor((2, 2, 2), tuple(F(0) for _ in range(8)))
    B3 = T.Tensor((2, 2, 4), tuple(F(0) for _ in range(16)))
    R.check(
        "E11_validation",
        "atg_tensor wrong map source dimension rejected",
        T.check_witness(
            A3, B3, n=1, epsilon=F(1), c=1, copies=1,
            maps=[[[F(0)] * 2 for _ in range(2)]] * 3,
            G=A3, L=A3, height_constant=0,
        ),
        False,
    )


def main() -> int:
    R = Recorder()
    exp_reflexivity(R)
    exp_zero_source(R)
    exp_scalar_scaling(R)
    exp_identity_top(R)
    exp_diagonal_left(R)
    exp_zero_target(R)
    exp_copy_budget(R)
    exp_error_cases(R)
    exp_block_tensor(R)
    exp_exhaustive_height0(R)
    exp_tensor_three_site(R)
    exp_height_convention(R)
    exp_validation(R)

    total_checks = sum(g["checks"] for g in R.groups.values())
    total_passed = sum(g["passed"] for g in R.groups.values())
    summary = {
        "total_checks": total_checks,
        "total_passed": total_passed,
        "groups": R.groups,
        "tables": R.tables,
    }
    out = HERE / "finite_experiments_results.json"
    out.write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding="utf-8")

    print(f"total checks: {total_checks}, passed: {total_passed}")
    for name, g in R.groups.items():
        status = "OK" if g["passed"] == g["checks"] else "FAIL"
        print(f"  {status:4s} {name}: {g['passed']}/{g['checks']}")
        for f in g["failures"]:
            print("       FAIL", f)
    print(f"results -> {out}")
    return 0 if total_passed == total_checks else 1


if __name__ == "__main__":
    raise SystemExit(main())
