"""A concrete, limited bridge between Boolean relations and ATG tensors.

For n = d*a, the equivalence relation with d blocks of size a has Boolean
matrix

    I_d ⊗ J_a.

This is exactly a product of shared-index tensors: a joint index of
dimension d supported at both sites, plus singleton indices of dimension a
at each site.  The singleton supports have Delta=0, so the ATG weighted
wire length is

    distance(site0, site1) * log2(d).

The associated set-valued operation C_R(S) is "take the union of all blocks
meeting S"; it is a closure operator.  Only this block-equivalence subclass
is claimed here, not arbitrary union-preserving operators.
"""

from __future__ import annotations

import math
from collections.abc import Iterable, Sequence

from atg_toy import relation_image, weighted_wire_length


def block_relation(n: int, block_size: int) -> frozenset[tuple[int, int]]:
    """Boolean matrix of the equivalence relation with equal-size blocks."""
    return block_relation_rect(n, n, block_size, block_size)


def block_relation_rect(
    n_rows: int, n_cols: int, block_left: int, block_right: int
) -> frozenset[tuple[int, int]]:
    """Rectangular relation: row/column blocks have joint index ``d``.

    Requires ``n_rows = d * block_left`` and
    ``n_cols = d * block_right`` for one common ``d``.
    """
    if (
        n_rows <= 0
        or n_cols <= 0
        or block_left <= 0
        or block_right <= 0
        or n_rows % block_left != 0
        or n_cols % block_right != 0
        or n_rows // block_left != n_cols // block_right
    ):
        raise ValueError("rectangular block dimensions must share the same d")
    d = n_rows // block_left
    return frozenset(
        (i, j)
        for i in range(n_rows)
        for j in range(n_cols)
        if i // block_left == j // block_right
    )


def block_index_structure(n: int, block_size: int):
    """Shared-index data: joint index (d) plus singleton indices (a)."""
    if n <= 0 or block_size <= 0 or n % block_size != 0:
        raise ValueError("n must be positive and divisible by block_size")
    blocks = n // block_size
    return {
        "joint": ((0, 1), blocks),
        "left": ((0,), block_size),
        "right": ((1,), block_size),
    }


def block_index_structure_rect(
    n_rows: int, n_cols: int, block_left: int, block_right: int
):
    """Shared-index structure for the rectangular block relation."""
    block_relation_rect(n_rows, n_cols, block_left, block_right)
    blocks = n_rows // block_left
    return {
        "joint": ((0, 1), blocks),
        "left": ((0,), block_left),
        "right": ((1,), block_right),
    }


def block_atg_cost(n: int, block_size: int, distance: float = 1.0) -> float:
    """ATG cost of the shared-index product for this block relation."""
    sites = [(0.0, 0.0), (distance, 0.0)]
    indices = block_index_structure(n, block_size)
    return weighted_wire_length(sites, indices)


def block_atg_cost_rect(
    n_rows: int, n_cols: int, block_left: int, block_right: int,
    distance: float = 1.0,
) -> float:
    """ATG cost for the rectangular block relation."""
    sites = [(0.0, 0.0), (distance, 0.0)]
    indices = block_index_structure_rect(
        n_rows, n_cols, block_left, block_right
    )
    return weighted_wire_length(sites, indices)


def kron(left: Sequence[Sequence[int]], right: Sequence[Sequence[int]]) -> list[list[int]]:
    """Integer Kronecker product of two matrices."""
    if not left or not right or not left[0] or not right[0]:
        raise ValueError("matrices must be nonempty")
    r_left, c_left = len(left), len(left[0])
    r_right, c_right = len(right), len(right[0])
    if any(len(row) != c_left for row in left) or any(len(row) != c_right for row in right):
        raise ValueError("ragged matrix")
    return [
        [left[i // r_right][j // c_right] * right[i % r_right][j % c_right]
         for j in range(c_left * c_right)]
        for i in range(r_left * r_right)
    ]


def shared_index_tensor(blocks: int, left: int, right: int) -> list[list[int]]:
    """Build the tensor from joint, left-singleton and right-singleton indices."""
    if blocks <= 0 or left <= 0 or right <= 0:
        raise ValueError("dimensions must be positive")
    joint = [[int(i == j) for j in range(blocks)] for i in range(blocks)]
    left_singleton = [[1] for _ in range(left)]
    right_singleton = [[1 for _ in range(right)]]
    return kron(kron(joint, left_singleton), right_singleton)


def block_relation_matrix(n_rows: int, n_cols: int, block_left: int, block_right: int):
    """Dense 0/1 matrix of a rectangular block relation."""
    relation = block_relation_rect(n_rows, n_cols, block_left, block_right)
    return [[int((i, j) in relation) for j in range(n_cols)] for i in range(n_rows)]


def block_operator(n: int, block_size: int):
    """Return the relation-image closure C_R as a set function."""
    relation = block_relation(n, block_size)

    def apply(subset: Iterable[int]) -> frozenset[int]:
        return relation_image(relation, subset)

    return apply


def is_block_closure_operator(n: int, block_size: int, subsets: Iterable[Iterable[int]]) -> bool:
    """Check extensivity, monotonicity, idempotence on given subsets."""
    apply = block_operator(n, block_size)
    values = [frozenset(s) for s in subsets]
    for s in values:
        if not s <= apply(s):
            return False
        if apply(apply(s)) != apply(s):
            return False
    for a in values:
        for b in values:
            if a <= b and not apply(a) <= apply(b):
                return False
    return True


def block_cost_from_blocks(n: int, block_size: int, distance: float = 1.0) -> float:
    """Explicit special case of the ATG formula: distance * log2(n/a)."""
    if n <= 0 or block_size <= 0 or n % block_size != 0:
        raise ValueError("n must be positive and divisible by block_size")
    return distance * math.log2(n // block_size)
