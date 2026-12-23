"""Small, dependency-free ATG toy calculations.

This module only implements the planar convex-hull part of the standard
shared-index cost and finite Boolean relation operations.  It is a sanity
tool, not a claim that an arbitrary set-valued cost operator is an ATG
tensor.
"""

from __future__ import annotations

import math
from collections.abc import Iterable, Mapping
from typing import Hashable


Point = tuple[float, float]
Relation = frozenset[tuple[Hashable, Hashable]]


def _cross(o: Point, a: Point, b: Point) -> float:
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def _convex_hull(points: Iterable[Point]) -> list[Point]:
    pts = sorted(set(points))
    if len(pts) <= 1:
        return pts

    lower: list[Point] = []
    for p in pts:
        while len(lower) >= 2 and _cross(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)

    upper: list[Point] = []
    for p in reversed(pts):
        while len(upper) >= 2 and _cross(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)

    return lower[:-1] + upper[:-1]


def delta(points: Iterable[Point]) -> float:
    """Half-perimeter of the planar convex hull.

    For a segment this is its length, and for a single point it is zero,
    matching the convention in the ATG source.
    """
    hull = _convex_hull(points)
    if len(hull) <= 1:
        return 0.0
    if len(hull) == 2:
        (x0, y0), (x1, y1) = hull
        return math.hypot(x1 - x0, y1 - y0)
    perimeter = sum(
        math.hypot(hull[(i + 1) % len(hull)][0] - x, hull[(i + 1) % len(hull)][1] - y)
        for i, (x, y) in enumerate(hull)
    )
    return perimeter / 2.0


def weighted_wire_length(
    sites: Iterable[Point],
    indices: Mapping[Hashable, tuple[Iterable[int], int]],
) -> float:
    """Evaluate ``sum_I delta(I) * log2(dimension)`` for shared indices."""
    site_list = list(sites)
    total = 0.0
    for label, (support, dimension) in indices.items():
        support_list = list(support)
        if dimension < 1:
            raise ValueError(f"index {label!r} has dimension below 1")
        if any(i < 0 or i >= len(site_list) for i in support_list):
            raise ValueError(f"index {label!r} has an invalid support point")
        total += delta(site_list[i] for i in support_list) * math.log2(dimension)
    return total


def relation_image(relation: Relation, subset: Iterable[Hashable]) -> frozenset[Hashable]:
    """Boolean relation image of a subset."""
    source = frozenset(subset)
    return frozenset(y for x, y in relation if x in source)


def boolean_compose(first: Relation, second: Relation) -> Relation:
    """Boolean matrix multiplication: ``second ∘ first``."""
    return frozenset(
        (x, z)
        for x, y in first
        for y2, z in second
        if y == y2
    )


def boolean_power(relation: Relation, exponent: int) -> Relation:
    """Relation power; ``exponent=0`` is the identity on vertices in the relation."""
    if exponent < 0:
        raise ValueError("exponent must be nonnegative")
    vertices = {x for pair in relation for x in pair}
    if exponent == 0:
        return frozenset((v, v) for v in vertices)
    result: Relation = frozenset(relation)
    for _ in range(exponent - 1):
        result = boolean_compose(result, relation)
    return result


def finite_reachability(relation: Relation) -> Relation:
    """Union of all positive Boolean powers until stabilization."""
    vertices = {x for pair in relation for x in pair}
    closure = frozenset(relation)
    while True:
        next_closure = closure | boolean_compose(closure, relation)
        if next_closure == closure:
            return closure
        closure = next_closure
        # The loop is finite because the vertex set is finite.
        if len(closure) > len(vertices) ** 2:
            raise RuntimeError("relation closure did not stabilize")
