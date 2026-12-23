"""Finite interval abstraction prototype for set-valued costs.

The concrete domain is finite sets of integers.  An abstract value is either
``None`` (the empty set, bottom) or a closed interval ``(lo, hi)``.  For a
finite set S, ``alpha(S)`` is its convex hull; ``gamma`` maps an interval to
all integers in it.  This is a small executable instance of a Galois
connection:

    S ⊆ gamma(I)  ⇔  alpha(S) ≤ I

where abstract order is interval inclusion.  The module is a prototype; the
general soundness theorem for fixed points belongs in the Lean development.
"""

from __future__ import annotations

from collections.abc import Callable, Hashable, Iterable


Interval = tuple[int, int] | None
ConcreteOperator = Callable[[frozenset[int]], Iterable[int]]


def alpha(state: Iterable[int]) -> Interval:
    """Abstract a finite integer set by its smallest containing interval."""
    values = frozenset(state)
    if not values:
        return None
    return (min(values), max(values))


def gamma(interval: Interval) -> frozenset[int]:
    """Concretize an interval; bottom concretizes to the empty set."""
    if interval is None:
        return frozenset()
    lo, hi = interval
    if lo > hi:
        raise ValueError("interval lower bound must not exceed upper bound")
    return frozenset(range(lo, hi + 1))


def interval_le(left: Interval, right: Interval) -> bool:
    """Abstract order: inclusion of intervals, with bottom least."""
    if left is None:
        return True
    if right is None:
        return False
    return right[0] <= left[0] and left[1] <= right[1]


def in_galois_relation(state: Iterable[int], interval: Interval) -> bool:
    """The concrete side of the Galois relation."""
    return frozenset(state) <= gamma(interval)


def abstract_operator(
    operator: ConcreteOperator,
    interval: Interval,
) -> Interval:
    """The best abstract image of a concrete set operator on an interval."""
    return alpha(operator(gamma(interval)))


def is_sound_step(operator: ConcreteOperator, state: Iterable[int]) -> bool:
    """Check one-step soundness: alpha(F(S)) ≤ F#(alpha(S)).

    The check is meaningful when the concrete operator is monotone; this
    function is an executable test, not a proof of monotonicity.
    """
    concrete = alpha(operator(frozenset(state)))
    abstract = abstract_operator(operator, alpha(state))
    return interval_le(concrete, abstract)
