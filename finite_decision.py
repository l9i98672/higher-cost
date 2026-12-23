"""Finite-state orbit decision with an explicit 2^n step bound.

This module is deliberately limited to a finite universe `U`.  A
deterministic operator on subsets of `U` can be iterated until a repetition
occurs; there are at most ``2 ** len(U)`` distinct subsets, so the search
terminates.  The result is a finite certificate, not a decision procedure
for infinite or Turing-computable rules.
"""

from __future__ import annotations

from collections.abc import Hashable, Iterable
from dataclasses import dataclass

from prototype import Operator, OrbitResult, orbit


@dataclass(frozen=True)
class FiniteDecision:
    """A finite orbit certificate for an operator on a finite universe."""

    orbit: OrbitResult
    universe_size: int
    bound: int


def decide_finite_orbit(
    operator: Operator,
    start: Iterable[Hashable],
    *,
    universe: Iterable[Hashable],
) -> FiniteDecision:
    """Return an orbit certificate guaranteed to terminate on finite `U`.

    The operator must map subsets of `universe` to subsets of `universe`;
    otherwise ``ValueError`` is raised.  The iteration budget is
    ``2 ** |universe|``, one more than the number of possible subsets.
    """
    universe_set = frozenset(universe)
    start_set = frozenset(start)
    if not start_set <= universe_set:
        raise ValueError("start must be a subset of universe")
    bound = 1 << len(universe_set)
    result = orbit(operator, start_set, max_steps=bound)
    if any(not state <= universe_set for state in result.states):
        raise ValueError("operator leaves the declared finite universe")
    if result.limit_reached or result.cycle_start is None or result.cycle_length is None:
        raise RuntimeError("finite orbit did not repeat within its theoretical bound")
    return FiniteDecision(result, len(universe_set), bound)
