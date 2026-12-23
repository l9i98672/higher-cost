"""Finite prototype for higher-order set-valued cost towers.

This is a research scaffold, not a complete semantics.  It provides:

* ``power_set_lift``: lift an operator on sets to an operator on families;
* ``tower``: build successive power-set lifts;
* ``orbit``: finite bounded orbit with cycle detection;
* ``omega_union``: finite prefix of the union-of-iterates sequence.
* ``iterate_to_fixed_point``: bounded iteration ending at a fixed point;
* ``omega_closure``: inflationary closure `X ↦ X ∪ C(X)`.
* ``CostTower``: named access to successive power-set lifts of an operator.
"""

from __future__ import annotations

from collections.abc import Callable, Hashable, Iterable
from dataclasses import dataclass


Set = frozenset[Hashable]
Operator = Callable[[Set], Set]


def power_set_lift(operator: Operator) -> Operator:
    """Lift ``C`` to ``A ↦ {C(a) : a ∈ A}``."""
    return lambda family: frozenset(operator(state) for state in family)


def tower(operator: Operator, depth: int) -> tuple[Operator, ...]:
    """Return ``[op, lift(op), lift(lift(op)), ...]`` up to ``depth``."""
    if isinstance(depth, bool) or not isinstance(depth, int) or depth < 0:
        raise ValueError("depth must be a nonnegative integer")
    levels: list[Operator] = [operator]
    for _ in range(depth):
        levels.append(power_set_lift(levels[-1]))
    return tuple(levels)


@dataclass(frozen=True)
class OrbitResult:
    states: tuple[Set, ...]
    cycle_start: int | None
    cycle_length: int | None
    limit_reached: bool


def orbit(operator: Operator, start: Iterable[Hashable], *, max_steps: int = 1024) -> OrbitResult:
    """Finite orbit with repetition detection."""
    if isinstance(max_steps, bool) or not isinstance(max_steps, int) or max_steps < 0:
        raise ValueError("max_steps must be a nonnegative integer")
    state = frozenset(start)
    states: list[Set] = []
    seen: dict[Set, int] = {}
    for step in range(max_steps + 1):
        if state in seen:
            cycle_start = seen[state]
            return OrbitResult(tuple(states), cycle_start, len(states) - cycle_start, False)
        seen[state] = len(states)
        states.append(state)
        if step == max_steps:
            break
        state = frozenset(operator(state))
    return OrbitResult(tuple(states), None, None, True)


def orbit_set(operator: Operator, start: Iterable[Hashable], *, max_steps: int = 1024) -> Set:
    """Return the set of distinct states seen before the first repetition."""
    return frozenset(orbit(operator, start, max_steps=max_steps).states)


def cycle_states(
    operator: Operator,
    start: Iterable[Hashable],
    *,
    max_steps: int = 1024,
) -> tuple[Set, ...]:
    """Return the periodic part of the orbit, or empty if no cycle was seen."""
    result = orbit(operator, start, max_steps=max_steps)
    if result.cycle_start is None or result.cycle_length is None:
        return ()
    return result.states[result.cycle_start:result.cycle_start + result.cycle_length]


@dataclass(frozen=True)
class CostTower:
    """A tower of power-set lifts of a base set operator."""

    base: Operator

    def level(self, depth: int) -> Operator:
        return tower(self.base, depth)[depth]

    def apply(self, depth: int, state: Iterable[Hashable]) -> Set:
        return self.level(depth)(frozenset(state))

    def iterate(self, depth: int, state: Iterable[Hashable], steps: int) -> Set:
        if isinstance(steps, bool) or not isinstance(steps, int) or steps < 0:
            raise ValueError("steps must be a nonnegative integer")
        current = frozenset(state)
        for _ in range(steps):
            current = self.apply(depth, current)
        return current

    def orbit(
        self,
        depth: int,
        state: Iterable[Hashable],
        *,
        max_steps: int = 1024,
    ) -> OrbitResult:
        return orbit(self.level(depth), state, max_steps=max_steps)


def omega_union(
    operator: Operator,
    start: Iterable[Hashable],
    *,
    max_steps: int = 1024,
) -> tuple[Set, Set, bool]:
    """Return ``(union, last_state, stabilized)`` for a finite prefix.

    ``stabilized`` means the last application produced a subset of the union
    already accumulated, which is a fixed-point certificate for a monotone
    operator.  It is only an observation for non-monotone rules.
    """
    if isinstance(max_steps, bool) or not isinstance(max_steps, int) or max_steps < 0:
        raise ValueError("max_steps must be a nonnegative integer")
    current = frozenset(start)
    accumulated = current
    for _ in range(max_steps):
        next_state = frozenset(operator(current))
        if next_state <= accumulated:
            return accumulated, next_state, True
        accumulated |= next_state
        current = next_state
    return accumulated, current, False


@dataclass(frozen=True)
class ClosureResult:
    """Result of a bounded fixed-point / inflationary iteration."""

    value: Set
    steps: int
    stabilized: bool
    states: tuple[Set, ...]


def iterate_to_fixed_point(
    operator: Operator,
    start: Iterable[Hashable],
    *,
    max_steps: int = 1024,
) -> ClosureResult:
    """Iterate ``X ↦ C(X)`` until ``C(X) = X`` or the budget is exhausted."""
    if isinstance(max_steps, bool) or not isinstance(max_steps, int) or max_steps < 0:
        raise ValueError("max_steps must be a nonnegative integer")
    current = frozenset(start)
    states = [current]
    for step in range(max_steps + 1):
        next_state = frozenset(operator(current))
        if next_state == current:
            return ClosureResult(current, step, True, tuple(states))
        if step == max_steps:
            break
        current = next_state
        states.append(current)
    return ClosureResult(current, max_steps, False, tuple(states))


def omega_closure(
    operator: Operator,
    start: Iterable[Hashable],
    *,
    max_steps: int = 1024,
) -> ClosureResult:
    """Compute a finite prefix of ``X_0 = start, X_{n+1} = X_n ∪ C(X_n)``.

    This is the finite ``ω``-closure of a set under an operator.  On a finite
    universe the sequence is increasing and must stabilize.  If the operator
    is monotone, the stabilized set is a post-fixed point containing ``start``;
    the extra monotonicity is needed for a least-fixed-point statement.
    """
    if isinstance(max_steps, bool) or not isinstance(max_steps, int) or max_steps < 0:
        raise ValueError("max_steps must be a nonnegative integer")
    current = frozenset(start)
    states = [current]
    for step in range(max_steps + 1):
        next_state = frozenset(current | frozenset(operator(current)))
        if next_state == current:
            return ClosureResult(current, step, True, tuple(states))
        if step == max_steps:
            break
        current = next_state
        states.append(current)
    return ClosureResult(current, max_steps, False, tuple(states))
