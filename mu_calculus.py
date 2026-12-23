"""Finite modal mu-calculus prototype with least/greatest fixed points.

Formulas are built from state constants, variables, union/intersection, the
existential and universal next modalities, and least/greatest fixed-point
binders.  On a finite graph the fixed-point unfoldings are computed by
iteration from the bottom/top of the powerset lattice.  This is a small
executable model of nested alternating fixed points; positivity of bound
variables is assumed by the syntax (there is no negation constructor).
"""

from __future__ import annotations

from collections.abc import Hashable, Iterable, Mapping
from dataclasses import dataclass


Vertex = Hashable
StateSet = frozenset[Vertex]


@dataclass(frozen=True)
class Var:
    name: Hashable


@dataclass(frozen=True)
class Const:
    states: StateSet


@dataclass(frozen=True)
class Union:
    left: "Formula"
    right: "Formula"


@dataclass(frozen=True)
class Inter:
    left: "Formula"
    right: "Formula"


@dataclass(frozen=True)
class Diamond:
    body: "Formula"


@dataclass(frozen=True)
class Box:
    body: "Formula"


@dataclass(frozen=True)
class Lfp:
    variable: Hashable
    body: "Formula"


@dataclass(frozen=True)
class Gfp:
    variable: Hashable
    body: "Formula"


Formula = Var | Const | Union | Inter | Diamond | Box | Lfp | Gfp


def evaluate(
    formula: Formula,
    vertices: Iterable[Vertex],
    successors: Mapping[Vertex, Iterable[Vertex]],
    environment: Mapping[Hashable, StateSet] | None = None,
    *,
    max_fixpoint_steps: int | None = None,
) -> StateSet:
    """Evaluate a formula on a finite graph."""
    universe = frozenset(vertices)
    env = dict(environment or {})
    limit = (1 << len(universe)) if max_fixpoint_steps is None else max_fixpoint_steps

    def eval_formula(node: Formula, local_env: Mapping[Hashable, StateSet]) -> StateSet:
        if isinstance(node, Var):
            if node.name not in local_env:
                raise ValueError(f"free variable {node.name!r}")
            return local_env[node.name]
        if isinstance(node, Const):
            if not node.states <= universe:
                raise ValueError("constant contains a vertex outside the graph")
            return node.states
        if isinstance(node, Union):
            return eval_formula(node.left, local_env) | eval_formula(node.right, local_env)
        if isinstance(node, Inter):
            return eval_formula(node.left, local_env) & eval_formula(node.right, local_env)
        if isinstance(node, Diamond):
            value = eval_formula(node.body, local_env)
            return frozenset(
                vertex for vertex in universe
                if any(successor in value for successor in successors.get(vertex, ()))
            )
        if isinstance(node, Box):
            value = eval_formula(node.body, local_env)
            return frozenset(
                vertex for vertex in universe
                if all(successor in value for successor in successors.get(vertex, ()))
            )
        if isinstance(node, Lfp):
            value: StateSet = frozenset()
            for _ in range(limit + 1):
                next_value = eval_formula(node.body, {**local_env, node.variable: value})
                if next_value == value:
                    return value
                value = next_value
            raise RuntimeError("least fixed point did not stabilize")
        if isinstance(node, Gfp):
            value = universe
            for _ in range(limit + 1):
                next_value = eval_formula(node.body, {**local_env, node.variable: value})
                if next_value == value:
                    return value
                value = next_value
            raise RuntimeError("greatest fixed point did not stabilize")
        raise TypeError(f"unknown formula node {node!r}")

    return eval_formula(formula, env)
