"""Finite two-player reachability/safety games.

For a finite total graph, the attractor of a player to a target is a least
fixed point.  Safety winning regions are complements of the opponent's
attractor to the bad set, i.e. greatest fixed points.  This is a small
executable instance of the alternating exists/forall fixed-point semantics.
"""

from __future__ import annotations

from collections.abc import Hashable, Iterable, Mapping


Vertex = Hashable
Host = Mapping[Vertex, Iterable[Vertex]]
Owners = Mapping[Vertex, int]


def _vertices(graph: Host) -> frozenset[Vertex]:
    vertices = set(graph)
    for successors in graph.values():
        vertices.update(successors)
    return frozenset(vertices)


def attractor(
    graph: Host,
    owners: Owners,
    target: Iterable[Vertex],
    *,
    player: int = 0,
    max_steps: int = 1024,
) -> tuple[frozenset[Vertex], int]:
    """Return ``(winning_region, iteration_count)`` for a reachability target.

    At a vertex owned by ``player`` one successor in the current region is
    enough; at an opponent vertex every successor must be in the region.
    The graph is assumed total; missing successors make an opponent vertex
    fail the ``all`` condition.  On a finite graph stabilization happens in
    at most the number of vertices.
    """
    if isinstance(max_steps, bool) or not isinstance(max_steps, int) or max_steps < 0:
        raise ValueError("max_steps must be a nonnegative integer")
    vertices = _vertices(graph)
    region = frozenset(target)
    if not region <= vertices:
        raise ValueError("target contains a vertex outside the graph")
    for step in range(max_steps + 1):
        next_region = set(region)
        for vertex in vertices - region:
            successors = tuple(graph.get(vertex, ()))
            if owners.get(vertex, 0) == player:
                if any(successor in region for successor in successors):
                    next_region.add(vertex)
            else:
                if all(successor in region for successor in successors):
                    next_region.add(vertex)
        if frozenset(next_region) == region:
            return region, step
        if step == max_steps:
            break
        region = frozenset(next_region)
    return region, max_steps


def attractor_ranks(
    graph: Host,
    owners: Owners,
    target: Iterable[Vertex],
    *,
    player: int = 0,
    max_steps: int = 1024,
) -> tuple[frozenset[Vertex], dict[Vertex, int]]:
    """Attractor region plus the iteration rank of each added vertex."""
    if isinstance(max_steps, bool) or not isinstance(max_steps, int) or max_steps < 0:
        raise ValueError("max_steps must be a nonnegative integer")
    vertices = _vertices(graph)
    region = frozenset(target)
    if not region <= vertices:
        raise ValueError("target contains a vertex outside the graph")
    ranks: dict[Vertex, int] = {vertex: 0 for vertex in region}
    for step in range(max_steps + 1):
        added = set()
        for vertex in vertices - region:
            successors = tuple(graph.get(vertex, ()))
            if owners.get(vertex, 0) == player:
                if any(successor in region for successor in successors):
                    added.add(vertex)
            else:
                if all(successor in region for successor in successors):
                    added.add(vertex)
        if not added:
            return region, ranks
        if step == max_steps:
            break
        for vertex in added:
            ranks[vertex] = step + 1
        region = frozenset(set(region) | added)
    return region, ranks


def winning_strategy(
    graph: Host,
    owners: Owners,
    target: Iterable[Vertex],
    *,
    player: int = 0,
    max_steps: int = 1024,
) -> dict[Vertex, Vertex]:
    """Choose a rank-decreasing memoryless successor at player-owned vertices.

    Only vertices in the player's winning attractor are mapped.  For target
    vertices the chosen successor is arbitrary within the region if one
    exists; for non-target winning vertices the rank strictly decreases.
    """
    region, ranks = attractor_ranks(
        graph, owners, target, player=player, max_steps=max_steps
    )
    strategy: dict[Vertex, Vertex] = {}
    for vertex in region:
        if owners.get(vertex, 0) != player:
            continue
        successors = tuple(graph.get(vertex, ()))
        if not successors:
            continue
        inside = [successor for successor in successors if successor in region]
        if inside:
            strategy[vertex] = min(inside, key=lambda w: ranks[w])
    return strategy


def safety_region(
    graph: Host,
    owners: Owners,
    bad: Iterable[Vertex],
    *,
    player: int = 0,
    max_steps: int = 1024,
) -> tuple[frozenset[Vertex], int]:
    """Return the region from which ``player`` can force avoiding ``bad``."""
    vertices = _vertices(graph)
    opponent_region, steps = attractor(
        graph,
        owners,
        bad,
        player=1 - player,
        max_steps=max_steps,
    )
    return vertices - opponent_region, steps
