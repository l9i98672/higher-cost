"""Random finite search for vertex-deleted induced-price deck collisions.

The deck D1(G) is the multiset of induced edge-count histograms of G-v.
This is the unit-edge-price specialization of the f2toy price-family deck
studied in f2toy-model/PRICE_FAMILY_STRUCTURE.md.

Optional dependency: networkx (used only for random graph generation and
isomorphism checks); set NETWORKX_RESEARCH_PATH to a site-packages directory
if networkx is not on sys.path.
"""

from __future__ import annotations

import os
import sys

if os.environ.get("NETWORKX_RESEARCH_PATH"):
    sys.path.insert(0, os.environ["NETWORKX_RESEARCH_PATH"])

import networkx as nx


def profile_ints(G, n):
    adj = [0] * n
    for u, v in G.edges():
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    F = [0] * (1 << n)
    for S in range(1, 1 << n):
        b = S & -S
        i = b.bit_length() - 1
        rest = S ^ b
        F[S] = F[rest] + (adj[i] & rest).bit_count()
    return F


def deck_key(G, n):
    F = profile_ints(G, n)
    cards = []
    for v in range(n):
        bit = 1 << v
        counts = {}
        for S in range(1 << n):
            if not (S & bit):
                val = F[S]
                counts[val] = counts.get(val, 0) + 1
        cards.append(tuple(sorted(counts.items())))
    return tuple(sorted(cards))


def main():
    samples_per_case = 2000
    for n in (8, 9, 10, 11):
        for p in (0.2, 0.4, 0.6):
            base = 20261223 + n * 100 + int(p * 100)
            seen = {}
            for k in range(samples_per_case):
                G = nx.gnp_random_graph(n, p, seed=base + k)
                key = deck_key(G, n)
                if key in seen:
                    H = seen[key]
                    if not nx.is_isomorphic(G, H):
                        print("COLLISION", n, p, k, sorted(G.edges()), sorted(H.edges()))
                        return
                else:
                    seen[key] = G.copy()
            print(f"n={n} p={p} samples={samples_per_case} distinct={len(seen)} no collision")
        print(f"done n={n}")


if __name__ == "__main__":
    main()
