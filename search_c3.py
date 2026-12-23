"""Finite search for C3: singleton observations vs full lifted behavior.

A monotone map F : P(U) -> P(U) is represented by a tuple of n upsets
(one per output element) on the Boolean lattice of subsets of U.
We compare operators by:

* singleton_values: F({x}) for every x;
* singleton_orbits: the complete orbit of {x} under F for every x;
* full lift: F(S) for every S (equivalently L(F) on singleton families).

The goal is not to prove a conjecture, but to make the finite facts behind
candidate C3 explicit.
"""

from __future__ import annotations

from itertools import product


def is_upset(mask: int, n: int) -> bool:
    for s in range(1 << n):
        if not (mask >> s) & 1:
            continue
        for x in range(n):
            t = s | (1 << x)
            if not ((mask >> t) & 1):
                return False
    return True


def upsets(n: int) -> list[int]:
    return [m for m in range(1 << (1 << n)) if is_upset(m, n)]


def monotone_maps(n: int) -> list[tuple[int, ...]]:
    ups = upsets(n)
    return [tuple(parts) for parts in product(ups, repeat=n)]


def apply_map(n: int, func: tuple[int, ...], s: int) -> int:
    out = 0
    for k, up in enumerate(func):
        if (up >> s) & 1:
            out |= 1 << k
    return out


def apply_all(n: int, func: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(apply_map(n, func, s) for s in range(1 << n))


def orbit_signature(n: int, func: tuple[int, ...], start: int) -> tuple[int, ...]:
    seen: dict[int, int] = {}
    seq: list[int] = []
    cur = start
    while cur not in seen:
        seen[cur] = len(seq)
        seq.append(cur)
        cur = apply_map(n, func, cur)
    return tuple(seq)


def classify(n: int, funcs, signature) -> dict:
    groups: dict[tuple, list[tuple[int, ...]]] = {}
    for f in funcs:
        sig = signature(n, f)
        groups.setdefault(sig, []).append(f)
    ambiguous = {k: v for k, v in groups.items() if len(v) > 1}
    return {
        "total": len(funcs),
        "signatures": len(groups),
        "ambiguous_signatures": len(ambiguous),
        "ambiguous_maps": sum(len(v) for v in ambiguous.values()),
        "max_class": max((len(v) for v in groups.values()), default=0),
        "ambiguous": ambiguous,
    }


def singleton_values_sig(n: int, f):
    return tuple(apply_map(n, f, 1 << x) for x in range(n))


def singleton_orbits_sig(n: int, f):
    return tuple(orbit_signature(n, f, 1 << x) for x in range(n))


def is_inflationary(n: int, f) -> bool:
    return all((apply_map(n, f, s) & s) == s for s in range(1 << n))


def is_contractive(n: int, f) -> bool:
    return all(apply_map(n, f, s) & ~s == 0 for s in range(1 << n))


def is_union_preserving(n: int, f) -> bool:
    return all(
        apply_map(n, f, s | t) == (apply_map(n, f, s) | apply_map(n, f, t))
        for s in range(1 << n)
        for t in range(1 << n)
    )


def report(n: int) -> None:
    all_maps = monotone_maps(n)
    variants = [
        ("monotone", all_maps),
        ("monotone+inflationary", [f for f in all_maps if is_inflationary(n, f)]),
        ("monotone+contractive", [f for f in all_maps if is_contractive(n, f)]),
        ("monotone+union-preserving", [f for f in all_maps if is_union_preserving(n, f)]),
        ("monotone+union-preserving+empty",
         [f for f in all_maps if is_union_preserving(n, f) and apply_map(n, f, 0) == 0]),
    ]
    for label, funcs in variants:
        for sig_name, sig in [
            ("singleton_values", singleton_values_sig),
            ("singleton_orbits", singleton_orbits_sig),
        ]:
            r = classify(n, funcs, sig)
            print(
                f"n={n} {label} {sig_name}: total={r['total']} "
                f"signatures={r['signatures']} ambiguous={r['ambiguous_signatures']} "
                f"ambiguous_maps={r['ambiguous_maps']} max_class={r['max_class']}"
            )
            if sig_name == "singleton_values" and r["ambiguous"]:
                sig_key, fs = next(iter(r["ambiguous"].items()))
                f, g = fs[0], fs[1]
                diff = next(
                    s for s in range(1 << n) if apply_map(n, f, s) != apply_map(n, g, s)
                )
                print("  example singleton signature", sig_key)
                print("  F", apply_all(n, f))
                print("  G", apply_all(n, g))
                print("  first differing set", diff)


if __name__ == "__main__":
    for n in (1, 2, 3):
        report(n)
