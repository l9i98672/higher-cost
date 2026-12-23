"""Dense finite tensors on an arbitrary finite number of sites.

This extends the two-site Definition 5.1 witness checker to an arbitrary
number of sites.  A tensor is stored as a row-major tuple of rational
entries.  The operations are finite and exact; they are still a witness
checker, not an asymptotic decision procedure.
"""

from __future__ import annotations

from collections.abc import Callable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import prod

from atg_compare import dyadic_height, matrix_height, _within_copy_budget


Matrix = list[list[Fraction]]


def _index_of(shape: tuple[int, ...], coords: tuple[int, ...]) -> int:
    index = 0
    for size, coordinate in zip(shape, coords):
        index = index * size + coordinate
    return index


def _coords(shape: tuple[int, ...], index: int) -> tuple[int, ...]:
    result: list[int] = []
    for size in reversed(shape):
        result.append(index % size)
        index //= size
    return tuple(reversed(result))


@dataclass(frozen=True)
class Tensor:
    shape: tuple[int, ...]
    data: tuple[Fraction, ...]

    def __post_init__(self) -> None:
        if any(d < 1 for d in self.shape):
            raise ValueError("all tensor dimensions must be positive")
        if len(self.data) != prod(self.shape):
            raise ValueError("data length does not match shape")

    @classmethod
    def from_function(
        cls, shape: tuple[int, ...], value: Callable[[tuple[int, ...]], Fraction]
    ) -> "Tensor":
        entries = tuple(
            Fraction(value(idx)) for idx in product(*(range(d) for d in shape))
        )
        return cls(shape, entries)

    def __getitem__(self, coords: tuple[int, ...]) -> Fraction:
        if len(coords) != len(self.shape):
            raise ValueError("coordinate rank mismatch")
        return self.data[_index_of(self.shape, coords)]

    def with_data(self, data: Sequence[Fraction]) -> "Tensor":
        return Tensor(self.shape, tuple(Fraction(x) for x in data))


def tensor_power(tensor: Tensor, exponent: int) -> Tensor:
    if exponent < 0:
        raise ValueError("exponent must be nonnegative")
    if exponent == 0:
        return Tensor((1,) * len(tensor.shape), (Fraction(1),))
    result = tensor
    for _ in range(exponent - 1):
        result = _product_same_rank(result, tensor)
    return result


def _product_same_rank(left: Tensor, right: Tensor) -> Tensor:
    if len(left.shape) != len(right.shape):
        raise ValueError("tensor ranks differ")
    out_shape = tuple(a * b for a, b in zip(left.shape, right.shape))
    data = [Fraction(0) for _ in range(prod(out_shape))]
    for a in product(*(range(d) for d in left.shape)):
        for b in product(*(range(d) for d in right.shape)):
            out = tuple(a[i] * right.shape[i] + b[i] for i in range(len(a)))
            data[_index_of(out_shape, out)] = left[a] * right[b]
    return Tensor(out_shape, tuple(data))


def direct_sum_copies(tensor: Tensor, copies: int) -> Tensor:
    if copies < 1:
        raise ValueError("copies must be positive")
    out_shape = tuple(copies * d for d in tensor.shape)
    data = [Fraction(0) for _ in range(prod(out_shape))]
    for copy in range(copies):
        for idx in product(*(range(d) for d in tensor.shape)):
            out = tuple(copy * d + idx[i] for i, d in enumerate(tensor.shape))
            data[_index_of(out_shape, out)] = tensor[idx]
    return Tensor(out_shape, tuple(data))


def restrict(tensor: Tensor, maps: Sequence[Matrix]) -> Tensor:
    """Restrict each site by ``maps[i]`` of shape target_i × source_i."""
    if len(maps) != len(tensor.shape):
        raise ValueError("number of restriction maps does not match tensor rank")
    for i, map_i in enumerate(maps):
        if len(map_i) != 0 and len(map_i[0]) != tensor.shape[i]:
            raise ValueError(f"map {i} has wrong source dimension")
    out_shape = tuple(len(map_i) for map_i in maps)
    data = [Fraction(0) for _ in range(prod(out_shape))]
    for target in product(*(range(d) for d in out_shape)):
        total = Fraction(0)
        for source in product(*(range(d) for d in tensor.shape)):
            coeff = Fraction(1)
            for i, map_i in enumerate(maps):
                coeff *= map_i[target[i]][source[i]]
                if coeff == 0:
                    break
            if coeff:
                total += coeff * tensor[source]
        data[_index_of(out_shape, target)] = total
    return Tensor(out_shape, tuple(data))


def tensor_add(left: Tensor, right: Tensor) -> Tensor:
    if left.shape != right.shape:
        raise ValueError("tensor shapes differ")
    return Tensor(left.shape, tuple(a + b for a, b in zip(left.data, right.data)))


def tensor_sub(left: Tensor, right: Tensor) -> Tensor:
    if left.shape != right.shape:
        raise ValueError("tensor shapes differ")
    return Tensor(left.shape, tuple(a - b for a, b in zip(left.data, right.data)))


def tensor_height(tensor: Tensor) -> int | None:
    heights = [dyadic_height(x) for x in tensor.data]
    if any(h is None for h in heights):
        return None
    return max(heights, default=0)


def check_witness(
    X: Tensor,
    Y: Tensor,
    *,
    n: int,
    epsilon: float | Fraction | int,
    c: int,
    copies: int,
    maps: Sequence[Matrix],
    G: Tensor,
    L: Tensor,
    height_constant: int,
) -> bool:
    """Check a finite Definition 5.1 witness for arbitrary tensor rank."""
    if (
        n < 1
        or c < 1
        or copies < 1
        or height_constant < 0
        or epsilon <= 0
    ):
        return False
    if tensor_height(X) is None or tensor_height(Y) is None:
        return False
    if not _within_copy_budget(copies, epsilon, n):
        return False
    try:
        if len(maps) != len(X.shape):
            return False
        Xn = tensor_power(X, n)
        Yn = tensor_power(Y, n)
        P = restrict(direct_sum_copies(Yn, copies), maps)
        if P.shape != Xn.shape or G.shape != Xn.shape or L.shape != Xn.shape:
            return False
        if any(matrix_height(map_i) is None for map_i in maps):
            return False
        if any(matrix_height(map_i) > height_constant * n for map_i in maps):
            return False
        if tensor_add(tensor_add(P, G), L) != Xn:
            return False
        modulus = 2 ** (c * n)
        bound = Fraction(1, modulus)
        for value in G.data:
            if value.denominator != 1 or value.numerator % modulus != 0:
                return False
        if any(abs(value) > bound for value in L.data):
            return False
        return True
    except ValueError:
        return False


__all__ = [
    "Tensor",
    "check_witness",
    "direct_sum_copies",
    "restrict",
    "tensor_add",
    "tensor_height",
    "tensor_power",
    "tensor_sub",
]
