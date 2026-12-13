"""Independent exact rank and reachability checks for the cyclic simplex.

Run with Python 3.10 or newer. Only the standard library is needed.
Matrices are tuples of rows. All arithmetic is over the integers.
"""

from argparse import ArgumentParser
from itertools import product
from math import gcd


def columns(a):
    return tuple(zip(*a))


def outer(x, y):
    return tuple(tuple(a * b for b in y) for a in x)


def multiply(a, b):
    cols = columns(b)
    return tuple(tuple(sum(i * j for i, j in zip(r, c)) for c in cols) for r in a)


def add(a, b):
    return tuple(tuple(x + y for x, y in zip(r, s)) for r, s in zip(a, b))


def scale(k, a):
    return tuple(tuple(k * x for x in row) for row in a)


def basis(matrices):
    """Fraction-free elimination. Yield original linearly independent matrices."""
    pivots = {}
    for matrix in matrices:
        row = [x for r in matrix for x in r]
        for i, x in enumerate(row):
            if not x:
                continue
            if i not in pivots:
                pivots[i] = row
                yield matrix
                break
            pivot = pivots[i]
            row[i:] = [pivot[i] * a - x * b for a, b in zip(row[i:], pivot[i:])]
            d = gcd(*row[i:])
            if d > 1:
                row[i:] = [x // d for x in row[i:]]


def check(n):
    N = n + 1
    L = n * (n - 1) + 1
    identity = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
    f = identity + ((-1,) * n,)
    D = columns(f[1:])
    R = outer(f[0], identity[-1])
    powers = [identity]
    for _ in range(N):
        powers.append(multiply(D, powers[-1]))
    assert powers[-1] == identity
    rows = [power[-1] for power in powers[:-1]]
    assert [row[0] for row in rows] == [0] * (n - 1) + [1, -1]

    # H of the channel construction at c = 2, multiplied by 2^(N-1).
    H = scale(0, identity)
    for j, row in enumerate(rows):
        H = add(H, scale(2 ** (N - 1 - j), outer(row, row)))
    assert multiply(columns(D), multiply(H, D)) == add(scale(2, H), scale(1 - 2**N, outer(rows[0], rows[0])))
    assert multiply(columns(R), multiply(H, R)) == scale(H[0][0], outer(rows[0], rows[0]))

    products = [identity]
    profile = []
    for k in range(1, L + 1):
        products = list(basis(multiply(g, x) for g in (D, R) for x in products))
        profile.append(len(products))

    # Cross-check the last two steps against an independent semigroup calculation.
    grid = list(product(range(N), repeat=2))
    reachable = {a * n + b * N for a, b in grid}
    for k in (L - 1, L):
        pairs = {(i, j) for i, j in grid if k - 1 - i - j in reachable}
        independent = list(basis(outer(f[i], rows[j]) for i, j in sorted(pairs)))
        assert len(list(basis(independent + [powers[k % N]]))) == profile[k - 1]
        if k == L - 1:
            assert len(independent) == n * n - 2
            assert all((i + j) % N not in (0, n) and (i, j) != (n, n) for i, j in pairs)
        else:
            assert len(independent) == n * n
            assert all((i + j) % N in (0, 1) or (i, j) in pairs for i, j in grid)
            assert (0, 0) in pairs
    assert profile[-3:] == [n * n - 2, n * n - 1, n * n]
    return profile


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", default=7, type=int)
    args = parser.parse_args()
    if args.max_n < 2:
        parser.error("max-n must be at least 2")
    if not __debug__:
        parser.error("run without -O to keep assertions active")
    for n in range(2, args.max_n + 1):
        profile = check(n)
        print(f"n={n}, L={len(profile)}, exact ranks={profile}")


if __name__ == "__main__":
    main()
