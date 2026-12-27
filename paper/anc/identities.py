"""Exact finite checks for the progression sieve. Python 3.9+, standard library."""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import lcm, prod


@lru_cache(None)
def divisors(n):
    return tuple(d for d in range(1, n + 1) if n % d == 0)


@lru_cache(None)
def ramanujan(d, k):
    # The sum over all d-th roots is the sum over exact orders dividing d.
    return (d if k % d == 0 else 0) - sum(
        ramanujan(e, k) for e in divisors(d) if e < d
    )


def walsh(values):
    """Unnormalised transform in place, with coordinates indexed by masks."""
    step = 1
    while step < len(values):
        for start in range(0, len(values), 2 * step):
            for i in range(start, start + step):
                x, y = values[i], values[i + step]
                values[i], values[i + step] = x + y, x - y
        step *= 2


def spectrum(classes):
    # Two one-bit levels for 2 and a single two-bit level for 3.
    # Bits 3 and 2 are the two successive levels. Bits 1 and 0 select
    # one of four labels at 3. All 2^6 * 3^4 labellings have equal weight.
    period = 12
    hit = [int(any(n % q == r for q, r in classes)) for n in range(period)]
    masses = {
        d: Fraction(
            sum(ramanujan(d, i - j)
                for i, a in enumerate(hit) if a
                for j, b in enumerate(hit) if b),
            period**2,
        )
        for d in divisors(period)
    }
    assert sum(masses.values()) == Fraction(sum(hit), period)
    # Character order d needs the first v_2(d) binary blocks, and
    # both bits of the ternary block exactly when 3 divides d.
    masks = {1: 0, 2: 8, 3: 3, 4: 12, 6: 11, 12: 15}
    table = [[hit[(9 * u + 4 * v) % 12] for v in range(3)] for u in range(4)]
    squares = [0] * 16
    count = 0
    for a in product(range(2), repeat=6):
        rows = [table[a[i] + 2 * a[2 + 2 * i + j]]
                for i in range(2) for j in range(2)]
        for b in product(range(3), repeat=4):
            values = [row[t] for row in rows for t in b]
            walsh(values)
            for mask, value in enumerate(values):
                squares[mask] += value * value
            count += 1

    assert count == 5184
    for mask, square in enumerate(squares):
        actual = Fraction(square, count * 16**2)
        expected = sum(
            mass / 2**bin(masks[d]).count("1")
            for d, mass in masses.items() if mask & ~masks[d] == 0
        )
        assert actual == expected, (classes, mask, actual, expected)
    return count



def shifts(classes):
    """All starts, shifts, corners and faces for the same order masks as spectrum."""
    m = 12
    # Repeat the last level to match the four-bit tree above. Independent
    # shifts in the same subgroup can be used for both copies.
    generators = (4, 4, 6, 3)
    masks = {d: sum(1 << j for j, h in enumerate(generators) if h % d)
             for d in divisors(m)}
    f = [int(any(n % q == r for q, r in classes)) for n in range(m)]
    masses = {d: Fraction(sum(ramanujan(d, i-j) * a * b
                              for i, a in enumerate(f) for j, b in enumerate(f)), m*m)
              for d in divisors(m)}
    totals = [[0]*16 for _ in range(16)]
    trials = 0
    for v in product(*(range(0, m, h) for h in generators)):
        offsets = [sum(v[j] for j in range(4) if x >> j & 1) for x in range(16)]
        for n in range(m):
            values = [f[(n+a) % m] for a in offsets]
            trials += 1
            for x in range(16):
                diffs = [(-1)**bin(a).count("1")*values[x ^ a] for a in range(16)]
                for bit in (1, 2, 4, 8):
                    for j in range(16):
                        if j & bit:
                            diffs[j] += diffs[j ^ bit]
                for j, d in enumerate(diffs):
                    totals[x][j] += d*d
    for row in totals:
        for mask, s in enumerate(row):
            expected = sum(a for d, a in masses.items() if not (mask & ~masks[d]))
            assert Fraction(s, trials) == 2**bin(mask).count("1") * expected
    return trials*16*16


@lru_cache(None)
def project(values, cutoff):
    """Projection to reduced denominators at most cutoff via exact orders."""
    m = len(values)
    kernel = [sum(ramanujan(d, k) for d in divisors(m) if d <= cutoff)
              for k in range(m)]
    return tuple(Fraction(sum(v * kernel[(i - j) % m]
                              for j, v in enumerate(values)), m)
                 for i in range(m))


def witnesses(tests):
    period = lcm(*(q for q, _ in tests))
    miss = tuple(int(all(n % q not in s for q, s in tests))
                 for n in range(period))
    first = []
    for i, (q, residues) in enumerate(tests):
        for r in residues:
            indices = range(r, period, q)
            active = tuple(int(all(n % d not in s for d, s in tests[:i]))
                           for n in indices)
            first.append((indices, active))

    for cutoff in range(1, period + 1):
        upper = [Fraction(0)] * period
        for indices, active in first:
            for n, value in zip(indices, project(active, cutoff)):
                upper[n] += value
        lower = project(miss, cutoff)
        for f, u, p in zip(miss, upper, lower):
            assert (1 - u)**2 == f + (u - (1 - f))**2
            assert 2 * p - p**2 - 2 * (1 - f) * abs(p) <= f
        if cutoff == period:
            assert lower == miss and upper == [1 - v for v in miss]
    return period**2


def cycles():
    # Three distinct values suffice for each polynomial identity of degree <= 2.
    for k in range(3):
        b = 17 * k + 8
        r, s, u, v = 5 * k + 3, 3 * k + 2, 2 * k + 1, 9 * k + 5
        assert 0 < u < r < b and 0 < s < v < b
        assert r**2 + s**2 == u * b + v
        assert u**2 + v**2 == r * b + s


def discrepancy(moduli, accept_odd=False):
    """Check both signs for the half-block system and its parity variant."""
    m = prod(moduli)
    assert m == lcm(*moduli) and (not accept_odd or m % 2 == 1)
    allowed = [{(m // q * j) % q for j in range(q // 2)} for q in moduli]
    scale = 2 if accept_odd else 1
    period = scale * m
    values = [
        int((accept_odd and n % 2) or
            all(n % q in residues for q, residues in zip(moduli, allowed)))
        for n in range(period)
    ]
    density = prod(Fraction(q // 2, q) for q in moduli)
    if accept_odd:
        density = (1 + density) / 2
        assert Fraction(1, 2) <= density <= Fraction(3, 4)
    assert Fraction(sum(values), period) == density
    if moduli == (7, 11) and not accept_odd:
        assert allowed == [{0, 1, 4}, {0, 3, 6, 7, 10}]
        assert sum(values[7:37]) == 11 and sum(values[44:74]) == 1
        assert values[50] == 1

    # A rational lower approximation to pi makes the test slightly stronger.
    bound = Fraction(2, scale) * Fraction(50, 157) ** (len(moduli) + 1)
    prefix = [0]
    for value in values * 2:
        prefix.append(prefix[-1] + value)
    lengths = range(scale * max(moduli), m // 2 + 1)
    assert lengths
    for x in lengths:
        counts = [prefix[a + x] - prefix[a] for a in range(period)]
        assert Fraction(max(counts), x) - density >= bound, (moduli, x, "+")
        assert density - Fraction(min(counts), x) >= bound, (moduli, x, "-")
    return len(lengths)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    systems = [
        [(4, 0), (6, 0)],
        [(6, 1), (4, 0), (12, 2), (3, 0)],
        [(12, 3), (3, 1), (4, 2)],
    ]
    print("Tree labellings across three systems:", sum(map(spectrum, systems)))
    print("Additive shift, start, corner and face choices:", sum(map(shifts, systems)))
    checks = witnesses([(4, {0, 1}), (6, {0, 3}), (3, {0}), (4, {1})])
    checks += witnesses([(10, {3, 4}), (15, {7}), (12, {8, 10}), (5, {0}),
                         (6, {5}), (20, {11})])
    print("Residue and cutoff pairs:", checks)
    cycles()
    print("Both quadratic identities checked")
    families = [(2, 5), (4, 9), (3, 8, 5), (7, 9, 10),
                (5, 7), (7, 11), (5, 7, 11), (3, 5, 7, 11)]
    lengths = sum(discrepancy(qs) for qs in families)
    lengths += sum(discrepancy(qs, accept_odd=True) for qs in families
                   if prod(qs) % 2 == 1)
    print("System and interval length pairs checked for both signs:", lengths)
