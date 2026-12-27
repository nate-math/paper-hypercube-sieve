"""Independent small-system checks for the half-block discrepancy profile.

No external data or packages. Use python3 with assertions enabled.
"""
from cmath import exp
from itertools import accumulate
from math import gcd, pi, prod


def check(moduli):
    m = prod(moduli)
    assert all(gcd(q, m // q) == 1 for q in moduli)
    allowed = [{m // q * j % q for j in range(q // 2)} for q in moduli]
    f = [int(all(a % q in s for q, s in zip(moduli, allowed))) for a in range(m)]
    prefix = list(accumulate(f + f, initial=0))
    roots = [exp(2j * pi * a / m) for a in range(m)]
    mean = sum(f) / m
    coeff = sum(x * z.conjugate() for x, z in zip(f, roots)) / m
    mass, tail = mean**2, 0
    for r in range(1, m // 2 + 1):
        factor = prod(sum(exp(-2j * pi * r * j / q) for j in range(q // 2)) / q
                      for q in moduli)
        if r == 1:
            assert abs(factor - coeff) < 1e-12
        else:
            tail += abs(factor) / r
        mass += (1 if 2*r == m else 2) * abs(factor)**2
        if r >= 5:
            bad = prod(q for q in moduli if min(r % q, (-r) % q) <= 4)
            assert prod(range(r-4, r+5)) % bad == 0
    assert abs(mass - mean) < 1e-12
    lengths = (range(1, m+1) if m < 250 else
               sorted({n for i in (1, m//8, m//4, m//2, m) for n in (i, 2*i) if n <= m}))
    extremes = {}
    worst = 0
    for x in lengths:
        shift = coeff * sum(roots[:x]) / m
        counts = [prefix[a+x] - prefix[a] for a in range(m)]
        for z, c in zip(roots, counts):
            err = (c - x*mean) / m - 2 * (shift * z).real
            assert abs(err) <= tail + 2e-12
            worst = max(worst, abs(err))
        extremes[x] = (max(counts)/x - mean, mean - min(counts)/x)
        if x % 2 == 0 and x//2 in extremes:
            assert all(a <= b + 1e-12 for a, b in zip(extremes[x], extremes[x//2]))
    return len(lengths)*m, worst, tail


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    total = 0
    for qs in [(7, 11), (4, 9), (5, 7, 11), (8, 9, 11), (5, 7, 11, 13), (11, 13, 17, 19)]:
        n, worst, bound = check(qs)
        print(qs, n, f"largest residual {worst:.8g}, tail bound {bound:.8g}")
        total += n
    print("Windows checked:", total)
