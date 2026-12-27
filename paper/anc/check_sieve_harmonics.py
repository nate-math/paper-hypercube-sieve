"""Small numerical checks of the multi-frequency bound. Run with Python 3.12."""

from cmath import exp
from itertools import accumulate
from math import cos, gcd, pi, prod, sin, sqrt


def weights(h):
    theta = pi / (h + 2)
    v = [sin((j + 1) * theta) for j in range(h + 1)]
    norm = sqrt(sum(x * x for x in v))
    v = [x / norm for x in v]
    corr = [sum(x * y for x, y in zip(v, v[r:])) for r in range(h + 1)]
    assert abs(corr[0] - 1) < 1e-12
    assert abs(corr[1] - cos(theta)) < 1e-12
    return corr


def local(q, r):
    return sum(exp(-2j * pi * j * r / q) for j in range(q // 2)) / q


def check(qs):
    k, m = len(qs), prod(qs)
    assert all(gcd(m // q, q) == 1 for q in qs)
    allowed = [{(m // q * j) % q for j in range(q // 2)} for q in qs]
    f = [int(all(a % q in s for q, s in zip(qs, allowed))) for a in range(m)]
    assert sum(f) == prod(q // 2 for q in qs)
    prefix = list(accumulate(f + f, initial=0))
    hmax = min(m - 1, max(5, min(qs) // 2))

    def envelope(r):
        return prod(1 / (2 * r) if q >= 2 * r else 0.5 for q in qs)

    for r in range(1, hmax + 1):
        actual = sum(x * exp(-2j * pi * a * r / m) for a, x in enumerate(f)) / m
        expected = prod(local(q, r) for q in qs)
        assert abs(actual - expected) < 1e-11
        assert abs(actual) <= envelope(r) + 1e-11
    checked = 0
    lengths = range(1, m // 2 + 1) if m <= 200 else [1, m // 4, m // 2]
    for x in lengths:
        counts = [prefix[a + x] - prefix[a] for a in range(m)]
        mean = sum(f) / m
        smaller = min(max(counts) / x - mean, mean - min(counts) / x)
        for h in range(1, hmax + 1):
            c = weights(h)
            bound = 4 * c[1] / pi ** (k + 1) - 2 * sum(
                c[r] * envelope(r) for r in range(2, h + 1)
            )
            assert smaller + 1e-11 >= bound
            checked += 1
    return checked


if __name__ == "__main__":
    families = [
        (2,),
        (3,),
        (4, 5),
        (7, 11),
        (8, 9),
        (11, 13),
        (7, 9, 11),
        (11, 13, 17),
        (11, 13, 17, 19),
    ]
    print("Window and degree pairs checked:", sum(check(qs) for qs in families))
    for k, h in [(4, 5), (8, 5), (12, 10), (20, 50)]:
        c = weights(h)
        ratio = 2 * c[1] - pi * sum(c[r] * (pi / (2 * r)) ** k for r in range(2, h + 1))
        print(f"k={k}, H={h}, factor over one-frequency bound: {ratio:.6f}")
