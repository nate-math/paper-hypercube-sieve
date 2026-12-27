"""Finite checks for the paired-root bounds and moment-matching examples.

Floating point selects the lattice nodes and displays diagnostic rates.
For each selected finite example the algebraic checks use exact fractions.
No assertion about a limiting rate is inferred from these examples.
"""

from fractions import Fraction as Q
from math import acos, comb, factorial, floor, log, pi, prod, sin, sqrt


def cdf(a, x):
    if x <= 1 - 2 * a:
        return x
    if x >= 1 + 2 * a:
        return 1.0
    angle = acos((x - 1) / (2 * a))
    return 1 + ((x - 1) * angle - 2 * a * sin(angle)) / pi


def location(a, j, d):
    """Choose floor(d times the j/d quantile) on the unit lattice."""
    if j / d <= 1 - 2 * a:
        return j
    if j == d:
        return floor(d * (1 + 2 * a))
    lo, hi = 0, 2 * d + 1
    while hi - lo > 1:
        m = (hi + lo) // 2
        if cdf(a, m / d) <= j / d:
            lo = m
        else:
            hi = m
    return lo


def paired(a, d):
    roots = []
    for j in range(1, d, 2):
        r = location(a, j, d)
        roots.extend([r, r + 1])
    assert 1 <= roots[0] and roots[-1] <= 2 * d + 1
    assert all(u < v for u, v in zip(roots, roots[1:]))
    assert all(roots[i - 1] == i for i in range(1, floor(d * (1 - 2 * a)) + 1))
    return roots


def differences(values):
    coeffs = []
    while values:
        coeffs.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    return coeffs


def evaluate(coeffs, n):
    return sum(c * comb(n, h) for h, c in enumerate(coeffs))


def poisson_average(coeffs, mean):
    return sum(c * mean**h / factorial(h) for h, c in enumerate(coeffs))


def check_sandwich(a, d):
    roots = paired(float(a), d)
    den = prod(roots)
    k = d + 1
    upper = [Q(prod(r - j for r in roots), den) for j in range(k + 1)]
    lower = [u * (1 - j) for j, u in enumerate(upper)]
    up, low = differences(upper), differences(lower)
    assert up[-1] == 0
    for n in range(6 * d + 2):
        value = Q(prod(r - n for r in roots), den)
        assert evaluate(up, n) == value
        assert evaluate(low, n) == value * (1 - n)
        assert value * (1 - n) <= int(n == 0) <= value
    gap = poisson_average(up, a * d) - poisson_average(low, a * d)
    assert gap > 0
    return gap


def log_q(q):
    return log(q.numerator) - log(q.denominator)


def check_lower(d):
    # A rational parameter close to the maximizer gives rational probabilities.
    a = Q(4472135955, 10**10)
    n = d**3
    prob = a * d / n
    nodes = [0] + [location(float(a), j, d) for j in range(1, d + 1)]
    assert all(u < v for u, v in zip(nodes, nodes[1:]))
    assert nodes[-1] <= n
    weights = [Q(1)]
    for r in nodes[1:]:
        weights.append(-prod(Q(s, s - r) for s in nodes[1:] if s != r))
    # Conditional on each count, the chosen set is uniform. Matching these
    # moments matches every inclusion probability up to order d - 1.
    for h in range(d):
        assert sum(w * comb(r, h) for w, r in zip(weights, nodes)) == 0
    # Factor out the common binomial mass at zero.
    relative = [comb(n, r) * (prob / (1 - prob)) ** r for r in nodes]
    amplitude = min(p / abs(w) for p, w in zip(relative, weights))
    for sign in [-1, 1]:
        assert all(p + sign * amplitude * w >= 0 for p, w in zip(relative, weights))
    return -(n * log_q(1 - prob) + log_q(amplitude)) / (d - 1)


def checks():
    data = []
    d_values = [2, 4, 8, 16, 32, 64]
    means = [Q(1, 10), Q(1, 4), Q(2, 5), Q(4472135955, 10**10), Q(1, 2)]
    for d in d_values:
        largest_gap = max(check_sandwich(a, d) for a in means)
        rate = check_lower(d)
        data.append((d, -log_q(largest_gap) / (d + 1), rate))
    print("Paired-root Poisson polynomials checked:", len(means) * len(data))
    print("Signed binomial perturbations checked:", 2 * len(data))
    print("Illustrative rates per order d+1 (upper gap) and d-1 (perturbation)")
    for d, upper, lower in data:
        print(f"d={d:2d}  {upper:.6f}  {lower:.6f}")
    print(f"log of the golden ratio: {log((1 + sqrt(5)) / 2):.9f}")


if __name__ == "__main__":
    checks()
