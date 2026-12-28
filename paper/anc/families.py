"""Exact finite tests for sparse traces and fractional covers by groups."""

from fractions import Fraction as Q
from itertools import permutations
from math import prod


def transform(values, weights, inverse=False):
    """Tensor basis [1, b] where b(0)=p and b(1)=-q.

    Each bit has masses q/(p+q), p/(p+q). The forward transform
    includes a factor prod(p+q), the inverse uses the basis itself.
    """
    a = list(values)
    for j, (p, q) in enumerate(weights):
        h = 1 << j
        for x in range(len(a)):
            if x & h:
                continue
            u, v = a[x], a[x | h]
            if inverse:
                a[x], a[x | h] = u + p * v, u - q * v
            else:
                a[x], a[x | h] = q * u + p * v, u - v
    return a


def submasks(a):
    d = a
    while True:
        yield d
        if not d:
            break
        d = (d - 1) & a


def multiply(z, w):
    return (z[0]*w[0] - z[1]*w[1], z[0]*w[1] + z[1]*w[0])


def times(factors):
    value = (Q(1), Q(0))
    for z in factors:
        value = multiply(value, z)
    return value


def interpolate(rows, sample, values):
    """Solve the two real systems with a common pivot set."""
    b = len(rows).bit_length() - 1
    columns = [j for j in submasks(sample) if j.bit_count() <= b]
    matrix = [[Q(j & x == j) for j in columns] + list(v)
              for x, v in zip(rows, values)]
    pivots = []
    for i, j in enumerate(columns):
        k = len(pivots)
        r = next((r for r in range(k, len(rows)) if matrix[r][i]), None)
        if r is None:
            continue
        pivots.append(j)
        matrix[r], matrix[k] = matrix[k], matrix[r]
        matrix[k] = [a / matrix[k][i] for a in matrix[k]]
        for u in range(len(rows)):
            if u != k and matrix[u][i]:
                matrix[u] = [a - matrix[u][i]*v for a, v in zip(matrix[u], matrix[k])]
    assert len(pivots) == len(rows)
    return {j: line[-2:] for j, line in zip(pivots, matrix)}


def trace_test(rows):
    n = 6
    bits = range(n)
    probabilities = [Q(i, 7) for i in (1, 2, 3, 4, 5, 7)]
    phases = [(Q(u*u-1, u*u+1), Q(2*u, u*u+1)) for u in (31, 25, 19, 15, 11, 4)]
    table = {}
    for sample in range(1 << n):
        trace = sorted({row & sample for row in rows})
        values = [times((1 + (z[0]-1)/p, z[1]/p)
                        for i, (z, p) in enumerate(zip(phases, probabilities))
                        if x & (1 << i)) for x in trace]
        table[sample] = interpolate(trace, sample, values)
    for column in range(1 << n):
        coefficients = {}
        for sample in submasks(column):
            mass = prod(probabilities[i] if (1 << i) & sample else 1-probabilities[i]
                        for i in bits if column & (1 << i))
            for j, z in table[sample].items():
                w = coefficients.get(j, (0, 0))
                coefficients[j] = (mass*z[0]+w[0], mass*z[1]+w[1])
        for row in rows:
            recovered = tuple(sum(z[k] for j, z in coefficients.items() if row & j == j)
                              for k in range(2))
            assert recovered == times(phases[i] for i in bits if row & column & (1 << i))
    return len(rows) * (1 << n)


def cover_test(weights, groups, rates):
    """One label per test, one orthogonal space per group. No rounding."""
    cube = range(1 << len(weights))
    base = prod(p + q for p, q in weights)
    first = [[next((j for j, (a, b) in enumerate(tests) if x & a == b), -1)
              for x in cube] for tests in groups]
    h = [sum(rate for rate, hits in zip(rates, first) if hits[x] >= 0) for x in cube]
    assert min(t for t in h if t) >= 1 and 0 in h
    u = [int(t > 0) for t in h]

    def project(f, a):
        c = transform(f, weights)
        return transform([c[s] if (s & ~a).bit_count() <= 1 else 0
                          for s in cube], weights, True)

    # All rational values are scaled by base. Multiply the components
    # by sqrt(rate) again so the group approximation has no radicals.
    low = project(u, 0)
    w = [0] * len(cube)
    z_sq = [0] * len(cube)
    for tests, index, rate in zip(groups, first, rates):
        block = [0] * len(cube)
        target = [Q(base - low[x], base) if index[x] != -1 else 0 for x in cube]
        for i, (a, b) in enumerate(tests):
            partial = project([rate/h[x] if index[x] == i else 0 for x in cube], a)
            z = project(target, a)
            for x in cube:
                block[x] += partial[x]
                z_sq[x] += rate * z[x]**2
                if x & a == b:
                    assert z[x] == base - low[x]
                else:
                    assert partial[x] == 0
        for x in cube:
            assert index[x] != -1 or block[x] == 0
            w[x] += block[x]
    c = transform([w[x] - base*u[x] for x in cube], weights)
    assert all(c[s] == 0 for s in cube if s.bit_count() <= 1)
    assert any(w[x] != base*u[x] for x in cube)
    for x in cube:
        assert (base*u[x]-w[x])**2 <= 2*((w[x]-low[x])**2+z_sq[x])

    # Integrate the shared exponential clocks exactly by their order.
    orders = []
    for perm in permutations(range(len(groups))):
        mass = prod(rates[g]/sum(rates[i] for i in perm[j:]) for j, g in enumerate(perm))
        winner = [next((g for g in perm if first[g][x] != -1), -1) for x in cube]
        orders.append((mass, winner))
    assert sum(p for p, _ in orders) == 1
    for g, rate in enumerate(rates):
        for x in cube:
            p = sum(p for p, winner in orders if winner[x] == g)
            assert p == (rate/h[x] if first[g][x] != -1 else 0)
        for free in cube:
            for fixed in submasks((len(cube)-1) ^ free):
                p = sum(p for p, winner in orders
                        if any(winner[fixed | y] == g for y in submasks(free)))
                # log 2 < 7/10. This checks a rational relaxation.
                assert p <= 2*rate*(1+free.bit_count()*Q(7, 10))
    return len(cube), len(rates)*3**len(weights)


def main():
    rows = [0] + [((1 << j) - 1) ^ ((1 << i) - 1)
                  for j in range(1, 7) for i in range(j)]
    count = sum(map(trace_test, [rows, [0, 7, 14, 28, 56, 49, 35], [63]]))
    a = [(3, 3), (6, 0), (5, 4)]
    b = [(24, 16), (48, 48)]
    c = [(96, 32), (66, 2)]
    cases = [cover_test(weights, [a, b, c, a, c], [Q(1, 8), Q(1), Q(3, 2), Q(7, 8), Q(1, 4)])
             for weights in ([(1, 1)] * 7, [(1, 1+i % 3) for i in range(7)])]
    print("Averaged trace coefficients evaluated:", count)
    print("Group envelopes, group-face probabilities:", *(sum(t) for t in zip(*cases)))


if __name__ == "__main__":
    main()
