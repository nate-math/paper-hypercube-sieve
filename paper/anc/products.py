"""Exact finite checks for the two sandwich polynomials on product spaces.

The small cutoff values here test the identities, not the asymptotic
parameter choices. Two integer transforms avoid floating point arithmetic.
"""

from math import comb, prod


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


def psi(s):
    """Twice the cutoff. Retain degrees 0, 1. Halve 2. Discard higher."""
    return 2 if s <= 1 else 1 if s == 2 else 0


def diff(s, j):
    return sum((-1) ** (j - a) * comb(j, a) * psi(s - a) for a in range(j + 1))


def submasks(a):
    d = a
    while True:
        yield d
        if not d:
            break
        d = (d - 1) & a


def experiment(weights, clauses):
    n = len(weights)
    base = prod(p + q for p, q in weights)
    cube = range(1 << n)
    assert all(a.bit_count() <= 2 and b & a == b for a, b in clauses)
    hit = [next((i for i, (a, b) in enumerate(clauses) if x & a == b), -1)
           for x in cube]
    u = [int(i >= 0) for i in hit]
    c = transform(u, weights)
    assert transform(c, weights, True) == [base * v for v in u]
    assert any(c[s] for s in cube if s.bit_count() > 4)
    p = transform([2 * c[s] if s.bit_count() <= 1 else 0 for s in cube], weights, True)
    wc = [0] * len(cube)
    for i, (a, _) in enumerate(clauses):
        ui = transform([int(t == i) for t in hit], weights)
        for s in cube:
            wc[s] += psi((s & ~a).bit_count()) * ui[s]
    assert not any(wc[s] for s in cube if s.bit_count() > 4)
    w = transform(wc, weights, True)
    # v_A(D) = 1[D subset A]/2, z_S(D) = 2 times the mixed difference.
    # Every reconstructed field has the common denominator 2*base.
    coords = [d for d in cube if d.bit_count() <= 2]
    z = {}
    norm2 = [0] * len(cube)
    for d in coords:
        t = [2 * diff(s.bit_count(), d.bit_count()) if s & d == d else 0 for s in cube]
        for s in cube:
            norm2[s] += t[s] ** 2
        z[d] = transform([t[s] * c[s] if s.bit_count() > 1 else 0 for s in cube],
                         weights, True)
    assert max(norm2) <= 4 * 4 ** 2  # Values of psi have been doubled.
    for a, b in clauses:
        for s in cube:
            assert sum(diff(s.bit_count(), d.bit_count()) for d in submasks(s & a)) == \
                psi((s & ~a).bit_count())
        for x in cube:
            if x & a == b:
                assert 2 * p[x] + sum(z[d][x] for d in submasks(a)) == 4 * base
    lo, hi = [], []
    for x in cube:
        assert u[x] or w[x] == 0
        e = (w[x] - p[x]) ** 2 + sum(z[d][x] ** 2 for d in coords)
        lo.append(4 * base * w[x] - w[x] ** 2)
        hi.append(lo[-1] + 2 * e)
        assert lo[-1] <= (2 * base) ** 2 * u[x] <= hi[-1]
    assert lo != hi
    for f in (lo, hi):
        cf = transform(f, weights)
        assert not any(cf[s] for s in cube if s.bit_count() > 8)
        # Orthogonality against the top-degree perturbation of the product law.
        assert sum((-1) ** x.bit_count() * f[x] for x in cube) == 0
    return len(cube)


def parity(w, m):
    blocks = [(2 ** w - 1) << (i * w) for i in range(m)]
    size = 1 << (w * m)
    misses = [x for x in range(size) if all((x & a).bit_count() % 2 == 0 for a in blocks)]
    assert len(misses) * 2 ** m == size
    assert not any(x.bit_count() % 2 for x in misses)
    # All projections omitting one bit are uniform after conditioning on odd parity.
    odd = [x for x in range(size) if x.bit_count() % 2]
    for j in range(w * m):
        assert len({x & ~(1 << j) for x in odd}) == len(odd) == size // 2


if __name__ == "__main__":
    n = 9
    adjacent = [(3 << j, 3 << j) for j in range(n - 1)]
    disjoint = [(3 << j, 0) for j in range(0, n - 1, 2)] + [(1 << 8, 1 << 8)]
    mixed = [(3 << j, (1 + (j % 2)) << j) for j in range(n - 1)]
    runs = 0
    for law in ([(1, 1)] * n, [(1 + j % 3, 1 + j % 2) for j in range(n)]):
        for tests in (adjacent, disjoint, mixed):
            for order in (tests, list(reversed(tests))):
                runs += experiment(law, order)
    print("Product corners checked:", runs)
    for width in range(1, 5):
        for count in range(1, 5):
            parity(width, count)
    print("Parity lower bounds checked:", 16)
