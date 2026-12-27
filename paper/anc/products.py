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



def ordered(weights, clauses, marks):
    """Check the order-dependent correction with the sharp outside cutoff.

    Use v_i=e_i and w_S(i) = 1[|S minus test i| <= 1], so T=3.
    Entries are scaled by base. The row and column normalization factors
    sqrt(2h) and 1/sqrt(2h) cancel in every inner product.
    """
    n = len(weights)
    cube = range(1 << n)
    indices = range(len(clauses))
    base = prod(p + q for p, q in weights)
    h = (2 * len(marks)).bit_length()
    hit = [next((i for i, (a, b) in enumerate(clauses) if x & a == b), -1)
           for x in cube]
    leaves = [2 * sum(t < j for t in marks) + (j in marks) for j in indices]
    low, tail = [], []
    for j in indices:
        c = transform([int(i == j) for i in hit], weights)
        low.append(transform([c[s] if s.bit_count() <= 1 else 0 for s in cube],
                             weights, True))
        tail.append([transform(
            [c[s] if s.bit_count() > 1 and (s & ~a).bit_count() <= 1 else 0
             for s in cube], weights, True) for a, _ in clauses])

    def row(j, a):
        # A coordinate is (level, node, channel, test). Channel 0 is
        # constant and channel 1 carries the labels. Test -1 is W - P.
        r = {}
        if j < 0:
            return r
        for level in range(h):
            sibling = (leaves[j] >> level) ^ 1
            later = sibling & 1
            v = 1 if later else a[j]
            if v:
                r[level, sibling, later, -1] = v
                r[level, sibling, later, j] = -v
        return r

    def fields(x, a):
        sums = {}
        for i in indices:
            for level in range(h):
                for chan, scale in enumerate([1, a[i]]):
                    if not scale:
                        continue
                    for t in range(-1, len(clauses)):
                        key = (level, leaves[i] >> level, chan, t)
                        val = tail[i][i if t == -1 else t][x]
                        sums[key] = sums.get(key, 0) + scale * val
        p = sum(a[i] * low[i][x] for i in indices)
        w = p + sum(a[i] * tail[i][i][x] for i in indices)
        j = hit[x]
        g = base * a[j] if j >= 0 else 0
        assert w - g == sum(v * sums.get(k, 0) for k, v in row(j, a).items())
        z2 = sum(v*v for v in sums.values())
        d = 2 * (w - p) ** 2 + 4 * h * z2
        assert (g - p) ** 2 <= d
        return sums, w, p, d, g, z2

    a = [int(i in marks) for i in indices]
    rows = [row(i, a) if i in marks else {} for i in indices]
    labels = {key: [r.get(key, 0) for r in rows] for key in set().union(*rows)}
    lower, upper = [], []
    correction = 0
    for x in cube:
        z, w, _, _, g, z2 = fields(x, a)
        center, error = w ** 2, 8 * h * h * z2
        for key, d in labels.items():
            _, _, pd, dd, _, _ = fields(x, d)
            center -= 2 * pd * z.get(key, 0)
            error += dd
        correction += int(w ** 2 != center)
        lower.append(2 * h * center - error)
        upper.append(2 * h * center + error)
        assert lower[-1] <= 2 * h * base * g <= upper[-1]
    for bound in (lower, upper):
        c = transform(bound, weights)
        assert all(c[s] == 0 for s in cube if s.bit_count() > 6)
    return len(cube), correction


def check_ordered():
    n = 7
    lists = [[(3 << i, (1 + i % 2) << i) for i in range(n - 1)],
             [(3, 1), (12, 12), (3, 1), (96, 32), (6, 4), (24, 8), (65, 64)],
             [(3 << i, 3 << i) for i in range(n - 1)]]
    runs = corrected = 0
    for weights in ([(1, 1)] * n, [(1 + i % 3, 1 + i % 2) for i in range(n)]):
        for tests in lists:
            for marks in ([0, 1, 4], [0, 2, 5], [1, 3], [5], range(len(tests))):
                total, changed = ordered(weights, tests, marks)
                runs += total
                corrected += changed
    assert corrected > 0
    print("Ordered corners checked:", runs, "with nonzero correction:", corrected)


if __name__ == "__main__":
    check_ordered()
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
