"""Exact checks for the weighted restriction count and progression multipliers.

Run with Python 3.9+ and assertions enabled. No network or data files.
"""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, gcd, prod


def check_exponent():
    # Truncate the positive series for D. Dropping the (1-2^-b)^2
    # factor and summing a geometric majorant bounds the remaining tail.
    from math import factorial

    def bounds(beta):
        x = 4*beta
        partial = sum(x**b * (1-F(1, 2**b))**2 / factorial(b) for b in range(1, 13))
        tail = x**13 / factorial(13) / (1-x/14)
        return partial, tail

    partial, tail = bounds(F(296, 1000))
    assert partial < F(997, 1000) and tail < F(1, 10**8), (float(partial),float(tail))
    assert sum(bounds(F(296460, 10**6))) < 1 < bounds(F(296461, 10**6))[0]


def bit_terms(n, width):
    for size in range(width + 1):
        for coords in combinations(range(n), size):
            for values in product((0, 1), repeat=size):
                yield tuple(zip(coords, values))


def histories(terms, state):
    """Yield every terminal code, its filled string and its squared-norm charge."""
    term = next((t for t in terms
                 if all(state[i] in (None, bit) for i, bit in t)), ())
    positions = tuple(j for j, (i, _) in enumerate(term) if state[i] is None)
    b = len(positions)
    if not b:
        return
    good = tuple(term[j][1] for j in positions)

    def fill(x, values):
        y = list(x)
        for j, value in zip(positions, values):
            y[term[j][0]] = value
        return tuple(y)

    if b == state.count(None):
        yield fill(state, good), ((positions, ()),), F(1)
        return
    for ans in product((0, 1), repeat=b):
        if ans == good:
            continue
        child = fill(state, ans)
        delta = tuple(a ^ g for a, g in zip(ans, good))
        for x, record, charge in histories(terms, child):
            yield (fill(x, good), ((positions, delta),) + record,
                   F(2**b - 1, 4**b) * charge)


def decode(terms, x, record):
    current = list(x)
    free = set()
    for positions, delta in record:
        t = next(t for t in terms if all(current[i] == bit for i, bit in t))
        for k, j in enumerate(positions):
            i = t[j][0]
            assert i not in free
            free.add(i)
            if delta:
                current[i] ^= delta[k]
    return tuple(None if i in free else val for i, val in enumerate(current))


@cache
def record_bound(w, a):
    # Coefficient of z^a in E_w(z)/(1-D_w(z)), with the factor 2^a
    # for the restriction normalization applied separately.
    return F(comb(w, a)) + sum(
        comb(w, b) * F(2**b - 1, 2**b)**2 * record_bound(w, a-b)
        for b in range(1, min(a, w+1))
    )


def check_lists(n, width, lists):
    strings = list(product((0, 1), repeat=n))
    counts = [0, 0, 0, 0]
    # Include every possible choice of signs for the first hit. Maximizing
    # gives the squared l1 norm of the formal vector of label coefficients.
    for tests in lists:
        labels = {x: next((j for j, term in enumerate(tests)
                           if all(x[i] == bit for i, bit in term)), None)
                  for x in strings}
        images = set()
        total = [F(0)] * (n+1)
        mass = [F(0)] * (n+1)
        signed_mass = [F(0)] * (n+1)
        counts[0] += 1
        for restriction in product((0, 1, None), repeat=n):
            a = restriction.count(None)
            if not a:
                continue
            counts[1] += 1
            coeff = [0] * len(tests)
            for x, label in labels.items():
                if label is not None and all(y in (None, z) for y, z in zip(restriction, x)):
                    coeff[label] += (-1)**sum(z for y, z in zip(restriction, x) if y is None)
            actual = F(sum(map(abs, coeff)), 2**a)**2
            charge = F(0)
            for x, record, weight in histories(tests, restriction):
                assert labels[x] is not None
                assert decode(tests, x, record) == restriction
                assert (x, record) not in images
                images.add((x, record))
                counts[2] += 1
                counts[3] += len(record) > 1
                charge += weight
            assert actual <= charge
            total[a] += charge
            mass[a] += actual
            signed_sum = sum((-1)**j * c for j, c in enumerate(coeff))
            signed_mass[a] += F(signed_sum, 2**a)**2
        hits = sum(label is not None for label in labels.values())
        for a in range(1, n+1):
            assert mass[a] <= total[a] <= hits * record_bound(width, a)
        # Independently verify the binomial-moment identity for signed labels.
        signed = [0 if labels[x] is None else (-1)**labels[x] for x in strings]
        spectrum = [F(sum(s * (-1)**sum(i*j for i, j in zip(x, mask))
                          for x, s in zip(strings, signed)), 2**n)**2
                    for mask in strings]
        for a in range(1, n+1):
            lhs = sum(comb(sum(mask), a)*v for mask, v in zip(strings, spectrum))
            assert lhs == F(2**a, 2**n) * signed_mass[a]
            assert lhs <= F(2**a * hits, 2**n) * record_bound(width, a)
    return counts


def check_cube():
    return check_lists(3, 2, product(bit_terms(3, 2), repeat=3))


def check_longer_lists():
    # Three disjoint groups with a 3-bit first term, plus terms sharing bits.
    # Permuting these six terms exercises both long failures and early stops.
    from itertools import permutations
    terms = (((0, 0), (2, 1), (5, 1)), ((3, 1), (4, 0)), ((1, 0),),
             ((0, 1), (4, 1)), ((2, 0), (3, 0), (5, 0)), ((1, 1), (5, 0)))
    return check_lists(6, 3, permutations(terms, 3))


@cache
def divisors(n):
    return tuple(d for d in range(1, n + 1) if n % d == 0)


@cache
def mobius(n):
    return 1 if n == 1 else -sum(mobius(d) for d in divisors(n) if d < n)


def project(f):
    """Full-length arrays of exact-order projections."""
    out = {}
    for d in divisors(len(f)):
        avg = [F(sum(f[i::d]), len(f) // d) for i in range(d)]
        out[d] = [
            avg[i % d] - sum(out[e][i] for e in divisors(d) if e != d)
            for i in range(len(f))
        ]
    return out


def check_restrictions(period):
    # An asymmetric vector excites every order in these periods.
    f = [int(i == 1) + 2 * int(i % 4 == 2) - int(i % 3 == 0)
         for i in range(period)]
    coeff = project(f)
    assert all(any(vec) for vec in coeff.values())
    checked = 0
    for m in divisors(period):
        for a in range(m):
            direct = project(f[a::m])
            for e, values in direct.items():
                for t, value in enumerate(values):
                    got = sum(v[a + m*t] for d, v in coeff.items()
                              if d // gcd(d, m) == e)
                    assert value == got, (period, m, a, e, t)
                    checked += 1
        # Independently reconstruct D_e via the subgroup averages T_j.
        for j in divisors(m):
            keep = [d for d in coeff if j % gcd(m, d) == 0]
            modulus = max(keep)
            assert set(keep) == set(divisors(modulus))
        for e in divisors(m):
            for d in coeff:
                symbol = sum(mobius(e // j) for j in divisors(e)
                             if j % gcd(d, m) == 0)
                assert symbol == int(gcd(d, m) == e)
    return checked


def cutoff(u):
    # A rational mask to test the algebra independently of the smoothness
    # estimate. Flat through order 2 to preserve the prefix, zero from 8.
    return min(F(1), max(F(0), F(8-u, 6)))


@cache
def coefficient(h, d):
    if d % h:
        return F(0)
    return sum(mobius(h // j) * cutoff(d // j) for j in divisors(h))


def check_weights():
    # Exact integer version of the elementary symmetric-sum inequality,
    # with arbitrary nonnegative weights in place of log p / log Q.
    from math import factorial
    primes = [2, 3, 5, 7]
    weights = [1, 4, 3, 2]
    count = 0
    for v in divisors(2**4 * 3**3 * 5**2 * 7):
        left = [0]*5
        full = sum(w for p, w in zip(primes, weights)
                   for a in range(1, 5) if v % p**a == 0)
        for h in divisors(v):
            selected = [w for p, w in zip(primes, weights) if h % p == 0]
            left[len(selected)] += factorial(len(selected))*prod(selected)
        for j, value in enumerate(left):
            assert value <= full**j
            count += 1
    return count


def check_factorization(period):
    # Use the rational test mask flat through order 2 and zero from 8.
    # The row and column vectors are rescaled by reciprocal factors here.
    tests = [(q, a) for q in divisors(period) if q >= 4 for a in (1, q // 2)]
    labels = [next((i for i, (q, a) in enumerate(tests) if n % q == a), None)
              for n in range(period)]
    assigned = [project([int(label == i) for label in labels])
                for i in range(len(tests))]
    rows = {h: project([int(label is not None and tests[label][0] % h == 0)
                        for label in labels]) for h in divisors(period)}
    output = [F(0)] * period
    checked = 0
    for order in divisors(period):
        for n in range(period):
            direct = sum(cutoff(order // gcd(order, q)) * assigned[i][order][n]
                         for i, (q, _) in enumerate(tests))
            dot = sum(coefficient(h, order) * rows[h][order][n]
                      for h in divisors(order))
            assert direct == dot
            output[n] += dot
            checked += 1
    assert sum(output) == sum(label is not None for label in labels)
    assert all(value == 0 for label, value in zip(labels, output) if label is None)
    check_square(period, tests, labels, output)
    return checked


def check_square(period, tests, labels, W):
    # Use unscaled rows (norm squared tau(q)) and a rational mask.
    U = [int(label is not None) for label in labels]
    orders = project(U)
    P = [sum(orders[d][n] for d in divisors(period) if d <= 2)
         for n in range(period)]
    error = []
    for n, label in enumerate(labels):
        Z = {h: sum(coefficient(h, d)*orders[d][n]
                    for d in divisors(period) if d > 2 and d % h == 0)
             for h in divisors(period)}
        for q, a in tests:
            if n % q == a:
                assert P[n] + sum(Z[h] for h in divisors(q)) == 1
        charge = (U[n] - W[n])**2
        error.append(charge)
        row_norm_sq = 0 if label is None else len(divisors(tests[label][0]))
        assert charge <= (2*(P[n]-W[n])**2
                          + 2*row_norm_sq*sum(z*z for z in Z.values()))
        assert U[n] == 2*W[n] - W[n]**2 + charge
    # The full-period energy identities and the two-sided interval estimate.
    assert sum(p*(w-p) for p, w in zip(P, W)) == 0
    assert sum(error) == sum(w*w for w in W) - sum(U)
    for start in range(period):
        discrepancy = linear = quadratic = remainder = F(0)
        for step in range(period):
            j = (start + step) % period
            discrepancy += U[j] - F(sum(U), period)
            linear += W[j] - F(sum(U), period)
            quadratic += W[j]**2 - F(sum(U), period)
            remainder += error[j]
            assert discrepancy == 2*linear - quadratic + remainder
            assert abs(discrepancy) <= 2*abs(linear) + abs(quadratic) + remainder


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check_exponent()
    print("Root bracket: 0.296460 < beta_* < 0.296461")
    print("Lists, restrictions, histories, multigroup:", *check_cube())
    print("Six-bit sample, same counts:", *check_longer_lists())
    print("Order restrictions:", sum(map(check_restrictions, (12, 60, 72, 180))))
    print("Divisor weight inequalities:", check_weights())
    periods = (12, 24, 36, 60, 72, 120)
    print("Factored order components:", sum(map(check_factorization, periods)))
    print("Intervals for the squared error:", sum(p*p for p in periods))
