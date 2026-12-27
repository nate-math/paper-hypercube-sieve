"""Exact checks of the shifted Charlier bounds and limited-independence laws.

Only the two displayed diagnostic ratios use floating point. The finite
Laurent multiplier below annihilates binomial moments directly. The proof
for arbitrary k in the paper works with Poisson masses and then takes
finite approximations. None of these checks supplies an asymptotic estimate.
"""
from fractions import Fraction as Q
from math import acosh, comb, exp, factorial, sqrt


def choose(x, h):
    return comb(x, h) if x >= 0 else (-1)**h * comb(h - x - 1, h)


def charlier(j, x, r):
    return sum(comb(j, i) * choose(x, i) * factorial(i) * (-r)**(j-i)
               for i in range(j+1))


def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [v-u for u, v in zip(values, values[1:])]
    return out


def poisson(coeff, r):
    return sum(Q(c * r**j, factorial(j)) for j, c in enumerate(coeff))


def sandwich(d, r):
    ell = d - 2*r
    neg = -ell - 1
    cj = [charlier(j, neg, r) for j in range(r+1)]
    weights = [Q(c, factorial(j)*r**j) for j, c in enumerate(cj)]
    kernel = sum(c*w for c, w in zip(cj, weights))
    assert kernel > 0

    def v(x):
        return sum(w * charlier(j, x, r) for j, w in enumerate(weights)) / kernel

    assert v(neg) == 1
    assert poisson(newton([v(x)**2 for x in range(2*r+1)]), r) == 1 / kernel
    up, lo = [], []
    for n in range(2*d+5):
        p = choose(n-1, ell) * v(n + neg)**2
        q = (1-Q(n, ell+1)) * p
        assert q <= int(not n) <= p
        assert n == 0 or n > ell or p == q == 0
        up.append(p)
        lo.append(q)
    u, v_minus = newton(up), newton(lo)
    assert all(not c for c in u[d+1:]+v_minus[d+2:])
    gap = poisson(u, r) - poisson(v_minus, r)
    assert gap == Q(r**(ell+1), factorial(ell+1))/kernel
    exponent = -r - d * acosh(d/(2*r)) + sqrt(d*d-4*r*r)
    return float(gap) * exp(-exponent)


def perturbation(d):
    k = d-1
    m = 4*d*d
    p = Q(4472*d, 10000*m)
    a = p/(1-p)
    n = m-k
    # Coefficients of z^d (1-z^2)(1-a z)^n / (1-a/z)^n,
    # multiplied by (-1)^j. For j<=k multiplication by (1-a/z)^(m-j)
    # leaves no terms of degree <=k. Clear the common denominator.
    u, v = a.numerator, a.denominator
    left = [comb(n, i) * (-u)**i * v**(n-i) for i in range(n+1)]
    right = [comb(n+i-1, i) * u**i * v**(m+3-i) for i in range(m+4)]
    f = [0]*(m+1)
    for i, c in enumerate(left):
        for h in range(min(d+i+2, m)+1):
            j = d+i-h
            f[h] += c * ((right[j] if j >= 0 else 0) - right[j+2])
    f = [(-1)**j * x for j, x in enumerate(f)]
    size = max(map(abs, f))
    assert 0 < f[0] <= size
    # For each sign, each particular subset with j successes has weight
    # (size +- f[j]) p^j (1-p)^(m-j) / size. Test all factorial moments.
    for sign in (-1, 1):
        assert all(size+sign*x >= 0 for x in f)
        for j in range(k+1):
            assert sum(comb(m-j, i)*u**i*v**(m-j-i)*(size+sign*f[i+j])
                       for i in range(m-j+1)) == size*(u+v)**(m-j)
    return float((1-p)**m * Q(f[0], size)) * ((1+sqrt(5))/2)**k


if __name__ == "__main__":
    gaps = [sandwich(d, r) for d in range(2, 25, 2) for r in range(1, d//2+1)]
    ratios = [perturbation(d) for d in range(2, 11)]
    print("Shifted Charlier checks:", len(gaps), "max normalized gap %.6f" % max(gaps))
    print("Two-sided binomial laws:", 2*len(ratios),
          "min normalized deviation %.6f" % min(ratios))
