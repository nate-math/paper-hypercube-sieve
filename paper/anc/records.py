"""Exact tests for the stopped expansion and signed laws of sparse records."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod


# Each vertex is a pair of its depth and residue. The entries at every
# prime must be closed under reduction. Primes are in decreasing order.
TREE = {
    7: [{0, 3}],
    5: [{1, 3}],
    3: [{0, 2}, {5, 6}],
    2: [{0, 1}, {1, 3}, {3, 5}],
}
ROOT = (0, 0)
PERIOD = prod(p ** len(v) for p, v in TREE.items())


def path(n, p):
    yield ROOT
    for a, vertices in enumerate(TREE[p], 1):
        v = n % p**a
        if v not in vertices:
            break
        yield a, v


def check_expansion(n, ceilings):
    """Telescoping in depth, keeping all smaller primes on a stop."""
    paths = [list(path(n, p)) for p in TREE]
    record = tuple(t[-1] for t in paths)
    seen = set()
    out = Counter()
    stops = 0

    def finish(d, factors):
        assert d not in seen
        seen.add(d)
        for term in product(*factors):
            out[tuple(v for v, _ in term)] += prod(sign for _, sign in term)

    def visit(j, d, factors):
        nonlocal stops
        if j == len(paths):
            return finish(d, factors)
        assert d <= ceilings[j]
        p = tuple(TREE)[j]
        visit(j + 1, d, factors + [[(ROOT, 1)]])
        for a in range(1, len(paths[j])):
            old = paths[j][a - 1]
            index = d * p**a
            if index > ceilings[j]:
                assert index <= p * ceilings[j]
                residual = [[(v, 1)] for v in record[j + 1 :]]
                finish(index, factors + [[(record[j], 1), (old, -1)]] + residual)
                stops += 1
                break
            visit(j + 1, index, factors + [[(paths[j][a], 1), (old, -1)]])

    visit(0, 1, [])
    assert out == Counter({record: 1})
    return stops


def check_atoms(x):
    records = [
        tuple(list(path(n, p))[-1] for p in TREE) for n in range(PERIOD)
    ]
    complete = Counter(records)
    small = [rec for rec in complete if 2 * x * complete[rec] <= PERIOD]
    assert small
    # Every translate, including those wrapping around the period.
    window = Counter(records[:x])
    for n in range(PERIOD):
        for rec in small:
            assert abs(window[rec] * PERIOD - complete[rec] * x) >= complete[rec] * x
        window[records[n]] -= 1
        window[records[(n + x) % PERIOD]] += 1
    return len(small) * PERIOD


def check_matching(bound, s):
    primes = (5, 7, 11, 13, 17, 19, 23)
    sets = [
        frozenset(p for p, tag in zip(primes, tags) if tag)
        for tags in product((0, 1), repeat=len(primes))
    ]
    mu = {
        a: prod(Q(s, p) if p in a else 1 - Q(s, p) for p in primes) for a in sets
    }
    base = mu[frozenset()] ** 2
    perturbation = {a: Q(0) for a in sets}
    distance = Q(0)
    for a in sets:
        if prod(a) <= bound:
            continue
        weight = base * prod(Q(s, p) for p in a)
        distance += weight * 2 ** len(a) / 2
        for b in sets:
            if b <= a:
                perturbation[b] += (-1) ** len(b) * weight
    checked = 0
    for sign in (-1, 1):
        nu = {a: mu[a] + sign * perturbation[a] for a in sets}
        assert sum(nu.values()) == 1 and min(nu.values()) >= 0
        assert sum(abs(nu[a] - mu[a]) for a in sets) / 2 == distance > 0
        for t in sets:
            if prod(t) > bound:
                continue
            projected = Counter()
            for a in sets:
                projected[t & a] += nu[a]
            for b, mass in projected.items():
                assert mass == prod(Q(s, p) if p in b else 1 - Q(s, p) for p in t)
                checked += 1
    return checked


def check_decreasing():
    """All downsets for a fork, a chain and a binary coordinate."""
    alphabets = (("", "0", "1"), ("", "a", "ab"), ("", "z"))
    worlds = sorted(product(*alphabets), key=lambda x: sum(map(len, x)))
    # Test two bands, first two coordinates together, depth budget two in each.
    def below(x, y):
        return all(y[i].startswith(x[i]) for i in range(3))

    ideals = [frozenset()]
    for x in worlds:
        pred = {y for y in worlds if y != x and below(y, x)}
        ideals += [a | {x} for a in ideals if pred <= a]
    assert len(ideals) == len(set(ideals))
    weights = ((254, 1, 1), (65280, 255, 1), (255, 1))
    local = [
        {v: Q(w, sum(row)) for v, w in zip(tree, row)}
        for tree, row in zip(alphabets, weights)
    ]
    mu = {x: prod(t[v] for t, v in zip(local, x)) for x in worlds}
    z = 32
    cost = []
    for t in local:
        cost.append(
            (1 + 2 * sum(m * sum(z**a for a in range(1, len(v) + 1))
                         for v, m in t.items())) / t[""]
        )
    # One perturbation is invisible until total depth three in the first
    # band. The second, optional perturbation gives a nonzero input error.
    scale = min(mu.values()) / 2
    hidden = {x: (int(x[0] == "1") - int(x[0] == "")) *
              (int(x[1] == "ab") - int(x[1] == "a")) *
              (int(x[2] == "z") - int(x[2] == "")) for x in worlds}
    visible = {x: int(x == ("1", "", "")) - int(x == ("", "", ""))
               for x in worlds}
    tests = 0
    for sgn, perturb in product((-1, 1), (0, 1)):
        nu = {x: mu[x] + sgn * scale * (hidden[x] + perturb * visible[x])
              for x in worlds}
        assert sum(nu.values()) == 1 and min(nu.values()) >= 0
        errors = []
        for x in worlds:
            if len(x[0]) + len(x[1]) > 2:
                continue
            above = [y for y in worlds if below(x, y)]
            errors.append(abs(sum(nu[y] - mu[y] for y in above)) /
                          sum(mu[y] for y in above))
        eps = max(errors)
        assert (eps > 0) == bool(perturb)
        r = cost[0] * cost[1] * (cost[2] * (eps + Q(2, z**2)) + Q(2, z**2))
        assert 0 < r < Q(1, 100)
        changed = 0
        for a in ideals:
            ref = sum(mu[x] for x in a)
            delta = abs(sum(nu[x] for x in a) - ref)
            assert delta <= r * ref
            changed += delta > 0
            tests += 1
        assert changed
        losses = {x for x in worlds if mu[x] > nu[x]}
        total = sum(mu[x] - nu[x] for x in losses)
        pos = set(ideals)
        c = []
        for h in range(5):
            lower = frozenset(x for x in worlds if sum(map(len, x)) < h)
            upper = lower | {x for x in losses if sum(map(len, x)) == h}
            for ideal in (lower, upper):
                assert ideal in pos
                c.append(abs(sum(mu[x] - nu[x] for x in ideal)))
        assert 10 * max(c) >= total > 0
    return tests


def main():
    for p, levels in TREE.items():
        for a, level in enumerate(levels, 1):
            for v in level:
                assert 0 <= v < p**a and len(list(path(v, p))) >= a + 1
    cuts = [(1, 1, 1, 1), (5, 9, 12, 17), (8, 16, 47, 60), (PERIOD,) * 4]
    stopped = sum(
        check_expansion(n, b) for b in cuts for n in range(-PERIOD // 2, PERIOD // 2)
    )
    atom_tests = sum(check_atoms(x) for x in (3, 9, 21, 83, 483))
    patterns = sum(check_matching(n, s) for s in (1, 2, 4) for n in (31, 140, 650, 4500))
    print("Record expansions, stopped branches:", PERIOD * len(cuts), stopped)
    print("Small atom inequalities:", atom_tests)
    print("Signed-law marginal probabilities:", patterns)
    print("Relative downset inequalities:", check_decreasing())


if __name__ == "__main__":
    main()
