"""Finite checks of random translated unions. All comparisons are exact."""

from fractions import Fraction as Q
from itertools import product
from math import lcm


def trial(checks, shifts, period):
    """Distribute an intersection over unions and check the modulus bound."""
    choices = [[(q, (r - h) % q) for q, r in checks] for h in shifts]
    events = []
    for terms in product(*choices):
        modulus = lcm(*(q for q, _ in terms))
        assert modulus <= max(q for q, _ in checks) ** len(shifts)
        compatible = [a for a in range(modulus)
                      if all(a % q == r for q, r in terms)]
        assert len(compatible) <= 1
        events.extend((modulus, a) for a in compatible)
    for n in range(period):
        hit = any(n % q == r for q, r in events)
        assert hit == all(any((n + h) % q == r for q, r in checks) for h in shifts)
        yield hit


def check_system(checks):
    period = lcm(*(q for q, _ in checks))
    hits = [any(n % q == r for q, r in checks) for n in range(period)]
    counts = [0, 0, 0]
    for length in (2, 3, 5, 7):
        parameter = [Q(sum(hits[(n + h) % period] for h in range(length)), length)
                     for n in range(period)]
        M, bottom = max(parameter), min(parameter)
        assert M >= Q(1, max(q for q, _ in checks))
        assert Q(1, 2) - bottom / (M + bottom) >= (M - bottom) / (4 * M)
        for m in range(1, 4):
            totals = [0] * period
            for shifts in product(range(length), repeat=m):
                for n, hit in enumerate(trial(checks, shifts, period)):
                    totals[n] += hit
                    counts[0] += 1
            for n, x in enumerate(parameter):
                v = Q(totals[n], length**m)
                assert v == x**m
                counts[1] += 1
                for t in (M, Q(1, 10), Q(1, 2), Q(2, 3), Q(1)):
                    a = 1 / (1 + t**m)
                    H = v / (v + t**m)
                    # Sum the first six terms and the geometric remainder.
                    ratio = a * (1 - v)
                    miss = (1 - a) * sum(ratio**k for k in range(6))
                    miss += (1 - a) * ratio**6 / (1 - ratio)
                    assert 1 - miss == H
                    assert H == a * (v + (1 - v) * H)
                    # The smaller ratio is at most 1 - |x-t| on [0,1].
                    wrong = H if x < t else 1 - H
                    assert wrong <= (1 - abs(x - t))**m
                    counts[2] += 1
    return counts


if __name__ == "__main__":
    examples = (((2, 0), (3, 1)), ((4, 2), (6, 1)),
                ((2, 1), (4, 3), (6, 0)), ((4, 0), (5, 3), (6, 4)))
    results = [check_system(checks) for checks in examples]
    print("Translated CRT trials, averages and geometric unions:",
          *(sum(values) for values in zip(*results)))
