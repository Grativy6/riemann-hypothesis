"""Independent finite controls for the measure, block-parity and integral-row arguments."""
from fractions import Fraction
from itertools import combinations, product
from math import inf


def subsets(xs):
    return [s for k in range(len(xs) + 1) for s in combinations(xs, k)]


def discrepancy(stem, lengths, chosen):
    measured = (stem + sum(lengths[c] for c in chosen)) % 2
    prescribed = stem % 2 - (stem % 2) * (len(chosen) % 2)
    return (measured - prescribed) % 2


def block_counts():
    cases = families = 0
    for n in range(7):
        boxes = subsets(range(n))
        for stem in range(4):
            for lengths in product(range(3), repeat=n):
                families += 1
                even = all(length % 2 == stem % 2 for length in lengths)
                actual = []
                for chosen in boxes:
                    delta = discrepancy(stem, lengths, chosen)
                    mismatch = sum(lengths[i] % 2 != stem % 2 for i in chosen)
                    assert delta == mismatch % 2
                    actual.append(delta == 0)
                    cases += 1
                assert all(actual) == even
                if n:
                    anchor_and_pairs = not discrepancy(stem, lengths, (0,)) and all(
                        not discrepancy(stem, lengths, (0, i)) for i in range(1, n))
                    assert anchor_and_pairs == even
    assert discrepancy(3, [2,4], (0,1)) == 0 and discrepancy(3, [2,4], (0,)) == 1
    print(f'{families} labelled block families, {cases} subset checks; singleton anchor and pairs agree')


def scale(a, x):
    return 0 if not a or not x else a * x


def measure_counts():
    # Three labelled atoms. The measurable sets are all eight subsets.
    test_sets = subsets(range(3))
    weights = [0, Fraction(1,2), 1, 2, inf]
    factors = [0, Fraction(1,2), 1, 2, 3, inf]
    for masses in product(weights, repeat=3):
        mu = [sum(masses[i] for i in s) for s in test_sets]
        finite = any(0 < value < inf for value in mu)
        assert (mu == [scale(2,x) for x in mu]) == (not finite)
        reads_all = all(
            (a <= b) == all(scale(a,x) <= scale(b,x) for x in mu)
            for a, b in product(factors, repeat=2))
        assert reads_all == finite
    print('125 atomic measures and 36 ordered scaling comparisons per measure, including infinity')


def integral_rows():
    values = [Fraction(a,b) for a,b in product(range(-3,4), (1,2,3))]
    tested = 0
    for r in product(range(-2,3), repeat=2):
        for a,b,u in product(values, repeat=3):
            if (u*a).denominator != 1 or (u*b).denominator != 1:
                continue
            c=r[0]*a+r[1]*b
            assert (u*c).denominator == 1
            tested += 1
    # In the fraction field, r=2, v=1, c=2 and u=1/2 separate the two directions.
    u=Fraction(1,2)
    assert (u*2).denominator == 1 and (u*1).denominator != 1
    print(f'{tested} integral row implications; the unused converse fails at 1/2')


if __name__ == '__main__':
    measure_counts()
    block_counts()
    integral_rows()
