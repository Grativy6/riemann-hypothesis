"""Exact finite calculations for changing a Selmer tie. Requires only Python's standard library."""
from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path
import sys


MODULUS = 289
PRIME = 17
ZERO = (0, 0)
ONE = (1, 0)


def reduce_pair(a, b):
    return a % MODULUS, b % MODULUS


def plus(x, y):
    return reduce_pair(x[0] + y[0], x[1] + y[1])


def minus(x, y):
    return reduce_pair(x[0] - y[0], x[1] - y[1])


def times(x, y):
    # T^2 = -T - 1.
    a, b = x
    c, d = y
    return reduce_pair(a*c - b*d, a*d + b*c - b*d)


def scale(factor, x):
    return reduce_pair(factor * x[0], factor * x[1])


def inverse(x):
    a, b = x
    norm = a*a - a*b + b*b
    inv_norm = pow(norm, -1, MODULUS)
    result = reduce_pair((a-b) * inv_norm, -b * inv_norm)
    assert times(result, x) == ONE
    return result


def previous_rows(root):
    # Reconstruct the four coefficients from the prior principal-element rows.
    for folder in ("tame-selector", "two-probe-selmer", "principal-uniformisers"):
        sys.path.insert(0, str(root / folder))
    import principal_checks
    import rotation_readings
    import selector_checks

    matrix, eigenvalues = selector_checks.paired_matrix(principal_checks, rotation_readings)
    assert matrix == ((75, 15), (68, 247), (110, 42), (60, 274))
    assert eigenvalues == ((105, 75), (30, 214))
    return matrix, eigenvalues


def plane_updates():
    points = list(product(range(PRIME), repeat=2))
    passing = [{(x, y) for x, y in points if (x - slope*y) % PRIME == 0}
               for slope in range(PRIME)]
    evaluated = 0
    for before, after in product(range(PRIME), repeat=2):
        common = passing[before] & passing[after]
        assert len(passing[after]) == PRIME
        assert len(common) == (PRIME if before == after else 1)
        for x, y in points:
            accepts_old = (x, y) in passing[before]
            accepts_new = (x, y) in passing[after]
            assert ((x, y) in common) == (accepts_old and ((after-before)*y) % PRIME == 0)
            assert accepts_new == (x == (after*y) % PRIME)
            evaluated += 1
    assert (1, 1) in passing[1] - passing[0] and (0, 1) in passing[0] - passing[1]
    return evaluated


def residue_overlaps():
    # Every new line consists of (new*y,y). Intersect it with the old equation.
    counts = Counter()
    for before, after in product(range(MODULUS), repeat=2):
        common = sum(((after*y - before*y) % MODULUS == 0) for y in range(MODULUS))
        assert common == gcd(after-before, MODULUS)
        counts[common] += 1
    assert counts == {1: 78608, 17: 4624, 289: 289}
    assert 17 * 17 % MODULUS == 0
    return dict(counts)


def mode_readings(matrix, eigenvalue):
    a, b, c, d = matrix
    vector = b, minus(eigenvalue, a)
    x, y = vector
    observed = plus(times(a, x), times(b, y)), plus(times(c, x), times(d, y))
    assert observed == (times(eigenvalue, x), times(eigenvalue, y))
    frobenius = tuple(scale(-1, item) for item in observed)
    return vector, frobenius


def all_named_slopes(matrix, eigenvalues):
    residues = list(product(range(MODULUS), repeat=2))
    slopes = tuple(scale(-1, inverse(eigenvalue)) for eigenvalue in eigenvalues)
    assert slopes == ((41, 42), (288, 247))
    inverse(minus(slopes[1], slopes[0]))
    runs = []
    for eigenvalue, slope in zip(eigenvalues, slopes):
        tame, frobenius = mode_readings(matrix, eigenvalue)
        inverse(tame[0])
        inverse(frobenius[0])
        for factor, expected_count in ((1, 1), (17, 289), (289, 83521)):
            left = tuple(scale(factor, val) for val in tame)
            right = tuple(scale(factor, val) for val in frobenius)
            count = 0
            for candidate in residues:
                passed = all(x == times(candidate, y) for x, y in zip(left, right))
                assert passed == (scale(factor, minus(candidate, slope)) == ZERO)
                count += passed
            assert count == expected_count
            if factor == 17:
                assert left[0] != ZERO
            runs.append((eigenvalue, factor, count))
    return runs


def lifted_annihilators():
    tests = 0
    for prime in (2, 3, 5, 17):
        for n in range(1, 4):
            for r in range(n+1):
                for x in range(prime**n):
                    assert ((prime**r*x) % (prime**n) == 0) == (x % (prime**(n-r)) == 0)
                    tests += 1
    return tests


def main(root=None):
    root = root or Path(__file__).resolve().parent.parent
    matrix, eigenvalues = previous_rows(root)
    print("Plane membership comparisons:", plane_updates())
    print("Line-intersection sizes and ordered slope-pair counts over Z/289:", sorted(residue_overlaps().items()))
    for eigenvalue, factor, count in all_named_slopes(matrix, eigenvalues):
        print("Eigenvalue", eigenvalue, "scaled by", factor, "passes", count, "of 83521 slopes")
    print("Paired slope and scaled-class evaluations:", 2 * 3 * MODULUS**2)
    print("Prime-power annihilator residues:", lifted_annihilators())


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
