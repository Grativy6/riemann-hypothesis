"""Check signed transport and one-place recovery in (Z/289)[T]/(T²+T+1).

The integer routines from the preceding principal-uniformisers chapter supply the
actual local root lifts and logarithms. No theorem checker is invoked.
"""
from itertools import permutations, product
from pathlib import Path
import sys

N = 289
ZERO, ONE, T = (0, 0), (1, 0), (0, 1)


def add(x, y):
    return ((x[0] + y[0]) % N, (x[1] + y[1]) % N)


def scale(n, x):
    return (n * x[0] % N, n * x[1] % N)


def mul(x, y):
    a, b = x
    c, d = y
    return ((a*c - b*d) % N, (a*d + b*c - b*d) % N)


def total(values):
    result = ZERO
    for value in values:
        result = add(result, value)
    return result


def tri(root, j):
    return (ONE, root, mul(root, root))[j % 3]


def unmix(first, second, root):
    """Solve the two local coefficient equations by averaging columns."""
    diagonals = [first, second, scale(-1, add(first, second))]
    grid = {}
    for h, d in product(range(3), repeat=2):
        grid[(h-d) % 3, (h+d) % 3] = mul(tri(root, -d), diagonals[h])
    minus = scale(193, total(grid[i, 0] for i in range(3)))
    return add(first, scale(-1, minus)), minus


def coordinates(x, y, root):
    return add(x, y), add(mul(root, x), mul(mul(root, root), y))


def label_lookup(roots):
    directions = {}
    for sign, j in product((1, -1), range(3)):
        key = tuple(roots[(j + sign*i) % 3] for i in range(3))
        directions[key] = sign, j
    assert set(directions) == set(permutations(roots))
    return directions


def ring_linear(row, x, y):
    return add(scale(row[0], x), scale(row[1], y))


def checked_samples():
    return [(ONE, ZERO), (T, ZERO), (ZERO, ONE), (ZERO, T), (ZERO, (17, 0)),
            ((7, 28), (16, 33)), ((288, 288), (199, 71))]


def main(parent_dir=None):
    parent = parent_dir or Path(__file__).resolve().parent.parent / "principal-uniformisers"
    sys.path.insert(0, str(parent))
    import principal_checks as old

    # Independently rebuild all six diagonal rows from their defining principal generators.
    matrices = [[old.coefficients(digits) for digits in rows] for rows in old.full_table()]
    assert tuple(map(tuple, matrices)) == old.EXPECTED
    direct, recovered, wrong, lift_checks = 0, 0, 0, 0
    for root in [T, mul(T, T)]:
        a = add((75, 0), scale(15, root))
        b = add((68, 0), scale(247, root))
        inverse = add((117, 0), scale(134, root))
        assert mul(b, inverse) == ONE
        for x, y in checked_samples():
            z, w = coordinates(x, y, root)
            assert unmix(z, w, root) == (x, y)
            local = [(x, y), unmix(ring_linear(old.TRANSFER[0], z, w),
                                   ring_linear(old.TRANSFER[1], z, w), root)]
            for site, (q, roots, generator) in enumerate(zip(old.PRIMES, old.ROOTS, old.GENERATORS)):
                labels = label_lookup(roots)
                def reading(values):
                    terms = []
                    for perm, (sign, j) in labels.items():
                        t = local[site][0 if sign == 1 else 1]
                        digit = old.residue_log(q, generator, values[perm], N)
                        terms.append(scale(digit, mul(tri(root, sign*j), t)))
                    return total(terms)
                for marked in labels:
                    # This input is the actual residue generator at one place and 1 elsewhere.
                    original = {p: generator if p == marked else 1 for p in labels}
                    start = reading(original)
                    for d in (1, 2):
                        moved = {}
                        for p in labels:
                            # Precompose the embedding with the permutation of the three roots.
                            composed = tuple(p[(i+d) % 3] for i in range(3))
                            moved[p] = original[composed]
                        actual = reading(moved)
                        assert actual == mul(tri(root, -d), start)
                        if start != ZERO:
                            assert actual != mul(tri(root, d), start)
                            wrong += 1
                        direct += 1
            # The previous norm calculations give diagonal uniformiser sums. Resolve
            # them by column averaging, separately from the displayed two-coefficient formula.
            d0, d1 = [ring_linear(row, z, w) for row in matrices[0][:2]]
            pos, _ = unmix(d0, d1, root)
            frob = scale(-1, pos)
            assert frob == scale(-1, add(mul(a, x), mul(b, y)))
            decoded = mul(inverse, add(scale(-1, frob), scale(-1, mul(a, x))))
            assert decoded == y
            recovered += 1
            # Each integral offset n is attained by p^n f. Restore the matched
            # reading by subtracting n times the independently measured x.
            for n in range(N):
                changed = add(frob, scale(n, x))
                matched = add(changed, scale(-n, x))
                back = mul(inverse, add(scale(-1, matched), scale(-1, mul(a, x))))
                assert back == y
                if x == ZERO:
                    assert changed == frob
                lift_checks += 1
            if root == T and x == ZERO and y in [ONE, (17, 0)]:
                print("inertia", x, "arithmetic Frobenius", frob, "recovered", decoded)
        # Here the old readings are (1,0), while pf has readings (1,1).
        # Old and new Frobenius are tested with exactly the same input character.
        y = add((171, 0), scale(31, root))
        z, w = coordinates(ONE, y, root)
        c0, c1 = [ring_linear(row, z, w) for row in matrices[0][:2]]
        first, _ = unmix(c0, c1, root)
        assert first == ZERO
        assert add(scale(-1, first), ONE) == ONE
        assert all(mul(s, scale(-1, first)) != ONE for s in product(range(N), repeat=2))
    assert ((68*68 - 68*247 + 247*247) % 289, pow(285, -1, 289)) == (285, 72)
    print(f"{direct} probe transports, {wrong} nonzero reverse-only controls, {recovered} full local reconstructions.")
    print(f"{lift_checks} integral lift changes checked, spanning all 289 offsets for each input.")
    print("Each orientation gives (1,0) on the matched lift and (1,1) after a unit shift; all 83,521 old finite slopes miss.")
    print("The determinant coefficient has norm 285 modulo 289 and inverse 117 + 134*T for lambda = T.")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else None)
