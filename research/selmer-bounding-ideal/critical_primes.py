"""Rebuild the four minors and independently test the signed local equations over F_289."""

from itertools import chain, combinations, permutations

P = 17
Q = P**2


def minors():
    # Each entry [a,b] represents a*Z+b*W. Products retain their homogeneous degrees.
    rows = [
        [(-6, -6), (14, 0), (-2, -4)],
        [(-2, 8), (0, 14), (4, 2)],
        [(12, 0), (15, -2), (-110, 10)],
        [(60, -6), (77, -12), (70, -5)],
    ]
    for selected in combinations(rows, 3):
        det = [0] * 4
        for order in permutations(range(3)):
            signs = sum(order[i] > order[j] for i, j in combinations(range(3), 2))
            coeffs = [(-1)**signs]
            for row, column in zip(selected, order):
                a, b = row[column]
                new = [0] * (1 + len(coeffs))
                for k, value in enumerate(coeffs):
                    new[k] += a * value
                    new[k + 1] += b * value
                coeffs = new
            det = [(a + b) % P for a, b in zip(det, coeffs)]
        yield det


def add(x, y):
    return (x % P + y % P) % P + P * ((x // P + y // P) % P)


def mul(x, y):
    a, b = x % P, x // P
    c, d = y % P, y // P
    # xi^2 = -1-xi
    return (a*c - b*d) % P + P * ((a*d + b*c - b*d) % P)


def signed_checks():
    """Test projective twist/norm directions. Derive the rows from the two unit readings."""
    plus = [[add(x, y) for y in range(Q)] for x in range(Q)]
    times = [[mul(x, y) for y in range(Q)] for x in range(Q)]
    minus = [times[P-1][x] for x in range(Q)]
    inv = [0] + [times[x].index(1) for x in range(1, Q)]
    xi = P
    xi2 = times[xi][xi]
    divisor = inv[plus[xi][minus[xi2]]]

    def trace_pair(z, w):
        a = times[divisor][plus[w][minus[times[xi2][z]]]]
        return a, plus[z][minus[a]]

    def readings(side):
        u = (1, 0) if side == 0 else (0, 1)
        z, w = 1, (xi if side == 0 else xi2)

        def lin(a, b):
            return plus[times[a % P][z]][times[b % P][w]]

        v = trace_pair(lin(2, 0), lin(10, -1))
        f = trace_pair(lin(15, 6), lin(2, 1))
        g = trace_pair(lin(3, 2), lin(13, 3))
        entries = []
        for k, sign in [(0, 1), (1, -1)]:
            # (sign*(9i+14j)+2s)*u = sign*i*f
            entries.append((times[sign % P][plus[times[9][u[k]]][minus[f[k]]]],
                            times[(14*sign) % P][u[k]], times[2][u[k]]))
        for k, sign in [(0, 1), (1, -1)]:
            # (sign*(6i+9j)+5s)*v = sign*j*g
            entries.append((times[(6*sign) % P][v[k]],
                            times[sign % P][plus[times[9][v[k]]][minus[g[k]]]],
                            times[5][v[k]]))
        return entries

    directions = ((i, j, 1) for i in range(Q) for j in range(Q))
    directions = chain(directions, ((i, 1, 0) for i in range(Q)), [(1, 0, 0)])
    columns = [readings(side) for side in (0, 1)]
    missed = [0, 0]
    overlap = []
    total = 0
    for i, j, s in directions:
        def vector(entries):
            return [plus[plus[times[a][i]][times[b][j]]][times[c][s]] for a, b, c in entries]

        x, y = (vector(column) for column in columns)

        def separates(a, b):
            return times[x[a]][y[b]] != times[x[b]][y[a]]

        assert any(separates(a, b) for a, b in combinations(range(4), 2)), (i, j, s)
        missed[0] += not separates(0, 1)
        missed[1] += not separates(2, 3)
        if not separates(0, 1) and not separates(2, 3):
            overlap.append((i, j, s))
        total += 1
    assert total == Q**2 + Q + 1 == 83811 and all(missed)
    assert missed == [290, 290] and overlap == [(280, 131, 1)]
    return total, missed, overlap


def main():
    det = list(minors())
    assert det == [[1,11,14,16], [13,11,5,1], [2,3,2,16], [11,8,0,6]]
    for coeffs, target in [((7,11,0,5), [1,0,0,0]), ((0,6,2,8), [0,0,0,1])]:
        assert [sum(c * row[k] for c, row in zip(coeffs, det)) % P for k in range(4)] == target
    for q, roots, omega, residue in [(2869771, (67903,387238,2414630), 261465, 2),
                                    (12622943, (6468336,7763401,11014149), 3124421, 5)]:
        a, b, c = roots
        assert all((r**3 - 5*r - 5) % q == 0 for r in roots)
        assert (omega**2 - omega + 2) % q == 0
        assert (a-b)*(b-c)*(c-a) % q == 5*(2*omega-1) % q
        assert (q-1) % 289 == 0 and ((q-1)//289) % 17 == residue
    total, missed, overlap = signed_checks()
    print("Minors in the basis Z^3, Z^2 W, Z W^2, W^3:", det)
    print("Recovered both pure cubes. Norm residues and both root orientations agree.")
    print(f"Full rank in all {total} projective directions over F_289.")
    print("Directions where both individual prime matrices lose rank:", overlap)
    print(f"Directions missed at the first prime alone: {missed[0]}. At the second alone: {missed[1]}.")


if __name__ == "__main__":
    main()
