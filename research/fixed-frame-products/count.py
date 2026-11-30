"""Exact integer, Gaussian integer and residue checks for a two-column frame."""

from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Gaussian:
    x: int
    y: int = 0

    def __add__(self, other):
        if isinstance(other, int):
            other = Gaussian(other)
        return Gaussian(self.x + other.x, self.y + other.y)

    __radd__ = __add__

    def __neg__(self):
        return Gaussian(-self.x, -self.y)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, int):
            other = Gaussian(other)
        return Gaussian(self.x * other.x - self.y * other.y,
                        self.x * other.y + self.y * other.x)

    __rmul__ = __mul__

    def conjugate(self):
        return Gaussian(self.x, -self.y)


def adj(matrix):
    return [[entry.conjugate() for entry in col] for col in zip(*matrix)]


def mm(left, right):
    return [[sum(x * y for x, y in zip(row, col, strict=True))
             for col in zip(*right)] for row in left]


def mv(matrix, vector):
    return [sum(x * y for x, y in zip(row, vector, strict=True)) for row in matrix]


def gram(n):
    return [[0, 0, 0, 1], [0, 1, 0, 0], [0, 0, -n, 0], [1, 0, 0, 0]]


def motion(a, b):
    return [[a, b.conjugate(), 0, -1], [b, 1, 0, 0], [0, 0, 1, 0], [-1, 0, 0, 0]]


def reverse(a, b):
    return [[0, 0, 0, -1], [0, 1, 0, b], [0, 0, 1, 0],
            [-1, b.conjugate(), 0, b.conjugate() * b - a]]


def frame(matrix):
    return [[row[0], row[2]] for row in matrix]


def products(n, matrix):
    jg = mm(gram(n), matrix)
    return [frame(jg)[i] for i in (0, 2)]


def as_gaussian(matrix):
    return [[Gaussian(v) if isinstance(v, int) else v for v in row] for row in matrix]


eye = [[int(i == j) for j in range(4)] for i in range(4)]


def main():
    n = 2
    for k in range(-25, 26):
        a, b = 2 * k * k, 2 * k
        g, inv = motion(a, b), reverse(a, b)
        assert mm(g, inv) == mm(inv, g) == eye
        assert mm(mm(adj(g), gram(n)), g) == gram(n)
        z = products(n, g)
        assert z == [[-1, 0], [0, -n]]
        for u, v in product(range(-5, 6), repeat=2):
            e, x, last, dual = mv(frame(g), [u, v])
            first, d = mv(z, [u, v])
            short = d ** 2 - n ** 2 * v ** 2
            assert (first, d, x) == (-u, -n * v, 2 * k * u)
            assert n * x ** 2 == short - n * (e * dual + dual * e)
        assert mv(frame(g), [0, -1]) == [0, 0, -1, 0]
        assert mv(z, [0, -1]) == [0, n]
    print('51 integer isometries, both inverses, and 6171 full coefficient checks')

    # Independently enumerate candidate column pairs from the linear readings.
    # Their own two-by-two Gram matrix must equal the original frame's Gram matrix.
    actual = set()
    interval = range(-4, 5)
    for a, b, h, v in product(interval, repeat=4):
        cols = [[a, h], [b, v], [0, 1], [-1, 0]]
        if mm(mm(adj(cols), gram(n)), cols) == [[0, 0], [0, -n]]:
            actual.add((a, b, h, v))
    expected = {(2 * k * k, 2 * k, 0, 0) for k in interval if 2 * k * k in interval}
    assert actual == expected
    print('All 6561 integer column candidates in the box leave', sorted(actual))

    # Gaussian trace equation, with the reverse direction tested from independently chosen a,b.
    lattice = [Gaussian(x, y) for x, y in product(range(-4, 5), repeat=2)]
    count = 0
    for a, b in product(lattice, repeat=2):
        survives = a + a.conjugate() == b.conjugate() * b
        same_parity = (b.x - b.y) % 2 == 0
        if same_parity:
            q = Gaussian((b.x + b.y) // 2, (b.y - b.x) // 2)
            assert Gaussian(1, 1) * q == b
        parametrized = same_parity and a.x == (q.conjugate() * q).x
        assert survives == parametrized
        if survives:
            count += 1
            g, inv = as_gaussian(motion(a, b)), as_gaussian(reverse(a, b))
            j = as_gaussian(gram(n))
            assert mm(mm(adj(g), j), g) == j
            assert mm(g, inv) == mm(inv, g) == as_gaussian(eye)
            assert products(n, g) == as_gaussian([[-1, 0], [0, -n]])
    print(f'All 6561 Gaussian coefficient pairs in the box, {count} exact isometries')

    # At zero weight the products no longer determine the z column.
    flip_z = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 1]]
    radical_move = mm(motion(0, 0), flip_z)
    assert mm(mm(adj(radical_move), gram(0)), radical_move) == gram(0)
    assert products(0, radical_move) == products(0, motion(0, 0))
    assert mv(frame(radical_move), [0, 1]) == [0, 0, -1, 0]
    print('At N=0 reversing z preserves both the form and all four products')

    # The finite test checks a congruence criterion proved by substituting k = 1.
    for modulus in range(2, 37):
        for u in range(modulus):
            samples = {8 * k * k * u * u % modulus for k in range(modulus)}
            assert (len(samples) == 1) == (8 * u * u % modulus == 0)
    assert [u for u in range(10) if 8 * u * u % 10 == 0] == [0, 5]
    print('Residue criterion for every class and k modulo 2 through 36; modulo 10 gives 0 and 5')

    # A positive, nonzero example with an actual complex coefficient and zero first product.
    g = as_gaussian([[1, 0, 0, 0], [0, 3, 4, 0], [0, 2, 3, 0], [0, 0, 0, 1]])
    j = as_gaussian(gram(n))
    assert mm(mm(adj(g), j), g) == j
    c = [Gaussian(0), Gaussian(1, 1)]
    _, x, _, _ = mv(frame(g), c)
    first, d = mv(products(n, g), c)
    assert first == Gaussian(0) and d == Gaussian(-6, -6)
    assert n * x.conjugate() * x == d.conjugate() * d - n ** 2 * c[1].conjugate() * c[1]
    assert n * x.conjugate() * x == Gaussian(64)
    print('Pell isometry at 1+i: weighted squared length 64 = 72 - 8')


if __name__ == '__main__':
    main()
