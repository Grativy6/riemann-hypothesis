"""Exact Q(i) tests of the scaled two-step matrix, including a form with a radical."""

from fractions import Fraction
from itertools import permutations, product


def g(x=0, y=0):
    return Fraction(x), Fraction(y)


ZERO, ONE = g(), g(1)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def neg(a):
    return -a[0], -a[1]


def sub(a, b):
    return add(a, neg(b))


def mul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def bar(a):
    return a[0], -a[1]


def inv(a):
    d = a[0] ** 2 + a[1] ** 2
    if not d:
        return ZERO
    return a[0] / d, -a[1] / d


def total(items):
    out = ZERO
    for v in items:
        out = add(out, v)
    return out


def mm(a, b):
    return [[total(mul(x, y) for x, y in zip(row, col, strict=True))
             for col in zip(*b)] for row in a]


def adj(a):
    return [[bar(x) for x in col] for col in zip(*a)]


def det(a):
    n = len(a)
    terms = []
    for p in permutations(range(n)):
        v = ONE
        for j in range(n):
            v = mul(v, a[j][p[j]])
        swaps = sum(i < j and p[i] > p[j] for i in range(n) for j in range(n))
        terms.append(neg(v) if swaps % 2 else v)
    return total(terms)


def instance(radical_weight, e):
    j = [[ZERO, ONE, ZERO], [ONE, ZERO, ZERO], [ZERO, ZERO, g(radical_weight)]]
    u, z = [ONE, ZERO, ZERO], [ZERO, ONE, ZERO]
    a = e[1]
    v = [sub(x, y) for x, y in zip(e, z)]
    def form(x, y):
        return mm(mm([[bar(t) for t in x]], j), [[t] for t in y])[0][0]
    q = sub(form(v, e), mul(g(Fraction(1, 2)), sub(form(e, e), form(z, z))))
    def move(x):
        hv, hu = form(v, x), form(u, x)
        return [add(x[i], mul(inv(a), sub(mul(mul(a, u[i]), hv),
            mul(add(v[i], mul(q, u[i])), hu)))) for i in range(3)]
    columns = [move([g(k == i) for i in range(3)]) for k in range(3)]
    matrix = [list(row) for row in zip(*columns)]
    assert mm(mm(adj(matrix), j), matrix) == j
    expected = mul(inv(a), bar(a)) if a != ZERO else ONE
    assert det(matrix) == expected and mul(expected, bar(expected)) == ONE
    return matrix, expected


def main():
    count = 0
    entries = [ZERO, ONE, g(2), g(0, 1), g(1, 1), g(2, -1)]
    for w, x, a, r in product([0, 3], [ZERO, ONE, g(-1, 1)], entries, [ZERO, g(1, 1)]):
        instance(w, [x, a, r]); count += 1
    m, d = instance(0, [ZERO, g(1, 1), ZERO])
    assert m == [[g(1, -1), ZERO, ZERO], [ZERO, g(Fraction(1,2), Fraction(-1,2)), ZERO],
                 [ZERO, ZERO, ONE]]
    assert d == g(0, -1)
    assert instance(0, [ZERO, g(2, 2), ZERO])[1] == d
    assert instance(0, [ZERO, g(-1, -1), ZERO])[1] == d
    print(f'{count} exact Gaussian-rational matrices, with both singular and invertible Gram matrices')
    print('At a=1+i the determinant is -i; multiplying a by 2 or -1 gives the same determinant.')


if __name__ == '__main__':
    main()
