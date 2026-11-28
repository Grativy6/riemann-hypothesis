"""Finite coefficients and the cyclic quotient used in the pencil calculation."""

from collections import Counter
from itertools import product


def multiply(left, right, modulus):
    """Coordinates in the basis 1, e, h, eh with e² = h² = 0."""
    a, b, c, d = left
    u, v, w, z = right
    return tuple(value % modulus for value in
                 (a*u, a*v+b*u, a*w+c*u, a*z+b*w+c*v+d*u))


def main():
    p = 17
    zero = (0, 0, 0, 0)
    epsilon = (0, 1, 0, 0)
    eta = (0, 0, 1, 0)
    squares = [multiply(i, i, p) for i in (epsilon, eta)]
    mixed = multiply(epsilon, eta, p)
    assert squares == [zero, zero] and mixed == (0, 0, 0, 1)
    fibers = Counter()
    for v in product(range(p), repeat=4):
        assert all(multiply(square, v, p) == zero for square in squares)
        after = multiply(mixed, v, p)
        assert after == (0, 0, 0, v[0])
        fibers[after] += 1
    assert len(fibers) == p and set(fibers.values()) == {p**3}
    print(f"Square rows permit {sum(fibers.values())} coefficient values.")
    print(f"The mixed row permits {fibers[zero]}. Its reading has {len(fibers)} possible values.")

    generator = next(g for g in range(2, 103)
                     if len({pow(g, k, 103) for k in range(102)}) == 102)
    character = {pow(generator, k, 103): k % p for k in range(102)}
    assert len(character) == 102 and character[generator] == 1
    assert all(character[(a*b) % 103] == (character[a]+character[b]) % p
               for a, b in product(character, repeat=2))
    print(f"Modulo 103, generator {generator} has order 102. Its exponent modulo 17 has 17 values.")


if __name__ == "__main__":
    main()
