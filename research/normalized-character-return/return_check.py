"""Check conjugation and its reverse on the group of 21 affine motions of F7."""
from itertools import product

P = 7
G = tuple(product(range(P), range(3)))
IDENTITY = (0, 0)
KERNEL = tuple((a, 0) for a in range(P))


def multiply(x, y):
    a, i = x
    b, j = y
    return ((a + pow(2, i, P) * b) % P, (i + j) % 3)


def inverse(x):
    a, i = x
    return ((-pow(2, -i, P) * a) % P, -i % 3)


def conjugate(g, h):
    return multiply(multiply(g, h), inverse(g))


def commutator(g, h):
    return multiply(conjugate(g, h), inverse(h))


def main():
    assert all(multiply(multiply(x, y), z) == multiply(x, multiply(y, z))
               for x, y, z in product(G, repeat=3))
    assert all(multiply(x, inverse(x)) == multiply(inverse(x), x) == IDENTITY for x in G)
    # mu((a,0)) = a. Both choices of generator are allowed if its scalar follows it.
    for gamma, scalar in [((0, 1), 2), ((0, 2), 4)]:
        assert all(conjugate(gamma, h) == (scalar * h[0] % P, 0) for h in KERNEL)
        inv = pow(1 - scalar, -1, P)
        def extension(g):
            k = commutator(g, gamma)
            assert k in KERNEL
            return inv * k[0] % P
        assert extension(gamma) == 0
        assert all(extension(g) == g[0] for g in G)
        assert all(extension(multiply(g, h)) == (extension(g) + pow(2, g[1], P) * extension(h)) % P
                   for g, h in product(G, repeat=2))
    # Reversing just the scalar with the original generator changes the answer.
    assert conjugate((0, 1), (1, 0)) == (2, 0) and 2 != 4
    # C9 -> C3 with trivial scalar action on F3. All three additive maps vanish on 3.
    # The nonzero kernel character mu(3)=1 is conjugation-invariant and cannot extend.
    assert all((3 * image_of_one) % 3 == 0 for image_of_one in range(3))
    print("21 affine motions, 9,261 associativity instances and 441 cocycle products for each orientation.")
    print("Reversing both generator and scalar preserves the coordinate. Reversing only the scalar fails at translation 1.")
    print("For C9 with trivial scalars in F3, all three homomorphisms send 3 to 0; the kernel reading sends it to 1.")


if __name__ == "__main__":
    main()
