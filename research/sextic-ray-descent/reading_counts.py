"""Exact finite controls for the norm extension and the counting estimates."""

from collections import Counter
from math import gcd, isqrt, lcm


def restriction_fibres(size, target):
    """All homomorphisms C_size -> C_target, indexed by their value at 3."""
    result = Counter()
    for a in range(target):
        if size * a % target == 0:
            result[3 * a % target] += 1
    return [result[b] for b in range(target)]


def primes(bound):
    return [p for p in range(2, bound + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def totient(n):
    return sum(gcd(i, n) == 1 for i in range(1, n + 1))


def floor_log(n, base):
    low, high = 0, n.bit_length() + 1
    while low + 1 < high:
        middle = (low + high) // 2
        if base**middle <= n:
            low = middle
        else:
            high = middle
    return low


def detecting_level(n, ell):
    joint = lcm(n, ell)
    return 4 if joint == 2 else joint


def main():
    assert restriction_fibres(51, 17) == [1] * 17
    assert all(3 * (6 * b) % 17 == b for b in range(17))
    assert restriction_fibres(9, 3) == [3, 0, 0]
    print("Cube restriction: all 17 readings extend uniquely for C51 -> C17.")
    print("At 3: the three C9 -> C3 maps restrict to zero; the other two readings never extend.")
    counts = [sum(order * a % 17 == 0 for a in range(17)) for order in (6, 289, 5)]
    assert counts == [1, 17, 1]
    pairs = [(x, y) for x in range(17) for y in range(17)]
    assert len({((x + y) % 17, (x - y) % 17) for x, y in pairs}) == len(pairs)
    assert sum((x + y) % 17 == 0 for x, y in pairs) == 17
    print("C6 x C289 x C5 has 17 readings into C17; only the middle generator varies.")
    print("Over F17 a single sum has kernel size 17. Two weighted sums separate all 289 inputs.")
    cases = 0
    for y in range(2, 6):
        for n in range(1, y + 1):
            for ell in primes(y * y):
                m = detecting_level(n, ell)
                assert m == next(k for k in range(3, m + 1) if k % n == 0 and k % ell == 0)
                d = totient(m)
                budget = (2 * m)**(d * (d + 1)) * ell**(3 * d)
                maximum = floor_log(budget, ell)
                assert ell**maximum <= budget < ell**(maximum + 1)
                assert d + maximum <= 2 * y**6 <= y**7
                cases += 1
    print(f"Small range: {cases} triples with 2 <= y <= 5, 1 <= N <= y and prime ell <= y^2.")
    y, n, ell = 7, 7, 47
    m = detecting_level(n, ell)
    d = totient(m)
    assert (m, d) == (329, 276)
    assert (2*m)**3 >= ell**5 and d*(d+1) % 3 == 0
    c = 5 * (d*(d+1)//3) + 3*d
    assert c == 128248 and y**6 < d + c <= 2*y**6
    print("The raw estimate allows d+c=128524 when y=7; y^6=117649.")
    print("This is a boundary on inference from the estimate, not a detector count.")


if __name__ == "__main__":
    main()
