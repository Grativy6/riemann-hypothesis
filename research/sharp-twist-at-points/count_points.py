"""Exact finite calculations for the eighteen-point example. Python 3, standard library."""

from collections import Counter
from itertools import product
from math import gcd, isqrt


def valuation(n, p):
    if n == 0:
        return float("inf")
    result = 0
    while n % p == 0:
        n //= p
        result += 1
    return result


def main():
    p = 17
    a = p**2
    board = [p] + [a*j for j in range(p)]
    target = [min(valuation(t, p), 2) for t in board]

    # Count the kernel of multiplication by t in Z/289 directly.
    for t, length in zip(board, target):
        kernel = [b for b in range(a) if t*b % a == 0]
        assert len(kernel) == gcd(a, t) == p**length
        assert pow(1+t, p, a) == 1
    assert target == [1]+[2]*17
    assert board[-1] == 4624 and board[-1]+a == p**3
    assert valuation(board[-1]+a, p) == 3 and target[-1] == 2

    # For a global upper bound P the two relevant residues are P(0)/289 and P'(0).
    # Taylor expansion proves that these two coefficients decide every exactness
    # test on this board, for all degrees. The program enumerates the resulting pairs.
    patterns = Counter()
    for c, d in product(range(p), repeat=2):
        values = [a*c+d*t for t in board]
        missed = tuple(i for i, value in enumerate(values) if valuation(value, p) != target[i])
        predicted = tuple(i for i, t in enumerate(board)
                          if (d == 0 if i == 0 else (c + d*(t//a)) % p == 0))
        assert all(valuation(x, p) >= y for x, y in zip(values, target))
        assert missed == predicted
        patterns[missed] += 1
    assert patterns[tuple(range(p+1))] == 1
    assert len(patterns) == p+2 and patterns[()] == 0
    assert all(patterns[(i,)] == p-1 for i in range(p+1))
    print("18 points. All 289 coefficient pairs give 19 distinct exactness patterns.")
    print("288 pairs miss exactly one point. The zero pair misses all 18.")

    # Actual cyclic quotient of order 289; the field action onto these units is
    # established separately in CyclicDatum.lean and in the pencil argument.
    prime = 3469
    assert all(prime % k for k in range(2, isqrt(prime)+1)) and prime-1 == 12*a
    generator = next(g for g in range(2, prime)
                     if all(pow(g, (prime-1)//q, prime) != 1 for q in (2, 3, 17)))
    character = {pow(generator, k, prime): k % a for k in range(prime-1)}
    assert len(character) == prime-1 and character[generator] == 1
    for u, k in character.items():
        assert character[(u*generator) % prime] == (k+1) % a
    print(f"Modulo {prime}, generator {generator} has order {prime-1}. The cyclic quotient has order {a}.")


if __name__ == "__main__":
    main()
