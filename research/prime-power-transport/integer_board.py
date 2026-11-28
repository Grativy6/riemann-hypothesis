"""Exact checks for the two directions of a power map, using Python integers only."""

from fractions import Fraction
from math import gcd

def valuation(n, prime):
    if n == 0:
        return None  # infinite depth
    n = abs(n)
    exponent = 0
    while n % prime == 0:
        n //= prime
        exponent += 1
    return exponent

def cyclic_depth(order, power, prime):
    # Project a generator of the cyclic group to its power, find the order by
    # walking the additive residues, then count the primitive residues directly.
    position = power % order
    steps = 1
    while position:
        position = (position + power) % order
        steps += 1
    if steps == 1:
        return None
    assert steps % prime == 0
    return Fraction(1, sum(gcd(k, steps) == 1 for k in range(1, steps + 1)))

def display(x):
    return 'infinity' if x is None else str(x)

def prime_at_53():
    p = 53
    squares = {x*x % p for x in range(1, p)}
    assert 5*5 + 7*2*2 == p
    assert {x for x in range(p) if (x*x+7) % p == 0} == {24, 29}
    assert (5+2*24) % p == 0 and (5+2*29) % p != 0
    assert 10 not in {x*x % 17 for x in range(17)}
    assert 23**2 % p == 52 and 21**2 % p == 17
    assert 2 not in squares and pow(2,26,p) == p-1
    assert valuation(-2,17) == 0
    print('At norm 53 the two roots are 24 and 29; -1 and 17 are squares, and 2 is a nonsquare.')
    print('Each ramified sign contributes v17(-2) = 0.')


def main():
    prime_at_53()
    prime = 17
    for j,expected in [(1,1),(2,1),(16,1),(17,2),(18,1),(34,2),(289,3)]:
        measured = valuation(18**j - 1, prime)
        assert measured == expected
        print(f'v17(18^{j} - 1) = {measured}')
    assert valuation(-1 - 1, prime) == 0
    assert valuation((-1)**2 - 1, prime) is None
    print('At z = -1, squaring changes depth 0 to infinity.')
    for j,expected in [(0,None),(1,Fraction(1,272)),(2,Fraction(1,272)),
                        (16,Fraction(1,272)),(17,Fraction(1,16)),(34,Fraction(1,16)),(289,None)]:
        found = cyclic_depth(289,j,prime)
        assert found == expected
        print(f'Order 289, exponent {j}: root-of-unity depth {display(found)}')

if __name__ == '__main__':
    main()
