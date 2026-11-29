"""Exact finite controls for the signed order and the first wild character at seventeen."""
from itertools import product
from math import gcd

P = 17
P2 = P * P


def wild(unit):
    """Fermat quotient of a 17-adic unit, reduced to F_17."""
    return (pow(unit, P - 1, P2) - 1) // P


def readings(degree, unit, modulus, digits):
    if modulus < 1 or digits < 1 or gcd(P, unit) != 1:
        raise ValueError("Use a positive modulus and digit count and a 17-adic unit.")
    return (-degree % modulus, unit % P, wild(unit), unit % P**digits)


def main():
    units = [u for u in range(P2) if u % P]
    table = {(u % P, wild(u)) for u in units}
    assert len(table) == len(units) == 272
    for u, v in product(units, repeat=2):
        assert wild(u*v) == (wild(u) + wild(v)) % P
    assert len(units)**2 == 73984
    assert readings(0, 1, 3, 2) == readings(6, 1, 3, 2)
    assert readings(0, 1, 5, 2)[0] != readings(6, 1, 5, 2)[0]
    assert readings(0, -1, 3, 2)[:3] == (0, 16, 0)
    assert readings(0, 18, 3, 2) == (0, 1, 16, 18)
    assert readings(0, 290, 3, 2) == readings(0, 1, 3, 2)
    assert readings(0, 290, 3, 3)[3] == 290 != readings(0, 1, 3, 3)[3]
    for digits in range(1,101):
        u = 1+P**digits
        assert u % P**digits == 1 and u % P**(digits+1) != 1
    for n in range(1,100,2):
        half = (n+1)//2
        assert all(2*half*x % n == x for x in range(n))
    print("272 unit classes modulo 289 give 272 distinct (ordinary residue, Fermat quotient) pairs.")
    print("Verified the Fermat quotient on all 73,984 products. 1 and 18 have wild digits 0 and 16.")
    print("1 and 290 agree through modulus 289 and differ modulo 4913.")
    print("Finite controls covered unit depths 1 through 100 and odd exponents 1 through 99.")


if __name__ == "__main__":
    main()
