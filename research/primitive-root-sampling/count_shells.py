"""Exact arithmetic for sampling primitive p-power roots. Python 3, standard library."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import gcd


def units(p, h):
    return [u for u in range(1, p**h) if gcd(u, p) == 1]


def loss_weight(p, u, v):
    """Pair valuation above the shell radius, in units of that radius."""
    difference = abs(u-v)
    if not difference:
        return None
    power = 1
    while difference % p == 0:
        difference //= p
        power *= p
    return power-1


def minimum_reading(p, h, marked):
    candidates = units(p, h)
    taken = Counter(marked)
    free = [v for v in candidates if v not in taken]
    if not free:
        return None
    return Fraction(min(sum(n*loss_weight(p, u, v) for u,n in taken.items())
                        for v in free), len(candidates))


def price(p, h, m):
    size = (p-1)*p**(h-1)
    if m >= size:
        return None
    return Fraction(sum((p-1)*p**k*(m//((p-1)*p**k)) for k in range(h-1)), size)


def first_failure(p, h, budget):
    size = (p-1)*p**(h-1)
    low, high = 0, size
    while low < high:
        middle = (low+high)//2
        if price(p,h,middle) <= budget:
            low = middle+1
        else:
            high = middle
    return low


def main():
    trials = 0
    for p, h in [(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(5,1)]:
        roots = units(p,h)
        for m in range(len(roots)):
            readings = []
            for marks in combinations_with_replacement(roots, m):
                readings.append(minimum_reading(p,h,marks))
                trials += 1
            optimum = price(p,h,m)
            assert max(readings) == minimum_reading(p,h,roots[:m]) == optimum
            den = [Fraction(sum(loss_weight(p, u, v) for v in roots[:m+1] if v != u),len(roots))
                   for u in roots[:m+1]]
            assert max(den) == optimum
        assert minimum_reading(p,h,roots) is None
    print(f"Enumerated {trials} multisets with repetition across seven small shells.")

    roots = units(17,2)
    for m in (0, 1, 15, 16, 17, 31, 32, 271):
        assert minimum_reading(17,2,roots[:m]) == price(17,2,m) == Fraction(m//16,17)
    assert [price(17,2,m) for m in (15,16,32)] == [0,Fraction(1,17),Fraction(2,17)]
    print("Order 289: 15, 16, and 32 balanced marks force excesses 0, 1/17, and 2/17.")

    delta = Fraction(1,17)
    k1, k2 = (first_failure(17,h,delta) for h in (1,2))
    assert (k1,k2) == (16,32)
    assert Fraction(k1,16)+Fraction(k2,272) == Fraction(19,17)
    print("At tolerance 1/17, blocking orders 17 and 289 costs exactly 19/17 of Gauss valuation.")


if __name__ == "__main__":
    main()
