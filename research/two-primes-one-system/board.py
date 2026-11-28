"""Replay the explicit prime choices and the two readings using integer arithmetic."""

from fractions import Fraction
from math import gcd, isqrt


def prime_divisors(n):
    divisors = []
    candidate = 2
    while candidate * candidate <= n:
        if n % candidate == 0:
            divisors.append(candidate)
            while n % candidate == 0:
                n //= candidate
        candidate = 3 if candidate == 2 else candidate + 2
    if n > 1:
        divisors.append(n)
    return divisors


def norm_generator(q):
    # N(u + v*omega) = q is equivalent to (2*u+v)^2 + 7*v^2 = 4*q.
    for v in range(1, isqrt(4 * q // 7) + 1):
        rest = 4 * q - 7 * v * v
        root = isqrt(rest)
        if root * root == rest and (root - v) % 2 == 0:
            return (root - v) // 2, v
    raise ValueError(q)


def replay_prime_search():
    selected = []
    for k in range(2, 43679, 2):
        q = 1 + 289 * k
        if q % 7 not in (1, 2, 4) or pow(17, k, q) != 1 or prime_divisors(q) != [q]:
            continue
        u, v = norm_generator(q)
        assert gcd(v, q) == 1 and u*u + u*v + 2*v*v == q
        omega = (-u * pow(v, -1, q)) % q
        assert (omega*omega - omega + 2) % q == 0 and (2*omega - 1) % q != 0
        factors = prime_divisors(q - 1)
        generator = next(g for g in range(2, q) if all(pow(g, (q - 1)//r, q) != 1 for r in factors))
        projected = pow(generator, k, q)
        assert pow(projected, 289, q) == 1 and pow(projected, 17, q) != 1
        assert pow(q - 1, k, q) == 1 and k % 17 != 0
        selected.append((q, k, u, v, omega, generator, projected, factors))
    assert [row[0] for row in selected] == [2869771, 12622943]
    return selected


def depth(exponent):
    """The valuation of b^exponent - 1, where b is a primitive 289th root."""
    order = 289 // gcd(289, exponent)
    if order == 1:
        return None  # infinity
    return Fraction(1, 16 if order == 17 else 272)


def readings(left_exponent, right_exponent, power):
    left = depth(left_exponent * power)
    right = depth(right_exponent * power)
    total = None if left is None or right is None else 2 * (left + right)
    # Divide the system value by the unit a=b^17. This preserves its valuation.
    system = depth(left_exponent * power - 17)
    return total, system


def passes(left, right, j):
    total, system = readings(left, right, j)
    return (total is not None and total <= Fraction(1, 6)
            and system is not None and system <= Fraction(1, 16) + Fraction(1, 6))


def main():
    assert 10 not in {i*i % 17 for i in range(17)}
    assert 5**2 + 7*2**2 == 53
    assert (21**2 % 53, 23**2 % 53, pow(2, 26, 53)) == (17, 52, 52)
    for q, k, u, v, omega, generator, projected, factors in replay_prime_search():
        print(f'q={q}, k={k}, pi={u}+{v}*omega, omega mod P={omega}')
        print(f'generator={generator}, generator^k mod q={projected}, prime divisors of q-1={factors}')
    assert readings(17, 1, 1) == (Fraction(9,68), None)
    assert readings(34, 1, 1) == (Fraction(9,68), Fraction(1,16))
    assert Fraction(9,68) < Fraction(1,6) < Fraction(1,4)
    for t in range(1,17):
        blocked = [j for j in range(1,17) if not passes(17*t,1,j)]
        assert blocked == [pow(t,-1,17)]
    assert all(passes(1,1,j) for j in range(1,17))
    finite_costs = [cost for x in range(289) for y in range(289)
                    if (cost := readings(x,y,17)[0]) is not None]
    assert len(finite_costs) == 272**2 and min(finite_costs) == Fraction(1,4)
    assert all(cost == Fraction(1,4) for cost in finite_costs)
    print('Same local cost 9/68; marked root has infinite system valuation, squared root has 1/16.')
    print('All sixteen full-order powers pass. At power 17, all 83521 pairs cost 1/4 or infinity.')


if __name__ == '__main__':
    main()
