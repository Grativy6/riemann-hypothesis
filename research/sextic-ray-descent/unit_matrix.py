"""Compute the power-residue tests on five explicit S-units using ordinary integers."""

from itertools import permutations
from math import prod

Q = 137
ELL = 17


def determinant(matrix):
    total = 0
    for p in permutations(range(len(matrix))):
        inversions = sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p)))
        total += (-1)**inversions * prod(row[col] for row, col in zip(matrix, p))
    return total


def main():
    assert all(Q % d for d in range(2, 12)) and all(ELL % d for d in (2, 3, 4))
    roots = [r for r in range(Q) if (r**3 - 5*r - 5) % Q == 0]
    assert roots == [78, 88, 108]
    generator = pow(2, (Q - 1)//ELL, Q)
    log = {pow(generator, j, Q): j for j in range(ELL)}
    assert generator == 119 and len(log) == 17 and pow(generator, ELL, Q) == 1

    def read(x):
        return log[pow(x, (Q - 1)//ELL, Q)]

    matrix = [[read(a+1), read(b+1), read(a+3), read(b+3), read(c+3)]
              for a,b,c in permutations(roots)]
    first = matrix[:5]
    det = determinant(first)
    assert det == -77500 and det % 17 == 3
    inv = [[((-1)**(i+j) * determinant([[row[k] for k in range(5) if k != i]
                                        for index, row in enumerate(first) if index != j])
            * pow(det, -1, ELL)) % ELL for j in range(5)] for i in range(5)]
    for i in range(5):
        for j in range(5):
            assert sum(inv[i][k]*first[k][j] for k in range(5)) % ELL == int(i == j)
    print("roots modulo 137:", *roots)
    print("generator of order 17:", generator)
    for ordering,row in zip(permutations(roots),matrix):
        print("root order",ordering,"gives",row)
    print("first five rows: determinant",det,"=",det%17,"modulo 17")
    print("inverse modulo 17:",inv)
    print("All 25 entries of the product of the inverse and the matrix agree with the identity.")
    return first, inv


if __name__ == "__main__":
    main()
