"""Enumerate the cubic roots in F17[s]/(s²+7) using coefficient pairs."""
from itertools import product

p = 17
elements = list(product(range(p),repeat=2))


def add(x,y):
    return ((x[0]+y[0])%p,(x[1]+y[1])%p)


def mul(x,y):
    a,b = x
    c,d = y
    return ((a*c-7*b*d)%p,(a*d+b*c)%p)


def cubic(x):
    return add(add(mul(mul(x,x),x),mul((-5,0),x)),(-5,0))


def factors(x):
    return mul(add(x,(3,0)),add(add(mul(x,x),mul((-3,0),x)),(4,0)))


assert all(n*n%p!=(-7)%p for n in range(p))
assert all(cubic(x)==factors(x) for x in elements)
roots={x for x in elements if cubic(x)==(0,0)}
expected={(14,0),(10,9),(10,8)}
assert roots==expected
print("All 289 base residues tested. Cubic roots in the basis 1, sqrt(-7):",sorted(roots))
