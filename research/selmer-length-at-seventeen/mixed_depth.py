"""Integer arithmetic for the two mixed 17-power twists. No external packages."""

from fractions import Fraction
from itertools import product
from math import gcd

P = 17
LEVEL = 289
DATA = ((2869771, 1361, 450, 261465, 2, (67903, 387238, 2414630)),
        (12622943, 1713, 1814, 3124421, 5, (6468336, 7763401, 11014149)))

def prime_divisors(n):
    divisors = []
    k = 2
    while k * k <= n:
        if n % k == 0:
            divisors.append(k)
            while n % k == 0:
                n //= k
        k = 3 if k == 2 else k + 2
    if n > 1:
        divisors.append(n)
    return divisors

def residue_log(q, g, x, level):
    assert (q-1) % level == 0
    step = (q-1)//level
    h, image = pow(g, step, q), pow(x, step, q)
    group, u = {}, 1
    for j in range(level):
        group[u] = j
        u = u*h % q
    assert u == 1 and len(group) == level
    return group[image], h, image

def cross(public_prime, target):
    _, u, v, _, _, _ = public_prime
    q, _, _, w, g, _ = target
    pi, conjugate = (u+v*w) % q, (u+v*(1-w)) % q
    assert pi*conjugate % q == public_prime[0] % q
    residue = conjugate*pow(pi,-1,q) % q
    log, h, reading = residue_log(q,g,residue,LEVEL)
    assert gcd(log,17) == 1
    assert residue_log(q,g,residue,17)[0] == log%17
    assert residue_log(q,g,pow(residue,-1,q),LEVEL)[0] == -log%LEVEL
    return pi, conjugate, residue, h, reading, log

def matrix(q,g,roots):
    out=[]
    for t in (1,3):
        logs = [residue_log(q,g,r+t,LEVEL)[0] for r in roots]
        out.append(((logs[0]-logs[2])%LEVEL,(logs[1]-logs[2])%LEVEL))
        print("prime",q,"shift",t,"logs",logs,"row",out[-1])
    return out

def transfer(m,n):
    (a,b),(c,d)=n
    inv = pow(a*d-b*c,-1,LEVEL)
    adj = ((d,-b),(-c,a))
    return tuple(tuple(-inv*sum(adj[i][k]*m[k][j] for k in range(2))%LEVEL
                       for j in range(2)) for i in range(2))

def read(x,y,j):
    """Exponents of a fixed primitive 289th root, with a=b^17 as the marked root."""
    first,second = x*j%LEVEL,y*j%LEVEL
    def depth(v):
        order = LEVEL//gcd(v,LEVEL)
        return None if order == 1 else Fraction(1,order-order//P)
    dx,dy = depth(first),depth(second)
    local = None if dx is None or dy is None else 2*(dx+dy)
    system = depth(first-P)
    if first == second == 0:
        selmer = Fraction(4)
    else:
        nonzero = [v for v in (dx,dy) if v is not None]
        assert dx != dy
        selmer = 2*min(nonzero)
    passed = local is not None and local<=Fraction(1,6) and system is not None and system<=Fraction(1,16)+Fraction(1,6) and selmer<=Fraction(1,6)
    return local,system,selmer,passed

def main():
    for q,u,v,w,g,roots in DATA:
        assert prime_divisors(q)==[q] and (q-1)%LEVEL==0 and (q-1)%(17*LEVEL)!=0
        assert all(pow(g,(q-1)//d,q)!=1 for d in prime_divisors(q-1))
        assert u*u+u*v+2*v*v==q and (-u*pow(v,-1,q))%q == w
        assert len(set(roots))==3 and all((r**3-5*r-5)%q==0 for r in roots)
    cross12,cross21=cross(DATA[0],DATA[1]),cross(DATA[1],DATA[0])
    assert (cross12[-1],cross21[-1])==(235,108)
    print("Frobenius at first, measured at second",cross12)
    print("Frobenius at second, measured at first",cross21)
    m,n=[matrix(q,g,roots) for q,_,_,_,g,roots in DATA]
    graph=transfer(m,n)
    assert graph==((257,51),(95,254))
    print("two unit equations lift to modulus 289; transfer",graph)
    for z,w in product(range(LEVEL),repeat=2):
        v=(graph[0][0]*z+graph[0][1]*w)%LEVEL
        t=(graph[1][0]*z+graph[1][1]*w)%LEVEL
        assert all((l[0]*z + l[1]*w + r[0]*v + r[1]*t)%LEVEL==0 for l,r in zip(m,n))
    for j in range(1,290):
        for x,y in ((34,1),(1,34)):
            loc,sys,sel,passed=read(x,y,j)
            assert sel == (Fraction(4) if j==289 else Fraction(1,8) if j%17==0 else Fraction(1,136))
            assert passed == (j%17!=0 and (x!=34 or j%17!=9))
    # A first layer can fail to stop if inertia also moves there. In the dual numbers mod 17,
    # (1+t)^j = 1+j*t and its additive cocycle is j+binomial(j,2)*t for all j modulo 17.
    for i,j in product(range(17),repeat=2):
        z=(i+j)%17
        assert (i*(i-1)//2+j*(j-1)//2+i*j-z*(z-1)//2)%17==0
    print("mixed and reversed through 289 powers; first, ninth, seventeenth, trivial:")
    for j in [1,9,17,289]:
        print(j, read(34,1,j),read(1,34,j))

if __name__=="__main__":
    main()
