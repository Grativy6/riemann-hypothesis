"""Exact checks for the cubic line in the two-prime example. Standard library only."""

from fractions import Fraction
from math import gcd, isqrt

def prime_factors(n):
    factors = []
    candidate = 2
    while candidate*candidate <= n:
        if n % candidate == 0:
            factors.append(candidate)
            while n % candidate == 0:
                n //= candidate
        candidate = 3 if candidate == 2 else candidate+2
    if n > 1:
        factors.append(n)
    return factors

def poly_trim(poly, p):
    out = [x % p for x in poly]
    while out and out[-1] == 0:
        out.pop()
    return out

def poly_remainder(a, b, p):
    a, b = poly_trim(a,p), poly_trim(b,p)
    inverse = pow(b[-1],-1,p)
    while len(a) >= len(b):
        scale = a[-1]*inverse % p
        shift = len(a)-len(b)
        for i,coefficient in enumerate(b):
            a[i+shift] -= scale*coefficient
        a = poly_trim(a,p)
    return a

def fixed_roots(q):
    # Compute X^q mod f and gcd(X^q-X,f), with f=X^3-5X-5.
    def multiply(x,y):
        coeff = [0]*5
        for i,xi in enumerate(x):
            for j,yj in enumerate(y):
                coeff[i+j] += xi*yj
        for i in (4,3):
            coeff[i-2] += 5*coeff[i]
            coeff[i-3] += 5*coeff[i]
        return tuple(c % q for c in coeff[:3])
    power,base,value = q,(0,1,0),(1,0,0)
    while power:
        if power % 2:
            value = multiply(value,base)
        power //= 2
        base = multiply(base,base)
    u,v,w = value
    a,b = [-5,-5,0,1],poly_trim([u,v-1,w],q)
    while b:
        a,b=b,poly_remainder(a,b,q)
    return value,len(a)-1

def norm_generator(q):
    # omega=(1+sqrt(-7))/2, with omega^2-omega+2=0.
    for v in range(1,isqrt(4*q//7)+1):
        s=4*q-7*v*v
        r=isqrt(s)
        if r*r == s and (r-v) % 2 == 0:
            return (r-v)//2,v
    raise ValueError(q)

def arithmetic_row(q):
    assert prime_factors(q)==[q] and q % 7 in (1,2,4)
    assert (q-1) % 289 == 0
    k=(q-1)//289
    assert pow(17,k,q)==1 and k % 17 != 0
    u,v=norm_generator(q)
    assert u*u+u*v+2*v*v == q and gcd(v,q)==1
    omega=-u*pow(v,-1,q) % q
    assert (omega*omega-omega+2) % q == 0 and (2*omega-1)%q != 0
    divisors=prime_factors(q-1)
    generator=next(g for g in range(2,q) if all(pow(g,(q-1)//r,q)!=1 for r in divisors))
    projected=pow(generator,k,q)
    assert pow(projected,289,q)==1 and pow(projected,17,q)!=1
    remainder,roots=fixed_roots(q)
    return {'q':q,'k':k,'norm_coefficients':(u,v),'omega':omega,'generator':generator,
            'generator_to_k':projected,'q_minus_one_factors':divisors,
            'frobenius_remainder':remainder,'fixed_roots':roots}

def replacement_primes():
    found=[]
    for k in range(2,75671,2):
        q=289*k+1
        if q%7 not in (1,2,4) or pow(17,k,q)!=1 or prime_factors(q)!=[q]:
            continue
        _,roots=fixed_roots(q)
        if roots==0:
            found.append(q)
    assert found == [13387637,21868631]
    return found

def class_number_bound():
    # The tame discriminant exponents are 6*(1-1/3) and 6*(1-1/2).
    discr=5**4*7**3
    assert discr==214375 and discr==175**2*7
    # pi > 3. Square the positive rational comparison to keep all arithmetic exact.
    assert (64*5*175)**2 * 7 < (17*27*324)**2
    primes=[p for p in range(2,17) if prime_factors(p)==[p]]
    assert primes==[2,3,5,7,11,13]
    assert all((i**3-5*i-5)%2 for i in range(2))
    assert all((i**3-5*i-5)%11 for i in range(11))
    assert all((-7)%p not in {i*i%p for i in range(p)} for p in [3,5,13,17])
    # Norms below 17 are 1 or prime ideals: all available prime ideal norms are at least 7.
    return 1+3+2+3

def split_unit_rows(q, generator, roots):
    """Project residues of the norm-one unit r+1 and the 17-unit r+3."""
    assert len(set(roots)) == 3 and all((r**3-5*r-5) % q == 0 for r in roots)
    exp = (q-1)//17
    h = pow(generator, exp, q)
    logs = {pow(h, i, q): i for i in range(17)}
    assert len(logs) == 17 and pow(h, 17, q) == 1
    def read(shift):
        line = [logs[pow(r+shift, exp, q)] for r in roots]
        return line, [(line[0]-line[2])%17, (line[1]-line[2])%17]
    unit, (a,b) = read(1)
    prime, (c,d) = read(3)
    return {'roots': roots, 'generator_order_17': h, 'unit_logs': unit, 'prime_logs': prime,
            'matrix': [[a,b],[c,d]], 'area': (a*d-b*c)%17}

def check_unit_equations():
    rows = [split_unit_rows(2869771,2,[67903,387238,2414630]),
            split_unit_rows(12622943,5,[6468336,7763401,11014149])]
    assert [r['area'] for r in rows] == [11,3]
    assert [r['matrix'] for r in rows] == [[[16,1],[11,12]],[[4,1],[11,12]]]
    from itertools import product
    for z,w,v,t in product(range(17), repeat=4):
        satisfies = (16*z+w+4*v+t)%17 == 0 and (11*z+12*w+11*v+12*t)%17 == 0
        graph = v == 2*z%17 and t == (10*z-w)%17
        assert satisfies == graph
    for row in rows:
        print(row)
    print('Over characteristic 17 the two-prime readings satisfy Z2=2*Z1, W2=10*Z1-W1.')

def main():
    assert class_number_bound()==9
    print('Minkowski bound < 17; at most 9 ideal classes, hence no unramified cyclic 17 quotient.')
    for q in [2869771,12622943,*replacement_primes()]:
        row=arithmetic_row(q)
        print(row)
        assert row['fixed_roots'] == (3 if q in (2869771,12622943) else 0)
    assert Fraction(2)*(Fraction(1,16)+Fraction(1,272))==Fraction(9,68)<Fraction(1,6)
    assert Fraction(4,16)>Fraction(1,6)
    check_unit_equations()
    print('At the old four places the relative Frobenius is trivial; at the replacements it has order 3.')

if __name__=='__main__':
    main()
