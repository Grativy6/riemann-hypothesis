"""Exact ordinary arithmetic for two coefficient maps, including a golden-ratio specialization."""
from itertools import product
from math import comb
import json

# R = Z[sqrt(5)]; B = Z[phi], phi^2 = phi+1. Coordinates are written in the displayed bases.
def mul_r(x,y):
    a,b=x;c,d=y
    return a*c+5*b*d,a*d+b*c
def mul_b(x,y):
    a,b=x;c,d=y
    return a*c+b*d,a*d+b*c+b*d
def embed(x):
    a,b=x
    return a-b,2*b
def to_two(x):
    a,b=x
    return (a+b)%2
field_elements=tuple(product(range(2),repeat=2))
# In F4 the root w satisfies w^2=w+1.
def f4_mul(x,y):
    a,b=mul_b(x,y)
    return a%2,b%2
def f4_add(x,y):
    return tuple((a+b)%2 for a,b in zip(x,y))
def extend(x,w):
    a,b=x
    return f4_add((a%2,0),f4_mul((b%2,0),w))

phi=(0,1); cube=mul_b(mul_b(phi,phi),phi)
assert cube==embed((2,1))==(1,2)
assert all(z[1]%2==0 for z in [embed((a,b)) for a,b in product(range(-3,4),repeat=2)])
# An element with odd phi-coordinate is outside the image of R, since the second coordinate is 2b.
assert phi[1]%2==1
roots=[x for x in field_elements if f4_mul(x,x)==f4_add(x,(1,0))]
assert set(roots)=={(0,1),(1,1)}
assert not any((x*x-x-1)%2==0 for x in (0,1))
assert all(any(f4_mul(x,y)==(1,0) for y in field_elements) for x in field_elements if x!=(0,0))
samples=tuple(product(range(-3,4),repeat=2))
for x,y in product(samples,repeat=2):
    assert embed(mul_r(x,y))==mul_b(embed(x),embed(y))
    assert to_two(mul_r(x,y))==to_two(x)*to_two(y)%2
    for w in roots:
        assert extend(mul_b(x,y),w)==f4_mul(extend(x,w),extend(y,w))
for x in samples:
    for w in roots:assert extend(embed(x),w)==(to_two(x),0)
assert all(f4_mul(f4_mul(w,w),w)==(1,0) for w in roots)
# Over F3 a square evaluated at 1 can only give 0 or 1, ruling out the polynomial -X^2.
assert {i*i%3 for i in range(3)}=={0,1} and (-1)%3==2

# The order at zero is the first nonzero coefficient index.
def multiplicity_at_zero(cs,p):
    coeff=[v%p for v in cs]
    if not any(coeff):return 0
    return next(i for i,v in enumerate(coeff) if v)
tested=0;matches=[]
for p in [2,3,5,7]:
    elements=tuple(product(range(p),repeat=2))
    for source,observer in product((0,1),repeat=2):
        survivors=[a for a in elements if a[source]==0]
        kernel_ok=all(a[observer]==0 for a in survivors)
        witnesses=[]
        for a in survivors:
            # X(X-a) = X^2 - a X. Its first image is the nonzero monic square X^2.
            assert multiplicity_at_zero((0,-a[source],1),p)==2
            if multiplicity_at_zero((0,-a[observer],1),p)%2==1:witnesses.append(a)
            tested+=1
        assert kernel_ok==(not witnesses)==(source==observer)
        matches.append(dict(p=p,first=source,second=observer,compatible=kernel_ok,first_witness=witnesses[:1]))
def monomial_order(m,n,x):
    # Coefficients of (Y+x)^n by increasing degree. The modulus-one ring is trivial.
    return next((d for d in range(n+1) if comb(n,d)*pow(x,n-d,m)%m),0)
rings=[]
for m in range(1,129):
    squares=all(monomial_order(m,2,x)%2==0 for x in range(m))
    cubes=all(monomial_order(m,3,x)%3==0 for x in range(m))
    squarefree=all(m%(d*d)!=0 for d in range(2,m+1) if d*d<=m)
    assert (squares and cubes)==squarefree
    rings.append((m,squares,cubes))
assert rings[3]==(4,True,False) and rings[8]==(9,False,True) and rings[5]==(6,True,True)
assert monomial_order(9,2,3)==1 and monomial_order(4,3,2)==2
print(json.dumps({'embedded_products_checked':len(samples)**2,'quadratics_checked':tested,
                  'phi_cube_in_sqrt5_basis':[2,1],'phi_cube_in_phi_basis':cube,
                  'possible_images_of_phi_in_F4':roots,'possible_images_of_phi_in_F2':[],
                  'minus_X_squared_in_F3':{'at_one':2,'possible_squares':[0,1],'multiplicity_zero':2},
                  'moduli_checked':len(rings),'square_cube_point_tests':2*sum(range(1,129)),
                  'mod_four':{'square_orders':[monomial_order(4,2,x) for x in range(4)],
                              'cube_at_2':monomial_order(4,3,2)},
                  'mod_nine':{'cube_orders':[monomial_order(9,3,x) for x in range(9)],
                              'square_at_3':monomial_order(9,2,3)},
                  'projection_pairs':matches},indent=2))
