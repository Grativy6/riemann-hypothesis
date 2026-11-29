"""Recompute the paired local table and test Frobenius selection at two precisions.

The coefficient ring in the finite checks is (Z/289)[T]/(T²+T+1).
All arithmetic uses integers. Two previous public programs supply the signed
local root labels, Newton lifts, residue logs and column reconstruction.
"""
from itertools import product
from math import gcd
from pathlib import Path
import sys

M = 289
P = 17
ZERO, ONE, T = (0,0), (1,0), (0,1)


def add(x,y):
    return ((x[0]+y[0])%M,(x[1]+y[1])%M)


def scale(a,x):
    return (a*x[0]%M,a*x[1]%M)


def multiply(x,y):
    a,b=x
    c,d=y
    return ((a*c-b*d)%M,(a*d+b*c-b*d)%M)


def ring_inverse(x):
    a,b=x
    n=pow((a*a-a*b+b*b)%M,-1,M)
    return (n*(a-b)%M,-n*b%M)


def conjugate(x):
    return ((x[0]-x[1])%M,-x[1]%M)


def linear(a,x,b,y):
    return add(multiply(a,x),multiply(b,y))


def verify_reflections(old,rot):
    cases=0
    for root in (T,multiply(T,T)):
        square=multiply(root,root)
        for x,y in ((ONE,ZERO),(ZERO,ONE),(T,ZERO),(ZERO,T)):
            z,w=rot.coordinates(x,y,root)
            params=[(x,y),rot.unmix(rot.ring_linear(old.TRANSFER[0],z,w),rot.ring_linear(old.TRANSFER[1],z,w),root)]
            for site,(q,roots,generator) in enumerate(zip(old.PRIMES,old.ROOTS,old.GENERATORS)):
                labels=rot.label_lookup(roots)
                def reading(weights,coefs,data):
                    terms=[]
                    for perm,(sign,j) in labels.items():
                        log=old.residue_log(q,generator,data[perm],M)
                        terms.append(scale(log,multiply(rot.tri(weights,sign*j),coefs[0 if sign==1 else 1])))
                    return rot.total(terms)
                for axis in range(3):
                    common=rot.tri(root,-axis)
                    p,m=params[site]
                    flipped=(multiply(common,m),multiply(common,p))
                    for unit_slot in labels:
                        original={v:generator if v==unit_slot else 1 for v in labels}
                        moved={v:original[tuple(v[(axis-i)%3] for i in range(3))] for v in labels}
                        assert reading(root,params[site],moved)==reading(square,flipped,original)
                        cases+=1
    return cases


def paired_matrix(old,rot):
    rows=[old.coefficients(d) for d in old.full_table()[0]]
    assert tuple(rows)==old.EXPECTED[0]
    columns=[]
    for x,y in ((ONE,ZERO),(ZERO,ONE)):
        z,w=rot.coordinates(x,y,T)
        c0,c1=[rot.ring_linear(row,z,w) for row in rows[:2]]
        columns.append(rot.unmix(c0,c1,T))
    (a,c),(b,d)=columns
    assert (a,b,c,d)==((75,15),(68,247),(110,42),(60,274))
    assert d==conjugate(a) and c==conjugate(b)
    assert add(a,d)==(135,0) and add(multiply(a,d),scale(-1,multiply(b,c)))==(105,0)
    eigen=add((105,0),scale(75,T))
    other=conjugate(eigen)
    for val in [eigen,other]:
        vector=(b,add(val,scale(-1,a)))
        assert (linear(a,vector[0],b,vector[1]),linear(c,vector[0],d,vector[1]))==tuple(multiply(val,q) for q in vector)
    assert multiply(b,ring_inverse(b))==multiply(add(eigen,scale(-1,other)),ring_inverse(add(eigen,scale(-1,other))))==ONE
    return (a,b,c,d), (eigen,other)


def prime_slopes():
    # For fixed nonzero d, invertibility is decided modulo 17. Count the full
    # set of residues modulo 289 by the exact number of lifts of each triple.
    cases=0
    for d in range(1,P):
        for n,s in product(range(P),repeat=2):
            u=d-s*n
            assert (u*u+135*u*s+105*s*s)%P
            cases+=P**3
    assert cases==sum(gcd(d,M)==1 for d in range(M))*M*M
    return cases


def full_slopes(matrix,values):
    a,b,c,e=matrix
    for digit,offset in [(1,0),(2,1),(181,179),(54,94)]:
        first,second=[add(v,(-offset,0)) for v in values]
        exceptional=[multiply((-digit,0),ring_inverse(v)) for v in (first,second)]
        counts=[0,0,0]
        for s in product(range(M),repeat=2):
            r1=add((digit,0),multiply(s,first));r2=add((digit,0),multiply(s,second))
            raw=add((digit,0),scale(-offset,s))
            det=add(multiply(add(raw,multiply(s,a)),add(raw,multiply(s,e))),scale(-1,multiply(multiply(s,b),multiply(s,c))))
            assert det==multiply(r1,r2)
            if ZERO in (r1,r2):counts[2]+=1
            elif any(all(v%P==0 for v in t) for t in (r1,r2)):counts[1]+=1
            else:counts[0]+=1
        assert counts==[82943,576,2]
        assert all(s[1]%P for s in exceptional)
        print("d,n",digit,offset,"full slopes",exceptional,"zero only / partial / full",counts)
    return 4*M*M


def distinguished_prime(old,rot):
    """Check the two inertia readings in the original first-site coordinate frame."""
    rows=old.TRANSFER
    determinant=rows[0][0]*rows[1][1]-rows[0][1]*rows[1][0]
    assert determinant%M==32 and (-9*determinant)%M==1
    cases=0
    for root in (T,multiply(T,T)):
        for site,sign,j,axis in product(range(2),(1,-1),range(3),range(3)):
            direct=rot.tri(root,sign*j)
            reflected=scale(-1,multiply(rot.tri(multiply(root,root),sign*j),rot.tri(root,-axis)))
            def read(x,y):
                if site==1:
                    z,w=rot.coordinates(x,y,root)
                    x,y=rot.unmix(rot.ring_linear(rows[0],z,w),rot.ring_linear(rows[1],z,w),root)
                a,b=(x,y) if sign==1 else (y,x)
                return multiply(direct,a),multiply(reflected,b)
            (a,c),(b,e)=read(ONE,ZERO),read(ZERO,ONE)
            det=add(multiply(a,e),scale(-1,multiply(b,c)))
            for digit in range(1,M):
                if gcd(digit,M)!=1:
                    continue
                inv=ring_inverse(scale(digit*digit,det))
                x,y=(17,0),(3,28)
                u,v=(scale(digit,h) for h in read(x,y))
                recovered_x=multiply(inv,scale(digit,add(multiply(e,u),scale(-1,multiply(b,v)))))
                recovered_y=multiply(inv,scale(digit,add(multiply(a,v),scale(-1,multiply(c,u)))))
                assert (recovered_x,recovered_y)==(x,y)
                cases+=1
    assert cases==19584
    return cases


def selector_and_boundary():
    for value in range(M):
        zeros=[n for n in range(M) if (value+n)%M==0]
        assert zeros==[(-value)%M]
    assert all((17*d%M!=0)==(gcd(d,M)==1) for d in range(M))
    higher=17**3
    q=2869771
    assert q%higher==579 and pow(q,17,higher)==1 and q%higher!=1
    for x in range(higher):
        f=lambda v:(q*v+1)%higher
        alt=lambda v:(q*v+290)%higher
        assert f(x+1)==(f(x)+q)%higher and alt(x+1)==(alt(x)+q)%higher
        assert (f(x)-x-1)%M==(alt(x)-x-1)%M==0
    assert f(0)==1 and alt(0)==290 and f(0)!=alt(0)
    print("289 possible generator digits checked against a hidden 17; 83,521 selector shifts; 4,913 points at one higher precision.")


def main(research_root=None):
    research_root=research_root or Path(__file__).resolve().parent.parent
    sys.path.insert(0,str(research_root/'two-probe-selmer'))
    sys.path.insert(0,str(research_root/'principal-uniformisers'))
    import rotation_readings as rot
    import principal_checks as old
    count=verify_reflections(old,rot)
    matrix,values=paired_matrix(old,rot)
    print("Reflected local probe checks:",count,"matched matrix:",matrix,"eigenvalues:",values)
    print("Prime-subring triples accounted for:",prime_slopes())
    print("Full coefficient ring slopes checked:",full_slopes(matrix,values))
    print("Distinguished-prime matrices inverted and tested:",distinguished_prime(old,rot))
    selector_and_boundary()


if __name__=="__main__":
    main(Path(sys.argv[1]) if len(sys.argv)>1 else None)
