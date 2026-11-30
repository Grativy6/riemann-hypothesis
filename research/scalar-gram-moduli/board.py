"""Two questions about a scalar Gram matrix over Z/m.  All checks use integer arithmetic."""
from itertools import product
from math import gcd
from collections import Counter
import json

def prime_powers(m):
    factors=[]
    p=2
    while p*p<=m:
        if m%p==0:
            q=1
            while m%p==0:
                q*=p
                m//=p
            factors.append((p,q))
        p+=1
    if m>1:factors.append((m,m))
    return factors

def predict(m,a):
    d=m//gcd(a,m)
    factors=prime_powers(m)
    return (all(d%p==0 for p,_ in factors),
            all(d%q==0 or q in {2,3,4,8} for p,q in factors))

def scalar_answers(m,a):
    preservers=[x for x in range(m) if a*(x*x-1)%m==0]
    units=[x for x in preservers if gcd(x,m)==1]
    return (len(units)==len(preservers),all((x*x-1)%m==0 for x in units))

def rank_two(m,a):
    total=units=unitary_dets=0
    d=m//gcd(a,m)
    for x,y,z,w in product(range(m),repeat=4):
        errors=x*x+z*z-1,x*y+z*w,y*y+w*w-1
        keeps=all(a*t%m==0 for t in errors)
        assert keeps==all(t%d==0 for t in errors)
        if not keeps:continue
        total+=1
        det=x*w-y*z
        assert a*(det*det-1)%m==0
        if gcd(det,m)==1:
            units+=1
            unitary_dets+=int((det*det-1)%m==0)
    assert (total==units,units==unitary_dets)==predict(m,a)
    return dict(matrices_preserving=total,invertible=units,with_unitary_determinant=unitary_dets)

def main():
    distribution=Counter(); tested=0
    for m in range(2,129):
        for a in range(m):
            truth=scalar_answers(m,a)
            assert truth==predict(m,a),(m,a,truth)
            distribution[str(truth)]+=1
            tested+=1
    rows={str(a):rank_two(18,a) for a in [1,2,3,6]}
    # Before and after taking just the determinant of the two Gram matrices.
    J=[3,3]; pulled=[(3*3*3)%18,3]
    assert J!=pulled and J[0]*J[1]%18==pulled[0]*pulled[1]%18==9
    report=dict(moduli=[2,128],scalar_cases=tested,distribution=dict(distribution),
                matrix_cases=18**4*len(rows),matrix_rows_modulo_18=rows,
                lost_by_determinant=dict(initial_diagonal=J,pulled_diagonal=pulled,
                                         common_determinant=9))
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
