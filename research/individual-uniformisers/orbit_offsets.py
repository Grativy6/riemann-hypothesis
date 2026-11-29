"""Independent finite checks for splitting the two orbit contributions.

All coefficients are pairs (a,b) denoting a + b*xi in (Z/289)[xi]/(xi^2+xi+1).
The previous public chapter supplies the integer inputs, Newton lifts and residue logs.
"""

from pathlib import Path
import sys

MOD = 289
ZERO, ONE, XI = (0,0), (1,0), (0,1)
WEIGHT = (ONE,XI,(288,288))
BASE = ((1361,450,261465),(1713,1814,3124421))


def add(x,y):
    return ((x[0]+y[0])%MOD,(x[1]+y[1])%MOD)


def scale(a,x):
    return (a*x[0]%MOD,a*x[1]%MOD)


def mult(x,y):
    a,b=x;c,d=y
    return ((a*c-b*d)%MOD,(a*d+b*c-b*d)%MOD)


def sum_values(values):
    result=ZERO
    for v in values: result=add(result,v)
    return result


def linear(coeff,z,w):
    return add(scale(coeff[0],z),scale(coeff[1],w))


def unmix(z,w):
    """Invert (p,m) -> (p+m, xi*p+xi^2*m)."""
    inv=scale(96,add(WEIGHT[2],scale(-1,XI)))
    m=mult(inv,add(w,scale(-1,mult(XI,z))))
    p=add(z,scale(-1,m))
    assert add(p,m)==z and add(mult(XI,p),mult(WEIGHT[2],m))==w
    return p,m


def solve(z,w,matrices,transfer):
    # t are the two chosen local coefficients, evaluated at both primes.
    t=[unmix(z,w),unmix(linear(transfer[0],z,w),linear(transfer[1],z,w))]
    uniformisers=[]
    for M in matrices:
        c=[linear(row,z,w) for row in M]
        assert sum_values(c)==ZERO
        p,m=unmix(c[0],c[1])
        slots=([mult(WEIGHT[j],p) for j in range(3)],[mult(WEIGHT[-j%3],m) for j in range(3)])
        assert all(add(slots[0][j],slots[1][j])==c[j] for j in range(3))
        uniformisers.append(slots)
    return t,uniformisers


def main(source_dir=None):
    if source_dir is None:
        source_dir=Path(__file__).resolve().parent.parent/'principal-uniformisers'
    sys.path.insert(0,str(source_dir))
    import principal_checks as old
    digits=old.full_table()
    matrices=[[old.coefficients(rows) for rows in branch] for branch in digits]
    assert tuple(map(tuple,matrices))==old.EXPECTED
    retained=0; extra=0
    params=[(ONE,ZERO),(XI,ZERO),(ZERO,ONE),(ZERO,XI)]
    for z,w in params:
        t,actual=solve(z,w,matrices,old.TRANSFER)
        for s,polys in enumerate(old.POLYS):
            for h,poly in enumerate(polys):
                for r in range(3):
                    normalized=ZERO
                    for l,(q,g,roots) in enumerate(zip(old.PRIMES,old.GENERATORS,old.ROOTS)):
                        for sign in (1,-1):
                            weight0=t[l][0 if sign==1 else 1]
                            for j in range(3):
                                index=(j+sign*r)%3
                                lifted=old.newton(q,roots[index])
                                y=old.evaluate(poly,lifted)
                                hit=(s,h)==(l,index)
                                assert (y%q==0)==hit
                                unit=(y//q if hit else y)%q
                                digit=old.residue_log(q,g,unit,MOD)
                                angular=mult(WEIGHT[sign*j%3],weight0)
                                normalized=add(normalized,scale(digit,angular))
                    paired=add(actual[s][0][(h-r)%3],actual[s][1][(h+r)%3])
                    assert add(paired,normalized)==ZERO
                    retained+=1
            # The quadratic prime generator gives a distinct relation on the positive orbit.
            a,b,_=BASE[s]
            assert a*a+a*b+2*b*b==old.PRIMES[s]
            normalized=ZERO
            for l,(q,g,rs) in enumerate(zip(old.PRIMES,old.GENERATORS,old.ROOTS)):
                pvals=[];mvals=[]
                for sign in (1,-1):
                    for j in range(3):
                        x,y,v=[rs[(j+sign*i)%3] for i in range(3)]
                        D=(x-y)*(x-v)*(y-v)%q
                        omega=(5-D)*pow(10,-1,q)%q
                        assert omega==(BASE[l][2] if sign==1 else 1-BASE[l][2])%q
                        pi,bar=(a+b*omega)%q,(a+b*(1-omega))%q
                        assert pi*bar%q==old.PRIMES[s]%q
                        hit=(s==l and sign==1)
                        assert (pi==0)==hit
                        unit=pow(bar,-1,q) if hit else pi
                        digit=old.residue_log(q,g,unit,MOD)
                        (pvals if sign==1 else mvals).append(digit)
                        normalized=add(normalized,scale(digit,mult(WEIGHT[sign*j%3],t[l][0 if sign==1 else 1])))
                assert len(set(pvals))==len(set(mvals))==1
            assert normalized==ZERO
            assert sum_values(actual[s][0])==ZERO
            extra+=1

    for j,(z,w) in enumerate([(ONE,ZERO),(ZERO,ONE)]):
        _,actual=solve(z,w,matrices,old.TRANSFER)
        print("Z,W",z,w,"first slots",[(orbit[0][0],orbit[1][0]) for orbit in actual])
        for p,m in actual:
            shifted_p=[add(x,ONE) for x in p]
            shifted_m=[add(x,scale(-1,ONE)) for x in m]
            assert all(add(shifted_p[a],shifted_m[b])==add(p[a],m[b]) for a in range(3) for b in range(3))
            assert sum_values(shifted_p)==(3,0) and sum_values(p)==ZERO
    assert (3*1)%3==0 and 1%3!=0
    print(retained,"direct rotated-principal equations and",extra,"quadratic principal equations.")
    print("A +1/-1 shift preserves all nine pairs and changes the positive sum by 3 modulo 289.")


if __name__=="__main__":
    main(Path(sys.argv[1]) if len(sys.argv)>1 else None)
