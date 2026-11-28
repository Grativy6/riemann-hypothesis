"""Recover the local Frobenius rows from principal elements of the cubic field."""
from itertools import product
from math import comb, gcd
from mixed_depth import DATA, residue_log, cross

GENERATORS = (((51,-34,26),(-276,-126,59),(164,-102,11)),
              ((-283,-4,111),(247,115,23),(-272,-88,1)))

def norm(a,b,c):
    u=a+5*c
    return a*(u*u-5*b*(b+c))-5*c*(b*u-5*c*(b+c))+5*b*(b*b-u*c)

def lift_root(x,q):
    t=-((x**3-5*x-5)//q)*pow(3*x*x-5,-1,q)%q
    y=x+q*t
    assert y%q==x and (y**3-5*y-5)%(q*q)==0
    return y

def global_unit_row(index, logs):
    a,b=(logs[0]-logs[2])%17,(logs[1]-logs[2])%17
    return (a,b) if index==0 else ((2*a+10*b)%17,-b%17)

def frobenius(index):
    q=DATA[index][0]
    rows,all_logs=[],[]
    for j,(a,b,c) in enumerate(GENERATORS[index]):
        assert abs(norm(a,b,c))==q
        row=[0,0]
        unit_logs=[]
        for k,(ell,_,_,_,g,roots) in enumerate(DATA):
            logs=[]
            for h,x in enumerate(roots):
                r=lift_root(x,ell)
                val=a+b*r+c*r*r
                if val%ell==0:
                    assert (k,h)==(index,j) and val%(ell*ell)!=0
                    val//=ell
                else:
                    assert (k,h)!=(index,j)
                logs.append(residue_log(ell,g,val%ell,17)[0])
            unit_logs.append(logs)
            entry=global_unit_row(k,logs)
            row=[(a-b)%17 for a,b in zip(row,entry)]
        rows.append(row)
        all_logs.append(unit_logs)
    # The third conjugate gives -(Z+W), independently of the choice of generators.
    assert all(sum(row[j] for row in rows)%17==0 for j in range(2))
    return rows[:2],all_logs

def check_directions():
    F, own = [], []
    for i,(q,u,v,w,g,_) in enumerate(DATA):
        M,logs=frobenius(i)
        F.append(M)
        own.append(residue_log(q,g,(u+v*(1-w))**2%q,17)[0])
        print(q,'unit logs for the three principal elements',logs,'Frobenius rows',M)
    assert F==[[[15,6],[2,1]],[[3,2],[13,3]]] and own==[9,9]
    assert cross(DATA[0],DATA[1])[-1]%17==14 and cross(DATA[1],DATA[0])[-1]%17==6
    for i,j in product(range(17),repeat=2):
        scalar=(9*i+14*j)%17
        det=((scalar-15*i)*(scalar-i)-12*i*i)%17
        quadratic=(8*i*i+11*i*j+9*j*j)%17
        assert det==quadratic and (det==0)==(i==j==0)
    assert 6 not in {x*x%17 for x in range(17)}
    print('No nonzero pair of prime-field exponents has zero determinant.')

def extension_directions():
    # F_289 = F_17[t]/(t^2+t+1); normalize projective slopes to (1,z) and (0,1).
    def add(x,y):return ((x[0]+y[0])%17,(x[1]+y[1])%17)
    def scale(c,x):return (c*x[0]%17,c*x[1]%17)
    def mul(x,y):
        a,b=x;c,d=y
        return ((a*c-b*d)%17,(a*d+b*c-b*d)%17)
    def form(coeff,i,j):
        return add(add(scale(coeff[0],mul(i,i)),scale(coeff[1],mul(i,j))),scale(coeff[2],mul(j,j)))
    zero=(0,0);one=(1,0)
    alone=[];both=[]
    slopes=[(one,j) for j in product(range(17),repeat=2)]+[(zero,one)]
    for i,j in slopes:
        left=form((8,11,9),i,j);right=form((13,5,8),i,j)
        assert add(scale(8,right),scale(-13,left))==scale(-1,mul(j,add(i,scale(2,j))))
        if left==zero:alone.append((i,j))
        if left==right==zero:both.append((i,j))
    assert len(slopes)==290 and len(alone)==2 and not both
    print('Extension-field directions missed by first prime',alone,'missed by both',both)
    print('Residue cardinalities modulo 17^3', [q%(17**3) for q,*_ in DATA])

def check_polynomial():
    # pi=zeta_289-1. Through degree 34 the coefficient ring is k[pi]/pi^35.
    # Pack coefficients into nonoverlapping 20-bit slots. Multiplying the integers gives
    # the polynomial convolution exactly, since 35*16^2*(8+11+9) < 2^20.
    width=20
    assert 35*16**2*28<1<<width
    mask=(1<<width)-1
    poly=[sum((comb(i,k)%17)<<(width*k) for k in range(1,min(i,34)+1)) for i in range(289)]
    counts={2:0,34:0}
    for i,j in product(range(289),repeat=2):
        if i==j==0:continue
        a,b=poly[i],poly[j]
        value=8*a*a+11*a*b+9*b*b
        first=next(k for k in range(35) if ((value>>(width*k))&mask)%17)
        assert first==(34 if i%17==j%17==0 else 2)
        counts[first]+=1
    assert counts=={2:83232,34:288}
    print('Independent truncated-polynomial evaluations',counts,'plus the origin at valuation four.')

if __name__=='__main__':
    check_directions()
    extension_directions()
    check_polynomial()
