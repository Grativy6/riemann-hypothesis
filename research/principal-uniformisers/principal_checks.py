"""Independent integer replay of the six local principal-element readings."""

from itertools import permutations, product
from math import gcd, isqrt, prod

PRIMES = (2869771,12622943)
ROOTS = ((67903,387238,2414630),(6468336,7763401,11014149))
GENERATORS = (2,5)
POLYS = (
    ((51,-34,26),(-276,-126,59),(164,-102,11)),
    ((-283,-4,111),(247,115,23),(-272,-88,1)),
)
TRANSFER = ((257,51),(95,254))
EXPECTED = (((185,57),(206,239),(187,282)),((173,53),(81,105),(35,131)))
OLD = (((15,6),(2,1),(0,10)),((3,2),(13,3),(1,12)))


def newton(q,r):
    """One Newton step in Z/(q²), with no integer division by q."""
    m = q*q
    x = (r - (r**3-5*r-5)*pow(3*r*r-5,-1,m))%m
    assert (x-r)%q == 0 and (x**3-5*x-5)%m == 0
    return x


def residue_log(q, g, y, m):
    """Compute the complete finite exponent table in the target subgroup."""
    assert (q-1)%m == 0 and y%q
    h=pow(g,(q-1)//m,q)
    digits={pow(h,j,q):j for j in range(m)}
    assert len(digits)==m and pow(h,m,q)==1
    return digits[pow(y,(q-1)//m,q)]


def cubic_product(left,right):
    coeff=[0]*5
    for i,a in enumerate(left):
        for j,b in enumerate(right):
            coeff[i+j]+=a*b
    for j in (4,3):
        coeff[j-2]+=5*coeff[j]
        coeff[j-3]+=5*coeff[j]
    return tuple(coeff[:3])


def norm_check(v):
    basis=((1,0,0),(0,1,0),(0,0,1))
    cols=[cubic_product(v,x) for x in basis]
    matrix=list(zip(*cols))
    n=sum((-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
          *prod(matrix[i][p[i]] for i in range(3)) for p in permutations(range(3)))
    a,b,c=v
    d=a+5*c
    adj=(d*d-5*b*(b+c),5*c*(b+c)-b*d,b*b-c*d)
    assert cubic_product(v,adj)==(n,0,0)
    return n


def evaluate(v,x):
    a,b,c=v
    return a+x*(b+c*x)


def full_table():
    out=[]
    for s,polys in enumerate(POLYS):
        site=[]
        for h,v in enumerate(polys):
            assert abs(norm_check(v))==PRIMES[s]
            lines=[]
            for t,(q,rs,g) in enumerate(zip(PRIMES,ROOTS,GENERATORS)):
                row=[]
                for j,r in enumerate(rs):
                    x=newton(q,r)
                    y=evaluate(v,x)
                    marked=(s,h)==(t,j)
                    assert (y%q==0)==marked and y%(q*q)!=0
                    # Exactly one division is earned at the marked component.
                    unit=(y//q if marked else y)%q
                    digit=residue_log(q,g,unit,289)
                    assert digit%17 == residue_log(q,g,unit,17)
                    row.append(digit)
                lines.append(row)
            site.append(lines)
        out.append(site)
    return out


def coefficients(lines):
    a,b,c=lines[0]
    d,e,f=lines[1]
    return tuple((-(a-c if j==0 else b-c) - (d-f)*TRANSFER[0][j]
                  - (e-f)*TRANSFER[1][j])%289 for j in range(2))


def main():
    assert all(all(q%d for d in range(2,isqrt(q)+1)) for q in PRIMES)
    table=full_table()
    for s,site in enumerate(table):
        for h,lines in enumerate(site):
            row=coefficients(lines)
            assert row==EXPECTED[s][h]
            assert tuple(v%17 for v in row)==OLD[s][h]
            print(f"prime {s+1}, root {h}: logs {lines}, marked Artin {row}, arithmetic inverse "
                  f"{tuple(-v%289 for v in row)}")
        assert all(sum(row[j] for row in EXPECTED[s])%289==0 for j in range(2))
    q,g,r=PRIMES[0],GENERATORS[0],ROOTS[0][0]
    x=newton(q,r)
    v=POLYS[0][0]
    short=evaluate(v,r)//q%q
    true=evaluate(v,x)//q%q
    carry=((x-r)//q)*(v[1]+2*v[2]*r)%q
    assert (short,true,carry)==(41773,1228121,1186348) and (short+carry)%q==true
    wrong=[row.copy() for row in table[0][0]]
    wrong[0][0]=residue_log(q,g,short,289)
    assert wrong[0][0]==43 and table[0][0][0][0]==96 and coefficients(wrong)==(238,57)
    print("First-digit control: local logs 43 and 96, marked rows (238,57) and (185,57).")
    # Check the arithmetic sign simultaneously for every first-coordinate input over Z/289.
    for z,w in product(range(289),repeat=2):
        for s,site in enumerate(EXPECTED):
            add=sum(a*z+b*w for a,b in site)
            assert add%289==0
    print("36 unit digits and all six norm identities checked. Both column sums vanish "
          "for each of the 83,521 first-coordinate inputs.")


if __name__ == "__main__":
    main()
