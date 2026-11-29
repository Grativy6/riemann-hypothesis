"""Exact residue logarithms and cubic rotations at the two stated rational primes."""

from itertools import product
from math import gcd, isqrt

MOD = 289
DATA = [
    (2869771, 2, 261465, (67903, 387238, 2414630)),
    (12622943, 5, 3124421, (6468336, 7763401, 11014149)),
]
ONE, XI, XI2 = (1,0), (0,1), (288,288)
WEIGHTS = (ONE,XI,XI2)


def plus(x, y):
    return ((x[0]+y[0]) % MOD, (x[1]+y[1]) % MOD)


def scale(n, x):
    return (n*x[0] % MOD, n*x[1] % MOD)


def times(x, y):
    a,b = x
    c,d = y
    return ((a*c-b*d) % MOD, (a*d+b*c-b*d) % MOD)


def read_orbit(row, positive, negative, input_index, *, reverse_second=True):
    result = (0,0)
    for j in range(3):
        left = scale(row[(j+input_index)%3], times(WEIGHTS[j], positive))
        index = (j-input_index)%3 if reverse_second else (j+input_index)%3
        right = scale(row[index], times(WEIGHTS[-j%3], negative))
        result = plus(result, plus(left,right))
    return result


def get_logs(q, g, roots, shift):
    exp = (q-1)//MOD
    h = pow(g, exp, q)
    powers = {pow(h,i,q): i for i in range(MOD)}
    assert len(powers)==MOD and pow(h,MOD,q)==1 and pow(h,17,q)!=1
    return [powers[pow((r+shift)%q,exp,q)] for r in roots]


def main():
    matrices, rows = [], []
    for q,g,w,roots in DATA:
        assert q > 1 and all(q%d for d in range(2,isqrt(q)+1))
        assert len(set(roots))==3
        assert all((r**3-5*r-5)%q == 0 and (3*r*r-5)%q != 0 for r in roots)
        assert (q-1)%MOD == 0 and gcd((q-1)//MOD,17)==1
        a,b,c=roots
        delta=(a-b)*(a-c)*(b-c)%q
        assert delta == (-5*(2*w-1))%q
        assert (a-c)*(a-b)*(c-b)%q != delta
        two=[get_logs(q,g,roots,x) for x in (1,3)]
        rows.append(two)
        mat=[((v[0]-v[2])%MOD,(v[1]-v[2])%MOD) for v in two]
        matrices.append(mat)
        print(q,"Vandermonde",delta,"root-shift logs",two,"unit rows",mat)
    assert matrices==[[(203,273),(181,148)],[(21,154),(249,12)]]
    tested=0
    for table in rows:
        for row in table:
            for pos,neg in [(ONE,(0,0)),(XI,(0,0)),((0,0),ONE),((0,0),XI),((17,5),(34,1))]:
                values=[read_orbit(row,pos,neg,m) for m in range(3)]
                assert all(values[(j+1)%3] == times(XI2,values[j]) for j in range(3))
                z=plus(pos,neg)
                w=plus(times(XI,pos),times(XI2,neg))
                assert values[0]==plus(scale(row[0]-row[2],z),scale(row[1]-row[2],w))
                tested+=1
    row=rows[0][0]
    wrong=read_orbit(row,(0,0),ONE,1,reverse_second=False)
    right=times(XI2,read_orbit(row,(0,0),ONE,0))
    assert wrong!=right
    print("Opposite-index test:",right,"required, same index on both orbits gives",wrong)
    # Solve the two equations independently by adjugate over Z/289.
    (a,b),(c,d)=matrices[1]
    det=(a*d-b*c)%MOD
    assert gcd(det,MOD)==1
    inv=pow(det,-1,MOD)
    m=matrices[0]
    transfer=[[(-inv*(v[0]*m[0][j]+v[1]*m[1][j]))%MOD for j in (0,1)]
              for v in [(d,-b),(-c,a)]]
    assert transfer==[[257,51],[95,254]]
    for z,w in product(range(MOD),repeat=2):
        v,t=((r[0]*z+r[1]*w)%MOD for r in transfer)
        assert all((l[0]*z+l[1]*w+r[0]*v+r[1]*t)%MOD==0 for l,r in zip(*matrices))
    print(tested,"ordered orbit checks in (Z/289)[xi],",MOD**2,"first-coordinate pairs checked.")
    print("Second matrix determinant",det,"transfer",transfer,"mod 17",[[v%17 for v in row] for row in transfer])


if __name__ == "__main__":
    main()
