"""An integral discriminant bound and three small principal generators for the splitting field."""

from fractions import Fraction as F
from math import factorial

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))

def scale(a,x):
    return tuple(a*t for t in x)

def mul(x,y):
    # Basis r^i omega^j, in the order 1,r,r²,omega,omega*r,omega*r².
    a=[[F(0)]*5 for _ in range(3)]
    for i,u in enumerate(x):
        for j,v in enumerate(y):
            a[i//3+j//3][i%3+j%3]+=u*v
    for i in range(5):
        a[0][i]-=2*a[2][i]
        a[1][i]+=a[2][i]
    for row in a[:2]:
        for k in (4,3):
            row[k-2]+=5*row[k]
            row[k-3]+=5*row[k]
    return tuple(a[j][i] for j in range(2) for i in range(3))

def power(x,n):
    value=ONE
    for _ in range(n):value=mul(value,x)
    return value

def determinant(entries):
    a=[list(map(F,row)) for row in entries]
    det=F(1)
    for col in range(len(a)):
        pivot=next((i for i in range(col,len(a)) if a[i][col]),None)
        if pivot is None:return F(0)
        if pivot!=col:
            a[pivot],a[col]=a[col],a[pivot]
            det=-det
        x=a[col][col]
        det*=x
        for j in range(col,len(a)):a[col][j]/=x
        for i in range(col+1,len(a)):
            g=a[i][col]
            for j in range(col,len(a)):a[i][j]-=g*a[col][j]
    return det

STD=[tuple(F(i==j) for i in range(6)) for j in range(6)]
ONE,R,RSQ,OMEGA,OR,ORSQ=STD
ZERO=scale(0,ONE)
def trace(x):return sum(mul(x,v)[i] for i,v in enumerate(STD))
def norm(x):return determinant([mul(x,v) for v in STD])
def gram(basis):return [[trace(mul(x,y)) for y in basis] for x in basis]
def main():
    sqrt_minus_seven=add(scale(2,OMEGA),scale(-1,ONE))
    inverse_numerator=add(add(scale(4,RSQ),scale(-6,R)),scale(-11,ONE))
    eta=scale(F(1,7),mul(sqrt_minus_seven,inverse_numerator))
    assert mul(eta,add(scale(2,R),scale(3,ONE)))==sqrt_minus_seven
    sextic=add(add(power(eta,6),scale(-11,power(eta,4))),add(scale(67,power(eta,2)),scale(7,ONE)))
    assert sextic==ZERO
    assert mul(R,add(ONE,scale(-1,power(eta,2))))==add(scale(3,ONE),power(eta,2))
    assert scale(16,R)==add(add(power(eta,4),scale(-10,power(eta,2))),scale(41,ONE))
    basis=STD[:5]+[add(eta,scale(-1,ORSQ))]
    G=gram(basis)
    assert all(t.denominator==1 for row in G for t in row)
    assert determinant(gram(STD))==-10504375 and determinant(basis)==F(1,7)
    assert determinant(G)==-214375
    assert [norm(x) for x in [OMEGA,add(R,scale(2,ONE)),eta]]==[8,9,7]
    # pi>3 suffices for the strict Minkowski bound. Squaring avoids a numerical square root.
    assert (F(4,3)**3*F(factorial(6),6**6))**2*214375<17**2
    for p in [2,11]:
        assert all((x**3-5*x-5)%p for x in range(p))
    for p in [3,5,13]:
        assert all((x*x+7)%p for x in range(p))
    print('Six integral vectors, indexed 1,r,r²,omega,omega*r,eta-omega*r²')
    for row in G:print(' '.join(f'{int(x):5}' for x in row))
    print('absolute discriminant bound',abs(determinant(G)),'norms of omega, r+2, eta',8,9,7)
    print('Minkowski representative norm <17; every prime ideal that can occur is principal.')
if __name__=='__main__': main()
