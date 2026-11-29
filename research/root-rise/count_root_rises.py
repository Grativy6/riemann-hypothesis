"""Audit the sharp rise with exact rationals and an explicit two-letter Frobenius cycle."""
from fractions import Fraction as F
from itertools import product
import json

# F_25 = F_5[u]/(u^2-2). Four nonzero squares in the table give residues 1 and 4.
assert 2 not in {x*x%5 for x in range(5)}
field=tuple(product(range(5),repeat=2)); zero=(0,0); unit=(1,0)
def mul(x,y):
    return ((x[0]*y[0]+2*x[1]*y[1])%5,(x[0]*y[1]+x[1]*y[0])%5)
def add(x,y):return ((x[0]+y[0])%5,(x[1]+y[1])%5)
def power(x,n):
    v=unit
    for _ in range(n):v=mul(v,x)
    return v
def frob(x):return (x[0],-x[1]%5)
assert all(frob(x)==power(x,5) and frob(frob(x))==x for x in field)
assert all(any(mul(x,y)==unit for y in field) for x in field if x!=zero)
assert all(frob(mul(x,y))==mul(frob(x),frob(y)) and frob(add(x,y))==add(frob(x),frob(y))
           for x,y in product(field,repeat=2))
# W=R=F_25 is a field, hence local with residue field itself. The marked square root of 5 is 0.
assert mul(zero,zero)==(5%5,0)
assert all((s%2==0)!=((s+1)%2==0) for s in range(2))
def letter(a,b,s):return (b if s%2==0 else a,s)
def weight(p,N,i,a,b,x):
    row,s=x; q=p**N
    positive=p**(1+(s-1-i)%N) if x==letter(a,b,s) else 0
    negative=p**((s-i)%N) if x==letter(b,a,s) else 0
    return F(positive-negative,q-1)
def rise(p,N,i,s,a,b):
    return weight(p,N,i,a,b,letter(a,b,s))-weight(p,N,i,a,b,letter(b,a,s))
tested=0
for P,N in product([5,7,8,9,11,17,25],[2,4,6,8,10]):
    q=P**N
    for i,s,a,b in product(range(N),range(N),range(3),range(3)):
        t=(s-i)%N; actual=rise(P,N,i,s,a,b)
        formula=0 if a==b else F(q+1,q-1) if t==0 else F(2*P**t,q-1)
        assert actual==formula and 0<=actual<=F(q+1,q-1)<=F(13,12)
        assert F(1,2)<=1-F(6,13)*actual<=1
        tested+=1
wrap=rise(5,2,0,0,0,1); other=rise(5,2,0,1,0,1)
coincident_weight=weight(5,2,0,0,0,letter(0,0,0))
assert (wrap,other,coincident_weight)==(F(13,12),F(5,12),1)
assert rise(5,2,0,0,0,0)==0
assert 1-F(6,13)*wrap==F(1,2) and 1-F(1,2)*wrap==F(11,24)
print(json.dumps({'scope':'Exact numerical projections at the listed P,N and an explicit admissible F25 cycle',
                  'numeric_inputs':tested,'field_elements':len(field),'squares_mod_five':[0,1,4],
                  'marked_rise_distinct':str(wrap),'other_letter_rise':str(other),
                  'both_diagonal_readings':str(coincident_weight),'difference_at_diagonal':'0',
                  'threshold_local_slope':'6/13','slope_one_half_gives':'11/24'},indent=2))
