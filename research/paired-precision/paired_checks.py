"""Exact arithmetic for the paired precision budget and the two marked primes.

Only the Python standard library is used. The earlier principal_checks module
provides its primary prime, residue and uniformizer data; the matrix operations,
cyclic module elimination and residual direction tests here are independent.
"""
from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path
import sys


def multiply(left, right, modulus):
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) % modulus
                       for col in zip(*right)) for row in left)


def difference(left, right, modulus):
    return tuple(tuple((x-y) % modulus for x,y in zip(a,b)) for a,b in zip(left,right))


def det(matrix):
    (a,b),(c,d) = matrix
    return a*d-b*c


def inverse(matrix, modulus):
    (a,b),(c,d) = matrix
    scalar = pow(det(matrix), -1, modulus)
    return tuple(tuple(scalar*x % modulus for x in row) for row in ((d,-b),(-c,a)))


def shift(matrix, n, modulus):
    return tuple(tuple(((n if i==j else 0)-matrix[i][j]) % modulus for j in range(2))
                 for i in range(2))


def named_arithmetic(root):
    sys.path.insert(0, str(root/'principal-uniformisers'))
    import principal_checks as old
    q = 289
    rowsets = [tuple(old.coefficients(row) for row in table[:2]) for table in old.full_table()]
    first,raw_second = rowsets
    transfer = old.TRANSFER
    second = multiply(inverse(transfer,q), raw_second, q)
    comm = difference(multiply(first,second,q), multiply(second,first,q), q)
    assert first==((185,57),(206,239)) and transfer==((257,51),(95,254))
    assert raw_second==((173,53),(81,105)) and second==((61,154),(155,126))
    assert comm==((231,13),(182,58)) and det(comm)%q==50 and (237*det(comm))%q==1
    assert det(second)%q==0 and (second[0][0]+second[1][1])%q==187
    # Reconstruct the two global 17-unit rows from rational residue arithmetic.
    unit_rows = []
    for prime, roots, generator in zip(old.PRIMES, old.ROOTS, old.GENERATORS):
        assert (prime-1)%q==0 and (prime-1)%(17*q)!=0
        exp = (prime-1)//q
        lookup = {pow(generator, exp*j, prime):j for j in range(q)}
        assert len(lookup)==q
        unit_rows.append(tuple(tuple((lookup[pow(roots[j]+c,exp,prime)]-
                                      lookup[pow(roots[2]+c,exp,prime)]) % q for j in range(2))
                               for c in (1,3)))
    assert unit_rows==[((203,273),(181,148)),((21,154),(249,12))]
    assert [det(m)%q for m in unit_rows]==[283,54]
    assert multiply(inverse(unit_rows[1],q),
                    tuple(tuple((-x)%q for x in row) for row in unit_rows[0]),q)==transfer
    for n,m in product(range(q),repeat=2):
        x,y = shift(first,n,q),shift(second,m,q)
        assert difference(multiply(x,y,q),multiply(y,x,q),q)==comm
    return first,second,comm


def field_directions(first,second):
    p=17
    def plus(x,y):return ((x[0]+y[0])%p,(x[1]+y[1])%p)
    def minus(x,y):return ((x[0]-y[0])%p,(x[1]-y[1])%p)
    def times(x,y):
        a,b=x;c,d=y
        return ((a*c-b*d)%p,(a*d+b*c-b*d)%p)
    def evaluate(matrix,v):
        return tuple(plus(times((a,0),v[0]),times((b,0),v[1])) for a,b in matrix)
    directions=[((1,0),x) for x in product(range(p),repeat=2)]+[((0,0),(1,0))]
    selected=[]
    for mat in (first,second):
        good=[]
        for v in directions:
            x,y=evaluate(mat,v)
            if minus(times(v[0],y),times(v[1],x))==(0,0):good.append(v)
        selected.append(good)
    assert len(selected[0])==2 and selected[1]==[((1,0),(7,0))]
    assert not set(selected[0]) & set(selected[1])
    assert evaluate(first,selected[1][0])==((6,0),(9,0)) and (9-7*6)%p==1
    return [len(x) for x in selected], len(directions)


def valuation(n,p,depth):
    if n==0:return depth
    result=0
    while result<depth and n%p==0:
        n//=p;result+=1
    return result


def image_length(rows,p,depth):
    """Smith elimination over Z/p^depth. Return length, the base-p log of image size."""
    q=p**depth
    mat=[[x%q for x in row] for row in rows]
    total=0
    while mat and mat[0]:
        order,i,j=min((valuation(x,p,depth),i,j) for i,row in enumerate(mat) for j,x in enumerate(row))
        if order==depth:break
        mat[0],mat[i]=mat[i],mat[0]
        for row in mat:row[0],row[j]=row[j],row[0]
        pivot=p**order;unit_inv=pow(mat[0][0]//pivot,-1,q)
        row0=[x*unit_inv%q for x in mat[0]]
        mat=[[(x-(row[0]//pivot)*y)%q for x,y in zip(row[1:],row0[1:])] for row in mat[1:]]
        total+=depth-order
    return total


def small_image_control():
    # Independent enumeration of all 2-by-2 matrices and inputs over Z/4.
    for a,b,c,d in product(range(4),repeat=4):
        outputs={((a*x+b*y)%4,(c*x+d*y)%4) for x,y in product(range(4),repeat=2)}
        assert len(outputs)==2**image_length([[a,b],[c,d]],2,2)


def staircase(p,e,rank,delayed=False):
    """Return exact bad residues at each depth, checked at every scalar lift."""
    blocks=(e+1)//2 if not delayed else e//2
    assert p>rank*blocks and blocks>0
    result=[];tested=0
    for level in range(1,e+1):
        T=[[] for _ in range(rank)];F=[[] for _ in range(rank)]
        for j in range(1,blocks+1):
            order=2*j if delayed else 2*j-1
            for axis in range(rank):
                slope=rank*(j-1)+axis+1
                size=p**(e-j+max(order-level,0))
                for a in range(rank):
                    T[a].append(size if a==axis else 0)
                    F[a].append(slope*size if a==axis else 0)
        width=rank*blocks
        stacked=[row+[0]*width for row in T]+[b+a for a,b in zip(T,F)]
        tame=image_length(T,p,e)
        threshold=image_length(stacked,p,e)-tame
        assert threshold==tame
        outcomes={r:set() for r in range(p)}
        for u in range(p**level):
            folded=[[u*x-y for x,y in zip(a,b)] for a,b in zip(T,F)]
            observed=image_length(folded,p,e)<threshold
            outcomes[u%p].add(observed);tested+=1
        assert all(len(x)==1 for x in outcomes.values())
        bad=sorted(r for r,values in outcomes.items() if True in values)
        heights=[max(0, min(j, level-j+(0 if delayed else 1))) for j in range(1,blocks+1)]
        max_height=max(heights);at=[j for j,h in enumerate(heights,1) if h==max_height and h>0]
        predicted=list(range(rank*(at[0]-1)+1,rank*at[0]+1)) if len(at)==1 else []
        assert bad==predicted,(level,bad,predicted)
        result.append(bad)
    return result,tested


def main(root=None):
    root=root or Path(__file__).resolve().parent.parent
    a,b,comm=named_arithmetic(root)
    n,lines=field_directions(a,b)
    print("First matrix",a,"second in the first frame",b,"commutator",comm,"det",det(comm)%289)
    print("All 83,521 ordered Frobenius offsets preserve the commutator.")
    print("Invariant directions over F289:",n,"among",lines,"lines; none in common.")
    small_image_control()
    for p,e,r,delayed in [(7,5,2,False),(5,4,1,True),(7,2,2,False),(5,3,1,False)]:
        sets,tested=staircase(p,e,r,delayed)
        print("p,e,rank,delayed",p,e,r,delayed,"levels",sets,"tested lifts",tested)
        if (p,e,r,delayed)==(7,5,2,False):
            assert set.union(*(set(x) for x in sets))==set(range(1,7))
        if delayed:
            assert sets[1]==[1] and sets[3]==[2]
    assert all((e+1)//2==len(range(1,e+1,2)) for e in range(1001))


if __name__=="__main__":
    main(Path(sys.argv[1]) if len(sys.argv)>1 else None)
