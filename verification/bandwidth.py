"""Exact primal and cut certificates for the bandwidth threshold.

Row r in 0..n-1 queries rank r+2. Column q returns rank q+1.
The column vector uses integer units of 1/n. The first-place diagonal
is not part of this transportation table.
"""
from itertools import product
from collections import Counter
from json import dumps

if not __debug__: raise SystemExit("enable assertions")
counts=Counter()
for m in range(3,101):
    n=m-1
    demand=[n]+[2*(n-q) for q in range(1,n)]
    assert sum(demand)==n*n
    # Greedy assignment of integer mass units, independently of band t.
    rem=demand.copy()
    A=[[0]*n for r in range(n)]
    q=0
    for unit in range(n*n):
        while rem[q]==0:q+=1
        r=unit//n
        A[r][q]+=1
        rem[q]-=1
    assert not any(rem)
    assert all(sum(row)==n for row in A)
    assert list(map(sum,zip(*A)))==demand
    # Compare the full table against the interval formula.
    c=[0]+[n*n-(m-j-1)*(m-j) for j in range(1,m)]
    band=0
    for r,q in product(range(n),repeat=2):
        assert A[r][q]==max(0,min(n*(r+1),c[q+1])-max(n*r,c[q]))
        if A[r][q]:
            assert q<=r
            band=max(band,r-q+1)
        counts['matrix_entries']+=1
    assert band==(m+4)//4
    for t in range(1,m):
        # Direct capacity conditions at every prefix.
        feasible=all(n*j<=c[j]<=n*(j+t-1) for j in range(1,m))
        assert feasible==(m<=4*t-1)==(t>=band)
        if feasible:
            assert t>=band
            counts['primal_cases']+=1
        else:
            # Last t rows force at least t units into this set of columns.
            firstcol=m-2*t
            assert 1<=firstcol<n
            assert all(r-t+1>=firstcol for r in range(n-t,n))
            # These are the maximal demands consistent with column 1.
            assert sum(demand[firstcol:])==2*t*(2*t-1)<n*t
            counts['cut_cases']+=1
        if m==4*t-1:
            assert t==band
            counts['boundary_equalities']+=1
print(dumps(dict(counts),sort_keys=True,indent=2))
