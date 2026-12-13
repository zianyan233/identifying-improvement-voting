"""Independently evaluate every ballot of each constructed profile.

No use of score-perturbation identities in computing the observable matrices.
An integer h means that every kernel entry is displayed in units of 1/h;
profile elements are integer ballot counts.
"""
from collections import Counter
from itertools import combinations, permutations, product
from functools import lru_cache
from math import lcm
from json import dumps
from feedback import tails, obstruction, favorite_family, exceptional_family

if not __debug__: raise SystemExit("assertions must be enabled")
C=Counter()

def weak_compositions(n,k):
    if k==1:
        yield (n,)
        return
    for x in range(n+1):
        for rest in weak_compositions(n-x,k-1): yield (x,)+rest

@lru_cache(maxsize=6)
def ballots(m): return tuple(permutations(range(m)))

def all_kernels(m,h):
    options=[[(h,)+(0,)*(m-1)]]
    for i in range(1,m):
        options.append([row+(0,)*(m-i) for row in weak_compositions(h,i)])
    yield from product(*options)

def kernels(m):
    h0 = 3 if m<=4 else 2 if m==5 else 1
    # For six candidates, use all deterministic feedback matrices.
    if m<=6: yield from all_kernels(m,h0)
    # Every bandwidth; uniform and linearly distance-weighted rows.
    for t in range(1,m):
        for skew in (False, True):
            denoms=[1]
            rows=[[1]+[0]*(m-1)]
            for i in range(1,m):
                a=[(i-j if skew else 1) if 1<=i-j<=t else 0 for j in range(m)]
                rows.append(a)
                denoms.append(sum(a))
            H=lcm(*denoms)
            yield tuple(tuple(x*(H//d) for x in row) for row,d in zip(rows,denoms))
    # Exact proportional-tail kernels, including internal and boundary zeros.
    if m>=3:
        for h in (m-2,m-1,2*m+1):
            p = [(h,)+(0,)*(m-1)]
            for i in range(1,m): p.append((h-i+1,)+(1,)*(i-1)+(0,)*(m-i))
            yield tuple(p)

def data(p,profile):
    """Recompute Q, pairwise wins and rank counts directly on all orders."""
    m = len(p)
    q = [[0]*m for _ in range(m)]
    wins = [[0]*m for _ in range(m)]
    ranks = [[0]*m for _ in range(m)]
    assert min(profile)>0 and len(profile)==len(ballots(m))
    for order,n in zip(ballots(m),profile):
        for i,b in enumerate(order):
            ranks[b][i] += n
            for j,a in enumerate(order):
                q[b][a] += p[i][j]*n
                if j<i: wins[a][b] += n
    N = sum(profile)
    assert all(sum(x)==N*p[0][0] for x in q)
    assert all(sum(x)==N for x in ranks)
    C['profiles']+=1
    C['individual_ballot_weights']+=len(profile)
    return q,wins,ranks,N

def score(mat,s): return [sum(x*y for x,y in zip(row,s)) for row in mat]

def is_recoverable(P,s):
    idx=[i for i in range(1,len(P)) if P[i]]
    if not idx: return not any(s[1:])
    j=idx[-1]
    return all(s[i]*P[j]==s[j]*P[i] for i in range(1,len(P)))

def verify(p):
    m=len(p); h=p[0][0]
    assert all(sum(a)==h and min(a)>=0 for a in p)
    assert all(not p[i][j] or j<i or i==j==0 for i in range(m) for j in range(m))
    P=tails(p)
    assert P==tuple(sum(row[i] for row in p)-p[i][i] for i in range(m))
    t=max(i-j for i in range(m) for j in range(m) if p[i][j])
    assert 1<=t<=m-1
    C["kernels"]+=1
    if any(p[i][j]==0 for i in range(m) for j in range(max(0,i-t),i)):
        C["internal_zero_kernels"]+=1
    order=ballots(m)
    sample=[1+(i**2+11*i+7)%31 for i in range(len(order))]
    q,w,ranks,N=data(p,sample)
    scores={tuple(int(i<k) for i in range(m)) for k in range(1,m)}
    borda=tuple(reversed(range(m)))
    scores.update([borda,tuple(k*k for k in borda)])
    if all(x>=y for x,y in zip(P[1:],P[2:])) and m>=3:
        scores.add((P[1]+1,)+P[1:])
    idx=next((i for i in range(1,m) if P[i]),0)
    def check_recovery(s,q,ranks):
        # Verify the recovery equation directly from displayed probabilities.
        for a in range(m):
            assert q[a][a]==ranks[a][0]*h
            R=sum(q[b][a] for b in range(m) if b!=a)
            z=sum(x*y for x,y in zip(s,ranks[a]))
            if not idx: assert h*z==s[0]*q[a][a]
            else:
                assert h*P[idx]*z == (s[0]*P[idx]-s[idx]*P[0])*q[a][a]+h*s[idx]*R
    cache={}
    for s in sorted(scores):
        v=obstruction(P,s)
        assert (v is None)==is_recoverable(P,s)
        if v is None:
            check_recovery(s,q,ranks)
            C['recoverable_score_kernels']+=1
            continue
        C['nonspan_score_kernels']+=1
        assert not v[0] and sum(v)==sum(x*y for x,y in zip(v,P))==0
        assert sum(x*y for x,y in zip(v,s))>0
        if v not in cache:
            cache[v]=[data(p,f) for f in favorite_family(order,v)]
        for a,(q1,w1,r1,N1) in enumerate(cache[v]):
            assert all(m*x==N1*h for row in q1 for x in row)
            sc=score(r1,s)
            assert all(sc[a]>sc[b] for b in range(m) if b!=a)
            if s==borda:
                assert all(2*w1[a][b]>N1 for b in range(m) if b!=a)
                C['m_way_condorcet_profiles']+=1
    if not is_recoverable(P,borda):return
    if m==2:
        assert all(q[a][a]==h*w[a][1-a] for a in range(m))
        return
    if m==3:
        for a,b in permutations(range(3),2):
            assert 2*P[1]*(w[a][b]-ranks[a][0])==q[b][a]-q[a][a]+P[1]*ranks[b][2]
        return
    C['exceptional_kernels']+=1
    assert P[1]>P[2]>0
    X,(k,gain)=exceptional_family(order,p)
    Q0,W0,R0,N0=data(p,X[0])
    assert len(X)==m-1
    for a,f in enumerate(X):
        Q,W,R,n=data(p,f)
        assert (Q,n,R)==(Q0,N0,R0)
        check_recovery(borda,Q,R)
        assert all(2*W[a][b]>n for b in range(m) if b!=a)
        assert all(2*W[a][b]==n+2*gain for b in range(m-1) if b!=a)
        assert [v for v,x in enumerate(score(R,borda)) if 2*x>(m-1)*n]==list(range(m-1))
        C['m_minus_one_condorcet_profiles']+=1

for m in range(2,8):
    for p in dict.fromkeys(kernels(m)): verify(p)
print(dumps(dict(C),sort_keys=True,indent=2))
