"""Construct certificates, using integer row weights with common scale h.
All candidates and ranks in this module are numbered from 0.
"""
from itertools import permutations
from collections import Counter

def tails(p):
    m = len(p)
    return tuple(sum(p[j][i] for j in range(i+1,m)) for i in range(m))

def obstruction(P,s):
    """Orthogonal perturbation for a score normalized at last place."""
    m = len(P)
    assert P[-1] == s[-1] == 0
    j = next((j for j in range(1,m-1) if P[j]),None)
    v = [0]*m
    if j is None:
        i = next((i for i in range(1,m-1) if s[i]),None)
        if i is None: return None
        v[i],v[-1] = 1, -1
    else:
        i = next((i for i in range(1,m-1) if P[j]*s[i] != P[i]*s[j]),None)
        if i is None: return None
        v[i],v[j],v[-1] = P[j],-P[i],P[i]-P[j]
    if sum(x*y for x,y in zip(v,s)) < 0: v = [-x for x in v]
    return tuple(v)

def favorite_family(ballots,v):
    """A common strictly positive baseline plus a favorite-rank tilt."""
    B = 1+sum(abs(x) for x in v)
    return [[B+v[b.index(a)] for b in ballots] for a in range(len(v))]

def alternating(m,triple,positions):
    """Signed array on all six orders of one triple; others fixed."""
    outsiders = [x for x in range(m) if x not in triple]
    def order(t):
        unused = iter(outsiders)
        special = dict(zip(positions,t))
        return tuple(special[i] if i in special else next(unused) for i in range(m))
    for r in range(3):
        a,b,d = triple[r:]+triple[:r]
        yield order((a,b,d)),1
        yield order((b,a,d)),-1

def exceptional_family(ballots,p):
    """One distinguished last candidate and all m-1 possible winners."""
    m = len(p)
    d = m-1
    assert m >= 4
    def C(i,j,k): return p[j][i]+p[k][j]-p[k][i]
    A = C(0,1,2)
    k = max(range(3,m),key=lambda l:A-C(1,2,l))
    B = C(1,2,k)
    assert A>B
    changes=[]
    for a in range(d):
        z=Counter()
        for b in range(d):
            if b==a: continue
            for pos,t in [((0,1,2),-B),((1,2,k),A)]:
                for rank,sign in alternating(m,(a,b,d),pos):
                    z[rank]+=sign*t
        changes.append(z)
    mass=1+sum(abs(x) for z in changes for x in z.values())
    return [[mass*(1+(rank[-1]==d))+z[rank] for rank in ballots] for z in changes], (k,A-B)
