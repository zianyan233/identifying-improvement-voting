"""Coefficient-level checks. No imports from the certificate construction.

The signed feedback effect is tested as an identity in every matrix entry,
not by substitution of particular stochastic matrices.
"""
from itertools import combinations, permutations, product
from collections import Counter
from json import dumps
if not __debug__: raise SystemExit("assertions must be enabled")
counts=Counter()

for m in range(3,9):
    for i,j,k in combinations(range(m),3):
        # Candidates 0, 1, 2 are the triple. An order is stored by inverse rank.
        outsiders=tuple(x for x in range(m) if x not in (i,j,k))
        P=[]
        for v in permutations((i,j,k)):
            sign=(-1)**sum(u>w for u,w in combinations(v,2))
            P.append((v+outsiders,sign))
        assert sum(s for x,s in P)==0
        for u in range(m):
            assert all(sum(s for x,s in P if x[u]==r)==0 for r in range(m))
            for v in range(m):
                # Candidate u queried, v returned. A directed cycle v>u
                # corresponds to (u,v) in {(1,0),(2,1),(0,2)}.
                wedge=0
                if u!=v and max(u,v)<3: wedge=1 if (u-v)%3==1 else -1
                assert sum(s for x,s in P if x[v]<x[u])==wedge
                for r,t in product(range(m),repeat=2):
                    coef=sum(s for x,s in P if x[u]==r and x[v]==t)
                    oracle=int((r,t) in ((j,i),(k,j),(i,k)))-int((r,t) in ((i,j),(j,k),(k,i)))
                    assert coef==wedge*oracle
                    counts['feedback_coefficients']+=1
        counts['alternating_triples']+=1

# Three candidates. For every population of at most 6 voters, check all
# positive grid values 1/7,...,1 of the low row's second-column probability.
ballots=list(permutations(range(3)))
for n in product(range(7),repeat=6):
    N=sum(n)
    if not 1<=N<=6: continue
    for b in range(1,8):
        q = [[0]*3 for _ in range(3)]
        win = [[0]*3 for _ in range(3)]
        for (i,j,k),mass in zip(ballots,n):
            q[i][i]+=7*mass
            q[j][i]+=7*mass
            q[k][i]+=(7-b)*mass
            q[k][j]+=b*mass
            win[i][j]+=mass
            win[i][k]+=mass
            win[j][k]+=mass
        # Work in integer multiples of the exact kernel.
        top=[x[i]//7 for i,x in enumerate(q)]
        second=[(sum(row[i] for row in q)-q[i][i]-(14-b)*top[i])//b for i in range(3)]
        last=[N-top[i]-second[i] for i in range(3)]
        for u,v in permutations(range(3),2):
            assert 2*b*win[v][u] == 2*b*top[v]+q[u][v]-q[v][v]+b*last[u]
            counts['ordered_pair_recoveries']+=1
        counts['positive_three_candidate_instances']+=1
print(dumps(dict(counts),sort_keys=True,indent=2))
