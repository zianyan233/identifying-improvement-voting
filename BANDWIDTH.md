# Exactly when does the exceptional regime exist?

With notation as in [the main proof](PROOF.md), a general $t$-improvement kernel is supported on the permitted intervals; it need not assign positive mass to every permitted entry. For $m\ge3$, at least one such kernel makes Borda visible **if and only if**

$$
m\le 4t-1,\qquad\text{equivalently}\qquad t\ge \left\lceil\frac{m+1}4\right\rceil .
$$

In particular, the $1/m$ impossibility for identification of a strict Condorcet winner applies to **every** kernel of bandwidth $t$ exactly when $m\ge4t$. This is a statement about the worst input for each fixed kernel; above the threshold not every kernel need be exceptional.

## Proof

Write $n=m-1$. Drop the deterministic response at the top rank, leaving $n$ unit rows indexed by query positions $i=2,\ldots,m$ and $n$ columns indexed by returned ranks $j=1,\ldots,n$. Let $P_j$ be their column sums and $C_j=\sum_{\ell\le j}P_\ell$, with $C_0=0$. For any nonnegative demands of total $n$, an admissible kernel exists with those demands exactly when

$$
j\le C_j\le j+t-1\qquad(1\le j\le n).
$$

For necessity, the first $j$ rows must answer in the first $j$ columns, and rows with query position above $j+t$ cannot answer there. For sufficiency, partition $[0,n)$ into row intervals $[i-2,i-1)$ and separately into column intervals $[C_{j-1},C_j)$. Let $p_{ij}$ be the overlap length. The sums are automatic. A positive overlap gives $i-1>C_{j-1}\ge j-1$ (also true for $j=1$) and $i-2<C_j\le j+t-1$. Integrality of the indices gives $j<i\le j+t$, as required.

For visible Borda, $P_j=c(m-j)$ for $2\le j\le n$ and $c>0$. The first column is determined by the total. Since rank 2 returns rank 1 with certainty, $P_1\ge1$, hence $c\le2/n$ using $n\ge2$. For $j=1,\ldots,n$ set $r=m-j$; then

$$
C_j=n-\frac{c\,r(r-1)}2 .
$$

If $m\ge4t$, choose $r=2t$ (so $j=m-2t$ is valid). The upper prefix bound requires $ct(2t-1)\ge t$, impossible since $c\le2/n$ and $n>4t-2$.

Conversely, if $m\le4t-1$, choose $c=2/n$. Then $P_1=1$ and all other demands are positive. The lower prefix inequalities follow from $r\le n$. The upper ones reduce to $r(r-1)\ge n(r-t)$, immediate for $r\le t$. For $r>t$, since $n\le4t-2$,

$$
r(r-1)-n(r-t)
\;\ge\; r(r-1)-(4t-2)(r-t)
\;=\;(r-2t)(r-2t+1)\;\ge\;0 .
$$

The last step uses consecutive **integers**, including the two equality cases. The interval construction therefore realizes the desired proportions with rational entries. For two candidates the only kernel already recovers all comparisons.

The existence threshold uses exactly the support and row conditions of §2, not monotonicity in rank distance. For instance, the kernel in the manuscript for $m=7$, $t=2$ has $p_{42}=4/6>2/6=p_{43}$.

## Independent check

[bandwidth.py](verification/bandwidth.py) fills integer demand slots one unit at a time, then compares every entry with the interval-overlap formula. It checks the support, all prefix conditions, and the forced last-row cut in every infeasible case. For all $3\le m\le100$ and $1\le t<m$, this gives 3,724 constructive pairs and 1,225 cut certificates, with 25 equalities $m=4t-1$. See [bandwidth.json](verification/bandwidth.json).
