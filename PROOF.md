# Identifying Voting Winners from Improvement Feedback

## Problem and result

Micha and Varsamis, [*Computing Voting Rules with Improvement Feedback*](https://raw.githubusercontent.com/mlresearch/v267/main/assets/micha25a/micha25a.pdf#page=9), ICML 2025, §7, first question, ask whether the impossibility results for general improvement feedback extend to every bandwidth. We answer that question in the exact, common-kernel experiment of §2, for the positional and Condorcet objectives of §§4–5. The conclusion is pointwise in the kernel. It does not require that every kernel be possible at every bandwidth.

There are $m\ge2$ candidates and ranks $1,\ldots,m$, smaller ranks preferred. Each ballot $\sigma$ is a bijection from candidates to ranks; this is the inverse of the order notation in the paper. An arbitrary probability distribution $D$ on these ballots is a profile. The fixed, known, row-stochastic matrix $p$ satisfies $p_{11}=1$ and for $i>1$ its only permitted nonzero entries have $\max(1,i-t)\le j<i$, with $1\le t\le m-1$. The algorithm knows the entire table

$$
Q_{uv}=\mathbb E_D p_{\sigma(u),\sigma(v)}.
$$

The first index is the queried candidate; the second is the answer. In particular $Q_{aa}$ is the first-place share. Put $P_i=\sum_{j>i}p_{ji}$, so $P_m=0$. For a positional score vector $s$, first subtract its last entry. Call the resulting vector **visible** if there is a scalar $\lambda$ with $s_i=\lambda P_i$ for every $i>1$. This is membership in the span of plurality and $P$, including when some or all tail columns are zero.

**Theorem.** The optimal worst-case success probabilities for arbitrary randomized algorithms are as follows.

1. For returning a candidate with maximum expected positional score, the probability is $1$ if $s$ is visible and $1/m$ otherwise. In the latter case the bound holds even under a promise of a unique maximizer.
2. For finding the strict Condorcet winner when one exists, let $B_i=m-i$ be the Borda vector. The probability is $1/m$ if $B$ is not visible. If $B$ is visible, the probability is $1$ for $m\le3$ and exactly $1/(m-1)$ for $m\ge4$.

A Condorcet winner beats each opponent with probability strictly greater than $1/2$. Consequently the negative statements apply to any Condorcet-consistent rule. No guarantee about a specified rule's behavior when no strict winner exists is implied.

## 1. Visible scores

The incoming mass excluding the diagonal at $a$ is

$$
I_a=\sum_{u\ne a}Q_{ua}=\mathbb E_D P_{\sigma(a)}.
$$

Hence a visible normalized score is $(s_1-\lambda P_1)Q_{aa}+\lambda I_a$. In particular all maximizers, not only one, are identifiable. This is the positive observation of Lemma 4.3 of the source.

## 2. A rank perturbation for every invisible score

For any invisible $s$ there is a real vector $z$ satisfying

$$
z_1=0,\quad \sum_i z_i=0,\quad \sum_i z_i P_i=0,\quad \sum_i z_i s_i>0.
$$

If some $P_j\ne0$ with $j>1$, there is an $i>1$ with $s_iP_j\ne s_jP_i$. Use $P_j(e_i-e_m)-P_i(e_j-e_m)$ or its negative. If every $P_j$ with $j>1$ vanishes, take $e_i-e_m$ up to sign for any nonzero tail score. The construction requires no ratio with a zero denominator.

For each prospective winner $a$, give ballot $\sigma$ mass proportional to $L+z_{\sigma(a)}$, where $L=1+\sum_i|z_i|$. All weights are strictly positive. Every rank occurs equally often at $a$, so the total mass is $m!L$. The distinguished candidate has first-place share $1/m$ and incoming mass $\sum_i P_i/m=(m-1)/m$. The remaining candidates are exchangeable; their first-place probabilities are all $1/m$ by subtraction. Thus the entire table is $1/m$ entrywise. Indeed the off-diagonal entries in row $a$ are equal and sum to $(m-1)/m$, and the same holds in column $a$. In a remaining row the other off-diagonal entries are equal and sum to $(m-2)/m$; when $m=2$ there are none.

Candidate $a$ has score $\bar s+\sum_i z_i s_i/(mL)$, strictly above the mean $\bar s=\sum_i s_i/m$. All other scores are equal and their sum with $a$'s score is fixed. Thus $a$ is the unique maximizer. For invisible Borda, $a$'s score is also the sum over opponents of the probability of beating each opponent. The summands are equal and their sum is above $(m-1)/2$, making $a$ a strict Condorcet winner.

The $m$ different profiles give the same observation. A randomized algorithm assigns one probability vector to that observation, so on some one of the profiles it has success at most $1/m$. Uniform guessing attains the bound.

## 3. The visible Borda case: upper bound on ambiguity

A strict Condorcet winner must have Borda score strictly above $(m-1)/2$. These scores are visible and sum to $m(m-1)/2$. At least one candidate can always be excluded, so uniform guessing among the remaining $m-1$ succeeds with probability at least $1/(m-1)$. This is the obstruction to an $m$-way lower bound in Appendix H of the source. Below we show it is the only obstruction for every $m\ge4$.

## 4. An unobservable three-cycle

For ranks $i<j<k$ and names $a,b,d$, fix all outsiders in the remaining ranks. Give signed weight $+1$ to the three cyclic orders of $a,b,d$ in these slots and $-1$ to the other three orders. Call this signed ballot vector $T_{ijk}$. Its total weight and every one-candidate rank marginal vanish.

Write $S_{uv}=1$ for $(u,v)=(b,a),(d,b),(a,d)$, $S_{vu}=-1$ on the reverse pairs, and zero elsewhere. For an arbitrary rank matrix $f$, the change in the entry $(u,v)$ under the signed vector is

$$
S_{uv}\big(f_{ji}+f_{kj}+f_{ik}-f_{ij}-f_{jk}-f_{ki}\big).
$$

For $(b,a)$ this follows by listing the six orders. Cyclic relabeling and reversal give the other five ordered pairs. A diagonal or outside entry depends on at most one moving rank and cancels. For $f_{xy}=1[y<x]$ the factor is $1$; for $p$ it is $C_{ijk}=p_{ji}+p_{kj}-p_{ki}$.

Visible Borda implies $P_i=c(m-i)$ for $i>1$, with $c>0$ (as $m\ge4$ and $B_2>0$). The first three rows give $p_{21}=1$ and $p_{31}+p_{32}=1$. Consequently

$$
C_{123}-C_{23k}=p_{32}+p_{k2}-p_{k3},\quad
\sum_{k=4}^m(C_{123}-C_{23k})=(m-4)p_{32}+P_2-P_3>0.
$$

Fix $k$ for which $\Delta=C_{123}-C_{23k}>0$. The signed vector

$$
Z_{abd}=\frac{C_{123}T_{23k}-C_{23k}T_{123}}{\Delta}
$$

has zero feedback, keeps every rank marginal fixed, and changes the pairwise probability table by exactly $S$. In particular it increases the probabilities of $a>b$, $b>d$ and $d>a$ by one unit **in signed mass before normalization**. The two triples may use different outsider placements.

## 5. Realizing all but one winner simultaneously on a single table

Fix a candidate $d$ to exclude. For each $a\ne d$ take $Z_a=\sum_{b\notin\{a,d\}} Z_{abd}$. Put $Z_d=0$. Choose $R=1+2\sum_{a,\sigma}|Z_a(\sigma)|$ and for prospective winner $a\ne d$ use raw masses

$$
W_a(\sigma)=R\big(1+1[\sigma(d)=m]\big)+Z_a(\sigma).
$$

All masses are positive. The normalizer $R(m!+(m-1)!)$ is common, and the normalized feedback table is identical for all $a$. For nondummy candidates the baseline gives equal head-to-head weights, by exchanging their names. Against each $b\ne a,d$ the perturbation improves $a$'s win-minus-loss margin by exactly $2$, since only the cycle containing $b$ contributes. Against $d$ the baseline has margin $R(m-1)!$ in favor of $a$, and the signed change has absolute value at most $2\sum_\sigma|Z_a(\sigma)|<R$. Thus $a$ is a strict Condorcet winner. This proves an indistinguishable family of size $m-1$ and the matching probability upper bound.

As a nonvacuous example at full bandwidth, set $p_{ij}=c$ for $2\le j<i$ and $p_{i1}=1-(i-2)c$ for $i\ge2$, with $0<c\le 1/(m-2)$ for $m\ge3$. These are valid kernels and $P_i=c(m-i)$ for $i>1$.

## 6. Small candidate sets

For $m=2$ first-place shares determine pairwise probabilities. For $m=3$, visible Borda is equivalent to $p_{32}>0$. For distinct $a,b$, let $F_a=Q_{aa}$ be the first-place share and let $L_b$ be the last-place share, recoverable from Borda as $L_b=1+F_b-\operatorname{Borda}(b)$. Write $x=\Pr[a\text{ second},b\text{ last}]$, $y=\Pr[a\text{ first},b\text{ last}]$. Then $x+y=L_b$ and

$$
Q_{ba}=F_a+p_{32}(x-y),\qquad
\Pr[a>b]=F_a+\frac12\left(L_b+\frac{Q_{ba}-F_a}{p_{32}}\right).
$$

This recovers every pairwise probability. If $p_{32}=0$, the invisible case already applies.

## 7. Scope

This solves the first question of §7 for every common known kernel and all bandwidths in the source. It neither assumes an unknown or voter-dependent kernel nor considers hybrid queries, strategic responses or sample complexity. Scores are compared on the exact table; we accept any maximizer or apply a fixed known priority order, never a tie-break using additional information from the hidden profile. The existence threshold uses the formal conditions of §2, not the distance-monotonicity motivation in §1.1. Rational kernels give finite electorates in the negative constructions, even for real scores: in Section 2 the chosen direction has rational entries whenever the kernel does, and in Section 4 all coefficients are then rational. The general statements use arbitrary real-valued profiles as permitted in §2.
