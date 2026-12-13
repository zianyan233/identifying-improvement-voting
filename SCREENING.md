# Targeted overlap check, 2026-12-13

No direct resolution was identified in the public materials checked. This is a record of a search, not a priority certificate.

## Primary sources and nearby results

1. [Micha and Varsamis, ICML 2025](https://proceedings.mlr.press/v267/micha25a.html), [arXiv:2502.12542](https://arxiv.org/abs/2502.12542) and [OpenReview](https://openreview.net/forum?id=VFI7HottBp). The accessible preprint has v1 dated February 18, 2025. The proceedings discussion still asks about arbitrary bandwidths. The abstract's informal description of a complete characterization is not a proof for all general kernels. In particular, Theorem 4.4 and Theorem 5.5 have range restrictions. See the separate [statement crosswalk](CROSSWALK.md), including Lemma 4.3 and Appendix H, for what is already known.
2. [Halpern, Hossain and Tucker-Foltz, EC 2024](https://arxiv.org/abs/2402.11104): subranking-distribution queries on a chosen set, not conditional return of one candidate under a given rank kernel.
3. [The Art of Calling the Winner by Asking Just Enough Questions](https://proceedings.mlr.press/v337/shah26a.html), 2026: active next-best queries to individuals and competitive query count. Its Condorcet and scoring-rule results are not about an aggregate matrix with one query name and one return name.
4. [Learning Fair Allocation of Indivisible Items from Limited Feedback](https://arxiv.org/abs/2606.31457), 2026, concerns EF1 and related allocation guarantees. [Pairwise Calibrated Rewards for Pluralistic Alignment](https://arxiv.org/abs/2506.06298) uses observed pairwise preference proportions. Neither is the identification problem considered here. Checked the authors' published work lists, including [Varsamis](https://vasilisvar00.github.io/vasilisvarsamis/) and [Micha's archived site](https://github.com/evi-micha/evi-micha.github.io/blob/a14ccc0681c3a148dde63b8a340b27105b96a007/old/research.html).

5. Daugherty, Eustis, Minton and Orrison, [Voting, the Symmetric Group, and Representation Theory](https://arxiv.org/abs/0712.2837), preprint Theorems 6 and 9, describe recoverability from the ordinary pair-comparison map and its truncated-ballot variant assigning a fixed score to bottom ties. Their effective-space viewpoint is relevant, but neither map is a general rank-dependent stochastic improvement kernel; in particular, neither result supplies the matching all-but-one strict-winner construction or the bandwidth threshold. A [2026 treatment](https://www.ijert.org/research/applications-of-representation-theory-of-symmetric-groups-in-voting-theory-IJERTV15IS031064.pdf) also concerns those pair-comparison maps.

## Queries and public code

The searches combined the exact title, arXiv identifier, author surnames, ICML 2025, general and arbitrary improvement distributions, positional scoring, strict Condorcet winners, preference elicitation and better-response queries. Publication and preprint searches included 2025–2026 results. Public repository and file-content searches included title/meeting, surname, and mathematical-keyword combinations, the author's codebase and recent repositories created since November 13, 2026.

- [The source authors' implementation](https://github.com/VasilisVar00/Computing-Voting-Rules-with-Improvement-Feedback) accompanies the paper. Its experiments are not the general-kernel extension.
- [The choco-atlas entry](https://github.com/martinkoutecky/choco-atlas/blob/2337f265a089b773bf7538fa63b9b7fa3e6a591f/papers/s5-9c64a0974e7b3341a6c43ee8fa3f424127d93b54.html) describes already-stated uniform cases. The apparent hits in [EWRL 2026](https://github.com/ewrl-org/ewrl-2026/blob/c506c1ae984339bd4011e48e07cf6d1da468ffac/sitedata/papers.md) combine terms in different abstracts.
- No matching public formalization arose from combined surname, Condorcet and Lean-language searches. Exact-title results included proceedings metadata, bibliographies and copies of reviews.

Three additional public pull-request queries (exact title, both surnames with Borda, or t-improvement feedback with Condorcet) returned no results on the date above.

Limits: indexing is incomplete. The direct citation-graph endpoints for OpenAlex and Semantic Scholar were unavailable. A lack of links in an aggregator is not a finding of zero citations. Neither an exhaustive review of unindexed work nor a claim that these ideas are the first of their kind is warranted.
