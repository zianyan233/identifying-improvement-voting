# Identifying Voting Winners from Improvement Feedback

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · Independent preprint

[Manuscript](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proof](PROOF.md) · [Bandwidth threshold](BANDWIDTH.md) · [Source audit](CROSSWALK.md)

## 1. Original question and answer

Evi Micha and Vasilis Varsamis, [*Computing Voting Rules with Improvement Feedback*](https://proceedings.mlr.press/v267/micha25a.html), ICML 2025, [§7, first question, p. 9](https://raw.githubusercontent.com/mlresearch/v267/main/assets/micha25a/micha25a.pdf#page=9). Do the negative results for general improvement distributions extend to **all** bandwidths?

For a fixed known rank kernel and the exact feedback table, let P be the off-diagonal column totals of that kernel. For every m ≥ 2 and every 1 ≤ t < m, we obtain the following classification:

- A positional winner can be identified exactly if the score vector lies in the span of the all-ones vector, the first-rank indicator and P. Otherwise the best worst-case success probability is 1/m, even on profiles with a unique winner.
- For a promised strict Condorcet winner, the probability is 1/m if Borda is outside the span. When Borda is in the span, it is 1/(m−1) for m≥4 and one for m≤3.
- For m≥3, a bandwidth-t kernel with Borda in the span exists exactly for m≤4t−1. Zeros within the allowed band matter here.

The positional target is any highest scorer, or the one chosen by a fixed known priority order. The threshold is for the explicit axioms in §2, not a monotone subclass: the seven-candidate example has $p_{42}>p_{43}$.

This targets only the first question. It neither computes a specified Condorcet-consistent rule when no strict winner exists nor considers heterogeneity, strategic reports, hybrid questions or finite-sample complexity.

## 2. Replayed exact arithmetic

Run **bash verification/replay.sh --python** with Python 3.9 or newer and assertions enabled. Four outputs are compared byte-for-byte with their expected JSON records.

- [profiles.py](verification/profiles.py) checks the actual full ballots, observations and winners of constructed profiles, not just the input inequalities.
- [triples.py](verification/triples.py) checks every coefficient of the alternating identity through eight ranks and reconstructs three-candidate pair probabilities independently.
- [bandwidth.py](verification/bandwidth.py) checks integral interval assignments and capacity obstructions through 100 candidates.
- [rowspace.py](verification/rowspace.py) performs separate integer elimination on the exact observation map. It does not import the profile constructor.

These checks have run and match. They are evidence about the implementations, not a proof for unbounded m.

## 3. Formal proofs and reproduction

[Proof map](FORMALIZATION.md) · [Build record](verification/REPLAY.md) · [Axiom reports](verification/axioms.txt) · [Literature check](SCREENING.md)

The three main Lean interfaces are `Improvement.positional_all`, `Improvement.condorcet_classification` and `Improvement.Band.bandwidth_threshold`. A clean replay with Lean 4.33.1 and Mathlib 4.33.1 compiled all 12 units, followed by 108 axiom reports. Each lists only `propext`, `Classical.choice` and `Quot.sound`.

With the pinned Lean toolchain, Mathlib dependencies and Python available, run from the repository root:

```sh
(cd lean && lake exe cache get)
bash verification/replay.sh
```

If pin-matched dependencies are already on `LEAN_PATH`, use `bash verification/replay.sh --local` instead. The script uses a fresh output directory. Neither the bibliography nor the identification of coordinates between the abstract ballot model and the indexed band matrix is a separate Lean theorem. See the proof map for the precise boundary.

## 4. AI assistance and scope

AI systems were used extensively to develop the mathematical arguments, draft and revise the paper, write the Lean proofs and exact tests, and review the work. The separate adversarial review was AI-assisted, not an external human referee report. This is an independent preprint, not an ICML publication.

The Lean kernel checks the formal classifications for exact feedback and the existence threshold in the indexed matrix model. Relating these coordinates to the source's notation, interpreting the question, deriving finite electorates for rational kernels and assessing prior work remain written arguments. The [proof map](FORMALIZATION.md) links the mathematical claims to the checked statements.
