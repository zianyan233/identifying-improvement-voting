# Reading the statements

The main interfaces are in [ScoreGame.lean](lean/ScoreGame.lean),
[Guarantees.lean](lean/Guarantees.lean) and
[Unscaled.lean](lean/Unscaled.lean). Names below are in the namespace
`Improvement`.

## Models and quantifiers

- Use a finite linear order V as both the set of candidate names and the
  rank labels, via any fixed labeling. No comparison of names is used to
  decide the winner. The first and last ranks are distinct. A ballot is a
  permutation **from names to ranks**, inverse to the presentation in the
  source. Lower ranks are preferred.
- `Kernel` allows any nonnegative row-stochastic real matrix such that the
  first response is forced to be the first rank and every other response
  is strictly better than the query. Thus every bandwidth-specific kernel
  is covered without imposing its extra zeros in the main result. All
  profiles on one observation fiber use a single, fixed kernel.
- `Weight` permits signed intermediate sums. The predicate `prob` requires
  actual nonnegative probabilities of total mass one on the whole space
  of strict rankings. Theorem `fiber_of_raw` normalizes strictly positive
  raw weights, preserving the strict winner and the common table.
- `obs w p u v` has queried candidate u and returned candidate v. Therefore
  `obs w ahead b a` is the mass of ballots ranking a over b. For distinct
  a,b, `contest` adds the two directions to the total mass. Thus `wins`
  on a probability profile means a strict Condorcet win, not a weak win.
- `Lottery R` quantifies over arbitrary functions from the entire table to
  probability vectors on candidates. `Sharp K T d` means some lottery
  achieves success at least 1/d on every profile with a winner satisfying
  T, and **every** lottery has such an input with success at most 1/d.
  The formulas multiply through by d. Here d is m or m−1 with m≥2.
  Access to an adaptive sequence of exact entries cannot reveal more
  than the entire table. No computability or finite-sample claim is used.

## Main theorem

| Paper | Formal interface | Scope |
| --- | --- | --- |
| §2, visible scores | `Visible`, `recover_formula`, `positional_classification` | The score has been shifted to be zero at the last rank. Such a shift adds one common constant to every candidate on a probability profile. The formula using the **full** incoming column subtracts the extra diagonal contribution. |
| §2, unnormalized vectors and ties | `span_iff`, `shifted_score`, `positional_all` | Direct three-vector span condition on the original score. The lower guarantee outside the span gives probability 1/m to **every** name at every table, so it also covers every choice of a tied maximizer. |
| §3, outside the span | `invisible_direction`, `tilt_null`, `positional_impossibility`, `condorcet_impossibility` | Indistinguishable probability profiles on complete rankings. The formal upper bound assumes a unique score winner; this also upper-bounds the game allowing ties. Uniform guessing still attains at least 1/m in that game. |
| §4, upper limit on ambiguity | `net_formula`, `exclude_one`, `exceptional_sharp` | An observed table with visible Borda excludes at least one name on the entire fiber. The proof uses the sum of signed margins instead of dividing by two. |
| §§4.1–4.2, matching construction | `place`, `alternating_entry`, `cycle_direction`, `visible_gap`, `exceptional_impossibility` | Includes outsider entries, all choices of the excluded name, strict margins after applying the positive baseline, and normalization. |
| §4.3, small cases | `two_pair`, `Head.pair_entry`, `small_recovery`, `small_deterministic` | Recovery of every pair on every realizable table in the visible case. The visibility tests are `two_visible` and `Head.three_visible`. |
| §2, combined Condorcet guarantee | `condorcet_classification` | Strict-winner promise. No positive guarantee is asserted for evaluating an arbitrary rule on a profile with no such winner. |

## Bandwidth coordinates

`Band.Plan` uses an interval-indexed matrix instead of the preceding
abstract finite order. Put n=m−1, w=t−1. Omit the forced top self-response.
The row indexed by r corresponds to query rank r+2, and the column q to
return rank q+1, for 0≤r,q<n. Multiply all masses by n: a row now sums to
n and its band is exactly q≤r≤q+w. The cumulative demand at prefix j is
n times the first j off-diagonal incoming masses. Values of the matrix
outside the indicated finite index range do not matter.

For m≥3, Borda is visible if and only if the tail masses are c(m−j) at
each rank j>1 for one c>0. Summing the omitted arithmetic progression
gives scaled demand n²−a(n−j)(n−j+1) for j>0, with a=nc/2. Conversely,
consecutive differences for j≥2 equal 2a(n+1−j), recovering that tail;
the first mass is fixed by the total. Thus `Band.Exceptional` is precisely
the scaled transportation question. `Band.limits` and `Band.realize` prove
the two directions of the prefix criterion, and `Band.threshold` gives
existence iff n≤4w+2, i.e. m≤4t−1. The final interface `Band.bandwidth_threshold`
uses unit row sums and the original m,t. It proves equivalence with
existence of an actual nonnegative banded matrix whose off-first column
sums are proportional to Borda with strictly positive factor.
The conversions from this finite row/column model to the generic
ordered candidate type (relabel in rank order, add the fixed self-response
and the final zero column) are coordinate identifications in the paper,
not extra assumptions about the observation game.

The derivation of rational finite electorates, counting of examples
and comparison with earlier work are in the paper and scripts, not
asserted as additional Lean theorems.
