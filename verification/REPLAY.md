# Verification record

## What the paper answers

Micha and Varsamis, [ICML 2025](https://proceedings.mlr.press/v267/micha25a.html), [§7, first question](https://raw.githubusercontent.com/mlresearch/v267/main/assets/micha25a/micha25a.pdf#page=9). For each fixed, known, common admissible kernel, the experiment gives exact response probabilities for every queried candidate. The classifications apply to any positional maximizer (including a fixed known priority among maximizers) and to the strict Condorcet winner under a promise of existence. They do not predict an arbitrary hidden-profile tie-break or an arbitrary completion when no such winner exists.

The bandwidth theorem asks an **existence** question, not a universal one. For each integer m ≥ 3 and 1 ≤ t < m, some admissible kernel has visible Borda if and only if m ≤ 4t−1. In rank coordinates this means that its off-diagonal column totals satisfy Pᵢ=c(m−i) for every i>1 with one c>0. The seven-candidate example at t=2 is not monotone with distance, as permitted by the stated §2 support axioms. The other §7 questions, involving heterogeneous, hybrid or strategic feedback, are not covered. Neither is estimation from finite samples.

## Evidence

- The main theorem and bandwidth threshold are proved in the [manuscript](../paper/main.pdf). The [formalization map](../FORMALIZATION.md) specifies the coordinate identifications and the statements proved. The derivation for rational finite electorates and the bibliographic comparison remain paper arguments.
- [Source comparison](../CROSSWALK.md) and [search record](../SCREENING.md): original proceedings and preprint, publicly accessible work and later papers, repository searches, and file-content searches. No matching answer was identified in the materials examined. This is not a certificate of priority.
- An independent review of an earlier manuscript checked the mathematical argument against the proceedings model and tested 40,895 nonempty column subsets for 65 pairs (m,t) through twelve candidates. The review distinguished the strict-winner promise, score-based ties and zero probabilities inside a permitted band. The present text makes those restrictions explicit. That review was not a Lean build or an independent certification of the final archive.
- The four exact-arithmetic tests and their expected records are byte-identical to the tested versions in that manuscript package. Together they exercise 3,965 profile evaluations, 346,686 feedback coefficients, 4,949 bandwidth pairs and 66 independent observation matrices. Counts refer to test cases, not distinct populations. Run `bash verification/replay.sh --python` to check the JSON files.
- The final Lean proofs were first compiled unit by unit. A second run then compiled fresh copies of all twelve project units and the aggregate in an empty output directory. Only the pinned dependencies were prebuilt. These are two author-side checks, not two independent referee builds.

## Lean replay

- Lean v4.33.1, x86_64 Linux, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Mathlib v4.33.1, commit `0df444a360eaa60ab8c11dca51a86af692955474`, with the pinned dependencies in [the manifest](../lean/lake-manifest.json).
- Invocation: `lean -j1 -DwarningAsError=true -o <fresh>/<unit>.olean <unit>.lean` for each unit in [the measured order](cold-replay.tsv), followed by `lean -j1 -DwarningAsError=true Probes.lean`. The output directory was first on the search path; no project build artifacts were on the dependency path. The supplied replay script performs those compilation and audit steps.
- Every cold command exited 0. The twelve units emitted no warnings or errors. Sum of measured process times: 155.038 s plus 11.707 s for the aggregate. Sampled peak resident set: 1,256,868 KiB. The measurements exclude gaps between invocations and dependency installation.
- All 108 distinct named theorem queries in [Probes.lean](../lean/Probes.lean) have [reports](axioms.txt). Both runs produced the same bytes; all 108 list exactly `propext`, `Classical.choice`, and `Quot.sound`. The reports' SHA-256 is `8b758530f78c83559d78d4de55adf0adc257aa0130e4a3617b74d60e3e6e6e53`. There are no proof placeholders, extra axioms or native decision shortcuts in the submitted Lean sources.
