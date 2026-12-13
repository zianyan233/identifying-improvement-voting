#!/usr/bin/env python3
"""Direct row-space check, independent of all indistinguishability witnesses.

Use the full list of permutations as matrix columns. Ranks are computed
over Q by gcd-normalized integral elimination: x <- pivot*x - x[p]*row.
No floating-point tolerances or modular rank estimates are involved.
"""
from itertools import product, permutations
from math import gcd, lcm
import json

if not __debug__:
    raise SystemExit("assertions must be enabled")


def reduce_row(row, pivots):
    x = list(row)
    for j, z in enumerate(x):
        if z == 0:
            continue
        if j not in pivots:
            g = gcd(*x)
            pivots[j] = [a // g for a in x]
            return
        pivot = pivots[j]
        x[:] = [pivot[j] * a - z * b for a, b in zip(x, pivot)]


def rank(rows):
    pivots = {}
    for row in rows:
        reduce_row(row, pivots)
    return len(pivots)


def families(m):
    # The first row is the self-response. This code uses zero-based ranks.
    if m <= 5:
        for targets in product(*(range(i) for i in range(1, m))):
            yield tuple(tuple(int(j == k) for k in range(m))
                        for j in (0,) + targets)
    for width in range(1, m):
        d = lcm(*range(1, width + 1))
        rows = [[d] + [0] * (m - 1)]
        for i in range(1, m):
            rows.append([d // min(width, i) if 0 < i-j <= width else 0 for j in range(m)])
        yield tuple(map(tuple, rows))
    for d in (m, 2 * m + 1):
        # A fully dense tail with column j>0 equal to (m-1-j)/d.
        rows = [[d] + [0] * (m - 1)]
        for i in range(1, m):
            rows.append([d - (i - 1)] + [int(j < i) for j in range(1, m)])
        yield tuple(map(tuple, rows))
    for seed in range(1, 4):
        rows = [[1] + [0] * (m - 1)]
        for i in range(1, m):
            rows.append([1 + (j*j + seed*i*j + i) % 7 if j < i else 0 for j in range(m)])
        d = lcm(*(sum(row) for row in rows))
        yield tuple(tuple(x * (d // sum(row)) for x in row) for row in rows)


def run():
    out = {'kernel_matrices': 0, 'all_ballot_columns': 0,
           'pair_identifiable': 0, 'pair_ambiguous': 0,
           'score_dimension_2': 0, 'score_dimension_3': 0}
    for m in range(2, 7):
        sig = tuple(permutations(range(m)))
        scores = [[int(s[0] == j) for s in sig] for j in range(m)]
        pair = [int(s[0] < s[1]) for s in sig]
        for p in sorted(set(families(m))):
            assert p[0][0] > 0 and sum(p[0]) == p[0][0]
            assert all(sum(r) == p[0][0] and min(r) >= 0 for r in p)
            assert not any(p[i][j] for i in range(1, m) for j in range(i, m))
            cols = [sum(p[i][j] for i in range(j+1, m)) for j in range(m)]
            vis = [[1] * m, [1] + [0] * (m - 1), cols]
            dim = rank(vis)
            borda = list(reversed(range(m)))
            visible_borda = rank(vis + [borda]) == dim
            feedback = [[p[s[u]][s[v]] for s in sig] for u in range(m) for v in range(m)]
            pivots = {}
            for row in feedback:
                reduce_row(row, pivots)
            initial = len(pivots)
            paired = pivots.copy()
            reduce_row(pair, paired)
            identifiable = len(paired) == initial
            assert identifiable == (m <= 3 and visible_borda)
            for row in scores:
                reduce_row(row, pivots)
            assert len(pivots) - initial == m - dim
            out['kernel_matrices'] += 1
            out['all_ballot_columns'] += len(sig)
            out['pair_identifiable' if identifiable else 'pair_ambiguous'] += 1
            out['score_dimension_' + str(dim)] += 1
    return out


if __name__ == '__main__':
    print(json.dumps(run(), sort_keys=True, indent=2))
