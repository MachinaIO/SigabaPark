---
title: Fixed high-spark endpoints, a SAT circuit implication, and an advice-size obstruction
refs: [theorem:OpenProblems.HighSparkGapSVP_V2.exists_polybit_high_spark_reduction, theorem:OpenProblems.HighSparkGapSVP_V2.endpoints_and_sat_circuit_lift, theorem:OpenProblems.HighSparkGapSVP_V2.coprime_advice_exceeds_modulus]
tags: [high-spark, gapsvp, finite-field-circuits]
---

Fix a shape with `4 ≤ n ≤ c`. Both promise endpoints exist for the same prime `q ≤ 2^(8(n+c+1))` and the same dimensions. Use `N=4n`, `m=2n`, `k=n`, `τY=4n` and `τN=8n`.

The first `n` columns are Vandermonde moments of `4n` distinct residues. Any dependency supported on at most `n` rows vanishes, by restricting to the square Vandermonde system on its support. Pigeonhole gives a nonzero dependency `g` on all moments. Scale each row where `g` is nonzero by its coefficient in `g`, and every other row by one. The support indicator of `g` is now an integer dependency of norm at most `4n`. Use zeroes in the remaining `n` columns to obtain the YES matrix.

For the NO matrix, keep the same scaled moments. Partition the rows into groups of four. Each group gets its own column with digits weighted by `1,B,B²,B³`, where `B=2^(n+4)>8n`. Bertrand's postulate supplies a common prime `B⁴ < q ≤ 2B⁴` satisfying the bit bound above. For an integer relation of norm at most `8n`, each coefficient has absolute value strictly below `B`. Its group sum has absolute value below `B⁴`, so a zero residue is an exact zero. Reduction modulo `B` and division by `B` then force each digit to vanish. Thus the NO matrix has no short nonzero relation.

Suppose a circuit over this prime decides SAT on the given shape using at most `32(n+c+1)⁴` small-constant gates. For each matrix entry, append a binary construction of the NO value and the difference between the YES and NO values. Adding the product of the difference and the SAT bit to the NO value selects the correct entry. The full circuit respects the card's bound of `64(n+c+1)⁴`. Consequently any refutation at a specific shape must exclude every SAT-decision wire up to the stated half-budget for at least one permitted prime. This is a finite nonuniform circuit implication. A circuit deciding SAT within that budget, or another reduction using the lattice witness directly, remains to be supplied.

A separate counting argument limits the coprime-advice method. There are at least `n^c` distinct satisfiable formulas: in each clause repeat any one positive variable three times. If a positive integer is divisible by a pairwise coprime factor of size at least two for each such formula, it is at least `2^(n^c)`. This exceeds `2^(8(n+c+1))` throughout the allowed regime, barring schemes requiring this positive integer to be represented below the modulus.
