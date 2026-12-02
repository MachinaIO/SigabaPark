---
title: A two-row high-spark reduction with unbounded arithmetic advice
refs: [theorem:OpenProblems.HighSparkGapSVP.exists_high_spark_reduction, solution:OpenProblems_HighSparkGapSVP_exists_high_spark_reduction/Sub_coprime_advice]
tags: [high-spark, gapsvp, nonuniform-complexity]
---

Fix the numbers of variables and clauses. Give each formula an injective integer index by encoding its literal indicators. Let `K` be the largest index and set `M = 12 K!`. For formula `φ` with index `i`, define `Xᵢ = 1 + M(i+1)`. Distinct indices give coprime integers. Indeed, for `i < j`, the difference `Xⱼ − Xᵢ` equals `M(j−i)`. Both `M` and `j−i` are coprime to `Xᵢ`, since `Xᵢ ≡ 1 mod M` and `j−i` divides `M`.

The advice integer `C` is `M` times the product of all `Xᵢ` indexed by satisfiable formulas. Use one column with two entries, `Xᵢ` and `C`. Set `τY = ⌊C/3⌋ + 1` and `τN = 2τY`. Choose a prime `q > (τN + 1)(maxᵢ Xᵢ + C + 1)`. Both entries are nonzero over the field, so every nonzero modular dependency has support two. The dimensions `N = 2`, `m = 1` and `k = 1` meet the card's spark and dimension bounds.

For a satisfiable formula, `Xᵢ` divides `C`. The integer relation `(C/Xᵢ, −1)` has norm at most `τY` since `Xᵢ ≥ 3`. For an unsatisfiable formula, `Xᵢ` is coprime to `C`. Suppose a modular relation `(a,b)` has norm at most `τN`. Its integer dot product has absolute value strictly below `q`, so the relation gives `aXᵢ + bC = 0` over the integers. Coprimality forces `C` to divide `a`. Since `|a| ≤ τN < C`, both coordinates must vanish.

Only the number of arithmetic gates is charged in the card. The family is nonuniform and its constants encode the characteristic function of satisfiability at each input shape. The proof gives neither a polynomial bit-length bound on the modulus and constants nor a polynomial-time algorithm for producing them. Its conclusion is the exact gate-count statement with gap two.
