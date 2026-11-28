---
title: Quantitative boundary analysis for GapMDC-LWE witness encryption and comparison with MinRank-LWE
refs: [definition:WE_GapMDCLWE, theorem:AdvancedEncryption.WE.GapMDCLWE.honest_weight_cancel, theorem:AdvancedEncryption.WE.GapMDCLWE.minkowski_dual_bound, solution:AdvancedEncryption_WE_GapMDCLWE_honest_weight_cancel/Sub_exact, solution:AdvancedEncryption_WE_GapMDCLWE_minkowski_dual_bound/Sub_exact, note:pq-we-rank-gap-lattice-barriers, note:pq-we-fixed-gap-frontend]
tags: [witness-encryption, coding, lwe, gapmdc, barrier]
---

## Overview

This note analyzes code-based witness encryption (WE) from the Gap Minimum Distance of a Code (GapMDC) problem combined with LWE / LPN encodings, following Jin (ePrint 2026/2063) and Brakerski–Iluz–Ostrovsky–Wichs (BIOW20). In the core encoding (`definition:WE_GapMDCLWE`), a statement compiles to a public code matrix `H ∈ Z_q^{N × m}` whose dual code `{w ∈ Z^N : w^T H = 0 (mod q)}` has a low-Hamming-weight codeword `w` of weight at most `d_Y` on YES instances, and minimum nonzero dual weight at least `d_N` on NO instances. Encryption publishes noisy codewords `Y = H Z + E (mod q)` for secret `Z ∈ Z_q^{m × n}` and small error `E ∈ Z^{N × n}`.

Two foundational facts are formalized in Lean in this PR:

1. **Honest weight cancellation (`theorem:AdvancedEncryption.WE.GapMDCLWE.honest_weight_cancel`)**: Any dual codeword `w` cancels the `H Z` signal exactly, yielding `dualTest w (codeEncY H Z E) l = (∑_i w_i E_{i,l} mod q)`, and if `|w_i| ≤ B_w` and `|E_{i,l}| ≤ B_e` for all `i`, then the integer residual satisfies `|∑_i w_i E_{i,l}| ≤ hammingWt(w) · B_w · B_e`.
2. **Minkowski / pigeonhole dual bound (`theorem:AdvancedEncryption.WE.GapMDCLWE.minkowski_dual_bound`)**: For every `H ∈ Z_q^{N × m}` with `q > 0` and every `K ∈ ℕ` satisfying `q^m < (K + 1)^N`, there unconditionally exists a nonzero dual codeword `w ∈ [-K, K]^N`. Thus avoiding short low-norm dual codewords on NO instances forces `(m / N) log_2(q) ≥ log_2(K + 1)`.

## 1. Quantitative LPN / LWE Weight-Gap Trade-off

On a YES instance with a binary or ternary dual codeword (`B_w = 1`, `hammingWt(w) ≤ d_Y`) and independent Gaussian / sub-Gaussian LWE noise `E_{i,l}` of parameter `σ`, honest threshold decryption of `0` vs `⌊q/2⌋` requires `Pr[|N(0, d_Y σ^2)| ≥ q/4] ≤ δ`, i.e.:

`q / (√d_Y · σ) ≥ C_dec(δ) = 4 √(2 (log_2(1/δ) + 1) ln 2)`.

(Deterministically, `honest_weight_cancel` requires `4 d_Y B_w B_e < q`.)

Conversely, if one attempts to rely on **statistical** noise drowning on NO instances (so that `w^T E mod q` is within total variation `δ` of uniform on `Z_q` for every dual codeword of weight `≥ d_N`), the modular Gaussian smoothing condition `2 exp(-2 π^2 d_N σ^2 / q^2) ≤ δ` requires:

`√d_N · σ / q ≥ c_smooth(δ) = √((log_2(1/δ) + 1) ln 2 / (2 π^2))`.

Combining the two inequalities yields a sharp lower bound on the required weight gap `d_N / d_Y`:

| Failure / TV bound `δ` | `C_dec(δ)` | `c_smooth(δ)` | Minimum statistical gap `d_N / d_Y ≥ (C_dec · c_smooth)^2` | `√(d_N / d_Y)` |
| --- | ---: | ---: | ---: | ---: |
| `2^-40` | `30.16` | `1.200` | `1,309.3` | `36.18` |
| `2^-80` | `42.39` | `1.687` | `5,110.2` | `71.49` |
| `2^-128` | `53.49` | `2.128` | `12,961.4` | `113.85` |

To see how this interacts with Prange Information Set Decoding (ISD) on the dual code of dimension `k_dual = N - m`, the Minkowski bound `log_2(K + 1) > (m/N) log_2(q)`, and the `√(N / log_2 N)` SZK threshold, the table below evaluates five concrete `(q, N, m, d_Y, d_N)` parameter sets at `σ = 3.2` (with deterministic tail `B_e = 10 σ`, `B_w = 1`):

| Regime | `N` | `m` (`m/N`) | `log_2 q` | `d_Y` | `d_N` | Gap `d_N/d_Y` | `√(N/log_2 N)` | Minkowski `log_2(K+1)` | `m log_2 q` vs ternary vol `log_2(C(N,d_N) 2^{d_N})` | Prange ISD (`d_Y` / `d_N`) | `q / (4 √d_Y σ)` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Toy / small-gap | 1,024 | 512 (0.50) | 16 | 10 | 200 | 20.0 | 10.1 | `> 8.0` | 8,192 vs 924.6 bits | `2^6.7` / `2^226.8` | `1,619` |
| Moderate-gap | 4,096 | 2,048 (0.50) | 20 | 8 | 1,024 | 128.0 | 18.5 | `> 10.0` | 40,960 vs 4,340.9 bits | `2^5.0` / `2^1263.7` | `28,963` |
| Hard-ISD | 16,384 | 8,192 (0.50) | 24 | 16 | 4,096 | 256.0 | 34.2 | `> 12.0` | 196,608 vs 17,380.9 bits | `2^12.0` / `2^5086.7` | `327,680` |
| Large-gap (SZK zone) | 65,536 | 32,768 (0.50) | 28 | 16 | 16,384 | 1,024.0 | 64.0 | `> 14.0` | 917,504 vs 69,543.8 bits | `2^12.0` / `2^20384.6` | `5,242,880` |
| High-rate low-`q` | 8,192 | 6,144 (0.75) | 14 | 12 | 1,024 | 85.3 | 25.1 | `> 10.5` | 86,016 vs 5,470.7 bits | `2^3.0` / `2^450.4` | `369.5` |

Key takeaways from the table:
* **Minkowski vs. code rate**: Whenever `m / N` drops below `1 / log_2(q)`, `minkowski_dual_bound` with `K = 1` guarantees a nonzero ternary dual codeword `w ∈ {-1, 0, 1}^N` unconditionally, collapsing NO-instance soundness. Keeping `m / N ≥ 0.5` pushes the guaranteed Minkowski box to `K ≥ 2^{0.5 log_2 q}` (e.g., `K ≥ 2^12` at `log_2 q = 24`), so short low-weight dual codewords are avoided in random codes (`m log_2 q ≫ log_2(C(N, d_N) 2^{d_N})`).
* **ISD asymmetry**: Prange ISD easily finds a weight-`d_Y` codeword on YES instances (`2^5`–`2^12` operations when `d_Y ∈ [8, 16]`)—which is benign for WE soundness, because WE only requires hiding on NO instances, where Prange ISD for weight `d_N` exceeds `2^226` to `2^20384`. However, any reduction to NP-complete SAT must ensure `d_Y` is large enough that finding a YES witness does not trivially break the NP frontend, and that no structured low-weight dual codewords leak in the NO case.
* **SZK collapse**: Every parameter set whose gap `d_N / d_Y` approaches the statistical noise-drowning threshold (`≥ 1,309` for `δ = 2^-40`) vastly exceeds the `√(N / log_2 N)` SZK boundary (`10`–`64`), confirming that statistical NO-instance hiding is incompatible with NP-completeness.

## 2. Jin's Sub-exponential Karp–Levin Blowup vs. the `2^100` Cap and Fixed-Gap Search

Jin (ePrint 2026/2063) achieves GapMDC-based WE via a sub-exponential Karp–Levin reduction whose instance blowup scales as `exp(2^{√(log s) · (log log s)^c})` for a circuit of size `s` and a constant `c = O(1)`. Evaluating this blowup at the benchmark circuit size `s = 4096` (`log_2 s = 12.0000`, `log_2 log_2 s = 3.5850`; `ln s = 8.3178`, `ln ln s = 2.1184`):

| Exponent `c` | Base-2: `log_2(exp(2^{√(log_2 s) (log_2 log_2 s)^c}))` | Base-`e`: `log_2(exp(2^{√(ln s) (ln ln s)^c}))` | Status vs. `2^100` cost cap |
| ---: | ---: | ---: | --- |
| `0.0` | `15.92` | `10.65` | Below `2^100` |
| `0.5` | `136.02` | `26.47` | Base-2 exceeds `2^100` |
| `1.0` | `7,898.93` | `99.62` | Base-2 far exceeds `2^100`; base-`e` at cap |
| `1.5` | `1.73 × 10^7` | `685.52` | Both exceed `2^100` |
| `2.0` | `3.64 × 10^13` | `11,356.44` | Both vastly exceed `2^100` |

Even for modest polylogarithmic factors `c ≥ 1` (standard in Karp–Levin / PCP-based GapMDC reductions), the resulting code dimension and encryption cost exceed the `2^100` feasibility cap at `s = 4096`—and in the base-2 parameterization even `c = 0.5` already reaches `2^136`. By contrast, Praxis-style fixed-gap polynomial frontends (`note:pq-we-fixed-gap-frontend`, using Fenzi–Weissenberg's intermediate binary linear system) keep the matrix size polynomial (`(N + 1)^C Γ^{1 + 1/a}`) with a fixed matrix `H` and instance-dependent syndrome `y`, avoiding the sub-exponential blowup at the cost of requiring a direct average-case noisy-secret hardness assumption on that structured matrix.

## 3. Comparison: GapMDC-LWE vs. MinRank-LWE

Comparing GapMDC-LWE directly against the Hair–Sahai MinRank-LWE lattice analogue (`note:pq-we-rank-gap-lattice-barriers`, PR #280 / #283) isolates one genuine advantage and two shared fundamental barriers:

* **What GapMDC-LWE fixes (small witness norm)**: In MinRank-LWE, a witness yields linear combination coefficients `(a, u)` satisfying `∑ a_j M_j = u v^T` over `Z_q`. Over `Z_q` without an explicit norm guarantee, `(a, u)` can have arbitrary entries up to `q/2`, causing the LWE error `∑ a_j e_j` to wrap modulo `q` and breaking honest decryption unless `(a, u)` is artificially constrained to be short. In GapMDC-LWE, the witness is natively a **binary or ternary low-Hamming-weight dual codeword `w`** (`|w_i| ≤ B_w = 1`, `hammingWt(w) ≤ d_Y`), so `honest_weight_cancel` bounds the residual noise cleanly by `d_Y · B_w · B_e` with no unbounded-multiplier pitfall.
* **Shared Barrier 2 (SZK collapse under statistical hiding)**: Exactly as in MinRank-LWE (`note:pq-we-rank-gap-lattice-barriers`, Barrier 2), choosing noise `σ` large enough to exceed the smoothing parameter of the NO-instance dual lattice puts the language in `SZK ⊆ AM ∩ coAM`, ruling out NP-complete statements unless the polynomial hierarchy collapses. Therefore, GapMDC-LWE must operate in the intermediate computational regime (`√N / σ ≪ d_N ≪ q / σ`) where NO instances still admit dual vectors that do not statistically drown the noise.
* **Shared Barrier 3 (statement-dependent `H`)**: In GapMDC-LWE, the public code matrix `H` is deterministically compiled from the NP statement `φ`. Standard LWE / LPN security assumes a *uniformly random* public matrix `H` sampled independently of any adversarial instance; it does not automatically transfer to a statement-dependent structured `H` (nor does minimum dual distance `d_N` alone imply computational indistinguishability of `H Z + E`, as also demonstrated by the repeated-unit-column counterexample in `note:pq-we-fixed-gap-frontend`). Bridging Barrier 3 requires either a falsifiable structured-matrix LWE/LPN assumption or a reduction that decouples the statement from the public matrix (such as fixing `H` and encoding the instance solely in a target syndrome).
