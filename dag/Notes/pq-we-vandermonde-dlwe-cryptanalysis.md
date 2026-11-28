---
title: Cryptanalysis of Hidden-Power Vandermonde Decomposed LWE (VandermondeDLWE)
refs: [definition:WE_CircuitSAT_Capped, definition:DecomposedLWE, definition:WE_VandermondeDLWE_Audit]
tags: [witness-encryption, cryptanalysis, decomposed-lwe, vandermonde, sis]
---

# Cryptanalysis of Hidden-Power Vandermonde Decomposed LWE (`VandermondeDLWE`)

**Target:** `AdvancedEncryption.WE.Assumptions.VandermondeDLWE.decision` (PR #272, `dag/Definitions/Def_WE_VandermondeDLWE.lean`) at `weCappedParams` (`k = 4096, q = 2^255 - 19, t = 4226, n = 1044480, m = 2088960, σ = 8192, σ̃ = 2^141`), and its inherited parameter gate `DecomposedLWE.H` (`dag/Definitions/Def_DecomposedLWE.lean`).

## Executive Verdict (Brutally Honest Summary)

1. **CRITICAL STRUCTURAL & PARAMETER-REGIME FINDING (Exact Short Right-Kernel Distinguisher on Shared `B`):**
   - For every fixed row `i ∈ [t]`, the `t - 1` off-diagonal blocks `y_{i,j} = sᵀ A_i B_j + e_{i,j}` (`j ≠ i`) share the public short integer matrices `B_j ∈ ℤ^{m × n}`.
   - Any exact integer right-kernel vector `v = (v_0, …, v_{t-1}) ∈ ℤ^{t·n}` satisfying `∑_j B_j v_j = 0` over `ℤ` **completely annihilates the entire signal `sᵀ A_i B_j`** (proved formally in `AdvancedEncryption.WE.VandermondeDLWE.Audit.kernel_annihilates_signal`), leaving pure residual noise `⟨e_i, v⟩ mod q`.
   - By Siegel's lemma (proved formally in `AdvancedEncryption.WE.VandermondeDLWE.Audit.siegel_kernel_exists`), at `weCappedParams` (`log₂(q / σ̃) = 114.0` bits of headroom), concatenating just `d = 100` blocks (`N = 100 n = 50 m`) guarantees the existence of a **ternary** (`v ∈ {-1, 0, 1}^N \ {0}`) exact integer kernel vector with residual noise `log₂(std) = 152.99 << 255.0 = log₂ q` (**102.01 bits of statistical separation**, distinguishing advantage `≈ 1` across all `t - d = 4126` remaining rows simultaneously!).
   - **Impact:** `VandermondeDLWE` (and `DecomposedLWE`) at `weCappedParams` is **statistically / non-uniformly broken with advantage `≈ 1`** (e.g., against `B`-preprocessing / CRS-reuse adversaries or a short-kernel oracle), and `DecomposedLWE.H` has a **missing parameter-regime constraint** because it only checks `2^128 · σ ≤ σ̃` without constraining `q / σ̃` against the short-kernel threshold.
2. **UNIFORM COMPUTATIONAL HARDNESS AT `weCappedParams` (`m = 2,088,960`):**
   - Against a **uniform** adversary given a fresh `B` at `weCappedParams`, finding a short vector in `ker_ℤ(B_cat)` from scratch is an exact integer SIS / subset-sum instance with `m = 2,088,960` equations.
   - Standard lattice reduction (BKZ-`β` on `ker_ℤ(B_sub)` over `m + r` columns) achieves `log₂(‖v‖₂) ≈ 767` bits even at `BKZ-1000` (far above the `115.3`-bit headroom `log₂(q / std_e)`).
   - Thus, for a **fresh** `B` at `m = 2,088,960`, the best uniform attack remains **Dual-LWE** on `C_{i,j} = A_i B_j` in dimension `k = 4096` (`BKZ-900` reaches `log₂(‖w‖₂) = 115.41`, ~238.5 PQ / ~262.8 classical Core-SVP bits). However, any smaller-`m` parameter point admitted by `DecomposedLWE.H` where LLL/BKZ finds `v` with `‖v‖₂ · std_e < q` is **broken in polynomial time** (verified experimentally on a toy instance with empirical advantage `1.0000`).

---

## 1. Exact Short Right-Kernel Attack on `[B_0 | ... | B_{t-1}]`

### 1.1 Algebraic Annihilation (Formalized in Lean 4)
Fix any row `i` and any subset of `d` off-diagonal blocks `j ∈ S ⊆ [t] \ {i}` (`N = d · n`). Write `u_i = sᵀ A_i ∈ ℤ_q^m`. The off-diagonal samples satisfy
$$y_{i,j} = u_i B_j + e_{i,j} \pmod q.$$
If `v ∈ ℤ^{t·n}` satisfies `∑_{j,l} B_{j,u,l} v_{j,l} = 0` in `ℤ` for all `u ∈ [m]` (`IsRightKernel p B v`), then:
$$\sum_{j,l} y_{i,j,l} v_{j,l} \equiv \sum_{j,l} e_{i,j,l} v_{j,l} \pmod q.$$
This identity holds identically for **all** `s`, `A_i`, and `r`, and is machine-checked in `Thm_AdvancedEncryption_WE_VandermondeDLWE_Audit_kernel_annihilates_signal`.

### 1.2 Siegel Pigeonhole Bounds at `weCappedParams`
For `B_cat = [B_{j_1} | … | B_{j_d}] ∈ ℤ^{m × N}` with entries bounded by `|B_{u,c}| ≤ S` (union-bound Gaussian tail `S = ⌈σ √(ln(2mN)/π)⌉`), `siegel_kernel_exists` guarantees a nonzero `v ∈ [-K, K]^N` whenever `(2 N S K + 1)^m < (K + 1)^N`.

At `weCappedParams` (`m = 2,088,960`, `n = 1,044,480`, `σ = 8192`, `std(B) = 3268.14`, `σ̃ = 2^{141}`, `log₂(std(e)) = 139.67`, `log₂ q = 255.00`):

| Blocks `d` | Columns `N = d·n` | Ratio `N/m` | Entry bound `S` | `log₂(Siegel K)` | `log₂(std_resid)` | Gap below `q` (bits) |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 3,133,440 | 1.5 | 25,401 | 74.42 | 224.89 | **30.11** |
| 4 | 4,177,920 | 2.0 | 25,522 | 37.63 | 188.31 | **66.69** |
| 5 | 5,222,400 | 2.5 | 25,615 | 25.31 | 176.14 | **78.86** |
| 10 | 10,444,800 | 5.0 | 25,902 | 9.74 | 161.08 | **93.92** |
| 20 | 20,889,600 | 10.0 | 26,186 | 4.39 | 156.22 | **98.78** |
| 50 | 52,224,000 | 25.0 | 26,558 | 1.58 | 154.08 | **100.92** |
| 100 | 104,448,000 | 50.0 | 26,835 | **0.00 (`K=1`, ternary!)** | 152.99 | **102.01** |
| 4225 | 4,412,928,000 | 2112.5 | 28,286 | **0.00 (`K=1`, ternary!)** | 155.69 | **99.31** |

Every single row `i ∉ S` yields an independent sample `⟨y_i, v⟩ mod q` concentrated within `2^{153}` of `0` under `realLaw`, vs uniform on `[-q/2, q/2]` (`q/2 ≈ 2^{254}`) under `idealLaw` — giving distinguishing advantage `1 - 2^{-100 · (t - d)} ≈ 1`.

### 1.3 Concrete Toy Experiment (LLL Kernel Recovery)
We implemented the full end-to-end attack in Python on a toy instance (`k = 2, m = 12, n = 4, d = 6, N = 24, q = 2^{31} - 1, σ = 8, σ̃ = 1024`, `max|B| = 11`, Siegel `K = 527`):
- Embedding `[W · B_catᵀ | I_N]` with `W = 10^6` and running pure-Python LLL recovered 12 exact `ℤ`-kernel vectors, the shortest having `‖v‖_∞ = 6` and `‖v‖₂ = 16.16`.
- Over 200 real vs 200 ideal trials with threshold `65,997` (vs `q/2 = 1,073,741,823`):
  - **Real law:** `max |stat| = 19,928`, pass rate `200 / 200`.
  - **Ideal law:** `min |stat| = 4,751,779`, pass rate `0 / 200`.
  - **Empirical distinguishing advantage:** **`1.0000`**.

### 1.4 Uniform BKZ Cost on `ker_ℤ(B_sub)` vs Dual-LWE at `weCappedParams`
For a uniform adversary on a fresh `B` at `weCappedParams`, selecting `m + r` columns of `B` yields a kernel lattice `L = ker_ℤ(B_sub)` of rank `r` and volume `det(L) ≈ (√(m+r) · std(B))^m`. Optimizing `r` for BKZ-`β` root Hermite factor `δ_0`:

| Attack | BKZ-`β` | `δ_0` | Optimal rank / samples | `log₂(‖v‖₂)` | `log₂(std_resid)` | Target (`log₂ q`) |
|---|---:|---:|---:|---:|---:|---:|
| `ker_ℤ(B_sub)` | 2 (LLL) | 1.0219 | `r = 38,495` | 2407.0 | 2546.7 | 255.0 |
| `ker_ℤ(B_sub)` | 200 | 1.0063 | `r = 71,496` | 1296.3 | 1436.0 | 255.0 |
| `ker_ℤ(B_sub)` | 500 | 1.0036 | `r = 94,517` | 980.7 | 1120.4 | 255.0 |
| `ker_ℤ(B_sub)` | 1000 | 1.0022 | `r = 120,865` | 767.1 | 906.8 | 255.0 |
| **Dual-LWE (`C = A_i B_j`)** | **900** | **1.002212** | `M = 18,100` | **115.41** | **255.08** | **255.0** |
| **Dual-LWE (`C = A_i B_j`)** | **950** | **1.002124** | `M = 18,472` | **113.09** | **252.76** | **255.0** |

Thus, at `m = 2,088,960`, uniform BKZ on `ker_ℤ(B_sub)` does **not** beat Dual-LWE (`~238.5` PQ / `~262.8` classical Core-SVP bits), **provided `B` is freshly sampled per instance and no non-uniform advice on `B` is available**.

---

## 2. Parameter-Regime Gap in `DecomposedLWE.H` & Repaired Regime

In `dag/Definitions/Def_DecomposedLWE.lean`, `DecomposedLWE.H` checks:
- `p.q.Prime`, `2 * k * logq ≤ m`, `k * logq * clog m ≤ σ²`, `2^128 * σ ≤ σ̃`, `0 < σ`, `1 ≤ t`.

It **omits** any lower bound tying `σ̃` to `q` (compare Abram–Malavolta–Roy's conjecture `σ̃ = m σ q / α`, where `q / σ̃` is bounded by the base LWE modulus-to-noise ratio `α / (m σ)`). Because `q` can be arbitrarily larger than `σ̃`:
1. **Statistical / preprocessing vulnerability:** Whenever `√(N) · K_Siegel · σ̃ ≪ q` (which holds whenever `t ≥ 3` and `log₂(q / σ̃) > 85` at `m = 2n`), a short exact right-kernel vector exists and distinguishes with advantage `≈ 1`.
2. **Repaired parameter regime:**
   - To rule out even **non-uniform / `B`-preprocessing** short-kernel distinguishers, one must enforce `√(t · n) · σ̃ ≥ q` (making `q / σ̃` small, which leaves almost no noise headroom for homomorphic evaluation in WE!).
   - To rule out **uniform BKZ-`β`** short-kernel attacks at target security `λ` (blocksize `β ≈ λ / 0.265`), `DecomposedLWE.H` must enforce:
     $$2 \sqrt{m \cdot \log_2(\sqrt{m} \cdot \sigma / \sqrt{2\pi}) \cdot \log_2 \delta_0(\beta)} > \log_2(q / (\sigmã / \sqrt{2\pi})).$$
   At `weCappedParams`, the LHS is `~767` bits (for `β = 1000`) while the RHS is `115.3` bits, so `weCappedParams` survives *uniform* BKZ on `B` only because `m = 2,088,960` is enormous — while remaining completely vulnerable to non-uniform / CRS-reuse short-kernel attacks.

---

## 3. Vandermonde-Specific Attack Vectors (`r^i · sᵀ G`)

We also evaluated attacks targeting the hidden Vandermonde powers `r^i` on the diagonal blocks `y_{i,i} = sᵀ A_i B_i + r^i sᵀ G + e_{i,i}`:
1. **`r = 0` degeneracy:** `Pr[r = 0] = 1/q ≈ 2^{-255}` (negligible; at `r = 0`, `0^0 = 1` preserves `i = 0` and zeroes `i ≥ 1`).
2. **Gadget-annihilating linear operator (`D_G`):** Because `G = I_k ⊗ (1, 2, …, 2^{254})`, taking `y_{i,i,(a,b+1)} - 2 y_{i,i,(a,b)} (mod q)` cancels `r^i sᵀ G` identically for all `i` without knowing `r`, yielding `t` extra off-diagonal LWE samples with error width `√5 · σ̃` (strictly weaker than the `t(t-1)` existing off-diagonal blocks).
3. **Hankel / Vandermonde diagonal syzygies:** Testing algebraic relations among `r^i sᵀ G` across `i` requires first isolating `r^i sᵀ G` from `sᵀ A_i B_i`. Any linear functional canceling `sᵀ A_i B_i` must lie in `ker_ℤ(B_i)` (impossible since `B_i ∈ ℤ^{m × n}` has `m = 2n > n`, generically full column rank!) or `ker_q(A_i B_i)` (Dual-LWE in dimension `k = 4096`). Thus the diagonal Vandermonde terms do not appear to open a faster uniform attack than Dual-LWE or the off-diagonal shared-`B` kernel attack.

---

## 4. Formalized Artifacts in PR #273

- `dag/Definitions/Def_WE_VandermondeDLWE_Audit.lean` (`.json`): defines `offDiagSample`, `IsRightKernel`, `kernelLinearTest`, and `kernelNoiseSum` (importable directly on `main`).
- `dag/Theorems/Thm_AdvancedEncryption_WE_VandermondeDLWE_Audit_kernel_annihilates_signal.lean` + `Sub_exact.lean`: proves exact cancellation of `sᵀ A_i B_j` under any integer right-kernel vector `v` of `B`.
- `dag/Theorems/Thm_AdvancedEncryption_WE_VandermondeDLWE_Audit_siegel_kernel_exists.lean` + `Sub_exact.lean`: proves Siegel's lemma via Mathlib pigeonhole (`Fintype.exists_ne_map_eq_of_card_lt`), establishing the exact existence of short integer right-kernel vectors.
