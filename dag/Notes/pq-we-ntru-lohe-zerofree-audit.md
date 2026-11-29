---
title: Cryptanalysis Audit of Zero-Free NTRU-LOHE: Exact Collapse to Correlated-Noise Ring-LWE and Overstretched NTRU Regimes
refs: [definition:WE_NTRU_LOHE, theorem:AdvancedEncryption.WE.NTRU_LOHE.ntru_zerotest_honest_cancel, solution:AdvancedEncryption_WE_NTRU_LOHE_ntru_zerotest_honest_cancel/Sub_exact, theorem:AdvancedEncryption.WE.NTRU_LOHE.ntru_single_ct_collapse, solution:AdvancedEncryption_WE_NTRU_LOHE_ntru_single_ct_collapse/Sub_exact]
tags: [cryptanalysis, ntru, lohe, witness-encryption, lattice]
---

# Cryptanalysis Audit of Zero-Free NTRU-LOHE

## 1. Scheme Structure and Formalized Algebraic Identities

Zero-Free NTRU-LOHE encodes a witness/attribute vector $x = (x_1, \dots, x_N) \in R_q^N$ over a commutative ring $R$ (instantiated concretely as $R_q = \mathbb{Z}_q[X]/(X^d + 1)$ or $\mathbb{Z}_q$) using an invertible small NTRU denominator $f \in R^\times$ (with inverse $f^{-1}$), a secret scalar $z \in R$, small noise elements $g_i \in R$, and a public zero-test key $p_{\mathrm{zt}} = h \cdot f$ for a small secret $h \in R$:

$$c_i = (g_i + z \cdot x_i) \cdot f^{-1}, \qquad p_{\mathrm{zt}} = h \cdot f.$$

We formalized this algebraic interface over an arbitrary `[CommRing R]` in `definition:WE_NTRU_LOHE` (`AdvancedEncryption.WE.NTRULOHE`) and proved two exact, sorry-free theorems:

1. **Honest Zero-Test Cancellation** (`theorem:AdvancedEncryption.WE.NTRU_LOHE.ntru_zerotest_honest_cancel`, proved in `solution:AdvancedEncryption_WE_NTRU_LOHE_ntru_zerotest_honest_cancel/Sub_exact`):
   For any `[CommRing R]`, $f \cdot f^{-1} = 1$, and any linear relation $\sum_{i=1}^N w_i x_i = 0$,
   $$p_{\mathrm{zt}} \cdot \left(\sum_{i=1}^N w_i c_i\right) = h \cdot \left(\sum_{i=1}^N w_i g_i\right).$$
   Honest evaluation cancels both $f^{-1}$ and $z$, leaving a small noise polynomial whose infinity norm must stay well below $q/2$.

2. **Single-Ciphertext Collapse to Correlated-Noise Worst-Case Ring-LWE** (`theorem:AdvancedEncryption.WE.NTRU_LOHE.ntru_single_ct_collapse`, proved in `solution:AdvancedEncryption_WE_NTRU_LOHE_ntru_single_ct_collapse/Sub_exact`):
   For every individual ciphertext $c_i$ and any `[CommRing R]` with $f \cdot f^{-1} = 1$,
   $$y_i := p_{\mathrm{zt}} \cdot c_i = x_i \cdot (h \cdot z) + h \cdot g_i.$$
   Because $p_{\mathrm{zt}}$ is public, any adversary can multiply every ciphertext $c_i$ individually by $p_{\mathrm{zt}}$ without knowing any honest witness or linear relation $w$. This immediately yields a direct worst-case Ring-LWE instance $y_i = x_i \cdot Z' + e'_i$ with effective secret $Z' = h \cdot z$ and **correlated noise** $e'_i = h \cdot g_i$ sharing the fixed secret factor $h$ across all $N$ ciphertexts.

## 2. Numerical Verification and Cryptanalytic Audit

We ran a numerical audit over the cyclotomic ring $R_q = \mathbb{Z}_q[X]/(X^d + 1)$ (`d = 32, q = 65537, N = 16`, 20 random trials with invertible small $f$, small $h, g_i$, uniform $z$, and linearly dependent $x_i$):

- **Exactness:** Both `ntru_zerotest_honest_cancel` and `ntru_single_ct_collapse` hold with `max_err = 0` across all 20 trials and all $N$ ciphertexts.

### 2.1 Overstretched NTRU / ABD16 Subfield Attack Boundary

Zero-test correctness requires $\|h \cdot \sum_{i=1}^N w_i g_i\|_\infty \ll q/2$. Under a Gaussian heuristic with tail factor $t = 12$ and weight scale $\tau_Y$, correctness requires
$$q_{\mathrm{corr},G} \ge 2 t \sqrt{N} \, d \, \tau_Y \, \sigma_h \sigma_g,$$
and under a worst-case norm bound ($B_h = 6\sigma_h$, $B_g = 6\sigma_g$),
$$q_{\mathrm{corr},WC} \ge 2 d^2 N \tau_Y B_h B_g.$$
Comparing against the Albrecht–Bai–Ducas (ABD16, CRYPTO 2016) overstretched NTRU subfield-attack onset thresholds $q_{\mathrm{ABD16},d^2} = d^2 \sigma_f^2$ and $q_{\mathrm{ABD16},d^3} = d^3 \sigma_f^2$ (for $\sigma_f = \sigma_h = \sigma_g = 3.2$):

| $d$ | $N$ | $\tau_Y$ | $\log_2(q_{\mathrm{corr},G})$ | $\log_2(q_{\mathrm{corr},WC})$ | $\log_2(d^2 \sigma_f^2)$ | $\log_2(d^3 \sigma_f^2)$ | Regime |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| 512 | 64 | $1$ | 19.94 | 33.53 | 21.36 | 30.36 | Standard ($< d^2$) |
| 512 | 1024 | $10$ | 25.26 | 40.85 | 21.36 | 30.36 | Borderline ($d^2 \dots d^3$) |
| 1024 | 1024 | $10^2$ | 29.58 | 46.17 | 23.36 | 33.36 | Borderline ($d^2 \dots d^3$) |
| 1024 | 4096 | $2^{16}$ | 39.94 | 57.53 | 23.36 | 33.36 | Overstretched ($> d^3$) |
| 2048 | 4096 | $2^{24}$ | 48.94 | 67.53 | 25.36 | 36.36 | Overstretched ($> d^3$) |
| 4096 | 16384 | $2^{32}$ | 58.94 | 79.53 | 27.36 | 39.36 | Overstretched ($> d^3$) |

Thus, whenever the linear evaluation weights $\tau_Y$ or noise-flooding factors push $q$ into the super-polynomial or large-polynomial regime, Zero-Free NTRU-LOHE enters the ABD16 overstretched NTRU regime where subfield lattice attacks recover short NTRU relations $(h, f)$ faster than generic lattice reduction.

### 2.2 Correlated-Noise Spectral Bias (`e'_i = h * g_i` vs i.i.d. `e_i`)

Even when $q$ remains polynomial (below the ABD16 threshold), the collapsed samples $y_i = x_i Z' + e'_i$ have correlated noise $e'_i = h \cdot g_i$ whose covariance matrix is $\sigma_g^2 \cdot \mathrm{Rot}(h)\mathrm{Rot}(h)^T$ rather than $\sigma^2 I_d$. In the canonical (negacyclic DFT) embedding $\sigma_k$,
$$\mathbb{E}\bigl[|\sigma_k(h \cdot g_i)|^2\bigr] = |\sigma_k(h)|^2 \cdot d \cdot \mathrm{Var}(g_j),$$
whereas i.i.d. noise $e_i$ of matched total variance has a flat power spectrum across all $k \in \{0, \dots, d-1\}$.

Empirical measurement (`d = 32`, 4000 samples, uniform $h, g_i \in [-2, 2]^d$, $\|h\|_2^2 = 58$, $\mathrm{Var}(g_j) = 2.0$, matched i.i.d. $\sigma = 10.7703$):

- **Correlated noise $e'_i = h \cdot g_i$:** spectral coefficient of variation $\mathrm{CV}_{\mathrm{corr}} = 1.1647$, max/min spectral power ratio $= 92.62\times$.
- **Matched i.i.d. noise $e_i$:** spectral coefficient of variation $\mathrm{CV}_{\mathrm{iid}} = 0.0153$, max/min spectral power ratio $= 1.06\times$.
- **Spectral leakage ratio:** $\mathrm{CV}_{\mathrm{corr}} / \mathrm{CV}_{\mathrm{iid}} = 76.37\times$.
- **Direct recovery of $|\sigma_k(h)|^2$:** Estimating $|\sigma_k(h)|^2$ from the empirical second-order spectrum achieves Pearson correlation $r = 0.999921$ and mean relative error $1.18\%$ (with true $|\sigma_k(h)|^2 \in [2.56, 242.45]$).

Consequently, any cancelled linear combinations (or second-order statistics of $e'_i$) directly leak the power spectrum $|\sigma_k(h)|^2$ of the secret zero-test factor $h$, exposing $h$ to phase-retrieval / Gram-matrix lattice recovery attacks.

## 3. Verdict

**Zero-Free NTRU-LOHE is strictly weaker than direct worst-case Ring-LWE ($Y = X Z + E$).**

1. **Public single-ciphertext collapse:** Multiplying each ciphertext $c_i$ by the public zero-test key $p_{\mathrm{zt}}$ deterministically reduces Zero-Free NTRU-LOHE to worst-case Ring-LWE $y_i = x_i (h z) + h g_i$ (`ntru_single_ct_collapse`), so Zero-Free NTRU-LOHE can never be harder than worst-case Ring-LWE with the same modulus $q$ and noise scale.
2. **Strictly more attack surface:** Beyond the collapsed Ring-LWE instance, Zero-Free NTRU-LOHE additionally exposes (a) the NTRU ratio structure $c_i = (g_i + z x_i)/f$ and $p_{\mathrm{zt}} = h f$ (vulnerable to ABD16 subfield attacks as $q$ grows), and (b) strongly non-isotropic correlated noise $e'_i = h g_i$ whose canonical power spectrum leaks $|\sigma_k(h)|^2$ with $>76\times$ spectral bias over i.i.d. noise.
