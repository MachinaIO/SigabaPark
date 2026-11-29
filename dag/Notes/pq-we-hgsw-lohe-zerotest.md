---
title: Module Half-GSW (HGSW / LUNA-style gadget LOHE) for large-coefficient WE and the linear zero-test collapse boundary
refs: [definition:WE_HGSW_LOHE, theorem:AdvancedEncryption.WE.HGSW_LOHE.hgsw_large_coeff_cancel, solution:AdvancedEncryption_WE_HGSW_LOHE_hgsw_large_coeff_cancel/Sub_exact, theorem:AdvancedEncryption.WE.HGSW_LOHE.linear_zerotest_collapse, solution:AdvancedEncryption_WE_HGSW_LOHE_linear_zerotest_collapse/Sub_exact]
tags: [witness-encryption, lattice, hgsw, lohe, zero-test, barrier]
---

## Overview

Plain Regev-style linearly-only homomorphic encodings (LOHE) suffer catastrophic noise blowup when applied to NP relations whose public verification equations have full-modulus coefficients $w_i \in \mathbb{Z}_q$ (such as MinRank over $\mathbb{Z}_q$, analyzed in PR #280 and PR #285): evaluating $\sum_i w_i b_i$ multiplies each error $e_i$ by $w_i \sim q$, causing $|\sum_i w_i e_i| \gg q/2$ and 100% wrap-around failure.

This note formalizes **Module Half-GSW (HGSW / LUNA-style gadget LOHE)** over $\mathbb{Z}_q$ and establishes two exact, complementary facts:

1. **Positive (Noise Elimination):** Bit-decomposing each full-modulus coefficient $w_i \in \mathbb{Z}_q$ against the power-of-two gadget vector $g_k = 2^k \bmod q$ ($L = \lceil \log_2 q \rceil$) cancels $\sum_i w_i x_i = 0 \pmod q$ **exactly** while keeping the accumulated integer noise bounded by $N \cdot L \cdot B_e$ — completely independent of $q$.
2. **Negative (Linear Zero-Test Collapse Boundary):** Although IND-CPA HGSW with fresh uniform $A_i$ per gadget level $k$ completely blocks the PR #285 bit-decomposition attack $C_{k+1} - 2 C_k$, **any** public linear zero-test hint $U_k = (A s)_k + e^{\mathrm{zt}}_k$ that cancels the LWE mask $A s$ immediately strips $A s$ from every individual ciphertext, collapsing it to $x \cdot 2^k + (e_k - e^{\mathrm{zt}}_k)$ and reinstating both the $C_{k+1} - 2 C_k$ relation and direct plaintext recovery of $x$.

## Formalized Definitions and Theorems

All primitives are defined in `Definitions.Def_WE_HGSW_LOHE` (`namespace AdvancedEncryption.WE.HGSWLOHE`):

- `Params` (`q N m L Be : ℕ`)
- `gadgetVec q L k = ((2 ^ k.val : ℕ) : ZMod q)`
- `isBitDecomp w bits`: `(∀ k, (bits k).natAbs ≤ 1) ∧ ∑ k, (bits k : ZMod q) * gadgetVec q L k = w`
- `hgswEnc A s e x k = (A.mulVec s) k + (e k : ZMod q) + x * gadgetVec q L k`
- `hgswScalarEval bits b = ∑ k, (bits k : ZMod q) * b k`
- `hgswNoiseEval bits e = ∑ k, bits k * e k`

### Theorem 1: `AdvancedEncryption.WE.HGSW_LOHE.hgsw_large_coeff_cancel`

Proved in `Solutions/AdvancedEncryption_WE_HGSW_LOHE_hgsw_large_coeff_cancel/Sub_exact.lean`.
Under `∀ i, isBitDecomp (w i) (bits i)`, `∀ i k, (e i k).natAbs ≤ Be`, and `∑ i : Fin N, w i * x i = 0`:

1. Exact cancellation modulo `q`:
   $$\sum_{i=0}^{N-1} \mathrm{hgswScalarEval}(\mathrm{bits}_i, \mathrm{hgswEnc}(A_i, s, e_i, x_i)) = \sum_{i=0}^{N-1}\sum_{k=0}^{L-1} \mathrm{bits}_{i,k} (A_i s)_k + \left(\sum_{i=0}^{N-1} \mathrm{hgswNoiseEval}(\mathrm{bits}_i, e_i) \bmod q\right).$$
2. Modulus-independent noise bound:
   $$\left|\sum_{i=0}^{N-1} \mathrm{hgswNoiseEval}(\mathrm{bits}_i, e_i)\right| \le N \cdot L \cdot B_e.$$

Thus HGSW eliminates the full-modulus noise blowup for arbitrary large-coefficient linear relations (including MinRank) without increasing $q$ exponentially.

### Theorem 2: `AdvancedEncryption.WE.HGSW_LOHE.linear_zerotest_collapse`

Proved in `Solutions/AdvancedEncryption_WE_HGSW_LOHE_linear_zerotest_collapse/Sub_exact.lean`.
For any linear zero-test hint $U : \mathrm{Fin}\,L \to \mathbb{Z}_q$ satisfying $U_k = (A s)_k + e^{\mathrm{zt}}_k \pmod q$ for all $k$, subtracting $U$ from an individual HGSW ciphertext yields:
$$\mathrm{hgswEnc}(A, s, e, x)_k - U_k = x \cdot 2^k + (e_k - e^{\mathrm{zt}}_k) \pmod q \quad \forall k \in \mathrm{Fin}\,L.$$

Immediate consequences:
- Every individual ciphertext loses its uniform LWE mask $A s$ and collapses to unmasked gadget-scaled plaintext plus small noise $e'_k = e_k - e^{\mathrm{zt}}_k$.
- At $k = 0$, $c'_0 = x + e'_0$ directly exposes $x$ up to $|e'_0| \le 2 B_e$; for binary $x \in \{0, 1\}$, $c'_{L-1} = x \cdot 2^{L-1} + e'_{L-1}$ recovers $x$ with probability $1$ whenever $2 B_e < q/4$.
- The PR #285 adjacent-level attack $c'_{k+1} - 2 c'_k = e'_{k+1} - 2 e'_k$ cancels $x \cdot 2^{k+1}$ completely and yields a small integer bounded by $6 B_e$, breaking pseudorandomness even when $x$ is large and unknown.

## Empirical Verification (Python)

Parameters: $q = 2^{64} - 59$ (prime, $q/2 \approx 9.223 \times 10^{18}$), $N = 256$, $L = 64$, $\sigma = 8.0$, $B_e = 120$, 200 independent trials.

### Experiment 1: Noise Growth for Full-Modulus MinRank Coefficients ($w_i \in [1, q)$)

| Scheme | Median $\|\text{noise}\|$ | Mean $\|\text{noise}\|$ | Max $\|\text{noise}\|$ | Theorem Bound | Wrap-Around Rate ($\ge q/2$) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Plain Regev ($\sum w_i e_i$) | $9.161 \times 10^{20}$ | $1.105 \times 10^{21}$ | $4.675 \times 10^{21}$ | $O(N q B_e)$ | **199 / 200 (99.5%)** |
| HGSW ($L = 64$, $\sum \mathrm{bits}_{i,k} e_{i,k}$) | $4.640 \times 10^{2}$ | $5.695 \times 10^{2}$ | $2.022 \times 10^{3}$ | $N L B_e = 1.966 \times 10^{6}$ | **0 / 200 (0.0%)** |

- Exact cancellation $\sum_i \mathrm{hgswScalarEval} = \text{mask sum} + \text{noise sum} \pmod q$ held in **200 / 200** trials.
- Mean noise reduction factor: **$1.940 \times 10^{18}\times$**.

### Experiment 2: PR #285 Attack ($C_{k+1} - 2 C_k$) and Linear Zero-Test Collapse ($m = 16$, 12,600 adjacent pairs)

| Setting | Median / Max $|\mathrm{center}(d_k)|$ | Fraction Small ($\le 10 B_e = 1200$) | Binary $x$ Recovery ($k = 63$) | Max $|c'_0 - x|$ |
| --- | ---: | ---: | ---: | ---: |
| IND-CPA HGSW (fresh uniform $A$ per level, no linear zero-test) | median $4.611 \times 10^{18}$ ($\approx q/4$) | **0 / 12,600 (0.00%)** | Blocked (IND-CPA) | — |
| HGSW + linear zero-test hint $U_k = (A s)_k + e^{\mathrm{zt}}_k$ | max $99$ (bound $\le 6 B_e = 720$) | **12,600 / 12,600 (100.00%)** | **200 / 200 (100.0%)** | **33** (bound $\le 2 B_e = 240$) |

## Conclusion

Module Half-GSW (HGSW) completely resolves the **large-coefficient noise blowup** obstruction of plain Regev LOHE for relations like MinRank ($1.94 \times 10^{18}\times$ noise reduction, $0\%$ wrap-around, provable $N L B_e$ bound), and its fresh per-level LWE matrices $A_i$ completely block PR #285's $C_{k+1} - 2 C_k$ attack on standalone IND-CPA ciphertexts. However, to build witness encryption from HGSW, the decryptor must test whether the evaluated ciphertext $\sum_i \mathrm{hgswScalarEval}(\mathrm{bits}_i, b_i)$ is close to $\sum_{i,k} \mathrm{bits}_{i,k} (A_i s)_k$ without knowing $s$. As `linear_zerotest_collapse` proves, **any** linear hint that cancels the mask $A s$ destroys the LWE mask on every individual ciphertext. Therefore, a secure HGSW-based WE construction necessarily requires a **non-linear** (or witness-conditioned, e.g., trapdoor / evasive-LWE / oblivious-sampling) zero-test mechanism that reveals cancellation of $\sum_{i,k} \mathrm{bits}_{i,k} (A_i s)_k$ **only** when the witness satisfies the relation, never exposing $A_i s$ linearly.
