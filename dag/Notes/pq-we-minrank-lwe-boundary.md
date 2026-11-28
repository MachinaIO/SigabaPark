---
title: Minkowski and falsifiable-assumption boundary for vector-secret LWE encoding of Hair-Sahai MinRank
refs: [definition:WE_CircuitSAT, definition:WE_MinRankLWE, theorem:AdvancedEncryption.WE.MinRankLWE.honest_cancellation, theorem:AdvancedEncryption.WE.MinRankLWE.linear_test_soundness, theorem:AdvancedEncryption.WE.MinRankLWE.minkowski_false_kernel, note:pq-we-rank-gap-lattice-barriers]
tags: [witness-encryption, minrank, rank-gap, lwe, barrier]
---

This note formalizes and quantitatively maps the exact Minkowski left-kernel boundary and falsifiable-assumption boundary for the vector-secret LWE encoding of Hair–Sahai MinRank witness encryption (arXiv:2609.18275, §3), targeting the `WE_CircuitSAT_Capped` goal (128 inputs, $2^{12} = 4096$ NAND gates, cost $\le 2^{100}$, falsifiable post-quantum lattice assumptions).

## 1. Formalized Model and Proved Theorems

In `Definitions.Def_WE_MinRankLWE` (`AdvancedEncryption.WE.MinRankLWE`), the public parameters consist of modulus $q > 0$, public LWE matrix $A \in \mathbb{Z}_q^{k \times n}$, and MinRank instance matrices $M_1, \dots, M_L \in \mathbb{Z}_q^{d_1 \times d_2}$. The encryptor samples $d_1$ secret LWE vectors as the rows of $S \in \mathbb{Z}_q^{d_1 \times k}$, a short vector $r \in \{1, \dots, m\}^{d_2}$, and small integer errors $E_X \in \mathbb{Z}^{d_1 \times n}$, $E_Y \in \mathbb{Z}^{L \times n}$, outputting:

$$X = S A + E_X \pmod q, \qquad Y = M(r) S A + E_Y \pmod q, \qquad M(r)_{j,i} = \sum_{b=1}^{d_2} (M_j)_{i,b} r_b.$$

Three exact structural theorems are proved in the DAG:

1. **Honest cancellation (`honest_cancellation`):** If $(a, u, v)$ satisfies $\sum_j a_j M_j = u v^\top \pmod q$ and $c = v^\top r$, then for every column $\ell \in \mathrm{Fin}\,n$,
   $$(a^\top Y - c u^\top X)_\ell = (a^\top E_Y - c u^\top E_X)_\ell \pmod q.$$
   The entire $S A$ signal cancels identically.
2. **Linear-test soundness (`linear_test_soundness`):** Whenever the $d_1$ rows of $S \in \mathbb{Z}_q^{d_1 \times k}$ are $\mathbb{Z}_q$-linearly independent (requiring $k \ge d_1$), any linear test $(a, w)$ whose secret-side signal combination vanishes identically satisfies
   $$\left(\sum_{j=1}^L a_j M_j\right) r = w \pmod q.$$
3. **Minkowski / pigeonhole false-instance left-kernel (`minkowski_false_kernel`):** For *any* $q > 0$, *any* matrix $C \in \mathbb{Z}_q^{L \times d_1}$, and any integer bound $K \in \mathbb{N}$ with $q^{d_1} < (K + 1)^L$, there exists a nonzero short integer vector $a \in [-K, K]^L$ with $a^\top C = 0 \pmod q$.

## 2. Exact Minkowski Left-Kernel Boundary: $L > d_1$ vs. $L \le d_1$

Applying `minkowski_false_kernel` to a **false** MinRank instance (no low-rank matrix in $\mathrm{span}(M_1, \dots, M_L)$) yields two sharp regimes:

1. **$Y$-only left-kernel ($w = 0$, $C = M(r) \in \mathbb{Z}_q^{L \times d_1}$):**
   For $K_Y = \lfloor q^{d_1 / L} \rfloor$, there always exists a nonzero $a \in [-K_Y, K_Y]^L$ with $a^\top M(r) = 0 \pmod q$, giving $a^\top Y = a^\top E_Y \pmod q$ with **zero** use of $X$.
   - If **$L > d_1$**, then $K_Y \approx q^{d_1 / L} \ll q$. Whenever $\sigma \ll q^{1 - d_1 / L}$, the residual $\|a^\top E_Y\|_\infty \lesssim L q^{d_1 / L} \sigma \ll q$ is small across all $n$ columns simultaneously.
   - If **$L \le d_1$**, then $q^{d_1 / L} \ge q$, so no nontrivial short $Y$-only left-kernel is forced by pigeonhole.

2. **Joint $[X; Y]$ left-kernel ($C = [M(r); -I_{d_1}] \in \mathbb{Z}_q^{(L + d_1) \times d_1}$):**
   Applying `minkowski_false_kernel` with $L' = L + d_1$ equations-to-variables gives $K_{XY} = \lfloor q^{d_1 / (d_1 + L)} \rfloor$ and a nonzero $(a, w) \in [-K_{XY}, K_{XY}]^{L + d_1}$ with $a^\top M(r) = w^\top \pmod q$, hence $a^\top Y - w^\top X = a^\top E_Y - w^\top E_X \pmod q$.
   - To ensure **no** false-instance linear annihilator produces a residual below $q$, we require
     $$K_{XY} \cdot \sigma > q \iff \sigma > q^{L / (d_1 + L)}.$$
   - Honest decryption requires $B_{\mathrm{honest}} \cdot \sigma \ll q$, where $B_{\mathrm{honest}} = L B_a + d_2 m d_1 B_u$ (worst-case) or $B_{\mathrm{rms}} = \sqrt{L B_a^2 + (d_2 m)^2 d_1 B_u^2}$ (Gaussian RMS).
   - Combining both inequalities yields the **exact non-empty parameter window**:
     $$q^{L / (d_1 + L)} < \sigma \ll \frac{q}{B_{\mathrm{honest}}} \iff q^{d_1 / (d_1 + L)} \gg B_{\mathrm{honest}}.$$
   - When $L \le d_1$, the exponent satisfies $\frac{d_1}{d_1 + L} \ge \frac{1}{2}$, so **polynomial modulus** $q = \mathrm{poly}(B_{\mathrm{honest}})$ suffices (specifically $q \gg B_{\mathrm{honest}}^2$ at $L = d_1$, and $q \gg B_{\mathrm{honest}}^{3/2}$ at $L = d_1 / 2$).

## 3. Quantitative Parameter Window and Toy Verification

Sandboxed Python experiments (`minrank_lwe_analysis.py`) evaluated the window with $B_a = B_u = 1$, $m = 64$, safety margin $64\times$ above worst-case noise, $\log_2 \sigma = \frac{L}{d_1+L}\log_2 q + 2$ (so $K_{XY}\sigma = 4q > q$), and conservative post-quantum Core-SVP $\beta = 500$ ($\approx 132$-bit security, $\delta_{500} \approx 1.00405$):

| Regime | $(d_1, d_2, L)$ | $B_{\mathrm{worst}}$ | $K_Y$ | $K_{XY}$ | $\log_2 q$ | $\log_2 \sigma$ | $\log_2(q/\sigma)$ | $k_{\mathrm{LWE}}$ ($k \ge d_1$) | $n_{\mathrm{entropy}}$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $L = 2 d_1$ (overdetermined) | $(64, 64, 128)$ | $2.62 \times 10^5$ | $q^{0.500}$ | $q^{0.333}$ | $77$ | $53.3$ | $23.7$ | $385$ ($385$) | $> 458$ |
| $L = 4 d_1$ (overdetermined) | $(64, 64, 256)$ | $2.62 \times 10^5$ | $q^{0.250}$ | $q^{0.200}$ | $125$ | $102.0$ | $23.0$ | $224$ ($224$) | $> 268$ |
| $L = d_1$ (square boundary) | $(64, 64, 64)$ | $2.62 \times 10^5$ | $q^{1.000}$ | $q^{0.500}$ | $53$ | $28.5$ | $24.5$ | $598$ ($598$) | $> 707$ |
| $L = d_1/2$ (underdetermined) | $(128, 128, 64)$ | $1.05 \times 10^6$ | $q^{2.000}$ | $q^{0.667}$ | $44$ | $16.7$ | $27.3$ | $893$ ($893$) | $> 1037$ |
| CircuitSAT ($L = d_1$) | $(4096, 4096, 4096)$ | $1.07 \times 10^9$ | $q^{1.000}$ | $q^{0.500}$ | $77$ | $40.5$ | $36.5$ | $903$ ($4096$) | $> 4578$ |
| CircuitSAT ($L = d_1/2$) | $(8192, 4096, 4096)$ | $2.15 \times 10^9$ | $q^{2.000}$ | $q^{0.667}$ | $60$ | $22.0$ | $38.0$ | $1255$ ($8192$) | $> 9115$ |

Toy verification confirmed both extremes directly:
- **Honest cancellation:** For $q = 10007$, $(k, n, d_1, d_2, L) = (4, 6, 3, 3, 5)$, $c = 7$, the test $a^\top Y - c u^\top X \pmod q$ matched $a^\top E_Y - c u^\top E_X \pmod q$ identically on all $6$ columns with $\max |e| = 42 \ll q$.
- **Minkowski false-kernel break ($L > d_1$):** For $q = 17$, $d_1 = 2$, $L = 5$, $K = 3$ ($(K+1)^L = 1024 > q^{d_1} = 289$), pigeonhole found $a = (0, 1, -1, -2, -1)$ with $\|a\|_\infty = 2 \le 3$, $a^\top M(r) = (0, 0) \pmod{17}$, and $a^\top Y = a^\top E_Y \pmod{17}$ using zero $X$ rows.

## 4. Mapping to Barriers 1–3 and the Remaining Open Assumption

Comparing this window against `pq-we-rank-gap-lattice-barriers`:

- **Barrier 2 (SZK collapse) is bypassed:** In the window $L \le d_1$ and $q^{L/(d_1+L)} < \sigma \ll q / B_{\mathrm{honest}}$, no short row-side left-kernel vector of $[M(r); -I_{d_1}]$ has residual below $q$, yet for $n > n_{\mathrm{entropy}}$, the ciphertext $(X, Y)$ has strictly less entropy than uniform because of the **column-side** LWE dual lattice $\{z \in \mathbb{Z}^n : A z \equiv 0 \pmod q\}$. Thus NO-instance ciphertexts are *not* statistically close to uniform, avoiding any $\mathrm{NP} \subseteq \mathrm{SZK}$ collapse while maintaining standard LWE hardness ($q/\sigma \approx 2^{36.5}$–$2^{38}$ with $k = d_1 \ge 4096 \gg k_{\mathrm{LWE}}$).
- **Barriers 1 and 3 remain the exact open boundary:**
  1. *Barrier 1 (linear-only):* `linear_test_soundness` + $\sigma > q^{L/(d_1+L)}$ rules out *linear* distinguishing tests $(a, w)$, but does not prevent non-linear lattice/algebraic attacks (e.g., BKZ on structured tensor products or dual-lattice attacks exploiting the correlated secret $[S; M(r) S]$ across $n$ columns).
  2. *Barrier 3 (statement-dependence):* Because $M(r)$ is formed from the **circuit-dependent** matrices $M_1, \dots, M_L$, asserting directly that $(A, S A + E_X, M(r) S A + E_Y)$ is pseudorandom whenever $\mathrm{span}(M_1, \dots, M_L)$ has no low-rank matrix is a statement-dependent assumption and therefore excluded from `SigabaNeo.Assumption`.

**Exact open question for a falsifiable `SigabaNeo.Assumption`:** Can one formulate a **circuit-independent**, falsifiable Hidden-Correlated-Secret Matrix-LWE assumption (sampling $M$ from a fixed public distribution independent of the circuit $\varphi$, or reducing $M_\varphi(r) S A + E_Y$ to standard LWE on $A$ plus a fixed bilinear/quadratic correlation-hiding assumption) that implies indistinguishability in the $L \le d_1$, $\sigma > q^{L/(d_1+L)}$ regime without a linear-only step?
