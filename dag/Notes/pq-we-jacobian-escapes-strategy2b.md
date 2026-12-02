---
title: Cryptanalytic Audit of Grand Strategy 2 Escapes from Jacobian Left-Kernel Collapse
refs: [definition:WE_JacobianEscapes, theorem:AdvancedEncryption.WE.JacobianEscapes.frobenius_escape_impossibility, theorem:AdvancedEncryption.WE.JacobianEscapes.group_algebra_hom_bilinear, theorem:AdvancedEncryption.WE.JacobianEscapes.variety_ideal_distinguisher, solution:AdvancedEncryption_WE_JacobianEscapes_frobenius_escape_impossibility/Sub_proof, solution:AdvancedEncryption_WE_JacobianEscapes_group_algebra_hom_bilinear/Sub_proof, solution:AdvancedEncryption_WE_JacobianEscapes_variety_ideal_distinguisher/Sub_proof]
tags: [witness-encryption, algebraic-cryptanalysis, jacobian, minrank, group-ring, negative-result]
---

# Cryptanalytic Audit of Grand Strategy 2 Escapes (PR #325)

## Executive Verdict

**All three algebraic escape hatches from PR #323's Total Jacobian Left-Kernel Collapse are refuted.** None survives falsification-first cryptanalysis:

1. **Escape 2a-i (Characteristic-$p$ Frobenius Zero-Tests)**: **Refuted.** Wrapping a zero-test in a $p$-th power $f_w(C) = g_w(C)^p$ forces the formal gradient $\nabla f_w \equiv 0 \pmod p$, but over any reduced ring (in particular any finite field $\mathbb{F}_{p^e}$), $x^p = 0 \iff x = 0$. Applying the Frobenius inverse $x \mapsto x^{p^{e-1}}$ recovers the exact reduced equation $g_w(C) = \det(\sum w_j C_j) = 0$, restoring the Jacobian left-kernel witness-recovery attack across $L \le d$.
2. **Escape 2a-ii (Overdetermined Bilinear Varieties, $L > d$, $k = 2$)**: **Refuted by an exact Cauchy–Binet Dichotomy.** Even though the 1-step Jacobian rank saturates at $4d - 1$ for both YES and NO instances when $L \ge d + 1$, every $(d, L)$ pair falls into one of two polynomial-time attacks:
   - **Regime A ($\binom{L+1}{2} \le \binom{d}{2}^2$, i.e. $L \lesssim d(d-1)/\sqrt{2}$, including $L = d+1$ for $d \ge 4$)**: For generic NO instances $\dim I_2(V_N) = 0$, **but** every YES instance $M$ satisfies $\det(\sum w_j C_j) \in I_2^{\mathrm{det}}(V_M)$, giving $\dim I_2^{\mathrm{det}}(V_M) = 1 > 0$. Computing the right kernel of the $\binom{L+1}{2}$ polarized $2 \times 2$ determinants $Q_{i,j}(C)$ solves MinRank-1 and recovers the exact witness $w$ in $O(L^6)$ time — no hard WE instances exist in this regime.
   - **Regime B ($\binom{L+1}{2} > \binom{d}{2}^2$, which contains the entire generic NP-hard MinRank-1 regime $L = \Theta(d^2)$)**: By the Cauchy–Binet formula, the $\binom{L+1}{2}$ polarized $2 \times 2$ determinants $Q_{i,j}(A M B)$ factor through $\Lambda^2(\mathbb{F}_q^d) \otimes \Lambda^2(\mathbb{F}_q^d)$ of dimension $\binom{d}{2}^2$, forcing $\dim I_2(V_M) \ge \binom{L+1}{2} - \binom{d}{2}^2 \ge 1$ **even for generic NO instances**. Evaluating any non-zero $P \in I_2(V_M)$ separates $C \in V_M$ ($P(C) = 0$ with probability $1$) from $C' \in V_N$ ($P(C') \ne 0$ with probability $\approx 1 - 1/q$) in polynomial time.
3. **Escape 2b (Non-Commutative Group Rings $\mathbb{F}_q[G]$, Semisimple & Modular $q \mid |G|$)**: **Refuted.** Even in the modular regime $q \mid |G|$ where Maschke's theorem fails and the Jacobson radical $J(\mathbb{F}_q[G]) \ne 0$, the left regular representation $L : \mathbb{F}_q[G] \to \mathbb{F}_q^{|G|\times|G|}$ is an exact $\mathbb{F}_q$-algebra homomorphism ($L(a m b) = L(a)L(m)L(b)$). Consequently, projected two-sided compression $\Phi_m(a, b) = (\pi(a m_j b))_{j=1}^L$ remains a bilinear polynomial map over $\mathbb{F}_q$, and every smooth zero-test triggers the identical Jacobian left-kernel relation $\nabla f_w(\Phi_m(a,b)) \cdot J_\Phi(a,b) = 0$.

---

## 1. Escape 2a-i: Characteristic-$p$ Frobenius Zero-Tests

For $f_w(C) = (\det(\sum_{j=1}^L w_j C_j))^p$ over $\mathbb{F}_p$ ($p \in \{2, 3, 5\}$), every formal partial derivative vanishes modulo $p$, yet taking the $p$-th root recovers $g_w(C) = \det(\sum w_j C_j)$ whose gradient lies in $\ker(J_\Phi(A, B)^T)$ on 100% of trials:

| Field | $(d, L)$ | $\nabla f_w \equiv 0 \pmod p$ | $\nabla g_w \in \ker(J^T)$ | Single-point exact $w$ recovery |
| :---: | :---: | :---: | :---: | :---: |
| $\mathbb{F}_2$ | $(4, 3)$ | 20/20 | 20/20 | 20/20 |
| $\mathbb{F}_2$ | $(4, 4)$ | 20/20 | 20/20 | 15/20 |
| $\mathbb{F}_2$ | $(5, 4)$ | 20/20 | 20/20 | 16/20 |
| $\mathbb{F}_2$ | $(5, 5)$ | 20/20 | 20/20 | 16/20 |
| $\mathbb{F}_3$ | $(4, 3)$ | 20/20 | 20/20 | 20/20 |
| $\mathbb{F}_3$ | $(4, 4)$ | 20/20 | 20/20 | 20/20 |
| $\mathbb{F}_3$ | $(5, 4)$ | 20/20 | 20/20 | 20/20 |
| $\mathbb{F}_3$ | $(5, 5)$ | 20/20 | 20/20 | 20/20 |
| $\mathbb{F}_5$ | $(4, 3)$ | 20/20 | 20/20 | 20/20 |
| $\mathbb{F}_5$ | $(4, 4)$ | 20/20 | 20/20 | 20/20 |
| $\mathbb{F}_5$ | $(5, 4)$ | 20/20 | 20/20 | 20/20 |
| $\mathbb{F}_5$ | $(5, 5)$ | 20/20 | 20/20 | 20/20 |

(On $\mathbb{F}_2$, occasional accidental rank drops at a single random $(A, B)$ yield $\dim \ker(J^T) > 3$; repeating at 2–3 points gives 100% recovery.)

Formalized in `AdvancedEncryption.WE.JacobianEscapes.frobenius_escape_impossibility`.

---

## 2. Escape 2a-ii: Overdetermined Bilinear Varieties ($L > d$, $k = 2$)

### 2.1 Full Degree-2 Vanishing Ideal $I_2(V_M)$ over $\mathbb{F}_{101}$

Number of homogeneous degree-2 monomials is $N_{\mathrm{mon},2} = \binom{4L+1}{2}$; full bidegree-$(2,2)$ upper bound is $d^2(2d+1)^2$.

| $(d, L)$ | Mode | $4L$ | $N_{\mathrm{mon},2}$ | Rank | $\dim I_2(V_M)$ | $d^2(2d+1)^2$ | $P(V_M) = 0$ | $P(V_N) \ne 0$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $(2, 3)$ | NO | 12 | 78 | 73 | 5 | 100 | 50/50 | 48/50 |
| $(2, 3)$ | YES | 12 | 78 | 73 | 5 | 100 | 50/50 | 48/50 |
| $(2, 4)$ | NO | 16 | 136 | 100 | 36 | 100 | 50/50 | 47/50 |
| $(2, 4)$ | YES | 16 | 136 | 100 | 36 | 100 | 50/50 | 50/50 |
| $(2, 5)$ | NO | 20 | 210 | 100 | 110 | 100 | 50/50 | 49/50 |
| $(2, 6)$ | NO | 24 | 300 | 100 | 200 | 100 | 50/50 | 49/50 |
| $(2, 7)$ | NO | 28 | 406 | 100 | 306 | 100 | 50/50 | 48/50 |
| $(3, 4)$ | NO | 16 | 136 | 135 | 1 | 441 | 50/50 | 48/50 |
| $(3, 4)$ | YES | 16 | 136 | 135 | 1 | 441 | 50/50 | 50/50 |
| $(3, 5)$ | NO | 20 | 210 | 204 | 6 | 441 | 50/50 | 50/50 |
| $(3, 6)$ | NO | 24 | 300 | 288 | 12 | 441 | 50/50 | 49/50 |
| $(3, 8)$ | NO | 32 | 528 | 441 | 87 | 441 | 50/50 | 49/50 |
| $(3, 10)$ | NO | 40 | 820 | 441 | 379 | 441 | 50/50 | 46/50 |
| $(4, 5)$ | NO | 20 | 210 | 210 | 0 | 1296 | — | — |
| $(4, 5)$ | YES | 20 | 210 | 209 | 1 | 1296 | 50/50 | 49/50 |
| $(4, 6)$ | NO | 24 | 300 | 300 | 0 | 1296 | — | — |
| $(4, 6)$ | YES | 24 | 300 | 299 | 1 | 1296 | 50/50 | 50/50 |
| $(4, 8)$ | NO | 32 | 528 | 528 | 0 | 1296 | — | — |
| $(4, 8)$ | YES | 32 | 528 | 527 | 1 | 1296 | 50/50 | 50/50 |
| $(5, 7)$ | NO | 28 | 406 | 406 | 0 | 3025 | — | — |
| $(5, 7)$ | YES | 28 | 406 | 405 | 1 | 3025 | 50/50 | 49/50 |

### 2.2 Degree-3 Vanishing Ideal $I_3(V_M)$ at Tight Boundary $L = d + 1$ ($\mathbb{F}_{101}$)

| $(d, L)$ | Mode | $4L$ | $N_{\mathrm{mon},3}$ | Rank | $\dim I_3(V_M)$ | $P(V_M) = 0$ | $P(V_N) \ne 0$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $(2, 3)$ | NO | 12 | 364 | 304 | 60 | 50/50 | 47/50 |
| $(2, 3)$ | YES | 12 | 364 | 304 | 60 | 50/50 | 47/50 |
| $(2, 4)$ | NO | 16 | 816 | 400 | 416 | 50/50 | 49/50 |
| $(2, 4)$ | YES | 16 | 816 | 400 | 416 | 50/50 | 49/50 |
| $(3, 4)$ | NO | 16 | 816 | 800 | 16 | 50/50 | 49/50 |

### 2.3 The Cauchy–Binet Polarized Determinant Dichotomy

Restricting to the $\binom{L+1}{2}$ polarized $2 \times 2$ determinants $Q_{i,i}(C) = \det(C_i)$ and $Q_{i,j}(C) = \det(C_i + C_j) - \det(C_i) - \det(C_j)$ ($i < j$) reduces the linear system by $16\times$ and exposes the exact threshold $\binom{L+1}{2} = \binom{d}{2}^2$:

| $(d, L)$ | Mode | $\binom{L+1}{2}$ | $\binom{d}{2}^2$ | Rank | $\dim \ker$ | $P(V_M)=0$ | $P(V_N)\ne 0$ | Witness $w$ recovery |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $(4, 5)$ | NO | 15 | 36 | 15 | 0 | — | — | — |
| $(4, 5)$ | YES | 15 | 36 | 14 | 1 | 50/50 | 50/50 | **EXACT** |
| $(4, 8)$ | NO | 36 | 36 | 36 | 0 | — | — | — |
| $(4, 8)$ | YES | 36 | 36 | 35 | 1 | 50/50 | 49/50 | **EXACT** |
| $(4, 9)$ | NO | 45 | 36 | 36 | 9 | 50/50 | 50/50 | — |
| $(4, 9)$ | YES | 45 | 36 | 36 | 9 | 50/50 | 50/50 | — |
| $(5, 7)$ | NO | 28 | 100 | 28 | 0 | — | — | — |
| $(5, 7)$ | YES | 28 | 100 | 27 | 1 | 50/50 | 50/50 | **EXACT** |
| $(5, 14)$ | NO | 105 | 100 | 100 | 5 | 50/50 | 50/50 | — |
| $(5, 14)$ | YES | 105 | 100 | 100 | 5 | 50/50 | 50/50 | — |
| $(5, 15)$ | NO | 120 | 100 | 100 | 20 | 50/50 | 50/50 | — |
| $(5, 15)$ | YES | 120 | 100 | 100 | 20 | 50/50 | 49/50 | — |

At $L = d + 1$, the 1-step Jacobian rank is $4d - 1$ for both YES and NO across $d = 2, 3, 4, 5$ (codimension $5$), confirming PR #323's observation — yet the Cauchy–Binet dichotomy completely closes the escape: below the threshold $\binom{L+1}{2} \le \binom{d}{2}^2$, MinRank-1 itself is broken in polynomial time via $I_2^{\mathrm{det}}(V_M)$; above the threshold $\binom{L+1}{2} > \binom{d}{2}^2$, $I_2^{\mathrm{det}}(V_M)$ is non-empty even for NO instances and breaks $V_M$ vs $V_N$ with zero false positives (formalized in `AdvancedEncryption.WE.JacobianEscapes.variety_ideal_distinguisher`).

---

## 3. Escape 2b: Non-Commutative Group Rings $\mathbb{F}_q[G]$ (Semisimple & Modular)

Tested on both semisimple ($\mathbb{F}_{101}[S_3]$) and modular ($q \mid |G|$, non-zero Jacobson radical) group algebras ($\mathbb{F}_2[S_3]$, $\mathbb{F}_3[S_3]$, $\mathbb{F}_2[D_8]$) with projected two-sided compression $\Phi_m(a, b) = (\pi(a m_j b))_{j=1}^L$ ($L = 4$, $k' = 3$):

| Group Ring | $|G|$ | Regime | $(\sum_{g \in G} g)^2 = 0$ | $L(amb) = L(a)L(m)L(b)$ | $\nabla f_w \in \ker(J_{\mathrm{YES}}^T)$ | $\max\operatorname{rank}(J_{\mathrm{YES}})$ vs $J_{\mathrm{NO}}$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $\mathbb{F}_{101}[S_3]$ | 6 | Semisimple ($\gcd(6,101)=1$) | False | Verified | 10/10 | 9 vs 9 (out 12) |
| $\mathbb{F}_2[S_3]$ | 6 | Modular ($2 \mid 6, J \ne 0$) | **True** | Verified | 10/10 | 7 vs 8 (out 12) |
| $\mathbb{F}_3[S_3]$ | 6 | Modular ($3 \mid 6, J \ne 0$) | **True** | Verified | 10/10 | 6 vs 8 (out 12) |
| $\mathbb{F}_2[D_8]$ | 8 | Modular ($2 \mid 8, J \ne 0$) | **True** | Verified | 10/10 | 10 vs 11 (out 12) |

Non-commutativity and modular nilpotency ($J(\mathbb{F}_q[G]) \ne 0$) do **not** obstruct the Jacobian Left-Kernel Collapse: the regular representation embeds $\mathbb{F}_q[G]$ into $\mathbb{F}_q^{|G|\times|G|}$ as an exact $\mathbb{F}_q$-algebra homomorphism, formalized in `AdvancedEncryption.WE.JacobianEscapes.group_algebra_hom_bilinear`.

---

## Conclusion

Grand Strategy 2 (escaping Jacobian Left-Kernel Collapse via characteristic-$p$ Frobenius powers, overdetermined bilinear varieties $L > d$, or semisimple/modular non-commutative group rings) is **completely closed**. Any viable post-quantum Witness Encryption construction must exit the exact algebraic/polynomial-map zero-test paradigm altogether (e.g., noisy/approximate lattice rounding or non-algebraic/structural primitives where no exact polynomial ideal separates $V_M$ from $V_N$).
