---
title: Encryptor-as-Verifier Randomized-Challenge Folding for Post-Quantum Witness Encryption (Grand Strategy 1)
refs: [definition:WE_EncryptorVerifier, theorem:AdvancedEncryption.WE.EncryptorVerifier.randomized_folding_preserves_yes, theorem:AdvancedEncryption.WE.EncryptorVerifier.single_challenge_linear_cheating, theorem:AdvancedEncryption.WE.EncryptorVerifier.multi_challenge_bad_count_bound]
tags: [witness-encryption, lattice, folding, labrador, cryptanalysis]
---

## Overview

Grand Strategy 1 tests whether casting the Witness Encryption (WE) Encryptor as a **public-coin verifier**—sampling a random folding matrix $R \xleftarrow{\$} \mathbb{Z}_q^{k \times m}$ and compressing an $m$-gate Circuit-SAT / R1CS residual vector $F(z) = Az \circ Bz - Cz \in \mathbb{Z}_q^m$ (for binary $z \in \{0,1\}^n$) into $k$ folded constraints $R \cdot F(z) = 0$ (LaBRADOR / LatticeFold+ style one-shot folding)—overcomes our prior deterministic-matrix and algebraic WE barriers.

**Honest Verdict:** Randomized $R$-folding is an **information-theoretically sound, 512x–1024x constraint-compression front-end** (reducing $m = 4096$ quadratic NAND constraints to $k = 4\text{--}8$ randomized quadratic equations with union-bound soundness error $\le 2^n / q^k \le 2^{-128}$), **but it does NOT solve Witness Encryption on its own**. The moment the Encryptor tries to avoid a degree-2 + binary-norm zero-test:
- **Attack A (Uncommitted Linearization):** Linearizing $y = z \otimes z$ into a linear LWE/LOHE relation $A_R y = 0$ with $A_R = R M_C \in \mathbb{Z}_q^{k \times N}$ ($k \ll N$) collapses soundness completely: $\dim \ker(A_R) = N - k$, so polynomial-time LLL on $\Lambda_q^\perp(A_R)$ finds **tiny-norm fake linearized witnesses** ($L_\infty = 1$ homogeneous, $L_\infty = 6$ affine with $y_0 = 1$ at $q = 65537$) on UNSAT instances.
- **Attack B (Quadratic Cheating without Binary Norm Enforcement):** Evaluating the folded quadratic forms over $\mathbb{F}_q$ without enforcing $z \in \{0,1\}^n$ collapses soundness in polynomial time for $k = 1$ (affine-line restriction + Tonelli-Shanks: $20/20$ fake roots on UNSAT instances at $q = 10^9 + 7$), and by Chevalley-Warning non-trivial $\mathbb{F}_q$-roots exist for any $k$ homogeneous quadratic equations whenever $n > 2k$ (e.g., $128 > 16$).

Thus, $R$-folding cleanly separates **constraint compression** from the core WE bottleneck, which remains **enforcing degree-2 consistency ($y = z \otimes z$) and binary norm ($z \in \{0,1\}^n$) under zero-testing** (the Evasive-LWE / iO / non-linear evaluation barrier).

---

## 1. Exact Compression & Multi-Challenge Union Bound

For a target circuit with $n = 128$ binary inputs, $m = 4096$ NAND gates, and security parameter $\lambda = 128$, the exact multi-challenge count (`multi_challenge_bad_count_bound`) shows that any fixed non-zero residual $v = F(z) \ne 0$ is annihilated by exactly $q^{k(m-1)}$ matrices out of $q^{km}$, i.e., probability $q^{-k}$. By a union bound over all $2^n$ binary assignments $z \in \{0,1\}^n$, requiring $2^n / q^k \le 2^{-\lambda}$ gives $k = \lceil (n + \lambda) / \log_2 q \rceil$:

| $\log_2(q)$ | $k = \lceil (n + \lambda) / \log_2 q \rceil$ | Compression Ratio $m / k$ | Union Bound $\log_2(2^n / q^k)$ |
| ---: | ---: | ---: | ---: |
| 16 | 16 | 256.0x | -128.0 bits |
| 32 | 8 | 512.0x | -128.0 bits |
| 64 | 4 | 1024.0x | -128.0 bits |
| 128 | 2 | 2048.0x | -128.0 bits |

### Empirical Verification on UNSAT R1CS Instances

Exhaustive enumeration over all $2^n$ binary assignments $z \in \{0,1\}^n$ on guaranteed-UNSAT NAND/R1CS instances (`/tmp/encryptor_verifier_audit.py`):

| $n$ | $m$ | $q$ | $k$ | $2^n$ | $\mathbb{E}[\text{fake}] = 2^n / q^k$ | Trials | Total Fake $z$ | Trials with $\ge 1$ Fake |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 32 | 17 | 1 | 256 | $1.5059 \times 10^{1}$ | 20 | 300 | 20/20 |
| 8 | 32 | 257 | 1 | 256 | $9.9611 \times 10^{-1}$ | 20 | 19 | 15/20 |
| 8 | 32 | 257 | 2 | 256 | $3.8759 \times 10^{-3}$ | 20 | 0 | 0/20 |
| 10 | 64 | 17 | 1 | 1024 | $6.0235 \times 10^{1}$ | 20 | 1286 | 20/20 |
| 10 | 64 | 257 | 1 | 1024 | $3.9844 \times 10^{0}$ | 20 | 79 | 19/20 |
| 10 | 64 | 257 | 2 | 1024 | $1.5504 \times 10^{-2}$ | 20 | 1 | 1/20 |
| 12 | 64 | 257 | 1 | 4096 | $1.5938 \times 10^{1}$ | 10 | 174 | 10/10 |
| 12 | 64 | 65537 | 1 | 4096 | $6.2499 \times 10^{-2}$ | 10 | 0 | 0/10 |
| 12 | 64 | 65537 | 2 | 4096 | $9.5365 \times 10^{-7}$ | 10 | 0 | 0/10 |

Whenever $q^k \gg 2^n$, fake binary witnesses vanish completely as predicted by the exact counting theorem.

---

## 2. Deterministic $M_C$ vs. Randomly Folded $A_R = R \cdot M_C$

On an UNSAT NAND/R1CS circuit ($n = 16$, $m = 48$ gates, $q = 65537$, $k = 4$, full linearized dimension $N_{\text{full}} = 153$, active monomials $N_{\text{act}} = 50$):

- **Row sparsity & dual norm:** Deterministic $M_C$ has sparse rows (min/avg Hamming weight $2 / 2.96$, min centered $L_2$ norm $1.41$). Random $R$-folding destroys this row sparsity: $A_R = R M_C$ is fully dense on active columns ($50 / 50$ non-zeros) with min centered $L_2$ norm $122206.91$ (matching uniform random $\approx 133776.8$).
- **Structural invariants that survive:**
  1. Identically zero columns of $M_C$ (unused quadratic monomials: $103 / 153$) are preserved identically in $A_R$.
  2. $\ker(M_C) \subseteq \ker(A_R)$ holds unconditionally, and $\dim \ker(A_R)$ expands dramatically from $N_{\text{act}} - \operatorname{rank}(M_C) = 3$ to $N_{\text{act}} - k = 46$.

---

## 3. Cryptanalytic Attacks & The Degree-2 Zero-Test Dilemma

### Attack A: Uncommitted Linearization Fake-Witness Attack (UNSAT)

On an UNSAT instance ($n = 10$, $m = 24$, $q = 65537$, $k = 4$, active linearized dimension $N = 27$):
1. **Exact mod-$q$ fake witness:** Gaussian elimination over $\mathbb{F}_q$ finds $y_{\text{mod}q}$ with $y_{\text{mod}q}[0] = 1$ and $A_R y_{\text{mod}q} \equiv (0,0,0,0) \pmod q$ immediately.
2. **Short-norm fake witness via LLL:** Restricting to a 20-dimensional sub-block of $\Lambda_q^\perp(A_R)$ (Minkowski bound $\approx q^{k/d} = 9.19$), pure-Python LLL recovers:
   - Homogeneous fake witness $y_{\text{hom}}$ with $\|y_{\text{hom}}\|_\infty = 1$, $\|y_{\text{hom}}\|_2 = 1.41$ (weight-2 ternary vector) and $A_R y_{\text{hom}} \equiv 0 \pmod q$.
   - Affine fake witness $y_{\text{aff}}$ with $y_{\text{aff}}[0] = 1$, $\|y_{\text{aff}}\|_\infty = 6$, $\|y_{\text{aff}}\|_2 = 17.32 \ll q$ and $A_R y_{\text{aff}} \equiv 0 \pmod q$.

Because $k \ll N$, any linear LWE/LOHE encoding of $A_R y = 0$ without a cryptographic proof that $y = z \otimes z$ is broken in polynomial time even against short-norm checks.

### Attack B: Single-Challenge Quadratic Cheating over $\mathbb{F}_q$ (UNSAT)

On an UNSAT instance ($n = 16$, $m = 48$, $q = 10^9 + 7$, $k = 1$), restricting the folded quadratic polynomial $z^\top Q_\rho z + \ell_\rho^\top z + c_\rho = 0$ to random affine lines $z(t) = u + tv$ and solving the resulting univariate quadratic via Tonelli-Shanks finds non-zero cheating witnesses $z_{\text{fake}} \in \mathbb{F}_q^n$ in **20/20 trials (100%)** with exact residual $0 \bmod q$. Without binary norm enforcement $z \in \{0,1\}^n$, even $k > 1$ homogeneous quadratic constraints admit non-trivial roots over $\mathbb{F}_q$ whenever $n > 2k$ (Chevalley-Warning).

---

## 4. Lean 4 Formalization Summary

All definitions and theorems are formalized in namespace `AdvancedEncryption.WE.EncryptorVerifier` with sorry-free proofs in `dag/Solutions/`:

- `Def_WE_EncryptorVerifier`: Defines `Params`, `foldedEval R v := Matrix.mulVec R v`, and `isBinary`.
- `randomized_folding_preserves_yes`: Completeness—over any `CommSemiring K`, $v = 0 \implies \text{foldedEval } R \, v = 0$ for all $R$.
- `single_challenge_linear_cheating`: Linear cheating—over any nontrivial `CommRing K` and dimension $n + 2$, every single linear challenge row $r : \operatorname{Fin}(n+2) \to K$ admits a non-zero $z$ with $\sum_i r_i z_i = 0$.
- `multi_challenge_bad_count_bound`: Exact soundness counting—over any finite field $K$, for any non-zero $v : \operatorname{Fin}(m+1) \to K$, the cardinality of $\{R : \operatorname{Matrix}(\operatorname{Fin} k)(\operatorname{Fin}(m+1)) K \mid \text{foldedEval } R \, v = 0\}$ equals $|K|^{k \cdot m}$.
