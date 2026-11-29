---
title: Normal-form LWE reduction for Vector-Secret MinRank-LWE WE and cryptanalysis of the Hop 1 crux
refs: [definition:WE_CircuitSAT, definition:WE_MinRankLWE_NormalForm, theorem:AdvancedEncryption.WE.MinRankLWE.NormalForm.pmf_eq, theorem:AdvancedEncryption.WE.MinRankLWE.NormalForm.hop2_bijection, theorem:AdvancedEncryption.WE.MinRankLWE.NormalForm.tiny_n_false_accept]
tags: [witness-encryption, minrank, normal-form-lwe, hop1]
---

## 1. Exact Normal-Form Equivalence and Zero-Loss Hop 2 Reduction

Consider Vector-Secret MinRank-LWE witness encryption with uniform secret matrix $Z \leftarrow \mathbb{Z}_q^{d_1 \times n}$ (equivalently $k = d_1$ with invertible $S$), public matrix span $M(r) = \sum_{b=1}^{d_2} r_b N_b \in \mathbb{Z}_q^{L \times d_1}$, and error pair $(E_X, E_Y) \leftarrow \mathrm{errLaw}$. The raw ciphertext is

$$(X, Y) = (Z + E_X,\; M(r) Z + E_Y) \pmod q.$$

In `AdvancedEncryption.WE.MinRankLWE.NormalForm`:

1. **Exact PMF Equivalence (`pmf_eq`):** For *any* matrix $C \in \mathbb{Z}_q^{L \times d_1}$ and *any* error distribution `errLaw`, the raw ciphertext law `(Z + E_X, C * Z + E_Y)` has the exact same PMF as the normal-form law

   $$(X,\; C X - C E_X + E_Y), \qquad X \leftarrow \mathbb{Z}_q^{d_1 \times n}.$$

   The proof commutes the independent draws of $Z$ and $(E_X, E_Y)$ and reindexes the uniform sum via the translation bijection $Z \mapsto Z + E_X$.

2. **Zero-Loss Hop 2 Reduction (`hop2_bijection`):** The normal-form law factors as the pushforward of `(X, U)` with $X \leftarrow \mathbb{Z}_q^{d_1 \times n}$ and $U \leftarrow \mathrm{plainNormalLWE}(C, \mathrm{errLaw}) = (-C E_X + E_Y)$ under the explicit bijection `shiftByCX C : (X, U) ↦ (X, C * X + U)` (inverse `(X, Y) ↦ (X, Y - C * X)`). Consequently, in **Hop 2** (where $C \leftarrow \mathbb{Z}_q^{L \times d_1}$ is uniform), distinguishing `(C, rawCipherLaw C errLaw)` from `(C, uniform)` is **tightly equivalent (0 loss, 0 additional assumptions)** to distinguishing plain normal-form LWE `(C, -C E_X + E_Y)` from `(C, U_Y)` — even when $C$ is given in the clear.

3. **Tiny-$n$ Soundness (`tiny_n_false_accept`):** For any $q, B, n$ with $2B + 1 \le q$, the number of vectors in $(\mathbb{Z}_q)^n$ whose coordinates all lie within centered distance $B$ of $0$ is at most $(2B + 1)^n$. Concretely, for $q = 2^{60}$, $B = 2^{27} - 1$, and $n = 4$,

   $$(2B + 1)^4 \cdot 2^{128} = (2^{28} - 1)^4 \cdot 2^{128} \le 2^{240} = q^4,$$

   yielding false-accept probability $< 2^{-128}$ with only $n = 4$ columns. For $(d_1, d_2, L) = (256, 256, 256)$ or $(512, 512, 512)$ at $\log_2 q = 60$, the ciphertext size $(d_1 + L) n \log_2 q$ is $0.123\text{ Mbits}$ to $0.246\text{ Mbits}$ (well under $3\text{ Mbits}$).

With Hop 2 completely closed at zero loss and soundness achieved at $n = 4$, the **entire** security question for Vector-Secret MinRank-LWE WE collapses to a single computational hop:

$$\textbf{Hop 1:}\quad \bigl(X,\; M(r) X - M(r) E_X + E_Y\bigr) \;\approx_c\; \bigl(X,\; C X - C E_X + E_Y\bigr)$$

for a NO-instance matrix span $\{N_b\}_{b=1}^{d_2}$ (no low-rank matrix in $\mathrm{span}(M_1, \dots, M_L)$) and hidden short $r \in \{-1, 0, 1\}^{d_2}$ (or $\{0, \dots, m-1\}^{d_2}$).

## 2. Empirical Cryptanalysis of Hop 1 ($n = 4$)

We ran sandboxed Python cryptanalysis experiments (`/tmp/minrank_hop1_analysis.py`, $q = 65537$, $d_1 = 12$, $d_2 = 10$, $L = 14$, $n = 4$, $B_e = 2$, $150$–$4000$ trials) attacking Hop 1 directly:

1. **Public-Subspace Left-Kernel Cancellation ($P_X r$ attack):**
   Rewriting $Y = P_X r + (-M(r) E_X + E_Y) \pmod q$, where $P_X \in \mathbb{Z}_q^{(nL) \times d_2}$ is the public matrix with columns $\mathrm{vec}(N_b X)$, we computed a basis $K$ of the left kernel $\ker(P_X^\top)$ ($\dim = nL - d_2 = 46$) and evaluated $K \cdot \mathrm{vec}(Y) = K \cdot \mathrm{vec}(-M(r) E_X + E_Y) \pmod q$.
   - Expected centered uniform std mod $q$: $q/\sqrt{12} = 18918.9$.
   - Real $M(r)$ with $E_X \ne 0$: $\mathrm{std} = 17686.4$ (entries of $M(r) E_X$ alone have $\mathrm{std} = 19521.3$, i.e. $O(q)$, not small).
   - Hop 1 (uniform $C$): $\mathrm{std} = 17984.8$; Hop 2 (uniform $U$): $\mathrm{std} = 17951.0$.
   - **Finding:** Multiplying by an arbitrary mod-$q$ left-kernel vector $\lambda \in \ker(P_X^\top)$ cancels $P_X r$ but leaves $\lambda^\top (-M(r) E_X + E_Y)$ statistically uniform mod $q$. To obtain a small residual, an attacker needs a **short** $\lambda$ such that $\lambda^\top M(r)$ is *also* short — which in a planted YES instance ($\max |a^\top(Y - M(r)X)| = 15 \ll q/2$) corresponds directly to a low-rank witness, whereas random short $\lambda$ yield $O(q)$ residuals.

2. **Cross-Column ($n = 4$), Covariance, Marginal Uniformity, and Dual-Lattice Tests:**
   - Across 150 trials with $n = 4$ columns sharing the same $M(r)$:
     - Pairwise column difference std: `Real_Mr = 18327.2`, `Hop1_C = 18017.4`, `Hop2_U = 17790.4`.
     - Normalized off-diagonal Gram covariance std: `Real_Mr = 0.2756`, `Hop1_C = 0.2673`, `Hop2_U = 0.2710`.
   - Marginal uniformity of $(-M(r) E_X + E_Y)_{0,0} \pmod q$ over 4000 draws (16 bins, $\mathrm{df} = 15$): $\chi^2 = 11.31$ (fully consistent with uniform).
   - Common left kernel of all $\{N_b\}_{b=1}^{d_2}$: dimension $0$, confirming that no $r$-independent dual vector $(u, v)$ satisfies $u^\top + v^\top M(r) \equiv 0 \pmod q$ for generic NO instances.

## 3. Why Hop 1 Cannot Be Closed Statistically (and the Exact Remaining Gap)

1. **Failure of Left/Right Scrambling:** Replacing $M_j \mapsto P M_j Q$ cannot randomize $M(r)$ to uniform $C$, because any scrambling that preserves YES decryption must keep short witness vectors $(a, u)$ short (restricting $P, Q$ to small-norm/signed-permutation transformations, which have negligible entropy compared to $\mathbb{Z}_q^{L \times d_1}$).

2. **Quantitative Leftover Hash Lemma (LHL) / SZK Barrier:**
   The min-entropy of the secret vector $r$ is $H_\infty(r) = d_2 \log_2 m$, whereas a uniform matrix $C \in \mathbb{Z}_q^{L \times d_1}$ has $L d_1 \log_2 q$ bits of entropy:

   | Regime | $(d_1, d_2, L, m)$ | $H_\infty(r)$ (bits) | $L d_1 \log_2 q$ (bits) | Ratio | CT size ($n=4$) |
   |---|---|---:|---:|---:|---:|
   | Small MinRank | $(128, 128, 128, 3)$ | $202.9$ | $983{,}040$ | $2.06 \times 10^{-4}$ | $0.061\text{ Mbits}$ |
   | Medium MinRank | $(256, 256, 256, 3)$ | $405.8$ | $3{,}932{,}160$ | $1.03 \times 10^{-4}$ | $0.123\text{ Mbits}$ |
   | Large MinRank | $(512, 512, 512, 3)$ | $811.5$ | $15{,}728{,}640$ | $5.2 \times 10^{-5}$ | $0.246\text{ Mbits}$ |
   | Praxis-hybrid | $(256, 256, 256, 256)$ | $2048.0$ | $3{,}932{,}160$ | $5.21 \times 10^{-4}$ | $0.123\text{ Mbits}$ |

   Because $H_\infty(r) \ll L d_1 \log_2 q$ by 3–4 orders of magnitude, **LHL cannot make $M(r)$ statistically close to uniform $C$** (consistent with Barrier 2 / SZK: a statistical proof for arbitrary NP NO-instances would collapse NP into SZK).

3. **Two Concrete Paths for Closing Hop 1 Computationally:**
   Hop 1 is the exact post-quantum analogue of **structured-matrix LWE** (where the LWE matrix $M(r)$ is drawn from a hidden point in a public linear subspace rather than uniformly from $\mathbb{Z}_q^{L \times d_1}$). Closing Hop 1 from a circuit-independent falsifiable assumption requires one of:
   - **Path I (PRG-Expanded $C(r)$ / Homomorphic-MinRank):** Replace the linear combination $M(r) = \sum_b r_b N_b$ with a structured matrix $C(r)$ that is computationally pseudorandom under a circuit-independent assumption (e.g., LWE-based PRG / key-homomorphic expansion) whenever no rank-1 witness exists. This pins down the exact target theorem: proving computational pseudorandomness of MinRank-structured normal-form LWE from standard LWE without circuit-dependent circularity.
   - **Path II (Randomized-Instance / Praxis Fixed-Gap Hybrid):** Combine the $n = 4$ normal-form MinRank-LWE ciphertext ($< 0.25\text{ Mbits}$ at $\log_2 q = 60$, false-accept $< 2^{-128}$) with Praxis (`ePrint 2026/2971`)'s $O(2^{35})$ fixed-gap decryption search. While this yields a highly compact concrete WE candidate with no known attack in our cryptanalysis, Hop 1 remains a **statement-dependent structured-matrix LWE assumption** unless reduced to a circuit-independent falsifiable assumption via Path I.

## 6. Critical Additional Requirement: Bounded Witnesses (`a`, `u`) and the Bit-Decomposition Pitfall

An important subtlety separates Hair–Sahai's noiseless GGM construction (`arXiv:2609.18275`) from any LWE instantiation (`Def_WE_MinRankLWE` / `Def_WE_MinRankLWE_NormalForm`):

1. **GGM vs. LWE witness-norm requirement:** In GGM, decryption `∑ a_j [Y_j] = c ∑ u_i [X_i]` has zero noise, so `a ∈ Z_q^L` and `u ∈ Z_q^{d1}` can be arbitrary full-modulus elements (only `c = v^T r` needs to be small). In LWE, the decryption residual is `a^T E_Y - c u^T E_X (mod q)`, which requires **both `a` and `u` to have small integer norm** (`B_a, B_u` small) so that noise does not wrap modulo `q`.
2. **Naive bit-decomposition (`2^k M_j`) breaks security immediately:** Attempting to force binary coefficients `a_{j,k} ∈ {0, 1}` by publishing gadget multiples `M_{j,k} = 2^k M_j` introduces trivial low-norm left-kernel relations `Y_{j,k+1} - 2 Y_{j,k} = E_{Y,j,k+1} - 2 E_{Y,j,k}`, which distinguish `β = 0` from `β = 1` with advantage `≈ 1` on **both YES and NO instances**.
3. **Consequence:** The concrete 60-bit parameter window in `note:pq-we-minrank-lwe-boundary` (which assumed `B_a = B_u = 1`) applies **only** when paired with a **Short-Witness Gap-MinRank** reduction that natively produces bounded `(a, u, v)` without gadget expansion — an additional open requirement alongside Hop 1.
