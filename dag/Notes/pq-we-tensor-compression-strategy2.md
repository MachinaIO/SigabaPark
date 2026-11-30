---
title: Falsification audit of noise-free post-quantum algebraic witness encryption via rectangular 3-tensor compression
refs: [definition:WE_TensorCompress, theorem:AdvancedEncryption.WE.TensorCompress.square_similarity_invariant, theorem:AdvancedEncryption.WE.TensorCompress.rect_yes_det_zero, theorem:AdvancedEncryption.WE.TensorCompress.stacked_row_dependence_on_yes, theorem:AdvancedEncryption.WE.TensorCompress.jacobian_left_kernel_on_yes, solution:AdvancedEncryption_WE_TensorCompress_square_similarity_invariant/Sub_proof, solution:AdvancedEncryption_WE_TensorCompress_rect_yes_det_zero/Sub_proof, solution:AdvancedEncryption_WE_TensorCompress_stacked_row_dependence_on_yes/Sub_proof, solution:AdvancedEncryption_WE_TensorCompress_jacobian_left_kernel_on_yes/Sub_proof]
tags: [witness-encryption, minrank, tensor-compression, cryptanalysis, isogenies]
---

## Executive Verdict

**Grand Strategy 2 (Noise-Free Post-Quantum Algebraic WE via Rectangular 3-Tensor / Matrix-Code Compression $\Phi_M(A, B) = (A M_j B)_{j=1}^L$) is FALSIFIED in its entire dominance regime.**

We uncover a sharp **Dominance-vs-Hardness Dichotomy** that collapses the hoped-for "sweet spot" $d/(r+1) \le L < 2d/(r+1)$ (for $r=1, k=2$: $d/2 \le L < d$, and even the boundary $L = d$) into **BPP with exact polynomial-time witness recovery**:

1. **Square MCE ($A, B \in \mathrm{GL}_d(\mathbb{F}_q)$) is broken by similarity invariants** (`square_similarity_invariant`): $(A M_1 B)(A M_2 B)^{-1} = A (M_1 M_2^{-1}) A^{-1}$ preserves the full characteristic polynomial and spectrum of $M_1 M_2^{-1}$, immediately distinguishing $(A M_j B)$ from uniform matrices.
2. **Rectangular compression ($A \in \mathbb{F}_q^{k \times d}, B \in \mathbb{F}_q^{d \times k}$ with $k = r + 1$) achieves 100% noise-free completeness** (`rect_yes_det_zero`): if $\sum_{j=1}^L w_j M_j = u v^T$ has rank $1$, then $\det(\sum_j w_j A M_j B) = 0$ identically.
3. **Left-side BPP collapse for $L < d/(r+1)$** (`stacked_row_dependence_on_yes`): for $k=2$, the $2L$ stacked rows $(A M_j)_t \in \mathbb{F}_q^d$ are always linearly dependent on YES instances, so checking their rank decides MinRank-1 in BPP whenever $2L \le d$.
4. **NEW ATTACK — Total Jacobian Left-Kernel Collapse across the ENTIRE dominance regime $L \le \frac{2d}{r+1}$** (`jacobian_left_kernel_on_yes`): differentiating $\det(\sum_j w_j \Phi_M(A, B)_j) = 0$ shows that the vector $g = w \otimes \mathrm{adj}(Z)^T \in \mathbb{F}_q^{k^2 L}$ (where $Z = \sum_j w_j A M_j B$) ALWAYS lies in the left kernel $\ker(J_{\Phi_M}(A, B)^T)$ of the $k^2 L \times 2kd$ Jacobian at every $(A, B)$.
   - Whenever $k^2 L \le 2kd - 1$ (the entire strictly dominant regime, $L \le d - 1$ for $k=2$), generic NO instances have $\dim \ker(J_{\Phi_M}^T) = 0$ while YES instances have $\dim \ker(J_{\Phi_M}^T) \ge 1$ — giving a **1-step BPP decision algorithm without even seeing a ciphertext**.
   - Even MORE: for ALL $k^2 L \le 2kd$ (including the exact boundary $L = d$ for $k=2$ and $L = 2d/(r+1)$ for general $r$), $\dim \ker(J_{\Phi_M}^T) = 1$ on generic YES instances, so the unique left-kernel vector directly exposes the **exact MinRank witness $w = (w_1, \dots, w_L)$ up to scale in polynomial time**.
   - The same collapse holds for **structured/sparse SAT-derived MinRank-1 instances** and for **asymmetric rectangular matrices** $M_j \in \mathbb{F}_q^{d_1 \times d_2}$ whenever $L \le \frac{d_1 + d_2}{r+1}$.
5. **Strictly overdetermined regime ($L > \frac{2d}{r+1}$, i.e., $L \ge d + 1$ for $k=2$)**: Here the 1-step Jacobian rank no longer separates YES from NO (both have rank $2kd - 1$ and left kernel dimension $k^2 L - 2kd + 1 \ge k^2 + 1$). However, $\Phi_M$ is **no longer dominant**: its image is a proper algebraic variety of codimension $\ge k^2 + 1$ (at least 5 for $k=2$). Furthermore, standard NP-complete 3-SAT $\to$ MinRank-1 reductions via $X = u u^T$ require $L = \Theta(d^2)$, where $\mathrm{span}(M_1, \dots, M_L)$ has small codimension inside $\mathrm{Sym}_d(\mathbb{F}_q)$ and linearization/rank tests distinguish $C_j = A M_j B$ from uniform $U_j$. Any surviving overdetermined candidate in the intermediate band $d + 1 \le L \ll d^2$ cannot rely on algebraic dominance and would require a new, unanalyzed computational pseudorandomness assumption on high-codimension bilinear image varieties.

---

## 1. Setup and Algebraic Structure

Given a MinRank-$r$ instance $M_1, \dots, M_L \in \mathbb{F}_q^{d \times d}$ (YES iff $\exists w \in \mathbb{F}_q^L \setminus \{0\}$ such that $\mathrm{rank}(\sum_{j=1}^L w_j M_j) \le r$), set $k = r + 1$ (for MinRank-1, $k = 2$).

- **Noise-free encryption of bit $\mu \in \{0, 1\}$**:
  - For $\mu = 0$: sample $A \leftarrow \mathbb{F}_q^{k \times d}$, $B \leftarrow \mathbb{F}_q^{d \times k}$ and output $C_j = A M_j B \in \mathbb{F}_q^{k \times k}$ for $j = 1, \dots, L$.
  - For $\mu = 1$: output uniform $U_j \leftarrow \mathbb{F}_q^{k \times k}$ for $j = 1, \dots, L$.
- **Noise-free zero-test decryption**: given witness $w$, compute $Z(w) = \sum_{j=1}^L w_j C_j$. Output $0$ iff $\det(Z(w)) = 0$.
  - On YES instances with $\mu = 0$, $Z(w) = A (\sum_j w_j M_j) B$ has rank $\le r < k$, so $\det(Z(w)) = 0$ with probability $1$.
  - For $\mu = 1$, $\det(\sum_j w_j U_j) \ne 0$ with probability $1 - O(1/q)$.

The map $\Phi_M : \mathbb{F}_q^{k \times d} \times \mathbb{F}_q^{d \times k} \to (\mathbb{F}_q^{k \times k})^L$ has input dimension $2kd$ and output dimension $k^2 L$. The scaling symmetry $(cA, c^{-1}B) \mapsto A M_j B$ creates a 1-dimensional right kernel $(\Delta A, \Delta B) = (A, -B)$ at every point, so $\mathrm{rank}(J_{\Phi_M}(A, B)) \le 2kd - 1$ always.

---

## 2. Formalized Lean 4 Theorems

All four structural results are formalized sorry-free in `Def_WE_TensorCompress` and its four theorem/solution pairs:

1. `AdvancedEncryption.WE.TensorCompress.square_similarity_invariant`: For invertible $A, B, M_2$ over any commutative ring $K$, $(A M_1 B)(B^{-1} M_2^{-1} A^{-1}) = A (M_1 M_2^{-1}) A^{-1}$ and $(A M_2 B)(B^{-1} M_2^{-1} A^{-1}) = 1$.
2. `AdvancedEncryption.WE.TensorCompress.rect_yes_det_zero`: If $\sum_j w_j M_j = u v^T$, then $\det(\sum_j w_j (A M_j B)) = 0$ for all $A \in K^{2 \times d}, B \in K^{d \times 2}$.
3. `AdvancedEncryption.WE.TensorCompress.stacked_row_dependence_on_yes`: Over any integral domain $K$, if $\sum_j w_j M_j = u v^T$ with $w \ne 0$, then for every $A \in K^{2 \times d}$ there exists $c \in K^{\mathrm{Fin}\,2 \times \mathrm{Fin}\,L} \setminus \{0\}$ with $\sum_{t, j} c_{t, j} (A M_j)_t = 0$.
4. `AdvancedEncryption.WE.TensorCompress.jacobian_left_kernel_on_yes`: If $\sum_j w_j M_j = u v^T$, then for all $(A, B)$ and all tangent directions $(\Delta A, \Delta B)$, the adjugate-trace pairing $\mathrm{tr}(\mathrm{adj}(Z) \cdot dZ)$ vanishes identically, proving $w \otimes \mathrm{adj}(Z)^T \in \ker(J_{\Phi_M}(A, B)^T)$.

---

## 3. Python Cryptanalysis Results (`/tmp/tensor_compress_audit.py`)

### 3.1 Exact Jacobian Rank & Polynomial-Time Witness Recovery ($k=2$ and $k=3$)

| $q$ | $k$ | $d$ | $L$ | Input ($2kd$) | Output ($k^2 L$) | NO rank | NO lker | YES rank | YES lker | Witness Recovery |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---|
| 101 | 2 | 6 | 2 | 24 | 8 | 8 | 0 | 7 | 1 | **EXACT** |
| 101 | 2 | 6 | 3 | 24 | 12 | 12 | 0 | 11 | 1 | **EXACT** |
| 101 | 2 | 6 | 4 | 24 | 16 | 16 | 0 | 15 | 1 | **EXACT** |
| 101 | 2 | 6 | 5 | 24 | 20 | 20 | 0 | 19 | 1 | **EXACT** |
| 101 | 2 | 6 | 6 | 24 | 24 | 23 | 1 | 23 | 1 | **EXACT** (boundary) |
| 101 | 2 | 6 | 8 | 24 | 32 | 23 | 9 | 23 | 9 | N/A (lker=9) |
| 101 | 2 | 10 | 4 | 40 | 16 | 16 | 0 | 15 | 1 | **EXACT** |
| 101 | 2 | 10 | 5 | 40 | 20 | 20 | 0 | 19 | 1 | **EXACT** |
| 101 | 2 | 10 | 7 | 40 | 28 | 28 | 0 | 27 | 1 | **EXACT** |
| 101 | 2 | 10 | 9 | 40 | 36 | 36 | 0 | 35 | 1 | **EXACT** |
| 101 | 2 | 10 | 10 | 40 | 40 | 39 | 1 | 39 | 1 | **EXACT** (boundary) |
| 101 | 2 | 10 | 12 | 40 | 48 | 39 | 9 | 39 | 9 | N/A (lker=9) |
| 257 | 2 | 8 | 6 | 32 | 24 | 24 | 0 | 23 | 1 | **EXACT** |
| 1009 | 2 | 8 | 7 | 32 | 28 | 28 | 0 | 27 | 1 | **EXACT** |
| 101 | 3 | 9 | 2 | 54 | 18 | 18 | 0 | 17 | 1 | **EXACT** |
| 101 | 3 | 9 | 3 | 54 | 27 | 27 | 0 | 26 | 1 | **EXACT** |
| 101 | 3 | 9 | 4 | 54 | 36 | 36 | 0 | 35 | 1 | **EXACT** |
| 101 | 3 | 9 | 5 | 54 | 45 | 45 | 0 | 44 | 1 | **EXACT** |
| 101 | 3 | 9 | 6 | 54 | 54 | 53 | 1 | 53 | 1 | **EXACT** (boundary) |
| 101 | 3 | 9 | 7 | 54 | 63 | 53 | 10 | 53 | 10 | N/A (lker=10) |

### 3.2 Structured / Sparse SAT-Derived MinRank-1 Instances ($k=2, q=101$)

Using sparse symmetric matrices of size $d = n_{\mathrm{vars}} + 1$ with planted Boolean outer products $X^* = (1, x^*)^T (1, x^*)$:

| $n_{\mathrm{vars}}$ ($d$) | $L$ | Output ($4L$) | $4d - 1$ | NO rank (lker) | YES rank (lker) | Witness Recovery |
|---:|---:|---:|---:|---:|---:|:---|
| 7 (8) | 5 | 20 | 31 | 20 (0) | 19 (1) | **EXACT** |
| 7 (8) | 6 | 24 | 31 | 24 (0) | 23 (1) | **EXACT** |
| 7 (8) | 7 | 28 | 31 | 28 (0) | 27 (1) | **EXACT** |
| 9 (10) | 7 | 28 | 39 | 28 (0) | 27 (1) | **EXACT** |
| 9 (10) | 8 | 32 | 39 | 32 (0) | 31 (1) | **EXACT** |
| 9 (10) | 9 | 36 | 39 | 36 (0) | 35 (1) | **EXACT** |

### 3.3 Asymmetric Rectangular Matrices $M_j \in \mathbb{F}_q^{d_1 \times d_2}$ ($k=2, q=101$)

| $(d_1, d_2, L)$ | $2(d_1+d_2)-1$ | Output ($4L$) | NO rank (lker) | YES rank (lker) | Witness Recovery |
|:---|---:|---:|---:|---:|:---|
| $(4, 8, 5)$ | 23 | 20 | 20 (0) | 19 (1) | **EXACT** |
| $(4, 8, 6)$ | 23 | 24 | 23 (1) | 23 (1) | **EXACT** (boundary) |
| $(5, 10, 7)$ | 29 | 28 | 28 (0) | 27 (1) | **EXACT** |
| $(5, 10, 8)$ | 29 | 32 | 29 (3) | 29 (3) | N/A (lker=3) |

### 3.4 Output Distribution & Fiber Uniformity on NO Instances ($k=2$)

| $(q, d, L)$ | Trials | Sampling | Expected $\Pr[\det=0]$ | Observed $\Pr[\det=0]$ | Collision Ratio |
|:---|---:|:---|---:|---:|---:|
| $(5, 3, 2)$ | 50,000 | Uniform $A, B$ | 0.23200 | 0.33952 | 2.2088 |
| $(5, 3, 2)$ | 50,000 | Full-rank $A, B$ | 0.23200 | 0.19539 | 1.1928 |
| $(7, 4, 3)$ | 50,000 | Uniform $A, B$ | 0.16035 | 0.16393 | — |
| $(11, 4, 3)$ | 50,000 | Uniform $A, B$ | 0.09842 | 0.09993 | — |
| $(101, 6, 5)$ | 20,000 | Uniform $A, B$ | 0.01000 | 0.01038 | — |

At small $q$, rank deficiency of $(A, B)$ and non-constant fiber sizes produce visible $\det(C_j)=0$ and collision bias; as $q$ grows, the marginal bias decays as $O(1/q)$. However, this marginal near-uniformity on NO instances is moot in the dominance regime because the **instance itself** $(M_1, \dots, M_L)$ is broken in BPP by the Jacobian Left-Kernel Attack before encryption even occurs.

---

## 4. NP-Hardness vs. Dominance Barrier

The Jacobian Left-Kernel Attack proves a fundamental impossibility barrier for any algebraic WE built from dominant polynomial compression $\Phi_M$ with a smooth polynomial zero-test $f_w(C) = \det(\sum_j w_j C_j) = 0$:

- Whenever $\Phi_M$ is dominant on NO instances ($\mathrm{rank}\, J_{\Phi_M} = \dim(\text{output})$), ANY non-trivial algebraic identity $f_w(\Phi_M(A, B)) \equiv 0$ on YES instances forces $\nabla f_w(\Phi_M(A, B)) \cdot J_{\Phi_M}(A, B) \equiv 0$, immediately dropping the Jacobian rank on YES instances and collapsing the underlying decision language to **BPP**!
- Consequently, **no NP-hard language can admit a dominant noise-free algebraic encryption map with an exact polynomial zero-test** (unless $\mathrm{NP} \subseteq \mathrm{BPP}$).
- Specifically for MinRank-$r$:
  - The dominance regime $L \le \frac{2d}{r+1}$ (and $L \le \frac{d_1 + d_2}{r+1}$ for rectangular $M_j$) is unconditionally in **BPP with exact witness recovery**.
  - Standard NP-completeness reductions (3-SAT / MQ $\to$ MinRank-1 via $X = u u^T$) place $L = \Theta(d^2) \gg d$, deep in the non-dominant overdetermined regime where $\Phi_M$ maps into a thin variety of codimension $\Theta(d^2)$.

---

## 5. Landscape Survey: Higher-Dimensional Isogenies and Post-Quantum WE

We also audited whether recent breakthroughs in **higher-dimensional isogeny-based cryptography** can bypass the above algebraic barrier to yield a noise-free post-quantum WE zero-test:

- **Kani's Lemma in dimension 2 and 4**: Glues two elliptic curves (or abelian surfaces) along isomorphic $N$-torsion subgroups via an $(N, N)$-isogeny of abelian surfaces (or 4-dimensional abelian varieties) to evaluate arbitrary-degree isogenies in polynomial time.
- **SQIsignHD (Dartois–Leroux–Robert–Wesolowski, Eurocrypt 2024)**: Uses Kani's lemma in dimension 4 to build compact post-quantum signatures from the Deuring correspondence without needing smooth-degree response isogenies.
- **POKÉ (Basso–Maino–Pope, Eurocrypt 2025)**: Uses higher-dimensional isogeny evaluations (via Kani's lemma) to build efficient post-quantum PKE/KEM from the hidden-isogeny / torsion-point evaluation framework.
- **PIKE (ePrint 2026/473)**: Extends higher-dimensional isogeny PKE with **pairing-assisted** techniques (using the Weil/Tate pairing on torsion points to check or transport structure across isogenies).

**Why higher-dimensional isogenies still do not give post-quantum WE**:
1. **No post-quantum bilinear group**: In elliptic curves over $\mathbb{F}_{p^k}$, the Weil/Tate pairing acts on $E[N]$ where discrete logarithms are broken in quantum polynomial time by Shor's algorithm. Isogeny-based schemes achieve post-quantum security by hiding the *isogeny* (an endomorphism/morphism between curves), NOT by hiding discrete logarithms in $E[N]$.
2. **Pairing-assisted $\neq$ non-interactive bilinear zero-test on hidden isogenies**: In POKÉ and PIKE, pairings are used on known torsion bases to verify degree/orthogonality or to compress public keys, not to evaluate a secret-key-free multilinear/quadratic zero-test on an NP witness without revealing the hidden isogeny.
3. **Obstruction to WE**: Constructing WE from isogenies would require a homomorphic evaluation of an NP verification circuit *inside the hidden isogeny class* (e.g., an encrypted-isogeny-walk or non-interactive graded encoding over supersingular isogeny graphs) whose terminal state can be zero-tested iff the witness is valid. No such graded encoding or non-interactive zero-test is known in dimension 1, 2, or 4.
