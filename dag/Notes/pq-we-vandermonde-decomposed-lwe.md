---
title: Hidden-Power Vandermonde Decomposed LWE as a circuit-independent falsifiable assumption for folded WE
refs: [definition:WE_CircuitSAT_Capped, definition:DecomposedLWE, definition:WE_VandermondeDLWE]
tags: [witness-encryption, assumption, decomposed-lwe, vandermonde, folding]
---

## 1. Motivation and Circuit-Independent Falsifiability

In `definition:WE_VandermondeDLWE` (`AdvancedEncryption.WE.Assumptions.VandermondeDLWE.decision`),
we formalize **Hidden-Power Vandermonde Decomposed LWE** as a `SigabaNeo.Assumption` targeting
`definition:WE_CircuitSAT_Capped` (NAND-circuit SAT with 128 inputs, $2^{12} = 4096$ gates,
$\lambda = \kappa = 128$, cost $\le 2^{100}$).

For parameters $p = (k, m, q, t, \sigma, \tilde{\sigma})$ with $n = k \lceil \log_2 q \rceil$ and
gadget matrix $G = I_k \otimes (1, 2, \dots, 2^{\lceil \log_2 q \rceil - 1}) \in \mathbb{Z}_q^{k \times n}$,
the assumption compares two explicit `PMF (List Bool)` distributions:

- **Real law** (`realLaw p`): sample $A_i \leftarrow \mathbb{Z}_q^{k \times m}$ uniform,
  $B_j \leftarrow D_\sigma^{m \times n}$, $s \leftarrow \mathbb{Z}_q^k$ uniform, a hidden folding
  challenge $r \leftarrow \mathbb{Z}_q$ uniform, and $e_{i,j} \leftarrow D_{\tilde{\sigma}}^n$,
  and output $(A_i, B_j, y_{i,j})_{i,j \in [t]}$ where
  $$y_{i,j} = s^\top A_i B_j + r^i \cdot s^\top G \cdot \delta_{i,j} + e_{i,j}^\top \pmod q.$$
- **Ideal law** (`DecomposedLWE.idealLaw p`): same $(A_i, B_j)$, with uniform
  $u_{i,j} \leftarrow \mathbb{Z}_q^n$.

This assumption is:
1. **Strictly circuit-independent**: its instance distribution depends only on the integer tuple
   $(k, m, q, t, \sigma, \tilde{\sigma})$ and contains no circuit description, witness, or
   auxiliary-input distribution (unlike evasive LWE or iO).
2. **Falsifiable**: `decision.problem p := Problem.decision (realLaw p) (DecomposedLWE.idealLaw p)`
   is a standard non-interactive distinguishing game between two efficiently sampleable
   distributions. Any distinguisher with advantage exceeding the claimed bound refutes the
   assumption directly.

## 2. Relation to Decomposed LWE and the Public-Fold Obstruction

`definition:WE_VandermondeDLWE` extends Abram–Malavolta–Roy's Decomposed LWE
(`definition:DecomposedLWE`, CRYPTO 2025, ePrint 2025/339) by replacing the fixed diagonal gadget
weight $1$ with hidden Vandermonde powers $r^i$ for $r \leftarrow \mathbb{Z}_q$:

- **Exact specialization at $r = 1$** (`AdvancedEncryption.WE.Assumptions.VandermondeDLWE.realLawAt_one_eq_decomposed`):
  fixing the hidden challenge to $r = 1$ yields `realLawAt p 1 = DecomposedLWE.realLaw p`
  identically.
- **Addressing the public-fold obstruction (PR #267)**
  (`AdvancedEncryption.WE.Assumptions.VandermondeDLWE.honest_cancellation`):
  in folded WE constructions over Decomposed LWE, publishing folding weights lets an adversary
  construct low-norm linear combinations that cancel constraint residuals before secret hiding.
  With hidden powers $r^i$, forming a $c$-weighted linear combination of diagonal blocks produces
  `weightedDiagonalSum p r s c l`:
  $$\sum_{i=0}^{t-1} c_i \cdot \bigl(r^i \cdot (s^\top G)_l\bigr)
    = \Bigl(\sum_{i=0}^{t-1} c_i r^i\Bigr) (s^\top G)_l \pmod q.$$
  - If all constraints are satisfied ($\forall i, c_i = 0$), the gadget term vanishes identically
    for every $r \in \mathbb{Z}_q$ (exact honest cancellation).
  - Conversely, when $q$ is prime, $c \neq 0$, and $(s^\top G)_l \neq 0$, the univariate polynomial
    $P(X) = \sum_{i=0}^{t-1} c_i X^i \in \mathbb{Z}_q[X]$ is nonzero of degree $\le t - 1$, so at
    most $t - 1$ choices of $r \in \mathbb{Z}_q$ make the weighted sum vanish (probability at most
    $(t-1)/q$, negligible for large prime $q$).

## 3. Concrete Parameter Point (`weCappedParams`) and Cost Estimate

`AdvancedEncryption.WE.Assumptions.VandermondeDLWE.weCappedParams` instantiates the assumption
for `WE_CircuitSAT_Capped` ($128$ inputs, $2^{12} = 4096$ NAND gates):

| Parameter | Value | Role |
| --- | --- | --- |
| $t$ | $4226$ | $128$ input wires $+ 4096$ NAND gates $+ 1$ output $+ 1$ constant-$1$ slot |
| $q$ | $2^{255} - 19$ | Prime modulus, $\lceil \log_2 q \rceil = 255$ |
| $k$ | $4096$ | LWE secret dimension |
| $n$ | $1{,}044{,}480$ | $k \cdot \lceil \log_2 q \rceil$ |
| $m$ | $2{,}088{,}960$ | $2 k \lceil \log_2 q \rceil$ (satisfies Theorem 4.2 lower bound) |
| $\sigma$ | $8192 = 2^{13}$ | $\sigma^2 = 67{,}108{,}864 \ge k \lceil \log_2 q \rceil \lceil \log_2 m \rceil = 21{,}934{,}080$ |
| $\tilde{\sigma}$ | $2^{128} \cdot 8192 = 2^{141}$ | Satisfies $\tilde{\sigma} \ge 2^{128} \sigma$; $\log_2(q / \tilde{\sigma}) = 114.00$ bits |

A sandboxed Python check confirmed all Theorem 4.2 regime inequalities of `DecomposedLWE.H`:
- Core-SVP estimate for the underlying plain LWE instance ($k = 4096$, $\log_2(q/\tilde{\sigma}) = 114$):
  BKZ blocksize $\beta \approx 930$, corresponding to $\approx 271.6$ classical bits and
  $\approx 246.5$ post-quantum bits (well above $\lambda = 128$).
- Instance size: $A$ takes $\approx 2^{53.0}$ bits, $B$ takes $\approx 2^{57.0}$ bits, and $y$
  takes $\approx 2^{52.1}$ bits, leaving $> 35$ bits of headroom below the $2^{100}$ cost cap of
  `WE_CircuitSAT_Capped`.
- A small-prime numerical sanity check ($q = 1009$, $k = 3$, $t = 5$, $m = 60$, bounded noise)
  verified $1009/1009$ vanishing $r$'s for $c = 0$, $0/1009 \le 4$ vanishing $r$'s for a nonzero
  $c$, and no obvious first-moment bias in noisy $y_{i,j}$ (sample mean $476.1$ vs uniform
  expectation $504.0$ over $750$ entries).

## 4. Explicit Attack Surface for Cryptanalysis AI (`tests_assumption`)

The security function `decision.H := DecomposedLWE.H` is an **explicit conjecture**. Independent
Cryptanalysis AI review (`tests_assumption`) should target the following potential weaknesses:

1. **Rank-1 / Vandermonde ratio syzygies between diagonal and off-diagonal blocks.**
   For each $i$, the off-diagonal blocks $y_{i,j} = s^\top A_i B_j + e_{i,j}^\top$ ($j \neq i$)
   depend on $s^\top A_i$ and the public short matrices $B_j$, while the diagonal block
   $y_{i,i} = s^\top A_i B_i + r^i s^\top G + e_{i,i}^\top$ adds a rank-1 Vandermonde multiple of
   $s^\top G$. If $B_i$ lies in (or close to) the column span of $\{B_j\}_{j \neq i}$ with low-norm
   coefficients, an attacker can form a short linear combination eliminating $s^\top A_i B_i$ to
   isolate noisy multiples $r^i s^\top G + e'_i$, and then test ratio/Hankel rank relations
   $(r^{i+1} s^\top G)(r^{i-1} s^\top G) - (r^i s^\top G)^2 = 0$ across $i$.
2. **The $r = 0$ edge event.**
   Because $r$ is sampled uniformly from $\mathbb{Z}_q$, $r = 0$ occurs with probability $1/q$.
   When $r = 0$, all diagonal terms for $i \ge 1$ vanish (`0 ^ i = 0` for $i \ge 1$, while
   `0 ^ 0 = 1`), collapsing the instance to a single non-trivial diagonal block at $i = 0$. For
   $q = 2^{255} - 19$ this event has negligible probability $2^{-255}$, but for small $q$ it is a
   direct distinguishing signal.
3. **Arora–Ge, Gröbner-basis, and commutator attacks on shared $B_j$ and powers $r^i$.**
   All $t$ rows share the same $B_j$ matrices and the same secret $s$, and the diagonal shifts are
   coupled by powers of a single scalar $r$. Algebraic attacks exploiting shared $B_j$ (e.g.,
   commutator / bilinear elimination) or low-degree relations among $r^i$ could outperform generic
   BKZ on the $t^2 n$-sample LWE instance.
4. **Audit of `DecomposedLWE.H`.**
   As noted in `Def_DecomposedLWE.lean`, `DecomposedLWE.H` treats the $t^2 n$ samples as plain LWE
   with independent uniform matrices and reduces only to $t$-succinct LWE. Cryptanalysis AI should
   audit whether `DecomposedLWE.H` overestimates security for `weCappedParams` or for any parameter
   family in the Theorem 4.2 regime (e.g., when $t$ is large relative to $m/n$ so the $B_j$
   columns become linearly dependent with short relations!).
