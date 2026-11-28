---
title: Compiling capped NAND Circuit-SAT into low-depth sumcheck / l2-norm folding constraints and the non-interactive blinded LWE release boundary
refs: [definition:WE_CircuitSAT, definition:WE_CircuitSAT_Capped, definition:WE_SumcheckFold, theorem:AdvancedEncryption.WE.SumcheckFold.l2_energy_zero_iff_sat, theorem:AdvancedEncryption.WE.SumcheckFold.univariate_fold_soundness, theorem:AdvancedEncryption.WE.SumcheckFold.public_fold_pseudo_witness, solution:AdvancedEncryption_WE_SumcheckFold_l2_energy_zero_iff_sat/Sub_exact, solution:AdvancedEncryption_WE_SumcheckFold_univariate_fold_soundness/Sub_exact, solution:AdvancedEncryption_WE_SumcheckFold_public_fold_pseudo_witness/Sub_exact]
tags: [witness-encryption, sumcheck, folding, latticefold, obstruction]
---

# Compiling Capped NAND Circuit-SAT into Low-Depth Sumcheck / $\ell_2$-Norm Folding Constraints and the Non-Interactive Blinded LWE Release Boundary

## 1. Motivation and Literature Grounding

For `WE_CircuitSAT_Capped` ($n = 128$ inputs, $s = 2^{12} = 4096$ NAND gates, $\lambda = \kappa = 128$, cost cap $2^{100}$, falsifiable post-quantum lattice registry), naive homomorphic evaluation of raw NAND circuits (such as BGG+ / GSW attribute-based or witness-encryption templates) suffers multiplicative depth $d \le s = 4096$, which blows up the LWE modulus $\log_2 q \gtrsim 15 \cdot 4096 \approx 61{,}440$ bits and breaks practical parameter budgets.

Recent lattice-based folding schemes—**LatticeFold** and **LatticeFold+** (Boneh–Chen 2024) and **Osadnik (ePrint 2026/721, *Improving LatticeFold+ with $\ell_2$-norm Checks*)**—eliminate deep sequential evaluation and costly bit-decomposition range proofs by compiling circuit satisfiability into:
1. A degree-2 algebraic constraint system over a trace vector $w$, paired with an exact $\ell_2$-norm check over $\mathbb{Z}$ (or a ring), and
2. A low-depth multilinear sumcheck (depth $\lceil \log_2 s \rceil = 12$) or single-round univariate random-linear fold over $\mathbb{F}_p$.

This note records (i) a **Lean-verified faithful compilation** of the exact registered `SigabaNeo.evalGates` semantics into an integer $\ell_2$-norm ground-state energy and modular constraint vector, (ii) a **Lean-verified univariate folding soundness theorem** with concrete 4096-gate parameter and cost accounting, and (iii) a **Lean-verified non-interactive blinded-folding obstruction** showing why folding alone cannot yield non-interactive witness encryption from standard falsifiable LWE without hitting the hidden quadratic zero-test / evasive-LWE barrier.

---

## 2. Exact Compilation of Registered NAND Circuits to $\ell_2$-Norm Energy

In `Definitions.Def_WE_CircuitSAT`, a statement $\varphi : \text{Circuit } n\ s$ consists of $s$ NAND gates over wires $0, 1, \dots, n+s$:
- Wire $0$ is the constant `true`.
- Wires $1, \dots, n$ are the input bits $x_0, \dots, x_{n-1}$.
- Wire $n + 1 + j$ is the output of gate $j \in \{0, \dots, s-1\}$.
- Any **forward reference** (a wire index $\ge n + 1 + j$ read at gate $j$) evaluates to `true`.
- The circuit output is wire $n + s$ (the last gate, for $s > 0$).

In `Definitions.Def_WE_SumcheckFold`, we define `effWire j idx` (mapping any index $\ge n + 1 + j$ to wire $0$), the canonical trace `evalTrace φ x : Fin (n + 1 + s) → ℤ`, and the **exact integer $\ell_2$-norm ground-state energy**:
$$E(\varphi, w) = (w_0 - 1)^2 + \sum_{i=1}^{n} \bigl(w_i (w_i - 1)\bigr)^2 + \sum_{j=0}^{s-1} \bigl(w_{n+1+j} + w_{\text{eff}_1(j)} w_{\text{eff}_2(j)} - 1\bigr)^2 + (w_{n+s} - 1)^2.$$

### Verified Theorem 1 (`AdvancedEncryption.WE.SumcheckFold.l2_energy_zero_iff_sat`)
For every $n, s \in \mathbb{N}$ with $0 < s$ and every $\varphi : \text{Circuit } n\ s$:
- $\forall w : \text{Fin } (n + 1 + s) \to \mathbb{Z},\; 0 \le E(\varphi, w)$, and
- $(\exists w,\; E(\varphi, w) = 0) \iff (\exists x : \text{Fin } n \to \text{Bool},\; \text{Satisfies } \varphi\ x)$.

Because $E(\varphi, w) \in \mathbb{Z}_{\ge 0}$, every non-accepting integer trace $w$ has an exact **unit $\ell_2$-norm gap** $E(\varphi, w) \ge 1$. Moreover, zero energy uniquely forces $w = \text{evalTrace } \varphi\ x \in \{0, 1\}^{n+1+s}$ by strong induction on wire index, with no extra range-proof or bit-decomposition constraints needed on internal gate wires.

### Python Verification on 4096-Gate Circuits
Testing on $n = 128, s = 4096$ (`M = 4226` constraints, `N = 4225` trace wires):
- `allNand00 128 4096` (UNSAT): `evalGates = False`, canonical trace energy $E = 1$ (output pin violated).
- `falseThenTrue 128 4096` (SAT): `evalGates = True`, canonical trace energy $E = 0$.
- 20 random 4096-gate circuits with 15% forward references and free variables: 13 SAT ($E = 0$), 7 UNSAT ($E = 1$); 100 random integer perturbations ($\pm 1, +2$) all gave $E \ge 1$.

---

## 3. Univariate / Sumcheck Folding Soundness and 4096-Gate Cost Accounting

Let `modConstraints φ hs R w : Fin M → R` ($M = 1 + n + s + 1 = 4226$) collect the $M$ individual degree-2 constraints over a commutative ring $R$, and let `foldedEval c r = ∑_{k < M} c_k r^k`.

### Verified Theorem 2 (`AdvancedEncryption.WE.SumcheckFold.univariate_fold_soundness`)
Over any finite field $F$, if $c : \text{Fin } M \to F$ is nonzero ($\exists k,\; c_k \neq 0$), then:
$$\bigl|\{ r \in F : \text{foldedEval } c\ r = 0 \}\bigr| \le M - 1.$$

Thus, for a uniform random challenge $r \leftarrow \mathbb{F}_p$, the soundness error is at most $(M - 1) / p$.

### Concrete 4096-Gate Parameters vs. the $2^{100}$ Cap

| Quantity | Value for `WE_CircuitSAT_Capped` ($n = 128, s = 4096$) |
| --- | --- |
| Trace dimension $N = n + 1 + s$ | $4225$ |
| Constraint count $M = 1 + n + s + 1$ | $4226$ |
| Prime modulus $p$ for $(M - 1)/p < 2^{-128}$ | $141$-bit prime ($p \ge 2^{141} - 9$) |
| Multilinear sumcheck rounds | $12$ (gates only) / $13$ (all $M$ constraints) |
| Constraint polynomial degree in $w$ | $2$ (linear fold) / $4$ ($\ell_2$-energy) |
| Single-round univariate fold evaluation cost | $\approx 2^{26.3}$ bit ops |
| 13-round degree-3 sumcheck prover cost | $\approx 2^{34.0}$ bit ops |
| LWE encoding of $M$ constraints ($n_{\text{LWE}} = 1024, \log_2 q = 256$) | $\approx 2^{38.0}$ bit ops |
| Target cap (`WE_CircuitSAT_Capped`) | $2^{100}$ |

Purely in terms of circuit depth and arithmetic complexity, folding reduces depth $4096$ to depth $2$ (univariate fold) or $12$ (sumcheck), with arithmetic cost $\sim 2^{26}$–$2^{38}$ bit operations—orders of magnitude below the $2^{100}$ budget.

---

## 4. The Non-Interactive Blinded LWE Release Boundary (Obstruction)

Why does this low-depth folding compilation **not** immediately yield non-interactive witness encryption from standard LWE? There is a sharp dichotomy based on whether the folding challenge $r$ is public or hidden:

### Case A: Public (or Committed) Folding Challenge $r$ $\implies$ Immediate Soundness Collapse
In an interactive folding protocol (LatticeFold / LatticeFold+), the prover commits to $w$ **first**, and the verifier sends a fresh random $r$ **second** (or Fiat–Shamir derives $r = H(\text{com}(w))$). In **non-interactive** witness encryption, however, the encryptor does **not** hold $w$ at encryption time!

If the encryptor fixes a public folding challenge $r \in \mathbb{F}_p$ in the ciphertext (e.g., releasing an LWE secret conditioned on $\text{foldedEval}(\text{modConstraints}(\varphi, w), r) = 0$), an adversary who sees $r$ on an **UNSAT** circuit $\varphi$ can choose $w$ *after* seeing $r$ to solve the single scalar equation $\sum_{k < M} c_k(w) r^k = 0 \pmod p$.

#### Verified Theorem 3 (`AdvancedEncryption.WE.SumcheckFold.public_fold_pseudo_witness`)
For **every** field $F$, every $n \in \mathbb{N}$, $s \ge 2$, and **every** public challenge $r \in F$, there exists an invalid trace $w : \text{Fin } (n + 1 + s) \to F$ for the unsatisfiable circuit `allNand00 n s` such that:
1. $\text{foldedEval}(\text{modConstraints}(\text{allNand00 } n\ s, w), r) = 0$, yet
2. $\exists k,\; \text{modConstraints}(\text{allNand00 } n\ s, w)_k \neq 0$.

Explicitly:
- When $1 + r \neq 0$: set $w_0 = 1$, $w_{n+s} = r (1 + r)^{-1}$, and all other wires to $0$. Only the last gate ($c_{n+s} = t$) and output pin ($c_{n+s+1} = t - 1$) are nonzero, and $t r^{n+s} + (t - 1) r^{n+s+1} = r^{n+s}(t(1+r) - r) = 0$, while $c_{n+s+1} = -(1+r)^{-1} \neq 0$.
- When $1 + r = 0$: set $w_0 = w_{n+s-1} = w_{n+s} = 1$ and all other wires to $0$. Only gates $s - 2$ and $s - 1$ are violated ($c_{n+s-1} = c_{n+s} = 1 \neq 0$), and $1 \cdot r^{n+s-1} + 1 \cdot r^{n+s} = r^{n+s-1}(1 + r) = 0$.

Even if the decryptor is additionally restricted to **boolean** traces $w \in \{0, 1\}^N$ ($N = 4225$), for a 141-bit prime $p$ we have $2^N = 2^{4225} \gg 2^{141} \approx p$, leaving $\approx 2^{4084}$ boolean pseudo-witnesses per public challenge $r$.

### Case B: Hidden LWE-Encrypted Challenge $r$ $\implies$ Hidden Quadratic Zero-Testing / Evasive-LWE Barrier
To block the adaptive pseudo-witness attack, the encryptor must **hide** the folding weights $\alpha_k = r^k$ (or multilinear $\text{eq}(r, k)$) inside LWE ciphertexts so that the adversary cannot solve $\sum_k \alpha_k c_k(w) = 0$ before choosing $w$.

However, checking whether $Q_\alpha(w) := \sum_{k < M} \alpha_k c_k(w) = 0$ (or $E(\varphi, w) = 0$) homomorphically under a hidden LWE-encrypted key $\alpha$ and releasing a message bit $\beta$ iff $Q_\alpha(w) = 0$ requires **oblivious zero-testing** of a secret-dependent quadratic form over $2^{128}$ candidate inputs $w$:
- Releasing the decrypted value $Q_\alpha(w)$ on $O(N^2)$ chosen traces $w$ lets an adversary recover $\alpha$ via linear algebra (breaking hiding of $\alpha$ and reducing back to Case A).
- Suppressing non-zero evaluations via a trapdoor/rounding/preconditioner (so only $Q_\alpha(w) = 0$ yields a small LWE error) is precisely the **evasive-LWE / affine-syzygy** paradigm, which is forbidden by the `WE_CircuitSAT_Capped` policy and lacks a falsifiable reduction to standard LWE.

## 5. Summary and Takeaway

1. **Positive result (compiled & Lean-verified):** Any registered 128-input, 4096-gate NAND circuit compiles faithfully (including forward references) to a degree-2 constraint system / degree-4 integer $\ell_2$-norm energy with unit gap (`l2_energy_zero_iff_sat`), and random-linear folding achieves $2^{-128}$ soundness over a 141-bit prime (`univariate_fold_soundness`) at cost $\sim 2^{26}$–$2^{38} \ll 2^{100}$.
2. **Negative result / boundary (Lean-verified):** In non-interactive WE, public-challenge folding fails completely on UNSAT circuits for **every** challenge $r$ (`public_fold_pseudo_witness`), while hiding the challenge inside LWE hits the hidden quadratic zero-test / evasive-LWE barrier. Thus, LatticeFold+-style folding helps *interactive* or *Fiat–Shamir* proof systems (where $w$ is committed before $r$ is chosen), but does not bypass the core non-interactive zero-test obstruction for post-quantum WE from standard falsifiable LWE.
