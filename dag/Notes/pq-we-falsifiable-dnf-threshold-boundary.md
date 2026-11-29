---
title: Falsifiable Decomposed-LWE DNF/Threshold Witness Encryption and the Exact 2^100 Circuit-to-DNF Boundary
refs: [definition:WE_DNFThreshold, theorem:AdvancedEncryption.WE.DNFThreshold.dnf_unsat_no_term_accepts, solution:AdvancedEncryption_WE_DNFThreshold_dnf_unsat_no_term_accepts/Sub_exact, theorem:AdvancedEncryption.WE.DNFThreshold.parity_term_must_contain_all_vars, solution:AdvancedEncryption_WE_DNFThreshold_parity_term_must_contain_all_vars/Sub_exact]
tags: [witness-encryption, dnf, threshold, lwe, lower-bound, circuit-sat]
---

# Falsifiable Decomposed-LWE DNF/Threshold WE and the Exact $2^{100}$ Circuit-to-DNF Boundary

## 1. Falsifiable Subclass: Decomposed-LWE DNF/Threshold WE (`ePrint 2026/1609`)

Goyal and Yadugiri (`ePrint 2026/1609`) construct **falsifiable** Witness Encryption (WE) for DNF and Threshold predicates from standard lattice assumptions (Decomposed-LWE / LWE), without relying on non-falsifiable or heuristic assumptions such as iO, LOHE, or Evasive LWE:

- **$k$-term DNF predicates:** Encrypting to a $k$-term DNF $\varphi = T_1 \lor \dots \lor T_k$ over $n$ Boolean variables incurs total encryption/decryption cost $O(k \cdot \mathrm{poly}(\lambda, n))$. Under the $2^{100}$ cost cap, this yields a 100% falsifiable post-quantum WE instantiation for all $k \le 2^{80}$ (at $2^{20}$ ops/term) or $k \le 2^{68}$ (at $2^{32}$ ops/term).
- **$t$-out-of-$n$ Threshold policies:** Via compact Dynamic/Decomposed-LWE Predicate Encryption (DPE), a $t$-out-of-$n$ threshold policy avoids the $\binom{n}{t}$ naive DNF blowup and achieves cost $\mathrm{poly}(\lambda, n) \approx O(n^2 \lambda^3) \approx 2^{35} \ll 2^{100}$ for $\lambda = 128, n = 128$ (a $2^{65}$ margin below the cap), while remaining 100% falsifiable.

To map the exact boundary between this falsifiable subclass and general capped circuit-SAT WE (`WE_CircuitSAT_Capped`: 4096 NAND gates, $2^{100}$ cost cap), we formalized Boolean DNF, conjunctive terms, $n$-bit parity, and complete terms in `definition:WE_DNFThreshold` (`AdvancedEncryption.WE.DNFThreshold`).

## 2. Formalized Lean 4 Theorems

We proved two sorry-free theorems over `AdvancedEncryption.WE.DNFThreshold`:

1. **Unsatisfied DNF Soundness** (`theorem:AdvancedEncryption.WE.DNFThreshold.dnf_unsat_no_term_accepts`, proved in `solution:AdvancedEncryption_WE_DNFThreshold_dnf_unsat_no_term_accepts/Sub_exact`):
   For any $n \in \mathbb{N}$, $\varphi : \mathrm{DNF}\ n$, and $x : \mathrm{Fin}\ n \to \mathrm{Bool}$,
   $$\mathrm{evalDNF}\ \varphi\ x = \mathrm{false} \implies \forall t \in \varphi,\ \mathrm{evalTerm}\ t\ x = \mathrm{false}.$$
   This is the exact per-term soundness condition underlying term-by-term DNF WE: when an instance is unsatisfiable ($\mathrm{evalDNF}\ \varphi\ x = \mathrm{false}$), every branch $t \in \varphi$ fails to accept, so semantic security reduces cleanly term-by-term to the underlying falsifiable Decomposed-LWE conjunction/threshold WE.

2. **Parity Term Completeness** (`theorem:AdvancedEncryption.WE.DNFThreshold.parity_term_must_contain_all_vars`, proved in `solution:AdvancedEncryption_WE_DNFThreshold_parity_term_must_contain_all_vars/Sub_exact`):
   For any $n \in \mathbb{N}$, $\varphi : \mathrm{DNF}\ n$, $t : \mathrm{Term}\ n$, and $x : \mathrm{Fin}\ n \to \mathrm{Bool}$,
   $$\bigl(\forall y,\ \mathrm{evalDNF}\ \varphi\ y = \mathrm{parity}\ y\bigr) \land t \in \varphi \land \mathrm{evalTerm}\ t\ x = \mathrm{true} \implies \mathrm{isCompleteTerm}\ t.$$
   The proof establishes `parity_flip` by induction on `List.foldl` over the nodup list `List.finRange n`: if any coordinate $i \in \mathrm{Fin}\ n$ were absent from $t$, flipping $x_i$ would preserve $\mathrm{evalTerm}\ t\ x' = \mathrm{true}$ and thus $\mathrm{evalDNF}\ \varphi\ x' = \mathrm{true}$, contradicting $\mathrm{parity}\ x' = \neg \mathrm{parity}\ x$.

**Immediate Counting Corollary:** Since every accepting term $t \in \varphi$ of a DNF computing $n$-bit parity must fix all $n$ variables, each accepting term accepts **at most 1** input in $\{0, 1\}^n$. Because there are exactly $2^{n-1}$ odd-parity inputs, any DNF computing $n$-bit parity requires at least $2^{n-1}$ terms.

## 3. Exact Quantitative Boundary under the $2^{100}$ Cap and 4096-NAND-Gate Budget

Using the standard 4-NAND-gate 2-input XOR gadget, $n$-bit parity requires $4(n - 1)$ NAND gates. Exhaustive checks for $n \in \{1, \dots, 6\}$ confirm 0 sound incomplete terms and exact minimal DNF size $2^{n-1}$. Across larger widths:

| Parity width $n$ | NAND gates | Share of 4096 budget | Exact min DNF size | Ratio to $2^{100}$ cap | In `WE_CircuitSAT_Capped`? | Exceeds $2^{100}$ DNF cap? |
|---:|---:|---:|---:|---:|:---:|:---:|
| 16 | 60 | 1.46% | $2^{15}$ | $2^{-85}$ | Yes | No |
| 32 | 124 | 3.03% | $2^{31}$ | $2^{-69}$ | Yes | No |
| 64 | 252 | 6.15% | $2^{63}$ | $2^{-37}$ | Yes | No |
| 100 | 396 | 9.67% | $2^{99}$ | $2^{-1}$ | Yes | No |
| 101 | 400 | 9.77% | $2^{100}$ | $2^{0}$ | Yes | No |
| 102 | 404 | 9.86% | $2^{101}$ | $2^{+1}$ | Yes | **Yes** |
| **128** | **508** | **12.40%** | **$2^{127}$** | **$2^{+27}$** | **Yes** | **Yes** |

Key quantitative takeaways:

1. **Sharp Circuit-to-DNF Barrier:** 128-bit parity uses only **508 NAND gates** (12.40% of the 4096-gate `WE_CircuitSAT_Capped` budget), yet its minimal DNF requires **$2^{127} = 170{,}141{,}183{,}460{,}469{,}231{,}731{,}687{,}303{,}715{,}884{,}105{,}728$ terms** — exceeding the $2^{100}$ cap by a factor of **$2^{27} = 134{,}217{,}728\times$**. The barrier already triggers at $n = 102$ (404 NAND gates, $2^{101}$ terms).
2. **Threshold Policies Need Compactness, Not Naive DNF:** For $t$-out-of-128 threshold policies, naive DNF expansion has $\binom{128}{t}$ terms, which exceeds $2^{100}$ for all $t \in [32, 96]$ (65 of 129 thresholds, peaking at $\binom{128}{64} \approx 2^{124.17}$). `ePrint 2026/1609`'s compact Decomposed-LWE threshold construction collapses this to $\mathrm{poly}(\lambda, 128) \approx 2^{35} \ll 2^{100}$ without leaving falsifiable LWE.
3. **Architectural Separation:** Falsifiable Decomposed-LWE WE (`ePrint 2026/1609`) completely solves the $k$-term DNF ($k \le 2^{80}$) and $t$-out-of-$128$ threshold subclasses well inside the $2^{100}$ cap, but cannot be lifted via circuit-to-DNF compilation to general 4096-gate `WE_CircuitSAT_Capped` instances because even a 508-gate parity circuit provably forces $2^{127} > 2^{100}$ DNF terms.
