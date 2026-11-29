---
title: Post-Quantum Witness Encryption: Atlas of Unexplored NP-Complete Problems and Unified Structural Taxonomy
refs: [definition:WE_NPAtlas, theorem:AdvancedEncryption.WE.NPAtlas.gap3lin_syndrome_cancel, theorem:AdvancedEncryption.WE.NPAtlas.pkp_norm_invariant, theorem:AdvancedEncryption.WE.NPAtlas.mq_linearization_false_witness, solution:AdvancedEncryption_WE_NPAtlas_gap3lin_syndrome_cancel/Sub_exact, solution:AdvancedEncryption_WE_NPAtlas_pkp_norm_invariant/Sub_exact, solution:AdvancedEncryption_WE_NPAtlas_mq_linearization_false_witness/Sub_exact]
tags: [witness-encryption, post-quantum, np-atlas, gap3lin, pkp, mq, label-cover, taxonomy]
---

## 1. Executive Summary

Across the SigabaPark Post-Quantum Witness Encryption (PQ-WE) research campaign, we have systematically evaluated more than a dozen NP-complete languages as candidate foundations for post-quantum witness encryption. In this work, we expand the landscape by analyzing four previously unexplored NP-complete problems—**Gap-3LIN_q (Håstad 2001)**, the **Permuted Kernel Problem (PKP, Shamir 1989)**, **Multivariate Quadratic Equations (`MQ`) over `𝔽_q`**, and **Expander Label Cover (Parallel Repetition)**—mechanizing their core algebraic mechanisms and obstructions in Lean 4 (`Def_WE_NPAtlas`), validating their quantitative rank/noise/dimension profiles in Python (`/tmp/np_atlas_experiments.py`), and synthesizing all 10+ investigated NP-complete problems into a single **Unified Structural Taxonomic Law**.

The central finding is sharp: **every PQ-WE candidate collapses into exactly one of three structural equivalence classes**:
- **Class I (Linear Dual-Lattice / Zero-Free LOHE):** `GapSVP`, `GapMDC`, `PKP`, `Gap-3LIN_q`. All reduce to linear-only encodings `Y = H Z + E (mod q)` (or syndrome LPN). Among all NP-complete problems studied, **PKP** emerges as the cleanest naturally **well-spread / dense** language with an **exact fixed `ℓ₁`-norm witness**, fitting PR #291's Zero-Free Lattice LOHE framework without local rank collapse.
- **Class II (Degree-2 / Rank-1 / Quadratic):** `Ising/Max-Cut`, `MQ`, `MinRank`, `Expander Label Cover`. All require enforcing a quadratic rank-1 or booleanity constraint; any purely linear relaxation admits false witnesses (`mq_linearization_false_witness`, `fractional_lp_obstruction`), forcing post-quantum designs to either construct degree-2 encodings or reduce back to Class I / Class III.
- **Class III (Multi-Hop / Proof-Indexed Plain LWE):** `Refutation-Indexed Resolution/EF Hybrids`. 100% provable from plain uniform-matrix LWE with zero non-falsifiable assumptions, at the cost of hybrid count scaling with proof-system refutation size.

---

## 2. Analysis of the Four Newly Explored NP-Complete Problems

### 2.1 Gap-3LIN_q / Nearest Codeword Problem (Håstad 2001)
- **Structure:** Given `A ∈ ℤ_q^{N × n}` (3 nonzero entries per row) and `b ∈ ℤ_q^N`, distinguish between YES (`∃ x, wt_H(b - A x) ≤ ε N`) and NO (`∀ x, wt_H(b - A x) ≥ (1 - 1/q - ε) N`).
- **Syndrome Cancellation (`AdvancedEncryption.WE.NPAtlas.gap3lin_syndrome_cancel`):** Let `H_A ∈ ℤ_q^{k × N}` satisfy `isParityCheck H_A A` (`H_A A = 0`). Encrypting `β = 0` via `c = gap3linCipher α b A s e_enc = α b + A s + e_enc` yields the exact identity on YES instances `b = A x + e_yes`:
  $$H_A c = \alpha H_A e_{\text{yes}} + H_A e_{\text{enc}} \pmod q.$$
  Both the witness `x` and the encryption secret `s` vanish identically, leaving a low-weight LPN/syndrome ciphertext `H_A e_yes` perturbed by `H_A e_enc`.
- **Empirical Rank & Noise Gap (`/tmp/np_atlas_experiments.py`, `q = 257, N = 120, n = 40`):**
  - Comparing a 3-sparse expander matrix `A_exp` against a block-local 3-SAT matrix `A_loc` (8 blocks of 5 variables, 15 clauses each) across 100 trials of `k`-row submatrices:

| Submatrix size `k` | `A_exp` (random `k`) | `A_loc` (random `k`) | `A_exp` (contiguous `k`) | `A_loc` (contiguous `k`) |
|---:|---:|---:|---:|---:|
| `10` | `10.00 / 10` | `10.00 / 10` | `10.00 / 10` | `6.15 / 10` |
| `20` | `20.00 / 20` | `19.78 / 20` | `20.00 / 20` | `9.97 / 20` |
| `30` | `30.00 / 30` | `28.33 / 30` | `30.00 / 30` | `13.38 / 30` |
| `40` | `37.88 / 40` | `34.63 / 40` | `37.65 / 40` | `16.60 / 40` |

  - Contiguous local blocks in `A_loc` suffer **58.5% rank collapse** at `k = 40` (`16.60 / 40`), whereas expander-coupled `A_exp` retains `37.65 / 40` rank.
  - With `wt(e_yes) = 6` (`ε = 0.05`) and `wt(e_enc) = 4`, the effective YES error weight is `10 / 120 (0.083)` versus the Håstad NO-instance lower bound `(1 - 1/q - ε)N = 113.53 / 120 (0.946)` — an **11.35×** Hamming weight separation (random NO expected weight `119.53 / 120 = 0.996`).
- **Assessment:** Expander coupling resolves local rank collapse, and the syndrome reduction cleanly places Gap-3LIN_q in **Class I** (Hamming-metric / LPN dual of `GapSVP`). However, decryption requires recovering `α` from a low-weight syndrome `H_A (α e_yes + e_enc)` using `e_yes` directly (a known-support syndrome test), which still relies on worst-case-to-average-case LPN/LOHE hardness on the structured parity-check `H_A`.

### 2.2 Permuted Kernel Problem (PKP, Shamir 1989)
- **Structure:** Given a dense matrix `H ∈ ℤ_q^{m × N}` and a public short integer vector `v ∈ {-1, 0, 1}^N`, find a permutation `π ∈ S_N` such that `w = π(v)` lies in the right kernel `H w ≡ 0 (mod q)`.
- **Exact `ℓ₁`-Norm Invariance (`AdvancedEncryption.WE.NPAtlas.pkp_norm_invariant`):** For every permutation `π : Equiv.Perm (Fin N)` and `v : Fin N → ℤ`, `l1NormInt (permuteVec π v) = l1NormInt v`. Thus every valid PKP witness automatically has the **exact, publicly known `ℓ₁` norm `‖v‖_1`**—eliminating witness-norm slack (`τ_Y`) entirely.
- **Natural Embedding into PR #291 Zero-Free Lattice LOHE:** Setting `H_LOHE = H^T ∈ ℤ_q^{N × m}`, the kernel condition `H w ≡ 0 (mod q)` is **literally** `InDualLattice H^T w` (`w^T H^T ≡ 0 (mod q)`). Encrypting via `Y = H^T Z + E (mod q)` gives `w^T Y ≡ w^T E (mod q)` with `|w^T E|_∞ ≤ ‖v‖_1 · B_e`.
- **Empirical Well-Spreadness & LOHE Embedding (`/tmp/np_atlas_experiments.py`, `q = 257, m = 40, N = 80, n = 4, ‖v‖_1 = 40`):**
  - Conditioning uniform dense `H` on `H w = 0` yields **100% full-rank** across all `k ∈ {10, 20, 30, 40}` for both random and contiguous row subsets of `H^T` (`10.00/10`, `20.00/20`, `30.00/30`, `40.00/40` — **0% rank collapse**).
  - Under `Y = H^T Z + E (mod 257)` with `|E_{i,l}| ≤ 2`, the valid PKP witness recovers `w^T Y = [-4, -12, -7, 0]` (`max |t| = 12 ≤ ‖v‖_1 · B_e = 80`), whereas a wrong permutation `w_bad` produces `[65, -109, -54, 48]` (uniform mod `257`).
- **Assessment:** **PKP is the standout Class I discovery of this atlas.** Unlike circuit-to-`GapSVP` reductions (which produce sparse, locally structured parity checks vulnerable to local rank-collapse attacks), PKP is NP-complete and cryptographically hard even for **uniformly dense, well-spread `H`**—making `Y = H^T Z + E` look indistinguishable from standard LWE to local algebraic attacks while directly inheriting PR #291's exact Zero-Free LOHE soundness dichotomy.

### 2.3 Multivariate Quadratic Equations (`MQ`) over `𝔽_q`
- **Structure:** Given quadratic forms `Q_1, …, Q_m ∈ ℤ_q^{n × n}`, find `x ∈ ℤ_q^n` satisfying `x^T Q_k x = c_k`.
- **Linearization Obstruction (`AdvancedEncryption.WE.NPAtlas.mq_linearization_false_witness`):** Relaxing the rank-1 outer product `X = rankOneMatrix x = x x^T` to an arbitrary matrix `X ∈ ℤ_q^{n × n}` turns `x^T Q_k x` into the linear functional `quadEval Q_k X = ⟨Q_k, X⟩`. We prove in Lean 4 (sorry-free, decidable) that over `ℤ_3`:
  - The 2-variable MQ instance `x_0^2 = 1 ∧ x_0^2 + x_1^2 = 0` has **0/9** solutions (UNSAT, since squares in `ℤ_3` are `{0, 1}` so `x_1^2 = 2` is impossible).
  - Yet the rank-2 matrix `X = !![1, 0; 0, 2]` satisfies `X 0 0 = 1` and `quadEval !![1, 0; 0, 1] X = 1 + 2 = 0 (mod 3)`.
- **Dimension Blowup:** Linearizing `n` variables to symmetric `n(n+1)/2` monomials incurs a `(n+1)/2` blowup (`n = 128 → 8256`, `64.5×`) while dropping `n(n-1)/2 = 8128` quadratic rank-1 constraints.
- **Assessment:** Strictly **Class II**. Any linear-only WE scheme applied to linearized MQ is broken by false witnesses; enforcing `X = x x^T` requires degree-2 / bilinear encodings (not known from plain post-quantum lattices) or a reduction to Class I (`GapSVP`/`PKP`).

### 2.4 Expander Label Cover (Parallel Repetition)
- **Structure:** A bipartite expander constraint graph `G = (U, V, E)` with projection constraints `π_e(σ(u)) = σ(v)` over alphabet `Σ` (`|Σ| = q^r`). By Raz's Parallel Repetition Theorem, YES instances satisfy fraction `1` of edges while NO instances satisfy at most `2^{-Ω(r)}`.
- **Structural Collapse:** Writing indicator variables `x_{u,a} ∈ {0, 1}` makes edge satisfaction a **degree-2 bilinear form** `∑_{e=(u,v)} ∑_{a} x_{u,a} x_{v, π_e(a)}`. Relaxing `x_{u,a} x_{v,b}` to a linearized edge variable `X_{e,a,b}` reduces to the Sherali–Adams / basic LP relaxation, which admits fractional false witnesses (mirroring `mq_linearization_false_witness` and `Ising/Max-Cut`'s `fractional_lp_obstruction`). Conversely, encoding the projection checks as linear constraints over `ℤ_q` without booleanity loses the NP-hardness gap.
- **Assessment:** Strictly **Class II** — high soundness gap (`2^{-Ω(r)}`) makes it attractive for PCPs, but its bilinear indicator constraints face the exact same rank-1 / degree-2 barrier as `MQ` and `Ising/Max-Cut`.

---

## 3. Bird's-Eye Grand Synthesis Table (All 10+ Campaign NP-Complete Problems)

| # | Campaign PR | NP-Complete Problem | Taxonomic Class | Native Algebraic Mechanism | Well-Spread / Dense Instance? | Main Formalized Result / Obstruction | Post-Quantum Viability |
|---|---|---|---|---|---|---|---|
| 1 | PR #265 | **Ising / Max-Cut** | Class II (Deg-2) | Quadratic objective `x^T L x`, `x ∈ {±1}^n` | Graph-dependent | Fractional LP / SDP relaxation admits false witnesses (`fractional_lp_obstruction`) | Blocked without deg-2 / booleanity enforcement |
| 2 | PR #267 | **Sumcheck / `ℓ_2`-Folding** | Class II → I | Interactive / folded polynomial checks | Structured | Folding compresses degree but Fiat–Shamir loses plain LWE extraction | Needs RO / non-falsifiable extraction |
| 3 | PR #272 / #273 | **Vandermonde-DLWE Folded SAT** | Class I / II | Vandermonde linear folding + DLWE | Semi-structured | Local rank / algebraic folding leakage on structured SAT matrices | Vulnerable to structured-matrix attacks |
| 4 | PR #280 / #283 / #285 | **MinRank (Hair–Sahai, Normal-Form, Short-Witness / CRT)** | Class II (Deg-2) | `rank(∑ x_i M_i) ≤ r` | Dense `M_i`, low-rank target | Requires simultaneous rank-`r` and short-witness enforcement; linear relaxation fails | Subsumed by Class I dual-lattice when linearized |
| 5 | PR #286 | **GapMDC-LWE / LPN** | Class I (Linear) | Minimum distance / short dual codeword | Sparse (code-dependent) | Unbounded `(a, u)` and `𝔽_2`-vs-`ℤ_q` lift mismatch; fixed by `q`-ary dual lattice | Subsumed by native `q`-ary `GapSVP` / `PKP` |
| 6 | PR #288 | **Refutation-Indexed Resolution / EF Hybrids** | Class III (Multi-Hop) | Proof-tree hybrid game over plain LWE | Uniform random LWE | **100% provable from plain LWE**; hybrid count = refutation size `S` | Provable PQ-WE for poly-refutable UNSAT; exponential for hard SAT |
| 7 | PR #290 | **GapSVP + Gadget-Trapdoor** | Class I (Linear) | Gadget matrix `G` + dual-lattice witness | Structured (`G`) | Trapdoor/gadget overhead & noise amplification bounds | Simplified by direct one-time LOHE |
| 8 | PR #291 | **Native `q`-ary GapSVP × Zero-Free Lattice LOHE** | Class I (Linear) | `Y = H Z + E (mod q)`, `w ∈ Λ_q^⊥(H)` | Reduction-dependent | Exact completeness, Zero-Free extraction dichotomy, CPA-LOHE separation; `8.39` Mbit CT for `WE_CircuitSAT_Capped` | **Best general-circuit Class I scheme** (single Zero-Free LOHE assumption) |
| 9 | **PR #294 (New)** | **Gap-3LIN_q (Håstad 2001)** | Class I (Linear) | Parity-check cancellation `H_A(αb + As + e)` | Expander-sparse (`37.65/40` local rank) | `gap3lin_syndrome_cancel` proved; **11.35×** YES/NO weight gap; eliminates block-local collapse | Viable LPN-metric dual of `GapSVP` |
| 10 | **PR #294 (New)** | **Permuted Kernel Problem (PKP, Shamir 1989)** | Class I (Linear) | `H π(v) ≡ 0 (mod q)` embedded in `Y = H^T Z + E` | **100% full-rank dense `H`** (`40/40` local rank) | `pkp_norm_invariant` proved (`‖π(v)‖_1 = ‖v‖_1`); zero norm slack; native PR #291 LOHE fit | **Top Class I target** for well-spread, attack-resistant PQ-WE |
| 11 | **PR #294 (New)** | **MQ over `𝔽_q`** | Class II (Deg-2) | `x^T Q_k x = c_k` vs `⟨Q_k, X⟩ = c_k` | Dense `Q_k` | `mq_linearization_false_witness` proved over `ℤ_3`; `64.5×` dim blowup at `n = 128` | Blocked for linear-only PQ encodings |
| 12 | **PR #294 (New)** | **Expander Label Cover (Parallel Repetition)** | Class II (Deg-2) | Bilinear indicator projection `x_{u,a} x_{v, π_e(a)}` | Expander graph | `2^{-Ω(r)}` soundness gap, but bilinear indicators admit LP false witnesses | Blocked for linear-only PQ encodings |

---

## 4. The Unified Structural Taxonomic Law

Synthesizing all 12 rows above reveals a clean, exhaustive trichotomy governing the design space of post-quantum witness encryption:

1. **Class I — Linear Dual-Lattice / Zero-Free LOHE (`GapSVP`, `GapMDC`, `PKP`, `Gap-3LIN_q`):**
   - *Algebraic signature:* The witness `w` is a short (or low-Hamming-weight) vector in a linear kernel `w^T H ≡ 0 (mod q)`. Encryption is a single linear-only noisy encoding `Y = H Z + E (mod q)` (or syndrome LPN `c = α b + A s + e`).
   - *Security bottleneck:* Reduces cleanly to **Zero-Free Linear-Only Extraction** on the instance matrix `H`. The decisive vulnerability of Class I is **local rank collapse** in structured `H` produced by Cook–Levin / circuit reductions.
   - *Key insight from PR #294:* **PKP** breaks the structured-matrix curse by providing an NP-complete kernel problem whose natural hard instances have **uniformly dense, 100% full-rank `H`** and an **exact fixed `ℓ₁`-norm witness** (`pkp_norm_invariant`), making `PKP × Zero-Free Lattice LOHE` the cleanest Class I instantiation discovered to date.

2. **Class II — Degree-2 / Rank-1 / Quadratic (`Ising/Max-Cut`, `MQ`, `MinRank`, `Expander Label Cover`):**
   - *Algebraic signature:* Witness validity requires enforcing a non-linear degree-2 relation (`X = x x^T`, `x_i^2 = 1`, or `rank(M) ≤ r`).
   - *Fundamental obstruction:* As formally proved in `mq_linearization_false_witness` (over `ℤ_3`) and `fractional_lp_obstruction`, **any linear relaxation creates false witnesses on UNSAT instances**. Consequently, Class II problems cannot be natively instantiated with linear-only lattice encodings (`Y = H Z + E`); they either require post-quantum degree-2 / multilinear encodings (currently broken or open) or must be reduced back into Class I or Class III.

3. **Class III — Multi-Hop / Proof-Indexed Plain LWE (`Refutation-Indexed Hybrids`):**
   - *Algebraic signature:* Security is proved by walking a sequence of standard uniform-matrix LWE hybrids indexed by a proof-system refutation of the NO instance.
   - *Tradeoff:* Completely avoids non-falsifiable LOHE assumptions (100% plain LWE), but the security reduction loss / ciphertext structure scales with the refutation length `S` in Resolution or Extended Frege.

---

## 5. Mechanized Lean 4 Artifacts

All definitions and theorems in `dag/Definitions/Def_WE_NPAtlas.lean` and `dag/Theorems/Thm_AdvancedEncryption_WE_NPAtlas_*.lean` are self-contained (importing only `Mathlib` / `Definitions.Def_WE_NPAtlas`) and proved without `sorry`:
1. `AdvancedEncryption.WE.NPAtlas.gap3lin_syndrome_cancel` (`Sub_exact`): Exact parity-check cancellation `HA.mulVec (gap3linCipher α (A.mulVec x + eYes) A s eEnc) = α • HA.mulVec eYes + HA.mulVec eEnc`.
2. `AdvancedEncryption.WE.NPAtlas.pkp_norm_invariant` (`Sub_exact`): Exact `ℓ₁`-norm invariance `l1NormInt (permuteVec π v) = l1NormInt v`.
3. `AdvancedEncryption.WE.NPAtlas.mq_linearization_false_witness` (`Sub_exact`): Explicit rank-2 false witness `X = !![1, 0; 0, 2]` over `ℤ_3` for the UNSAT MQ system `x_0^2 = 1 ∧ x_0^2 + x_1^2 = 0`.
