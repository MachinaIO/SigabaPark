---
title: Post-Quantum Praxis (ePrint 2026/2971): Width-2 Factorized Rank-Gap, Bounded Decryption Search, and the Depth-1 Lattice Noise & Zero-Test Boundary
refs: [definition:WE_PraxisPQ, theorem:AdvancedEncryption.WE.PraxisPQ.deg2_noisy_product_expansion, solution:AdvancedEncryption_WE_PraxisPQ_deg2_noisy_product_expansion/Sub_exact, theorem:AdvancedEncryption.WE.PraxisPQ.bounded_search_soundness_budget, solution:AdvancedEncryption_WE_PraxisPQ_bounded_search_soundness_budget/Sub_exact]
tags: [witness-encryption, praxis, lattice, width-2-factorization, post-quantum]
---

# Post-Quantum Praxis: Width-2 Factorization, Bounded Search, and the Lattice Depth-1 Boundary

## 1. Architecture of Praxis (`ePrint 2026/2971`, Tse–Vanjani–Vesely)

Praxis (`ePrint 2026/2971`) achieves practical Witness Encryption (WE) for NP circuits by combining three structural ideas:

1. **Width-2 Matrix Factorization (`width2Matrix`):** Rather than publishing dense $d_1 \times d_2$ encoding matrices (as in full-matrix Hair–Sahai / matrix branching programs), Praxis factors each encoding matrix into a rank-$\le 2$ outer product
   $$M = L \cdot R^\top \in \mathbb{Z}_q^{d_1 \times d_2}, \qquad L \in \mathbb{Z}_q^{d_1 \times 2},\; R \in \mathbb{Z}_q^{d_2 \times 2},$$
   reducing ciphertext representation from $d_1 d_2$ elements to $2(d_1 + d_2)$ elements per matrix.
2. **Module-SIS Binding:** Witness consistency across the factorized encoding is enforced using a short Module-SIS commitment/binding layer, which is already post-quantum secure over cyclotomic rings $R_q = \mathbb{Z}_q[X]/(X^d + 1)$.
3. **Bounded Decryption Search (`O(2^{\lambda/4} N^{1/4})`):** Instead of requiring a zero-overhead algebraic extraction, decryption performs a bounded search over $T = O(2^{\lambda/4} N^{1/4})$ candidate combinations, trading a small, concrete decryption budget for drastically simpler algebraic degree-2 verification.

In the original Praxis instantiation, the final degree-2 rank-gap check is evaluated in a Type-III bilinear pairing group (BN254), where exact bilinear maps compute $e(g_1^u, g_2^v) = e(g_1, g_2)^{uv}$ with zero noise and a public equality test against $1_{G_T}$.

## 2. Formalized Primitives and Proved Theorems

We formalized the core width-2 factorization, depth-1 noisy product, and bounded-search soundness interface in `definition:WE_PraxisPQ` (`AdvancedEncryption.WE.PraxisPQ`) and proved two sorry-free theorems:

1. **Exact Depth-1 Noisy Product Expansion** (`theorem:AdvancedEncryption.WE.PraxisPQ.deg2_noisy_product_expansion`, proved in `solution:AdvancedEncryption_WE_PraxisPQ_deg2_noisy_product_expansion/Sub_exact`):
   For any $q \in \mathbb{N}$ and $u, v, e_L, e_R \in \mathbb{Z}_q$,
   $$\mathrm{noisyDeg2Eval}(u, v, e_L, e_R) = (u + e_L)(v + e_R) = u v + \underbrace{(u e_R + e_L v + e_L e_R)}_{\mathrm{deg2NoiseTerm}(u, v, e_L, e_R)},$$
   and whenever $u v = 0$, the noisy product reduces exactly to $\mathrm{deg2NoiseTerm}(u, v, e_L, e_R)$.
2. **Bounded-Search Soundness Budget** (`theorem:AdvancedEncryption.WE.PraxisPQ.bounded_search_soundness_budget`, proved in `solution:AdvancedEncryption_WE_PraxisPQ_bounded_search_soundness_budget/Sub_exact`):
   For any $T \in \mathbb{N}$ and per-trial false-accept probability $p_{\mathrm{fa}} \in \mathbb{Q}$ with $0 \le p_{\mathrm{fa}} \le 2^{-168}$ and $T \le 2^{36}$,
   $$\mathrm{unionSoundness}(T, p_{\mathrm{fa}}) = T \cdot p_{\mathrm{fa}} \le 2^{-132},$$
   preserving $< 2^{-128}$ soundness with 4 bits of margin to spare while keeping decryption cost $T \le 2^{36} \ll 2^{100}$ well inside the `WE_CircuitSAT_Capped` budget ($128$ inputs, $2^{12}$ gates, cost $\le 2^{100}$).

## 3. Quantitative Simulation Results

We ran a numerical simulation (`/tmp/praxis_pq_sim.py`) measuring all three design axes:

### 3.1 Width-2 Factorization Compression

| Dimensions $(d_1, d_2)$ | Full Matrix ($d_1 d_2$) | Width-2 ($2(d_1 + d_2)$) | Compression Factor |
|---:|---:|---:|---:|
| $(512, 512)$ | $262,144$ | $2,048$ | $128.00\times$ |
| $(1024, 1024)$ | $1,048,576$ | $4,096$ | $256.00\times$ |
| $(2048, 2048)$ | $4,194,304$ | $8,192$ | $512.00\times$ |
| $(4096, 4096)$ | $16,777,216$ | $16,384$ | **$1024.00\times$** |
| $(8192, 8192)$ | $67,108,864$ | $32,768$ | $2048.00\times$ |

### 3.2 Bounded Decryption Search vs. `WE_CircuitSAT_Capped` ($2^{100}$ Cap)

For $\lambda = 128$ and $T = 2^{\lambda/4} N^{1/4}$:

| Circuit Size $N$ | Search Cost $T$ | Margin Below $2^{100}$ Cap | Required $p_{\mathrm{fa}}$ for $2^{-132}$ Soundness |
|---:|---:|---:|---:|
| $2^{12}$ | $2^{35.0}$ | $2^{65.0}\times$ | $\le 2^{-167.0}$ |
| $2^{14}$ | $2^{35.5}$ | $2^{64.5}\times$ | $\le 2^{-167.5}$ |
| **$2^{16}$** | **$2^{36.0}$** | **$2^{64.0}\times$** | **$\le 2^{-168.0}$** |
| $2^{20}$ | $2^{37.0}$ | $2^{63.0}\times$ | $\le 2^{-169.0}$ |
| $2^{24}$ | $2^{38.0}$ | $2^{62.0}\times$ | $\le 2^{-170.0}$ |

### 3.3 Post-Quantum Depth-1 Noise Growth (`q = 2^{60} - 93`, `sigma = 3.2`, `n = 64`)

Replacing BN254 pairings with a noisy depth-1 lattice product exposes the exact cross-term $u e_R + e_L v$ formalized in `deg2_noisy_product_expansion`:

- **Case A — Uniform $u, v \in \mathbb{Z}_q$ with $\langle u, v \rangle \equiv 0 \pmod{q}$ (20,000 trials):**
  - Raw integer cross-term $|\sum_i (u_i e_{R,i} + e_{L,i} v_i + e_{L,i} e_{R,i})| \ge q/2$ (wraps modulo $q$): **19,209 / 20,000 (96.05%)**.
  - Centered residual $|r| \ge q/4$ (zero-test failure): **10,033 / 20,000 (50.16%)**.
  - Mean $|r|/(q/2) = \mathbf{0.5010}$ (indistinguishable from uniform random $0.5000$): standard LWE signals $u, v \sim U(\mathbb{Z}_q)$ completely destroy depth-1 zero-testing via the $u e_R + e_L v$ cross-term.
- **Case B — Small ternary $u, v \in \{-1, 0, 1\}$ (BV14/GSW gadget-decomposed, $\mathrm{dim} = 64 \times 60 = 3840$, 2,000 trials):**
  - Zero-test failure $|r| \ge q/4$: **0 / 2,000 (0.00%)**.
  - Mean $|r| = \mathbf{515.46}$, Std $= \mathbf{390.19}$, Max $|r| = \mathbf{2,167}$ (**11.08 bits** vs. $q/4 = 58.00$ bits), leaving **46.92 bits** of noise headroom.

## 4. What Transfers to Post-Quantum `WE_CircuitSAT_Capped` — and the Remaining Boundary

- **Transfers cleanly:**
  1. Width-2 matrix factorization ($1024\times$ compression at $d_1 = d_2 = 4096$).
  2. Module-SIS witness binding (natively post-quantum).
  3. Bounded decryption search ($T = 2^{36} \ll 2^{100}$, proved $< 2^{-132}$ soundness with $p_{\mathrm{fa}} \le 2^{-168}$).
  4. Depth-1 noise control via BV14/GSW gadget decomposition (keeps $|u|, |v| \le 1$, eliminating the $u e_R + e_L v$ mod-$q$ wraparound with $46.92$ bits of headroom at $q \approx 2^{60}$).
- **Exact post-quantum boundary:** Even after bounding the degree-2 noise term via gadget decomposition, replacing BN254 pairings with lattices still requires a **public post-quantum degree-2 zero-test** on the noisy product output. Unlike exact bilinear groups where $e(g_1^u, g_2^v) \stackrel{?}{=} 1_{G_T}$ is publicly checkable without leaking discrete logs, a lattice zero-test key must distinguish small noise ($\approx 11$ bits) from uniform mod $q$ without enabling algebraic collapse (such as single-ciphertext Ring-LWE collapse or overstretched NTRU subfield attacks). Closing this degree-2 lattice zero-test gap (e.g. via evasive LWE or secure depth-2 graded encodings) is the exact remaining obstacle to a fully post-quantum Praxis instantiation for `WE_CircuitSAT_Capped`.
