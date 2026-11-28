---
title: GapSVP witness encryption with gadget-trapdoor LWE: algebraic boundary and B-noise barriers
refs: [definition:WE_GapSVPTrapdoor, theorem:AdvancedEncryption.WE.GapSVPTrapdoor.honest_cancel, solution:AdvancedEncryption_WE_GapSVPTrapdoor_honest_cancel/Sub_exact, theorem:AdvancedEncryption.WE.GapSVPTrapdoor.public_R_witnessless_break, solution:AdvancedEncryption_WE_GapSVPTrapdoor_public_R_witnessless_break/Sub_exact]
tags: [witness-encryption, lattice, gapsvp, lwe, trapdoor, barrier]
---

## 1. Algebraic Core and Formalized Identities

We analyze the interaction between GapSVP-based witness encryption (`arXiv:2604.01451`) and gadget-trapdoor LWE decryption (`ePrint 2026/2927`) using the definitions in `Def_WE_GapSVPTrapdoor.lean`:

- Ciphertext components over `ZMod q`:
  - `C1 = ct1 S_aug A B E = S_aug * A + B^T * E`
  - `C2 = ct2 S0 U E' mu = S0 * U + E' + mu`
- Decryption and attack operators:
  - `decResidual V R GinvU C1 C2 = C2 - V^T * C1 * R * GinvU`
  - `witnesslessAttack R GinvU C1_plain C2 = C2 - C1_plain * R * GinvU`

Two exact algebraic identities are machine-checked in Lean 4:

1. **Honest cancellation (`AdvancedEncryption.WE.GapSVPTrapdoor.honest_cancel`):** Whenever `A * R = G`, `G * GinvU = U`, and `V^T * S_aug = S0`,
   ```
   decResidual V R GinvU (ct1 S_aug A B E) (ct2 S0 U E' mu) = mu + E' - (B * V)^T * E * R * GinvU.
   ```
   The LWE mask `S0 * U` cancels identically, and the residual error depends on the witness `V` strictly through the lattice vector `B * V`.
2. **Witnessless break under exposed small-error `C1` (`AdvancedEncryption.WE.GapSVPTrapdoor.public_R_witnessless_break`):** Whenever `A * R = G` and `G * GinvU = U` with `R` public, any ciphertext component `C1_plain = S0 * A + E_small` whose error is already small before applying `V` satisfies
   ```
   witnesslessAttack R GinvU C1_plain (ct2 S0 U E' mu) = mu + E' - E_small * R * GinvU,
   ```
   recovering `mu` completely without a witness. Consequently, security cannot rely on standard LWE secrecy of `S0` once `R` is public; the *entire* witness-hiding burden rests on the statement-dependent `B^T * E` noise structure preventing anyone without a short `B * V` from isolating a small-error row aligned with `S0`.

## 2. Sandboxed Experimental Verification

### Experiment 1: Honest Decryption and Witnessless Recovery

Using a Micciancio-Peikert gadget construction `A = [A_bar | G0 - A_bar * R0]` (`k = 4`, `m1 = 8`, `l = 21`, `m2 = 84`, `m = 92`), `R = [[0, R0], [0, I_{m2}]]` with entries in `{-1, 0, 1}`, binary decomposition `GinvU` with entries in `{0, 1}`, prime modulus `q = 1048583` (`q/4 = 262145`), `d = 6`, `n = 4`, `sigma_E = 2.0`, and a GapSVP YES basis `B` with short vector `||B * V||_2 = 3.74`:

- Exact algebraic identity `decResidual = mu + E' - (B * V)^T * E * R * GinvU`: **20/20 trials**.
- Honest decryption accuracy: **20/20 trials**, maximum residual noise `|noise|_inf = 222` (`0.0008` of `q/4`).
- Witnessless attack on `C1_plain = S0 * A + E_small`: **20/20 trials**, maximum residual noise `|noise|_inf = 64` (`0.0002` of `q/4`).

### Experiment 2: Noise Amplification Scaling and Required GapSVP Gap

Each entry of `(B * V)^T * E * R * GinvU` has subgaussian standard deviation
`pred_std = ||B * V||_2 * sigma_E * sqrt((2/3 * m1 + 1) * (m2 / 2))`
and deterministic worst-case bound `||B * V||_1 * (6 * sigma_E) * (m1 + 1) * m2`. Measuring the empirical infinity norm over 15 trials per configuration:

| `k` | `m1` | `m2` | `d` | `sigma_E` | `||B*V||_2` | `q` (`q/4`) | Empirical `max` | `pred_std` (`6*std`) | Deterministic bound | Headroom (`(q/4)/max`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 8 | 84 | 6 | 2.0 | 4.9 | 1048583 (262145) | 406 | 159.8 (959) | 108864 | 645.7x |
| 4 | 16 | 84 | 12 | 3.0 | 13.9 | 1048583 (262145) | 2076 | 920.2 (5521) | 1233792 | 126.3x |
| 6 | 16 | 150 | 12 | 4.0 | 27.7 | 16777259 (4194314) | 11536 | 3279.0 (19674) | 5875200 | 363.6x |
| 8 | 24 | 200 | 16 | 4.0 | 64.0 | 16777259 (4194314) | 26928 | 10555.2 (63331) | 30720000 | 155.8x |

Honest decryption requires `||B * V||_2 * sigma_E * sqrt(m1 * m2) << q/4`, whereas hiding the plaintext in a NO instance requires that every non-trivial `u` aligned with `S_aug` yields noise `||(B * u)^T * E||` large enough to drown the signal modulo `q` (at least `Omega(q / sigma_E)` before amplification). Thus the multiplicative GapSVP gap `gamma = lambda_1^{NO} / tau^{YES}` must absorb the entire gadget-trapdoor amplification factor `Omega(sqrt(m1 * m2) * poly(d, log q))` — forcing `gamma >= poly(d, log q)`.

### Experiment 3: `B`-Noise Pseudorandomness and Dual-Lattice Distinguishers

For any vector `u in Z^d`, the character expectation of `Y = B^T * E mod q` is
`E[exp(2*pi*i * <u, B^T * E> / q)] = E[exp(2*pi*i * <B * u / q, E>)] ≈ exp(-pi * sigma^2 * dist(B * u / q, Z^d)^2)`.

Two small-dimension tests confirm that `B^T * E mod q` is *not* generically pseudorandom or governed solely by `lambda_1(L(B))`:

1. **Test 3A (Invertible mod-`q` NO-instance basis):** On a `d = 6` NO-instance basis `B` with `lambda_1(L(B)) = 80.0` (verified by LLL), prime `q = 1009`, and `sigma = 3.0`, `B` is invertible modulo `q`. Taking `u = B^{-1} e_0 mod q` gives `B * u = e_0 (mod q)` and `<u, B^T * E> = E_0 (mod q)`. Over 500 samples, `E[cos(2*pi*<u, Y>/q)] = 0.9998` for `B^T * E mod q` versus `0.0317` for uniform, yielding single-sample distinguishing advantage `0.6500` at threshold `0.5` (`1.000` vs `0.350`).
2. **Test 3B (Fixed `lambda_1(L(B))`, varying dual `L(B)^*`):** Comparing two bases with identical primal shortest vector `lambda_1(L1) = lambda_1(L2) = 10` — isotropic `L1 = diag(10, 10, 10, 10)` (`lambda_1(L1^*) = 0.100`) versus anisotropic `L2 = diag(10, 200, 200, 200)` (`lambda_1(L2^*) = 0.005`, 20x smaller) — at `q = 2000`, `sigma = 8.0`, the dual test character `u = (0, 10, 0, 0)` over 2000 samples gives empirical Fourier bias `0.0411` on `L1` versus `1.0000` on `L2`.

## 3. Exact Barrier 2 (SZK) and Barrier 3 (Statement-Dependent `B`-Noise) Boundary

These formalized identities and experiments pinpoint the exact structural boundary of GapSVP + gadget-trapdoor witness encryption:

- **Barrier 2 (SZK / `NP ∩ coNP` complexity ceiling):** Because honest decryption requires `gamma >= Omega(sqrt(m1 * m2) * poly(d, log q)) >= sqrt(d)`, the underlying `GapSVP_gamma` language lies strictly inside `SZK` (and in `NP ∩ coNP` for `gamma >= sqrt(d)`). Therefore, a GapSVP-based witness encryption scheme cannot be lifted to general NP witness encryption via a Karp reduction without collapsing the polynomial hierarchy; it is intrinsically limited to `SZK` / lattice promise languages unless combined with a non-GapSVP hardness mechanism.
- **Barrier 3 (Statement-dependent `B`-noise and dual-lattice smoothing):** Because `R` must be usable by the decryptor without a secret key, `public_R_witnessless_break` forces the error `B^T * E` to remain coupled to the statement basis `B`. As Test 3A and Test 3B demonstrate, `B^T * E mod q` is trivially distinguishable from uniform whenever `B` is invertible mod `q` (via `u = B^{-1} e_0 mod q`), and even in quotient subspaces orthogonal to `S_aug`, smoothing of `B^T * E` is controlled by the *dual lattice* `L(B)^*` (and elementary divisors of `B` mod `q`), not by `lambda_1(L(B))` alone. Any sound reduction to standard LWE must therefore either (a) add independent smoothing noise wide enough to exceed `eta_eps(L(B)^*)` — which destroys decryption unless `L(B)` is well-conditioned and `gamma` is large — or (b) rely on a non-standard, statement-dependent structured-noise assumption.
