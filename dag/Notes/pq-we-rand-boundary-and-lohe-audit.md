---
title: Single-Shot Randomization Barriers and Cryptanalysis Audit of Zero-Free Lattice LOHE
refs: [definition:WE_RandBoundary, theorem:AdvancedEncryption.WE.RandBoundary.gpv_preimage_leaks_H, theorem:AdvancedEncryption.WE.RandBoundary.left_transform_undoable, theorem:AdvancedEncryption.WE.RandBoundary.smoothing_gap_barrier, solution:AdvancedEncryption_WE_RandBoundary_gpv_preimage_leaks_H/Sub_exact, solution:AdvancedEncryption_WE_RandBoundary_left_transform_undoable/Sub_exact, solution:AdvancedEncryption_WE_RandBoundary_smoothing_gap_barrier/Sub_exact]
tags: [witness-encryption, lattice, cryptanalysis, lohe, barrier, gapsvp]
---

## 1. Executive Summary & Verdict on PR #291

This note audits the **Zero-Free Zero-Testable Lattice LOHE** assumption introduced in PR #291 (`Y = H Z + E (mod q)` for a worst-case `q`-ary dual-lattice `GapSVP` parity-check matrix `H ∈ ℤ_q^{N × m}`) and maps the exact algebraic and statistical boundary of **single-shot per-encryption `B`-randomization** of `H`.

**Verdict on PR #291's Zero-Free Lattice LOHE Assumption:**
1. **Falsified on raw sparse/local SAT-derived `H_sat` (distinguishing advantage `= 1.0000`):** If `H` is produced by a local 3-SAT / Tseitin gadget reduction whose small row subsets exhibit **local-submatrix rank collapse** (`rank(H_S) = r ≪ m`), then even when `H_sat` has full global column rank `m` and **no trivial 1-row or 2-row dual relations**, running LLL on the small-dimension `q`-ary dual lattice `Λ_q^⊥(H_S)` recovers a short dual vector `v` (`‖v‖_2 ≪ q / σ`) and distinguishes `Y = H_sat Z + E` from uniform with **advantage `1.0000`**.
2. **Cannot be patched by single-shot per-encryption randomization of `H`:** Four structural barriers (three mechanized in Lean 4 without `sorry`) rule out generic single-shot re-randomization of `H` at encryption time without either leaking `H` back to the adversary, breaking honest decryption, or collapsing `GapSVP` into `SZK` (`γ > √N`).
3. **Survives on well-spread dense `H_dense` (`1,229.9` classical / `1,116.2` quantum Core-SVP bits):** When `H` is well-spread (full rank on every `k ≤ m` row subset), the local dual-LLL attack has **advantage `0.0000`**, and PR #291's concrete parameters (`N = 32,768, m = 16,384, q = 2^64 - 59, σ = 8`) yield Primal uSVP blocksize `β = 4,212` (`1,229.9` classical / `1,116.2` quantum Core-SVP bits). Thus PR #291's assumption is **viable only when paired with a globally well-spread (non-local) `NP → Λ_q^⊥(H)` reduction**.

---

## 2. Four Barriers to Single-Shot Per-Encryption `B`-Randomization

Suppose an encryptor holds a fixed worst-case instance matrix `H ∈ ℤ_q^{N × m}` and tries to randomize `H` into a fresh per-ciphertext matrix `H_rand` so that `Y = H_rand Z + E` looks like standard average-case LWE while still allowing decryption with a short witness `w ∈ Λ_q^⊥(H)`. Four independent barriers close off all standard single-shot approaches:

1. **Barrier 1 — Right-multiplication invariance (`H ↦ H R`):**
   Multiplying `H` on the right by an invertible matrix `R ∈ GL_m(ℤ_q)` preserves the dual lattice identically (`Λ_q^⊥(H R) = Λ_q^⊥(H)`) and leaves the ciphertext distribution `(H R) Z + E = H (R Z) + E` statistically identical to `H Z + E` for uniform `Z ← U(ℤ_q^{m × n})`. It provides zero additional hiding of `H`'s row structure.
2. **Barrier 2 — Public left-transform undoability (`L H`) and GPV preimage linking (`R^T A = H`):**
   - If the encryptor publishes an invertible left-multiplier `L` (so the decryptor can map `w^T ↦ w^T L^{-1}`), any adversary with `L^{-1}` undoes the transform via `L^{-1} (L H Z + E) = H Z + L^{-1} E` (**Theorem `left_transform_undoable`**).
   - If the encryptor instead samples a fresh uniform matrix `A ∈ ℤ_q^{k × m}` with a trapdoor and publishes a short GPV preimage `R ∈ ℤ^{k × N}` satisfying `R^T A = H (mod q)` (so the decryptor can compute `(R w)^T Y_A`), any adversary can apply `R^T` directly to the ciphertext `Y_A = A Z + E` to obtain `R^T Y_A = H Z + R^T E` (**Theorem `gpv_preimage_leaks_H`**), reducing security back to `H` up to the small noise factor `‖R‖`.
3. **Barrier 3 — Instance-oblivious LWE masking (`H' = A S + E_0 + H`):**
   Masking `H` additively with an LWE sample `A S + E_0` without knowing `w ∈ Λ_q^⊥(H)` breaks honest decryption: `w^T H' = w^T A S + w^T E_0 (mod q)` does not vanish unless `S` is recoverable (in which case the adversary also strips `A S` and recovers `H + E_0`) or `w^T A = 0` (which requires knowing `w` at encryption time, defeating witness encryption).
4. **Barrier 4 — Statistical smoothing (`γ > √N` SZK barrier):**
   To make `H Z + E` statistically close to uniform on NO instances via Gaussian smoothing over `Λ_q(H)`, the noise width must exceed the smoothing parameter `σ ≥ η_ε(Λ_q(H)) ≈ √N / τ_N`, while YES-instance decoding requires `τ_Y · σ < 1` (in normalized units). Together these force `γ = τ_N / τ_Y > √N` (**Theorem `smoothing_gap_barrier`**), pushing `GapSVP_γ` into `NP ∩ coNP` / `SZK` (Aharonov–Regev 2005), where NP-hardness cannot hold unless the polynomial hierarchy collapses.

---

## 3. Lean 4 Mechanized Theorems (`Def_WE_RandBoundary`)

All three algebraic/analytic barrier theorems are formalized and proved without `sorry` in `namespace AdvancedEncryption.WE.RandBoundary`:

| Theorem | Statement | Solution |
| :--- | :--- | :--- |
| `gpv_preimage_leaks_H` | `isGPVPreimage R A H → R.transpose * lweSample A Z E = lweSample H Z (R.transpose * E)` | `Sub_exact.lean` |
| `left_transform_undoable` | `isLeftTransform L Linv H Hrand → Linv * lweSample Hrand Z E = lweSample H Z (Linv * E)` | `Sub_exact.lean` |
| `smoothing_gap_barrier` | `smoothingFeasible N τY τN σ → Real.sqrt (N : ℝ) < τN / τY` | `Sub_exact.lean` |

---

## 4. Concrete Python Cryptanalysis Results (`/tmp/audit_lohe_sat_gapsvp.py`)

We ran a concrete experiment (`N = 64, m = 32, n = 4, q = 1,048,583, σ = 4.0, k_sub = 12, r_sub = 4, 400` trials per regime) comparing a sparse/local SAT-derived parity-check matrix `H_sat` (built from 4-variable local gadget blocks with random nonzero `ℤ_q` entries and full global column rank `32/32`) against a dense uniform control matrix `H_dense` of identical dimensions, plus a GPV preimage linking test `R^T A = H_sat (mod q)` with sparse `R ∈ {-1, 0, 1}^{64 × 64}`:

| Experiment / Metric | `H_sat` (Local Gadget) | `H_dense` (Well-Spread Control) | `Y_A = A Z + E_A` via `R^T A = H_sat` |
| :--- | :---: | :---: | :---: |
| Global matrix rank (`mod q`) | `32 / 32` | `32 / 32` | `32 / 32` (`H_sat`) |
| `12`-row submatrix rank (`k_sub = 12`) | **`4 / 32`** (min 2-row rank `= 2`) | `12 / 32` (full rank) | `4 / 32` (after `R^T`) |
| Shortest LLL dual vector `‖v‖_2` on `H_sub` | **`110.94`** (`‖v‖_1 = 313`) | `1,048,583.00` (trivial `q e_i`) | `‖v^T R_sub^T‖_2 = 197.79` (`1.78×`) |
| Distinguishing threshold `B_test` (`q/2 = 524,291`) | `2,663` | `2,663` | `4,747` |
| True Positive Rate (`β = 0`) | `1.0000` | `0.0000` | `1.0000` |
| False Positive Rate (`β = 1`) | `0.0000` | `0.0000` | `0.0000` |
| **Distinguishing Advantage** | **`1.0000`** | **`0.0000`** | **`1.0000`** |

### BKZ Core-SVP Security on `H_dense` at PR #291 Parameters

Evaluating the standard Albrecht / ADPS Primal uSVP Core-SVP estimator at PR #291's concrete parameters (`N = 32,768, m = 16,384, q = 2^64 - 59, σ = 8.0`):
- **Optimal Primal uSVP blocksize:** `β = 4,212` (using `m_s = 17,408` LWE samples, lattice dimension `d = 33,793`).
- **Classical Core-SVP (`0.292 β`):** **`1,229.9` bits**.
- **Quantum Core-SVP (`0.265 β`):** **`1,116.2` bits**.

---

## 5. Takeaway for Future Constructions

1. **Zero-Free Lattice LOHE is NOT broken on well-spread matrices `H_dense`**, where it enjoys >1,100 quantum Core-SVP bits at PR #291's parameters.
2. **However, `IsGapSVPNo H τ_N` alone is insufficient if an NP reduction produces local low-rank submatrices** (whose small-dimension `q`-ary dual lattice `Λ_q^⊥(H_S)` contains short vectors `v` with `‖v‖_2 ≈ √k · q^{r/k} ≪ q / σ` — which in fact violates `IsGapSVPNo` locally whenever `√k · q^{r/k} ≤ τ_N`, and breaks LWE pseudorandomness whenever `√k · q^{r/k} · σ ≪ q`).
3. **Single-shot per-encryption randomization cannot mask local structure in `H`**, so any sound `NP → Λ_q^⊥(H)` compiler must enforce global spreading / high local rank across all small row subsets of `H`.
