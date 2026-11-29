---
title: "Task summary: Formalize Module Half-GSW (HGSW) LOHE for large-coefficient WE and prove the linear zero-test collapse boundary"
tags: [research-summary]
refs: [definition:WE_HGSW_LOHE, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.HGSW_LOHE.hgsw_large_coeff_cancel, theorem:AdvancedEncryption.WE.HGSW_LOHE.linear_zerotest_collapse]
---

# Task summary: Formalize Module Half-GSW (HGSW) LOHE for large-coefficient WE and prove the linear zero-test collapse boundary

Task `b64c24e0-6ef2-4ae7-bcb7-766096f36cbe` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

# Summary: Module Half-GSW (HGSW) LOHE for Large-Coefficient WE & Linear Zero-Test Collapse Boundary

## What Was Established (Lean-Verified & Empirically Measured)
- **Definition (`Def_WE_HGSW_LOHE`, `OK`):** Formalizes gadget-decomposed Half-GSW LOHE (`gadgetVec`, `isBitDecomp`, `hgswEnc`, `hgswScalarEval`, `hgswNoiseEval`) over `ZMod q` and `ℤ` in `AdvancedEncryption.WE.HGSWLOHE`.
- **Theorem 1 (`AdvancedEncryption.WE.HGSW_LOHE.hgsw_large_coeff_cancel`, `ACCEPTED`):** Proves that multiplying HGSW ciphertexts by arbitrary full-modulus coefficients `w_i ∈ ZMod q` via binary decomposition cancels `∑ w_i x_i = 0` identically while keeping noise bounded by `N * L * Be` (logarithmic in `q`, eliminating Regev's `q`-blowup on MinRank witnesses).
- **Theorem 2 (`AdvancedEncryption.WE.HGSW_LOHE.linear_zerotest_collapse`, `ACCEPTED`):** Proves that subtracting any linear zero-test hint `U_k = (A s)_k + ezt_k` strips the uniform LWE mask `A s` from every individual ciphertext coordinate, leaving `x * 2^k + (e_k - ezt_k)`.
- **Python Experiments (`pq-we-hgsw-lohe-zerotest.md`, `OK`):**
  - At `q = 2^64 - 59, N = 256, L = 64, σ = 8`: HGSW cuts full-modulus MinRank noise by **`1.94 × 10^{18}×`** (0% wrap-around vs 99.5% for plain Regev).
  - PR #285's bit-decomposition attack (`C_{k+1} - 2 C_k`) is **0% effective** on IND-CPA HGSW with fresh uniform `A`, but immediately jumps to **100.0% (`12600/12600` pairs, `200/200` plaintext recoveries)** the moment a linear zero-test hint cancels `A s`.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "b64c24e0-6ef2-4ae7-bcb7-766096f36cbe",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 315
}
```
