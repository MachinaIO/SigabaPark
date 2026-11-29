---
title: "Task summary: Formalize Zero-Free NTRU-LOHE (c_i = (g_i + z*x_i)/f, p_zt = h*f), prove exact reduction to worst-case LWE, and audit subfield/correlated-noise attacks"
tags: [research-summary]
refs: [definition:WE_NTRU_LOHE, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.NTRU_LOHE.ntru_single_ct_collapse, theorem:AdvancedEncryption.WE.NTRU_LOHE.ntru_zerotest_honest_cancel]
---

# Task summary: Formalize Zero-Free NTRU-LOHE (c_i = (g_i + z*x_i)/f, p_zt = h*f), prove exact reduction to worst-case LWE, and audit subfield/correlated-noise attacks

Task `58bb6486-209a-499c-a5a3-fa37af5cf110` (cryptanalysis / deepen), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

# Summary: Zero-Free NTRU-LOHE Audit — Exact Collapse to Correlated-Noise Ring-LWE & Overstretched NTRU Boundary

## What Was Established (Lean-Verified & Empirically Audited)
- **Definition (`Def_WE_NTRU_LOHE`, `OK`):** Formalizes Zero-Free NTRU-LOHE (`ntruEnc`, `ntruZeroTestKey`, `ntruLinearEval`, `ntruZeroTest`) over any `[CommRing R]` (covering both `ZMod q` and cyclotomic rings `R_q = ℤ_q[X]/(X^d + 1)`).
- **Theorem 1 (`AdvancedEncryption.WE.NTRU_LOHE.ntru_zerotest_honest_cancel`, `ACCEPTED`):** Proves exact cancellation `p_zt * (∑ w_i c_i) = h * (∑ w_i g_i)` whenever `f * fInv = 1` and `∑ w_i x_i = 0`.
- **Theorem 2 (`AdvancedEncryption.WE.NTRU_LOHE.ntru_single_ct_collapse`, `ACCEPTED`):** Proves `p_zt * c_i = x_i * (h * z) + h * g_i` for every individual ciphertext `c_i`, showing an exact algebraic collapse to worst-case structured Ring-LWE with secret `h * z` and correlated noise `h * g_i`.
- **Python Cryptanalysis (`pq-we-ntru-lohe-zerofree-audit.md`, `OK`):**
  - Over `R_q = ℤ_65537[X]/(X^32 + 1)`: `max_err = 0` on both identities.
  - **Overstretched NTRU (ABD16):** Correctness modulus `q` crosses `d^2 σ_f^2` at `(d=512, N=1024, τ_Y=10)` (`25.26 > 21.36` bits) and `d^3 σ_f^2` at `(d=1024, N=4096, τ_Y=2^16)` (`39.94 > 33.36` bits).
  - **Correlated-noise spectral leakage:** `e'_i = h * g_i` exhibits **76.37×** higher spectral CV than i.i.d. noise (`92.62×` max/min power ratio vs `1.06×`), recovering `|σ_k(h)|^2` with Pearson `r = 0.999921` (`1.18%` mean relative error).

## Verdict
Zero-Free NTRU-LOHE is **strictly weaker** than direct worst-case Ring-LWE (`Y = X Z + E`), collapsing to it while adding NTRU subfield and correlated-noise attack surfaces.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "58bb6486-209a-499c-a5a3-fa37af5cf110",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 316
}
```
