---
title: "Task summary: Prove 4-barrier per-encryption B-randomization boundary and cryptanalyze Zero-Free Lattice LOHE on SAT-derived GapSVP"
tags: [research-summary]
refs: [definition:WE_RandBoundary, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.RandBoundary.gpv_preimage_leaks_H, theorem:AdvancedEncryption.WE.RandBoundary.left_transform_undoable, theorem:AdvancedEncryption.WE.RandBoundary.smoothing_gap_barrier]
---

# Task summary: Prove 4-barrier per-encryption B-randomization boundary and cryptanalyze Zero-Free Lattice LOHE on SAT-derived GapSVP

Task `f58a24a9-686e-4627-9daf-349039007daa` (cryptanalysis / deepen), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

# Summary: 4-Barrier Per-Encryption B-Randomization Boundary & Zero-Free Lattice LOHE Cryptanalysis

## What Was Established (Lean-Verified & Empirically Audited)
- **Definition (`Def_WE_RandBoundary`, `OK`):** Formalizes single-shot LWE encryption (`lweSample`), GPV preimage linking (`isGPVPreimage`), public left-transform randomization (`isLeftTransform`), and statistical lattice smoothing feasibility (`smoothingFeasible`).
- **Theorem 1 (`AdvancedEncryption.WE.RandBoundary.gpv_preimage_leaks_H`, `ACCEPTED`):** Proves that if encryption samples fresh uniform $A$ and publishes short $R$ with $R^\top A = H \pmod q$, any adversary maps $Y = A Z + E$ to $R^\top Y = H Z + R^\top E$, reducing back to the unrandomized worst-case matrix $H$.
- **Theorem 2 (`AdvancedEncryption.WE.RandBoundary.left_transform_undoable`, `ACCEPTED`):** Proves that any public invertible left-transform $H_{\mathrm{rand}} = L H$ is undone via $L^{-1} (H_{\mathrm{rand}} Z + E) = H Z + L^{-1} E$.
- **Theorem 3 (`AdvancedEncryption.WE.RandBoundary.smoothing_gap_barrier`, `ACCEPTED`):** Proves that statistical smoothing ($\tau_Y \sigma < 1$ and $\sigma \ge \sqrt{N}/\tau_N$) forces $\tau_N / \tau_Y > \sqrt{N}$, exiting the NP-hard GapSVP regime via the Aharonov–Regev / SZK barrier.
- **Concrete Cryptanalysis of PR #291 (`pq-we-rand-boundary-and-lohe-audit.md`, `OK`):**
  - On sparse/local SAT-derived $H_{\mathrm{sat}}$ (`N = 64, m = 32, q = 1,048,583`, global rank `32/32`, 12-row gadget rank `4/32`), LLL on the local submatrix yields **Advantage = 1.0000** (`TPR = 1.0, FPR = 0.0`) on both $H_{\mathrm{sat}} Z + E$ and GPV-linked $A Z + E$ (`1.78x` noise amplification).
  - On globally well-spread dense $H_{\mathrm{dense}}$, the same attack achieves **Advantage = 0.0000**, and at PR #291 parameters (`N = 32,768, m = 16,384, q = 2^64 - 59, σ = 8`), optimal Primal uSVP BKZ ($\beta = 4,212$) requires **1,116.2 quantum / 1,229.9 classical Core-SVP bits**.

## Verdict on PR #291
- **Falsified** on naive local/sparse SAT-derived $H_{\mathrm{sat}}$ (and unfixable by single-shot linear per-encryption randomization of $B$).
- **Survives** (at >1,100 quantum Core-SVP bits) if and only if the NP reduction natively outputs a globally well-spread dense parity-check matrix $H_{\mathrm{dense}}$ with no low-rank row subsets.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "f58a24a9-686e-4627-9daf-349039007daa",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 293
}
```
