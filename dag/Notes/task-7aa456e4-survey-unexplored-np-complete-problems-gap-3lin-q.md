---
title: "Task summary: Survey unexplored NP-complete problems (Gap-3LIN_q, PKP, MQ, Expander Label Cover) for post-quantum WE and synthesize the full NP-to-PQ-WE landscape"
tags: [research-summary]
refs: [definition:WE_NPAtlas, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.NPAtlas.gap3lin_syndrome_cancel, theorem:AdvancedEncryption.WE.NPAtlas.mq_linearization_false_witness, theorem:AdvancedEncryption.WE.NPAtlas.pkp_norm_invariant]
---

# Task summary: Survey unexplored NP-complete problems (Gap-3LIN_q, PKP, MQ, Expander Label Cover) for post-quantum WE and synthesize the full NP-to-PQ-WE landscape

Task `7aa456e4-53ab-4757-a16c-980ba3b15707` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

# Summary: Unexplored NP-Complete Problems for Post-Quantum WE & Bird's-Eye Grand Synthesis

## What Was Established (Lean-Verified & Empirically Tested)
- **Definition (`Def_WE_NPAtlas`, `OK`):** Formalizes three previously unexplored NP-complete WE interfaces over $\mathbb{Z}_q$: Håstad's $\mathrm{Gap}\text{-}\mathrm{3LIN}_q$ parity-check syndrome (`isParityCheck`, `gap3linCipher`), Shamir's Permuted Kernel Problem (`l1NormInt`, `permuteVec`), and MQ / Degree-2 Label Cover linearization (`quadEval`, `rankOneMatrix`).
- **Theorem 1 (`AdvancedEncryption.WE.NPAtlas.gap3lin_syndrome_cancel`, `ACCEPTED`):** Proves exact syndrome cancellation $H_A (\alpha (A x + e_{\mathrm{yes}}) + A s + e_{\mathrm{enc}}) = \alpha H_A e_{\mathrm{yes}} + H_A e_{\mathrm{enc}}$ whenever $H_A A = 0$.
- **Theorem 2 (`AdvancedEncryption.WE.NPAtlas.pkp_norm_invariant`, `ACCEPTED`):** Proves exact $\ell_1$-norm invariance $\|\pi(v)\|_1 = \|v\|_1$ for every permutation $\pi \in S_N$ and integer vector $v \in \mathbb{Z}^N$, embedding PKP natively into $\Lambda_q^\perp(H)$ with fixed witness norm.
- **Theorem 3 (`AdvancedEncryption.WE.NPAtlas.mq_linearization_false_witness`, `ACCEPTED`):** Proves via an explicit UNSAT 2-variable MQ instance over $\mathbb{Z}_3$ (`x_0^2 = 1 ∧ x_0^2 + x_1^2 = 0`) that linearizing $X = x x^\top$ without enforcing $\mathrm{rank}(X) = 1$ admits a rank-2 false witness (`X = !![1, 0; 0, 2]`).
- **Python Comparative Experiments & Bird's-Eye Grand Synthesis (`pq-we-unexplored-np-atlas.md`, `OK`):**
  - **PKP** achieves **0% local rank collapse** (`10/10, 20/20, 30/30, 40/40` full rank across all contiguous and random row subsets) and embeds cleanly into PR #291's Zero-Free Lattice LOHE ($Y = H^\top Z + E \pmod q$) with a naturally well-spread dense matrix $H$!
  - **Expander-Coupled $\mathrm{Gap}\text{-}\mathrm{3LIN}_q$** eliminates the 58.5% local rank collapse of block-local 3-SAT and achieves an 11.35× YES-vs-NO Hamming weight gap.
  - **Unified 3-Class Taxonomic Law** synthesizing all 12+ NP-complete approaches across PRs #265–#294:
    - **Class I (Linear Dual-Lattice / Zero-Free LOHE):** `GapSVP`, `GapMDC`, `PKP`, `Gap-3LIN_q` (PKP is the cleanest naturally dense/well-spread candidate).
    - **Class II (Degree-2 / Rank-1):** `Ising/Max-Cut`, `MQ`, `MinRank`, `Expander Label Cover`.
    - **Class III (Multi-Hop Plain LWE):** `Refutation-Indexed Hybrids`.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "7aa456e4-53ab-4757-a16c-980ba3b15707",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 294
}
```
