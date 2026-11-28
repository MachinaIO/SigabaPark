---
title: "Task summary: Formalize vector-secret LWE encoding of Hair-Sahai MinRank and determine its exact Minkowski and falsifiable-assumption boundary"
tags: [research-summary]
refs: [definition:WE_MinRankLWE, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.MinRankLWE.honest_cancellation, theorem:AdvancedEncryption.WE.MinRankLWE.linear_test_soundness, theorem:AdvancedEncryption.WE.MinRankLWE.minkowski_false_kernel]
---

# Task summary: Formalize vector-secret LWE encoding of Hair-Sahai MinRank and determine its exact Minkowski and falsifiable-assumption boundary

Task `cf55ddcf-d72a-4840-bda5-cfe4b2490f48` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

This task deepened the Hair–Sahai rank-gap WE direction (arXiv:2609.18275, §3) and `note:pq-we-rank-gap-lattice-barriers` by formalizing a concrete post-quantum **Vector-Secret LWE encoding** of MinRank (`X = S A + E_X`, `Y = M(r) S A + E_Y`) and establishing its exact Minkowski left-kernel and falsifiable-assumption boundary.

### Established (Lean-verified on `main`)
- **`definition:WE_MinRankLWE`** (`dag/Definitions/Def_WE_MinRankLWE.lean`, `OK`): Formalizes `mrVec`, `encX`, `encY`, `linearTest`, `IsRankOneWitness`, and `signalLinComb` directly on `main`.
- **`theorem:AdvancedEncryption.WE.MinRankLWE.honest_cancellation`** (`ACCEPTED`): Proves that any rank-1 witness `(a, u, v)` (`∑ a_j M_j = u v^T`, `c = v^T r`) cancels the entire `S * A` signal identically across all columns, leaving pure noise `∑ a_j E_{Y,j} - c ∑ u_i E_{X,i}`.
- **`theorem:AdvancedEncryption.WE.MinRankLWE.linear_test_soundness`** (`ACCEPTED`): Proves that whenever `S`'s rows `S_1, ..., S_{d1} ∈ Z_q^k` are `ZMod q`-linearly independent (holding with probability `>= 1 - q^{-(k - d1)}` for `k > d1`), any linear test `(a, w)` that annihilates the signal must satisfy the exact MinRank vector identity `(∑ a_j M_j) r = w (mod q)`.
- **`theorem:AdvancedEncryption.WE.MinRankLWE.minkowski_false_kernel`** (`ACCEPTED`): Proves via pigeonhole that for any `C : Matrix (Fin L) (Fin d1) (ZMod q)` and `q^d1 < (K + 1)^L`, there exists a nonzero short `a ∈ [-K, K]^L` with `a^T C = 0 (mod q)`.
- **`note:pq-we-minrank-lwe-boundary`** (`OK`): Derives the exact parameter window `q^{L/(d1+L)} < σ << q / B_honest` (polynomial `q` for `L ≤ d1`, e.g., `L = 4096, d1 = 8192, log2 q = 60, log2 σ = 22.0` avoiding both trivial Minkowski false-instance left-kernels and Barrier 2 SZK collapse), verified on toy Python fixtures.

### Open Obligations
- Barriers 1 (non-linear / BKZ attacks on correlated secrets `[S; M(r) S] A + E`) and 3 (statement-dependence of `M_1, ..., M_L`) remain open; integrating Praxis-style fixed-gap decryption search (`O(2^{λ/4} N^{1/4}) ≈ 2^{35} << 2^{100}`, ePrint 2026/2971) with a circuit-independent falsifiable correlated-secret Matrix-LWE assumption is the natural follow-up.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "cf55ddcf-d72a-4840-bda5-cfe4b2490f48",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 280
}
```
