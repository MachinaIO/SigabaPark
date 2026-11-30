---
title: "Task summary: Explore Grand Strategy 2 (Noise-Free Post-Quantum Algebraic WE): Rectangular 3-Tensor / Matrix-Code Compression (A M_j B) and Jacobian Dominance Audit"
tags: [research-summary]
refs: [definition:WE_TensorCompress, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.TensorCompress.jacobian_left_kernel_on_yes, theorem:AdvancedEncryption.WE.TensorCompress.rect_yes_det_zero, theorem:AdvancedEncryption.WE.TensorCompress.square_similarity_invariant, theorem:AdvancedEncryption.WE.TensorCompress.stacked_row_dependence_on_yes]
---

# Task summary: Explore Grand Strategy 2 (Noise-Free Post-Quantum Algebraic WE): Rectangular 3-Tensor / Matrix-Code Compression (A M_j B) and Jacobian Dominance Audit

Task `2364a125-8898-4005-9c6c-bcbee0ebfaf5` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

# Summary — PR #323 (Grand Strategy 2: Rectangular 3-Tensor Compression WE)

## Verdict: FALSIFIED in the Entire Dominance Regime ($L \le \frac{2d}{r+1}$)

We audited noise-free post-quantum algebraic Witness Encryption based on Rectangular 3-Tensor / Matrix-Code Compression $\Phi_M(A, B) = (A M_j B)_{j=1}^L$ for MinRank-$r$ (with $k = r + 1$, primarily $r = 1, k = 2$).

### Key Discovery: Total Jacobian Left-Kernel Collapse
Differentiating the noise-free zero-test $\det(\sum_{j=1}^L w_j \Phi_M(A, B)_j) = 0$ on YES instances proves that $w \otimes \mathrm{adj}(Z)^T$ (where $Z = \sum_j w_j A M_j B$) ALWAYS lies in the left kernel of the $k^2 L \times 2kd$ Jacobian $J_{\Phi_M}(A, B)$ at every $(A, B)$.
- **Entire dominance regime ($k^2 L \le 2kd - 1$, i.e., $L < \frac{2d}{r+1}$)**: Generic NO instances have $\dim \ker(J_{\Phi_M}^T) = 0$ while YES instances have $\dim \ker(J_{\Phi_M}^T) \ge 1$. Computing $\mathrm{rank}(J_{\Phi_M}(A', B'))$ at a single random $(A', B')$ decides the instance in **BPP without even seeing a ciphertext**, and the 1D left kernel recovers the **exact witness $w$** in polynomial time.
- **Boundary ($k^2 L = 2kd$, i.e., $L = \frac{2d}{r+1}$)**: Both YES and NO have left-kernel dimension $1$, and the unique left-kernel vector on YES instances **still recovers the exact witness $w$** in polynomial time.
- **General Barrier**: Any dominant noise-free algebraic encryption map with a smooth polynomial zero-test $f_w(\Phi_M(A, B)) \equiv 0$ collapses its underlying decision problem to BPP via $\nabla f_w \cdot J_{\Phi_M} \equiv 0$.
- **Overdetermined regime ($L > \frac{2d}{r+1}$)**: $\Phi_M$ is no longer dominant (image codimension $\ge k^2 + 1$), breaking statistical/algebraic uniformity; standard 3-SAT $\to$ MinRank-1 reductions sit at $L = \Theta(d^2)$ where linearization/rank distinguishers apply.
- **Higher-Dimensional Isogenies (Kani's Lemma, SQIsignHD, POKÉ, PIKE)**: Surveyed and confirmed to provide post-quantum PKE/signatures/pairing-assisted PKE, but no post-quantum bilinear pairing or non-interactive WE zero-test.

### Artifacts Added to Worktree
- **Definition**: `dag/Definitions/Def_WE_TensorCompress.lean` (+ `.json`)
- **Theorems & Sorry-Free Proofs** (4 pairs in `dag/Theorems/` and `dag/Solutions/`):
  1. `AdvancedEncryption.WE.TensorCompress.square_similarity_invariant`
  2. `AdvancedEncryption.WE.TensorCompress.rect_yes_det_zero`
  3. `AdvancedEncryption.WE.TensorCompress.stacked_row_dependence_on_yes`
  4. `AdvancedEncryption.WE.TensorCompress.jacobian_left_kernel_on_yes`
- **Research Note**: `dag/Notes/pq-we-tensor-compression-strategy2.md`
- **Cryptanalysis Script**: `/tmp/tensor_compress_audit.py`

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "2364a125-8898-4005-9c6c-bcbee0ebfaf5",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 323
}
```
