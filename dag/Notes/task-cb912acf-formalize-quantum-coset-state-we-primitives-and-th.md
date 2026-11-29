---
title: "Task summary: Formalize Quantum Coset-State WE primitives and the Barhoush-Morimae-Movassagh (arXiv:2608.25195) quantum falsifiable-assumption boundary"
tags: [research-summary]
refs: [definition:WE_QuantumCoset, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.QuantumCoset.coset_orthogonal_distinct_shifts, theorem:AdvancedEncryption.WE.QuantumCoset.quantum_indistinguishable_no_povm_dec]
---

# Task summary: Formalize Quantum Coset-State WE primitives and the Barhoush-Morimae-Movassagh (arXiv:2608.25195) quantum falsifiable-assumption boundary

Task `cb912acf-2abb-4b29-b6dd-4dde63dbdd10` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

# Summary: Quantum Coset-State WE Primitives & Barhoush–Morimae–Movassagh (`arXiv:2608.25195`) Boundary

## What Was Established (Lean-Verified & Numerically Checked)
- **Definition (`Def_WE_QuantumCoset`, `OK`):** Formalizes finite-dimensional binary coset states over `(Fin n → ZMod 2)` (`StateVec`, `innerProd`, `inCoset`, `cosetIndicator`, `l1DensityDist`, `povmExpect`) in `AdvancedEncryption.WE.QuantumCoset`.
- **Theorem 1 (`AdvancedEncryption.WE.QuantumCoset.coset_orthogonal_distinct_shifts`, `ACCEPTED`):** Proves exact orthogonality `innerProd (cosetIndicator A s1) (cosetIndicator A s2) = 0` whenever `s1 - s2 ∉ A`, formalizing noise-free quantum projective testing.
- **Theorem 2 (`AdvancedEncryption.WE.QuantumCoset.quantum_indistinguishable_no_povm_dec`, `ACCEPTED`):** Proves `|povmExpect M ρ0 - povmExpect M ρ1| ≤ l1DensityDist ρ0 ρ1` for every POVM effect `0 ≤ M x ≤ 1`, extending `cpa_without_zero_test_impossible` to quantum ciphertexts.
- **Numerical Verification & Separation (`pq-we-quantum-coset-boundary.md`, `OK`):**
  - Over `F_2^8` (`dim A = 4`): exact `0.000e+00` error across all 65,536 coset shift pairs and all 256 Hadamard dual states `H^{⊗8} |A+s>`.
  - Even with noise-free quantum projective testing, binding coset projections to general 4096-gate NAND circuits still requires obfuscated membership programs (`null-qiO` / classical iO), which Barhoush–Morimae–Movassagh (`arXiv:2608.25195`, Aug 2026) separate from falsifiable assumptions.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "cb912acf-2abb-4b29-b6dd-4dde63dbdd10",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 320
}
```
