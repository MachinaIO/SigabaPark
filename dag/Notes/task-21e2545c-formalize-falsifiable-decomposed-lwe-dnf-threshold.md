---
title: "Task summary: Formalize Falsifiable Decomposed-LWE DNF/Threshold WE (ePrint 2026/1609) and exact 2^100-cap circuit-to-DNF boundary"
tags: [research-summary]
refs: [definition:WE_DNFThreshold, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.DNFThreshold.dnf_unsat_no_term_accepts, theorem:AdvancedEncryption.WE.DNFThreshold.parity_term_must_contain_all_vars]
---

# Task summary: Formalize Falsifiable Decomposed-LWE DNF/Threshold WE (ePrint 2026/1609) and exact 2^100-cap circuit-to-DNF boundary

Task `21e2545c-5575-4bfe-814d-430dd717cecf` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

# Summary: Falsifiable Decomposed-LWE DNF/Threshold WE (`ePrint 2026/1609`) & Exact `2^100`-Cap Circuit-to-DNF Boundary

## What Was Established (Lean-Verified & Quantitatively Mapped)
- **Definition (`Def_WE_DNFThreshold`, `OK`):** Formalizes Boolean DNF policies, `evalTerm`, `evalDNF`, `parity`, and `isCompleteTerm` in `AdvancedEncryption.WE.DNFThreshold`.
- **Theorem 1 (`AdvancedEncryption.WE.DNFThreshold.dnf_unsat_no_term_accepts`, `ACCEPTED`):** Proves exact clause-level soundness: if `evalDNF φ x = false`, then no conjunctive term `t ∈ φ` accepts `x`.
- **Theorem 2 (`AdvancedEncryption.WE.DNFThreshold.parity_term_must_contain_all_vars`, `ACCEPTED`):** Proves via `parity_flip` that every accepting term of any DNF computing `n`-bit parity must contain all `n` variables, forcing minimal DNF size `≥ 2^(n-1)`.
- **Quantitative Boundary (`pq-we-falsifiable-dnf-threshold-boundary.md`, `OK`):**
  - **100% Falsifiable Subclass under `2^100`:** All `t`-out-of-128 threshold policies (`poly(λ, 128) ≈ 2^35 ≪ 2^100` via `ePrint 2026/1609`) and all `k`-term DNFs (`k ≤ 2^80`) admit statically secure PQ-WE from falsifiable Decomposed LWE in the ROM (zero iO / LOHE / Evasive LWE).
  - **Exact Barrier for General `WE_CircuitSAT_Capped`:** `128`-bit parity uses only `508` NAND gates (`12.40%` of the `4096`-gate cap) yet requires `2^127` DNF terms (`2^27×` above the `2^100` budget; barrier already triggers at `n = 102`, `404` NAND gates).

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "21e2545c-5575-4bfe-814d-430dd717cecf",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 318
}
```
