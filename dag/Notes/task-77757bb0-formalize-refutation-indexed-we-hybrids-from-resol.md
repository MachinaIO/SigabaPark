---
title: "Task summary: Formalize refutation-indexed WE hybrids from Resolution / Extended Frege proofs (JKLV 2024 / Jin-Lu-Peng 2026)"
tags: [research-summary]
refs: [definition:WE_RefutationHybrid, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.RefutationHybrid.hybrid_telescoping, theorem:AdvancedEncryption.WE.RefutationHybrid.resolution_sound, theorem:AdvancedEncryption.WE.RefutationHybrid.tseitin_nand_iff]
---

# Task summary: Formalize refutation-indexed WE hybrids from Resolution / Extended Frege proofs (JKLV 2024 / Jin-Lu-Peng 2026)

Task `77757bb0-b080-43c6-96d3-f4494e992b57` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

This task explored Lead 4 of `note:pq-we-broad-literature-sweep` (refutation-indexed WE hybrids inspired by JKLV STOC 2024 `ePrint 2024/956` and Jin–Lu–Peng STOC 2026 `ePrint 2026/2805`) for `WE_CircuitSAT_Capped`.

### Established (Lean-verified on `main`)
- **`definition:WE_RefutationHybrid`** (`dag/Definitions/Def_WE_RefutationHybrid.lean`, `OK`): Formalizes `Params`, CNF clauses/literals, Resolution `resolvent`, length-indexed derivation `ResDerivable`, and Tseitin CNF compilation `tseitinCNF` for registered `Circuit n s`.
- **`theorem:AdvancedEncryption.WE.RefutationHybrid.resolution_sound`** (`ACCEPTED`): Proves exact Resolution soundness (`ResDerivable F c t → evalCNF σ F → evalClause σ c`, implying `ResDerivable F [] t → ∀ σ, ¬ evalCNF σ F`).
- **`theorem:AdvancedEncryption.WE.RefutationHybrid.tseitin_nand_iff`** (`ACCEPTED`): Proves exact 3-clause Tseitin equivalence for NAND gates.
- **`theorem:AdvancedEncryption.WE.RefutationHybrid.hybrid_telescoping`** (`ACCEPTED`): Proves that any length-`T` refutation induces a `T`-hop hybrid chain with total distinguishing advantage `≤ T * ε` (scaling with proof length `T` instead of `2^{128}`).
- **`note:pq-we-refutation-indexed-hybrids`** (`OK`): Reports verified Resolution refutation lengths on 4096-gate UNSAT NAND circuits (`T_res = 6–1279`, saving `117–125` bits over `2^{128}`), pinpoints the exact one-step Resolution hybrid primitive `ResStep`, and contrasts it with `pq-we-class-lock`.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "77757bb0-b080-43c6-96d3-f4494e992b57",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 288
}
```
