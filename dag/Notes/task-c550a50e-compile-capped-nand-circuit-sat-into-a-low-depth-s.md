---
title: "Task summary: Compile capped NAND Circuit-SAT into a low-depth sumcheck / l2-norm folding constraint and test blinded LWE release"
tags: [research-summary]
refs: [note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b]
---

# Task summary: Compile capped NAND Circuit-SAT into a low-depth sumcheck / l2-norm folding constraint and test blinded LWE release

Task `c550a50e-a768-43ed-af38-abadc88bdb21` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

This task explored a literature-driven low-depth alternative to depth-4096 BGG+ / GGH15 chains for `WE_CircuitSAT_Capped` (`128` inputs, `2^12 = 4096` NAND gates, cost `<= 2^100`), inspired by LatticeFold / LatticeFold+ (`l2`-norm folding and multilinear sumcheck, Boneh–Chen 2024; Osadnik ePrint 2026/721).

### Established (Lean-verified on `main` via `worker-verify`)
- **`definition:WE_SumcheckFold`** (`dag/Definitions/Def_WE_SumcheckFold.lean`, `OK`): Faithful compilation of any registered `AdvancedEncryption.WE.CircuitSAT.Circuit n s` (including forward-reference wire resolution `w >= n + 1 + j -> true` and free inputs) into an exact integer `l2`-norm ground-state energy `l2Energy`, modular constraint vector `modConstraints` (`M = 1 + n + s + 1 = 4226` for `WE_CircuitSAT_Capped`), and univariate random-linear folded evaluation `foldedEval`.
- **`theorem:AdvancedEncryption.WE.SumcheckFold.l2_energy_zero_iff_sat`** (`ACCEPTED`): `(∃ w, l2Energy φ hs w = 0) ↔ (∃ x, Satisfies φ x)` and `∀ w, 0 ≤ l2Energy φ hs w`, establishing an exact unit integer gap (`E >= 1`) on every non-accepting trace.
- **`theorem:AdvancedEncryption.WE.SumcheckFold.univariate_fold_soundness`** (`ACCEPTED`): Over any finite field `F`, any nonzero constraint vector `c : Fin M → F` vanishes on at most `M - 1` folding challenges `r ∈ F` (yielding failure probability `<= 4225 / p < 2^{-128}` for a 141-bit prime `p`).
- **`theorem:AdvancedEncryption.WE.SumcheckFold.public_fold_pseudo_witness`** (`ACCEPTED`): Sharp non-interactive public-challenge obstruction — for any field `F`, any `n, s >= 2`, and *every* public folding challenge `r ∈ F`, there exists an invalid trace `w` for the unsatisfiable circuit `allNand00 n s` that violates at least one constraint yet satisfies `foldedEval (modConstraints (allNand00 n s) _ F w) r = 0`.
- **`note:pq-we-sumcheck-l2-folding-boundary`** (`OK`): Complete quantitative 4096-gate parameter and cost accounting (`M = 4226`, 141-bit prime `p`, depth 12–13 sumcheck, arithmetic/LWE encoding cost `~2^{26.3}`–`2^{38.0} << 2^{100}`), Python verification across 20 random 4096-gate circuits with 15% forward references, and the non-interactive blinded-folding dichotomy.

### Blockers & Next Steps
- While sumcheck / `l2`-norm folding removes the depth-4096 noise blowup cleanly below the `2^100` cost cap, non-interactive WE requires hiding the folding challenge `r` from the decryptor (otherwise `public_fold_pseudo_witness` breaks soundness).
- Next step (already queued): define a strictly circuit-independent, falsifiable `SigabaNeo.Assumption` (Hidden-Power Vandermonde Decomposed LWE) to test whether hidden-power algebraic folding can support NO-private release without evasive LWE, followed by an independent linked Cryptanalysis AI audit (`tests_assumption`).

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "c550a50e-a768-43ed-af38-abadc88bdb21",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 267
}
```
