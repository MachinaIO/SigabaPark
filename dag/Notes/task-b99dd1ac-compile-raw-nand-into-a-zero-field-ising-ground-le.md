---
title: "Task summary: Compile raw NAND into a zero-field Ising ground level and seek a short primal-dual witness release"
tags: [research-summary]
refs: [note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b]
---

# Task summary: Compile raw NAND into a zero-field Ising ground level and seek a short primal-dual witness release

Task `b99dd1ac-d2f0-48bb-a2a4-5e06812ee79f` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

This task advanced open PR #261 by compiling arbitrary registered raw NAND circuits (`WE_CircuitSAT_Capped`: 128 inputs, `2^12 = 4096` gates, cost `<= 2^100`) into a zero-field Ising / Max-Cut ground-state model via 3 unit-weight NAE triangles per gate, and establishing the exact primal-dual / topological obstruction boundary.

### Established (Lean-verified on `main` via `worker-verify`)
- **`definition:WE_IsingCut`** (`dag/Definitions/Def_WE_IsingCut.lean`, `OK`): Faithful zero-field Ising multigraph cut weight `isingCut` on `n + 2 + s` vertices (`vFalse = 0`, `vTrue = 1`, inputs, and gate outputs) with `effWire` resolving forward references (`w >= n + 1 + j`) to `vTrue = 1`, two cut pins (`F != T` and `out != F`), and three unit-weight NAE triangles per gate (`NAE(x,z,F)`, `NAE(y,z,F)`, `NAE(x,y,z)`).
- **`theorem:AdvancedEncryption.WE.IsingCut.nand_iff_three_nae`** (`ACCEPTED`): Exact local characterization `triCutBool x z f + triCutBool y z f + triCutBool x y z = 6 <-> (z != f) = !((x != f) && (y != f))` and upper bound `<= 6`.
- **`theorem:AdvancedEncryption.WE.IsingCut.max_cut_iff_sat`** (`ACCEPTED`): For every registered circuit `φ : Circuit n s` (`0 < s`), `∀ σ, isingCut φ hs σ ≤ 6 * s + 2`, global spin-flip invariance `isingCut φ hs (fun v => !σ v) = isingCut φ hs σ`, and exact `2×` witness-count preservation `Nonempty ({σ // isingCut φ hs σ = 6 * s + 2} ≃ Bool × {x // Satisfies φ x})`.
- **`theorem:AdvancedEncryption.WE.IsingCut.fractional_lp_obstruction`** (`ACCEPTED`): Sharp Metric / Odd-Cycle LP obstruction — on a concrete 3-variable, 41-gate unsatisfiable 3-CNF raw NAND circuit `unsat3CNF` (`|V| = 46`, target `6*41 + 2 = 248`), every integral spin assignment has `isingCut < 248`, yet an explicit quarter-integral metric `y ∈ {0, 1/4, 1/2, 3/4, 1}` satisfies all `4 * C(46, 3) = 60,720` triangle / odd-cycle inequalities and attains `isingCutFrac = 248 = 6*41 + 2`.
- **`note:pq-we-ising-primal-dual-cut`** (`OK`): Complete empirical verification on 22 raw NAND test cases, 4096-gate genus lower bounds (`K_64` minor in 2016 gates gives `g >= 305`, Cimasoni `4^g >= 2^610 >> 2^100`; `K_91` minor in 4095 gates gives `g >= 638`, `4^g >= 2^1276`), 2-adic / exact partition-function precision accounting (`>= 4226` bits across degree `24,578`), and the resulting cryptographic boundary.

### Blockers & Next Steps
- Both the standard metric/odd-cycle LP dual relaxation (zero integrality gap on concrete UNSAT 3-CNF) and direct high-genus Pfaffian/Cimasoni evaluation (`4^g >= 2^610 >> 2^100`) are obstructed for general 4096-gate `WE_CircuitSAT_Capped` circuits.
- Any future primal-dual witness release on this Ising encoding must move beyond the triangle/odd-cycle LP polytope (e.g., higher-degree SOS / nonlinear certificates) or restrict to low-genus circuit families.

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "b99dd1ac-d2f0-48bb-a2a4-5e06812ee79f",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 265
}
```
