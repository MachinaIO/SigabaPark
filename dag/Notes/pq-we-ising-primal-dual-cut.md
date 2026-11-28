---
title: Zero-field Ising Max-Cut compilation of raw NAND circuits, Metric-LP obstruction, and topological Pfaffian cost barriers
refs: [definition:WE_CircuitSAT, definition:WE_IsingCut, theorem:AdvancedEncryption.WE.IsingCut.nand_iff_three_nae, theorem:AdvancedEncryption.WE.IsingCut.max_cut_iff_sat, theorem:AdvancedEncryption.WE.IsingCut.fractional_lp_obstruction]
tags: [witness-encryption, ising, primal-dual, max-cut, obstruction]
---

## 1. Faithful Zero-Field Ising Compilation of Raw NAND Circuits

For any registered raw NAND circuit `φ : AdvancedEncryption.WE.CircuitSAT.Circuit n s` with `0 < s`, we compile `φ` into a zero-field, unit-weight Ising multigraph `G(φ)` on `V = n + 2 + s` vertices (`Def_WE_IsingCut`):

- Vertex `0` (`vFalse`): gauge false vertex `F`.
- Vertex `1` (`vTrue`): gauge true vertex `T`, corresponding to constant wire `0`.
- Vertices `2 .. n + 1` (`vInput i`): input wires `1 .. n`.
- Vertices `n + 2 .. n + 1 + s` (`vGate j`): gate output wires `n + 1 .. n + s`, with `vOut = n + 1 + s` the output of the last gate `s - 1`.

**Forward references and self-loops.** In `SigabaNeo.evalGates`, any raw wire index `w ≥ n + 1 + j` read at gate `j` has not yet been written and therefore evaluates to `true`. The effective wire map `effWire j w` maps `w < n + 1 + j` to vertex `w + 1` and `w ≥ n + 1 + j` to `vTrue = 1`.

**Edges and cut objective.** Retaining all parallel edges and self-loops:
1. Two cut pins: `(F, T)` and `(out, F)` (weight `1` each).
2. For each gate `j ∈ Fin s` with effective inputs `a = effWire j (φ j).1`, `b = effWire j (φ j).2`, and output `z = vGate j`, three unit-weight triangles encoding `NAE(a, z, F)`, `NAE(b, z, F)`, and `NAE(a, b, z)` (`9` edges per gate, `9s + 2` total edges).

Each unit-weight triangle has at most `2` cut edges, attaining `2` if and only if its three spins are not all equal (`triCutBool_le`). Locally (`Thm_AdvancedEncryption_WE_IsingCut_nand_iff_three_nae`):
- `triCutBool x z f + triCutBool y z f + triCutBool x y z ≤ 6`, with equality if and only if `(z != f) = !((x != f) && (y != f))`.

Globally (`Thm_AdvancedEncryption_WE_IsingCut_max_cut_iff_sat`):
- **Universal upper bound:** `isingCut φ hs σ ≤ 6 * s + 2` for every spin configuration `σ`.
- **Global Z₂ symmetry:** `isingCut φ hs (fun v => !σ v) = isingCut φ hs σ`.
- **Exact satisfiability and 2-to-1 witness-count preservation:** There is an explicit bijection `{σ // isingCut φ hs σ = 6 * s + 2} ≃ Bool × {x // Satisfies φ x}`, so the number of ground-state (maximum) cuts is **exactly `2×`** the number of satisfying witnesses `x : Fin n → Bool`, even in the presence of forward references, self-loops, and free input variables.

### Empirical Verification on Raw NAND Edge Cases

Sandboxed Python brute-force enumeration over all `2^n` inputs and `2^(n+2+s)` spin assignments verified exact `2×` witness-count preservation across 22 test instances:
- `allNand00(2,1)` (`target = 8`, `max_cut = 7`, `sat = 0`, `max_cuts = 0`) and `allNand00(2,3)` (`target = 20`, `max_cut = 19`, `sat = 0`, `max_cuts = 0`).
- `falseThenTrue(2,2)` (`sat = 4`, `max_cuts = 8`) and `falseThenTrue(3,3)` (`sat = 8`, `max_cuts = 16`).
- Self-loop circuits (`self_loop(2,2)`: `sat = 2`, `max_cuts = 4`), forward-reference circuits (`fwd_ref(2,3)`: `sat = 2`, `max_cuts = 4`), and circuits with unused free variables (`free_vars(4,2)`: `sat = 8`, `max_cuts = 16`).
- 15 random raw NAND circuits (with unconstrained wire indices up to `n + s`, producing forward references and self-loops): 15/15 exact matches.

## 2. Sharp Primal-Dual / Metric-LP Obstruction

To test whether a short primal-dual certificate (e.g., an odd-cycle / triangle-inequality dual witness) can separate YES (`max_cut = 6s + 2`) from NO (`max_cut < 6s + 2`) instances for witness encryption, we analyzed the standard Metric / Odd-Cycle LP relaxation (`IsMetricCut`):
- `y(u, u) = 0`, `y(u, v) = y(v, u)`, `0 ≤ y(u, v) ≤ 1`,
- `y(u, v) + y(v, w) + y(w, u) ≤ 2` and `y(u, v) ≤ y(v, w) + y(w, u)` for all vertex triples `(u, v, w)`.

While the Metric LP solves unit-propagating and 2-SAT contradictions (such as `allNand00` or `x ∧ ¬x`), it **completely fails** on 3-CNF unsatisfiable NAND circuits. We proved formally (`Thm_AdvancedEncryption_WE_IsingCut_fractional_lp_obstruction`) that on the explicit 3-variable, 41-gate unsatisfiable 3-CNF circuit `unsat3CNF` (`V = 46`, `target = 6 * 41 + 2 = 248`):
- `∀ x : Fin 3 → Bool, ¬ Satisfies unsat3CNF x`, so every integral spin configuration satisfies `isingCut < 248`.
- Yet there is an explicit quarter-integral metric `y(u, v) ∈ {0, 1/4, 1/2, 3/4, 1}` satisfying all `4 * C(46, 3) = 60,720` triangle / odd-cycle inequalities with **0 violations** and attaining `isingCutFrac unsat3CNF y = 248 = 6 * 41 + 2`.

**Consequence for primal-dual witness release:** No dual solution of the triangle / odd-cycle LP relaxation can certify `max_cut < 6s + 2` on general UNSAT NAND circuits. Any sound WE decryption test or dual certificate over this Ising encoding must transcend the Metric LP polytope (moving to exponentially stronger lift-and-project / SOS / exact ground-state levels).

## 3. Genus, Cimasoni `4^g` Pfaffian Accounting, and Valuation Precision for `WE_CircuitSAT_Capped`

For the capped target parameters `n = 128`, `s = 2^12 = 4096`:
- The compiled Ising multigraph has `|V| = n + 2 + s = 4226` vertices, `|E| = 9s + 2 = 36,866` edges, and ground-state target cut `M = 6s + 2 = 24,578`.
- **Topological genus and Cimasoni Pfaffian sum:** A 4096-gate NAND circuit can compute pairwise NANDs on `k` distinct input wires using `k(k-1)/2` gates, embedding a `K_k` minor into `G(φ)`:
  - For `k = 64`: `2016 ≤ 4096` gates (leaving `2080` gates for routing/combining), Ringel–Youngs orientable genus `g(K_64) = ⌈61 · 60 / 12⌉ = 305`, so Cimasoni's Pfaffian sum (`arXiv:1004.3158`) requires `4^g ≥ 4^305 = 2^610 ≫ 2^100` Pfaffian terms.
  - For `k = 90`: `4005 ≤ 4096` gates, `g(K_90) ≥ 624`, `4^g ≥ 2^1248`.
  - For `k = 91`: `4095 ≤ 4096` gates (1 output gate), `g(K_91) ≥ 638`, `4^g ≥ 2^1276`.
- **Partition-function and 2-adic / min-plus precision:** Evaluating the cut generating polynomial `Z(x) = ∑_σ x^(isingCut φ σ)` directly has degree `24,578` with coefficients up to `2^4226`, requiring `≥ 4226` bits of 2-adic / exact integer precision per coefficient merely to represent the zero-field counts, while exact Pfaffian evaluation blows up as `4^g ≥ 2^610` on `K_64`-minor instances.

## 4. Cryptographic Privacy / Correctness Boundary

1. **Exact reduction is sound:** The zero-field Ising Max-Cut compilation is 100% faithful for all registered raw NAND circuits (including forward references and free variables) and preserves witness multiplicity exactly up to the global `Z₂` spin-flip factor of `2`.
2. **Obstruction to short primal-dual or low-genus Pfaffian WE:** Neither Metric-LP primal-dual certificates (zero integrality gap on UNSAT 3-CNF) nor topological Pfaffian decompositions (`4^g ≥ 2^610` already for `K_64` minors) yield a `≤ 2^100` witness encryption mechanism for `WE_CircuitSAT_Capped`. Any viable post-quantum WE construction on this Ising formulation would require a fundamentally different lattice-compatible cryptographic mechanism (not Metric-LP duality and not surface-genus Pfaffian summation).
