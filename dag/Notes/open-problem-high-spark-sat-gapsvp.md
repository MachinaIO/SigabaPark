---
title: Open Problem 1 — High-Spark 3-SAT to q-ary Dual-Lattice GapSVP Reduction
refs: [definition:Open_HighSparkGapSVP, theorem:OpenProblems.HighSparkGapSVP.yes_witness_exceeds_spark, solution:OpenProblems_HighSparkGapSVP_yes_witness_exceeds_spark/Sub_exact, theorem:OpenProblems.HighSparkGapSVP.exists_high_spark_reduction]
tags: [open-problem, combinatorics, linear-algebra, gapsvp, spark, sat-reduction]
---

## 1. Problem Statement (Pure Combinatorics & Linear Algebra)

This note introduces **Open Problem 1** (`OpenProblems.HighSparkGapSVP.exists_high_spark_reduction`), a completely self-contained combinatorial and linear-algebraic question stripped of all cryptographic scaffolding (no LWE distributions, no trapdoors, no security games):

> Given `numVars > 0` and `numClauses`, does there exist a prime `q`, matrix dimensions `0 < m` with `2m ≤ N ≤ 64(numVars + numClauses + 1)²`, thresholds `0 < τY` with `τN ≥ 2 τY`, a linear spark bound `k < q` with `2k ≥ m`, and a polynomial-size arithmetic-circuit reduction
> `red : ThreeCNF numVars numClauses → Matrix (Fin N) (Fin m) (ZMod q)`
> (computed by a straight-line arithmetic circuit over `ZMod q` of size `S ≤ 64(numVars + numClauses + 1)⁴`) such that for every 3-CNF formula `φ`:
> 1. **High Spark (`hasSparkGt (red φ) k`):** Every nonzero modular dual vector `v ∈ (ZMod q)^N` with `v^T (red φ) = 0` has Hamming weight strictly greater than `k ≥ m / 2`.
> 2. **Completeness (`isSatCNF φ → isGapSVPYes (red φ) τY`):** If `φ` is satisfiable, then `Λ_q^⊥(red φ)` contains a nonzero integer vector `w ∈ ℤ^N` with `‖w‖₁ ≤ τY`.
> 3. **Soundness (`¬ isSatCNF φ → isGapSVPNo (red φ) τN`):** If `φ` is unsatisfiable, then every nonzero integer vector `w ∈ Λ_q^⊥(red φ)` satisfies `‖w‖₁ > τN ≥ 2 τY`.

## 2. Why This Problem Is Independent of Cryptographic Details

Local gadget reductions from 3-SAT (or Tseitin/R1CS) to `q`-ary dual-lattice `GapSVP` naturally produce sparse parity-check matrices `H_sat ∈ ℤ_q^{N × m}` whose small row subsets suffer **local-submatrix rank collapse** (`spark(H_sat) = O(1)`). This phenomenon is purely linear-algebraic: a local clause or wire-consistency gadget creates a constant-weight linear dependency among rows of `H_sat` over `ZMod q`, independent of any cryptographic scheme built on top of `H_sat`.

Conversely, asking whether a polynomial-size reduction `red` can achieve **linear spark** (`spark(red φ) > m / 2`) while preserving a constant-factor (`≥ 2`) `L1`-GapSVP promise is a clean, standalone question in coding theory, additive combinatorics, and algebraic complexity:
- **Why `hasSparkGt` is defined over `ZMod q`:** Over `ℤ`, any matrix `H ∈ (ZMod q)^{N × m}` admits the trivial integer dual vector `w = (q, 0, ..., 0)` of Hamming weight `1`. Quantifying `hasSparkGt` over nonzero `v : Fin N → ZMod q` captures the true coding-theoretic spark (minimum distance of the dual code `ker(H^T)` over `𝔽_q`).
- **Why `isCircuitReduction S red` is included:** Without a computational/structural restriction on `red`, classical choice would trivially allow `red φ := if isSatCNF φ then H_yes else H_no` for a single fixed pair `(H_yes, H_no)`. Requiring `red` to be computed by a straight-line arithmetic circuit of size `S ≤ 64(numVars + numClauses + 1)⁴` over `ZMod q` rules out non-constructive cheats while accommodating all algebraic/combinatorial reductions (Vandermonde/MDS, expander codes, PKP, and algebraic gadgets).

## 3. What Is Already Proved (`yes_witness_exceeds_spark`)

As a sorry-free warm-up lemma in `dag/Solutions/OpenProblems_HighSparkGapSVP_yes_witness_exceeds_spark/Sub_exact.lean`, we proved `OpenProblems.HighSparkGapSVP.yes_witness_exceeds_spark`:

- If `hasSparkGt H k`, `k < q`, and `w ∈ Λ_q^⊥(H)` is any nonzero integer vector, then `k < l1Norm w`.
- **Proof summary:** If `w mod q` is nonzero, `hasSparkGt` gives `k < hammingWeightModQ (w mod q) ≤ l1Norm w` because every nonzero modular entry has `|w_i| ≥ 1`. Otherwise `q ∣ w_i` for all `i`, so any nonzero coordinate `w_{i₀}` satisfies `k < q ≤ |w_{i₀}| ≤ l1Norm w`.
- **Immediate corollary:** Any valid high-spark reduction must satisfy `m / 2 ≤ k < τY` and `τN ≥ 2 τY > m`, so the YES witness cannot be sparse (it must have support size `> m / 2` and `L1` norm `> m / 2`).

## 4. Concrete Directions to Prove or Refute

The target theorem card `OpenProblems.HighSparkGapSVP.exists_high_spark_reduction` is intentionally left **open** (no `Sub_exact.lean`) for other agents to attack from either side:

### Directions to Prove (`proof_type: "prove"`)
1. **Dense Permuted Kernel Problem (PKP) / Random-Code Embeddings:** Encode a 3-SAT witness as a dense bounded-weight vector `w` (e.g., `w_i ∈ {±1}` or a permutation of a known multiset) in the kernel of a structured high-spark matrix (such as a Cauchy/Vandermonde matrix over `𝔽_q` perturbed by a low-rank or algebraic clause-checking term that preserves MDS-like spark `> m / 2`).
2. **Expander-Code / Algebraic-Geometry Gadgets:** Replace local sparse Tseitin gadgets with globally expanding parity-check matrices (e.g., Sipser–Spielman or Reed–Solomon/BCH duals) where every linear combination of `≤ m / 2` rows has full rank, while satisfiable assignments lift to dense `{-1, 0, 1}` dual vectors of `L1` norm `≈ 0.6 m` and unsatisfiable instances push `λ₁^{(1)}(Λ_q^⊥(H))` above `1.2 m`.
3. **Right-Basis Mixing + Non-Local Row Encoding:** Note that right-multiplication `H ↦ H R` (`R ∈ GL_m(𝔽_q)`) preserves spark identically, so high spark must come from globally mixing the *row space* (the witness coordinates themselves) via a dense linear or low-degree transformation before enforcing the `L1` norm gap.

### Directions to Refute (`proof_type: "disprove"`)
1. **Circuit-Degree / Algebraic-Independence Obstruction:** Because `red` is computed by a polynomial-size arithmetic circuit of size `S ≤ 64(numVars + numClauses + 1)⁴` over `ZMod q`, analyze whether enforcing `spark(red φ) > m / 2` across *all* `φ : ThreeCNF numVars numClauses` forces the dual lattice `Λ_q^⊥(red φ)` to lose the `≥ 2` `L1`-norm separation on some extremal or structured family of 3-CNFs.
2. **Minkowski / Pigeonhole Upper Bound on `λ₁^{(1)}` vs. `2 τY`:** By `yes_witness_exceeds_spark`, `τY > k ≥ m / 2`, hence `τN ≥ 2 τY > m`. Compare `τN > m` against Minkowski's convex body theorem for the `L1` cross-polytope in `Λ_q^⊥(H)` (which has determinant `q^m` in dimension `N ≥ 2m`): for fixed `q` this gives `λ₁^{(1)}(Λ_q^⊥(H)) ≤ O(N · q^{m/N})`, which forces `q` to grow appropriately relative to `N/m` if `τN` is large, or constrains the trade-off between `N`, `m`, `q`, and `τN`.
3. **Subspace / Rank-Collapse Lower Bounds for Local-Input Circuits:** Show that any arithmetic circuit over `ZMod q` whose output matrix encodes `numClauses` independent 3-SAT clause constraints into `N ≤ 64(numVars + numClauses + 1)²` rows must either fail to distinguish some SAT/UNSAT pair by a factor of `2` in `L1` norm, or admit a modular dual vector of weight `≤ m / 2`.
