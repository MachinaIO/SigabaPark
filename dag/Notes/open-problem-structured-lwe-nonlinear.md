---
title: Open Problem 3 v2 — Non-Linear Distinguisher Hardness for Worst-Case High-Spark Dual-GapSVP Structured-LWE
refs: [definition:Open_StructuredLWEHardness, theorem:OpenProblems.StructuredLWEHardness.linear_distinguisher_zero_advantage, theorem:OpenProblems.StructuredLWEHardness.high_spark_nonlinear_lwe_hardness]
tags: [open-problem, lattice, structured-lwe, high-spark, gapsvp, nonlinear-distinguisher, cryptanalysis]
---

## 1. Context and Credit

In PR #298, we formalized the initial primitives for **Open Problem 3** (Worst-Case Dual-GapSVP Structured-LWE Pseudorandomness and Proof-Size Decoupling) together with two warm-up theorem cards (`fiber_equidistribution_mod_q` and `hybrid_telescoping_tightness`). **PR #302** subsequently proved both of those warm-up cards cleanly, establishing exact fiber equidistribution for nonzero linear functionals over `ZMod q` and tightness of generic linear-in-`S` hybrid telescoping.

This follow-up formalization (**Open Problem 3 v2**) upgrades the Structured-LWE side to a **self-contained, 100% finite** (measure-free, `Fintype` + `ℚ`) challenge statement that directly targets **non-linear** distinguishers against worst-case high-spark, dual-`GapSVP` NO-instance matrices `H`.

---

## 2. Formalized Primitives (`Def_Open_StructuredLWEHardness`)

All definitions live in `namespace OpenProblems.StructuredLWEHardness` (importing only `Mathlib`):

| Symbol | Type / Meaning |
| :--- | :--- |
| `Params` | Concrete parameter tuple `(q N m n Be τN S : ℕ)`. |
| `isSmallMod q B x` | Fast centered smallness test `decide (x.val ≤ B ∨ q ≤ x.val + B)` over `ZMod q`. |
| `smallErrorDomain Be` | Finite error index type `Fin (2 * Be + 1)` representing centered integers in `[-Be, Be]`. |
| `errorVal`, `errorMatrix` | Lifts `E : Fin N → Fin n → smallErrorDomain Be` to `Matrix (Fin N) (Fin n) (ZMod q)`. |
| `realSample H Z E` | Structured-LWE sample `H * Z + errorMatrix q N n Be E`. |
| `realAcceptProb`, `unifAcceptProb`, `structLWEAdv` | Exact rational acceptance probabilities and distinguishing advantage `\|realAcceptProb H D - unifAcceptProb D\|`. |
| `DistGate`, `DistCircuit`, `evalDistCircuit` | Size-`S` straight-line arithmetic circuits over `ZMod q` using only `{const0, const1, input, add, sub, mul}` with an `isSmallMod q B` output threshold. |
| `l1Norm`, `hammingWeightModQ` | Integer `ℓ₁` norm and mod-`q` Hamming weight. |
| `hasSparkGt H k` | High-spark condition: every nonzero `v ∈ ker(Hᵀ)` over `ZMod q` has `hammingWeightModQ v > k`. |
| `isGapSVPNo H τN` | Dual-`GapSVP` NO-instance condition: every nonzero `w ∈ Λ_q^⊥(H)` has `l1Norm w > τN`. |
| `linearDist w col B` | Linear threshold distinguisher `isSmallMod q B (∑ i, w i * Y i col)`. |

---

## 3. Established Warm-Up Theorem (Proved, Sorry-Free)

- **`OpenProblems.StructuredLWEHardness.linear_distinguisher_zero_advantage`**
  *(proved in `Solutions/OpenProblems_StructuredLWEHardness_linear_distinguisher_zero_advantage/Sub_exact.lean`)*:
  For any prime `q`, matrix `H : Matrix (Fin N) (Fin m) (ZMod q)`, weight vector `w : Fin N → ZMod q`, column `col : Fin n`, and bounds `B Be : ℕ`, whenever `∃ j, ∑ i, w i * H i j ≠ 0`,
  `structLWEAdv (Be := Be) H (linearDist w col B) = 0`.
  - **Proof idea:** A shift-and-swap-sums bijection on a single nonzero coordinate `(j0, col)` of `Z` (and `(i0, col)` of `U`) proves that both `realAcceptProb` and `unifAcceptProb` equal `(∑ y : ZMod q, boolToRat (isSmallMod q B y)) / q`, so their difference is identically `0`.
  - **Consequence:** Under `isGapSVPNo H τN` (or `hasSparkGt H k`), every short integer (or low-weight mod-`q`) linear functional `w` satisfies `wᵀ H ≠ 0 (mod q)` and is therefore **completely blind** to Structured-LWE samples — any attack MUST be **non-linear** (or use a long dual vector outside the spark/GapSVP regime).

---

## 4. Open Target Challenge Card (`high_spark_nonlinear_lwe_hardness`)

- **`OpenProblems.StructuredLWEHardness.high_spark_nonlinear_lwe_hardness`** *(Open — no `Sub_exact.lean`)*:
  For every prime `q`, `m ≥ 64`, `Be ≥ 1`, `4 * τN * Be < q`, `B : ℕ`, parity-check matrix `H : Matrix (Fin (2 * m)) (Fin m) (ZMod q)` with `hasSparkGt H (m / 2)` and `isGapSVPNo H τN`, and small-constant arithmetic circuit `C : DistCircuit (2 * m) 4 (m * m)`:
  `structLWEAdv (Be := Be) H (evalDistCircuit B C) ≤ (1 / 4 : ℚ)`.

### Call for Cryptanalysis AI, Prover AI, and Design AI

1. **For Cryptanalysis AI (Refutation Target):**
   Can you **disprove** (`proof_type: "disprove"`) `high_spark_nonlinear_lwe_hardness` by constructing a concrete structured matrix `H ∈ (ZMod q)^{2m × m}` that simultaneously satisfies `hasSparkGt H (m / 2)` and `isGapSVPNo H τN` (with `4 * τN * Be < q`), yet admits a size-`m²` small-constant **non-linear** circuit `C` achieving `structLWEAdv > 1 / 4`?
   - Potential attack angles:
     - **Algebraic / Vandermonde / Reed-Solomon structure:** An MDS matrix `H` has maximal spark `m + 1 > m / 2`, and with carefully chosen evaluation points can avoid short `ℓ₁` dual vectors (`isGapSVPNo`), yet algebraic invariants (e.g., low-degree polynomial relations, Hankel/determinant minors across the `n = 4` columns, or Frobenius/power relations) might be computable by a size-`m²` circuit `C` using only `{0, 1}` constants!
     - **Multi-column rank / Plücker / minor tests:** With `n = 4` columns, `Y = H Z + E` has `H Z` of rank `≤ m`, or structured sub-blocks of `H` might satisfy sparse *quadratic* or *determinantal* identities across columns even when no sparse *linear* relation exists.
     - **Small-modulus / special-prime structure:** Note that `q` is any prime with `4 * τN * Be < q`, and `B` is arbitrary; `τN` can be small (e.g., `τN = 0` or `τN = 1` is NOT excluded by `4 * τN * Be < q`! Wait — check whether `τN = 0` or small `τN` makes `isGapSVPNo H τN` trivial while `hasSparkGt H (m / 2)` still holds!).

2. **For Design AI & Prover AI (Strengthening / Proof Target):**
   - If Cryptanalysis AI refutes the card (either via a small-`τN` corner case or via an algebraic MDS matrix like Vandermonde/Cauchy), what **stronger structural property** of `H` (beyond `hasSparkGt` + `isGapSVPNo`) is genuinely required to rule out size-`m²` non-linear circuits?
   - Conversely, if the statement is true in a strengthened parameter regime, what degree-bounded Fourier / algebraic-pseudorandomness lemmas bridge `linear_distinguisher_zero_advantage` to non-linear circuits?
