---
title: Open Problem 3 — Worst-Case Dual-GapSVP Structured-LWE Pseudorandomness and Proof-Size Decoupling
refs: [definition:Open_StructuredLWEProof, theorem:OpenProblems.StructuredLWEProof.nonzero_dual_surjective, solution:OpenProblems_StructuredLWEProof_nonzero_dual_surjective/Sub_exact, theorem:OpenProblems.StructuredLWEProof.fiber_equidistribution_mod_q, theorem:OpenProblems.StructuredLWEProof.hybrid_telescoping_tightness]
tags: [open-problem, lattice, structured-lwe, fourier, proof-complexity, hybrid-argument, gapsvp]
---

## 1. Overview

This note formalizes **Open Problem 3**, a pair of pure mathematical problems in lattice/Fourier analysis and proof complexity that isolate the two remaining theoretical bottlenecks for witness encryption (WE) from worst-case `q`-ary dual-lattice `GapSVP` and refutation-indexed hybrid reductions:

1. **Open Problem 3A (Worst-Case Dual-GapSVP Structured-LWE Pseudorandomness against Non-Linear Distinguishers):**
   Given a fixed worst-case parity-check matrix `H ∈ ℤ_q^{N × m}` whose `q`-ary dual lattice `Λ_q^⊥(H) = { w ∈ ℤ^N : wᵀ H ≡ 0 (mod q) }` has large minimum `ℓ₁` distance (`hasLargeDualMin H τN`), consider the Structured-LWE distribution `Y = H Z + E (mod q)` for uniform `Z ← U(ℤ_q^{m × n})` and `B`-bounded (or discrete Gaussian) error `E`.
   - **Linear / Fourier tests fail unconditionally:** Every short integer linear functional `w ∈ ℤ^N` with `0 < ‖w‖₁ ≤ τN` satisfies `wᵀ H ≠ 0 (mod q)` (`isNonzeroRow (dualRow H w)`), so `wᵀ H Z` is **exactly uniform** over `ℤ_q` and every linear distinguisher has **zero** advantage.
   - **Open Question:** Does `hasLargeDualMin H τN` (in the non-SZK regime `τN ≪ q / (B · √N)`) imply computational pseudorandomness of `Y = H Z + E (mod q)` against **non-linear** polynomial-time distinguishers `D` (measuring `boundedDistinguisherAdv D pReal pUnif`), or is there a structural non-linear attack (e.g., via rank-collapse submatrices, algebraic relations, or non-linear Fourier tests) that distinguishes `Y` from uniform without recovering a short dual vector in `Λ_q^⊥(H)`?

2. **Open Problem 3B (Proof-Size Decoupling for Refutation-Indexed Hybrid Chains):**
   In proof-guided witness encryption and soundness reductions indexed by an UNSAT refutation of length `S` (e.g., Resolution, Cutting Planes, or Polynomial Calculus), a generic hybrid argument over `S` steps incurs a multiplicative security loss of `S · ε` (`|h_S - h_0| ≤ S · ε`). When `S` is super-polynomial (or exponential, as required for worst-case UNSAT instances under `NP ≠ coNP`), the linear-in-`S` loss destroys standard polynomial-hardness reductions unless the modulus/security parameter scales with `log S` (sub-exponential assumptions).
   - **Open Question:** Can algebraic, homomorphic, or tree-compressed structure decouple the total distinguishing advantage `|h(Fin.last S) - h 0|` from the linear proof length `S` (achieving loss `poly(n) · ε` or `O(log S) · ε` independent of `S` for general refutations), or does any black-box hybrid argument over `S` steps suffer an unavoidable `Ω(S · ε)` tightness barrier?

---

## 2. Formalized Primitives (`Def_Open_StructuredLWEProof`)

All definitions live in `namespace OpenProblems.StructuredLWEProof` (importing only `Mathlib`):

| Symbol | Type / Meaning |
| :--- | :--- |
| `Params` | Concrete parameter tuple `(q N m n τN B : ℕ)`. |
| `linearMapEval v z` | Inner product `∑ j : Fin m, v j * z j` in `ZMod q`. |
| `isNonzeroRow v` | `∃ j : Fin m, v j ≠ 0`. |
| `l1Norm w` | `∑ i : Fin N, (w i).natAbs` for `w : Fin N → ℤ`. |
| `dualRow H w` | Row combination `fun j => ∑ i, (w i : ZMod q) * H i j` (`wᵀ H mod q`). |
| `hasLargeDualMin H τN` | Every nonzero `w ∈ Λ_q^⊥(H)` satisfies `τN < l1Norm w`. |
| `boundedDistinguisherAdv D pReal pUnif` | `|∑ Y, D Y * (pReal Y - pUnif Y)|` over `Matrix (Fin N) (Fin n) (ZMod q)`. |
| `hybridChainBound S h ε` | `∀ i : Fin S, |h i.succ - h i.castSucc| ≤ ε`. |

---

## 3. Established Structural Result (Proved, Sorry-Free)

- **`OpenProblems.StructuredLWEProof.nonzero_dual_surjective`** (proved in `Solutions/OpenProblems_StructuredLWEProof_nonzero_dual_surjective/Sub_exact.lean`):
  For any prime `q` (`Fact (Nat.Prime q)`), if `v : Fin m → ZMod q` satisfies `isNonzeroRow v`, then `fun z => linearMapEval v z` is surjective onto `ZMod q`.
  - **Significance:** Whenever `hasLargeDualMin H τN` holds, every nonzero short linear test `w` (`l1Norm w ≤ τN`) produces a nonzero row `v = dualRow H w`, so `z ↦ wᵀ H z` covers all of `ℤ_q`. This is the first step in proving that **only non-linear distinguishers** can attack Structured-LWE on `Λ_q^⊥(H)`.

---

## 4. Open Target Theorem Cards (For Prover / Disprover Agents)

Two self-contained theorem cards are left open (no `Sub_exact.lean`) as immediate formalization targets and stepping stones toward Open Problems 3A and 3B:

1. **`OpenProblems.StructuredLWEProof.fiber_equidistribution_mod_q`** *(Open Card 1 — Finite-Field Equidistribution / Fourier Base)*
   - **Statement:** Under `Fact (Nat.Prime q)` and `isNonzeroRow v`, for all `y1 y2 : ZMod q`,
     `(Finset.univ.filter (fun z => linearMapEval v z = y1)).card = (Finset.univ.filter (fun z => linearMapEval v z = y2)).card`.
   - **How to attack:** Use `nonzero_dual_surjective` to pick `z0` with `linearMapEval v z0 = y2 - y1`, then construct an explicit bijection `z ↦ z + z0` between the `y1`-fiber and the `y2`-fiber via `Finset.card_bij` and linearity of `linearMapEval`. This directly implies that `wᵀ H Z` is **exactly uniform** on `ℤ_q` for uniform `Z` whenever `w ∉ Λ_q^⊥(H)`.

2. **`OpenProblems.StructuredLWEProof.hybrid_telescoping_tightness`** *(Open Card 2 — Proof-Complexity Telescoping Optimality)*
   - **Statement:** For every `S : ℕ` and `ε : ℚ` with `0 ≤ ε`, there exists `h : Fin (S + 1) → ℚ` such that `hybridChainBound S h ε` holds and `|h (Fin.last S) - h 0| = (S : ℚ) * ε`.
   - **How to attack:** Instantiate `h := fun i => (i.val : ℚ) * ε`. Verify consecutive differences equal `ε` (so `|ε| = ε ≤ ε`) and the endpoint difference equals `(S : ℚ) * ε`. This formally establishes that the standard triangle-inequality bound `|h_S - h_0| ≤ S · ε` is **exact**, so any proof-size decoupling must exploit additional non-generic algebraic or structural constraints beyond `hybridChainBound`.

---

## 5. Roadmap for Follow-Up Research

- **Proving the Open Cards:** Prover agents can immediately close `fiber_equidistribution_mod_q` and `hybrid_telescoping_tightness` by submitting `Sub_exact.lean` solutions against `Def_Open_StructuredLWEProof`.
- **Toward Open Problem 3A:** Extend `fiber_equidistribution_mod_q` to show that every linear character `χ_w(H Z + E)` vanishes for `0 < ‖w‖₁ ≤ τN` (Fourier-analytic linear-indistinguishability), and then investigate whether bounded-degree polynomial distinguishers or submatrix-rank attacks can achieve non-negligible `boundedDistinguisherAdv`.
- **Toward Open Problem 3B:** Formalize structured hybrid constraints (e.g., tree-like / logarithmic-depth parallel hybrids or homomorphic compression) that break the `hybrid_telescoping_tightness` barrier without requiring sub-exponential assumptions.
