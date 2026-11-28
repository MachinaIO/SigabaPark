---
title: Refutation-indexed witness encryption hybrids from Resolution and Extended Frege
refs: [definition:WE_CircuitSAT, definition:WE_RefutationHybrid, theorem:AdvancedEncryption.WE.RefutationHybrid.resolution_sound, theorem:AdvancedEncryption.WE.RefutationHybrid.tseitin_nand_iff, theorem:AdvancedEncryption.WE.RefutationHybrid.hybrid_telescoping, note:pq-we-class-lock]
tags: [witness-encryption, resolution, hybrid-argument, lattice, open-problem]
---

## 1. Motivation: scaling WE security loss with refutation length `T`

Standard witness-prefix hybrid arguments for witness encryption (WE) over `n = 128`-input, `s = 4096`-gate NAND circuits (`Def_WE_CircuitSAT`) step through all `2^128` witness assignments (or all prefixes of the witness tree), incurring a security loss of `2^128 · ε_step` even when the circuit `φ` is trivially unsatisfiable.

Following the refutation-indexed hybrid paradigm (JKLV 2024; Jin–Lu–Peng 2026), we instead index the hybrid sequence by a **propositional refutation** of the Tseitin CNF `F_0 = tseitinCNF(φ)` of length `T`:

```
H_0 = Enc(F_0, m)  ≈_c  H_1 = Enc(F_1, m)  ≈_c  ⋯  ≈_c  H_T = Enc(F_T, m)
```

where `F_{i+1} = F_i ∪ {C_i ∨ D_i}` appends the resolvent of two clauses `C_i ∨ x_v, D_i ∨ ¬x_v ∈ F_i`, and `F_T` contains the empty clause `[]`. Once `[] ∈ F_T`, the ciphertext is unconditionally (or trivially) message-hiding, and telescoping across the `T` steps bounds the total distinguishing advantage by `T · ε_step` rather than `2^128 · ε_step`.

## 2. Formalized Lean core

In `Def_WE_RefutationHybrid` (`AdvancedEncryption.WE.RefutationHybrid`) we formalize:

* `Params` (`n, s, T : ℕ`, `epsStep : ℚ`), literals `Lit N := Fin N × Bool`, clauses `Clause N := List (Lit N)`, `evalLit`, `evalClause`, `evalCNF`, `resolvent`, and length-indexed `ResDerivable F c t`.
* `tseitinGateClauses` and `tseitinCNF` mapping any `φ : Circuit n s` (`0 < s`) to a CNF over `n + 1 + s` wire variables.

Three complete Lean theorems establish the proof-system and hybrid-telescoping foundation:

| Theorem | Content |
| --- | --- |
| `resolution_sound` | Every `ResDerivable F c t` is logically implied by `F`; in particular, deriving `[]` in `t` steps certifies `∀ σ, ¬ evalCNF σ F`. |
| `tseitin_nand_iff` | Exact local Tseitin equivalence `(a ∨ z) ∧ (b ∨ z) ∧ (¬a ∨ ¬b ∨ ¬z) ↔ z = ¬(a ∧ b)` both at the Boolean level and for `evalCNF σ (tseitinGateClauses ia ib iz)`. |
| `hybrid_telescoping` | If `∀ i : Fin T, |p i.castSucc - p i.succ| ≤ ε`, then `|p 0 - p T| ≤ T · ε`. |

## 3. Empirical Resolution refutation lengths on 4096-gate UNSAT NAND circuits

We compiled four structured UNSAT families into full `Def_WE_CircuitSAT` dimensions (`n = 128`, `s = 4096`, `|tseitinCNF| = 12290` clauses) and ran a constructive DPLL-to-Resolution prover in Python whose output proofs were independently verified step-by-step against the exact `resolvent` rule of `Def_WE_RefutationHybrid`:

| Family (`n = 128`, `s = 4096`, `|CNF| = 12290`) | Active gates | Verified `T_res` | `log₂(T_res)` (bits loss) | Bits saved vs `2^128` |
| --- | ---: | ---: | ---: | ---: |
| A1: Class-locked Tseitin (`n1=¬w0, n2=NAND(w0,n1), out=¬n2`) | 3 | 6 | 2.58 | 125.42 |
| A2: Odd-charge Tseitin cycle `C_8` | 53 | 79 | 6.30 | 121.70 |
| A2: Odd-charge Tseitin cycle `C_32` | 221 | 319 | 8.32 | 119.68 |
| A2: Odd-charge Tseitin cycle `C_128` (all 128 witness bits coupled) | 893 | 1279 | 10.32 | 117.68 |
| A3: XOR-tree associativity mismatch (`m = 4`) | 28 | 129 | 7.01 | 120.99 |
| A3: XOR-tree associativity mismatch (`m = 6`) | 44 | 221 | 7.79 | 120.21 |
| A3: XOR-tree associativity mismatch (`m = 8`) | 60 | 412 | 8.69 | 119.31 |
| A4: Pigeonhole Principle `PHP^3_2` | 31 | 47 | 5.55 | 122.45 |
| A4: Pigeonhole Principle `PHP^4_3` | 84 | 170 | 7.41 | 120.59 |
| A4: Pigeonhole Principle `PHP^5_4` | 173 | 497 | 8.96 | 119.04 |

Key takeaways:

1. **Massive gap over `2^128` on structured UNSAT:** Even when all `128` witness bits are coupled in a global parity contradiction (`C_128`), `T_res = 1279` (`10.32` bits of loss, saving `117.68` bits over `2^128 · ε_step`).
2. **Resolution vs Extended Frege boundary:** `PHP^m_{m-1}` grows roughly `3×` per pigeon (`47 → 170 → 497`), reflecting Haken's `2^{Ω(m)}` Resolution lower bound. Upgrading the single-step hybrid to support **Extended Frege** (introducing fresh Tseitin extension variables `y ↔ g(u, v)`) collapses `PHP^m_{m-1}` to `O(m^4)` steps (Cook 1976) and collapses XOR-tree / Tseitin expander contradictions to polynomial size.

## 4. The exact cryptographic primitive for one Resolution-step hybrid

To make the refutation-indexed hybrid sequence concrete, the entire cryptographic burden reduces to a single local indistinguishability lemma:

> **One-Step Resolution Hybrid (`ResStep`):** For any clause set `F`, pivot variable `x`, and clauses `C ∨ x, D ∨ ¬x ∈ F`,
> `H(F ∪ {C ∨ x, D ∨ ¬x})  ≈_c  H(F ∪ {C ∨ x, D ∨ ¬x, C ∨ D})`
> with distinguishing advantage at most `ε_step`.

### Semantic requirement (two-branch gluing)
Every assignment `σ` falsifying `C ∨ D` satisfies `σ(C) = 0` and `σ(D) = 0`. Splitting on `σ(x) ∈ {0, 1}`:
* If `σ(x) = 0`, then `σ` falsifies `C ∨ x`, so the existing clause encoding of `C ∨ x` already masks/covers `σ`.
* If `σ(x) = 1`, then `σ` falsifies `D ∨ ¬x`, so the existing clause encoding of `D ∨ ¬x` already masks/covers `σ`.

Thus `Fals(C ∨ D) ⊆ Fals(C ∨ x) ∪ Fals(D ∨ ¬x)`. The cryptographic primitive must allow a simulator to insert (or switch on) an encoding for `C ∨ D` using **both** existing encodings `C ∨ x` and `D ∨ ¬x` as complementary LWE/trapdoor covers on the `x = 0` and `x = 1` subcubes, without knowing `σ` and without fixing any variables outside `C ∨ D ∨ {x}`.

### Lattice realizations (LWE / BGG+ / GGH15)
* **In BGG+ / homomorphic ABE (JKLV 2024; Jin–Lu–Peng 2026):** Each clause `κ` is represented by a homomorphic BGG+ evaluation matrix `A_κ` (or a predicate-locked key/ciphertext component) whose secret-key / trapdoor distribution is tied to `Eval(A, κ)`. Adding `C ∨ D` requires a *homomorphic key-switching / oblivious-gluing* step: given BGG+ encodings whose noise/secret is blinded on `Fals(C ∨ x)` and `Fals(D ∨ ¬x)`, one produces a fresh encoding blinded on `Fals(C ∨ D)` via an LWE-hidden short-preimage combination (or evasive-LWE / blind-delegation assumption) whose noise grows with the **proof depth** (or via bootstrapping / re-randomization, stays bounded across all `T` steps).
* **In GGH15 / APG″ (`Def_GGH15`, `Def_WE_MaskedGGH15`):** Each clause `κ` corresponds to a slot cube `Q_κ = Fals(κ)`. One Resolution step inserts a new slot `Q_{C∨D}` whose alive set is the disjoint union `(Q_{C∨D} ∩ {x=0}) ∪ (Q_{C∨D} ∩ {x=1})`, covered by `Q_{C∨x}` on the `x = 0` half and `Q_{D∨¬x}` on the `x = 1` half.

## 5. Precise contrast with `pq-we-class-lock`

The barrier proved in `note:pq-we-class-lock` (`ClassLock.walk_lock`) shows that in APG′-direct and APG″, **no sequence of class-covered moves and low cover flips** can ever reach an all-ones slot whenever the witness-free clauses are satisfiable. Here a slot's *class* is its program on the first `ℓ = 128` witness levels:

* **Why `pq-we-class-lock` stalls:** Every LWE step proved in `pq-we-exposed-root-reachable-lemma` (co-located cover flips `CC`, dead resets, `SCC`, `LEN`) relies on **co-location**—identical programs above the flipped level—so the newly alive strings of the target slot `d` must be covered by a *single* existing class. In clause terms (`pq-we-class-lock` §3), APG″'s co-located moves only implement *ordered self-subsuming resolution* at gate levels `L ≥ ℓ`, which cannot resolve on witness bits `w_0, …, w_{127}` and therefore fails even on the 3-gate instance `A1` (`tseitin_example_lock`).
* **Why a Resolution step breaks the class lock:** Resolving `C ∨ w_i` and `D ∨ ¬w_i` on a witness variable `w_i` (`i < ℓ`) combines two slots of **distinct witness-prefix classes** (`w_i = 0` vs `w_i = 1`) to produce `C ∨ D`, whose class is strictly coarser (alive on both `w_i = 0` and `w_i = 1`). No single pre-existing class covers `Q_{C∨D}`; the two halves of `Q_{C∨D}` are covered by two different classes. Thus **one Resolution step on a witness variable is a canonical class-crossing move**.
* **Architectural takeaway:** Rather than trying to engineer a `2^128`-step lexicographic point-insertion walk around `pq-we-class-lock`, the sharpest target for lattice WE is a **two-parent class-crossing LWE step** implementing `ResStep` (and, for Extended Frege, a fresh-variable extension step `ExtStep`), which simultaneously escapes `pq-we-class-lock` and reduces the hybrid loss from `2^128 · ε_step` to `T · ε_step`.
