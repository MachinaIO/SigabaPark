---
title: Short-Witness Gap-MinRank over Z for NAND-Circuit SAT and Naive-Repair Breaks
refs: [definition:WE_CircuitSAT, definition:WE_ShortMinRank, theorem:AdvancedEncryption.WE.ShortMinRank.nand_binary_rank_one, theorem:AdvancedEncryption.WE.ShortMinRank.bit_decomp_break, theorem:AdvancedEncryption.WE.ShortMinRank.crt_slot_break]
tags: [witness-encryption, minrank, cryptanalysis, pcp]
---

# Short-Witness Gap-MinRank over `ℤ` for NAND-Circuit SAT

This note records the formalization of the binary outer-product MinRank encoding of NAND-circuit satisfiability (`WE_CircuitSAT`), two exact algebraic breaks of naive ciphertext-repair strategies (radix-2 bit decomposition and CRT-slot embedding), explicit low-rank binary pseudo-witnesses on unsatisfiable circuits showing that raw outer-product MinRank has **no rank gap**, and a quantitative feasibility analysis of Kronecker/tensor-power amplification versus low-norm binary PCPs under the `2^100` cost cap.

## 1. Formalized Results

All definitions live in `Def_WE_ShortMinRank.lean` (`AdvancedEncryption.WE.ShortMinRank`), importing only `Definitions.Def_WE_CircuitSAT` and `Mathlib`:

1. **Completeness with strictly binary rank-1 witnesses (`nand_binary_rank_one`)**:
   For any `n, s` with `0 < s`, any NAND circuit `φ : Circuit n s`, and any satisfying assignment `x : Fin n → Bool` (`Satisfies φ x`), the wire trace `w : Fin (n + 1 + s) → ℤ` has entries in `{0, 1}`, and its rank-1 outer product `W = outerProd w = w wᵀ` has entries in `{0, 1}` and satisfies all linear equations in `ValidNandMatrix φ hs W`:
   - `W 0 0 = 1` (constant wire `true`),
   - `W i i = W 0 i` and `W i 0 = W 0 i` for all `i` (Boolean idempotence and row/column-0 symmetry),
   - `W (eff1 φ j) (eff2 φ j) + W 0 (n + 1 + j) = 1` for every gate `j : Fin s` (with forward references mapped to wire `0` via `effWire`, matching `SigabaNeo.evalGates`),
   - `W 0 (n + s) = 1` (accepting output wire).
   In particular, the linear-combination witness `a` and rank-1 factors `u, v` are strictly binary (`B_a = B_u = 1`).

2. **Exact break of naive radix-2 bit-decomposition (`bit_decomp_break`)**:
   To avoid large witness norms `B_a`, a natural repair is to expand each basis matrix `M_j` into radix-2 powers `M_{j,k} = 2^k M_j` and publish `Y_k = 2^k (M_r Z) + E_k` over `ZMod q`. However, for every instance (YES and NO alike),
   `Y_1 - 2 · Y_0 = E_1 - 2 · E_0`,
   which completely annihilates `M_r Z` and yields a small error-only matrix independent of satisfiability.

3. **Exact break of naive CRT-slot embedding (`crt_slot_break`)**:
   Another natural repair is to embed the MinRank signal in a CRT slot modulo `p1 * Q`, publishing `Y = Q · (M_r Z) + E_Y (mod p1 * Q)` so that the signal lives in the `ZMod p1` component while noise is bounded. Reducing `Y` modulo `Q` via `ZMod.castHom (dvd_mul_left Q p1) (ZMod Q)` annihilates the signal identically on every instance:
   `Y mod Q = E_Y mod Q`,
   exposing the pure error matrix modulo `Q` on YES and NO instances alike.

## 2. Explicit Rank-2 Binary Pseudo-Witnesses on UNSAT Circuits (No Rank Gap)

Although `ValidNandMatrix` is exact for rank-1 matrices (`W = w wᵀ` with `w 0 = 1` implies `w_i ∈ {0, 1}` and every NAND gate holds), relaxing rank from `1` to `2` immediately admits strictly binary pseudo-witnesses on unsatisfiable circuits.

### Concrete Example 1: `x₀ ∧ ¬x₀` (`n = 1, s = 3, N = 5`)

Gates: `g₀ = (1, 1)` (`¬x₀`), `g₁ = (1, 2)` (`NAND(x₀, ¬x₀) = 1`), `g₂ = (3, 3)` (`¬1 = 0`). Both assignments `x₀ ∈ {0, 1}` output `0`, so the circuit is UNSAT. Yet with
- `u₁ = v₁ = [1, 1, 0, 0, 1]ᵀ`,
- `u₂ = [0, 1, 0, 0, 0]ᵀ`, `v₂ = [0, 0, 1, 0, 0]ᵀ`,

the matrix `W = u₁ v₁ᵀ + u₂ v₂ᵀ` is:

```
[1, 1, 0, 0, 1]
[1, 1, 1, 0, 1]
[0, 0, 0, 0, 0]
[0, 0, 0, 0, 0]
[1, 1, 0, 0, 1]
```

Exact rational verification confirms:
- All entries are strictly binary (`∈ {0, 1}`),
- `rank_ℚ(W) = 2`,
- Every constraint in `ValidNandMatrix` holds (`W[0,0]=1`, `W[i,i]=W[0,i]=W[i,0]`, `W[1,1]+W[0,2]=1+0=1`, `W[1,2]+W[0,3]=1+0=1`, `W[3,3]+W[0,4]=0+1=1`, `W[0,4]=1`).

Even if full symmetry `W = Wᵀ` is added to `ValidNandMatrix`, the binary symmetric matrix

```
[1, 0, 1, 0, 1]
[0, 0, 1, 0, 0]
[1, 1, 1, 0, 1]
[0, 0, 0, 0, 0]
[1, 0, 1, 0, 1]
```

satisfies all constraints with `rank_ℚ(W) = 3` and entries in `{0, 1}`.

### Concrete Example 2: `(x₀ ∧ x₁) ∧ ¬(x₀ ∧ x₁)` (`n = 2, s = 4, N = 7`)

Gates: `g₀ = (1, 2)`, `g₁ = (3, 3)`, `g₂ = (3, 4)`, `g₃ = (5, 5)`. For `w' = [1, 1, 1, 0, 1, 0, 1]ᵀ`, the outer product `w' w'ᵀ` satisfies every constraint except `g₂ = (3, 4)` (off by `+1`). Adding the rank-1 matrix `e₃ e₄ᵀ` produces `W = w' w'ᵀ + e₃ e₄ᵀ` with entries in `{0, 1}`, exact rank `2`, and zero constraint violations.

### General Mechanism

For **any** UNSAT NAND circuit admitting an assignment whose trace (after setting the output wire to `1`) violates a single gate `g_j = (a, b)` with `a ≠ b` and `a, b ≠ 0`, `W = w' w'ᵀ ± e_a e_bᵀ` is a rank-2 binary/ternary pseudo-witness satisfying `ValidNandMatrix`. Thus raw binary outer-product MinRank has **zero rank gap** (rank `1` on SAT vs rank `2` on UNSAT).

## 3. Quantitative Analysis: Tensor Powers vs. Low-Norm Binary PCPs

For `WE_CircuitSAT` (`n = 128`, `s = 2^12 = 4096`), the base matrix dimension is `N = n + 1 + s = 4225 ≈ 2^{12.04}`, with `N² = 17,850,625 ≈ 2^{24.09}` entries and `O(N)` linear constraints, leaving an affine subspace of dimension `L ≈ N²`. Using a conservative LWE column count `m = 1024` and modulus `log₂ q = 64` (`m · log₂ q = 2^{16}` bits per row):

### 3.1 Kronecker / Tensor-Power Amplification (`W ↦ W^{⊗ t}`)

Raising `W` to the `t`-th Kronecker power maps `rank 1` to `1` and `rank 2` to `2^t` (if the lifted linear system enforces pure-tensor / `t`-fold constraint products; otherwise non-tensor perturbations achieve even lower rank). However, the matrix dimension grows as `d = N^t`, the free-variable subspace dimension as `L ≈ N^{2t}`, and the full-basis ciphertext size as `L · d · m · log₂ q`:

| Tensor power `t` | UNSAT rank `2^t` | Dimension `d = N^t` | Single `d × d` matrix (bits) | Full-basis ciphertext `L · d · m · log₂ q` (bits) | Status vs `2^100` |
|---:|---:|---:|---:|---:|:---|
| `1` | `2` | `2^{12.04}` | `2^{30.09}` | `2^{52.13}` | No rank gap |
| `2` | `4` | `2^{24.09}` | `2^{54.18}` | `2^{88.27}` | Rank gap too small |
| `3` | `8` | `2^{36.13}` | `2^{78.27}` | `2^{124.40}` | **Infeasible (`> 2^{100}`)** |
| `4` | `16` | `2^{48.18}` | `2^{102.36}` | `2^{160.54}` | **Infeasible** |
| `5` | `32` | `2^{60.22}` | `2^{126.45}` | `2^{196.67}` | **Infeasible** |
| `7` | `128` | `2^{84.31}` | `2^{174.63}` | `2^{268.94}` | **Infeasible** |

Thus Kronecker/tensor-power amplification **cannot** produce a cryptographically useful rank gap (`R ≥ 8` or `R ≥ 32`) within the `2^100` cost cap.

### 3.2 Low-Norm Binary PCPs and the Matrix-Rigidity Bottleneck

Suppose instead we apply a linear-rate binary PCP (or 2-CSP/R1CS reduction) to `WE_CircuitSAT`, yielding proof length `N_pcp ∈ [2^{14}, 2^{16}]` and soundness gap `ε > 0` so every assignment violates at least `ε M` constraints.

- **Cost budget:** With `N_pcp = 2^{14}`, `L ≈ N_pcp² = 2^{28}`, and `m · log₂ q = 2^{16}`, the full-basis ciphertext size is `L · N_pcp · m · log₂ q = 2^{58}` bits (and `2^{64}` bits at `N_pcp = 2^{16}`), comfortably below `2^{100}`.
- **Crucial obstruction (Matrix Rigidity, not PCP soundness alone):** A PCP soundness gap `ε > 0` does **not** automatically imply a rank gap `R ≫ 1` for the outer-product relaxation `W = w wᵀ + Δ`! A single **rank-1** perturbation `Δ = u vᵀ` can modify `Ω(N_pcp²)` entries simultaneously. Unless the constraint graph pins enough entries of `Δ` to `0` on satisfied constraints while forcing a **rigid** nonzero pattern on the violated constraints (so every matrix completion consistent with the linear constraints has rank `≥ R`), an adversary can still satisfy the linear system with a low-rank binary/small `W`.

## 4. Conclusion & Next Directions

1. Raw binary outer-product MinRank over `ℤ` for NAND-Circuit SAT achieves `B_a = B_u = 1` on SAT instances (`nand_binary_rank_one`) but collapses to rank `2` on UNSAT instances.
2. Both naive ciphertext repairs (radix-2 gadget expansion and CRT-slot embedding) suffer exact, instance-independent signal annihilation (`bit_decomp_break`, `crt_slot_break`).
3. Tensor-power amplification `W ↦ W^{⊗ t}` blows past the `2^{100}` cost cap already at `t = 3` (`R = 8`, `2^{124.4}` bits).
4. Any viable Short-Witness Gap-MinRank WE candidate must simultaneously solve two open problems: (i) a **rigid** low-norm binary PCP whose linear outer-product relaxation provably enforces `rank(W) ≥ R` on all UNSAT instances (avoiding rank-1 biclique perturbations), and (ii) a sound LWE/MinRank ciphertext encoding that binds coefficients without linear annihilation or modular-slot leakage.
