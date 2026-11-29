---
title: Quantum Coset-State Witness Encryption (Coladangelo–Liu–Liu–Zhandry) and the Barhoush–Morimae–Movassagh (arXiv:2608.25195) Falsifiable-Assumption Boundary
refs: [definition:WE_QuantumCoset, theorem:AdvancedEncryption.WE.QuantumCoset.coset_orthogonal_distinct_shifts, solution:AdvancedEncryption_WE_QuantumCoset_coset_orthogonal_distinct_shifts/Sub_exact, theorem:AdvancedEncryption.WE.QuantumCoset.quantum_indistinguishable_no_povm_dec, solution:AdvancedEncryption_WE_QuantumCoset_quantum_indistinguishable_no_povm_dec/Sub_exact]
tags: [quantum, witness-encryption, coset-states, povm, falsifiable-assumptions, post-quantum]
---

# Quantum Coset-State Witness Encryption and the Falsifiable-Assumption Boundary

## 1. Quantum Coset-State Primitives (Coladangelo–Liu–Liu–Zhandry)

Given a subspace $A \le \mathbb{F}_2^n$ of dimension $\dim(A) = k$ and primal/dual shifts $s, s' \in \mathbb{F}_2^n$, a **quantum coset state** (Coladangelo–Liu–Liu–Zhandry, *Hidden Cosets and Applications to Unclonable Cryptography*) is the uniform superposition over the affine coset $A + s$ with dual phase $s'$:
$$|A_{s, s'}\rangle = \frac{1}{\sqrt{|A|}} \sum_{a \in A} (-1)^{\langle a, s' \rangle} |a + s\rangle.$$
Setting $s' = 0$ yields the computational-basis coset state $|A + s\rangle = \frac{1}{\sqrt{|A|}} \sum_{x \in A + s} |x\rangle$. Under the $n$-qubit Hadamard transform $H^{\otimes n}$, $|A + s\rangle$ transforms exactly into the dual coset state over $A^\perp = \{y \in \mathbb{F}_2^n \mid \forall a \in A,\; \langle a, y \rangle = 0\}$:
$$H^{\otimes n} |A + s\rangle = \frac{1}{\sqrt{|A^\perp|}} \sum_{y \in A^\perp} (-1)^{\langle s, y \rangle} |y\rangle.$$

Because $|A + s\rangle$ supports simultaneous projective testing in both the computational basis (membership in $A + s$) and the Hadamard basis (membership in $A^\perp + s'$), coset states provide a **noise-free quantum projective testing** mechanism: overlaps between distinct cosets vanish identically ($|\langle A + s_1 | A + s_2 \rangle| \in \{0, 1\}$), in sharp contrast to classical lattice depth-1 encodings where noisy products $(u + e_L)(v + e_R)$ accumulate cross-term noise.

## 2. Formalized Definitions and Proved Lean 4 Theorems

We formalized exact finite-dimensional coset-state and POVM primitives in `definition:WE_QuantumCoset` (`AdvancedEncryption.WE.QuantumCoset`) over `(Fin n → ZMod 2)` and `ℚ`, including `Params (n dimA : ℕ)`, `StateVec`, `innerProd`, `inCoset`, `cosetIndicator`, `l1DensityDist`, and `povmExpect`. We proved two sorry-free theorems:

1. **Exact Orthogonality of Distinct Coset States** (`theorem:AdvancedEncryption.WE.QuantumCoset.coset_orthogonal_distinct_shifts`, proved in `solution:AdvancedEncryption_WE_QuantumCoset_coset_orthogonal_distinct_shifts/Sub_exact`):
   For any $n \in \mathbb{N}$, subspace $A \le \mathbb{F}_2^n$, and shifts $s_1, s_2 \in \mathbb{F}_2^n$ with $s_1 - s_2 \notin A$,
   $$\mathrm{innerProd}(\mathrm{cosetIndicator}(A, s_1), \mathrm{cosetIndicator}(A, s_2)) = 0.$$
   Pointwise, if both $x - s_1 \in A$ and $x - s_2 \in A$, then $(x - s_2) - (x - s_1) = s_1 - s_2 \in A$, contradicting $s_1 - s_2 \notin A$. Thus every basis term in the inner product is identically zero.
2. **POVM Indistinguishability Bound** (`theorem:AdvancedEncryption.WE.QuantumCoset.quantum_indistinguishable_no_povm_dec`, proved in `solution:AdvancedEncryption_WE_QuantumCoset_quantum_indistinguishable_no_povm_dec/Sub_exact`):
   For any finite domain $D$, measurement operator $M : D \to \mathbb{Q}$ satisfying $0 \le M(x) \le 1$, and density profiles $\rho_0, \rho_1 : D \to \mathbb{Q}$ with $\mathrm{l1DensityDist}(\rho_0, \rho_1) \le \varepsilon$,
   $$|\mathrm{povmExpect}(M, \rho_0) - \mathrm{povmExpect}(M, \rho_1)| \le \varepsilon.$$
   This formalizes the information-theoretic security wall: if ciphertexts encrypting $m_0$ and $m_1$ for a false (`UNSAT`) instance induce states within $L_1$/trace distance $\varepsilon$, no quantum POVM decryption procedure can distinguish them with advantage exceeding $\varepsilon$.

## 3. Numerical Verification (`/tmp/quantum_coset_exp.py`)

We ran an exhaustive exact verification over $\mathbb{F}_2^8$ ($n = 8$, $|\mathbb{F}_2^8| = 256$) using a non-trivial 4-dimensional subspace $A \le \mathbb{F}_2^8$ ($|A| = |A^\perp| = 16$, $16$ distinct cosets):

| Check | Scope | Result | Max Numerical Error |
| :--- | :--- | :--- | :--- |
| Same-coset overlap ($s_1 - s_2 \in A$) | 4,096 pairs | $\|\langle A + s_1 \mid A + s_2 \rangle\| = 1$ | `0.000e+00` |
| Distinct-coset overlap ($s_1 - s_2 \notin A$) | 61,440 pairs | $\|\langle A + s_1 \mid A + s_2 \rangle\| = 0$ | `0.000e+00` |
| Hadamard duality $H^{\otimes 8} \lvert A + s \rangle$ | All 256 shifts $s \in \mathbb{F}_2^8$ | Exact match to $\frac{1}{4} \sum_{y \in A^\perp} (-1)^{\langle s, y \rangle} \lvert y \rangle$ | `0.000e+00` ($L_\infty$ and $L_2$) |
| POVM bound $\|\langle M, \rho_0 - \rho_1 \rangle\| \le \|\rho_0 - \rho_1\|_1$ | 1,000 random trials + optimal POVM | Max random ratio `0.089050`; optimal ratio `0.500000` | `0.000e+00` (exact) |

## 4. The 128-Input, 4096-Gate NAND Circuit & Barhoush–Morimae–Movassagh (`arXiv:2608.25195`) Boundary

While quantum coset states eliminate algebraic noise in projective testing ($|\langle A + s | A + s' \rangle| \in \{0, 1\}$), instantiating full Witness Encryption for `WE_CircuitSAT_Capped` ($128$ witness inputs, $4096$ NAND gates, $\lambda = 128$, cost $\le 2^{100}$) exposes a fundamental cryptographic barrier:

1. **Resource & Gate-Binding Bottleneck:** At $\lambda = 128$, a single coset state uses $n = 2\lambda = 256$ qubits with $\dim(A) = 128$ ($|A| = 2^{128}$); encoding 128 input wires already requires $128$ coset states ($32{,}768$ qubits). More fundamentally, projective testing alone only checks membership in $A + s$ or $A^\perp + s'$. Binding those projections to enforce all $4096$ NAND gate constraints of a Circuit-SAT instance—so that decryption succeeds iff $C(w) = 1$ without leaking $A, s, s'$ on `UNSAT` instances—requires publishing **obfuscated membership-checking programs** $P_{A+s}, P_{A^\perp + s'}$ (i.e., classical iO or quantum null-iO / `null-qiO`).
2. **Falsifiable-Assumption Separation (`arXiv:2608.25195`, Aug 2026):** Barhoush, Morimae, and Movassagh establish a black-box separation between quantum witness encryption (and closely related primitives such as `null-qiO` and obfuscated coset-membership programs) and **falsifiable assumptions** (even quantum falsifiable assumptions). Consequently, moving from classical encodings to quantum coset states removes lattice noise blowup, but does *not* bypass the falsifiable-assumption boundary: any construction of quantum coset-state WE for arbitrary 4096-gate NP circuits must rely on non-falsifiable / extractable assumptions (such as iO, `null-qiO`, or ideal obfuscation oracles for $P_{A+s}$).
