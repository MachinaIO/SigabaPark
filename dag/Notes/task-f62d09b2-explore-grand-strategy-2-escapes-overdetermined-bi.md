---
title: "Task summary: Explore Grand Strategy 2 Escapes: Overdetermined Bilinear Varieties (L > 2d/(r+1)), Characteristic-p Frobenius Zero-Tests, and Non-Commutative Group Rings"
tags: [research-summary]
refs: [definition:WE_JacobianEscapes, note:goal-e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b, theorem:AdvancedEncryption.WE.JacobianEscapes.frobenius_escape_impossibility, theorem:AdvancedEncryption.WE.JacobianEscapes.group_algebra_hom_bilinear, theorem:AdvancedEncryption.WE.JacobianEscapes.variety_ideal_distinguisher]
---

# Task summary: Explore Grand Strategy 2 Escapes: Overdetermined Bilinear Varieties (L > 2d/(r+1)), Characteristic-p Frobenius Zero-Tests, and Non-Commutative Group Rings

Task `f62d09b2-b5f4-404e-8f9d-a5f4a3a20c80` (design / expand), goal `e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b`, outcome `verified_partial`. Mathematical status comes from the records, not from this note.

# PR #325 Summary — Cryptanalytic Audit of Grand Strategy 2 Escapes

## Honest Verdict: ALL THREE ESCAPE HATCHES REFUTED (0 Survivors)

1. **Escape 2a-i (Characteristic-$p$ Frobenius Zero-Tests)**: **DEAD.**
   - Over $\mathbb{F}_p$ ($p = 2, 3, 5$), $f_w(C) = (\det(\sum w_j C_j))^p$ has formal gradient $\nabla f_w \equiv 0 \pmod p$, but $x^p = 0 \iff x = 0$ in any reduced ring (`IsReduced`).
   - Taking the Frobenius inverse $x \mapsto x^{p^{e-1}}$ recovers $g_w(C) = \det(\sum w_j C_j) = 0$ whose gradient lies in $\ker(J_\Phi(A, B)^T)$ (20/20 across all $(p, d, L)$ tested), recovering the exact witness $w$ (20/20 on $\mathbb{F}_3, \mathbb{F}_5$, and 15–20/20 single-sample on $\mathbb{F}_2$).

2. **Escape 2a-ii (Overdetermined Bilinear Varieties, $L > d$, $k = 2$)**: **DEAD BY THE CAUCHY–BINET DICHOTOMY.**
   - Although the 1-step Jacobian rank saturates at $4d - 1$ for both YES and NO at $L = d + 1$, the $\binom{L+1}{2}$ polarized $2 \times 2$ determinants $Q_{i,j}(C)$ factor through $\Lambda^2(\mathbb{F}_q^d) \otimes \Lambda^2(\mathbb{F}_q^d)$ of dimension $\binom{d}{2}^2$:
     - **Regime A ($\binom{L+1}{2} \le \binom{d}{2}^2$, e.g. $(4,5), (4,8), (5,7)$)**: Generic NO instances have $\dim I_2(V_N) = 0$, **but** every YES instance has $\det(\sum w_j C_j) \in I_2^{\mathrm{det}}(V_M)$ ($\dim = 1$), allowing polynomial-time $O(L^6)$ exact witness recovery (verified `EXACT` on $(4,5), (4,8), (5,7)$). Thus no hard MinRank-1 instances exist in this regime.
     - **Regime B ($\binom{L+1}{2} > \binom{d}{2}^2$, e.g. $(2,3), (3,4), (4,9), (5,14), (5,15)$, and the entire NP-hard regime $L = \Theta(d^2)$)**: Even generic **NO** instances satisfy $\dim I_2^{\mathrm{det}}(V_M) \ge \binom{L+1}{2} - \binom{d}{2}^2 \ge 1$ (exact match: $9$ for $(4,9)$, $5$ for $(5,14)$, $20$ for $(5,15)$). Any non-zero $P \in I_2(V_M)$ separates $V_M$ ($50/50$ zero) from $V_N$ ($48$–$50/50$ non-zero) in polynomial time.
   - Degree-3 ideals $I_3(V_M)$ at tight boundary $L = d + 1$ also separate $V_M$ vs $V_N$: $\dim I_3 = 60$ at $(2, 3)$ and $\dim I_3 = 16$ at $(3, 4)$ NO ($50/50$ vs $49/50$).

3. **Escape 2b (Non-Commutative Group Rings $\mathbb{F}_q[G]$, Semisimple & Modular $q \mid |G|$)**: **DEAD.**
   - Tested on $\mathbb{F}_{101}[S_3]$ (semisimple) and modular rings $\mathbb{F}_2[S_3]$, $\mathbb{F}_3[S_3]$, $\mathbb{F}_2[D_8]$ (confirmed non-trivial Jacobson radical via $(\sum g)^2 = 0 \pmod q$).
   - The left regular representation $L : \mathbb{F}_q[G] \to \mathbb{F}_q^{|G|\times|G|}$ is an exact $\mathbb{F}_q$-algebra homomorphism ($L(amb) = L(a)L(m)L(b)$) even when Maschke fails, so $\nabla f_w \in \ker(J_\Phi(a,b)^T)$ holds 10/10 across all four group rings.

## Files Created in Worktree (`/home/sora/.sigaba/worktrees/github.com__MachinaIO__SigabaPark/f62d09b2-b5f4-404e-8f9d-a5f4a3a20c80`)

- **Definition**:
  - `dag/Definitions/Def_WE_JacobianEscapes.lean` + `.json`
- **Theorems (`:= by sorry`)**:
  - `dag/Theorems/Thm_AdvancedEncryption_WE_JacobianEscapes_frobenius_escape_impossibility.lean` + `.json`
  - `dag/Theorems/Thm_AdvancedEncryption_WE_JacobianEscapes_group_algebra_hom_bilinear.lean` + `.json`
  - `dag/Theorems/Thm_AdvancedEncryption_WE_JacobianEscapes_variety_ideal_distinguisher.lean` + `.json`
- **Solutions (sorry-free `theorem solution`)**:
  - `dag/Solutions/AdvancedEncryption_WE_JacobianEscapes_frobenius_escape_impossibility/Sub_proof.lean` + `.json`
  - `dag/Solutions/AdvancedEncryption_WE_JacobianEscapes_group_algebra_hom_bilinear/Sub_proof.lean` + `.json`
  - `dag/Solutions/AdvancedEncryption_WE_JacobianEscapes_variety_ideal_distinguisher/Sub_proof.lean` + `.json`
- **Research Note**:
  - `dag/Notes/pq-we-jacobian-escapes-strategy2b.md`
- **Python Scripts**:
  - `/tmp/jacobian_escapes_audit.py`
  - `/tmp/verify_cauchy_binet.py`

```sigaba-summary-v1
{
 "schema": "sigaba.summary.v1",
 "task_id": "f62d09b2-b5f4-404e-8f9d-a5f4a3a20c80",
 "goal": "e30dec5ceb4bf12756c8bfa37ac656e9185a83c224ed8b452446988fc9d1832b",
 "outcome": "verified_partial",
 "pr": 325
}
```
