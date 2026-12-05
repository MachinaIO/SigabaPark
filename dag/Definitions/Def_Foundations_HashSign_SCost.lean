import Definitions.Def_Foundations_HashSign_SCostR

/-!
# Hash-and-sign (Theorem 13.1): the cost of the signature adversary `B_S`

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). With `X = cost s + cost hI`, `a = cost A` and
`Y = X + a`, every ingredient of `B_S = machBS … A` (`Def_Foundations_HashSign_SRed`) is
polynomial in `Y` with constants depending only on `λ`, `pS`, `pH` (through `Pk`, the lengths of the
parameter words, the largest message length and `Σ_{ℓ ∈ M'} (ℓ + 11)`):

* `N ≤ cN · Y`, the programs' primitive counts `≤ cP · Y`, the routines' states and clocks
  `≤ cC · Y²`, `≤ cT · Y²` (`Def_Foundations_HashSign_SCostR`);
* the outer inliner's factor `≤ factK 5 1 cO · Y^20` and the clock's factor `≤ factK 2 3 cI · Y^20`
  (`factor_gen`; `3^m ≤ 3^45 · Y^4` since `3^tapes ≤ cost`);
* `cost (submit …) ≤ (2 Nx + 39) · …`, `cost (outQuery …) ≤ (La + 29) · …`, `cost (fetch A) ≤
  111 · a`.

This file gives the constants and the linear bounds; the factors and the final bound
`cost B_S ≤ KS · Y^43 ≤ KS · 2^43 · X^43 · a^43` are in `Def_Foundations_HashSign_SCost2`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignS

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.SchnorrIDR NumberKit

section Cost

variable (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)

/-- The parameter constant. -/
noncomputable def Pk : ℕ :=
  (CRHash.paramsWord pH).length + (Signature.paramsWord (HashSign.params secBits pH)).length +
    (Signature.paramsWord pS).length + maxMsg pH + (pH.msgLens.toList.map (· + 11)).sum + 10

noncomputable def cN : ℕ := 5 * Pk secBits pS pH + 11
noncomputable def cP : ℕ := 50 * cN secBits pS pH + 5 * Pk secBits pS pH + 300
noncomputable def cC : ℕ := 2 * cN secBits pS pH + 103 + 180 * cP secBits pS pH
noncomputable def cT : ℕ :=
  10 * cN secBits pS pH + 60 +
    4 * (cP secBits pS pH * (2 * (20 * cN secBits pS pH + 20 + cP secBits pS pH) + 5))
noncomputable def cO : ℕ :=
  5 * cC secBits pS pH + 5 * cT secBits pS pH + 10 * cN secBits pS pH + 10 + 3 ^ 45 + 2
noncomputable def cLa : ℕ := 10 * cN secBits pS pH + 10
noncomputable def cNx : ℕ := 2 * Pk secBits pS pH + 4

variable (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1)

/-- The base of the bounds. -/
def Yc : ℕ := Signature.cost s + CRHash.cost hI + A.cost

theorem one_le_Yc : 1 ≤ Yc s hI A := by have := A.one_le_cost; unfold Yc; omega

theorem basics : Gt s ≤ Yc s hI A ∧ HashSign.sigCap s ≤ Yc s hI A ∧
    (hI.machine CRHash.Alg.hash).cost ≤ Yc s hI A ∧ (hI.machine CRHash.Alg.setup).cost ≤ Yc s hI A ∧
    A.time ≤ Yc s hI A := by
  have h1 := cost_H_le hI
  have h2 := cost_P_le hI
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Gt Yc Signature.cost; omega
  · unfold HashSign.sigCap Yc Signature.cost; omega
  · unfold Yc; omega
  · unfold Yc; omega
  · unfold Yc Machine.cost; omega

theorem Pk_facts : (CRHash.paramsWord pH).length ≤ Pk secBits pS pH ∧
    (Signature.paramsWord (HashSign.params secBits pH)).length ≤ Pk secBits pS pH ∧
    (Signature.paramsWord pS).length ≤ Pk secBits pS pH ∧ maxMsg pH ≤ Pk secBits pS pH ∧
    (pH.msgLens.toList.map (· + 11)).sum ≤ Pk secBits pS pH := by
  unfold Pk; omega

theorem N_le : Nr secBits pS pH s hI A ≤ cN secBits pS pH * Yc s hI A := by
  obtain ⟨g, sc, hh, hp, ha⟩ := basics s hI A
  obtain ⟨p1, p2, p3, p4, -⟩ := Pk_facts secBits pS pH
  have hY := one_le_Yc s hI A
  have hH : (hI.machine CRHash.Alg.hash).time ≤ Yc s hI A :=
    (Nat.le_add_right _ _).trans hh
  have hP : (hI.machine CRHash.Alg.setup).time ≤ Yc s hI A :=
    (Nat.le_add_right _ _).trans hp
  have hP0 : Pk secBits pS pH ≤ Pk secBits pS pH * Yc s hI A := Nat.le_mul_of_pos_right _ hY
  unfold Nr Lr Nx cN
  rw [show (5 * Pk secBits pS pH + 11) * Yc s hI A = 5 * (Pk secBits pS pH * Yc s hI A) +
    11 * Yc s hI A by ring]
  generalize Pk secBits pS pH * Yc s hI A = q at *
  omega

theorem Nx_le : Nx pS s ≤ cNx secBits pS pH * Yc s hI A := by
  obtain ⟨g, -, -, -, -⟩ := basics s hI A
  obtain ⟨-, -, p3, -, -⟩ := Pk_facts secBits pS pH
  have hY := one_le_Yc s hI A
  have hP0 : Pk secBits pS pH ≤ Pk secBits pS pH * Yc s hI A := Nat.le_mul_of_pos_right _ hY
  unfold Nx cNx
  rw [show (2 * Pk secBits pS pH + 4) * Yc s hI A = 2 * (Pk secBits pS pH * Yc s hI A) +
    4 * Yc s hI A by ring]
  generalize Pk secBits pS pH * Yc s hI A = q at *
  omega

theorem L_le_N : Lr pS pH s A ≤ Nr secBits pS pH s hI A := by unfold Nr; omega

theorem pcB_le : pcB (spr secBits pS pH s hI A) ≤ cP secBits pS pH * Yc s hI A := by
  have hY := one_le_Yc s hI A
  have hN := N_le secBits pS pH s hI A
  obtain ⟨p1, p2, -, -, p5⟩ := Pk_facts secBits pS pH
  have hP0 : Pk secBits pS pH ≤ Pk secBits pS pH * Yc s hI A := Nat.le_mul_of_pos_right _ hY
  unfold pcB cP
  rw [spr_N, spr_pwH, spr_pwP, spr_Ls]
  rw [show (50 * cN secBits pS pH + 5 * Pk secBits pS pH + 300) * Yc s hI A =
    50 * (cN secBits pS pH * Yc s hI A) + 5 * (Pk secBits pS pH * Yc s hI A) +
      300 * Yc s hI A by ring]
  generalize Pk secBits pS pH * Yc s hI A = q at *
  generalize cN secBits pS pH * Yc s hI A = q' at *
  omega

end Cost

end Foundations.HashSignS
