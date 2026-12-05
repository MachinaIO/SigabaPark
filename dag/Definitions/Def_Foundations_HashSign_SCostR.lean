import Definitions.Def_Foundations_HashSign_SCostKit

/-!
# Hash-and-sign (Theorem 13.1): sizes and clocks of the routines of `B_S`

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). Bounds on the routines of the signature
adversary `B_S`, in terms of `N` and the primitive-count bound
`pcB sp = 50 N + 2 |pwH| + 2 |pwP| + Σ_{ℓ ∈ Ls} (ℓ + 11) + 300` of their programs:

* `pc_*`: every program of the routines `HfS sp` has at most `pcB sp` primitives;
* `card_HfS`, `time_HfS`: the number of states and the clock of each routine;
* `card_clkR`, `time_clkR`: those of the clock's forwarding routines
  (`Def_Foundations_HashSign_SClock`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignS

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.SchnorrIDR NumberKit

/-- The primitive-count bound of the programs. -/
def pcB (sp : SPar) : ℕ :=
  50 * sp.N + 2 * sp.pwH.length + 2 * sp.pwP.length + (sp.Ls.map (· + 11)).sum + 300

section PC

variable (sp : SPar)

theorem pc_P1s : pcount (P1s sp.pwH sp.Ls sp.N) ≤ pcB sp := by
  have := pcount_keepP [2, 28, 40]
  simp only [P1s, pcount, pcount_msgChk, DHM.pcount_emitW, pcount_rdN, pcount_frmN,
    MultiTapeTM.length_frame]
  unfold pcB; omega
theorem pc_P2s : pcount (P2s sp.N sp.N) ≤ pcB sp := by
  have := pcount_keepP [2, 29, 36]
  simp only [P2s, pcount, DHM.pcount_emitW, pcount_frmN, setupZ, pcount_rdN, pcount_dec1P,
    List.length_replicate, pcount_nop42]
  unfold pcB; omega
theorem pc_P3s : pcount P3s ≤ pcB sp := by
  have := pcount_keepP [1, 2]
  simp only [P3s, pcount]; unfold pcB; omega
theorem pc_P1f : pcount (P1f sp.pwP (4 * sp.N + 2)) ≤ pcB sp := by
  have := pcount_keepP [1, 2]
  simp only [P1f, pcount, DHM.pcount_emitW, pcount_frmN, MultiTapeTM.length_frame]
  unfold pcB; omega
theorem pc_P12 : pcount P12 ≤ pcB sp := by
  have := pcount_keepP [1, 2]; unfold P12 pcB; omega
theorem pc_P0 : pcount P0 ≤ pcB sp := by
  have := pcount_keepP [2]; unfold P0 pcB; omega
theorem pc_P1o : pcount (P1o sp.pwH sp.N) ≤ pcB sp := by
  have := pcount_keepP [2, 7, 40]
  simp only [P1o, preO, parseO, pcount, DHM.pcount_emitW, pcount_rdN, pcount_frmN,
    MultiTapeTM.length_frame]
  unfold pcB; omega
theorem pc_P2o : pcount (P2o sp.N) ≤ pcB sp := by
  have := pcount_keepP [1, 2]
  simp only [P2o, pcount, pcount_frmN, setupZ, pcount_rdN, pcount_dec1P, pcount_moveN]
  unfold pcB; omega
theorem pc_P1i : pcount (P1i sp.pwH sp.N) ≤ pcB sp := by
  have := pcount_keepP [6]
  simp only [P1i, parseI, pcount, DHM.pcount_emitW, pcount_rdN, MultiTapeTM.length_frame]
  unfold pcB; omega
theorem pc_P2i : pcount (P2i sp.N) ≤ pcB sp := by
  have := pcount_keepP [2]
  simp only [P2i, pcount, pcount_frmN, setupZ, pcount_rdN, pcount_dec1P]
  unfold pcB; omega

end PC

/-- **States and clock of an instance of the generic routine.** -/
theorem gR_bounds (Mc M : Machine) (h : M.tapes ≤ Mc.tapes) (L N : ℕ) (P1 P2 P3 : Prog 42)
    (B pc : ℕ) (h1 : P1.LoopFree) (h2 : P2.LoopFree) (h3 : P3.LoopFree) (hp1 : pcount P1 ≤ pc)
    (hp2 : pcount P2 ≤ pc) (hp3 : pcount P3 ≤ pc) (hpc : 1 ≤ pc) :
    Fintype.card (gR Mc M h L N P1 P2 P3 B N).State ≤
        2 * L + 83 + 180 * pc + 20 * M.cost ^ 2 ∧
      (gR Mc M h L N P1 P2 P3 B N).time ≤
        3 * L + 30 + 7 * N + 4 * (pc * (2 * (B + pc) + 5)) + 30 * M.cost ^ 2 := by
  have s1 := size_le_pcount P1 h1
  have s2 := size_le_pcount P2 h2
  have s3 := size_le_pcount P3 h3
  have sn : (Prog.nop (2 : Fin 42)).size ≤ 60 := by
    have := size_le_pcount _ lf_nop2; rw [pcount_nop42] at this; omega
  have hm := machStates_le M
  refine ⟨?_, ?_⟩
  · rw [card_gR]; omega
  · show gTime M L N P1 P2 P3 B N ≤ _
    have t1 := tb_le P1 h1 B
    have t2 := tb_le P2 h2 B
    have t3 := tb_le P3 h3 B
    have tn := tb_le _ lf_nop2 B
    rw [pcount_nop42] at tn
    have hmt := machTime_le M
    have m1 : pcount P1 * (2 * (B + pcount P1) + 5) ≤ pc * (2 * (B + pc) + 5) :=
      Nat.mul_le_mul hp1 (by omega)
    have m2 : pcount P2 * (2 * (B + pcount P2) + 5) ≤ pc * (2 * (B + pc) + 5) :=
      Nat.mul_le_mul hp2 (by omega)
    have m3 : pcount P3 * (2 * (B + pcount P3) + 5) ≤ pc * (2 * (B + pc) + 5) :=
      Nat.mul_le_mul hp3 (by omega)
    have hq1 := t1.trans m1
    have hq2 := t2.trans m2
    have hq3 := t3.trans m3
    have hqn : Prog.timeBoundT (Prog.nop (2 : Fin 42)) (ℓB B) ≤ pc * (2 * (B + pc) + 5) :=
      tn.trans (by nlinarith)
    unfold gTime gBr takeTime queryTime
    generalize pc * (2 * (B + pc) + 5) = q at *
    generalize M.cost ^ 2 = c2 at *
    omega

theorem cost_H_le (hI : Impl CRHash.sig) : (hI.machine CRHash.Alg.hash).cost ≤ CRHash.cost hI := by
  unfold Machine.cost CRHash.cost; omega
theorem cost_P_le (hI : Impl CRHash.sig) : (hI.machine CRHash.Alg.setup).cost ≤ CRHash.cost hI := by
  unfold Machine.cost CRHash.cost; omega

end Foundations.HashSignS
