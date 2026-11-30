import Definitions.Def_Foundations_HashSign_SCost

/-!
# Hash-and-sign (Theorem 13.1): the cost bound of `B_S` and the theorem node

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). With `Y = cost s + cost hI + cost A`
(`Def_Foundations_HashSign_SCost`):

* `HfS_bounds`: every routine of `B_S` has at most `cC · Y²` states and clock `cT · Y²`;
* `outer_factor`: the outer inliner's factor is at most `factK 5 1 cO · Y^20`;
* `clk_factor`: the clock's factor is at most `factK 2 3 cI · Y^20`;
* **`cost_machBS_le`**: `cost B_S ≤ KS · Y^43`;
* **`sReduction_exists_polyE_proof`**: the statement of `Foundations.HashSign.sReduction_exists_polyE`
  with `K = KS · 2^43`, `d = e = 43` (since `Y ≤ 2 · (cost s + cost hI) · cost A`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignS

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.SchnorrIDR NumberKit

section Cost2

variable (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params)

/-- The clock's routine-state constant. -/
noncomputable def cI1 : ℕ := 482 * cN secBits pS pH + 60 * cLa secBits pS pH + 7780
/-- The primitive-count constant of the clock's stage A. -/
noncomputable def a1 : ℕ := 8 * cN secBits pS pH + 78 + cLa secBits pS pH
/-- The view-bound constant of the clock. -/
noncomputable def b1 : ℕ := 2 * cN secBits pS pH + 4 + cLa secBits pS pH
/-- The clock's time constant. -/
noncomputable def cI2 : ℕ :=
  3 * cN secBits pS pH + 11 + a1 secBits pS pH * (2 * (b1 secBits pS pH + a1 secBits pS pH) + 5) +
    (4 * cN secBits pS pH + 16 + 3 * cLa secBits pS pH) +
    50 * (2 * (b1 secBits pS pH + 50) + 5) + (2 * (b1 secBits pS pH + 1) + 5) + 1
/-- The clock's factor constant. -/
noncomputable def cI : ℕ :=
  2 * cI1 secBits pS pH + cI2 secBits pS pH + cLa secBits pS pH + 3 ^ 45 + 1

/-- **The constant of the cost bound** (`Y^43`). -/
noncomputable def KS : ℕ :=
  factK 5 1 (cO secBits pS pH) * (2 * cNx secBits pS pH + 39) * (cLa secBits pS pH + 29) *
    factK 2 3 (cI secBits pS pH) * 111

variable (s : Impl Signature.sig) (hI : Impl CRHash.sig) (A : Machine 1)

theorem La_le : (spr secBits pS pH s hI A).La ≤ cLa secBits pS pH * Yc s hI A := by
  have hY := one_le_Yc s hI A
  have hN := N_le secBits pS pH s hI A
  unfold SPar.La cLa
  rw [spr_N, show (10 * cN secBits pS pH + 10) * Yc s hI A =
    10 * (cN secBits pS pH * Yc s hI A) + 10 * Yc s hI A by ring]
  omega

theorem mul_Y_le {u c Y : ℕ} (h : u ≤ c * Y) (hY : 1 ≤ Y) : u ≤ c * Y ^ 2 :=
  h.trans (Nat.mul_le_mul_left _ (by nlinarith))

/-- **States and clocks of the routines of `B_S`.** -/
theorem HfS_bounds (o : Fin 5) :
    Fintype.card (HfS (spr secBits pS pH s hI A) o).State ≤ cC secBits pS pH * Yc s hI A ^ 2 ∧
      (HfS (spr secBits pS pH s hI A) o).time ≤ cT secBits pS pH * Yc s hI A ^ 2 := by
  set sp := spr secBits pS pH s hI A with hsp
  set Y := Yc s hI A with hYdef
  have hY := one_le_Yc s hI A
  have hN : sp.N ≤ cN secBits pS pH * Y := N_le secBits pS pH s hI A
  have hL : sp.L ≤ sp.N := L_le_N secBits pS pH s hI A
  have hpc : pcB sp ≤ cP secBits pS pH * Y := pcB_le secBits pS pH s hI A
  have hpc1 : 1 ≤ pcB sp := by unfold pcB; omega
  obtain ⟨-, -, hh, hp, -⟩ := basics s hI A
  have key : ∀ (M : Machine) (h : M.tapes ≤ sp.Mc.tapes) (P1 P2 P3 : Prog 42),
      P1.LoopFree → P2.LoopFree → P3.LoopFree → pcount P1 ≤ pcB sp → pcount P2 ≤ pcB sp →
      pcount P3 ≤ pcB sp → M.cost ≤ Y →
      Fintype.card (gR sp.Mc M h sp.L sp.N P1 P2 P3 sp.B sp.N).State ≤ cC secBits pS pH * Y ^ 2 ∧
        (gR sp.Mc M h sp.L sp.N P1 P2 P3 sp.B sp.N).time ≤ cT secBits pS pH * Y ^ 2 := by
    intro M h P1 P2 P3 l1 l2 l3 p1 p2 p3 hM
    obtain ⟨c1, t1⟩ := gR_bounds sp.Mc M h sp.L sp.N P1 P2 P3 sp.B (pcB sp) l1 l2 l3 p1 p2 p3 hpc1
    have hM2 : M.cost ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left hM 2
    have hY2 : Y ≤ Y ^ 2 := by nlinarith
    have hB : sp.B ≤ (20 * cN secBits pS pH + 20) * Y := by
      unfold SPar.B; nlinarith
    have hq : pcB sp * (2 * (sp.B + pcB sp) + 5) ≤
        cP secBits pS pH * (2 * (20 * cN secBits pS pH + 20 + cP secBits pS pH) + 5) * Y ^ 2 := by
      calc pcB sp * (2 * (sp.B + pcB sp) + 5)
          ≤ (cP secBits pS pH * Y) * ((2 * (20 * cN secBits pS pH + 20 + cP secBits pS pH) + 5) * Y)
            := Nat.mul_le_mul hpc (by nlinarith)
        _ = _ := by ring
    refine ⟨c1.trans ?_, t1.trans ?_⟩
    · unfold cC
      have e : (2 * cN secBits pS pH + 103 + 180 * cP secBits pS pH) * Y ^ 2 =
          2 * (cN secBits pS pH * Y ^ 2) + 103 * Y ^ 2 + 180 * (cP secBits pS pH * Y ^ 2) := by
        ring
      rw [e]
      have := mul_Y_le hN hY
      have := mul_Y_le hpc hY
      have : 1 ≤ Y ^ 2 := Nat.one_le_pow _ _ hY
      omega
    · unfold cT
      have e : (10 * cN secBits pS pH + 60 + 4 * (cP secBits pS pH *
          (2 * (20 * cN secBits pS pH + 20 + cP secBits pS pH) + 5))) * Y ^ 2 =
          10 * (cN secBits pS pH * Y ^ 2) + 60 * Y ^ 2 + 4 * (cP secBits pS pH *
          (2 * (20 * cN secBits pS pH + 20 + cP secBits pS pH) + 5) * Y ^ 2) := by ring
      rw [e]
      have := mul_Y_le hN hY
      have : 1 ≤ Y ^ 2 := Nat.one_le_pow _ _ hY
      omega
  fin_cases o
  · exact key _ sp.hHt _ _ _ (lf_P1s _ _ _) (lf_P2s _ _) lf_P3s (pc_P1s sp) (pc_P2s sp) (pc_P3s sp)
      hh
  · exact key _ sp.hHt _ _ _ (lf_P1f _ _) lf_P12 lf_P12 (pc_P1f sp) (pc_P12 sp) (pc_P12 sp) hh
  · exact key _ sp.hHt _ _ _ lf_P0 lf_P0 lf_P0 (pc_P0 sp) (pc_P0 sp) (pc_P0 sp) hh
  · exact key _ sp.hHt _ _ _ (lf_P1o _ _) (lf_P2o _) lf_P12 (pc_P1o sp) (pc_P2o sp) (pc_P12 sp) hh
  · exact key _ sp.hPt _ _ _ (lf_P1i _ _) (lf_P2i _) lf_P12 (pc_P1i sp) (pc_P2i sp) (pc_P12 sp) hp

end Cost2

end Foundations.HashSignS
