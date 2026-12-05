import Definitions.Def_Foundations_ThresholdVESSSaltedROM

open Foundations Foundations.ThresholdVESSSaltedROM
open SigabaNeo Cslib Cslib.Probability ROM ThresholdVESSBitPlan ThresholdVESSProgrammedProof
open ThresholdVESSFirstRound (first answer Strategy)
open scoped ENNReal
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)

/-- Salted programming of a common random oracle simulates a dealer proof together with the updated oracle table. -/
theorem Foundations.ThresholdVESSSaltedROM.salted_board_proof_simulation (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q) (w b t n : ℕ)
    (hw : 2*P≤2^w) (hp : 1<P) (hb : 2*q≤2^b) (hd : q≤2^d) (h : ROM.Params) (s : ROM.State) :
    CloseTo (prover H g pk x a r w b n h s) (simulator H g pk x (plan g pk x a r) w b t n h s)
      (s.table.length*((2:ℝ≥0∞)^n)⁻¹+(3*(N*d)+N : ℕ)*((q:ℝ≥0∞)/2^t)) := by
  sorry
