import Definitions.Def_Foundations_ThresholdVESSSigma

open Foundations
open Foundations.ThresholdVESSSigma
open Cslib.Probability.PMF SigmaCompose ElGamalStatementSigma ThresholdVESSBitPlan
variable {q N k d : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] [Fintype G]
variable (g : G) (pk : Fin N → G) (x : Fin N → ZMod q) (T : Board G N k d)
open Foundations.ThresholdVESSSigma

theorem solution (a : Fin k → ZMod q) (r : Fin N → Fin d → ZMod q) (c : ZMod q) (hw : q≤2^d) :
    simulate g pk x (plan g pk x a r) c=honest g pk x a r c := by
  apply Foundations.ThresholdVESSSigma.simulation (a:=a) (r:=r) (c:=c) (hw:=hw) <;> assumption
