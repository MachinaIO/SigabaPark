import Definitions.Def_Foundations_BonehFranklinExtraction

open Foundations Foundations.BonehFranklin Foundations.BonehFranklin.Extraction
open SigabaNeo SigabaNeo.Lattices.Algo Pairing ROM

theorem solution (P : CP) (a β r : Fin P.val.q) :
    (CurveScalar.machine P.val.curve P.val.q.log2).M.cost ≤ CurveScalar.bound P.val.curve P.val.q.log2 ∧
    (CurveScalar.machine P.val.curve P.val.q.log2).M.run (input P r (P.val.g1 a.val)) =
      PMF.pure (P.val.curve.encPoint (P.val.curve.smul a.val
        (readPoint P.val (BLSGroupROM.reveal P β (false,r))))) := by
  apply Foundations.BonehFranklin.Extraction.unmarked <;> assumption
