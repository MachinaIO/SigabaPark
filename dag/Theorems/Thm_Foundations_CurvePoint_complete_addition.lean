import Definitions.Def_Foundations_CurvePoint

open SigabaNeo SigabaNeo.Tape.Prog Foundations Foundations.CurveAffine Foundations.CurvePoint

theorem Foundations.CurvePoint.complete_addition (P : EC) (h : P.Valid) (U V : Pt) (hu : reduced P U) (hv : reduced P V) :
    (addition P).M.cost ≤ (addition P).bound ∧
    (addition P).M.run (encodeTuple [P.encPoint U,P.encPoint V]) = PMF.pure (P.encPoint (P.add U V)) := by
  sorry
