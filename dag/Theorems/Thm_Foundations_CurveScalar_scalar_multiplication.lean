import Definitions.Def_Foundations_CurveScalar

open SigabaNeo SigabaNeo.Tape.Prog Foundations Foundations.CurveAffine Foundations.CurvePoint Foundations.CurveRound Foundations.CurveScalar

theorem Foundations.CurveScalar.scalar_multiplication (P : EC) (h : P.Valid) (T n : ℕ) (U : Pt) (hn : n<2^(T+1)) (hU : reduced P U) :
    (machine P T).M.cost≤bound P T ∧
    (machine P T).M.run (encodeTuple (registers P T n U none))=PMF.pure (P.encPoint (P.smul n U)) := by
  sorry
