import Definitions.Def_Foundations_CurveShift

open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Foundations Foundations.CurveAffine Foundations.CurveShift

theorem Foundations.CurveShift.randomize (P : EC) (h : P.Valid) (T a : ℕ) :
    (draw P T).M.cost ≤ (draw P T).bound ∧
    (draw P T).M.run (P.elt a)=(uniformWord T).map (fun s => encodeTuple [P.elt (a+val s),P.elt (a+val s),s]) := by
  sorry
