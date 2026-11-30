import Definitions.Def_Foundations_BonehBoyenPuncturedPoints

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.PuncturedPoints
open SigabaNeo SigabaNeo.Lattices.Algo Pairing Cslib

theorem solution (P : CP) (a b target j κ δ : F P) (hj : j≠target) :
    (Probability.PMF.uniformOfFintype (F P)).map (key P (pt P a) (pt P b) target j κ δ) =
      ((Probability.PMF.uniformOfFintype (F P)).map
        (SelectiveHybrid.keyAnswer false a b target (κ-a*target) (δ+a*b) j)).map
        (Prod.map (pt P) (pt P)) := by
  apply Foundations.BonehBoyen.PuncturedPoints.honest_key <;> assumption
