import Definitions.Def_Foundations_ThresholdBLSCurveBudget

open Foundations Foundations.ThresholdBLSCurveBudget
open SigabaNeo ShamirRoot MerkleBounds GQCost RSAHashWires RSAHashStages
variable {ι : Type} {z : ι → ℕ}

open CurveRound CurveRepeat CurveAffine CurvePoint

theorem solution (P : ι → EC) (T : ι → ℕ)
    (hs : Poly z (fun i => size (P i))) (ht : Poly z T)
    (ha : Poly z (fun i => (addition (P i)).bound)) :
    Poly z (fun i => CurveScalar.bound (P i) (T i)) := by
  exact Foundations.ThresholdBLSCurveBudget.scalar P T hs ht ha
