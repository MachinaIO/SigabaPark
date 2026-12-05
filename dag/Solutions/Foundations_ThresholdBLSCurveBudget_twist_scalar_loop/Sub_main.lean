import Definitions.Def_Foundations_ThresholdBLSCurveBudget

open Foundations Foundations.ThresholdBLSCurveBudget
open SigabaNeo ShamirRoot MerkleBounds GQCost RSAHashWires RSAHashStages
variable {ι : Type} {z : ι → ℕ}

open CurveRound CurveRepeat CurveAffine CurvePoint

theorem solution (P : ι → Pairing.Certified.Params) (T : ι → ℕ)
    (hs : Poly z (fun i => ThresholdBLSTwistPorts.pointSize (P i))) (ht : Poly z T)
    (ha : Poly z (fun i => (ThresholdBLSTwistAdd.machine (P i)).bound)) :
    Poly z (fun i => (ThresholdBLSTwistScalar.machine (P i) (T i)).bound) := by
  exact Foundations.ThresholdBLSCurveBudget.twist P T hs ht ha
