import Definitions.Def_Foundations_CommitReadTape

open Foundations SigabaNeo Cslib Cslib.Probability.PMF CommitReadTape

theorem solution (p : Commitment.Params) (im : Impl Commitment.sig) (hm : 1 ∈ p.msgLens)
    (hh : Commitment.Hiding p im) (A : Machine 1) :
    let output := (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun b =>
      (guess p im A b).map fun r => b ^^ r
    |(output false).toReal - 1/2| ≤ Real.sqrt (100*(A.cost : ℝ)/2^p.secBits)/2 := by
  exact CommitReadTape.receiver p im hm hh A
