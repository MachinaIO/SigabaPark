import Definitions.Def_Foundations_CommitForkBound

open Foundations SigabaNeo Cslib Cslib.Probability.PMF CommitFork

theorem solution (p : Commitment.Params) (im : Impl Commitment.sig) (μ : First) (F U V : Machine)
    (hm : 1 ∈ p.msgLens) (hb : Commitment.Binding p im)
    (hF : ∀ pp ∈ (Commitment.setup p im).support, F.run (Commitment.advInput p pp) =
      (μ pp).map (fun cs => encodeTuple [cs.1,cs.2])) :
    ((branch p im μ U false true).toReal + (branch p im μ V true true).toReal)/2 ≤
      1/2 + (forkBudget F U V : ℝ)/(2*2^p.secBits) := by
  exact CommitFork.sender p im μ F U V hm hb hF
