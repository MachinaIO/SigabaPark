import Definitions.Def_Foundations_ThresholdAccountCorrect

open Foundations
open Foundations.ThresholdAccountCorrect
open SigabaNeo Threshold GenericThresholdSig
open Foundations.ThresholdAccountCorrect

theorem Foundations.ThresholdAccountCorrect.trace_correct (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (hmess : b.msgLens = p.msgLens)
    (h : Laws p b S I (Signature.cost S)) (hc : Signature.Correct b S) :
    ThresholdSigVariants.traceCorrect (ThresholdAccountTrace.machine (VerifyTape.maxInput p b S)) p I := by
  sorry
