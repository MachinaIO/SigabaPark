import Definitions.Def_Foundations_ThresholdAccountGame

open Foundations
open Foundations.ThresholdAccountGame
open SigabaNeo Threshold GenericThresholdSig ThresholdSigVariants Cslib.Probability.PMF
open GenericThresholdSig.SecurityTrace (extract)
open Foundations.ThresholdAccountGame

theorem Foundations.ThresholdAccountGame.actual_frame_game_bound (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (law : Laws p b S I (Signature.cost S)) (j : ℕ) (A : Machine 1) :
    (frameGame (ThresholdAccountTrace.machine (VerifyTape.maxInput p b S)) p I j A) true ≤
      extracted p b S I j A true := by
  sorry
