import Definitions.Def_Foundations_ThresholdAccountSecurity

open Foundations
open Foundations.ThresholdAccountSecurity
open SigabaNeo Turing Cslib Threshold GenericThresholdSig ThresholdAccountGame
open ThresholdAuxiliaryKeys (Pair)
open ThresholdAccountMachine (Parameters)
open GenericThresholdSig.Adaptive (verifyResult submission)
open ThresholdSignatureParameters (key_width sign_width)
open Foundations.ThresholdAccountSecurity

theorem Foundations.ThresholdAccountSecurity.ordinary_forgery_reduction (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (law : Laws p b S I (Signature.cost S)) (lens : b.msgLens=p.msgLens)
    (j : Fin p.n) (A : Machine 1) :
    ∃ x∈(ThresholdAuxiliaryKeys.sample (Signature.keyGen b S) j.val (p.n-j.val-1)).support,
      let R := attacker p b S j A x
      R.cost ≤ (config p b S j A x).work A.cost (Signature.cost S) ∧
      prob (ThresholdSigVariants.frameGame (ThresholdAccountTrace.machine (VerifyTape.maxInput p b S))
        p I (j.val+1) A) (·=true) ≤ prob (Signature.forgeExp b S none R) (Signature.Wins b) := by
  sorry
