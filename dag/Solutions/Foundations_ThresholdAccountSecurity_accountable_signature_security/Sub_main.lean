import Definitions.Def_Foundations_ThresholdAccountSecurity

open Foundations
open Foundations.ThresholdAccountSecurity
open SigabaNeo Turing Cslib Threshold GenericThresholdSig ThresholdAccountGame
open ThresholdAuxiliaryKeys (Pair)
open ThresholdAccountMachine (Parameters)
open GenericThresholdSig.Adaptive (verifyResult submission)
open ThresholdSignatureParameters (key_width sign_width)
open Foundations.ThresholdAccountSecurity

theorem solution (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (law : Laws p b S I (Signature.cost S)) (lens : b.msgLens=p.msgLens)
    (correct : Signature.Correct b S) (secure : Signature.Secure b S)
    (budget : ∀ (j : Fin p.n) (A : Machine 1), A.cost < 2^p.secBits →
      ∀ x∈(ThresholdAuxiliaryKeys.sample (Signature.keyGen b S) j.val (p.n-j.val-1)).support,
        (config p b S j A x).work A.cost (Signature.cost S) * 2^p.secBits ≤ A.cost * 2^b.secBits) :
    ThresholdSigVariants.accountable (ThresholdAccountTrace.machine (VerifyTape.maxInput p b S)) p I := by
  apply Foundations.ThresholdAccountSecurity.accountable (p:=p) (b:=b) (S:=S) (I:=I) (law:=law) (lens:=lens) (correct:=correct) (secure:=secure) (budget:=budget) <;> assumption
