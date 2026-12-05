import Definitions.Def_Foundations_ThresholdAccountEmbedding

open Foundations
open Foundations.ThresholdAccountEmbedding
open SigabaNeo Cslib Threshold GenericThresholdSig ThresholdAccountGame
open GenericThresholdSig.SecurityTrace (extract)
open ThresholdAuxiliaryKeys (Pair)
open Foundations.ThresholdAccountEmbedding

theorem solution (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (law : Laws p b S I (Signature.cost S)) (lens : b.msgLens=p.msgLens)
    (j : Fin p.n) (A : Machine 1) :
    let μ := Signature.keyGen b S
    ∃ x∈(ThresholdAuxiliaryKeys.sample μ j.val (p.n-j.val-1)).support,
      prob (ThresholdSigVariants.frameGame (ThresholdAccountTrace.machine (VerifyTape.maxInput p b S))
        p I (j.val+1) A) (·=true) ≤ prob (μ.bind (ordinary p b S j A x)) (·=true) := by
  apply Foundations.ThresholdAccountEmbedding.reduction (p:=p) (b:=b) (S:=S) (I:=I) (law:=law) (lens:=lens) (j:=j) (A:=A) <;> assumption
