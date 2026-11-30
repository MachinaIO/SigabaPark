import Definitions.Def_Foundations_ThresholdAccountEmbedding

open Foundations
open Foundations.ThresholdAccountEmbedding
open SigabaNeo Cslib Threshold GenericThresholdSig ThresholdAccountGame
open GenericThresholdSig.SecurityTrace (extract)
open ThresholdAuxiliaryKeys (Pair)
open Foundations.ThresholdAccountEmbedding

theorem Foundations.ThresholdAccountEmbedding.ordinary_signing_embedding (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (I : Impl ThresholdSig.sig) (law : Laws p b S I (Signature.cost S)) (lens : b.msgLens=p.msgLens)
    (j : Fin p.n) (A : Machine 1) (x : Pair) (hp : x.1.length=j.val) (ht : x.2.length=p.n-j.val-1)
    (key : Key) (hk : key∈(Signature.keyGen b S).support) :
    let k := pack (x.1++key::x.2)
    (A.runWith (ask p I (j.val+1) k) (input p (j.val+1) k) ∅).map (fun r =>
      @decide (fresh p b S (j.val+1) k.1 r) (Classical.propDecidable _)) = ordinary p b S j A x key := by
  sorry
