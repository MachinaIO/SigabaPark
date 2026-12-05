import Definitions.Def_Foundations_OfflineSignatureTape

open Foundations Foundations.OfflineSignatureTape Cslib SigabaNeo CertifiedStream

theorem solution (p p₁ : Signature.Params) (long one : Impl Signature.sig) (B : ℕ) (master : W)
    (hp : (Signature.paramsWord p).length<B) (hq : (Signature.paramsWord p₁).length<B)
    (hm : master.length<B) (hg : (one.machine Signature.Alg.keyGen).time<B)
    (hs : (long.machine Signature.Alg.sign).time<B) :
    (machine p p₁ long one B).run (encodeTuple [master]) =
      (CertifiedStream.offline p p₁ long one master).map (fun z => encodeTuple [z.1.1,z.1.2,z.2]) := by
  exact Foundations.OfflineSignatureTape.law p p₁ long one B master hp hq hm hg hs
