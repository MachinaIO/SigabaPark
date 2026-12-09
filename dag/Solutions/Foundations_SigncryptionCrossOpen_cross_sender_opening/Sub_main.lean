import Definitions.Def_Foundations_SigncryptionCrossOpen

open Foundations Foundations.SigncryptionCrossOpen SigabaNeo
open Foundations.SigncryptionCrossWire (W)

theorem solution (B : ℕ) (sp : Signature.Params) (p : PKE.Params) (S : Impl Signature.sig) (I : Impl PKE.sig)
    (sk rid vk sid c sig : W)
    (fit : ∀ z∈[Signature.paramsWord sp,PKE.paramsWord p,sk,rid,vk,sid,c,sig],z.length≤B)
    (hv : (verifyM S).time≤B) (hd : (decM p I).time≤B) :
    (machine B sp p S I sk rid).run (encodeTuple [vk,sid,c,sig]) =
      (Signature.verify sp S vk (encodeTuple [c,rid]) sig).bind (fun v =>
        (PKE.dec p I sk c).map fun r => if v=[true] then PKE.encResult (SigncryptionCCAIdentity.openFor p sid r) else [false]) := by
  exact Foundations.SigncryptionCrossOpen.execution B sp p S I sk rid vk sid c sig fit hv hd
