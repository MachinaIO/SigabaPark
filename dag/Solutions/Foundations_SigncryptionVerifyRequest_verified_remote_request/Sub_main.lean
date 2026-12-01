import Definitions.Def_Foundations_SigncryptionVerifyRequest

open Foundations Foundations.SigncryptionVerifyRequest SigabaNeo

theorem solution (B : ℕ) (sp : Signature.Params) (S : Impl Signature.sig) (rid vk sid c sig : (List Bool))
    (fit : ∀ x∈[Signature.paramsWord sp,rid,vk,sid,c,sig],x.length≤B)
    (time : (SigncryptionCrossOpen.verifyM S).time≤B) :
    (machine B sp S rid).run (encodeTuple [encodeTuple [vk,sid,c,sig],[]])=
      (Signature.verify sp S vk (encodeTuple [c,rid]) sig).map
        fun v=>if v=[true] then encodeTuple [encodeTuple [c,sid]] else [] := by
  exact Foundations.SigncryptionVerifyRequest.decision B sp S rid vk sid c sig fit time
