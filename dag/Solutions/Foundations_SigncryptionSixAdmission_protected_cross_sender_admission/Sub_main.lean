import Definitions.Def_Foundations_SigncryptionSixAdmission

open Foundations Foundations.SigncryptionSixAdmission SigabaNeo Foundations.SigncryptionSixChannels

theorem solution (k : Keys) (B : ℕ) (vk sid c sig : (List Bool))
    (fit : ∀ z∈[k.senderVK,k.sender.sid,k.sender.rid,Signature.paramsWord k.sp,vk,sid,c,sig],z.length≤B)
    (time : (SigncryptionCrossOpen.verifyM k.sig).time≤8*(B+1)) :
    (pre k B 1).run (encodeTuple [encodeTuple [c,sig],[]])=
      (Signature.verify k.sp k.sig k.senderVK (encodeTuple [c,k.sender.rid]) sig).map
        (fun v=>if v=[true] then encodeTuple [encodeTuple [c,k.sender.sid]] else []) ∧
    (pre k B 4).run (encodeTuple [encodeTuple [vk,sid,c,sig],[]])=
      (Signature.verify k.sp k.sig vk (encodeTuple [c,k.sender.rid]) sig).map
        (fun v=>if v=[true] ∧ sid≠k.sender.sid then encodeTuple [encodeTuple [c,sid]] else []) := by
  exact Foundations.SigncryptionSixAdmission.decisions k B vk sid c sig fit time
