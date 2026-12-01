import Definitions.Def_Foundations_SigncryptionCCAChannels

open Foundations Foundations.SigncryptionCCAChannels SigabaNeo Cslib
open Foundations.EncryptThenSignIntegrity (Keys)

theorem solution (p : PKE.Params) (I : Impl PKE.sig) (K : Keys) (b : Bool) (pk sk sid vk c sig : W)
    (log : List W) (ok : K.validI sid=true) (cross : sid≠K.s) (ver : K.verify vk (c,K.r) sig=true) :
    channel p I K b pk sk (.inr (.inr (.inr (true,sid,vk,(c,sig))))) log =
      (PKE.dec p I sk c).map (fun r => (SigncryptionCCAIdentity.openFor p sid r,log)) := by
  exact Foundations.SigncryptionCCAChannels.crossDecrypt p I K b pk sk sid vk c sig log ok cross ver
