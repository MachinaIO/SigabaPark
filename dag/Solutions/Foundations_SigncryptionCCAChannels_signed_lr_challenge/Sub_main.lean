import Definitions.Def_Foundations_SigncryptionCCAChannels

open Foundations Foundations.SigncryptionCCAChannels SigabaNeo Cslib
open Foundations.EncryptThenSignIntegrity (Keys)

theorem solution (p : PKE.Params) (I : Impl PKE.sig) (K : Keys) (b : Bool) (pk sk m n : W) (log : List W)
    (allowed : EncryptThenSignCCA.allowed K m n=true) (legal : SigncryptionCCAIdentity.legal p K.s m n) :
    channel p I K b pk sk (.inl (m,n)) log =
      (PKE.enc p I pk (SigncryptionCCAIdentity.pair (if b then n else m) K.s)).bind (fun c =>
        (K.sign true (c,K.r)).eval.map (fun sig => (some (c,sig),log++[c]))) := by
  exact Foundations.SigncryptionCCAChannels.challenge p I K b pk sk m n log allowed legal
