import Definitions.Def_Foundations_SigncryptionSignedReply

open Foundations Foundations.SigncryptionSignedReply SigabaNeo Turing

theorem Foundations.SigncryptionSignedReply.sign_challenge_ciphertext (B : ℕ) (sp : Signature.Params) (S : Impl Signature.sig) (sk rid c : (List Bool))
    (fit : ∀ x∈[Signature.paramsWord sp,sk,rid,c],x.length≤B) (time : (signer S).time≤B) :
    (reply B sp S sk rid).run (MultiTapeTM.frame c)=
      (Signature.sign sp S sk (encodeTuple [c,rid])).map fun sig => encodeTuple [encodeTuple [c,sig],[]] := by
  sorry
