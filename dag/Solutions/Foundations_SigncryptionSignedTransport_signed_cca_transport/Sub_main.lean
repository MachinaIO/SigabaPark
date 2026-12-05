import Definitions.Def_Foundations_SigncryptionSignedTransport

open Foundations Foundations.SigncryptionSignedTransport SigabaNeo Cslib

theorem solution (sp : Signature.Params) (sid sk rid : (List Bool)) (S : Impl Signature.sig) (L : ℕ) (A : Machine 2)
    {U : Type} (O : Fin 2 × (List Bool) → StateT U PMF (List Bool)) (x : (List Bool)) (u : U) :
    (machine sp sid sk rid S L A).runWith O x u=
      A.runWith (SigncryptionCCATransport.oracle (law sp sid sk rid S A.time L) O) x u := by
  exact Foundations.SigncryptionSignedTransport.adaptive sp sid sk rid S L A O x u
