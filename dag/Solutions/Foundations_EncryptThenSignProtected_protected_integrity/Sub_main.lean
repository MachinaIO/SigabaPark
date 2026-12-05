import Definitions.Def_Foundations_EncryptThenSignProtected

open Foundations Foundations.EncryptThenSignProtected SigabaNeo Foundations.EncryptThenSignChannel

theorem solution (g : Config) (b : Signature.Params) (s : Impl Signature.sig)
    (A : Machine 1) (dom : Domain g b) :
    Signature.forgeExp b s none (reducer g A (s.machine Signature.Alg.sign).time)=trial g b s A := by
  exact Foundations.EncryptThenSignProtected.integrity g b s A dom
