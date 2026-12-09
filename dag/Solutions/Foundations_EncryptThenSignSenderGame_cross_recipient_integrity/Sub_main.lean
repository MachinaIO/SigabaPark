import Definitions.Def_Foundations_EncryptThenSignSenderGame

open Foundations Foundations.EncryptThenSignSenderGame SigabaNeo Foundations.EncryptThenSignChannel

theorem solution (g : Config) (b : Signature.Params) (s : Impl Signature.sig)
    (A : Machine 1) (dom : Domain g b A.time (s.machine Signature.Alg.sign).time) :
    Signature.forgeExp b s none (reducer g A (s.machine Signature.Alg.sign).time)=trial g b s A := by
  exact Foundations.EncryptThenSignSenderGame.integrity g b s A dom
