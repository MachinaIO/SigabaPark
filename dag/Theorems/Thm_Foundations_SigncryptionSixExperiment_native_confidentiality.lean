import Definitions.Def_Foundations_SigncryptionSixExperiment

open Foundations Foundations.SigncryptionSixExperiment SigabaNeo Cslib Foundations.SigncryptionSixChannels

theorem Foundations.SigncryptionSixExperiment.native_confidentiality (k : Keys) (L : ℕ) (A : Machine 6) (secure : PKE.CCASecure k.sender.p k.sender.I) :
    IndistBits k.sender.p.secBits (machine k L (PKE.cost k.sender.I+1) A).cost
      (outputsOne (experiment k L false A)) (outputsOne (experiment k L true A)) := by
  sorry
