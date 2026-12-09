import Definitions.Def_Foundations_SigncryptionIdentityCut

open Foundations SigncryptionIdentityCut
open SigabaNeo Cslib ROM Signcryption SigncryptionAdaptiveSelection SigncryptionIdentityPrefix

/-- The complete stopped identity-selection history and its continuation are independent of the two challenger key pairs in the chosen-identity ROM game. -/
theorem solution {n : ℕ} {α : Type} (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (M : Machine) (kg : i.machine Alg.keyGen=ReceiverDHReduction.machine M)
    (channel : Fin n → Fin 5) (cca forward bit : Bool) (C : Client n α) :
    ProbOracleComp.runWith (ordinary h p i channel cca forward bit) C ({},empty) =
      (stop p channel h C empty).bind fun s => (pairs (SigncryptionPreloadedGames.closedKeys p M)).bind fun keys =>
        resume forward keys (ProbOracleComp.runWith (ordinary h p i channel cca forward bit)) s := by
  exact SigncryptionIdentityCut.keyExchange h p i M kg channel cca forward bit C
