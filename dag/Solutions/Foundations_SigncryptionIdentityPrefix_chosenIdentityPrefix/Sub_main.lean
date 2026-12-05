import Definitions.Def_Foundations_SigncryptionIdentityPrefix

open Foundations SigncryptionIdentityPrefix
open SigabaNeo Cslib ROM Signcryption SigncryptionAdaptiveSelection

/-- The native chosen-identity ROM confidentiality game factors at its first legal identity pair, with the entire public hash prefix delivered to the post-selection continuation. -/
theorem solution (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation) (M : Machine)
    (kg : i.machine Alg.keyGen=ReceiverDHReduction.machine M) (forward bit : Bool) (A : Machine 6) :
    ROMSigncryption.ccaExp h p i forward bit A=(pairs (SigncryptionPreloadedGames.closedKeys p M)).bind
      (fun keys => beforeSelection p id forward keys h (ProbOracleComp.runWith (ordinary h p i id true forward bit))
        (A.machine.runOracle A.time (paramsWord p)) empty) := by
  exact SigncryptionIdentityPrefix.cca h p i M kg forward bit A
