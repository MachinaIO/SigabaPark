import Definitions.Def_Foundations_SigncryptionPreloadedGames

open Foundations SigncryptionPreloadedGames
open SigabaNeo Cslib ROM Signcryption SigncryptionAdaptiveSelection

/-- The genuine chosen-identity ROM integrity and confidentiality games equal the corresponding preloaded games for a native closed key generator, including final decryption and forward disclosure. -/
theorem solution (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation) (M : Machine)
    (keyGen : i.machine Alg.keyGen=ReceiverDHReduction.machine M) :
    (∀ A,(pairs (closedKeys p M)).bind (ci h p i A)=ROMSigncryption.ciExp h p i A) ∧
    (∀ forward bit A,(pairs (closedKeys p M)).bind (SigncryptionPreloadedGames.run h p i id true forward bit A)=ROMSigncryption.ccaExp h p i forward bit A) := by
  exact SigncryptionPreloadedGames.nativeGames h p i M keyGen
