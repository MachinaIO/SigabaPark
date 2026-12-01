import Definitions.Def_Foundations_SigncryptionStoppedHybrid

open Foundations SigncryptionStoppedHybrid
open SigabaNeo Cslib ROM Signcryption SigncryptionAdaptiveSelection SigncryptionIdentityCut

/-- The chosen-identity ROM integrity endpoint averages over the reachable stopped selection histories before drawing the DH keys, then runs the actual final decryptor. -/
theorem solution (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (M : Machine) (kg : i.machine Alg.keyGen=ReceiverDHReduction.machine M) (A : Machine 5) :
    ROMSigncryption.ciExp h p i A =
      (stop p ciChannel h (A.machine.runOracle A.time (paramsWord p)) empty).bind
        fun s => (world h p i M ciChannel false false false s).bind (finish h p i) := by
  exact SigncryptionStoppedHybrid.integrity h p i M kg A
