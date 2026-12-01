import Definitions.Def_Foundations_SigncryptionStoppedHybrid

open Foundations SigncryptionStoppedHybrid
open SigabaNeo Cslib ROM Signcryption SigncryptionAdaptiveSelection SigncryptionIdentityCut

/-- A common bound on the supported stopped-history advantages bounds the full chosen-identity ROM confidentiality advantage with zero identity-guessing loss. -/
theorem solution (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (M : Machine) (kg : i.machine Alg.keyGen=ReceiverDHReduction.machine M) (A : Machine 6) (forward : Bool)
    (E : Set (Word × Joint)) (ε : ℝ)
    (localBound : ∀ s∈(stop p id h (A.machine.runOracle A.time (paramsWord p)) empty).support,
      |((world h p i M id true forward true s).toOuterMeasure E).toReal -
        ((world h p i M id true forward false s).toOuterMeasure E).toReal|≤ε) :
    |((ROMSigncryption.ccaExp h p i forward true A).toOuterMeasure E).toReal -
      ((ROMSigncryption.ccaExp h p i forward false A).toOuterMeasure E).toReal|≤ε := by
  exact SigncryptionStoppedHybrid.confidentiality h p i M kg A forward E ε localBound
