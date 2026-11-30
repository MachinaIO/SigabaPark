import Definitions.Def_Foundations_ThresholdSetupExactBarrier

open Foundations SigabaNeo Cslib SigabaNeo.Lattices.Algo Foundations.PrimeShamirTape Foundations.PrimeShamirTapeSchemes Cslib.Crypto.Protocols.SecretSharing Cslib.Probability.PMF Foundations.ThresholdSetupExactBarrier

theorem solution (M : Machine) (input : List Bool) (readFirst : List Bool → ZMod 3) :
    (M.run input).map readFirst ≠ (uniformOfFintype (Fin 1 → ZMod 3)).map
      (fun r => Shamir.share Foundations.ThresholdSetupExactBarrier.params r 0 0) := by
  exact no_exact M input readFirst
