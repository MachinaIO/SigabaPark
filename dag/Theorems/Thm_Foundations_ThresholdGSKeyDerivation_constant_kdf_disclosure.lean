import Definitions.Def_Foundations_ThresholdGSKeyDerivation

open Foundations
open Foundations.ThresholdGSKeyDerivation
open Cslib Cslib.Probability.PMF Cslib.Crypto.Protocols.SecretSharing ThresholdElGamalFull ThresholdGSReduction
variable {q N : ℕ} [Fact q.Prime] {G : Type} [CommGroup G]
open Foundations.ThresholdGSKeyDerivation

theorem Foundations.ThresholdGSKeyDerivation.constant_kdf_disclosure (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (g : G)
    (tag : G → Unit → G) (b : Bool) :
    (threshold p L (payload G) tag (validTag (q:=q) g tag) g (readBit L) b).map Prod.fst=PMF.pure b := by
  sorry
