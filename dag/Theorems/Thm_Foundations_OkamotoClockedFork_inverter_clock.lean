import Definitions.Def_Foundations_OkamotoClockedFork

namespace Foundations.OkamotoClockedFork
open SigabaNeo Cslib DLog OkamotoClockedInverter SigmaActiveFiveFork MerkleBounds
open GQTape RSAHashStages RSAHashWires ShamirRoot SchnorrM SchnorrM.SchnorrImpl OkamotoCollisionTape

theorem inverter_clock : ∃ C d : ℕ,∀ i : Config,(machine i).cost≤C*(size i+1)^d := by
  sorry

end Foundations.OkamotoClockedFork
