import Definitions.Def_Foundations_OkamotoClockedFork

namespace Foundations.OkamotoClockedFork
open SigabaNeo Cslib DLog OkamotoClockedInverter SigmaActiveFiveFork MerkleBounds
open GQTape RSAHashStages RSAHashWires ShamirRoot SchnorrM SchnorrM.SchnorrImpl OkamotoCollisionTape

theorem _root_.solution : ∃ C d : ℕ,∀ i : Config,(machine i).cost≤C*(size i+1)^d := by
  apply uniform <;> assumption

end Foundations.OkamotoClockedFork
