import Definitions.Def_Foundations_OkamotoHostKeyCost

namespace Foundations.OkamotoHostKeys
open SigabaNeo DLog ShamirRoot MerkleBounds SigmaShares OkamotoClockedInverter OkamotoPublicRouting
open GQTape GQCost RSAHashStages RSAHashWires SchnorrM SchnorrM.SchnorrImpl SigmaOrRawClockRules

theorem _root_.solution : ∃ C d : ℕ,∀ i : Args,(machine i.P i.t i.host).cost≤C*(size i+1)^d := by
  apply Foundations.OkamotoHostKeys.uniform <;> assumption

end Foundations.OkamotoHostKeys
