import Definitions.Def_Foundations_OkamotoHostKeyCost

namespace Foundations.OkamotoHostKeys
open SigabaNeo DLog ShamirRoot MerkleBounds SigmaShares OkamotoClockedInverter OkamotoPublicRouting
open GQTape GQCost RSAHashStages RSAHashWires SchnorrM SchnorrM.SchnorrImpl SigmaOrRawClockRules

theorem sampled_host_clock : ∃ C d : ℕ,∀ i : Args,(machine i.P i.t i.host).cost≤C*(size i+1)^d := by
  sorry

end Foundations.OkamotoHostKeys
