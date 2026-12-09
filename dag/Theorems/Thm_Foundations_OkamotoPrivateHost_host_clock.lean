import Definitions.Def_Foundations_OkamotoHostPrice

namespace Foundations.OkamotoPrivateHost
open SigabaNeo Cslib ShamirRoot MerkleBounds SigmaOrRawClockRules

theorem host_clock : ∃ K d : ℕ,∀ i : Config,(machine i).cost≤K*(size i+1)^d := by
  sorry

end Foundations.OkamotoPrivateHost
