import Definitions.Def_Foundations_OkamotoHostPrice

namespace Foundations.OkamotoPrivateHost
open SigabaNeo Cslib ShamirRoot MerkleBounds SigmaOrRawClockRules

theorem _root_.solution : ∃ K d : ℕ,∀ i : Config,(machine i).cost≤K*(size i+1)^d := by
  apply Foundations.OkamotoPrivateHost.uniform <;> assumption

end Foundations.OkamotoPrivateHost
