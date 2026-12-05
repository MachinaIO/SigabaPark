import Definitions.Def_Foundations_BonehBoyenPowerCost

namespace Foundations.BonehBoyen.PowerCost
open SigabaNeo Cslib PuncturedPoints RSAHashStages RSAHashWires ShamirRoot MerkleBounds
open PowerAccumulator

theorem _root_.solution : ∃ K d : ℕ,∀ i : Input,(PowerAccumulator.machine i.P i.n).bound≤K*(size i+1)^d :=
  Foundations.BonehBoyen.PowerCost.uniform 
end Foundations.BonehBoyen.PowerCost
