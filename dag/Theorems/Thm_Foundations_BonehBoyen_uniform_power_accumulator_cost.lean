import Definitions.Def_Foundations_BonehBoyenPowerCost

namespace Foundations.BonehBoyen.PowerCost
open SigabaNeo Cslib PuncturedPoints RSAHashStages RSAHashWires ShamirRoot MerkleBounds
open PowerAccumulator

theorem _root_.Foundations.BonehBoyen.uniform_power_accumulator_cost : ∃ K d : ℕ,∀ i : Input,(PowerAccumulator.machine i.P i.n).bound≤K*(size i+1)^d := by sorry
end Foundations.BonehBoyen.PowerCost
