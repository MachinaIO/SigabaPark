import Definitions.Def_Foundations_BonehBoyenScheduleCost

namespace Foundations.BonehBoyen.ScheduleCost
open SigabaNeo Cslib PuncturedPoints ShamirRoot RSAHashStages RSAHashWires MerkleBounds

theorem _root_.Foundations.BonehBoyen.uniform_joint_signing_initialization_cost : ∃ K d : ℕ,∀ i : Input,
    (ScheduleSetup.stage i.P i.d i.b i.δ i.us i.swap i.E).M.cost≤K*(size i+1)^d := by sorry
end Foundations.BonehBoyen.ScheduleCost
