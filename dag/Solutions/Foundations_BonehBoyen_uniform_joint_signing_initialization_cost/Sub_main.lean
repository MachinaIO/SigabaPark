import Definitions.Def_Foundations_BonehBoyenScheduleCost

namespace Foundations.BonehBoyen.ScheduleCost
open SigabaNeo Cslib PuncturedPoints ShamirRoot RSAHashStages RSAHashWires MerkleBounds

theorem _root_.solution : ∃ K d : ℕ,∀ i : Input,
    (ScheduleSetup.stage i.P i.d i.b i.δ i.us i.swap i.E).M.cost≤K*(size i+1)^d :=
  Foundations.BonehBoyen.ScheduleCost.uniform 
end Foundations.BonehBoyen.ScheduleCost
