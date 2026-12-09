import Definitions.Def_Foundations_BonehBoyenSlotCost

namespace Foundations.BonehBoyen.SlotCost
open SigabaNeo Cslib ShamirRoot RSAHashStages RSAHashWires PuncturedPoints GenericThresholdSig MerkleBounds

theorem _root_.Foundations.BonehBoyen.uniform_qsdh_schedule_cost : ∃ K d : ℕ,∀ i : Input,
    (SlotQueue.machine i.P i.d i.b i.us).cost≤K*(size i+1)^d := by sorry
end Foundations.BonehBoyen.SlotCost
