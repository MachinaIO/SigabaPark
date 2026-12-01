import Definitions.Def_Foundations_BonehBoyenSlotCost

namespace Foundations.BonehBoyen.SlotCost
open SigabaNeo Cslib ShamirRoot RSAHashStages RSAHashWires PuncturedPoints GenericThresholdSig MerkleBounds

theorem _root_.solution : ∃ K d : ℕ,∀ i : Input,
    (SlotQueue.machine i.P i.d i.b i.us).cost≤K*(size i+1)^d :=
  Foundations.BonehBoyen.SlotCost.uniform 
end Foundations.BonehBoyen.SlotCost
