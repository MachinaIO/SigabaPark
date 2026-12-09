import Definitions.Def_Foundations_BonehBoyenSlotBatch

namespace Foundations.BonehBoyen.SlotBatch
open SigabaNeo Cslib ShamirRoot RSAHashStages RSAHashWires PuncturedPoints GenericThresholdSig SlotWorker SlotQueue

theorem _root_.Foundations.BonehBoyen.native_complete_quotient_queue (P : CP) (d : ℕ) (a blind : F P) (us : List (F P)) (cap : us.length≤d) (good : -a∉us) :
    (SlotQueue.machine P d blind us).run (rawWord P d a)=
      PMF.pure (encodeTuple (us.map (row P a blind us))) := by sorry
end Foundations.BonehBoyen.SlotBatch
