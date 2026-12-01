import Definitions.Def_Foundations_BonehBoyenSlotQueue

namespace Foundations.BonehBoyen.SlotQueue
open SigabaNeo Cslib ShamirRoot RSAHashStages RSAHashWires PuncturedPoints GenericThresholdSig
open SlotWorker

theorem _root_.solution (P : CP) (d : ℕ) (a blind : F P) (us : List (F P)) :
    (queue P d blind us).M.run (rawWord P d a)=PMF.pure (encodeTuple (us.map (inRow P d a blind us))) :=
  Foundations.BonehBoyen.SlotQueue.loaded P d a blind us
end Foundations.BonehBoyen.SlotQueue
