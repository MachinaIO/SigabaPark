import Definitions.Def_Foundations_BonehBoyenSlotLayout

namespace Foundations.BonehBoyen.SlotLayout
open SigabaNeo Cslib ShamirRoot RSAHashStages RSAHashWires PuncturedPoints GenericThresholdSig SlotWorker SlotQueue

theorem _root_.solution (P : CP) (d : ℕ) (a blind : F P) (us : List (F P)) (cap : us.length≤d) (good : -a∉us)
    (B : ℕ) (room : (encodeTuple (us.map (inRow P d a blind us))).length≤B) :
    (us.map (inRow P d a blind us)).map (worker P us.length B).M.run = (us.map (row P a blind us)).map PMF.pure :=
  Foundations.BonehBoyen.SlotLayout.outputs P d a blind us cap good B room
end Foundations.BonehBoyen.SlotLayout
