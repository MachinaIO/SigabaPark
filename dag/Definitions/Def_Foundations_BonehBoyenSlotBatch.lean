import Definitions.Def_Foundations_BonehBoyenSlotLayout

namespace Foundations.BonehBoyen.SlotBatch
open SigabaNeo Cslib ShamirRoot RSAHashStages RSAHashWires PuncturedPoints GenericThresholdSig SlotWorker SlotQueue
attribute [local irreducible] SlotWorker.worker SlotQueue.queue inRow SlotWorker.job Machine.andThenLin Machine.run MapTape.applyAll GGMHM.idM routeN
theorem run (P : CP) (d : ℕ) (a blind : F P) (us : List (F P)) (cap : us.length≤d) (good : -a∉us) :
    (SlotQueue.machine P d blind us).run (rawWord P d a)=
      PMF.pure (encodeTuple (us.map (row P a blind us))) := by
  let init := queue P d blind us
  have load := loaded P d a blind us
  have capacity := Cascade.PacketChain.pure_fits init _ _ load
  unfold SlotQueue.machine
  exact collect init (worker P us.length init.bound).M (rawWord P d a) (us.map (inRow P d a blind us))
    (us.map (row P a blind us)) us.length (sizeOut P us.length) load (List.length_map ..)
    (SlotLayout.outputs P d a blind us cap good init.bound capacity) (SlotLayout.fits P a blind us)
end Foundations.BonehBoyen.SlotBatch
