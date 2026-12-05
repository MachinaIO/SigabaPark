import Definitions.Def_Foundations_BonehBoyenSlotQueue
import Definitions.Def_Foundations_Impl_GenericThresholdDec_Machine

namespace Foundations.BonehBoyen.SlotLayout
open SigabaNeo Cslib ShamirRoot RSAHashStages RSAHashWires PuncturedPoints GenericThresholdSig SlotWorker SlotQueue
attribute [local irreducible] SlotWorker.worker SlotQueue.queue SlotWorker.job Machine.andThenLin Machine.run MapTape.applyAll GGMHM.idM routeN
theorem fits (P : CP) (a blind : F P) (us : List (F P)) :
    (encodeTuple (us.map (row P a blind us))).length ≤ sizeOut P us.length := by
  apply GenericThresholdDec.tuple_bound (us.map (row P a blind us)) us.length (bytes [PowerAccumulator.pw P,PowerAccumulator.sw P]) (by simp)
  intro w hw
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw
  have lp : (P.val.g1 (blind*ExceptionalSchedule.value us a/(a+u)).val).length=PowerAccumulator.pw P := CurvePoint.point_len ..
  rw [row,enc_len]
  simp only [List.map_cons,List.map_nil,lp,PuncturedTape.word,PowerAccumulator.sw,SigabaNeo.Lattices.Algo.length_toBits,le_refl]

private theorem vector {α : Type} (xs : List α) (pack result : α → List Bool) (f : List Bool → PMF (List Bool)) (B : ℕ)
    (room : (encodeTuple (xs.map pack)).length≤B)
    (law : ∀ u∈xs,(pack u).length≤B → f (pack u)=PMF.pure (result u)) :
    (xs.map pack).map f=(xs.map result).map PMF.pure := by
  simp only [List.map_map]
  apply List.map_congr_left
  intro u hu
  exact law u hu ((Cascade.PacketRoute.field_len _ _ (List.mem_map_of_mem hu)).trans room)

theorem outputs (P : CP) (d : ℕ) (a blind : F P) (us : List (F P)) (cap : us.length≤d) (good : -a∉us)
    (B : ℕ) (room : (encodeTuple (us.map (inRow P d a blind us))).length≤B) :
    (us.map (inRow P d a blind us)).map (worker P us.length B).M.run = (us.map (row P a blind us)).map PMF.pure :=
  vector us (inRow P d a blind us) (row P a blind us) (worker P us.length B).M.run B room
    (fun u hu fit => row_run P d a blind u us B hu cap good fit)
end Foundations.BonehBoyen.SlotLayout
