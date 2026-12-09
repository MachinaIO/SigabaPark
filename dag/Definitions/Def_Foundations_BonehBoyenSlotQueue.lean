import Definitions.Def_Foundations_BonehBoyenSlotWorker
import Definitions.Def_Foundations_Impl_GenericThresholdSig_MapLoop
import Definitions.Def_Foundations_Impl_GenericThresholdDec
import Definitions.Def_Foundations_Cascade_PacketChain

/-! Prepare the entire programmed signing queue from one raw q-SDH ticket.
Every row has its own public quotient coefficients. A map loop reuses the
same point accumulator for all rows, preserving order and repeated tags. -/
namespace Foundations.BonehBoyen.SlotQueue
open SigabaNeo Cslib ShamirRoot RSAHashStages RSAHashWires PuncturedPoints GenericThresholdSig
open SlotWorker
attribute [local irreducible] SlotWorker.worker Machine.andThenLin Machine.run MapTape.applyAll GGMHM.idM routeN
noncomputable def queue (P : CP) (d : ℕ) (blind : F P) (us : List (F P)) :=
  routeN (SearchWrapper.lengths P.val d true).sum [] (tuple (us.map (job P blind us)))
def sizeOut (P : CP) (n : ℕ) := n*(2*bytes [PowerAccumulator.pw P,PowerAccumulator.sw P]+1)
noncomputable def machine (P : CP) (d : ℕ) (blind : F P) (us : List (F P)) :=
  let init := queue P d blind us
  init.M.andThenLin (MapTape.applyAll (worker P us.length init.bound).M (GGMHM.idM (sizeOut P us.length)) init.bound us.length)

abbrev rawWord (P : CP) (d : ℕ) (a : F P) := (SearchWrapper.fields P.val d a.val 0 true).flatten
def inRow (P : CP) (d : ℕ) (a blind : F P) (us : List (F P)) (u : F P) :=
  eval id (rawWord P d a) [] (job P blind us u)
attribute [local irreducible] queue inRow SlotWorker.job

theorem loaded (P : CP) (d : ℕ) (a blind : F P) (us : List (F P)) :
    (queue P d blind us).M.run (rawWord P d a)=PMF.pure (encodeTuple (us.map (inRow P d a blind us))) := by
  have len : (rawWord P d a).length=(SearchWrapper.lengths P.val d true).sum := by
    rw [rawWord,List.length_flatten,SearchWrapper.layout]
  have eq := routing _ [] (tuple (us.map (job P blind us))) _ len
  have fn : inRow P d a blind us=fun u => eval id (rawWord P d a) [] (job P blind us u) := by
    funext u;rw [inRow]
  rw [fn]
  simpa only [queue,routeN,unpack,eval_tuple,List.map_map,Function.comp_def] using eq

theorem collect (init : Stage) (M : Machine) (raw : List Bool) (xs ys : List (List Bool)) (n N : ℕ)
    (h : init.M.run raw=PMF.pure (encodeTuple xs)) (count : xs.length=n)
    (each : xs.map M.run=ys.map PMF.pure) (room : (encodeTuple ys).length≤N) :
    (init.M.andThenLin (MapTape.applyAll M (GGMHM.idM N) init.bound n)).run raw=PMF.pure (encodeTuple ys) := by
  have fit := Cascade.PacketChain.pure_fits init raw _ h
  have call := MapTape.applyAll_run M (GGMHM.idM N) xs init.bound fit
  rw [count,each,GenericThresholdDec.seq_pure,PMF.pure_bind] at call
  rw [Machine.run_andThenLin,h,PMF.pure_bind,call,GGMHM.run_idM _ _ room]

end Foundations.BonehBoyen.SlotQueue
