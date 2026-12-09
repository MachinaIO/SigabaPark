import Definitions.Def_Foundations_IDHostExtract
import Definitions.Def_Foundations_IDMarkedDispatch
/-! # Agreement between physical extraction input and the successful fork
Authenticated nominations identify the same bank position on both passes. -/
namespace Foundations.IDHostTranscript
open SigabaNeo SigabaNeo.Tape Cslib Turing.MultiTapeTM IDHostCircuit IDHostSchedule IDHostExtract
open IDNamedFork (C evaluate)
open IDChallengeBankTape (answers history)
theorem mixture {i : IDCompiledCost.Arg} (s : Sample i) (j : Fin i.r) (z : W)
    (nom : IDRepeatedHost.readSlot (evaluate i.A s.x s.bits s.left).1=some (j,z)) :
    mix s=Probability.Forking.splice j s.left s.right := by
  have out := (IDMarkedDispatch.read_iff ..).mp nom
  have maskEq : mask s=unary j := by simp [mask,out,nth_tuple,List.getD]
  funext l
  simp only [mix,maskEq,Probability.Forking.splice,unary,List.drop_replicate]
  cases e : j.val-l.val with
  | zero => simp [hd,show ¬ l<j by change ¬l.val<j.val;omega]
  | succ n => simp [List.replicate_succ,hd,show l<j by change l.val<j.val;omega]
theorem selected (k : Config) (s : Sample k.pass) (p y : W) (j : Fin k.pass.r) (z z' : W)
    (left : IDRepeatedHost.readSlot (evaluate k.pass.A s.x s.bits s.left).1=some (j,z))
    (right : IDRepeatedHost.readSlot (evaluate k.pass.A s.x s.bits (mix s)).1=some (j,z')) :
    IDHostPost.args k.pass.r (saved k s p y)=
      encodeTuple [p,y,(evaluate k.pass.A s.x s.bits s.left).2.getD j [],List.ofFn (s.left j),z,List.ofFn (s.right j),z'] := by
  have l := (IDMarkedDispatch.read_iff ..).mp left
  have r := (IDMarkedDispatch.read_iff ..).mp right
  simp only [IDHostPost.args,saved,result,IDBankRouting.enc,history,IDHostSchedule.input,nth_tuple,List.getD_cons_zero,List.getD_cons_succ,l,r]
  simp only [answers,IDHostSelect.framed _ _ _ j.isLt.le,List.getD,List.getElem?_take_of_lt j.isLt,
    List.getElem?_map,List.getElem?_ofFn,j.isLt,dif_pos,Option.map_some,Option.getD_some]
end Foundations.IDHostTranscript
