import Definitions.Def_Foundations_IDPrivateLocal
import Definitions.Def_Foundations_IDPrivateArrayLaw
/-! # All cases of a marked request
The physical continuation preserves the external reply for a marked slot and
uses the ordinary verifier with its original private state on each other slot. -/
namespace Foundations.IDPrivatePortCases
open SigabaNeo Cslib IDHostCircuit IDPrivateRouter IDPrivatePort IDPrivatePortLaw IDPrivateProjection
theorem constant (i : Job) (ch : Fin 4) (M : Machine) (vk q w : W) (phase : Bool) (l : List W)
    (fit : (packed vk q w phase l).length ≤ i.N) (a : W)
    (same : ∀ v,resume i.mark ch vk q w phase l v=a) :
    (post ch i M).M.run (packed vk q w phase l)=PMF.pure a := by
  rw [IDPrivatePortLaw.run _ _ _ _ _ _ _ _ fit,show resume i.mark ch vk q w phase l=(fun _ => a) from funext same]
  exact PMF.map_const ..
def wrap (vk : W) (resp bank : W) := encodeTuple [resp,encodeTuple [vk,[true],bank]]
theorem native {r : ℕ} (s : IDRepeatedHost.Store r) (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (vk msg w : W)
    (i : Job) (hr : i.r=r) (param : i.pw=ID.paramsWord p) (ch : Fin 4) (channel : ch=2 ∨ ch=3)
    (other : (Fin.cast hr i.mark)≠j) (phase : (s j).impersonating=true) (ok : IDHonestReply.Inv (s j))
    (fit : (packed vk (encodeTuple [unary j,msg]) w true (encode s)).length ≤ i.N) :
    (post ch i (I.machine (IDPrivateCall.alg (decide (ch=2))))).M.run
      (packed vk (encodeTuple [unary j,msg]) w true (encode s)) =
    (IDRepeatedHost.single p I vk [] (if ch=2 then 4 else 5) msg (s j)).map
      (fun a => wrap vk a.1 (encodeTuple (encode (Function.update s j a.2)))) := by
  subst r
  let q := encodeTuple [unary j,msg]
  let op := decide (ch=2)
  have rd : IDRepeatedHost.readSlot (r:=i.r) q=some (j,msg) := (IDMarkedDispatch.read_iff ..).mpr rfl
  have neq : q≠encodeTuple [unary i.mark,nth 1 q] := by
    intro eq
    have mark := (IDMarkedDispatch.read_iff i.mark q _).mpr eq
    rw [rd] at mark
    exact other (congrArg Prod.fst (Option.some.inj mark)).symm
  have qne : q≠[] := by simp [q,SigabaNeo.Tape.Prog.encodeTuple_cons,Turing.MultiTapeTM.frame]
  have joint (v : W) : resume i.mark ch vk q w true (encode s) v=wrap vk (nth 0 v) (nth 1 v) := by
    rcases channel with rfl|rfl <;> simp (config:={decide:=true}) [resume,if_neg neq,rd,qne,wrap]
  have valid : j.val<(encode s).length := by simp [encode,j.isLt]
  rw [IDPrivatePortLaw.run _ _ _ _ _ _ _ _ fit,IDPrivateLocal.invoke_run _ _ p I param j _ _ _ _ _ valid fit]
  change PMF.map (resume i.mark ch vk q w true (encode s)) _=_
  have consume := IDPrivateArrayLaw.transition s j p I vk msg op phase ok
  rw [consume,PMF.map_comp]
  simp only [op,decide_eq_true_eq]
  apply congrArg (fun f => PMF.map f _)
  funext a
  change resume i.mark ch vk q w true (encode s) (IDPrivateTransition.result _)=_
  rw [joint]
  simp [IDPrivateTransition.result,nth_tuple,List.getD]
end Foundations.IDPrivatePortCases
