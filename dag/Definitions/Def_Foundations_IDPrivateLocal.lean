import Definitions.Def_Foundations_IDPrivatePortLaw
/-! # Native transition at a named local verifier
For a well-formed slot label the dispatched machine samples the actual
verifier with the public key and that slot's saved private state. -/
namespace Foundations.IDPrivateLocal
open SigabaNeo Cslib IDHostCircuit IDPrivateRouter IDPrivatePort ShamirRoot
attribute [local irreducible] IDPrivatePort.packet IDPrivateCall.build
theorem invoke_run (op : Bool) (i : Job) (p : ID.Params) (I : Impl ID.sig)
    (param : i.pw=ID.paramsWord p) (j : Fin i.r) (vk msg w : W) (phase : Bool) (l : List W)
    (valid : j.val<l.length) (fit : (packed vk (encodeTuple [unary j,msg]) w phase l).length ≤ i.N) :
    (invoke op i (I.machine (IDPrivateCall.alg op))).M.run (packed vk (encodeTuple [unary j,msg]) w phase l) =
      (IDPrivateCall.draw op p I vk msg (l.getD j [])).map
        (fun v => IDPrivateTransition.result (IDPrivateTransition.after op j l msg v)) := by
  let d : input.D i := ⟨_,fit⟩
  have prep : packet.value i d=IDPrivateTransition.source (ID.paramsWord p) vk j l msg := by
    simpa only [param,nth_tuple,List.getD_cons_zero,List.getD_cons_succ,IDPrivateTransition.source] using
      prepared i vk (encodeTuple [unary j,msg]) w phase l fit
  have lim := packet.fits i d
  rw [prep] at lim
  have initial := packet.run i d
  rw [prep] at initial
  unfold invoke
  rw [followed (packet.gate i) (IDPrivateCall.build op ((packet.gate i).bound,i.r)
    (I.machine (IDPrivateCall.alg op))) _ _ initial]
  exact IDPrivateCall.run op ((packet.gate i).bound,i.r) p I vk j l msg valid lim
end Foundations.IDPrivateLocal
