import Definitions.Def_Foundations_IDPrivateLocal

open Foundations
open SigabaNeo Cslib IDHostCircuit IDPrivateRouter IDPrivatePort ShamirRoot
open Foundations.IDPrivateLocal

/-- For a well-formed slot label the dispatched machine samples the actual verifier with the public key and that slot's saved private state. -/
theorem solution (op : Bool) (i : Job) (p : ID.Params) (I : Impl ID.sig)
    (param : i.pw=ID.paramsWord p) (j : Fin i.r) (vk msg w : W) (phase : Bool) (l : List W)
    (valid : j.val<l.length) (fit : (packed vk (encodeTuple [unary j,msg]) w phase l).length ≤ i.N) :
    (invoke op i (I.machine (IDPrivateCall.alg op))).M.run (packed vk (encodeTuple [unary j,msg]) w phase l) =
      (IDPrivateCall.draw op p I vk msg (l.getD j [])).map
        (fun v => IDPrivateTransition.result (IDPrivateTransition.after op j l msg v)) := by
  exact Foundations.IDPrivateLocal.invoke_run op i p I param j vk msg w phase l valid fit
