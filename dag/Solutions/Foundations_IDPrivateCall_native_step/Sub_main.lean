import Definitions.Def_Foundations_IDPrivateCall

open Foundations
open SigabaNeo Cslib IDHostCircuit ShamirRoot IDPrivateBank IDPrivateTransition MerkleBounds
open Foundations.IDPrivateCall

/-- The snapshot preserves the original request and bank while the native verifier runs. The install phase consumes a single sample from that run. -/
theorem solution (op : Bool) (i : Arg) (p : ID.Params) (I : Impl ID.sig) (vk : W) (j : Fin i.2) (l : List W) (q : W)
    (valid : j.val<l.length) (fit : (source (ID.paramsWord p) vk j l q).length ≤ i.1) :
    (build op i (I.machine (alg op))).M.run (source (ID.paramsWord p) vk j l q)=
      (draw op p I vk q (l.getD j [])).map (fun v => result (after op j l q v)) := by
  exact Foundations.IDPrivateCall.run op i p I vk j l q valid fit
