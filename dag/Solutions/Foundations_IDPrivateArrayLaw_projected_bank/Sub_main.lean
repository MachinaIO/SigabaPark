import Definitions.Def_Foundations_IDPrivateArrayLaw

open Foundations
open SigabaNeo Cslib IDHostCircuit IDPrivateProjection IDPrivateTransition IDPrivateSlotLaw
open Foundations.IDPrivateArrayLaw

/-- A step on one slot changes its own row and preserves all other sessions. Both the raw reply and the updated serialized bank have the native joint law. -/
theorem solution {r : ℕ} (s : IDRepeatedHost.Store r) (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (vk q : W)
    (op : Bool) (phase : (s j).impersonating=true) (ok : IDHonestReply.Inv (s j)) :
    (IDPrivateCall.draw op p I vk q ((encode s).getD j [])).map (fun v => result (after op j (encode s) q v)) =
      (IDRepeatedHost.single p I vk [] (if op then 4 else 5) q (s j)).map (fun a =>
        result (a.1,encode (Function.update s j a.2))) := by
  exact Foundations.IDPrivateArrayLaw.transition s j p I vk q op phase ok
