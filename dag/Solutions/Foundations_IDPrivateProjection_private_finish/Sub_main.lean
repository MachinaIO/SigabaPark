import Definitions.Def_Foundations_IDPrivateProjection

open Foundations
open SigabaNeo Cslib IDHostCircuit IDPrivateBank
open Foundations.IDPrivateProjection

/-- A slot carries its opaque state after opening, including the empty word. The projection preserves the raw verifier decision and records retirement. -/
theorem solution (p : ID.Params) (I : Impl ID.sig) (vk v z : W) (s : ID.GameState) (t : Bool)
    (pending : s.verifiers=[some (v,t)]) :
    (IDRepeatedHost.single p I vk [] 5 (encodeTuple [[],z]) s).map report =
      (ID.verify2 p I vk v z).map (fun b => (encBit (b==encBit true),retired)) := by
  exact Foundations.IDPrivateProjection.finish_live p I vk v z s t pending
