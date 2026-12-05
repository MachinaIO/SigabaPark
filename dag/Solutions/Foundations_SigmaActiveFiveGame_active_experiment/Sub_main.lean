import Definitions.Def_Foundations_SigmaActiveFiveGame

open Foundations Foundations.SigmaActiveFiveGame
open SigabaNeo Cslib SigmaActiveFive


theorem solution (p : ID.Params) (I : Impl ID.sig) (M : Machine) (vk sk : W) (A : Machine 5) (w : W) :
    (A.runWith (joint (localP p I sk) (IDRelayGame.replyLimit I M) (SchnorrID.odir p I vk sk)) w (keep {})).map
      (fun r => (r.1,r.2.2.won)) =
    ((A.runWith (active p I vk sk) w {}).map fun r => (r.1,r.2.won)) := by
  exact Foundations.SigmaActiveFiveGame.projected p I M vk sk A w
