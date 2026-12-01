import Definitions.Def_Foundations_FSConversationPhysical

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FiatShamirROMComputational
open FSProgrammedOutputTape FSConversationInstall
open Foundations.FSConversationPhysical

theorem solution  (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (x : R.X) (y : R.Y)
    (valid : R.rel x y) (b : Bool) (s : ROM.State) (label : Word) (N : ℕ)
    (fits : ∀ raw ∈ (chvzkOracle R p I b (0,encodeTuple [R.encX x,R.encY y]) false).support,
      (encodeTuple (raw.1::tail label s)).length≤N) :
    (chvzkOracle R p I b (0,encodeTuple [R.encX x,R.encY y]) false).bind (reply N label s) =
      (if b then simulated p I y s label else programmed p I x y s label).map packed := by
  classical
  exact FSConversationPhysical.selected R p I x y valid b s label N fits
