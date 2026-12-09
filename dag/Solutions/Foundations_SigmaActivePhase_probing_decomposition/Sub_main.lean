import Definitions.Def_Foundations_SigmaActivePhase

open Classical
open Foundations
open SigabaNeo Cslib Turing StopSim SigmaNativeProbeCapture SigmaActiveFiveGame
open SigmaActiveTick (Cfg eval)
open Foundations.SigmaActivePhase

/-- Opening the impersonation phase erases the private prover bank. The original five-channel configuration and all unused private bits resume unchanged. -/
theorem solution (p : ID.Params) (I : Impl ID.sig) (vk sk : Word) (A : Machine 5) :
    SigmaOrPublicForkEvent.activeWin p I vk sk A =
      (sampled A (IDClosedRewind.input p vk) (SigmaActiveRetirement.direct p I sk)).bind (rest A p I vk sk) := by
  exact Foundations.SigmaActivePhase.game p I vk sk A
