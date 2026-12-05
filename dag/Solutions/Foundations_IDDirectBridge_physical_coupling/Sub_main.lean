import Definitions.Def_Foundations_IDDirectSimulation

open SigabaNeo Cslib Foundations
open Turing MultiTapeMachine Foundations.IDDirectBridge Foundations.RewindKit
open Foundations.SchnorrID (orec progOf stopQ)
variable (keep : W → W) (good : W → W → W → Prop) {p : ID.Params} {vk : W} (sk : W) {impl : Impl ID.sig} {ℓ : ℕ}

/-- The actual direct-game adversary and stopped tape machine have a joint prefix distribution dominating every successful serialized response. -/
theorem solution (hl : Laws p impl ℓ vk keep good) (A : Machine 3) :
    Coupled (recO (orec p impl vk sk) stopQ) (progOf p A vk) (({},none),none)
      (IDClosedRewind.source p ℓ A) (IDClosedRewind.mark p ℓ A) (IDClosedRewind.clock p ℓ vk.length A)
      ((IDClosedRewind.source p ℓ A).initialConfig vk) := by
  exact Foundations.IDDirectBridge.physical keep good sk hl A
