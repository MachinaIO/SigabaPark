import Definitions.Def_Foundations_AKEROMCompletionLoss

open Foundations
open SigabaNeo Cslib Cslib.Probability.PMF AKEPartner AKEConfirmation AKEROMTargetHost AKEROMTargetConfirm AKEPublicROQuery
open AKEROMCompletionLoss

theorem solution {G : Type} (p : ROM.Params) (x : W) (make : W → W) (A : Machine 2) (input : W)
    (s : History) (n : ℕ) (empty : s.publicLog=[]) (recover : W → Option G) (target : G)
    (decode : recover x=some target) :
    let D := runs p x make A input s n
    D.toOuterMeasure {r | r.1∈r.2.guesses} ≤
      ((A.time+1 : ℕ):ENNReal)*(((uniformOfFintype (Fin (A.time+1))).bind fun j => D.map
        (event (fun r => (r.2.base.publicLog[j.val]?).bind recover=some target))) true) +
      (A.time:ENNReal)*((1:ENNReal)/2^n) := by
  exact AKEROMCompletionLoss.bound p x make A input s n empty recover target decode
