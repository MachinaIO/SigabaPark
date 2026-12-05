import Definitions.Def_Foundations_SigmaOrActiveKeys

open Classical
open Foundations
open SigabaNeo Cslib Probability SchnorrID SigmaProtocol SigmaNativeFinalResume
open SigmaAndClosed SigmaOrClosedABI
open Foundations.SigmaOrActiveKeys

/-- A uniform side selects the witness for two independent key draws. The proof retains the generated encodings and the saved configuration of the five-channel adversary in the same joint distribution. -/
theorem solution {X Y S : Type} (gen : PMF (X × Y)) (enc : Y × Y → W) (secret : Sum X X → Y × Y → W)
    (d : ID.Params) (I : Impl ID.sig) (A : Machine 5) (keygen : ID.gen d I=keys gen enc secret)
    (probe : Sum X X → Y × Y → PMF S) (test : Y × Y → S → PMF Bool)
    (step : ∀ k∈(placed gen).support,
      SigmaOrPublicForkEvent.activeWin d I (enc k.2) (secret k.1 k.2) A=(probe k.1 k.2).bind (test k.2)) :
    (ID.exp d I .active A).map (fun v => v.2.won)=
      ((PMF.uniformOfFintype Bool).bind (SigmaOrActive.coins gen probe)).bind (fun v => test v.1 v.2) := by
  exact Foundations.SigmaOrActiveKeys.experiment gen enc secret d I A keygen probe test step
