import Definitions.Def_Foundations_CMACSeedTranscript

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open Cslib SigabaNeo EncodedPRF HashComposeTrace
open Foundations.CMACSeedTranscript

theorem solution {M X Y : Type} [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] (z : X) (e : Y → M → X) (a : Tree M Y) (d : Y)
    (v : View (Option M) Y)
    (safe : Set.InjOn (CMACSeedTranscript.address z e (seedOf d v)) (v.2.map Prod.fst).toFinset) :
    ((Probability.PMF.uniformOfFintype (X → Y)).map (fun g => record (g ∘ address z e (g z)) (CMACSeedTranscript.trial a))) v =
      ((Probability.PMF.uniformOfFintype (Option M → Y)).map (fun f => record f (CMACSeedTranscript.trial a))) v := by
  exact Foundations.CMACSeedTranscript.atom z e a d v safe
