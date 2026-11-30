import Definitions.Def_Foundations_ECBCMixedRouter

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Turing TRelay
open PRFMAC.TapeRed (CS parse_sound parse_complete repr encodeTuple_two)
open Foundations.ECBCMixedRouter

theorem solution (n L : ℕ) (w : List Bool) (h : (router n L).acc ((router n L).ouRun w) = true) :
    ∃ m t, w = encodeTuple [m, t] ∧ m.length ≤ n ∧ t.length ≤ L ∧ (router n L).xw w = m ∧
      (router n L).vw w = t := by
  exact Foundations.ECBCMixedRouter.sound n L w h
