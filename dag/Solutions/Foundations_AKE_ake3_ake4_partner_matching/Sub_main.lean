import Definitions.Def_Foundations_AKETranscriptMatch

open Foundations
open SigabaNeo Cslib AKEPartner
open AKETranscriptMatch

theorem solution (leftSeen rightSeen : List Row) (i j : ℕ) (f : Flight) :
    threeFlowLeft ((j,f)::rightSeen) f=fresh ∧ other ((i,f)::leftSeen) f=connected i := by
  exact AKETranscriptMatch.three_flow leftSeen rightSeen i j f
