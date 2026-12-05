import Definitions.Def_Foundations_AKETranscriptMatch

open Foundations
open SigabaNeo Cslib AKEPartner
open AKETranscriptMatch

theorem Foundations.AKE.ake3_ake4_partner_matching (leftSeen rightSeen : List Row) (i j : ℕ) (f : Flight) :
    threeFlowLeft ((j,f)::rightSeen) f=fresh ∧ other ((i,f)::leftSeen) f=connected i := by
  sorry
