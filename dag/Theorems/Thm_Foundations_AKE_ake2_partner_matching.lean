import Definitions.Def_Foundations_AKETranscriptMatch

open Foundations
open SigabaNeo Cslib AKEPartner
open AKETranscriptMatch

theorem Foundations.AKE.ake2_partner_matching (leftFirst : List W) (rightSeen : List Row) (i : ℕ) (f : Flight)
    (h : f.first∈leftFirst) :
    ake2Right leftFirst f=fresh ∧ other ((i,f)::rightSeen) f=connected i := by
  sorry
