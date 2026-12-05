import Definitions.Def_Foundations_AKETranscriptMatch

open Foundations
open SigabaNeo Cslib AKEPartner
open AKETranscriptMatch

theorem solution (leftFirst : List W) (rightSeen : List Row) (i : ℕ) (f : Flight)
    (h : f.first∈leftFirst) :
    ake2Right leftFirst f=fresh ∧ other ((i,f)::rightSeen) f=connected i := by
  exact AKETranscriptMatch.two_flow leftFirst rightSeen i f h
