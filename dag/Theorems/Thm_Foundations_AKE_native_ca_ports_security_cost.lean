import Definitions.Def_Foundations_AKENativeCA

open Foundations
open SigabaNeo Cslib AKEPartner AKEOneFlows
open Turing.MultiTapeTM (frame)
open AKENativeCA

theorem Foundations.AKE.native_ca_ports_security_cost (g : Config) (B : Machine 2) (secure : Signature.Secure g.a g.CA) :
    (2:ℝ)^g.a.secBits * prob (game g B) (Signature.Wins g.a) ≤ budget g B := by
  sorry
