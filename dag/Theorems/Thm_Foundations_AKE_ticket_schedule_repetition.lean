import Definitions.Def_Foundations_AKETicketSchedule

open Foundations
open SigabaNeo Cslib Probability.PMF AKEPartner AKETicketCollision
open AKETicketSchedule

theorem Foundations.AKE.ticket_schedule_repetition (p : Cipher.Params) (I : Impl Cipher.sig) (x : W) (t : ℕ) :
    (schedule p I x t).toOuterMeasure {xs | ¬Function.Injective xs} ≤
      (t.choose 2 : ℕ)*(pairs p I x x).toOuterMeasure {z | z.1=z.2} := by
  sorry
