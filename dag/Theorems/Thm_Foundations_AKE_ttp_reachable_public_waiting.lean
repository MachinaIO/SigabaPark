import Definitions.Def_Foundations_AKEOnlineReachableView

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver
open AKEOnlineClassifier AKEOnlinePublicIssuer AKEWireCheck
open AKEOnlineReachableView

theorem Foundations.AKE.ttp_reachable_public_waiting (g : Scheme) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (input : W)
    (z : W × Store × List Record)
    (hz : z∈(A.runWith (deliver (driver g n) pf (uniformWord g.keyLen) static ideal) input ({},[])).support) :
    Good z.2.1 := by
  exact AKEOnlineReachableView.reachable g n pf ideal A input z hz
