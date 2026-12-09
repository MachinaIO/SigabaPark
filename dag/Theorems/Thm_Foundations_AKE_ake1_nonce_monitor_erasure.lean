import Definitions.Def_Foundations_AKEOneNonce

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions
open AKEOneNonce

theorem Foundations.AKE.ake1_nonce_monitor_erasure (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (input : W) (s : State) :
    A.runWith (deliver (driver g n) pf (uniformWord g.keyLen) static ideal) input (s,[]) =
      (A.runWith (handler g n pf ideal) input ({base:=(s,[])} : Monitor)).map (fun x => (x.1,x.2.base)) := by
  sorry
