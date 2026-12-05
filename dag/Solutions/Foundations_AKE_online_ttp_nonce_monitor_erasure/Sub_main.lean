import Definitions.Def_Foundations_AKEOnlineNonce

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck
open AKEOnlineNonce

theorem solution (g : Scheme) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (input : W) (s : Store) :
    A.runWith (deliver (driver g n) pf (uniformWord g.keyLen) static ideal) input (s,[])=
      (A.runWith (handler g n pf ideal) input ({base:=(s,[])} : Monitor)).map (fun r => (r.1,r.2.base)) := by
  exact AKEOnlineNonce.erase g n pf ideal A input s
