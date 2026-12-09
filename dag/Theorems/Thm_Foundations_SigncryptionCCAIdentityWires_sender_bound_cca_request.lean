import Definitions.Def_Foundations_SigncryptionCCAIdentityWires

open Foundations Foundations.SigncryptionCCAIdentityWires SigabaNeo Foundations.TDFExchange

theorem Foundations.SigncryptionCCAIdentityWires.sender_bound_cca_request (B : ℕ) (s q : W) (b : Bool) (hs : s.length≤B) (hq : q.length≤B) :
    (router (first B s b).block).run (encodeTuple [[],q])=PMF.pure (encodeTuple [(req B s b q).1,(req B s b q).2]) := by
  sorry
