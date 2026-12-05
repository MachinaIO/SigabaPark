import Definitions.Def_Foundations_OneAssociatedPrivacyRequest

open Foundations
open Cslib Turing SigabaNeo Tape Tape.Prog HashSignS EtMR GlueP ElGamalM GGMHM
open OneAssociatedGame (Params W)
open Foundations.OneAssociatedPrivacyRequest

theorem Foundations.OneAssociatedPrivacyRequest.challenge_and_continuation (p : Params) (N : ℕ) (q : W) (cs : List W) (hq : q.length≤N) (hs : (encodeTuple cs).length≤N) :
    let x := fields (OneAssociatedSemantic.parse p q cs) (encodeTuple cs)
    (machine p N).run (encodeTuple [encodeTuple cs,q])=PMF.pure (encodeTuple [x.1,x.2]) := by
  sorry
