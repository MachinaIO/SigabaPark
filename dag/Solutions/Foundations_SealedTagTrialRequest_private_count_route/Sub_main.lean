import Definitions.Def_Foundations_SealedTagTrialRequest

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM EtMR HashSignS
open SealedTagOneSignature (History W)
open SealedTagAppendTape (state tally publicLog)
open SealedTagHistorySearch (packed)
open SealedTagSigningGate (dummy dummyLen forms)
open Foundations.SealedTagTrialRequest

theorem solution (p : MAC.Params) (B j : ℕ) (m : W) (rs : History) (hm : m.length≤B)
    (hs : (state rs).length≤B) (hdummy : dummyLen p≤B) :
    (machine p B j).run (encodeTuple [state rs,m])=PMF.pure (encodeTuple [request p j m rs,saved p j m rs]) := by
  exact SealedTagTrialRequest.law p B j m rs hm hs hdummy
