import Definitions.Def_Foundations_SealedTagTrialFinish

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM CSM TDFExchange
open SealedTagOneSignature (History W candidate wire)
open SealedTagAppendTape (state tally publicLog)
open SealedTagHistorySearch (packed)
open SealedTagRecordTape (privateWord)
open Foundations.SealedTagTrialFinish

theorem solution (B j n t : ℕ) (q : W) (rs : History) (hq : q.length≤B) (hs : (state rs).length≤B)
    (sz : rs.length≤j) (fit : ∀ r∈rs,(privateWord r).length≤B) (pub : ∀ r∈rs,(wire r).length≤B)
    (pads : ∀ r∈rs,∀ v∈r.kept,v.2.length≤n) :
    (machine B j n t).run (encodeTuple [state rs,q])=PMF.pure (encodeTuple [candidate n t q rs,state rs]) := by
  exact SealedTagTrialFinish.extract B j n t q rs hq hs sz fit pub pads
