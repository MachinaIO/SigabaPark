import Definitions.Def_Foundations_SealedTagReplayTerminal

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog ElGamalM GlueP GGMHM EtMR HashSignS SealedTagOneSignature
open SealedTagRecordTape (privateWord)
open SealedTagHistorySearch (packed)
open Foundations.SealedTagReplayTerminal

theorem solution (B j n t : ℕ) (w : W) (rs : History) (hw : w.length≤B)
    (sz : rs.length≤j) (fit : ∀ r∈rs,(privateWord r).length≤B) (wireFit : ∀ r∈rs,(wire r).length≤B)
    (hp : ∀ r∈rs,∀ v∈r.kept,v.2.length≤n) :
    (machine B j n t).run (encodeTuple [w,packed rs,encodeTuple (rs.map wire)])=PMF.pure (candidate n t w rs) := by
  exact SealedTagReplayTerminal.compiled B j n t w rs hw sz fit wireFit hp
