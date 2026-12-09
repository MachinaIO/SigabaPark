import Definitions.Def_Foundations_SealedTagPrivateTerminal

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog ElGamalM GlueP GGMHM EtMR HashSignS SealedTagOneSignature
open SealedTagRecordTape (privateWord)
open SealedTagHistorySearch (packed answer)
open Foundations.SealedTagPrivateTerminal

theorem solution (B j n t : ℕ) (iv u : W) (rs : History) (s : Store 42)
    (key : s 1=iv) (hist : s 3=packed rs) (payload : s 25=u) (init : s 41=[])
    (sz : rs.length≤j) (fit : ∀ r∈rs,(privateWord r).length≤B) (hu : u.length≤B) (hn : u.length≤n)
    (hp : ∀ r∈rs,∀ v∈r.kept,v.2.length≤n) :
    (run B j n t).run s 41=SealedTagStoredPad.output t u (chosen iv rs) := by
  exact SealedTagPrivateTerminal.valid B j n t iv u rs s key hist payload init sz fit hu hn hp
