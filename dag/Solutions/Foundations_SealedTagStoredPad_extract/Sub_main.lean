import Definitions.Def_Foundations_SealedTagStoredPad

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog ElGamalM GlueP GGMHM EtMR HashSignS SealedTagOneSignature
open SealedTagRecordTape (privateWord)
open Foundations.SealedTagStoredPad

theorem solution (B n t : ℕ) (u : W) (r : Option Row) (hu : u.length≤B) (hn : u.length≤n)
    (row : ((r.map privateWord).getD []).length≤B)
    (pad : ∀ x∈r,∀ y∈x.kept,y.2.length≤n) :
    (machine B n t).run (encodeTuple [u,(r.map privateWord).getD []])=PMF.pure (output t u r) := by
  exact SealedTagStoredPad.law B n t u r hu hn row pad
