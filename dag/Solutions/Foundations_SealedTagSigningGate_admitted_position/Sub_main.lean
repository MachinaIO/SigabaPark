import Definitions.Def_Foundations_SealedTagSigningGate

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP ElGamalM GGMHM EtMR HashSignS SealedTagOneSignature
open SealedTagAppendTape (tally)
open Foundations.SealedTagSigningGate

theorem solution (p : MAC.Params) (B j : ℕ) (m : W) (rs : History) (hm : m.length≤B) (hl : rs.length≤B) :
    (machine p B j).run (encodeTuple [m,tally rs])=PMF.pure (if MAC.IsMsg p m ∧ rs.length=j then m else dummy p) := by
  exact SealedTagSigningGate.law p B j m rs hm hl
