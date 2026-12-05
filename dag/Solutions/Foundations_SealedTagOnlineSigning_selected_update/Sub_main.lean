import Definitions.Def_Foundations_SealedTagOnlineSigning

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
open Foundations.SealedTagOnlineSigning

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (k : W) (B j : ℕ)
    (m : W) (rs : SealedTagOneSignature.History) (hm : m.length≤B) (hs : rs.length≤B) (log : List (W × W)) :
    oracle (SealedTagSigningGate.machine p B j) (MAC.signOracle p I k) (0,encodeTuple [m,SealedTagAppendTape.tally rs]) log =
      if MAC.IsMsg p m ∧ rs.length=j then (MAC.sign p I k m).map (fun t => (t,log++[(m,t)])) else PMF.pure ([],log) := by
  exact SealedTagOnlineSigning.transition p I k B j m rs hm hs log
