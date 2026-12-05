import Definitions.Def_Foundations_OkamotoSessionOpen

namespace Foundations.OkamotoSessionOpen
open SigabaNeo Cslib DLog SigmaActiveFiveGame

theorem sampled_session_open (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (h : ZMod P.q) (t cap : ℕ)
    (i : SigmaOrRawIndex.Args) (phase : Bool) (bank : Bank) (pre : Word) (space : bank.length ≤ i.T)
    (ctx : (encodeTuple [P.elt h.val,pre]).length≤cap)
    (fit : (encodeTuple [phase::pack bank,encodeTuple [P.elt h.val,pre]]).length ≤ i.N) :
    (machine P t cap i).run (encodeTuple [phase::pack bank,encodeTuple [P.elt h.val,pre]])=
      (Okamoto.drawPair P.q t).map fun r =>
        let m := Okamoto.model P v h
        SigmaOrRawOpen.reply i.T phase bank (m.vword (m.linear 0 r)) (pre++Turing.MultiTapeTM.frame (m.xword r)) := by
  apply Foundations.OkamotoSessionOpen.opening <;> assumption

end Foundations.OkamotoSessionOpen
