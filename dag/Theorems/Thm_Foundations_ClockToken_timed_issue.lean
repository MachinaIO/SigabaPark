import Definitions.Def_Foundations_ClockToken

open Foundations SigabaNeo

theorem Foundations.ClockToken.timed_issue (w : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (hw : ShamirQuotient.K w=p.inLen) :
    (ClockToken.token w p I).cost ≤ 500000*ClockToken.slotBound w p.keyLen*ClockToken.callBound p (I.machine PRF.Alg.eval).cost ∧
    ∀ (t : ℕ) (k : List Bool), k.length=p.keyLen → t<2^w → 30<2^w →
    (ClockToken.token w p I).run (SigabaNeo.Lattices.Algo.toBits w t ++ k) =
      PRF.eval p I k (SigabaNeo.Lattices.Algo.toBits p.inLen (ClockOTP.slot t)) := by
  sorry
