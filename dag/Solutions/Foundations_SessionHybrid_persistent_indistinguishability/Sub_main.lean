import Definitions.Def_Foundations_SessionHybrid

open Foundations SigabaNeo

theorem solution (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (q : ℕ) (ht : q+1≤2^p.inLen)
    (wf : PRF.WellFormed p I) (sec : PRF.Secure p I) (loss : 2^s*TokenPrediction.factor s p q ht ≤ 2^p.secBits)
    (A : Machine 2) (B : Machine) (pub : List Bool) :
    let g := PRFOutputBlocks.params s p (q+1)
    IndistBits s (SessionHybrid.budget (Turing.MultiTapeTM.frame (PRG.paramsWord g)).length p.outLen (q+1) A B pub)
      (SessionHybrid.prob A B pub p.outLen (q+1) (TokenPrediction.stream s p I q ht))
      (SessionHybrid.prob A B pub p.outLen (q+1) (uniformWord ((q+1)*p.outLen))) := by
  exact SessionHybrid.hybrid s p I q ht wf sec loss A B pub
