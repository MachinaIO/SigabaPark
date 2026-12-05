import Definitions.Def_Foundations_CounterImpersonation

open Foundations SigabaNeo

theorem solution (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (q : ℕ) (ht : q+1≤2^p.inLen)
    (wf : PRF.WellFormed p I) (sec : PRF.Secure p I) (loss : 2^s*TokenPrediction.factor s p q ht ≤ 2^p.secBits)
    (A : Machine 2) (pub : List Bool) (b : ℕ) (queries : SessionGuess.Budget (A.machine.runOracle A.time pub) b) :
    let g := PRFOutputBlocks.params s p (q+1)
    SessionGuess.wins A pub p.outLen (q+1) (TokenPrediction.stream s p I q ht) ≤
      (b:ℝ)/2^p.outLen + Real.sqrt ((CounterImpersonation.budget (Turing.MultiTapeTM.frame (PRG.paramsWord g)).length p.outLen (q+1) A pub:ℝ)/2^s) := by
  exact CounterImpersonation.secure s p I q ht wf sec loss A pub b queries
