import Definitions.Def_Foundations_CounterOnline

open Foundations SigabaNeo

theorem solution (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (q b : ℕ) (ht : q+1≤2^p.inLen)
    (wf : PRF.WellFormed p I) (sec : PRF.Secure p I)
    (loss : 2^s*TokenPrediction.factor s p q ht ≤ 2^p.secBits)
    (A : Machine 2) (pub : List Bool)
    (listens : CounterOnline.Listens (A.machine.runOracle A.time pub) q)
    (verifies : SessionGuess.Budget (A.machine.runOracle A.time pub) b) :
    let g := PRFOutputBlocks.params s p (q+1)
    CounterOnline.win p I A pub ≤ (b:ℝ)/2^p.outLen + Real.sqrt
      ((CounterImpersonation.budget (Turing.MultiTapeTM.frame (PRG.paramsWord g)).length p.outLen (q+1) A pub:ℝ)/2^s) := by
  rw [CounterOnline.live_eq s p I q ht wf A pub listens]
  exact CounterImpersonation.secure s p I q ht wf sec loss A pub b verifies
