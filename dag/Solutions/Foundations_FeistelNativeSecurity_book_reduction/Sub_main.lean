import Definitions.Def_Foundations_FeistelNativeSecurity

open Foundations SigabaNeo Cslib Foundations.FeistelThreeGame Foundations.FeistelAdaptiveHybrid
open Foundations.FeistelKeyHybrid (Keys)

theorem solution (u s k n : ℕ) (I : Impl PRF.sig) (hn : 0<n) (hf : PRF.WellFormed (params s k n) I)
    (A : Machine 1) (Q : ℕ) (hQ : (A.machine.runOracle A.time (BlockCipher.paramsWord (bcParams u k n))).IsQueryBounded Q) :
    let p := bcParams u k n
    let B := FeistelThreeTape.impl u s k n I
    let pf := params s k n
    ∃ (j : Fin 3) (a : Keys k), let R := D u s k n I a j A
      R.cost≤factor u s k n I a j A*A.cost ∧
      |CBC.bcAdv p B A|≤3*|outputsOne (PRF.prfExp pf (PRF.realFun pf I) R)-outputsOne (PRF.prfExp pf (PRF.idealFun pf) R)|+
        (Q:ℝ)^2/2^n+(Q:ℝ)^2/(2*(2^n:ℝ)^2) := by
  exact FeistelNativeSecurity.book u s k n I hn hf A Q hQ
