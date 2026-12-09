import Definitions.Def_Foundations_VerificationQueryLoss

open Foundations
open SigabaNeo Cslib VerificationReplay VerificationSelector VerificationQueryBound
open Foundations.VerificationQueryLoss

theorem solution (p : MAC.Params) (I : Impl MAC.sig) (A : Machine 2) (ε : ℝ) (hn : 0≤ε)
    (single : ∀ j < A.time, prob ((uniformWord p.keyLen).bind fun k =>
      test p I k (A.machine.runOracle A.time (MAC.paramsWord p)) [] j) (·=true) ≤ ε) :
    prob (MAC.vqExp p I A) (·=true) ≤ A.time * ε := by
  exact Foundations.VerificationQueryLoss.loss p I A ε hn single
