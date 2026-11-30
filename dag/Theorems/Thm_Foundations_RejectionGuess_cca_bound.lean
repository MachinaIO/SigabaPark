import Definitions.Def_Foundations_RejectionGuessBound
import Definitions.Def_Foundations_RejectionCPACost

open SigabaNeo Cslib Foundations Foundations.RejectionGuess

theorem Foundations.RejectionGuess.cca_bound (p : Cipher.Params) (impl : Impl AE.sig)
    (one : Bool) (A : Machine 2) (Qd : ℕ) (ε : ℝ)
    (hQ : OracleComp.IsCostBounded charge (A.machine.runOracle A.time (Cipher.paramsWord p)) Qd)
    (hε : ∀ b, ∀ j < Qd, ciProbability p impl one b A j ≤ ε) :
    let B := RejectionCPA.machine p one (impl.machine AE.Alg.enc).time A
    let cpa := fun b => outputsOne (CPACipher.cpaExp p (AE.enc p impl) b B)
    |outputsOne (AE.ccaExp p impl one false A) - outputsOne (AE.ccaExp p impl one true A)| ≤
      |cpa false - cpa true| + 2*Qd*ε := by
  sorry
