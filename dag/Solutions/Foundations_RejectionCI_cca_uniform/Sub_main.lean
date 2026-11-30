import Definitions.Def_Foundations_RejectionCIPublicCost

open SigabaNeo Cslib Foundations Foundations.RejectionGuess Foundations.RejectionCITheorem Foundations.RejectionCIPublicCost

theorem solution (p : Cipher.Params) (impl : Impl AE.sig) (one : Bool) (A : Machine 2) (Qe Qd : ℕ)
    (he : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) RejectionCICalls.price)
      (A.machine.runOracle A.time (Cipher.paramsWord p)) Qe)
    (hd : OracleComp.IsCostBounded charge (A.machine.runOracle A.time (Cipher.paramsWord p)) Qd)
    (hp : CPA p impl Qe) (hi : CI p impl Qe) :
    let Te := (impl.machine AE.Alg.enc).time
    |outputsOne (AE.ccaExp p impl one false A) - outputsOne (AE.ccaExp p impl one true A)| ≤
      Real.sqrt ((RejectionCPA.factor p A.time Te * A.cost : ℕ) / (2:ℝ)^p.secBits) +
      2*Qd*(total p Te A.time A.cost Qd / (2:ℝ)^p.secBits) := by
  exact uniform p impl one A Qe Qd he hd hp hi
