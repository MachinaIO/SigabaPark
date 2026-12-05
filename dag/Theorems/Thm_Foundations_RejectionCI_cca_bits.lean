import Definitions.Def_Foundations_RejectionCITheorem

open SigabaNeo Cslib Foundations Foundations.RejectionGuess Foundations.RejectionCITheorem

theorem Foundations.RejectionCI.cca_bits (p : Cipher.Params) (impl : Impl AE.sig) (one : Bool) (A : Machine 2) (Qe n : ℕ)
    (hQ : OracleComp.IsCostBounded charge (A.machine.runOracle A.time (Cipher.paramsWord p)) n)
    (he : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) RejectionCICalls.price)
      (A.machine.runOracle A.time (Cipher.paramsWord p)) Qe)
    (hp : CPA p impl Qe) (hi : CI p impl Qe) :
    let Te := (impl.machine AE.Alg.enc).time
    ∃ j < max n 1, |outputsOne (AE.ccaExp p impl one false A) - outputsOne (AE.ccaExp p impl one true A)| ≤
      Real.sqrt ((RejectionCPA.factor p A.time Te * A.cost : ℕ) / (2:ℝ)^p.secBits) +
      2*n*((RejectionCICost.factor p one Te A j * A.cost : ℕ) / (2:ℝ)^p.secBits) := by
  sorry
