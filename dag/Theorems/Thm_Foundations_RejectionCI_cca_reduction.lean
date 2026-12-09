import Definitions.Def_Foundations_RejectionCITheorem

open SigabaNeo Cslib Foundations Foundations.RejectionGuess

theorem Foundations.RejectionCI.cca_reduction (p : Cipher.Params) (impl : Impl AE.sig) (one : Bool) (A : Machine 2) (Qe Qd : ℕ)
    (he : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) RejectionCICalls.price)
      (A.machine.runOracle A.time (Cipher.paramsWord p)) Qe)
    (hd : OracleComp.IsCostBounded charge (A.machine.runOracle A.time (Cipher.paramsWord p)) Qd) :
    let Te := (impl.machine AE.Alg.enc).time
    let P := RejectionCPA.machine p one Te A
    ∃ b j, j < max Qd 1 ∧
      let I := RejectionCIMachine.machine p one b Te A j
      (P.machine.runOracle P.time (Cipher.paramsWord p)).IsQueryBounded Qe ∧
      (I.machine.runOracle I.time (Cipher.paramsWord p)).IsQueryBounded Qe ∧
      P.cost ≤ RejectionCPA.factor p A.time Te * A.cost ∧
      I.cost ≤ RejectionCICost.factor p one Te A j * A.cost ∧
      |outputsOne (AE.ccaExp p impl one false A) - outputsOne (AE.ccaExp p impl one true A)| ≤
        |outputsOne (CPACipher.cpaExp p (AE.enc p impl) false P) -
          outputsOne (CPACipher.cpaExp p (AE.enc p impl) true P)| +
          2*Qd*prob (AE.ciExp p impl I) (fun w => w = true) := by
  sorry
