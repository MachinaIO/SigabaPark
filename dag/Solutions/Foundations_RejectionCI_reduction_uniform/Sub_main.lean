import Definitions.Def_Foundations_RejectionCICost

open SigabaNeo Foundations Foundations.RejectionGuess

theorem solution (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (A : Machine 2) (j : ℕ) :
    let Te := (impl.machine AE.Alg.enc).time
    let B := RejectionCIMachine.machine p one b Te A j
    ciProbability p impl one b A j ≤ prob (AE.ciExp p impl B) (fun w => w = true) ∧
      B.cost ≤ RejectionCICost.factor p one Te A j * A.cost := by
  exact ⟨RejectionCIMachine.success p impl one b A j,RejectionCICost.cost p one b _ A j⟩
