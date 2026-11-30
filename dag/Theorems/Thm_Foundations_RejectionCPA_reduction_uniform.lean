import Definitions.Def_Foundations_RejectionCPACost

open SigabaNeo Foundations Foundations.RejectionCPA

theorem Foundations.RejectionCPA.reduction_uniform (p : Cipher.Params) (impl : Impl AE.sig)
    (one : Bool) (A : Machine 2) :
    let t := (impl.machine AE.Alg.enc).time
    let B := machine p one t A
    let F := factor p A.time t
    let win := fun b => outputsOne (AuthenticatedRejection.game p impl one b true A)
    (∀ b, outputsOne (CPACipher.cpaExp p (AE.enc p impl) b B) = win b) ∧
    B.cost ≤ F*A.cost ∧
    (AE.CPASecure p impl → (2 : ℝ)^p.secBits * (win false - win true)^2 ≤ (F*A.cost : ℕ)) := by
  sorry
