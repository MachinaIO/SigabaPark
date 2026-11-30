import Definitions.Def_Foundations_RejectionCPACost

open SigabaNeo Foundations Foundations.RejectionCPA

theorem solution (p : Cipher.Params) (impl : Impl AE.sig)
    (one : Bool) (A : Machine 2) :
    let t := (impl.machine AE.Alg.enc).time
    let B := machine p one t A
    let F := factor p A.time t
    let win := fun b => outputsOne (AuthenticatedRejection.game p impl one b true A)
    (∀ b, outputsOne (CPACipher.cpaExp p (AE.enc p impl) b B) = win b) ∧
    B.cost ≤ F*A.cost ∧
    (AE.CPASecure p impl → (2 : ℝ)^p.secBits * (win false - win true)^2 ≤ (F*A.cost : ℕ)) := by
  dsimp only
  let t := (impl.machine AE.Alg.enc).time
  have hc := (cost_le p one t A).trans (Nat.mul_le_mul_right _ (costFactor_le p one A.time t))
  refine ⟨fun b => probability p impl one b A,hc,?_⟩
  intro h
  have hb := h (machine p one t A)
  unfold IndistBits at hb
  rw [probability,probability] at hb
  exact hb.trans (by exact_mod_cast hc)
