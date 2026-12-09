import Definitions.Def_Foundations_RejectionGuessBound
import Definitions.Def_Foundations_RejectionCPACost

open SigabaNeo Cslib Foundations Foundations.RejectionGuess

theorem solution (p : Cipher.Params) (impl : Impl AE.sig)
    (one : Bool) (A : Machine 2) (Qd : ℕ) (ε : ℝ)
    (hQ : OracleComp.IsCostBounded charge (A.machine.runOracle A.time (Cipher.paramsWord p)) Qd)
    (hε : ∀ b, ∀ j < Qd, ciProbability p impl one b A j ≤ ε) :
    let B := RejectionCPA.machine p one (impl.machine AE.Alg.enc).time A
    let cpa := fun b => outputsOne (CPACipher.cpaExp p (AE.enc p impl) b B)
    |outputsOne (AE.ccaExp p impl one false A) - outputsOne (AE.ccaExp p impl one true A)| ≤
      |cpa false - cpa true| + 2*Qd*ε := by
  dsimp only
  rw [RejectionCPA.probability,RejectionCPA.probability]
  have branch (b : Bool) :
      prob (AuthenticatedRejection.game p impl one b true A) (fun r => r.2.2 = true) ≤ Qd*ε := by
    calc _ ≤ _ := sum_bound p impl one b A Qd hQ
         _ ≤ ∑ _j ∈ Finset.range Qd, ε :=
           Finset.sum_le_sum (fun j hj => hε b j (Finset.mem_range.mp hj))
         _ = _ := by simp
  let win := fun b => outputsOne (AuthenticatedRejection.game p impl one b true A)
  have h₀ := abs_le.mp (AuthenticatedRejection.hop p impl one false A)
  have h₁ := abs_le.mp (AuthenticatedRejection.hop p impl one true A)
  have ha := abs_le.mp (le_refl |win false - win true|)
  dsimp [win] at ha
  rw [abs_le]
  constructor <;> linarith [branch false,branch true]
