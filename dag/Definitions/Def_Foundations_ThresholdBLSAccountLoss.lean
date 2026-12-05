import Definitions.Def_Foundations_ThresholdBLSAccountChoices

/-! A single bounded-rejection factor applies to the whole first-stage distribution, including invalid choices and unbounded encoded states. -/
namespace Foundations.ThresholdBLSAccountLoss
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource Probability.PMF
open ThresholdBLSAccountChoices
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] [Inhabited M] (code : M ↪ W)

theorem order {X H K R Y : Type} (μ : PMF X) (ν : PMF H) (κ : PMF K) (ρ : PMF R) (f : X → K → H → R → PMF Y) :
    (μ.bind fun x => ν.bind fun h => κ.bind fun k => ρ.bind (f x k h))=
      ρ.bind fun r => κ.bind fun k => ν.bind fun h => μ.bind fun x => f x k h r := by
  conv_lhs => enter [2,x];rw [ThresholdBLSFixedGame.commute ν κ ρ]
  rw [PMF.bind_comm μ];apply congrArg (PMF.bind ρ);funext r
  conv_lhs => enter [2,x];rw [PMF.bind_comm ν]
  rw [PMF.bind_comm μ];apply congrArg (PMF.bind κ);funext k
  rw [PMF.bind_comm μ]

theorem loss (A : Adversary) (cap : Limits) (input : W) (Q t : ℕ) :
    ThresholdBLSCoins.survival t ^ cap.roster * prob (ThresholdBLSAccountSource.experiment P code A cap input Q) (·=true) ≤
    prob ((BLSGroupROM.uniformScalar P).bind fun k => (pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind fun H =>
      (A.select.run input).bind fun raw => (ThresholdBLSCoins.vector P t).bind (trial P code A cap raw k H Q)) (·=true) := by
  let μ := A.select.run input
  let ν := pi (fun _ : M => BLSGroupROM.uniformScalar P)
  let κ := BLSGroupROM.uniformScalar P
  let f := fun raw k H r => trial P code A cap raw k H Q r
  rw [honest,order μ ν κ]
  have eq : (κ.bind fun k => ν.bind fun H => μ.bind fun x => (ThresholdBLSCoins.vector P t).bind (f x k H))=
      (ThresholdBLSCoins.vector P t).bind fun r => κ.bind fun k => ν.bind fun H => μ.bind fun x => f x k H r := by
    conv_lhs => enter [2,k];rw [ThresholdBLSFixedGame.commute ν μ]
    rw [PMF.bind_comm κ]
  rw [eq]
  simpa only [Fintype.card_fin] using ThresholdBLSCoins.event P t (fun r => κ.bind fun k => ν.bind fun H => μ.bind fun x => f x k H r) (·=true)

end Foundations.ThresholdBLSAccountLoss
