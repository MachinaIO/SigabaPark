import Definitions.Def_Foundations_RejectionCITheorem

/-! Boneh–Shoup Theorem 9.1. Eliminate all intermediate-machine clocks and
the decryption-slot witness from the CI cost bound. Every numerical
coefficient in the composed bound is fixed in the four component polynomials. -/
namespace Foundations.RejectionCIPublicCost
open SigabaNeo Cslib RejectionCICost RejectionGuess RejectionCITheorem

def total (p : Cipher.Params) (Te T a Qd : ℕ) :=
  let L := Te+1
  let d := RejectionCIDriver.factor T L * a
  let f := phaseFactor d T L Qd * d
  let c := RejectionCPA.factor p f Te * f
  adapterFactor p c L * c

theorem phase_mono {Q Q' j j' : ℕ} (T L : ℕ) (h : Q ≤ Q') (h' : j ≤ j') :
    phaseFactor Q T L j ≤ phaseFactor Q' T L j' := by
  unfold phaseFactor poly fwCount RejectionCIWrapper.storeCap RejectionCIFinal.clock
    RejectionCIForward.budget RejectionForward.work RejectionForward.cap MRoutine.queryTime
  dsimp only
  gcongr

theorem cpa_mono (p : Cipher.Params) (Te : ℕ) {Q Q' : ℕ} (h : Q ≤ Q') :
    RejectionCPA.factor p Q Te ≤ RejectionCPA.factor p Q' Te := by
  unfold RejectionCPA.factor RejectionCPA.timeCap RejectionCPA.countBound RejectionCPA.logCap
    RejectionForward.work RejectionForward.cap MRoutine.queryTime
  dsimp only
  gcongr

theorem adapter_mono (p : Cipher.Params) (L : ℕ) {Q Q' : ℕ} (h : Q ≤ Q') :
    adapterFactor p Q L ≤ adapterFactor p Q' L := by
  unfold adapterFactor adapterCount poly RejectionCIAdapter.bound RejectionForward.work RejectionForward.cap MRoutine.queryTime
  dsimp only
  gcongr

theorem majorize (p : Cipher.Params) (one : Bool) (Te : ℕ) (A : Machine 2) (j Qd : ℕ) (hj : j ≤ Qd) :
    RejectionCICost.factor p one Te A j * A.cost ≤ total p Te A.time A.cost Qd := by
  let L := Te+1
  let D := RejectionCIDriver.machine A L
  let F := RejectionCIWrapper.machine D A.time L j
  let C := RejectionCPA.machine p one Te F
  let d := RejectionCIDriver.factor A.time L * A.cost
  let f := phaseFactor d A.time L Qd * d
  let c := RejectionCPA.factor p f Te * f
  have d0 : D.cost ≤ d := RejectionCIDriver.cost A L
  have dt : D.time ≤ d := (show D.time ≤ D.cost by unfold Machine.cost; omega).trans d0
  have phaseLe := phase_mono A.time L dt hj
  have f0 : F.cost ≤ f := (phase D A.time L j).trans (Nat.mul_le_mul phaseLe d0)
  have ft : F.time ≤ f := (show F.time ≤ F.cost by unfold Machine.cost; omega).trans f0
  have cpaLe := cpa_mono p Te ft
  have c0 : C.cost ≤ c := (RejectionCPA.cost_le p one Te F).trans
    (Nat.mul_le_mul ((RejectionCPA.costFactor_le ..).trans cpaLe) f0)
  have ct : C.time ≤ c := (show C.time ≤ C.cost by unfold Machine.cost; omega).trans c0
  have H := Nat.mul_le_mul (adapter_mono p L ct) (Nat.mul_le_mul cpaLe (Nat.mul_le_mul_right d phaseLe))
  simpa only [RejectionCICost.factor,total,C,F,D,c,f,d,L,Nat.mul_assoc] using H

theorem uniform (p : Cipher.Params) (impl : Impl AE.sig) (one : Bool) (A : Machine 2) (Qe Qd : ℕ)
    (he : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) RejectionCICalls.price)
      (A.machine.runOracle A.time (Cipher.paramsWord p)) Qe)
    (hd : OracleComp.IsCostBounded charge (A.machine.runOracle A.time (Cipher.paramsWord p)) Qd)
    (hp : CPA p impl Qe) (hi : CI p impl Qe) :
    let Te := (impl.machine AE.Alg.enc).time
    |outputsOne (AE.ccaExp p impl one false A) - outputsOne (AE.ccaExp p impl one true A)| ≤
      Real.sqrt ((RejectionCPA.factor p A.time Te * A.cost : ℕ) / (2:ℝ)^p.secBits) +
      2*Qd*(total p Te A.time A.cost Qd / (2:ℝ)^p.secBits) := by
  obtain ⟨j,hj,h⟩ := restricted_bits p impl one A Qe Qd hd he hp hi
  have e := majorize p one (impl.machine AE.Alg.enc).time A j Qd (by omega)
  dsimp only
  apply h.trans
  gcongr

end Foundations.RejectionCIPublicCost
