import Definitions.Def_Foundations_FSInteractiveSound
import Definitions.Def_Foundations_FiatShamirROMVerifierLaw

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem solution (h : ROM.Params) (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params)
    (I : Impl SigmaProtocol.sig) (params : NIProof.Params) (J : ROMNIProof.Implementation)
    (hlen : h.outLen = p.chalLen)
    (sound : ∀ a : SigmaSoundness.Strategy R,
      (SigmaSoundness.game p I (PMF.pure a)).toOuterMeasure {true} ≤ 1/2^params.secBits)
    (law : FiatShamirROMVerifierLaw.Law h R p I params J) : ROMNIProof.Sound h R params J := by
  intro A
  unfold WinBits prob
  rw [FiatShamirROMVerifierLaw.experiment h R p I params J law A]
  have raw := FSInteractiveSound.reduction R p I h hlen _ sound A (NIProof.paramsWord R params)
  have hr := ENNReal.toReal_mono (by finiteness) raw
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hr
  have hs : 0 < A.states := Fin.pos A.machine.initial
  have hd : 0 < A.descLen := by unfold Machine.descLen Machine.entryBits; positivity
  have hc : A.time+1 ≤ A.cost := by unfold Machine.cost; omega
  calc
    _ ≤ (2:ℝ)^params.secBits * ((A.time+1 : ℕ) * (1 / (2:ℝ)^params.secBits)) := by gcongr
    _ = (A.time+1 : ℕ) := by field_simp
    _ ≤ _ := by exact_mod_cast hc
