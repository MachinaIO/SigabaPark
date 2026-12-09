import Definitions.Def_Foundations_FiatShamirROMSound

open Foundations SigabaNeo Cslib
open scoped ENNReal

theorem solution (h : ROM.Params) (R : SigmaProtocol.Relation) (p : SigmaProtocol.Params)
    (I : Impl SigmaProtocol.sig) (len : h.outLen = p.chalLen) (ss : SigmaProtocol.SpecialSound R p I)
    (A : Machine 1) (input : ROM.Word) :
    WinBits p.chalLen A.cost (prob (FiatShamirROMSound.execution h A input)
      (fun r => FiatShamirROMSound.forgery h R p I r.1)) := by
  have raw := FiatShamirROMSound.sound_bound h R p I len ss A input
  have hreal := ENNReal.toReal_mono (by finiteness) raw
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hreal
  have hs : 0 < A.states := Fin.pos A.machine.initial
  have hd : 0 < A.descLen := by unfold Machine.descLen Machine.entryBits; positivity
  have hc : A.time+1 ≤ A.cost := by unfold Machine.cost; omega
  unfold WinBits prob
  calc
    _ ≤ (2:ℝ)^p.chalLen * ((A.time+1 : ℕ) * (1 / (2:ℝ)^p.chalLen)) := by gcongr
    _ = (A.time+1 : ℕ) := by field_simp
    _ ≤ _ := by exact_mod_cast hc
