import Definitions.Def_Foundations_GeneralLamportNativeInversion

/-! Equation (14.1) for the native signature game, with explicit PRF
and one-way oracle programs. Each inverter guesses a fixed index, so the
strongest bound is the sum of individual success probabilities.
Averaging gives the book's number-of-positions factor. -/
namespace Foundations.GeneralLamport.Native
open SigabaNeo SigabaNeo.Tape.Prog Cslib
open scoped ENNReal

noncomputable def prfAdvantage (a : Config) (A : Machine 1) :=
  |(Hybrid.world a A (PRF.realFun a.p a.I) true).toReal -
    (Hybrid.world a A (PRF.idealFun a.p) true).toReal|

theorem concrete (a : Config) (A : Machine 1) :
    prob (Signature.forgeExp a.q a.impl (some 1) A) (Signature.Wins a.q) ≤
      (∑ j : Position.Idx a,(Inversion.game a A j true).toReal)+prfAdvantage a A := by
  classical
  let μ := Signature.forgeExp a.q a.impl (some 1) A
  have hbit : (μ.map (outcomeBit a.q)) true = μ.toOuterMeasure {o | Signature.Wins a.q o} := by
    rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    congr 1;ext o;simp [outcomeBit]
  have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun j _ => PMF.apply_ne_top _ _)) (Inversion.bound a A)
  rw [ENNReal.toReal_sum (fun j _ => PMF.apply_ne_top _ _)] at h
  unfold prfAdvantage
  rw [Hybrid.real_world,Hybrid.ideal_world]
  change (μ.toOuterMeasure {o | Signature.Wins a.q o}).toReal ≤
    _+|((μ.map (outcomeBit a.q)) true).toReal-(Hybrid.ideal a A true).toReal|
  rw [hbit]
  linarith [le_abs_self ((μ.toOuterMeasure {o | Signature.Wins a.q o}).toReal-(Hybrid.ideal a A true).toReal)]

noncomputable def averageOW (a : Config) (A : Machine 1) : ℝ :=
  (∑ j : Position.Idx a,(Inversion.game a A j true).toReal)/a.ids.length

theorem advantage (a : Config) (A : Machine 1) :
    prob (Signature.forgeExp a.q a.impl (some 1) A) (Signature.Wins a.q) ≤
      a.ids.length*averageOW a A+prfAdvantage a A := by
  obtain ⟨j,_⟩ := a.encoder.nonempty a.m0 a.m0_valid
  have h : a.ids.length≠0 := by have := j.isLt;omega
  have hn : (a.ids.length : ℝ)≠0 := by exact_mod_cast h
  unfold averageOW
  have cancel (x : ℝ) : (a.ids.length : ℝ) * (x / a.ids.length) = x := by field_simp
  rw [cancel]
  exact concrete a A

end Foundations.GeneralLamport.Native
