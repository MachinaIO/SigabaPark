import Definitions.Def_Foundations_ThresholdRSAMaskGame

open Foundations SigabaNeo Cslib  Foundations.ThresholdRSAMaskGame
open scoped ENNReal

theorem solution {n : ℕ} [NeZero n] {Msg Ct : Type} {w : ℕ} (hw : 2*(n^2)≤2^w) (b : ℕ) (i : Fin 3) (e d : ℕ)
    (enc : ZMod n → Msg → ProbComp Ct) (h : ∀ x : ZMod n,(x^e)^d=x)
    (A : ThresholdRSAThreeResidues.AType n Msg Ct) (bit : Bool) :
    |ThresholdRSAThreeResidues.realGame i e d enc A bit-boundedGame w b i e enc A bit|≤
      (d:ℝ)/n^2 + 2*(n:ℝ)^2/2^b := by
  exact Foundations.ThresholdRSAMaskGame.error hw b i e d enc h A bit
