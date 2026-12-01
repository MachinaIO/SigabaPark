import Definitions.Def_Foundations_RSARevealStrategyRates

open Foundations Foundations.RSARevealStrategyRates SigabaNeo Cslib Foundations.RevealInversion Foundations.RSARevealRange

theorem solution {n : ℕ} [NeZero n] {I : Type} [Fintype I] [DecidableEq I] (w e b T : ℕ) (hn : 1<n) (hw : n<2^w) (pos : 0<b) (hb : b<n)
    (y : (ZMod n)ˣ) (m : I → Bool) (A : Strategy I (ZMod n) (ZMod n)) (t : ℕ)
    (perm : Function.Bijective (fun z : ZMod n=>z^e)) :
    fair w e b T hb y m A t * (1-(1-(b:ℝ)/n)^T)^Fintype.card I =
      RSARevealFixedMask.fixed e b T hb A t (y:ZMod n) m * (1-(1-(b:ℝ)/(2:ℝ)^w)^T)^Fintype.card I := by
  exact Foundations.RSARevealStrategyRates.correction w e b T hn hw pos hb y m A t perm
