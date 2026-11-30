import Definitions.Def_Foundations_RSARevealTableClock

open Foundations Foundations.RSARevealTableClock Cslib.Probability.PMF RSATDF RSARevealRange
variable {I : Type} [Fintype I] {n : ℕ} [NeZero n]

theorem solution (e b T : ℕ) (hb : b<n) (hq : n≤4*b) (y : (ZMod n)ˣ) (mask : I → Bool)
    (permutes : Function.Bijective (fun x : ZMod n => x^e)) :
    (table e b T hb y mask).toOuterMeasure {out | ∃ i : I, out i = none} ≤
      Fintype.card I * ENNReal.ofReal ((3/4 : ℝ)^T) := by
  exact Foundations.RSARevealTableClock.timeout e b T hb hq y mask permutes
