import Definitions.Def_Foundations_Commitment
import CslibFrontier.Probability.PMF.Event

open Foundations SigabaNeo Cslib.Probability.PMF

theorem Foundations.CommitCoinFlip.fork_bound (p : Commitment.Params) (impl : Impl Commitment.sig)
    (pp c o₀ o₁ : List Bool) (h₀ : Commitment.IsMsg p [false]) (h₁ : Commitment.IsMsg p [true]) :
    let v₀ := Commitment.verify p impl pp [false] c o₀
    let v₁ := Commitment.verify p impl pp [true] c o₁
    let force := ((v₀ true).toReal + (v₁ true).toReal)/2
    2*(force-1/2) ≤ (Commitment.isDoubleOpening p impl pp c [false] o₀ [true] o₁ true).toReal := by
  sorry
