import Definitions.Def_Foundations_CMACMultiblock

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion
open Foundations.CMACMultiblock

theorem solution {n L : ℕ} (r : List Bool) (a : Tree (Msg n L) (Block n)) (Q : ℕ)
    (limit : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let R := Probability.PMF.uniformOfFintype (Msg n L → Block n)
    |prob (U.map (fun g => (transcript (tag r g) a).1)) (·=true)-
      prob (R.map (fun f => (transcript f a).1)) (·=true)|≤
      ((Q+1:ℕ):ℝ)^2*((L+2:ℕ):ℝ)^2/(2*2^n) := by
  exact Foundations.CMACMultiblock.smooth r a Q limit
