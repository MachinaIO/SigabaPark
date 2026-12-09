import Definitions.Def_Foundations_CMACNormalizedGame

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion
open HashComposeMachineView (W)
open Foundations.CMACNormalizedGame

theorem solution {n T : ℕ} (hn : 0<n) (r : W) (a : Tree (Relay.WordLe T) (Block n)) (Q : ℕ)
    (limit : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (CBCInput n (T/n+1) → Block n)
    let t := test hn r a
    |prob U (fun g => (transcript (fun q => PRF.wordFun n
      (CMACCallerCorrect.tag n hn r (CBCFixedInputs.raw g) q.val n)) a).1=true)-
      CMACPrefixLoss.win V t| ≤ ((Q+1:ℕ):ℝ)^2*((T/n+1:ℕ):ℝ)^2/(2*2^n)+CMACPrefixLoss.loss t := by
  exact Foundations.CMACNormalizedGame.smooth hn r a Q limit
