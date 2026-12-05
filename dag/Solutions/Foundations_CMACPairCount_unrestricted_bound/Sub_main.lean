import Definitions.Def_Foundations_CMACPairCount

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open Cslib SigabaNeo Crypto EncodedPRF PrefixCBCExpansion HashComposeTrace CMACSeedTranscript
open CMACIdealAddresses (Input addresses clash)
open Foundations.CMACPairCount

theorem solution {n T : ℕ} (hn : 0<n) (r : List Bool) (a : Tree (Relay.WordLe T) (Block n)) (Q : ℕ)
    (limit : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Relay.WordLe T → Block n)
    |prob U (fun g => (transcript (fun q => PRF.wordFun n
      (CMACCallerCorrect.tag n hn r (CBCFixedInputs.raw g) q.val n)) a).1=true)-
      prob V (fun f => (transcript f a).1=true)| ≤
      ((Q+1:ℕ):ℝ)^2*((T/n+1:ℕ):ℝ)^2/(2*2^n) + 3*((Q+1).choose 2:ℝ)*((peak T hn r:ℝ)/2^n) := by
  exact Foundations.CMACPairCount.smoothing hn r a Q limit
