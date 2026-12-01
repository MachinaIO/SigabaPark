import Definitions.Def_Foundations_CMACSeedTranscript

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open Cslib SigabaNeo EncodedPRF HashComposeTrace
open Foundations.CMACSeedTranscript

theorem solution {n T : ℕ} (hn : 0<n) (r : List Bool)
    (a : Tree (Relay.WordLe T) (PrefixCBCExpansion.Block n)) (Q : ℕ)
    (limit : ∀ f,(transcript f a).2.length≤Q) :
    let z := CMACNormalizedGame.seed n (T/n)
    let e := CMACNormalizedGame.code (T:=T) hn r
    let I := (Probability.PMF.uniformOfFintype (Option (Relay.WordLe T) → PrefixCBCExpansion.Block n)).map
      (fun f => record f (CMACSeedTranscript.trial a))
    let U := Probability.PMF.uniformOfFintype (PrefixCBCExpansion.Block n → PrefixCBCExpansion.Block n)
    let V := Probability.PMF.uniformOfFintype (Relay.WordLe T → PrefixCBCExpansion.Block n)
    |prob U (fun g => (transcript (fun q => PRF.wordFun n
      (CMACCallerCorrect.tag n hn r (CBCFixedInputs.raw g) q.val n)) a).1=true)-
      prob V (fun f => (transcript f a).1=true)|≤
      ((Q+1:ℕ):ℝ)^2*((T/n+1:ℕ):ℝ)^2/(2*2^n) + CMACPrefixLoss.loss (CMACNormalizedGame.test hn r a) +
      prob I (fun v => ¬Set.InjOn (CMACSeedTranscript.address z e (seedOf 0 v)) (v.2.map Prod.fst).toFinset) := by
  exact Foundations.CMACSeedTranscript.security hn r a Q limit
