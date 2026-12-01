import Definitions.Def_Foundations_CMACSeedIndependent

open SigabaNeo Cslib Cslib.Crypto Foundations Foundations.EncodedPRF Foundations.PrefixCBCExpansion Foundations.HashComposeTrace
open Foundations.CMACSeedIndependent

theorem solution {n T} (hn : 0<n) (r : List Bool) (hr : r.length+1=n)
    (a : Tree (Relay.WordLe T) (Block n)) (Q : ℕ) (limit : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Relay.WordLe T → Block n)
    |prob U (fun g => (transcript (fun q => PRF.wordFun n
      (CMACCallerCorrect.tag n hn (r++[true]) (CBCFixedInputs.raw g) q.val n)) a).1=true)-
      prob V (fun f => (transcript f a).1=true)| ≤
      ((Q+1:ℕ):ℝ)^2*((T/n+1:ℕ):ℝ)^2/(2*2^n) + 12*((Q+1).choose 2:ℝ)/2^n := by
  exact Foundations.CMACSeedIndependent.smoothing hn r hr a Q limit
