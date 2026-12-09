import Definitions.Def_Foundations_CMACBaseView

open Foundations
open SigabaNeo Cslib Crypto Turing EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CMACOneBlockSecurity (test tag trace)
open PRFMAC.TapeRed (machB redFactor)
open CMACSeedMixture (average conversion)
open Foundations.CMACBaseView

theorem solution (s κ n : ℕ) (B : Machine 1) (r : List Bool) (hr : r.length+1=n)
    (g : List Bool → Block n → Block n) :
    let p := PRFMAC.prfParams s κ n n
    let D := CBCFixedView.trees n n B (PRF.paramsWord p)
    let d := CMACMaskPermutation.permutation r hr
    let K := (uniformWord κ).map g
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let P := D.map (test d)
    let win := fun F => prob (experiment P F) (·=true)
    (∀ t ∈ P.support,∀ f,(transcript f t).2.length ≤ B.time+1) ∧
      |outputsOne (PRF.prfExp p (BlockMACForgery.family κ (fun k => CBCFixedInputs.raw (tag d (g k)))) B) -
        outputsOne (PRF.prfExp p (PRF.idealFun p) B)| ≤ |win K-win U| + (B.time:ℝ)/2^n := by
  exact Foundations.CMACBaseView.gap s κ n B r hr g
