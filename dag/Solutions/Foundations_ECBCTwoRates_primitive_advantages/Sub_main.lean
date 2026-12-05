import Definitions.Def_Foundations_ECBCTwoRates

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision
open HashComposeMachineView HashComposeMachineSwitch
open Foundations.ECBCTwoRates

theorem solution {n m w L : ℕ} (hw : w≤n) (e : Block m ↪ Input n L) (F G : PMF (Block n → Block n))
    (A : Machine 1) (x : W) (space : L*A.time<2^n) (δ η : ℝ) (hd : 0≤δ) (he : 0≤η)
    (hF : advantage ((L+1)*A.time) F δ) (hG : advantage A.time G η) :
    let c := CBCFixedView.codec m w
    let R := Probability.PMF.uniformOfFintype (Block m → Block w)
    |win c A x (table hw e F G)-win c A x R|≤
      η+(δ+(A.time:ℝ)^2*((L+1:ℕ):ℝ)^2/(2*2^n)+(A.time.choose 2:ℝ)/2^n) := by
  exact Foundations.ECBCTwoRates.bound hw e F G A x space δ η hd he hF hG
